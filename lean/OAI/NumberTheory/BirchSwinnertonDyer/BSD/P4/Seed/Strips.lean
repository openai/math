module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fuzzy

/-!
# Coarse subdivision by masks
Each piece in the subdivision of the identity on a window
is supported (at sensor) on two time strips. No idempotence
or orthogonality is needed.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category Preadditive Log P2 P3 BSD.Bound Phase
variable {R : Realization} [R.World] {p : Nat.Primes}

namespace Fuzz

variable (h : Fuzz p)

def count := ⌈period p * h.δ⁻¹⌉₊

def point (j : ℕ) : Stamp p :=
  ⟨min (j*h.δ) (period p),
    le_min (mul_nonneg (Nat.cast_nonneg j) h.pos.le) (period_pos p).le, min_le_right ..⟩

lemma first_point : (h.point 0).val = 0 := by simp [point,(period_pos p).le]

lemma last_point : (h.point h.count).val = period p :=
  min_eq_right ((div_le_iff₀ h.pos).mp (by rw [div_eq_mul_inv]; exact Nat.le_ceil _))

variable (j : ℕ)

lemma up : (h.point j).val ≤ (h.point (j+1)).val :=
  min_le_min (mul_le_mul_of_nonneg_right (by simp) h.pos.le) le_rfl

lemma jump : (h.point (j+1)).val ≤ (h.point j).val + h.δ := by
  simp only [point,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← min_add_add_right]
  exact min_le_min le_rfl (le_add_of_nonneg_right h.pos.le)


abbrev strip : Skin p := smudged (h.point j) (2*h.δ)

lemma left : smudged (h.point j) h.δ ≤ h.strip j :=
  smudged_mono _ (by linarith [h.pos])

lemma right : smudged (h.point (j+1)) h.δ ≤ h.strip j := by
  intro θ m
  rw [mem_smudged] at m
  rw [strip,mem_smudged]
  rcases m with m|m
  · left; linarith [h.pos]
  · right; rw [abs_le] at *
    constructor <;> linarith [h.jump j,h.up j]

lemma same :
    (h.strip j)ᶜ ⊓ cap p (h.point (j+1)) =
      (h.strip j)ᶜ ⊓ cap p (h.point j) := by
  refine le_antisymm (le_inf inf_le_left ?_)
    (inf_le_inf le_rfl (cap_mono p (h.up j)))
  rintro θ ⟨m,t⟩
  rw [mem_cap] at t ⊢
  by_contra! g
  refine m (mem_smudged.mpr (.inr ?_))
  rw [abs_le]
  constructor <;> linarith [h.jump j, h.pos]

lemma count_ok {I : Type} {u T : I → ℝ} {H : I → Fuzz p}
    (ok : ScaledModerate u T (fun i => (H i).δ⁻¹)) :
    ScaledModerate u T (fun i => (H i).count) := by
  refine (((ScaledModerate.const _ _ (period p)).mul ok).add (.const _ _ 1)).of_le ?_
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (mul_nonneg (period_pos _).le
    (inv_nonneg.mpr (H i).pos.le))).le.trans (le_abs_self _)

end Fuzz


namespace Loom

variable (w : Loom R p) (n : ℕ) (s : ℝ) (h : Fuzz p)

lemma blur_supported (t : Stamp p) :
    (w.blur n s t h).over (R.palette {w.dir}) := by
  have g : Nice (Budget.basic (0 : Unit → ℝ)) (fun _ => {w.x}) (fun _ => w) :=
    ⟨ScaledModerate.const ..,fun _ => rfl⟩
  have a := (g.blur (fun _ => s) (fun _ => t) (H := fun _ => h)
    (.const ..) (n := fun _ => n) (.const ..)).over ()
  change (w.blur n s t h).over (R.palette (physical {w.x})) at a
  simp only [physical,Set.image_singleton] at a
  exact a

def stage (j : ℕ) : w.pocket s ⟶ w.pocket s :=
  RawOver.liftHom _ (w.blur_supported n s h (h.point j))

lemma stage_raw (j) : (w.stage n s h j).raw = w.blur n s (h.point j) h := rfl

/-- Coarse piece associated to one strip. -/
def shred (j : ℕ) : w.pocket s ⟶ w.pocket s :=
  w.stage n s h (j+1) - w.stage n s h j

lemma sum_shred : ∑ j : Fin h.count, w.shred n s h j = 𝟙 _ := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold shred
  rw [Finset.sum_range_sub]
  apply Proj.Hom.raw_ext
  rw [Proj.Hom.raw_sub,stage_raw,stage_raw]
  simp [blur,h.first_point,h.last_point,(period_pos p).ne']


lemma read_tap (J : Skin p) :
    (w.table n).read.map (w.tap n s (coin J)) = w.ticket n s J := by
  rw [ticket]
  rfl

lemma ticket_shred (hn : 1 ≤ n) (j) :
    w.ticket n s (h.strip j) ≫ (R.eye p n).map (w.shred n s h j).raw =
      (R.eye p n).map (w.shred n s h j).raw := by
  have z : w.ticket n s (h.strip j)ᶜ ≫ (R.eye p n).map (w.shred n s h j).raw = 0 := by
    rw [shred, Proj.Hom.raw_sub,stage_raw,stage_raw,Functor.map_sub,comp_sub,
      w.blur_good n s _ _ hn (compl_le_compl (h.right j)),
      w.blur_good n s _ _ hn (compl_le_compl (h.left j)), ← ticket_inf, ← ticket_inf,
      h.same, sub_self]
  rw [ticket_compl, sub_comp,id_comp,sub_eq_zero] at z
  exact z.symm

lemma tap_shred (hn : 1 ≤ n) (j) :
    w.tap n s (coin (h.strip j)) ≫ (w.table n).breezeOver.map (w.shred n s h j) =
      (w.table n).breezeOver.map (w.shred n s h j) := by
  apply (w.table n).read.map_injective
  rw [Functor.map_comp,read_tap]
  exact w.ticket_shred n s h hn j


lemma Nice.shred {I : Type} {B : Budget I} {S : I → Set ℝ} {W : I → Loom R p}
    (hw : Nice B S W) (s : I → ℝ) {H : I → Fuzz p}
    (cheap : ScaledModerate B.v B.T (fun i => (H i).δ⁻¹))
    {n : I → ℕ} (hn : Poly B.v (fun i => n i)) (j : I → ℕ) :
    Tight R B S (fun i => ((W i).shred (n i) (s i) (H i) (j i)).raw) := by
  simp only [Loom.shred,Proj.Hom.raw_sub,stage_raw]
  exact (hw.blur s _ cheap hn).sub (hw.blur s _ cheap hn)

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
