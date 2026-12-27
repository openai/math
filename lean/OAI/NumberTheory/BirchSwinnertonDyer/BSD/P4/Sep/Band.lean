module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ErrorRate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real
open scoped ENNReal
namespace BSD.P4.Sep
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Log SharedCat

variable {α β : Type}

/-- Interval with endpoints controlled separately (including in empty cases). -/
structure Band (b : Budget α) where
  lo : α → ℝ
  hi : α → ℝ
  le : ∀ j, lo j ≤ hi j
  lin_lo : Lin b.u lo
  lin_hi : Lin b.u hi
  light : b.Light

variable {b : Budget α} {c : Budget β}

abbrev LC (b : Budget α) := Cut (ClosedLeg b)

namespace Band

variable (A B : Band b) (j : α)

def cut : LC b :=
  ⟨.band A.light A.lin_lo A.lin_hi, fun j => Leg.band_nonneg.mpr (A.le j)⟩

@[simp] theorem cut_apply : A.cut.val j = Leg.band (A.lo j) (A.hi j) := rfl

def reindex (r : β → α) (hr : (b.comp r).LinLe c) : Band c where
  lo j := A.lo (r j)
  hi j := A.hi (r j)
  le j := A.le (r j)
  lin_lo := (A.lin_lo.comp r).mono hr.lin
  lin_hi := (A.lin_hi.comp r).mono hr.lin
  light := A.light.reindex hr.le

/-- Ordered either way with specified gap, treating empty bands specially. -/
def Gap (d : α → ℝ) : Prop :=
  ∀ j, A.lo j < A.hi j → B.lo j < B.hi j →
    A.hi j + d j ≤ B.lo j ∨ B.hi j + d j ≤ A.lo j

theorem decomposition (hb : b.Light) (p : LC b) :
    ∃ n, ∃ f : Fin n → Band b, ∑ i, (f i).cut = p := by
  obtain ⟨n, s, t, hs, ht, h, h'⟩ :=
    Leg.ctrl_decomposition (ClosedLeg.toCtrl p.val)
  let f (i : Fin n) : Band b :=
    ⟨s i, t i, fun j => (h' i j).2.2 (p.property j), hs i, ht i, hb⟩
  refine ⟨n, f, Subtype.ext ?_⟩
  have k := congrArg (ClosedLeg.ofCtrl hb) h
  rw [map_sum] at k
  exact (map_sum Nonneg.coeAddMonoidHom (fun i => (f i).cut) Finset.univ).trans k

/-- To test a property under a fixed cut, it suffices on bands. -/
theorem sum_induction (hb : b.Light) (p : LC b) (P : LC b → Prop)
    (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (ht : ∀ A : Band b, A.cut ≤ p → P A.cut) : P p := by
  obtain ⟨n, f, rfl⟩ := decomposition hb p
  apply Finset.sum_induction _ P ha hz
  intro i hi
  exact ht (f i) (Finset.single_le_sum (f := fun j => (f j).cut) (fun j _ => (f j).cut.property) hi)

end Band

/-- Pointwise disjoint supports. -/
def Apart (p q : LC b) : Prop :=
  ∀ j t, p.val j t = 0 ∨ q.val j t = 0

/-- Supports fit in one half-open interval. -/
def Span (w : ℝ) (p q : LC b) : Prop :=
  ∀ j, ∃ a : ℝ, ∀ t, t ∉ Set.Ico a (a+w) → p.val j t = 0 ∧ q.val j t = 0

section
variable {p p' q q' : LC b} {w : ℝ}

private theorem zero_of_le (h : p' ≤ p) {j t} (h0 : p.val j t = 0) :
    p'.val j t = 0 :=
  le_antisymm ((h j t).trans h0.le) (Leg.nonneg_def.mp (p'.property j) t)

theorem Apart.mono (h : Apart p q) (hp : p' ≤ p) (hq : q' ≤ q) : Apart p' q' :=
  fun j t => (h j t).imp (zero_of_le hp) (zero_of_le hq)

theorem Span.mono (h : Span w p q) (hp : p' ≤ p) (hq : q' ≤ q) : Span w p' q' :=
  fun j => (h j).imp fun _ ha t ht => (ha t ht).imp (zero_of_le hp) (zero_of_le hq)
end

theorem Apart.gap {A B : Band b} (h : Apart A.cut B.cut) : A.Gap B (fun _ => 0) := by
  intro j ha hb
  specialize h j (max (A.lo j) (B.lo j))
  rw [Band.cut_apply, Band.cut_apply, Leg.band_apply_of_le ha.le,
    Leg.band_apply_of_le hb.le] at h
  grind

private theorem trim_scalar (a b c d g : ℝ) (h : a ≤ b) (hg : 0 ≤ g)
    (ho : a < b → c < d → b ≤ c ∨ d ≤ a) :
    ∃ i j k l : ℝ, a ≤ i ∧ i ≤ j ∧ j ≤ b ∧ a ≤ k ∧ k ≤ l ∧ l ≤ b ∧
      Leg.band i j + Leg.band k l = Leg.band a b ∧ l - k ≤ g ∧
      (k < l → c-g ≤ k ∧ l ≤ d+g) ∧
      (i < j → c < d → j + g ≤ c ∨ d + g ≤ i) := by
  by_cases done : a < b → c < d → b + g ≤ c ∨ d + g ≤ a
  · exact ⟨a,b,b,b,le_rfl,h,le_rfl,h,le_rfl,le_rfl,Leg.band_add_band .., by grind, by grind, done⟩
  by_cases bc : b ≤ c
  · refine ⟨a, max a (c-g), max a (c-g), b, le_rfl, le_max_left .., ?_,
      le_max_left .., ?_, le_rfl, Leg.band_add_band .., ?_, ?_, ?_⟩ <;> grind
  · refine ⟨min b (d+g), b, a, min b (d+g), ?_, min_le_left .., le_rfl,
      le_rfl, ?_, min_le_left .., (add_comm ..).trans (Leg.band_add_band ..), ?_, ?_, ?_⟩ <;>
      grind

theorem Band.lin_between (A : Band b) {f : α → ℝ}
    (hl : ∀ j, A.lo j ≤ f j) (hu : ∀ j, f j ≤ A.hi j) : Lin b.u f :=
  (A.lin_lo.abs.max A.lin_hi.abs).of_le' <| fun j =>
    abs_le.mpr ⟨neg_le.mpr ((neg_le_neg (hl j)).trans
      ((neg_le_abs _).trans (le_max_left ..))),
      (hu j).trans ((le_abs_self _).trans (le_max_right ..))⟩

/-- Trim at the side facing the other leg (which may vary in the family). -/
theorem trim (A B : Band b) (h : Apart A.cut B.cut)
    (g : α → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∃ J K : Band b, J.cut + K.cut = A.cut ∧ J.Gap B g ∧
    (∀ j, K.hi j - K.lo j ≤ g j) ∧
    (∀ j, K.lo j < K.hi j → B.lo j - g j ≤ K.lo j ∧ K.hi j ≤ B.hi j + g j) := by
  choose i j k l hi hij hj hk hkl hl hadd hd hc hgap using
    fun m => trim_scalar _ _ (B.lo m) (B.hi m) _ (A.le m) (hg m)
      (by simpa using h.gap m)
  refine ⟨⟨i, j, hij, A.lin_between hi (fun m => (hij m).trans (hj m)),
    A.lin_between (fun m => (hi m).trans (hij m)) hj, A.light⟩,
    ⟨k, l, hkl, A.lin_between hk (fun m => (hkl m).trans (hl m)),
    A.lin_between (fun m => (hk m).trans (hkl m)) hl, A.light⟩,
    Subtype.ext (ClosedLeg.ext (funext hadd)), hgap, hd, hc⟩

def mesh (b : Budget α) (j : α) := exp (-(b.u j + 8))

theorem mesh_pos (j : α) : 0 < mesh b j := exp_pos _

theorem mesh_le (j : α) : mesh b j ≤ 1/8 := by
  rw [mesh, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (b.u j + 8), b.u_pos j])

theorem mesh_le_one (j : α) : mesh b j ≤ 1 :=
  (mesh_le j).trans (by norm_num)

abbrev echo (b : Budget α) : Budget (α × ℕ) := b.comp Prod.fst

theorem echo_le (b : Budget α) : (echo b).LinLe b.bump := by
  refine ⟨b.le_bump, 1, zero_le_one, fun j => ?_⟩
  change |b.u j.1| ≤ _
  rw [abs_of_pos (b.u_pos _), one_mul, abs_of_pos (b.bump.u_pos _), b.bump_u_eq]
  have : 0 ≤ b.radius j := by unfold Budget.radius; positivity
  linarith

theorem mesh_small (b : Budget α) :
    b.error.Small (fun j => ENNReal.ofReal (mesh b.bump j)) := by
  refine (b.error_small_iff _).mpr ⟨1, 1, one_pos, zero_le_one, fun j _ =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)⟩
  rw [b.bump_u_eq]; linarith [b.u_pos j.1]

theorem charge_le (a t : ℝ) :
    (Leg.band a t).charge ≤ exp t * (t-a) := by
  rw [Leg.charge_band]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-t)) (exp_pos t).le
  rw [← exp_add, add_sub_cancel] at h
  linarith

/-- Charge of the trimmed-off band is small at completion rate. -/
theorem charge_small (K : Band (echo b))
    (h : ∀ j, K.hi j - K.lo j ≤ mesh b.bump j) :
    b.error.Small (fun j => ENNReal.ofReal (K.cut.val j).charge) := by
  have hk : ExpLin (fun j : α × ℕ => b.u j.1) (fun j => exp (K.hi j)) :=
    K.lin_hi.exp
  have hm := ErrorRate.decay_absorbs (r := b.radius) hk (mesh_small b)
  refine hm.of_le fun j => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((charge_le ..).trans
    (mul_le_mul_of_nonneg_left (h _) (exp_pos _).le))

/-- A disjoint pair where one band is tiny splits into a gapped and
a short-span problem. -/
lemma trim_span {K B : Band b} (h : Apart K.cut B.cut)
    (hw : ∀ j, K.hi j - K.lo j ≤ mesh b j) :
    ∃ L M : Band b, L.cut + M.cut = B.cut ∧ K.Gap L (mesh b) ∧ Span (log 2) K.cut M.cut := by
  obtain ⟨L,M,e,hg,_,hc⟩ := trim B K (fun j t => (h j t).symm) (mesh b) (fun _ => (mesh_pos _).le)
  refine ⟨_,_,e,fun j u v => (hg j v u).symm,fun j => ⟨K.lo j - mesh b j,fun t ht => ?_⟩⟩
  rw [Band.cut_apply, Band.cut_apply, Leg.band_apply_of_le (K.le _),
    Leg.band_apply_of_le (M.le _)]
  have := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at this
  have := mesh_pos (b := b) j
  have := mesh_le (b := b) j
  rw [Set.mem_Ico] at ht
  specialize hc j
  specialize hw j
  grind

end BSD.P4.Sep

end OAI.NumberTheory.BirchSwinnertonDyer
