module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Space.Dance
import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-!
# CAT(0), coherence
-/

namespace Layout

variable (w v : S.Layout)

theorem pad_mix (t : ℝ) (a b : w.Shot A) (n) :
    w.pad v (fun n => mix t (a n) (b n)) n =
      mix t (w.pad v a n) (w.pad v b n) := by
  have h : Isometry (fun z : Core S.e (A*w.slot n) => z ⊗ₛ v.seat n) :=
    Isometry.of_dist_eq fun _ _ => Core.dist_ten_right ..
  exact ((Core.isometry_perm _).comp h).catMix ..

theorem pad'_mix (t : ℝ) (a b : v.Shot A) (n) :
    w.pad' v (fun n => mix t (a n) (b n)) n =
      mix t (w.pad' v a n) (w.pad' v b n) := by
  simp only [pad', pad_mix, (Core.isometry_perm _).catMix]

variable {w}

theorem Calm.mix {a b : w.Shot A} (ha : w.Calm a) (hb : w.Calm b)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w.Calm (fun n => mix t (a n) (b n)) := by
  unfold Calm at *
  have h := (ha.const_mul (1-t)).add (hb.const_mul t)
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h
  dsimp only [cross]
  rw [pad_mix, pad'_mix]
  exact dist_mix_mix_le ht ..

end Layout

section
variable {p : S.Space A} {x y : S.Neb p} {w : S.Layout} {a b : w.Shot A}

theorem Space.Rep.ofBound (ha : x.val.Rep w a)
    (h : w.Calm b) (c : ℝ)
    (hbound : ∀ᶠ n in deep, S.μ * dist (a n) (b n) ≤ c) :
    ∃ z : S.Neb p, z.val.Rep w b ∧ dist x z ≤ c := by
  obtain ⟨z,hz⟩ := Space.exists_rep_iff.mpr h
  have hb : x.val.Same z :=
    ha.same_of_bound hz (c/S.μ) (hbound.mono fun _ => (le_div_iff₀' S.μ_pos).mpr)
  let y : S.Neb p := ⟨z,hb.symm.trans x.same⟩
  exact ⟨y,hz,le_of_tendsto (ha.dist_lim (y:=y) hz) hbound⟩

private theorem rep_mix_exists (ha : x.val.Rep w a) (hb : y.val.Rep w b)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : S.Neb p, z.val.Rep w (fun n => mix t (a n) (b n)) := by
  refine (ha.ofBound (ha.calm.mix hb.calm ht) (t * dist x y + 1) ?_).imp fun _ => And.left
  filter_upwards [((ha.dist_lim hb).const_mul t).eventually
    (ge_mem_nhds (lt_add_one _))] with n hn
  rwa [dist_mix_left ht, mul_left_comm]

instance : CAT0 (S.Neb p) where
  exists_strong {t} ht x y := by
    obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
    obtain ⟨z,hz⟩ := rep_mix_exists ha hb ht
    refine ⟨z, fun r => ?_⟩
    obtain ⟨v,c,hc⟩ := r.val.represented
    have ra := ((hc.pad' w).dist_lim (ha.pad v)).pow 2
    have rb := ((hc.pad' w).dist_lim (hb.pad v)).pow 2
    have rz := ((hc.pad' w).dist_lim (hz.pad v)).pow 2
    have ab := ((ha.pad v).dist_lim (hb.pad v)).pow 2
    apply le_of_tendsto_of_tendsto' rz
      (((ra.const_mul (1-t)).add (rb.const_mul t)).sub (ab.const_mul (t*(1-t))))
    intro n
    rw [Layout.pad_mix]
    linear_combination (S.μ ^ 2) *
      dist_mix_sq_le ht (w.pad' v c n) (w.pad v a n) (w.pad v b n)

theorem Space.Rep.mix (ha : x.val.Rep w a) (hb : y.val.Rep w b) (t : ℝ) :
    (mix t x y).val.Rep w (fun n => mix t (a n) (b n)) := by
  obtain ⟨z,hz⟩ := rep_mix_exists ha hb (clip_mem t)
  have h : IsMix (clip t) x y z := by
    constructor
    · apply le_of_tendsto_of_tendsto' (ha.dist_lim hz) ((ha.dist_lim hb).const_mul (clip t))
      intro n
      rw [dist_mix_left (clip_mem _), mul_left_comm]
    · apply le_of_tendsto_of_tendsto' (hz.dist_lim hb)
        ((ha.dist_lim hb).const_mul (1-clip t))
      intro n
      rw [dist_mix_right (clip_mem _), mul_left_comm]
  simpa only [h.eq_mix (clip_mem _), mix_clip] using hz

end

namespace Space

theorem ten_assoc (x : S.Space A) (y : S.Space B) (z : S.Space C) :
    (.assoc A B C) ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) := by
  exact ten_assoc_aux x y z

theorem ten_swap (x : S.Space A) (y : S.Space B) :
    (.swap A B) ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  exact ten_swap_aux x y

theorem act_kron (g : ℕ → Gate S.e A B) (h : ℕ → Gate S.e C D)
    (x : S.Space A) (y : S.Space C) :
    (x ⊗ₛ y).act (fun n => (g n).kron (h n)) = x.act g ⊗ₛ y.act h := by
  exact act_kron_aux g h x y

theorem perm_mul (r : Reindex A B) (s : Reindex C D) (x : S.Space A) (y : S.Space C) :
    r.mul s ◂ₛ (x ⊗ₛ y) = r ◂ₛ x ⊗ₛ s ◂ₛ y := by
  simp [perm, Gate.perm_mul, act_kron]

/-- Prepending a bare tensor factor within current layout. -/
theorem Rep.bare_ten {y : S.Space B} {w b} (hb : y.Rep w b)
    (a : ℕ → Core S.e A) :
    (S.bare a ⊗ₛ y).Rep w
      (fun n => (Reindex.assoc A B _).symm ◂ₛ (a n ⊗ₛ b n)) := by
  exact Rep.bare_ten_aux hb a

end Space

/-- Exchange second and third. -/
def rotate (A B C : Slot) : Reindex (A*B*C) (A*C*B) :=
  (Reindex.swap (A*B) C).trans <| (Reindex.assoc C A B).symm.trans <|
    (Reindex.swap C A).mul (.refl B)

theorem Space.Rep.ten_bare {x : S.Space A} {w a} (ha : x.Rep w a)
    (b : ℕ → Core S.e B) :
    (x ⊗ₛ S.bare b).Rep w
      (fun n => rotate A _ B ◂ₛ (a n ⊗ₛ b n)) := by
  rw [← Space.ten_swap (S.bare b)]
  simpa [rotate, Core.perm_trans, Core.ten_swap] using (ha.bare_ten b).perm (.swap B A)

theorem ten_bare (S : World) {A B : Slot} [Live A] [Live B]
    (a : ℕ → Core S.e A) (b : ℕ → Core S.e B) :
    S.bare a ⊗ₛ S.bare b = S.bare (fun n => a n ⊗ₛ b n) := by
  apply ((S.bare_rep b default).bare_ten a).uniq
  refine (S.bare_rep _ _).congr (Eventually.of_forall fun n => ?_)
  rw [← Core.ten_assoc, Core.perm_symm_perm]

namespace Space

@[simp] theorem ten_zero_zero :
    (0 : S.Space A) ⊗ₛ (0 : S.Space B) = 0 := by
  simp only [← bare_zero, ten_bare, Core.ten_zero_zero]

theorem ten_unitL (x : S.Space A) :
    (.unitL A) ◂ₛ ((0 : S.Space 1) ⊗ₛ x) = x := by
  obtain ⟨w,a,ha⟩ := x.represented
  rw [← bare_zero]
  apply ((ha.bare_ten _).perm _).uniq
  refine ha.congr (Eventually.of_forall fun n => ?_)
  rw [← Core.perm_trans]
  exact (Core.ten_unitL _).symm

theorem ten_unitR (x : S.Space A) :
    (.unitR A) ◂ₛ (x ⊗ₛ (0 : S.Space 1)) = x := by
  have h : Reindex.unitR A = (.swap A 1 : Reindex _ _).trans (.unitL A) := rfl
  rw [h, perm_trans, ten_swap, ten_unitL]

instance : Subsingleton (S.Space 1) := by
  constructor
  intro x y
  have h := ten_swap x y
  have r : Reindex.swap (1 : Slot) 1 = .refl _ := by
    funext i; ext p; cases p; rfl
  rw [r, perm_refl, ten_eq_ten] at h
  exact h.1

end Space


/-- Coherence system for the `dance` tactic. -/
def spaceSystem (S : World) : Dance.System Dance.registers where
  Pt r := S.Space r.X
  ten := Space.ten
  put := Space.perm
  unit := (0 : S.Space 1)
  put_id := Space.perm_refl
  put_put _ _ _ := (Space.perm_trans ..).symm
  natural := Space.perm_mul
  assoc := Space.ten_assoc
  swap := Space.ten_swap
  left := Space.ten_unitL

instance : Dance.Chart (S.Space A) S.spaceSystem ⟨A⟩ where
  check := rfl

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
