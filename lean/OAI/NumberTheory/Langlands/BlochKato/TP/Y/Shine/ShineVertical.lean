module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nibs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vertical

/-!
# Critical lift for seam marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine

open Pad Light
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K}
variable {A : Chart (Pole K)} {w : Widths}
variable {x y : ℕ}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost (Pole K) → Submodule E.R G}
variable {S : Profile K → Mark (Cost (Pole K)) (Submodule E.R G)}
variable {p : Film K E G (Cost (Pole K))}
variable (h : Shine χ A w x y W S p)

section
omit [HasContact K] [SecondCountableTopology K] [Stabilizers K]

lemma moment_nn (F : Profile K) : 0 ≤ F.moment :=
  MeasureTheory.integral_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (F.nonneg z))

lemma scale_moment (F : Profile K) (t : ℝ≥0) : (t • F).moment = t * F.moment := by
  simp only [Profile.moment, Profile.smul_apply]
  rw [← MeasureTheory.integral_const_mul]
  simp only [mul_left_comm (t : ℝ)]

end

include h

lemma vertical (m : MarkAPI χ)
    {v : Place ℚ} {a : Pole K} (ha : Room A (nib K v) a)
    (hne : x ≠ y)
    {b : ℝ} (hb : 0 ≤ b) {F : Profile K} {r : ℝ} (hf : χ.Rated F r) :
    Vertical A w x y (coin K v b) a F.moment
      (fun d => (W d).toAddSubgroup) (fun d t => (S F d t).toAddSubgroup) := by
  intro s t hs _ ht ht1 d wx wy g
  rw [h.width, coin_width] at wx
  let T : ℝ≥0 := ⟨t, ht⟩
  have rated : χ.Rated (T • F) r := hf.smul_le_one ht1
  let c := max r g + 1
  have rc : r < c := lt_add_of_le_of_pos (le_max_left ..) one_pos
  have gc : g ≤ c := (lt_add_of_le_of_pos (le_max_right ..) one_pos).le
  let u := c • a
  let C := coin K v (s*b)
  have apart := ha.apart.smul (hf.nonneg.trans rc.le)
  have apart' : Apart C u := coin_apart (mul_nonneg hs hb) _ apart
  have wu : A.width u = c := by dsimp [u]; rw [map_smul, ha.width, smul_eq_mul, mul_one]
  have wc : Pole.width C = s*b := coin_width
  have fx : p.u d = Pole.width C := by rw [h.u, wx, wc]
  have fy : p.v d = (T • F).moment := by rw [h.v, wy, scale_moment]; rfl
  have wide : p.Wide r (d + p.x u + p.y u - p.x C) := by
    rw [h.x_eq, h.y_eq, h.x_eq]
    constructor
    · rwa [h.u, wide_sub, wide_add_ne _ _ _ hne, wide_add, wx, wu, h.width, wc, add_sub_cancel_left]
    · rw [h.v, wide_sub_ne _ _ _ hne.symm, wide_add, wide_add_ne _ _ _ hne.symm, wy, wu]
      exact rc.trans_le (le_add_of_nonneg_left (mul_nonneg ht (moment_nn F)))
  have crit := (m h.lit).critical rated apart' (.coin _ _ _ apart) fx fy wide
  simp only [h.x_eq, h.y_eq, Film.marked, h.plain, ← h.z hf.gentle] at crit
  refine ⟨c, gc, ?_⟩
  rw [smul_coin, smul_add, ← map_smul, ← map_smul, ← add_assoc]
  dsimp only
  rw [sup_comm _ (S F _ t).toAddSubgroup]
  rw [← Submodule.sup_toAddSubgroup, ← Submodule.sup_toAddSubgroup]
  exact ⟨crit.2.ge, congrArg Submodule.toAddSubgroup crit.1⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine
