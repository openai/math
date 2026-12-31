module

public import OAI.NumberTheory.Langlands.WD.StringOp
public import OAI.NumberTheory.Langlands.WDTwist

/-!
# Operations on centered strings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {W : Type}
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (X Y : FRep ℂ W) (hx : X.OpenKer) (hy : Y.OpenKer) (m : ℕ)
  (a : ℂ)

theorem ker_twist (A : WD ℂ W) : (A.twist a).ker = A.ker.normTwist a := A.ker_unram _

theorem coinv_twist (A : WD ℂ W) : (A.twist a).coinv = A.coinv.normTwist a := A.coinv_unram _

theorem twist_string :
    (string X hx m).twist a = string (X.normTwist a) (hx.normTwist a) m :=
  unram_string ..

variable {X Y} in
theorem _root_.OAI.NumberTheory.Langlands.FRep.Iso.centered (h : X.Iso Y) :
    (centered X hx m).Iso (centered Y hy m) :=
  (h.normTwist _).string ..

@[simp] theorem iso_centered_iff :
    (centered X hx m).Iso (centered Y hy m) ↔ X.Iso Y := by
  simp only [centered, iso_string_iff, FRep.iso_normTwist_iff]

theorem dim_centered : (centered X hx m).r.dim = (m + 1) * X.dim := by
  rw [centered, dim_string, FRep.dim_normTwist]

theorem coinv_centered :
    (centered X hx m).coinv.Iso (X.normTwist (-(m : ℂ) / 2)) :=
  coinv_string ..

theorem ker_centered :
    (centered X hx m).ker.Iso (X.normTwist ((m : ℂ) / 2)) := by
  unfold centered
  apply (ker_string ..).trans
  rw [← FRep.normTwist_intCast, FRep.normTwist_normTwist, Int.cast_natCast,
    show -(m : ℂ) / 2 + m = (m : ℂ) / 2 by ring]

theorem centered_prod :
    (centered (X.prod Y) (hx.prod hy) m).Iso ((centered X hx m).prod (centered Y hy m)) := by
  unfold centered
  refine Iso.trans (FRep.Iso.string _ _ _ ?_) (string_prod ..)
  rw [FRep.normTwist_prod]

theorem centered_zero : (centered X hx 0).Iso (ofZero X hx) := by
  have he : centered X hx 0 = string X hx 0 := by
    unfold centered
    apply string_congr
    simp
  rw [he]
  exact string_zero X hx

theorem comp_centered (f : W' →* W) (hf : Compatible f) :
    (centered X hx m).comp f hf =
      centered (X.comp f) (hx.comp f hf.continuous) m := by
  unfold centered
  rw [comp_string]
  exact string_congr _ _ _ _ _ (FRep.comp_normTwist _ _ hf)

theorem twist_centered :
    (centered X hx m).twist a = centered (X.normTwist a) (hx.normTwist a) m := by
  unfold centered
  rw [twist_string]
  apply string_congr
  rw [FRep.normTwist_normTwist, FRep.normTwist_normTwist, add_comm]

theorem dual_centered :
    (centered X hx m).dual.Iso (centered X.dual hx.dual m) := by
  unfold centered
  refine (dual_string ..).trans (FRep.Iso.string _ _ _ ?_)
  rw [FRep.dual_normTwist, ← FRep.normTwist_intCast, FRep.normTwist_normTwist,
    Int.cast_neg, Int.cast_natCast, show -(-(m : ℂ) / 2) + -m = -(m : ℂ) / 2 by ring]

theorem centered_eq_tensor :
    (centered X hx m).Iso ((ofZero X hx).tensor (centered 1 FRep.openKer_one m)) := by
  symm
  unfold centered
  refine (tensor_string_left _ _ _ _ rfl).trans (FRep.Iso.string _ _ _ ?_)
  rw [r_ofZero, FRep.tensor_normTwist]
  exact (FRep.tensor_one X).normTwist _

theorem centered_eq_twist :
    centered X hx m = (string X hx m).twist (-(m : ℂ) / 2) :=
  (twist_string X hx m _).symm

theorem string_eq_centered :
    string X hx m = centered (X.normTwist ((m : ℂ) / 2)) (hx.normTwist _) m := by
  unfold centered
  apply string_congr
  rw [FRep.normTwist_normTwist, neg_div, add_neg_cancel, FRep.normTwist_zero]

end OAI.NumberTheory.Langlands.WD
