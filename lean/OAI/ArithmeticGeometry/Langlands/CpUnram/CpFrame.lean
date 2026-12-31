module

public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Witt.FrameResidue
public import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic

/-!
# Unramified constants in frames and Ainf
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.CpUnram

open NumberTheory.Langlands
open NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime]

local notation "K" => Tilt p (Cp p)

@[expose] public section

def toFrame : CpUnram p →ₐ[ℚ_[p]] Frame p K :=
  (IsScalarTower.toAlgHom ℚ_[p] (AinfQ p (Cp p)) (Frame p K)).comp (toAinfQ p)

theorem toFrame_def (x : CpUnram p) : toFrame p x = Frame.of (toAinfQ p x) := rfl

@[simp] theorem red_toFrame (x : CpUnram p) :
    Frame.red p K (toFrame p x) = x := by simp [toFrame_def]

@[simp] theorem toFrame_frob (x : CpUnram p) :
    toFrame p (Laurent.frob x) = Frame.frob (toFrame p x) := by simp [toFrame_def]

end

open scoped Laurent.PAdic

private theorem exists_ainf :
    ∃ f : unitBall (CpUnram p) →+* AinfC p,
      ∀ x, Laurent.of (f x) = toAinfQ p x := by
  have : ∀ x : unitBall (CpUnram p), ∃ w, Laurent.of w = toAinfQ p x := by
    intro x
    rw [← Laurent.fil_zero_iff, Laurent.fil_iff_norm_le]
    rw [Laurent.radius_coe, neg_zero, zpow_zero]
    exact (Laurent.norm_map_le (resLift p) x.val).trans (unitBall.norm_le_one x)
  choose f e using this
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ }, e⟩
  all_goals intros; apply Laurent.of_injective; simp [e]

public def toAinf : unitBall (CpUnram p) →+* AinfC p := (exists_ainf p).choose

public section

@[simp] theorem of_toAinf (x : unitBall (CpUnram p)) :
    Laurent.of (toAinf p x) = toAinfQ p x :=
  (exists_ainf p).choose_spec x

@[simp] theorem frame_toAinf (x : unitBall (CpUnram p)) :
    algebraMap (AinfC p) (Frame p K) (toAinf p x) = toFrame p x := by
  rw [Frame.algebraMap_eq, of_toAinf, toFrame_def]

@[simp] theorem theta_toAinf (x : unitBall (CpUnram p)) :
    (Ainf.theta p (Cp p) (toAinf p x)).val = theta p x := by
  rw [← Ainf.thetaQ_of, of_toAinf, theta_def]

theorem toAinf_frob {x y : unitBall (CpUnram p)} (h : y.val = Laurent.frob x.val) :
    toAinf p y = Witt.frob (toAinf p x) := by
  apply Frame.algebraMap_injective
  rw [← Frame.frob_algebraMap, frame_toAinf, frame_toAinf, h, toFrame_frob]

end
end OAI.ArithmeticGeometry.Langlands.CpUnram
