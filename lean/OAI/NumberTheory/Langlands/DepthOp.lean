module

public import OAI.NumberTheory.Langlands.Length.H
public import OAI.NumberTheory.Langlands.OpLength

/-! # Central depths on the opposite category -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Depths

variable {C : Ac}

instance [Tau C] : Tau C.op where
  tau t U := (tau t U.unop).op
  tau_nonpos ht U := congrArg Mor.op (tau_nonpos ht U.unop)
  tau_add hs ht U := by rw [add_comm]; exact congrArg Mor.op (tau_add ht hs U.unop)
  tau_nat t _ _ f := congrArg Mor.op (tau_nat t f.unop).symm

theorem tau_op [Tau C] (X : C) (t : ℝ) : tau t X.op = (tau t X).op := rfl

noncomputable instance [Abel C.op] [Tau C] : TauDepth C.op := Tau.withDepth _

variable [Abel C] [Abel C.op] [TauDepth C]

@[simp] theorem killed_op (X : C) (t : ℝ) : Killed t X.op ↔ Killed t X := by
  rw [killed_iff_tau, killed_iff_tau]
  rfl

@[simp] theorem killed_unop (U : C.op) (t : ℝ) : Killed t U.unop ↔ Killed t U :=
  (killed_op U.unop t).symm

namespace Length
variable (ℓ : Length C ℝ)

@[simp] theorem h_op (X : C) (t : ℝ) : ℓ.op.h X.op t = ℓ.h X t := by
  have a := ℓ.op.sb_D_add_h X.op t
  have b := ℓ.sb_D_add_h X t
  rw [←tau_range, tau_op] at a
  rw [←tau_range] at b
  change ℓ.op.rk _ + _ = ℓ X at a
  rw [rk_op] at a
  exact add_left_cancel (a.trans b.symm)

@[simp] theorem profile_op (X : C) : ℓ.op.profile X.op = ℓ.profile X := by
  funext t
  simp only [profile, h_op]

@[simp] theorem flat_op (X : C) (d : ℝ) : ℓ.op.Flat d X.op ↔ ℓ.Flat d X := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by simpa using a, by simpa using b⟩
  · rintro ⟨a,b⟩
    exact ⟨by simpa using a, by simpa using b⟩

instance [ℓ.DepthBounded] : ℓ.op.DepthBounded where
  toBalanced := balanced_of_tau _
  bound U := by
    change ∃ _, ∀ _, ℓ.op.h U.unop.op _ ≤ _
    simpa only [h_op] using (DepthBounded.bound (ℓ := ℓ) U.unop)

end Length
end OAI.NumberTheory.Langlands
