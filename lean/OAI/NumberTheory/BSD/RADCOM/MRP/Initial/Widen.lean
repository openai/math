module
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Widen

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {C : Sheet} {ι : Type*} [Finite ι]
  {p : ι → Prop} [DecidablePred p]
  (s : C.Stack {i // p i})

namespace Sheet.Stack

theorem widen_diagSign (a : ι → ZMod 2) :
    s.widen.diagSign a = s.diagSign (fun i => a i) := by
  simp only [diagSign, widen_diag, widen_part]

theorem widen_diagInd (U : Set ι) :
    s.widen.diagInd U = s.diagInd (Subtype.val ⁻¹' U) := by
  simp only [diagInd, widen_diag, widen_part]
  rfl

variable [C.Length] [C.Complete]

theorem widen_chargeFlag (c : ι → ℝ) :
    s.widen.chargeFlag c = s.chargeFlag (fun i => c i) := by
  simp only [chargeFlag, boxFlag, widen_total, widen_box]
  refine congrArg _ (funext fun t => congrArg s.box (funext fun i => ?_))
  exact congrArg (fun X : C.Ob => (OAI.NumberTheory.HeckeWeil.AR.anchor (c i) : X.Flag).atCut t) (s.widen_part i)

theorem widen_width (x : s.total.Flag) (c : ι → ℝ) :
    s.widen.width x c = s.width x (fun i => c i) := by
  rw [width, width, widen_chargeFlag, widen_chargeFlag]
  rfl

theorem widen_dispSign (x : s.total.Flag) (a : ι → ZMod 2) :
    s.widen.dispSign x a = s.dispSign x (fun i => a i) := by
  rw [dispSign, dispSign, widen_diagSign]
  rfl

end Sheet.Stack

namespace PermObj

variable [C.Length] [C.Complete]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (π : ι → Equiv.Perm I) (F : s.total.Flag)

theorem widen_pooledWidth (n : ℕ) :
    (mk s.widen π F).pooledWidth n = (mk s (fun i => π i) F).pooledWidth n := by
  simp only [pooledWidth, Sheet.Stack.widen_width]

theorem widen_dispersion :
    (mk s.widen π F).dispersion = (mk s (fun i => π i) F).dispersion := by
  simp only [dispersion, Sheet.Stack.widen_dispSign]

theorem widen_goodWidth (K γ : ℝ) (n : ℕ) :
    (mk s.widen π F).GoodWidth K γ n ↔ (mk s (fun i => π i) F).GoodWidth K γ n := by
  constructor
  · intro h
    exact ⟨h.pos, h.simple, h.bound,
      (widen_dispersion ..).symm.le.trans h.dispersion_le,
      h.width_ge.trans (widen_pooledWidth ..).le⟩
  · intro h
    exact ⟨h.pos, h.simple, h.bound,
      (widen_dispersion ..).le.trans h.dispersion_le,
      h.width_ge.trans (widen_pooledWidth ..).symm.le⟩

end PermObj
end OAI.NumberTheory.BSD.RADCOM
