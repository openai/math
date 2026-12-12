module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Shifts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GraphClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Filtration shifts via tensor products and duals
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open MatrixApprox

variable {K : Type} [Field K]

lemma ev_PUnit :
    matEv Unit K = basisMap K (Equiv.punitProd Unit) := by
  ext _ ⟨_,_⟩
  simp [matEv, matCoev, basisMap_apply]

lemma tintor {I : Type} [Fintype I] [DecidableEq I] {F : ModuleFlag K I}
    (anti : Antitone F) (d : ℤ) :
    (F.tensor (ModuleFlag.jump d)).map (basisMap K (Equiv.prodPUnit I)) = F.shift d := by
  change (F.tensor (ModuleFlag.jump d)).map
    (basisMap K ((Equiv.punitProd I) ∘ (Equiv.prodComm I Unit))) = _
  rw [basisMap_comp, ModuleFlag.map_mul_mat, ModuleFlag.tensor_swap, ModuleFlag.jump_tensor anti]

namespace FlagCategory

variable {C : FlagCategory K} {I : Type} [DecidableEq I] [Fintype I]

private lemma lr_diff {a b : ℤ}
    (h : C.LR C.unit (ModuleFlag.jump a)) (h' : C.LR C.unit (ModuleFlag.jump b)) :
    C.LR C.unit (ModuleFlag.jump (a-b)) := by
  have hep := C.map_ev C.unit
  rw [ev_PUnit] at hep
  have g := C.lr_map hep (mbij_basisMap _).2 (C.lr_tensor h (C.lr_dual h'))
  rwa [castL, basisMap_map, dualF_jump, ModuleFlag.jump_tensor (ModuleFlag.jump_good _).anti,
       ModuleFlag.shift_jump, add_comm, ← sub_eq_add_neg] at g

lemma lr_jumps (rich : C.Rich) (a : ℤ) : C.LR C.unit (ModuleFlag.jump a) := by
  unfold Rich at rich
  obtain ⟨b,hb,e⟩ := rich.onto 1
  have nb : b ≠ 0 := by rintro rfl; simp at e
  have nz : algebraMap K⟦X⟧ K⸨X⸩ b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr nb
  have one : C.LR C.unit (ModuleFlag.jump 1) := by
    have h := C.lr_map (C.map_snd C.unit C.unit) msurj_matSnd
      (show C.LR _ (ModuleFlag.graph b) from hb)
    rwa [castL, map_matSnd, ModuleFlag.graph_map (a := b) nz] at h
  induction a using Int.induction_on with
  | zero => exact C.lr_unit
  | pred _ ih => exact lr_diff ih one
  | succ _ ih => simpa using lr_diff ih (lr_diff C.lr_unit one)

lemma lr_shift (rich : C.Rich) {X : C.Obj I} {F} (h : C.LR X F) (d : ℤ) :
    C.LR X (F.shift d) := by
  have g := C.lr_map (C.map_unitor X) (mbij_basisMap _).2
    (C.lr_tensor (lr_jumps rich d) h)
  rwa [castL, basisMap_map, ModuleFlag.jump_tensor (C.lr_good h).anti] at g

variable [CharZero K]

namespace FlagObject

lemma Test.shift (rich : C.Rich) {X : C.FlagObject I} {F} (h : X.Test F) (d : ℤ) :
    X.Test (F.shift d) := by
  refine ⟨lr_shift rich h.1 d, fun D i v hv => ?_⟩
  rw [ModuleFlag.shift, sub_right_comm]
  exact h.2 D _ _ hv

lemma test_high (X : C.FlagObject I) (rich : C.Rich) (i : ℤ) : ∃ F, X.Test F ∧ F i = ⊤ := by
  obtain ⟨F,h⟩ := X.hasTest
  obtain ⟨a,e⟩ := h.good.top
  exact ⟨_,h.shift rich (i-a),by rw [ModuleFlag.shift, sub_sub_cancel, e]⟩

lemma cr_high (X : C.FlagObject I) (rich : C.Rich) (i : ℤ) : ∃ F, C.CR X.obj F ∧ F i = ⊤ := by
  obtain ⟨F,h,e⟩ := X.test_high rich i
  exact ⟨_,C.cr_sp h.1,ModuleFlag.sp_top e⟩

lemma cr_low (X : C.FlagObject I) (rich : C.Rich) (i : ℤ) : ∃ F, C.CR X.obj F ∧ F i = ⊥ := by
  obtain ⟨F,h⟩ := X.hasTest
  obtain ⟨a,e⟩ := h.good.bot
  exact ⟨_,C.cr_sp (h.shift rich (i-a)).1, ModuleFlag.sp_bot (by rw [ModuleFlag.shift, sub_sub_cancel, e])⟩

end FlagObject
end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
