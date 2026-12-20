module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Spectator
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle

/-! The spectator trick for lifting label actions. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}

structure Refines (c : CalBase D a I Z) (l : c.FineLabel) : Prop where
  fst : l.fst = c.Y
  splits : c.R.Splits l.snd

variable [D.Core]

open Label

theorem refines (hc : c.Good s) {K : Label c.B.End (Rot a)} (h : c.R.Splits K) :
    ∃ l, c.Refines l ∧ l.snd = K := by
  have cm : c.Y.Commutes K := by
    rw [commutes_iff]
    intro S T
    apply Arr.commute_of_pad (c.Y.on_proj S) (K.on_proj T) hc.pos
    rw [← proj_tensorRight, ← proj_tensorRight]
    exact (EndClosed.comm _).recover h
      ((commutes_iff _ _).mp hc.comm_1.symm S)
      ((commutes_iff _ _).mp (c.Y.commutes_cylinders K) S) T
  exact ⟨_,⟨fst_pair cm, by rw [snd_pair cm]; exact h⟩, snd_pair cm⟩

namespace Refines

variable {l : c.FineLabel} (h : c.Refines l)
include h

theorem coarse : (l.tensor l).map c.S.rough = c.coarse := by
  symm
  apply Label.pair_eq
  · rw [Label.fst, map_map _ measurable_fst c.S.measurable_rough, ← h.fst]
    exact map_tensor _ _ measurable_fst measurable_fst
  · have prod := (splits_iff ..).mp h.splits
    rw [Label.inv, map_tensorRight _ _ measurable_inv] at prod
    have k : l.map (Prod.snd)⁻¹ = l.snd.map (fun x => x⁻¹) :=
      (l.map_map measurable_inv measurable_snd).symm
    have e := map_tensor l l measurable_snd.inv measurable_snd
    rw [Label.snd, map_map _ measurable_snd c.S.measurable_rough]
    refine (map_map _ measurable_mul (measurable_snd.inv.prodMap measurable_snd)).symm.trans ?_
    rw [e, k]
    exact prod.map_eq (fst_tensor ..) (snd_tensor ..)

omit [D.Core] in
theorem first {P : D.G.Arr → Prop} (cl : EndClosed P)
    (y : ∀ J, P ((c.Y.tensorRight c.B).proj J))
    (r : ∀ J, P (c.R.proj J))
    (k : ∀ J, P ((l.snd.tensorLeft c.B).proj J)) :
    ∀ J, P ((l.tensorRight c.B).proj J) := by
  apply cl.prod
  · rw [Label.fst, map_tensorRight _ _ measurable_fst, ← Label.fst, h.fst]
    exact y
  · rw [Label.snd, map_tensorRight _ _ measurable_snd, ← Label.snd]
    exact cl.recover h.splits r k

open LineAction

variable [TensorPressureTheory] (hc : c.Good s)
  (i : ∀ J, D.Integral c.N c.N (l.snd.proj J))
include hc i

theorem unary (ρ) : ∀ J, (c.F ρ).Acts (l.proj J) := by
  refine closed_acts _ |>.prod l (by rw [h.fst]; exact hc.Y_acts ρ) fun J => ?_
  apply acts_descend (hc.ex ρ) (hc.over ρ) hc.neutral.bundle hc.gen hc.pos (l.snd.on_proj J)
  rw [← proj_tensorRight]
  refine (closed_acts _).recover h.splits (hc.R_acts_amp ρ) (fun T => ?_) J
  rw [proj_tensorLeft]
  exact spectator_acts (hc.ex ρ) (hc.over ρ) (i T)

private theorem second (ρ τ J) :
    (c.G ρ τ).Compat (c.γ ρ τ) ((l.snd.tensorLeft c.B).proj J) := by
  have o := hc.over_pair ρ τ
  have t := (hc.product ρ τ).eta_on o (hc.over ρ) (hc.over τ)
  apply compat_descend (hc.ex_pair ρ τ) o t hc.neutral.bundle hc.gen hc.pos (on_proj ..)
  rw [proj_tensorLeft, mul_assoc, ← proj_tensorRight, ← proj_tensorLeft]
  refine (closed_compat ..).recover
    (IsProd.tensorLeft h.splits c.B) (hc.R_compat_amp ρ τ) (fun S => ?_) J
  rw [proj_tensorLeft, proj_tensorLeft, ← mul_assoc, ← Ob.id_mul]
  exact spectator_compat (hc.ex_pair ρ τ) o t (i S)

theorem pair (ρ τ) :
    ∀ J, (c.G ρ τ).Compat (c.γ ρ τ) ((l.tensor l).proj J) := by
  have sec := h.second hc i ρ τ
  have cl := closed_compat (c.G ρ τ) (c.γ ρ τ)
  apply cl.prod
  · rw [fst_tensor]
    exact h.first cl (hc.Y_compat_1 ρ τ) (hc.R_compat ρ τ) sec
  · rw [snd_tensor]
    apply cl.prod
    · rw [Label.fst, map_tensorLeft _ _ measurable_fst, ← Label.fst, h.fst]
      exact hc.Y_compat_2 ρ τ
    · rw [Label.snd, map_tensorLeft _ _ measurable_snd]
      exact sec

theorem fineAction : c.FineAction l :=
  ⟨h.fst, h.coarse, h.unary hc i, h.pair hc i⟩

end Refines
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
