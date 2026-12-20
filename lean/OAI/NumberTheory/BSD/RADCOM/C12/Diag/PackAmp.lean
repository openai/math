module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnSide
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack

/-!
# Amplification of packs under product and re-part

For `Pack.amp`, the counterparts up to `Same` of the `Coh` bundle
amplification equalities in `OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp`. Other operations
(plus, shift) elsewhere: `OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet
universe u

variable [UPTheory] [Theory.{u}]
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L} {X Y : D.G.Ob}

theorem Isom.amp_repart {f : D.G.Arr} (h : P.Isom Q f)
    (p : Y.Col) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (P.amp (p.repart hf hi)).Same (Q.amp p) := by
  have hP := h.on.src.symm.trans hf.src
  have hQ := h.on.tgt.symm.trans hf.tgt
  refine (P.stable_amp _ hP).unique ?_
  exact (Q.stable_amp p hQ).repart (Y := fun _ => X) (f := fun _ => f)
    (he := fun i => (p.part i).symm ▸ hf) (hi := fun _ => hi) (fun _ => h)

variable (h : P.base = X) (k : Q.base = Y)
include h k

theorem amp_tensor (p : X.Col) (q : Y.Col) :
    ((P * Q).amp (p.tensor q)).Same (P.amp p * Q.amp q) := by
  apply (stable_amp _ _ (by rw [base_mul, h, k])).unique
  exact (P.stable_amp p h).tensor (Q.stable_amp q k)

theorem amp_tensorLeft (p : X.Col) :
    ((Q * P).amp (p.tensorLeft Y)).Same (Q * P.amp p) := by
  apply (stable_amp _ _ (by rw [base_mul, h, k])).unique
  exact (P.stable_amp p h).tensorLeft k

theorem amp_tensorRight (p : X.Col) :
    ((P * Q).amp (p.tensorRight Y)).Same (P.amp p * Q) := by
  apply (stable_amp _ _ (by rw [base_mul, h, k])).unique
  exact (P.stable_amp p h).tensorRight k

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
