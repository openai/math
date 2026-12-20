module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe

/-!
# Section test cuts

Curve `sec` and auxiliary surface `surfSec`. These are images of
sections of the family line after applying a gauged operator point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet C11EC AG

namespace GaugeOp

variable {C : Sheet} [C.Linear KB] {W : C.Ob}
variable {I : Type} [Fintype I] (P : GaugeOp W I)

def baseMat (t : I → Γ) : Matrix Unit Unit P.aff.Fn :=
  Matrix.of fun _ _ => P.base t

theorem baseMat_spec (t : I → Γ) : P.Frame (torLine t).bundle (P.baseMat t) :=
  show ((torLine t).pull P.y).bundle.Frame (P.baseMat t) from
    Line.Frame.bundle_iff.mpr (P.base_spec t)

section Eval
variable {J : Type} [Fintype J] {S : Type*}

/-- Gauged evaluation of maps into Poincaré lines, in columns.
`row x` has target `torLine (t x)`, `e` a frame on source bundle. -/
def gaugedMat (t : S → I → Γ) (e : Matrix J J P.aff.Fn)
    (row : S → Matrix Unit J (mp I).Fn) : Matrix S J W.End :=
  Matrix.of fun x j => P.gauge (t x) * P.mat e (P.baseMat (t x)) (row x) () j

def gaugedArr [Finite S] (t : S → I → Γ) (e : Matrix J J P.aff.Fn)
    (row : S → Matrix Unit J (mp I).Fn) : C.Arr :=
  W.opMat (P.gaugedMat t e row)

end Eval

section Curve

variable (a : I → Γ) (w : I → ℤ) (L : Line M) (q : ℤ) (S : Finset Γ)

def secArr : C.Arr :=
  P.gaugedArr (fun x : S => pathT a w x) (P.frame (pathVB a w L q)) (fun x => pathRow a w L q x)

/-- Matrix form of section tests on all sites. -/
def secMat : Matrix Γ (Fin q.toNat) W.End :=
  P.gaugedMat (pathT a w) (P.frame (pathVB a w L q)) (pathRow a w L q)

theorem secArr_eq :
    P.secArr a w L q S = W.opMat ((P.secMat a w L q).submatrix (fun x : S => x.val) id) := rfl

theorem secArr_on : P.secArr a w L q S :ₒ W.cols (Fin q.toNat) ⟶ W.cols S := ⟨rfl,rfl⟩

@[simp] theorem src_secArr : (P.secArr a w L q S).src = W.cols (Fin q.toNat) := rfl
@[simp] theorem tgt_secArr : (P.secArr a w L q S).tgt = W.cols S := rfl

/-- Curve section test cut. -/
def sec : C.Cut := (P.secArr a w L q S).im

theorem sec_le_full : P.sec a w L q S ≤ (W.cols S).full :=
  (P.secArr a w L q S).im_le_full

end Curve

section Surface

variable (P : GaugeOp W (Fin 2)) (L : Line surf) (B : BMat) (S : Finset Tor2)

def surfSecArr : C.Arr :=
  P.gaugedArr (fun x : S => x.val) (P.frame (surfVB L B)) (fun x => surfRow L B x)

theorem surfSecArr_on : P.surfSecArr L B S :ₒ W.cols (Fin B.det.toNat) ⟶ W.cols S :=
  ⟨rfl,rfl⟩

/-- Surface section test cut. -/
def surfSec : C.Cut := (P.surfSecArr L B S).im

theorem surfSec_le_full : P.surfSec L B S ≤ (W.cols S).full :=
  (P.surfSecArr L B S).im_le_full

end Surface

end GaugeOp
end OAI.NumberTheory.BSD.RADCOM.C11
