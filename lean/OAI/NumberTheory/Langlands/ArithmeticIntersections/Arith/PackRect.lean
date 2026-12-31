module

public import OAI.NumberTheory.Langlands.ArrayRect
public import OAI.NumberTheory.Langlands.Port.PortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithmeticWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Window specialization of array rectangles

The specialization map on array predicates to a lattice-length window
commutes with passive extension and sends apart rectangles to rectangles.
"Rectangles" are the intrinsic array predicate rectangles; "apart"
means coming from the two sides of a tensor product decomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Packet
open scoped Ac

variable {R : Arith} {A B D : R.Bundle}
  (e : IsoA (A.inB ⊗ₒ B.inB) D.inB) {m n : Mat}

namespace ArithmeticIntersections.Arith.Bundle

/-- Identification: tensor of array bundles ≅ array bundle on product. -/
def packIso (m n : Mat) : IsoA ((A.array m).inB ⊗ₒ (B.array n).inB)
    (D.array (Mat.prod m n)).inB :=
  Mat.packIso A.arrays B.arrays D.arrays e m n

/-- Ports to the tensor product. -/
def packL : Port A.inB D.inB :=
  .mk _ e

/-- Right port. -/
def packR : Port B.inB D.inB :=
  .mk _ ((tBraid ..).trans e)

theorem pack_rect (x : A.arrayPP.pred m) (y : B.arrayPP.pred n) :
    D.arrayCut _ (D.arrayPP.rect ((packL e).arrayPP x) ((packR e).arrayPP y)) =
      (R.gen.map (packIso e m n).hom).push ((A.arrayCut _ x).tensor (B.arrayCut _ y)) := by
  have h := R.genTensor.arrayPort_rect A.arrays B.arrays D.arrays e
    (a := m) (b := n) x y
  erw [R.genTensor_rect] at h
  exact h

end ArithmeticIntersections.Arith.Bundle

namespace ArithmeticIntersections.Arith.Place

open Bundle

variable (v : R.Place) (a b : ℝ)

/-- Pane coordinates are definitionally ordinary reduction cuts. -/
def paneCut (A : R.Bundle) (m : Mat) :
    (v.pane a b A).pred m ≃o Sb (v.reduce a b (A.array m).obj) :=
  OrderIso.refl _

def panePort (p : Port A.inB B.inB) : (v.pane a b A).Hom (v.pane a b B) :=
  (v.redTensor a b).arrayPort A.arrays B.arrays p

theorem pane_rect (x : (v.pane a b A).pred m) (y : (v.pane a b B).pred n) :
    v.paneCut a b D _ ((v.pane a b D).rect
      (v.panePort a b (packL e) x)
      (v.panePort a b (packR e) y)) =
    ((v.reduce a b).map (R.obj.map (packIso e m n).hom)).push
      (v.lft a b (A.array m) (B.array n) (v.paneCut a b A m x) ⊓
       v.rgt a b (A.array m) (B.array n) (v.paneCut a b B n y)) := by
  rw [v.lft_eq, v.rgt_eq]
  exact (v.redTensor a b).arrayPort_rect A.arrays B.arrays D.arrays e
    (a := m) (b := n) x y

@[simp] theorem panePort_refl (x : (v.pane a b A).pred m) :
    v.panePort a b (Port.refl A.inB) x = x :=
  (congrArg (fun p => (v.redTensor a b).port p x) (Mat.liftPort_refl A.arrays m)).trans
    ((v.redTensor a b).port_refl _)

theorem panePort_trans (p : Port A.inB B.inB) (q : Port B.inB D.inB)
    (x : (v.pane a b A).pred m) :
    v.panePort a b (p.trans q) x = v.panePort a b q (v.panePort a b p x) :=
  (congrArg (fun r => (v.redTensor a b).port r x)
    (Mat.liftPort_trans A.arrays B.arrays D.arrays p q m)).trans
      ((v.redTensor a b).port_trans ..)

theorem panePort_apply (p : Port A.inB B.inB) (x : (v.pane a b A).pred m) :
    v.paneRead (v.panePort a b p x) =
      (v.redTensor a b).port (Mat.liftPort A.arrays B.arrays p m) (v.paneRead x) := rfl

theorem panePort_len_mk (Z : R.Bundle) (i : IsoA (A.inB ⊗ₒ Z.inB) B.inB)
    (x : (v.pane a b A).pred m) :
    (v.pane a b B).len (v.panePort a b (.mk _ i) x) =
      (v.pane a b A).len x * Z.rank := by
  erw [pane_len, panePort_apply, Mat.liftPort_mk, TensorPP.port_mk,
    RawPP.Length.map_iso_hom, mul_comm]
  exact v.len_lft a b (A.array m) Z x

theorem panePort_len_iso (i : IsoA A.inB B.inB) (x : (v.pane a b A).pred m) :
    (v.pane a b B).len (v.panePort a b (.ofIso i) x) = (v.pane a b A).len x := by
  erw [pane_len, panePort_apply, Mat.liftPort_ofIso, TensorPP.port_ofIso,
    RawPP.Length.map_iso_hom]
  rfl

end ArithmeticIntersections.Arith.Place

namespace ArithmeticIntersections.Arith.Specialization

open Bundle

variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)

/-- Pane specialization, definitionally the one in `arrayWindow`. -/
def paneSp (A : R.Bundle) (x : A.arrayPP.pred m) : (v.pane a b A).pred m :=
  s.ppSp a b (X := A.arrays m) x

theorem pack_ppSp_iso {X Y : R.B} (i : IsoA X Y) (x) :
    s.ppSp a b (R.gen.pp.map i.hom x) = (v.redPP a b).map i.hom (s.ppSp a b x) :=
  (s.spMap a b).sp_map_iso ..

theorem pack_ppSp_rect {X Y : R.B} (x : R.gen.pp.pred X) (y : R.gen.pp.pred Y) :
    s.ppSp a b (R.genTensor.rect x y) =
      (v.redTensor a b).rect (s.ppSp a b x) (s.ppSp a b y) := by
  rw [R.genTensor_rect]
  have h := s.sp_tensor a b X Y x y
  erw [v.lft_eq, v.rgt_eq] at h
  exact h

theorem pack_ppSp_port {X Y : R.B} (p : Port X Y) (x) :
    s.ppSp a b (R.genTensor.port p x) = (v.redTensor a b).port p (s.ppSp a b x) := by
  induction p with | mk Z u =>
  rw [TensorPP.port_mk, TensorPP.port_mk, s.pack_ppSp_iso,
    ← TensorPP.rect_top, s.pack_ppSp_rect, s.ppSp_top, TensorPP.rect_top]

theorem paneSp_port (p : Port A.inB B.inB) (x : A.arrayPP.pred m) :
    s.paneSp a b B (p.arrayPP x) = v.panePort a b p (s.paneSp a b A x) :=
  s.pack_ppSp_port _ _ (Mat.liftPort A.arrays B.arrays p m) _

theorem paneSp_rect (x : A.arrayPP.pred m) (y : B.arrayPP.pred n) :
    s.paneSp a b D (D.arrayPP.rect ((packL e).arrayPP x) ((packR e).arrayPP y)) =
      (v.pane a b D).rect
        (s.paneSp a b D ((packL e).arrayPP x))
        (s.paneSp a b D ((packR e).arrayPP y)) := by
  rw [s.paneSp_port, s.paneSp_port]
  refine (congrArg (s.ppSp a b) (R.genTensor.arrayPort_rect A.arrays B.arrays D.arrays e
    (a := m) (b := n) x y)).trans ?_
  erw [s.pack_ppSp_iso, s.pack_ppSp_rect]
  exact ((v.redTensor a b).arrayPort_rect A.arrays B.arrays D.arrays e
    (a := m) (b := n) _ _).symm

end ArithmeticIntersections.Arith.Specialization
end OAI.NumberTheory.Langlands
