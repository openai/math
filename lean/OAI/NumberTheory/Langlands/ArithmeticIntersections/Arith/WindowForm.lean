module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Corollaries
import OAI.NumberTheory.Langlands.Port.PortGrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder

/-! # Balanced descent of windows via descent of forms -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

variable (v : R.Place) (a b : ℝ)

private theorem grow_cyl (X Y : R.B) (p : (v.redPP a b).pred X) :
    (v.grow a b (X ⊗ₒ Y) ((v.redTensor a b).cyl Y p)).form =
      (v.grow a b X p).form.tensor (Bundle.form Y) := by
  have h := (Port.inl X Y).lat_grow a b p
  erw [Port.lat_inl,TensorPP.port_inl] at h
  exact congrArg Lat.form h.symm

private theorem reframe_swap (X Y : R.B) :
    R.gen.iso (spectatorSwap X Y Y) = spectatorSwap (R.gen X) (R.gen Y) (R.gen Y) := by
  apply IsoA.ext
  simp [spectatorSwap,IsoA.tensor]


private theorem replica_grow (X Y : R.B) (p : (v.redPP a b).pred (X ⊗ₒ Y))
    (hp : (v.redTensor a b).cyl12 Y p = (v.redTensor a b).cyl13 Y p) :
    ReplicaForm (Bundle.form Y) (v.grow a b (X ⊗ₒ Y) p).form := by
  let q := (v.redTensor a b).cyl Y p
  let e := spectatorSwap X Y Y
  have h : (v.redPP a b).map e.hom q = q := by
    unfold e spectatorSwap
    unfold TensorPP.cyl13 TensorPP.cyl12 at hp
    erw [IsoA.trans_hom,IsoA.trans_hom, PP.map_seq, PP.map_seq, ← hp]
    exact (v.redPP a b).map_inv_hom _ _
  have k : (v.redPP a b).map e.inv q = q :=
    (congrArg _ h.symm).trans ((v.redPP a b).map_inv_hom ..)
  erw [ReplicaForm, ← grow_cyl, ← reframe_swap, Form.reframe_eq_iff]
  exact ⟨(v.integral_grow_iff a b _ _ e.hom ..).mpr h.le,
         (v.integral_grow_iff a b _ _ e.inv ..).mpr k.le⟩

end Place

set_option backward.isDefEq.respectTransparency.types false in
public theorem DescendsForms.windowExact [FormScales R] (h : R.DescendsForms) :
    R.WindowExact := by
  intro v a b _ X Y hn hr p hp
  let l := v.scalarLat X (min a b)
  let u := v.scalarLat X b
  let y := v.grow a b (X ⊗ₒ Y) p
  have r := v.replica_grow a b X Y p hp
  have eqn (t) : (v.scalarLat X t).form.tensor (Bundle.form Y) =
      (v.scalarLat (X ⊗ₒ Y) t).form := by
    erw [Place.form_scalarLat,Form.shift_tensor,Bundle.tensor_form]
    rfl
  have lo : l.form.tensor (Bundle.form Y) ≤ y.form := by
    rw [eqn]
    exact v.grow_lower a b (X ⊗ₒ Y) p
  have hi : y.form ≤ u.form.tensor (Bundle.form Y) := by
    rw [eqn]
    exact v.grow_upper a b (X ⊗ₒ Y) p
  obtain ⟨M,⟨ml,mu,e⟩,_⟩ := h.interval Y hn hr _ _ _ lo hi r
  let z : v.Lat X := ⟨M, min a b,b,ml,mu⟩
  obtain ⟨x,hx⟩ := (v.growEquiv a b X).surjective ⟨z,ml,mu⟩
  have hx' : (v.grow a b X x).form = M :=
    congrArg Place.Lat.form (congrArg Subtype.val hx)
  refine ⟨x,v.grow_injective a b (X ⊗ₒ Y) (Place.Lat.form_injective ?_)⟩
  rw [Place.grow_cyl,hx']
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
