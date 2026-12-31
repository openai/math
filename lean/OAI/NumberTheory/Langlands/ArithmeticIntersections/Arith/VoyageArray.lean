module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Voyage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BridgeRep
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! # Array cut transport through voyages -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Packet
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Arith}

namespace Bridge

variable {R : I → Arith} {p : Passage U R S}
  {A B C : ∀ i, (R i).Bundle} {X Y Z : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y} {c : Bridge p C Z}
  {P : ∀ i, Port (A i).inB (B i).inB → Prop} {u : Port X.inB Y.inB}

private theorem Voyage.on_cut
    {f : ∀ i, (A i).Cut} {g : ∀ i, (B i).Cut} {x : X.Cut}
    (h : a.Voyage b P u) (t : a.Cut f x)
    (eq : ∀ᶠ i in U.f, ∀ r, P i r → (R i).genTensor.port r (f i) = g i) : b.Cut g (S.genTensor.port u x) := by
  obtain ⟨_,_,c,e,j,rfl,sj,hj⟩ := h
  have q := (a.tensor c).GenMor_mor b j
  unfold Sails at sj
  rw [sj] at q
  erw [TensorPP.port_mk, Arith.genTensor_cyl, ← Sb.tensor_top]
  refine (q.push (t.tensor c.Cut_top)).congr ?_
  filter_upwards [eq,hj] with i ei ri
  obtain ⟨_,z,k⟩ := ri
  rw [← k, ← ei _ z, TensorPP.port_mk, Arith.genTensor_cyl, ← Sb.tensor_top]
  rfl

variable [∀ i, Coherent (R i)]

theorem Voyage.array (h : a.Voyage b P u) (m : Mat) :
    (a.array m).Voyage (b.array m)
      (fun i r => ∃ z, P i z ∧ Mat.liftPort (A i).arrays (B i).arrays z m = r)
      (Mat.liftPort X.arrays Y.arrays u m) := by
  obtain ⟨C,Z,c,e,j,rfl,sj,hj⟩ := h
  let G i := (A i).arrays.seq (tRight (C i).inB)
  refine ⟨_,_,c,_,(fun i => Mat.lift (G i) (B i).arrays (j i) m),
    (Mat.liftPort_mk X.arrays Y.arrays e m).symm,?_,?_⟩
  · apply mor_array
    intro k
    have q : (a.array m).Sails a (fun i => (A i).arrays.map (Mat.pr k))
        (X.arrays.map (Mat.pr k)) := a.array_pr k
    have t := ((q.tensor c.sails_aid).seq sj).congr
      (Eventually.of_forall fun i => (Mat.lift_pr (G i) (B i).arrays (j i) k).symm)
    exact Eq.trans t (Mat.liftRight_pr X.arrays Y.arrays e k).symm
  · filter_upwards [hj] with i hi
    obtain ⟨_,z,k⟩ := hi
    rw [← k]
    exact ⟨_,⟨_,z,Mat.liftPort_mk ..⟩,rfl⟩

theorem Voyage.cut_array {m : Mat} {f : ∀ i, (A i).arrayPP.pred m}
    {g : ∀ i, (B i).arrayPP.pred m} {x : X.arrayPP.pred m}
    (h : a.Voyage b P u) (t : (a.array m).Cut f x)
    (eq : ∀ᶠ i in U.f, ∀ r, P i r → r.arrayPP (f i) = g i) :
    (b.array m).Cut g (u.arrayPP x) := by
  refine (h.array m).on_cut t ?_
  filter_upwards [eq] with i ei
  rintro _ ⟨_,z,rfl⟩
  exact ei _ z

theorem Voyage.array_cls
    {l : ALim U R (Map.id S)} {a : Bridge l.pass A X} {b : Bridge l.pass B Y}
    {m : Mat} {f : ∀ i, (A i).arrayPP.pred m} {g : ∀ i, (B i).arrayPP.pred m}
    (h : a.Voyage b P u) (eq : ∀ᶠ i in U.f, ∀ r, P i r → r.arrayPP (f i) = g i) :
    u.arrayPP (a.arrayUL.cls f) = b.arrayUL.cls g :=
  ((b.arrayUL_iff ..).mpr (h.cut_array ((a.arrayUL_iff ..).mp rfl) eq)).symm

end Bridge

variable {R : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}
  (d : Diagonal p m) {A B : R.Bundle}

theorem Diagonal.sails (f : Mor A.inB B.inB) :
    (d.bridge A).Sails (d.bridge B) (fun _ => f) (m.bundleT.map f) :=
  d.mor A B f

theorem Diagonal.voyage (r : Port A.inB B.inB) :
    (d.bridge A).Voyage (d.bridge B) (fun _ z => z = r) (r.map m.bundleT) := by
  obtain ⟨C,e,rfl⟩ := r.exists_mk
  rw [Port.map_mk]
  apply Bridge.Sails.voyage_mk
  have t : ((d.bridge A).tensor (d.bridge C)).Sails (d.bridge (A.tensor C)) (fun _ => aid _)
      (m.bundleT.mul A.inB C).hom := by
    erw [d.tensor]
    unfold Bridge.Sails
    erw [← Bridge.comp_hom, Bridge.comp_via]
    rfl
  exact (t.seq (d.sails e.hom)).congr (Eventually.of_forall fun _ => Mor.aid_seq _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
