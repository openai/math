module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Forms on raw frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

namespace Raw

variable {A C : ∀ i, (R i).Bundle}
  (x : Raw l (fun i => (A i).gen) X)
  (y : Raw l (fun i => (C i).gen) Y)
  (u : UI U A) (v : UI U C)

/-- The form represented by a family, in given frame. -/
def form : Form X :=
  (s.bundle (l.bundle u)).form.reframe ((l.iso u).trans x.iso)

theorem via_form (i : IsoA X Y) : (x.via i).form u = (x.form u).reframe i := by
  rw [form,form,← Form.reframe_trans,IsoA.trans_assoc]; rfl

theorem via_form_iff (i : IsoA X Y) {M : Form Y} :
    (x.via i).form u = M ↔ x.form u = M.reframe i.symm := by
  rw [via_form,Form.reframe_eq_iff_reframe_symm,eq_comm]

private theorem bridge_iso {B : T.Bundle} (b : Bridge l.pass A B) :
    (l.iso b.ui).trans b.raw.iso = s.g.iso ((l.bundle b.ui).mapIso B b.iso) := by
  have e : b.right.hom = (l.bundle b.ui).map B b.iso.hom :=
    congrArg (β := Mor (l.bundle b.ui).gen B.gen)
      (fun i => ({ l.bundle b.ui with iso := i } : T.Bundle).map B b.iso.hom)
      (Map.id_bundle_iso _)
  apply IsoA.ext
  change b.left.hom ≫ₐ b.left.inv ≫ₐ s.g.map b.right.hom = _
  rw [e,IsoA.hom_inv_seq]; rfl

theorem bridge {B : T.Bundle} (b : Bridge l.pass A B) :
    b.raw.form b.ui = s.form B.form := by
  rw [form,bridge_iso,← s.form_bundle,← s.form_reframe,Bundle.reframe_mapIso]

theorem exists_bridge {B : T.Bundle} (x : Raw l (fun i => (A i).gen) (s.g B.gen))
    (u : UI U A) (h : x.form u = s.form B.form) :
    ∃ b : Bridge l.pass A B, b.raw = x := by
  rw [s.form_bundle] at h
  obtain ⟨e,he⟩ := (L.reframe_genForm_eq_iff (A := s.bundle (l.bundle u))
    (B := s.bundle B) ((l.iso u).trans x.iso)).mp h
  let j : IsoA (s.c (l.bundle u).obj) (s.c B.obj) := L.obj.iso e
  let b : Bridge l.pass A B := ⟨u,l.same.full.preimageIso l.same.faithful j⟩
  have hj : s.c.map b.iso.hom = j.hom := l.same.full.map_preimageIso_hom l.same.faithful _
  refine ⟨b,ext (IsoA.ext ?_)⟩
  apply (l.iso u).hom_isIso.cancel_left.mp
  change ((l.iso b.ui).trans b.raw.iso).hom = ((l.iso u).trans x.iso).hom
  rw [← he,bridge_iso]
  change s.g.map ((l.bundle u).map B b.iso.hom) = _
  rw [← s.bundle_map,hj]; rfl

include u in
theorem covered :
    ∃ (B : T.Bundle) (b : Bridge l.pass A B) (i : IsoA (s.g B.gen) X), b.raw.via i = x :=
  ⟨_,l.bridge u,(l.bridge u).raw.iso.symm.trans x.iso,
    ext (IsoA.ext ((l.bridge u).raw.iso.hom_inv_seq _))⟩

theorem unit_form : (unit l).form l.closed.unit = L.unit.form := by
  have h := bridge l.pass.unit
  rw [Bridge.unit_raw,s.form_unit,via_form_iff,← Form.reframe_trans] at h
  erw [IsoA.self_trans_symm,Form.reframe_refl] at h
  exact h

theorem tensor_form :
    (x.tensor y).form (l.closed.tensor u v) = (x.form u).tensor (y.form v) := by
  obtain ⟨B,b,i,rfl⟩ := x.covered u
  obtain ⟨D,d,j,rfl⟩ := y.covered v
  have h := bridge (b.tensor d)
  rw [Bridge.tensor_raw,← Bundle.tensor_form,s.form_tensor,
    via_form_iff,← Form.reframe_trans] at h
  erw [IsoA.self_trans_symm,Form.reframe_refl] at h
  rw [← via_tensor,via_form,via_form,via_form,bridge,bridge,Form.tensor_reframe]
  exact congrArg (Form.reframe · _) h

theorem bip_form :
    (x.bip y).form (l.closed.bip u v) = (x.form u).bip (y.form v) := by
  obtain ⟨B,b,i,rfl⟩ := x.covered u
  obtain ⟨D,d,j,rfl⟩ := y.covered v
  have h := bridge (b.bip d)
  rw [Bridge.bip_raw,← Bundle.bip_form, via_form_iff,IsoA.symm_symm,s.form_bip] at h
  rw [← via_bip,via_form,via_form,via_form,bridge,bridge,Form.bip_reframe,h]

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.mor_isIso
    {p : Passage U R T} {B D : T.Bundle}
    (b : Bridge p A B) (d : Bridge p C D)
    (f : ∀ i, Mor (A i).obj (C i).obj) (h : ∀ᶠ i in U.f, (f i).IsIso) :
    (b.mor d f).IsIso := by
  classical
  let g (i) := if e : (f i).IsIso then e.iso.inv else 0
  refine ⟨d.mor b g,?_,?_⟩
  · rw [← Bridge.mor_seq,← b.mor_aid]
    apply b.mor_congr
    filter_upwards [h] with i hi
    rw [show g i = _ from dite_eq_left hi]; exact hi.iso.hom_inv
  · rw [← Bridge.mor_seq,← d.mor_aid]
    apply d.mor_congr
    filter_upwards [h] with i hi
    rw [show g i = _ from dite_eq_left hi]; exact hi.iso.inv_hom

/-- Family-isomorphic representatives determine the same form. -/
theorem form_iso (f : ∀ i, Mor (A i).obj (C i).obj) (h : ∀ᶠ i in U.f, (f i).IsIso)
    (e : IsoA X Y) (he : x.map y (fun i => (A i).map (C i) (f i)) = e.hom) :
    (x.form u).reframe e = y.form v := by
  obtain ⟨B,b,i,rfl⟩ := x.covered u
  obtain ⟨D,d,j,rfl⟩ := y.covered v
  rw [via_form,via_form,bridge,bridge]
  rw [via_map,b.raw_mor] at he

  have he' : i.trans e =
      (s.g.iso (B.mapIso D (b.mor_isIso d f h).iso)).trans j :=
    IsoA.ext (i.hom_seq_eq_iff.mpr he.symm)
  rw [← Form.reframe_trans,he',Form.reframe_trans,← s.form_reframe,Bundle.reframe_mapIso]

end Raw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
