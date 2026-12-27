module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiniteQi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Roof

/-!
Compactness of noetherian complexes.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory
variable {X Y : Land} {A : Box X} {B : Box Y} {i : ℤ}

/-- Any homogeneous arrow from a noetherian complex has
a noetherian roof. -/
theorem DNoeth.roof {C : Box X} (a : DNoeth A) {u : A ⟶ C} (d : Deg i u) :
    ∃ K : Box X, Noeth K ∧ ∃ (s : K.raw A) (t : K.raw C),
      s.QI 0 ∧ t.Closed i ∧ dcl s ≫ u = dcl t := by
  obtain ⟨L,s,t,qs,ct,e⟩ := d.exists_roof
  have := qs.iso
  obtain ⟨S,n,q⟩ := (a.of_iso (dcl s)).finite_qi
  refine ⟨_,n,_,_,qs.comp q,(ct.comp q.toClosed).cast (add_zero _),?_⟩
  rw [qs.toClosed.dcl_comp q.toClosed,Category.assoc,e,ct.dcl_comp q.toClosed]

theorem DNoeth.factor (a : DNoeth A) (f : X ⟶ Y)
    {u : A ⟶ pull f B} (d : Deg i u) :
    ∃ S : B.Sub, Noeth S.sub ∧ ∃ v : A ⟶ pull f S.sub,
      Deg i v ∧ v ≫ pb f (dcl S.ι) = u := by
  obtain ⟨K,n,s,t,qs,ct,e⟩ := a.roof d
  obtain ⟨S,m,w,cw,rfl⟩ := n.factor f ct
  have := qs.iso
  refine ⟨_,m,_,qs.toClosed.deg_dcl.inv₀.compL cw.deg_dcl,?_⟩
  rw [pb_dcl _ S.closed_ι.cyc,Category.assoc,
    ← (S.closed_ι.rp f).dcl_comp cw, ← e, IsIso.inv_hom_id_assoc]

theorem DNoeth.factor_id {C : Box X} (a : DNoeth A)
    {u : A ⟶ C} (d : Deg i u) :
    ∃ S : C.Sub, Noeth S.sub ∧ ∃ v : A ⟶ S.sub,
      Deg i v ∧ v ≫ dcl S.ι = u := by
  obtain ⟨S,n,v,dv,e⟩ := a.factor (B := C) (𝟙 X) d
  rw [id_pb] at e
  exact ⟨_,n,_,dv,e⟩

/-- Left adjoints, where defined, preserve noetherianity. -/
theorem Cocart.dNoeth {f : X ⟶ Y} {u : A ⟶ pull f B} (h : Cocart f u i)
    (a : DNoeth A) : DNoeth B := by
  obtain ⟨S,n,v,_,e⟩ := a.factor f h.deg
  apply n.derived.retract (j := h.desc v) (q := dcl S.ι)
  rw [← h.desc_natural, e, h.desc_self]

protected theorem DNoeth.left (a : DNoeth A) {f : X ⟶ Y} (hf : Et f) :
    DNoeth (left hf A) :=
  (cocartLeft hf A).dNoeth a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
