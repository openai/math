module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Matching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Laden

/-! # Lease-derived load isomorphism -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle Emission DG Cache Pane Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {F G : Face} {m : L.Records} {h : Perch x U F G m}
    {M : Type}
variable [GeneralizedBooleanAlgebra M] {c : Trolley h M}
    {op : Nick M h.X h.X} {q : Tint c}

abbrev cargo (q : Tint c) := (x.machine m).value (c.wy q.val)

structure Tandem (q : Tint c) (op : Nick M h.X h.X) where
  rent : Match q op
  hinge : Hinged h.hedgeX (x.viewer m)
  graft : Graft h.hedgeX (cargo q)

namespace Tandem
variable (t : Tandem q op)

def yoke : Yoke h.hedgeX (x.viewer m) where
  d := cargo q
  graft := t.graft
  hinge := t.hinge
  here v := (t.rent.lease v).here

abbrev loan (v : h.seed) :
    op.src.h.obj ((J h).obj v) ≅ print h (t.yoke.L v) :=
  (t.rent.lease v).iso

lemma move {v w : h.seed} (f : h.Edge v w) :
    op.src.h.map ((J h).map (catchEdge v w f)) ≫ (t.loan w).hom =
      (t.loan v).hom ≫ stamp h (v := t.yoke.L v) (w := t.yoke.L w) (t.yoke.graft.drag f) := by
  obtain ⟨g,hg,e⟩ := t.rent.move f
  have eq : g = t.yoke.graft.drag f := by
    exact Hedge.Arrow.ext hg
  subst g
  exact e

omit [Serre.Available] [GeneralizedBooleanAlgebra M] in
lemma zip {C : Type} [Category.{0} C] {a b c x y z : C}
    (i : a ≅ c) (j : b ≅ c) (k : x ≅ z) (l : y ≅ z)
    {f : a ⟶ x} {g : b ⟶ y} {h : c ⟶ z}
    (e : f ≫ k.hom = i.hom ≫ h) (e' : g ≫ l.hom = j.hom ≫ h) :
    f ≫ (k ≪≫ l.symm).hom = (i ≪≫ j.symm).hom ≫ g := by
  rw [← cancel_mono l.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    e, e', Iso.inv_hom_id_assoc]

def laden (r : Read h) : Laden t.yoke (J h) op.src.h where
  iso v := t.loan v ≪≫ (r.snap (t.yoke.L v)).symm
  natural v w f :=
    zip (t.loan v) (r.snap (t.yoke.L v)) (t.loan w) (r.snap (t.yoke.L w))
      (t.move f)
      (r.arrow (v := t.yoke.L v) (w := t.yoke.L w) (t.yoke.graft.drag f))

end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
