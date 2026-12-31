module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Lease
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PaySrc

/-! Slide a lease along a row payment. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache DG.Brand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
variable {t : Trolley h M} {v : h.seed} {p : h.tX.Packet}

lemma slide {r s w} (l : t.LeaseY v p s) (e : PaySrc r s w) :
    ∃ l' : t.LeaseY v p r, sig l'.iso = w * sig l.iso := by
  obtain ⟨a,rfl⟩ := e
  refine ⟨⟨l.here,Row.srcIso a ≪≫ l.iso,?_⟩,sig_trans _ _⟩
  intro q k
  obtain ⟨live,pay⟩ := l.earns q k
  refine ⟨live,fun D h e => ?_⟩
  obtain ⟨i,g⟩ := pay D h e
  refine ⟨Row.mapIso a _ ≪≫ i,?_⟩
  rw [Iso.trans_hom,Row.comp_src,g,Iso.trans_hom,Functor.map_comp,Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
