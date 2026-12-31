module

public import OAI.NumberTheory.Langlands.AG.Orbit.Free
public import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-!
# Using the thin support
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}


lemma lfp {U V : Space k} {I : QIdeal V} {f : U ⟶ V} (d : I.Defines f) (h : I.FG) :
    LocallyFinitePresentation f := by
  refine ⟨d.closedImm.affine.representable, ?_⟩
  intro A T i f' j sq
  obtain ⟨x,rfl⟩ : ∃ x, ofPoint x = j := ⟨_,ofPoint_app_id j⟩
  obtain ⟨_,φ,s,t⟩ := exists_quotient (I.val x)
  obtain ⟨_,q⟩ := d.exists_sq x φ s t
  have m : LocallyFinitePresentation (Spec.map φ) := locally_spec.mpr
    (RingHom.FinitePresentation.of_surjective _ s (t.symm ▸ h x))
  have e := ((OpenImm.of_isIso (sq.isoIsPullback _ _ q).hom).locally _).comp m
  simpa using e.onCharts

lemma compact {I : QIdeal X.space} (h : I.FG) : CompactSupport X I.vanishing :=
  ⟨I.isClosed_vanishing,fun _ x =>
    (PrimeSpectrum.isCompact_isOpen_iff_ideal.mpr ⟨_,h x,rfl⟩).1⟩

abbrev Nest.cut (X : Nest G) {U : Space k} (i : U ⟶ X.space) : Nest G :=
  ⟨_,_,_,(X.gd.restrictMap i).trans X.root⟩

def Nest.cutMap (X : Nest G) {U : Space k} (i : U ⟶ X.space) : X.cut i ⟶ X :=
  ⟨i,X.gd.restrictMap i,rfl,rfl⟩

variable {M : EQC G} {n : ℕ}

lemma meet (h : ((EQC.pull X.root).obj M).Spans n) : Nonempty (X ⟶ (frame M n).self) := by
  obtain ⟨s,hs⟩ := h
  let f : X.space ⟶ ((EQC.pull X.root).obj M).val.frames n := {
    app x := ⟨x,_,hs x⟩
    naturality {A B} φ x := QC.Frame.ext rfl fun i => by
      have e : (EQC.unit X.gd).val.map φ (x := x) rfl (1 : A) = (1 : B) := map_one φ.hom
      exact (congrArg ((s i).hom.app _) e.symm).trans ((s i).hom.naturality φ rfl (1 : A))
  }
  let g := f ≫ QC.framesPull X.base M.val n
  refine ⟨⟨g,enter _ X.root g rfl ?_,rfl,rfl⟩⟩
  intro A a _
  exact (M.framesGo_eq _ _ (GD.Edge.push ⟨rfl,rfl⟩ X.root)).trans
    (QC.Frame.ext rfl fun i => ((s i).app_act (a := a) ⟨rfl,rfl⟩ (1 : A)).symm)

lemma foundation (hx : RegAtlas X.space) (flat : Flat X.gd.src) (fin : M.val.IsFinite)
    (thin : X.gd.Thins u)
    (h : ((EQC.pull (X.cut (X.space.red u).ι).root).obj M).Spans n) :
    CompactSupport X u ∧ ∃ (S : Nest G) (i : S ⟶ X),
      WK.Ambient i.map u ∧ Nonempty (S ⟶ (frame M n).self) := by
  obtain ⟨I,j,m,rfl,s⟩ := thin ((EQC.pull X.root).obj M) (fin.pull X.base) n h
  exact ⟨compact m,_,X.cutMap I.zeros.ι,
    ⟨hx,flat,I.closedImm_zeros,lfp I.defines_zeros m,j.cart,I.defines_zeros.pt_range⟩,
    meet s⟩

end Orbit
end OAI.NumberTheory.Langlands.AG
