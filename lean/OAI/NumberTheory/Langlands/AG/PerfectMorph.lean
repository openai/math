module

public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
public import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QuasiCompact

/-! # Topological properties of perfected morphisms -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
    {X Y : Space k} {f : X ⟶ Y}

lemma PerfectEquiv.isQuasiCompact (h : PerfectEquiv p f)
    (q : IsQuasiCompact Y) : IsQuasiCompact X := by
  obtain ⟨ι, fi, A, y, c⟩ := q
  choose B pB φ hh using fun i => exists_perfect_homeomorph p (A i)
  choose x hx using fun i => (h (B i)).surjective (Y.map (φ i) (y i))
  refine ⟨ι, fi, B, x, fun t => ?_⟩
  obtain ⟨i,r,e⟩ := c (ptMap f t)
  obtain ⟨s,rfl⟩ := (hh i).surjective r
  exact ⟨i,s,h.isHomeomorph.injective (by rw [ptMap_point,hx,point_map,e])⟩

lemma PerfectEquiv.quasiCompact (h : PerfectEquiv p f) : QuasiCompact f :=
  fun _ _ _ _ _ s => (h.base s).isQuasiCompact (IsAffine.spec _).isQuasiCompact

lemma PerfectEquiv.universallyClosed (h : PerfectEquiv p f) : UniversallyClosed f :=
  fun _ _ _ _ _ s => (h.base s).isHomeomorph.isClosedMap

variable (p) [PerfectRing k p]

lemma PerfectEquiv.perfection_lift (f : X ⟶ Y) :
    PerfectEquiv p (pb.lift (perfection.proj ..) (f.perfection p)
      (f.perfection_proj p).symm) :=
  .of_comp_right (.proj p X) ((PerfectEquiv.proj p Y).base (pb.isPullback ..).flip)

lemma UniversallyClosed.perfection (h : UniversallyClosed f) :
    UniversallyClosed (f.perfection p) :=
  (PerfectEquiv.perfection_lift p f).universallyClosed.comp (h.base (pb.isPullback ..))

lemma QuasiCompact.perfection (h : QuasiCompact f) : QuasiCompact (f.perfection p) :=
  (PerfectEquiv.perfection_lift p f).quasiCompact.comp (h.base (pb.isPullback ..))

end OAI.NumberTheory.Langlands.AG
