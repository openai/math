module

public import OAI.GeometricTopology.TorusInsertion.BoundaryGluing

namespace OAI

@[expose] public section

/-! Gluing local replacements with compatible boundary markings. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision
open TorusEmbedding (circleEquiv squareHomeomorph)
open DifferentialTopology
open DifferentialTopology.Handles (HandleSites ScaledDisk TorusFactor puncturedTorus puncturedTorus_subset_chart diskInTorus)
open scoped CircleHomeomorphism

variable {C : HandleSites} {δ ρ : ℝ} {s : ValidScales δ ρ} {f : angleMaps C}

structure LocalReplacements (s : ValidScales δ ρ) (f : angleMaps C) where
   localReplacements : C.sites → TorusReplacement TorusFactor
   markings : C.sites → BoundaryMarkings TorusFactor
   mark_eq_id (p) : (markings p).outerLongitude = Homeomorph.refl _
   identifications (p : C.sites) : CompactGraph (localReplacements p).drilledTorus (localBoundary s f p)
   outer_boundary (p : C.sites) x y :
     (identifications p).rel (circlePoint ((markings p).outerMeridian x), (markings p).outerLongitude y) (diskInTorus (circleEquiv x).val, y)
   child_boundary (p : C.sites) (r : TorusFactor) x y :
     (identifications p).rel ((localReplacements p).e r (circlePoint ((markings p).innerMeridian r x), (markings p).innerLongitude r y))
       (twistedChildChart s (f p) r x (circleEquiv y).val)

namespace LocalReplacements
variable (A : LocalReplacements s f)
def o := fun p => (A.markings p).outerMeridian
def localDrilledTorus (p : C.sites) :=
    (parentReplacement A.o).e p '' (A.localReplacements p).drilledTorus
def localAttachment (s : ValidScales δ ρ) (f : angleMaps C) (p : C.sites) :=
    insertionChart p '' localBoundary s f p

-- transform base

def sub (p : C.sites) : CompactGraph (A.localDrilledTorus p) (localAttachment s f p) :=
  (CompactGraph.ofInjection (A.identifications p).dom_compact ((parentReplacement A.o).e p)
   (((parentReplacement A.o).cont p).mono sdiff_subset) rfl
   (((parentReplacement A.o).inj p).mono sdiff_subset)).symm.trans
    ((A.identifications p).trans (CompactGraph.ofInjection (A.identifications p).ran_compact (insertionChart p)
      ((hike_cont _).mono (boundary_subset s f p)) rfl
      (fun _ d _ m v => (hike_thin (boundary_subset s f p d) (boundary_subset s f p m) v).2)))

lemma move {p : C.sites} {x : OpenSolidTorus} {y : modelSpace} (k : (A.identifications p).rel x y) :
    (A.sub p).rel ((parentReplacement A.o).e p x) (insertionChart p y) :=
   ⟨x, ⟨_, (A.identifications p).mem_source k, rfl, rfl⟩, y, k, _, (A.identifications p).mem_target k, rfl, rfl⟩

lemma localGraph_boundary (p : C.sites) (x y) :
   (A.sub p).rel (parentBoundary A.o p x y) (childBoundaryPoint p x y) := by
  have m := A.outer_boundary p x y
  rw[A.mark_eq_id] at m
  have q := A.move m
  rwa [childBoundaryPoint, C.circle_identification p.prop (circleEquiv x).prop]

lemma parentGraph_agrees (p) :
  (parentGraph A.o).Agrees (A.sub p) := by
 intro x g y l a d
 constructor <;> rintro rfl

 · have t := (A.sub p).mem_source d
   obtain ⟨v, w, rfl⟩ := has_gate (p := p) A.o ((parentGraph A.o).mem_source a)
     (image_mono sdiff_subset t)
   exact ((parentGraph _).unique_right a (child_boundary_map ..)).trans ((A.sub p).unique_right (A.localGraph_boundary p v w) d)
 have t : g ∈ insertionChart p '' localBoundary s f p := (A.sub p).mem_target d
 obtain ⟨v, w, rfl⟩ := has_tab ((parentGraph A.o).mem_target a) (image_mono (boundary_subset s f p) t)
 exact ((parentGraph _).unique_left a (child_boundary_map _ p v w)).trans ((A.sub p).unique_left (A.localGraph_boundary p v w) d)

lemma localGraphs_agree (p q : C.sites) : (A.sub p).Agrees (A.sub q) := by
 rcases eq_or_ne p q with rfl|n
 · intro _ _ _ _ u v; exact (A.sub p).injective_iff u v
 intro x y g z a b
 constructor <;> rintro rfl
 · exact (disjoint_left.mp ((parentReplacement A.o).disjoint_images n)
      (image_mono sdiff_subset ((A.sub p).mem_source a))
      (image_mono sdiff_subset ((A.sub q).mem_source b))).elim
 obtain ⟨u, d, h⟩ := (A.sub p).mem_target a
 obtain ⟨v, k, w⟩ := (A.sub q).mem_target b
 exact (n (hike_thin (boundary_subset s f p d) (boundary_subset s f q k) (h.trans w.symm)).1).elim

def compositeReplacement := (parentReplacement A.o).compose A.localReplacements
def boundaryMarkings (R : CircleHomeomorphism) : BoundaryMarkings C.Outlet where
    outerMeridian := Homeomorph.refl _
    outerLongitude := R
    innerMeridian i := (A.markings i.1).innerMeridian i.2
    innerLongitude i := (A.markings i.1).innerLongitude i.2

lemma compatible_markings (R : CircleHomeomorphism) : MarkedReplacement
    (attachingMaps s f R) A.compositeReplacement (A.boundaryMarkings R) := by
 let d := CompactGraph.glueFamily finite_univ A.sub (fun _ _ _ _ => A.localGraphs_agree ..)
 let z := (parentGraph A.o).glueUnion d (by intro _ _ _ _ a b; obtain ⟨p, _, v⟩ := b; exact A.parentGraph_agrees p a v)
 refine ⟨z.cast ?_ ?_, ?_,?_⟩
 · rw [biUnion_univ]; exact ((parentReplacement A.o).drilledTorus_compose A.localReplacements).symm
 · rw [biUnion_univ]; exact (boundary_decomposition s f R).symm
 · intro x y
   exact Or.inl (outer_boundary_map A.o x (R y))
 intro i x y
 exact Or.inr ⟨i.1, trivial, A.move (A.child_boundary i.1 i.2 x y)⟩

end LocalReplacements

theorem exists_filling (s : ValidScales δ ρ) (f : angleMaps C)
   (v :∀ p, f p TorusFactor.second = 1) (t :∀ p, Continuous (f p TorusFactor.first))
   (u : Prop) (a : u →∀ p, f p TorusFactor.first = 1) (R : CircleHomeomorphism) :
    TiltData (attachingMaps s f R) u := by
 choose W m d y h using fun p => exists_marked_replacement s _ (v p) (t p)
 choose b g k using fun p => (d p).exists_marked_correspondence
 let A : LocalReplacements s f := ⟨W, m, y, b,
    fun p x z => by
       have q := g p x z
       change (b p).rel _ ((scales s).localParametrization none (circleEquiv x).val z) at q
       rw[leaves_in] at q; exact q, k⟩
 exact (A.compatible_markings R).tiltData (fun l =>
  (parentReplacement A.o).edgeAngles_and_charts_compose _ (fun _ _ => rfl) (fun p => h p (a l p)))

end GeometricTopology.TorusInsertion

end

end

end OAI
