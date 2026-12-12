import OAI.Geometry.Skein.WeightedTangle.RestrictedTransport
import OAI.Geometry.Skein.WeightedTangle.Subdivision

/-!
A resolution specifies a subdivision of each operation and the resulting resolved term. The unit
resolution preserves all marked inputs.
-/

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
variable {X : Labels} {R : Subdivision.LocalModels} {t : ∀ i, WeightedTangle.Site (L i)}
  {s : WeightedTangle.Site M}
variable {x : Term X True t s}

/-! Reindexing the slots of a term. -/

section replant
variable {K : Type} {U : K → Manifold.Collars.CollaredPiece 2} {b : I → K}

abbrev Box (X : Labels) := Σ a : BundledSite, ClosedTerm X True a.site

abbrev box (y : ClosedTerm X True s) : Box X := ⟨s.bundledSite, y⟩

private def localSystem (X : Labels) {a c : BundledSite} (e : a = c) :
    Context X True c.site a.site :=
  Eq.rec (motive := fun c _ => Context X True c.site a.site) (Context.id X _) e

private lemma localSystem_inputPlacement {a c : BundledSite} (e : a = c) :
    asInputPlacement ((localSystem X e).placements ()) = asInputPlacement
      (Manifold.Collars.OrientedEmbedding.refl _) := by
  cases e
  exact congrArg asInputPlacement (Context.id_e X _)

private lemma localSystem_plug {a c : BundledSite} (e : a = c)
    {y : ClosedTerm X True a.site} {z : ClosedTerm X True c.site} (h : box z = box y) :
    (localSystem X e).plug (fun _ => z) = y := by
  cases e
  cases h
  exact Context.fill_id _

private lemma localSystem_hasFiniteFibers {a c : BundledSite} (e : a = c) :
    (localSystem X e).HasFiniteFibers True := by
  cases e
  exact Term.HasFiniteFibers.id

private lemma localSystem_plot {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
    (pp : SitePlot s)
    (h : ∀ p, (s p).bundledSite = (t p).bundledSite) :
    TermPlot (L := fun _ => N) (s := s) (t := fun p _ => t p)
      (fun p => localSystem X (a := (s p).bundledSite) (c := (t p).bundledSite) (h p)) := by
  cases (show M = N from congrArg BundledSite.chamber (h P.point))
  cases funext fun p => BundledSite.same (h p)
  exact TermPlot.id _ pp

/-- Push a term along a bijection of the variables. -/
def renameInputs (x : Term X True t s) (u : ∀ k, WeightedTangle.Site (U k)) (hb : Bijective b)
    (h : ∀ i, (t i).bundledSite = (u (b i)).bundledSite) : Term X True u s :=
  x.splice u (forkSplit hb) (fun i => localSystem X (h i))

lemma inputPlacement_renameInputs (x : Term X True t s) (u : ∀ k, WeightedTangle.Site (U k))
    (hb : Bijective b)
    (h : ∀ i, (t i).bundledSite = (u (b i)).bundledSite) (i) :
    asInputPlacement ((renameInputs x u hb h).placements (b i)) = asInputPlacement
      (x.placements i) :=
  (congrArg asInputPlacement (x.splice_placements u (forkSplit hb) _ i ())).trans <|
    congrArg (InputPlacement.post · (x.placements i)) (localSystem_inputPlacement (h i))

lemma plug_renameInputs (x : Term X True t s) (u : ∀ k, WeightedTangle.Site (U k))
    (hb : Bijective b)
    (h : ∀ i, (t i).bundledSite = (u (b i)).bundledSite)
    (y : ∀ i, ClosedTerm X True (t i)) (z : ∀ k, ClosedTerm X True (u k))
    (e : ∀ i, box (z (b i)) = box (y i)) :
    (renameInputs x u hb h).plug z = x.plug y :=
  (x.plug_splice ..).trans <| congrArg x.plug <|
    funext fun i => localSystem_plug _ (e i)

lemma hasFiniteFibers_renameInputs {u : ∀ k, WeightedTangle.Site (U k)} {hb : Bijective b}
    {h : ∀ i, (t i).bundledSite = (u (b i)).bundledSite} (hx : x.HasFiniteFibers True) :
    (renameInputs x u hb h).HasFiniteFibers True :=
  hx.splice fun _ => localSystem_hasFiniteFibers _

lemma plot_renameInputs {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {u : P → ∀ k, WeightedTangle.Site (U k)}
    {x : ∀ p, Term X True (t p) (s p)} {hb : Bijective b}
    {h : ∀ p i, (t p i).bundledSite = (u p (b i)).bundledSite} (hx : TermPlot x) :
    TermPlot (fun p => renameInputs (x p) (u p) hb (h p)) :=
  hx.splice _ _ (fun i => localSystem_plot (hx.dom i) _)

end replant

lemma test {x y : Term X True t s} (e : ∀ i, x.placements i = y.placements i)
    (h : ∀ z, x.plug z = y.plug z) : x = y :=
  Term.plug_ext _ _ e (h (fun i => ClosedTerm.movingContext X (t i)))

abbrev Arcs (R : Subdivision.LocalModels) (X : Labels) :=
  ∀ k : R.Key, ClosedTerm X True (R.site k)

def wire (R : Subdivision.LocalModels) (X : Labels) : Arcs R X :=
  fun k => ClosedTerm.of X (R.wire k)

abbrev sumElim {I J : Type} {F : I ⊕ J → Sort*}
    (l : ∀ i, F (.inl i)) (r : ∀ j, F (.inr j)) : ∀ k, F k :=
  Sum.rec l r

structure IsResolution (x : Term X True t s) (idx : Subdivision.Index R)
    (cut : Term X True (idx.sites t) s) : Prop where
  hasFiniteFibers : cut.HasFiniteFibers True
  slot i : cut.placements (.inl i) = x.placements i
  close (y : ∀ i, ClosedTerm X True (t i)) :
    cut.plug (sumElim y (fun j => wire R X (idx.key j))) = x.plug y

structure Resolution (R : Subdivision.LocalModels) (x : Term X True t s) where
  idx : Subdivision.Index R
  cut : Term X True (idx.sites t) s
  isResolution : IsResolution x idx cut

def Resolution.rename {x' : Term X True t s} (e : x = x') (r : Resolution R x) : Resolution R x' :=
  ⟨r.idx, r.cut, by cases e; exact r.isResolution⟩

namespace Resolution
variable (r : Resolution R x)

lemma hasFiniteFibers : r.cut.HasFiniteFibers True := r.isResolution.hasFiniteFibers

lemma slot (i) : r.cut.placements (.inl i) = x.placements i := r.isResolution.slot i

lemma close (y : ∀ i, ClosedTerm X True (t i)) :
    r.cut.plug (sumElim y (fun j => wire R X (r.idx.key j))) = x.plug y :=
  r.isResolution.close y

abbrev spot (j : r.idx.J) : WeightedTangle.Placement (R.chamber (r.idx.key j)) M :=
  r.cut.placements (.inr j)

def mark (j : r.idx.J) : Subdivision.Mark R M := ⟨_, r.spot j⟩

def marks : Set (Subdivision.Mark R M) := range r.mark

lemma marks_inj : Injective r.mark := by
  intro i j hij
  by_contra h
  obtain ⟨p⟩ := R.nonempty_interior (r.idx.key i)
  have hm : (r.spot i).f p ∈ range (r.mark j).2.f := hij ▸ mem_range_self p
  exact r.cut.distinct (i := .inr i) (k := .inr j) (fun e => h (Sum.inr.inj e)) _ hm

abbrev Layers := ∀ j : r.idx.J, Resolution R (wire R X (r.idx.key j))

def Becomes (l : r.Layers) (r' : Resolution R x) :=
  r'.marks = ⋃ j, Subdivision.Mark.post (r.spot j) '' (l j).marks

end Resolution

def Refine (r r' : Resolution R x) := ∃ l, r.Becomes l r'

section family
open _root_.CategoryTheory
variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
  {x : ∀ p, Term X True (t p) (s p)}

structure ResolutionFamily (R : Subdivision.LocalModels) (x : ∀ p, Term X True (t p) (s p)) where
  idx : Subdivision.Index R
  cut : ∀ p, Term X True (idx.sites (t p)) (s p)
  isResolution p : IsResolution (x p) idx (cut p)
  plot : TermPlot cut

def ResolutionFamily.pt (r : ResolutionFamily R x) (p : P) : Resolution R (x p) :=
  ⟨r.idx, r.cut p, r.isResolution p⟩

def ResolutionFamily.pull (r : ResolutionFamily R x) (f : Q ⟶ P) :
    ResolutionFamily R (fun p => x (f p)) :=
  ⟨_, _, fun p => r.isResolution (f p), r.plot.reindex f⟩

def ResolutionFamily.rename {x' : ∀ p, Term X True (t p) (s p)} (e : ∀ p, x p = x' p)
    (r : ResolutionFamily R x) : ResolutionFamily R x' :=
  ⟨_, _, fun p => ((r.pt p).rename (e p)).isResolution, r.plot⟩

def RefinesFamily (D E : ResolutionFamily R x) :=
  ∃ u : ∀ j : D.idx.J, ResolutionFamily R (fun _ : P => wire R X (D.idx.key j)),
  ∀ p, (D.pt p).Becomes (fun j => (u j).pt p) (E.pt p)

lemma RefinesFamily.pt {D E : ResolutionFamily R x} (h : RefinesFamily D E) (p : P) :
    Refine (D.pt p) (E.pt p) :=
  ⟨_, h.choose_spec p⟩

end family

abbrev MovingResolution (P : Topology.Prism) (R : Subdivision.LocalModels) (x : Term X True t s) :=
  ResolutionFamily R (fun _ : P => x)

def Resolution.const (r : Resolution R x) (P : Topology.Prism) : MovingResolution P R x :=
  ⟨_, _, fun _ => r.isResolution, TermPlot.const _⟩

section graph
open _root_.CategoryTheory

/-- Edge in point graph. -/
inductive Step : Resolution R x → Resolution R x → Prop
| finer {D E} : Refine D E → Step D E
| move {P : Topology.Prism} (D : MovingResolution P R x) (p q : P) : Step (D.pt p) (D.pt q)

/-- Connection potentials into arbitrary groupoid. -/
structure Diagram (R : Subdivision.LocalModels) (x : Term X True t s) (C : Type)
    [Category.{0} C] where
  val : Resolution R x → C
  finer {D E} : Refine D E → (val D ≅ val E)
  triangle {D E F} (h : Refine D E) (k : Refine E F) (l : Refine D F) :
    finer h ≪≫ finer k = finer l
  move {P : Topology.Prism} (D : MovingResolution P R x) (p q : P) : val (D.pt p) ≅ val (D.pt q)
  move_trans {P : Topology.Prism} (D : MovingResolution P R x) (p q r : P) :
    move D p q ≪≫ move D q r = move D p r
  move_resolution {P Q : Topology.Prism} (D : MovingResolution P R x) (f : Q ⟶ P) (x y : Q) :
    move (D.pull f) x y = move D (f x) (f y)
  square {P : Topology.Prism} {D E : MovingResolution P R x} (h : RefinesFamily D E) (p q : P) :
    finer (h.pt p) ≪≫ move E p q = move D p q ≪≫ finer (h.pt q)

structure Coherence {C : Type} [Category.{0} C] (s : SubdivisionTransport.Diagram R x C) where
  cmp (D E) : s.val D ≅ s.val E
  trans D E F : cmp D E ≪≫ cmp E F = cmp D F
  finer {D E} (h : Refine D E) : s.finer h = cmp D E
  move {P : Topology.Prism} (D : MovingResolution P R x) (p q : P) :
    s.move D p q = cmp (D.pt p) (D.pt q)

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {x : ∀ p, Term X True (t p) (s p)}

inductive ResolutionFamilyStep : ResolutionFamily R x → ResolutionFamily R x → Prop
| finer {D E} : RefinesFamily D E → ResolutionFamilyStep D E
| move {Q : Topology.Prism} (D : ResolutionFamily R (fun z : P.prod Q => x (Topology.Prism.left z))) (x y : Q) :
    ResolutionFamilyStep (D.pull (Topology.Prism.onLeft P x)) (D.pull (Topology.Prism.onLeft P y))

structure LocallyResolvable (R : Subdivision.LocalModels) (x : ∀ p, Term X True (t p) (s p)) :
    Prop where
  exists_resolutionFamily (p : P) : ∃ v ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ v →
    Nonempty (ResolutionFamily R (fun q => x (f q)))
  compare (D E : ResolutionFamily R x) (p : P) :
    ∃ v ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ v →
      Relation.EqvGen ResolutionFamilyStep (D.pull f) (E.pull f)

end

structure Coherent (R : Subdivision.LocalModels) (X : Labels) : Prop where
  coherence {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {x : Term X True t s}
    {C : Type} [Category.{0} C] (S : SubdivisionTransport.Diagram R x C) : Nonempty (Coherence S)
  locallyResolvable {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {P : Topology.Prism} {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X True (t p) (s p)} : TermPlot x → LocallyResolvable R x

end graph

lemma eqv_map {A : Type*} {B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (h : ∀ {x y}, r x y → s (f x) (f y))
    {x y} (p : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction p with
  | rel _ _ hp => exact .rel _ _ (h hp)
  | refl => exact .refl _
  | symm _ _ _ p => exact .symm _ _ p
  | trans _ _ _ _ _ p q => exact .trans _ _ _ p q

lemma ResolutionFamilyStep.pt {t : P → ∀ i, WeightedTangle.Site (L i)}
    {s : P → WeightedTangle.Site M}
    {x : ∀ p, Term X True (t p) (s p)} {r q : ResolutionFamily R x}
    (h : ResolutionFamilyStep r q) (p : P) : Step (r.pt p) (q.pt p) := by
  cases h with
  | finer e => exact .finer (e.pt p)
  | move D a b => exact Step.move (x := x p) (D.pull (Topology.Prism.onRight p _)) a b

lemma Coherent.exists_resolution (g : Coherent R X) (x : Term X True t s) :
    Nonempty (Resolution R x) := by
  obtain ⟨_, hv, e⟩ :=
    (g.locallyResolvable (TermPlot.const x)).exists_resolutionFamily Topology.Prism.unit.point
  obtain ⟨r⟩ :=
    e (Topology.Prism.const Topology.Prism.unit Topology.Prism.unit.point)
      (range_subset_iff.mpr fun _ => mem_of_mem_nhds hv)
  exact ⟨r.pt Topology.Prism.unit.point⟩

lemma Coherent.connected (g : Coherent R X) (r v : Resolution R x) : Relation.EqvGen Step r v := by
  obtain ⟨_, hu, e⟩ :=
    (g.locallyResolvable (TermPlot.const x)).compare (r.const _)
      (v.const _) Topology.Prism.unit.point
  exact eqv_map (ResolutionFamily.pt · Topology.Prism.unit.point) (fun h => h.pt _)
    (e (Topology.Prism.const Topology.Prism.unit Topology.Prism.unit.point) (range_subset_iff.mpr fun _ => mem_of_mem_nhds hu))

/-! Substitution into resolving arc slots. -/

namespace SubstituteArcs

variable {a : Subdivision.Index R}

abbrev vars {J : Type} : I ⊕ J → Type
  | .inl _ => Unit
  | .inr _ => Empty

def route {J : Type} : ∀ k : I ⊕ J, vars k → I
  | .inl i, _ => i
  | .inr _, e => Empty.elim e

lemma split (I J : Type) : InputPartition (route (I := I) (J := J)) := by
  constructor
  · rintro ⟨i|_,e⟩ w
    · rcases w with ⟨i'|_,e'⟩
      · intro h; cases h; rfl
      · exact Empty.elim e'
    · exact Empty.elim e
  · exact fun i => ⟨⟨.inl i, ()⟩, rfl⟩

variable (t : ∀ i, WeightedTangle.Site (L i)) (z : ∀ j, ClosedTerm X True (R.site (a.key j)))

def child : ∀ k, Term X True (fun v => t (route k v)) (a.sites t k)
  | .inl i => Context.id X (t i)
  | .inr j => renameInputs (z j) _ bijective_id (fun e => e.elim)

end SubstituteArcs

namespace Resolution

abbrev Inserts (r : Resolution R x) := ∀ j, ClosedTerm X True (R.site (r.idx.key j))

variable (r : Resolution R x) (z : r.Inserts)

def substituteArcs : Term X True t s :=
  r.cut.splice t (SubstituteArcs.split ..) (SubstituteArcs.child t z)

lemma substituteArcs_e (i) : (r.substituteArcs z).placements i = x.placements i := by
  refine (r.cut.splice_placements t (SubstituteArcs.split ..) (SubstituteArcs.child t z) (.inl i)
      ()).trans ?_
  change ((Context.id X _).placements ()).comp _ = _
  rw [Context.id_e, r.slot]; rfl

lemma plug_substituteArcs (y : ∀ i, ClosedTerm X True (t i)) :
    (r.substituteArcs z).plug y = r.cut.plug (sumElim y z) := by
  refine (r.cut.plug_splice ..).trans (congrArg r.cut.plug (funext ?_))
  rintro (i|j)
  · exact Context.fill_id (y i)
  · exact (plug_renameInputs (z j) _ bijective_id _ (fun e => e.elim) _ (fun e => e.elim)).trans
      (Term.plug_empty _ _)

lemma hasFiniteFibers_substituteArcs (h : ∀ j, (z j).HasFiniteFibers True) :
    (r.substituteArcs z).HasFiniteFibers True := by
  refine r.hasFiniteFibers.splice ?_
  rintro (i|j)
  · exact Term.HasFiniteFibers.id
  · exact hasFiniteFibers_renameInputs (hb := bijective_id) (h j)

variable (d : Arcs R X)

def resolvedTerm : Term X True t s := r.substituteArcs fun j => d (r.idx.key j)

lemma resolvedTerm_e (i) : (r.resolvedTerm d).placements i = x.placements i :=
  r.substituteArcs_e _ i

lemma plug_resolvedTerm (y : ∀ i, ClosedTerm X True (t i)) :
    (r.resolvedTerm d).plug y = r.cut.plug (sumElim y (fun j => d (r.idx.key j))) :=
  r.plug_substituteArcs _ y

lemma hasFiniteFibers_resolvedTerm (h : ∀ k, (d k).HasFiniteFibers True) :
    (r.resolvedTerm d).HasFiniteFibers True :=
  r.hasFiniteFibers_substituteArcs _ fun _ => h _

lemma resolvedTerm_wire : r.resolvedTerm (wire R X) = x :=
  test (r.resolvedTerm_e _) fun y => (r.plug_resolvedTerm _ y).trans (r.close y)

end Resolution

namespace ResolutionFamily
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
variable {x : ∀ p, Term X True (t p) (s p)} (r : ResolutionFamily R x)

lemma plot_substituteArcs {z : ∀ _ : P, ∀ j, ClosedTerm X True (R.site (r.idx.key j))}
    (h : ∀ j, TermPlot (fun p => z p j)) : TermPlot (fun p => (r.pt p).substituteArcs (z p)) := by
  refine r.plot.splice t (SubstituteArcs.split I r.idx.J) (y := fun p => SubstituteArcs.child (t p)
      (z p)) ?_
  rintro (i|j)
  · exact TermPlot.id X (r.plot.dom (.inl i))
  · exact plot_renameInputs (hb := bijective_id) (h j)

lemma plot_resolvedTerm (d : Arcs R X) : TermPlot (fun p => (r.pt p).resolvedTerm d) :=
  r.plot_substituteArcs fun _ => .const (d _)

include r in
lemma plot_term : TermPlot x := by
  convert r.plot_resolvedTerm (wire R X) using 1
  exact funext fun p => (r.pt p).resolvedTerm_wire.symm

end ResolutionFamily

abbrev arcSites (a : Subdivision.Index R) := fun j => R.site (a.key j)

private lemma arcContext_bij (J : Type) : Bijective (Sum.elim Empty.elim (id (α := J))) := by
  constructor
  · rintro (e|i) y
    · exact e.elim
    cases y with
    | inl e => exact e.elim
    | inr j => exact fun h => congrArg Sum.inr h
  · exact fun i => ⟨.inr i, rfl⟩

private lemma arcContext_site (a : Subdivision.Index R) (k) :
    (a.sites noSites k).bundledSite = (arcSites a (Sum.elim Empty.elim id k)).bundledSite := by
  rcases k with e|j
  · exact e.elim
  · rfl

namespace Resolution
variable {x : ClosedTerm X True s} (r : Resolution R x)

def arcContext : Term X True (arcSites r.idx) s :=
  renameInputs r.cut _ (arcContext_bij _) (arcContext_site _)

lemma arcContext_e (j) : r.arcContext.placements j = r.spot j :=
  InputPlacement.same (inputPlacement_renameInputs r.cut _ (arcContext_bij _) (arcContext_site _)
      (.inr j))

lemma plug_arcContext (z : r.Inserts) : r.arcContext.plug z = r.substituteArcs z := by
  let y : ∀ i, ClosedTerm X True (noSites i) := fun e => e.elim
  rw [← Term.plug_empty (r.substituteArcs z) y, r.plug_substituteArcs]
  refine plug_renameInputs _ _ (arcContext_bij _) _ _ _ ?_
  rintro (e|j)
  · exact e.elim
  · rfl

lemma plug_arcContext_wire : r.arcContext.plug (fun j => wire R X (r.idx.key j)) = x :=
  (r.plug_arcContext _).trans r.resolvedTerm_wire

lemma hasFiniteFibers_arcContext : r.arcContext.HasFiniteFibers True :=
  hasFiniteFibers_renameInputs (hb := arcContext_bij _) r.hasFiniteFibers

end Resolution

lemma ResolutionFamily.plot_arcContext {s : P → WeightedTangle.Site M}
    {x : ∀ p, ClosedTerm X True (s p)} (r : ResolutionFamily R x) :
    TermPlot (t := fun _ => arcSites r.idx) (fun p => (r.pt p).arcContext) :=
  plot_renameInputs (hb := arcContext_bij _) (h := fun _ => arcContext_site r.idx) r.plot

private lemma inr_bij (J : Type) : Bijective (Sum.inr : J → Empty ⊕ J) := by
  refine ⟨Sum.inr_injective, ?_⟩
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl⟩

section
variable {x : ClosedTerm X True s} (a : Subdivision.Index R) (v : Term X True (arcSites a) s)
variable (h : v.HasFiniteFibers True) (e : v.plug (fun j => wire R X (a.key j)) = x)

def Resolution.ofArcContext (h : v.HasFiniteFibers True) (e : v.plug (fun j => wire R X (a.key j)) =
      x) :
    Resolution R x where
  idx := a
  cut := renameInputs v _ (inr_bij _) (fun _ => rfl)
  isResolution := ⟨hasFiniteFibers_renameInputs (hb := inr_bij _) h, fun i => i.elim, fun y => by
    rw [Term.plug_empty x]
    exact (plug_renameInputs _ _ (inr_bij _) _ _ _ (fun _ => rfl)).trans e⟩

lemma Resolution.ofArcContext_arcContext : (Resolution.ofArcContext a v h e).arcContext = v := by
  refine Term.plug_ext _ _ (fun j => ?_)
    ((Resolution.ofArcContext a v h e).plug_arcContext_wire.trans e.symm)
  exact ((Resolution.ofArcContext a v h e).arcContext_e j).trans
    (InputPlacement.same (inputPlacement_renameInputs v _ (inr_bij _) _ j))

end

def ResolutionFamily.ofArcContext {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (a : Subdivision.Index R) (v : ∀ p, Term X True (arcSites a) (s p)) (pp : TermPlot v)
    (h : ∀ p, (v p).HasFiniteFibers True) (e : ∀ p, (v p).plug (fun j => wire R X (a.key j)) =
        x p) :
    ResolutionFamily R x where
  idx := a
  cut p := (Resolution.ofArcContext a _ (h p) (e p)).cut
  isResolution p := (Resolution.ofArcContext a _ (h p) (e p)).isResolution
  plot := plot_renameInputs (hb := inr_bij _) (h := fun _ _ => rfl)
    (u := fun _ => a.sites noSites) pp

abbrev nilIndex (R : Subdivision.LocalModels) : Subdivision.Index R :=
  ⟨Empty, inferInstance, Empty.elim⟩

private lemma inl_bij (R : Subdivision.LocalModels) (I : Type) :
    Bijective (Sum.inl : I → I ⊕ (nilIndex R).J) := by
  refine ⟨Sum.inl_injective, ?_⟩
  rintro (i|e)
  · exact ⟨i, rfl⟩
  · exact Empty.elim e

def Resolution.nil (R : Subdivision.LocalModels) (h : x.HasFiniteFibers True) : Resolution R x where
  idx := nilIndex R
  cut := renameInputs x _ (inl_bij R _) (fun _ => rfl)
  isResolution := ⟨hasFiniteFibers_renameInputs (hb := inl_bij R _) h,
    fun i => InputPlacement.same (inputPlacement_renameInputs x _ (inl_bij R _) _ i),
    fun _ => plug_renameInputs _ _ (inl_bij R _) _ _ _ (fun _ => rfl)⟩

lemma Resolution.nil_marks (R : Subdivision.LocalModels) (h : x.HasFiniteFibers True) :
    (Resolution.nil R h).marks = ∅ :=
  range_eq_empty (fun i : Empty => (Resolution.nil R h).mark i)

lemma Resolution.nil_resolvedTerm (h : x.HasFiniteFibers True) (d : Arcs R X) :
    (Resolution.nil R h).resolvedTerm d = x :=
  (congrArg (Resolution.nil R h).substituteArcs (funext fun e => Empty.elim e)).trans
    (Resolution.nil R h).resolvedTerm_wire

def ResolutionFamily.nil {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
    {x : ∀ p, Term X True (t p) (s p)}
    (R : Subdivision.LocalModels) (pp : TermPlot x) (h : ∀ p, (x p).HasFiniteFibers True) :
    ResolutionFamily R x where
  idx := nilIndex R
  cut p := (Resolution.nil R (h p)).cut
  isResolution p := (Resolution.nil R (h p)).isResolution
  plot := plot_renameInputs (hb := inl_bij R _) (h := fun _ _ => rfl)
    (u := fun p => (nilIndex R).sites (t p)) pp

abbrev oneIndex (R : Subdivision.LocalModels) (k : R.Key) : Subdivision.Index R :=
  ⟨Unit, inferInstance, fun _ => k⟩

namespace Resolution
variable (R : Subdivision.LocalModels) (X : Labels) (k : R.Key)

def unit : Resolution R (wire R X k) :=
  ofArcContext (oneIndex R k) (Context.id X (R.site k)) Term.HasFiniteFibers.id
    (Context.fill_id (wire R X k))

lemma unit_arcContext : (unit R X k).arcContext = Context.id X (R.site k) :=
  ofArcContext_arcContext ..

lemma unit_spot : (unit R X k).spot () = Manifold.Collars.OrientedEmbedding.refl _ := by
  rw [← arcContext_e, unit_arcContext]
  exact Context.id_e ..

lemma unit_mark : (unit R X k).mark () = ⟨k, Manifold.Collars.OrientedEmbedding.refl _⟩ :=
  congrArg (Sigma.mk k) (unit_spot R X k)

lemma unit_marks : (unit R X k).marks = {⟨k, Manifold.Collars.OrientedEmbedding.refl _⟩} := by
  rw [← unit_mark R X k]
  exact Set.ext fun _ => ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨(), e.symm⟩⟩

lemma unit_resolvedTerm (d : Arcs R X) : (unit R X k).resolvedTerm d = d k := by
  unfold resolvedTerm
  rw [← plug_arcContext, unit_arcContext]
  exact Context.fill_id (d k)

end Resolution

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
