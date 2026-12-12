import OAI.Geometry.Skein.WeightedTangle.DegreeZeroCategory
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.Grafting

/-!
Equivalences along subdivided arcs identify resolutions after inserting extra layers or substituting
terms.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

namespace SubdivisionTransport

variable {R : Subdivision.LocalModels} {δ : Arcs R X} {V : RestrictedTransport E False}

namespace Resolution

variable {x : ClosedTerm X True s}

lemma plug_arcContext_resolvedTerm (r : Resolution R x) (δ : Arcs R X) :
    r.arcContext.plug (fun j => δ (r.idx.key j)) = r.resolvedTerm δ :=
  r.plug_arcContext _

def expand (r : Resolution R x) (l : r.Layers) : Resolution R x :=
  (graft r.hasFiniteFibers_arcContext l).rename r.plug_arcContext_wire

lemma becomes_expand (r : Resolution R x) (l : r.Layers) :
    r.Becomes l (r.expand l) := by
  refine (graft_marks r.hasFiniteFibers_arcContext l).trans ?_
  simp_rw [r.arcContext_e]

lemma Becomes.marks {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    v.marks = (r.expand l).marks :=
  Eq.trans h (Eq.symm (becomes_expand ..))

variable {A : Context X True s a}

abbrev fill (q : Resolution R A) (r : Resolution R x) : Resolution R (A.fill x) :=
  q.plug (fun _ => r)

lemma fill_resolvedTerm (q : Resolution R A) (r : Resolution R x) (δ : Arcs R X) :
    (q.fill r).resolvedTerm δ = Context.fill (q.resolvedTerm δ) (r.resolvedTerm δ) :=
  q.plug_resolvedTerm_eq ..

lemma cut_partialSubstitution (q : Resolution R A) (z : q.Inserts)
    (y : ∀ k, ClosedTerm X True (q.idx.sites (fun _ : Unit => s) k))
    (h : ∀ j, y (.inr j) = z j) :
    q.cut.partialSubstitution y (.inl ()) = q.substituteArcs z := by
  symm
  refine q.cut.test_partialSubstitution y (.inl ()) (q.substituteArcs z) ?_ ?_
  · exact (q.substituteArcs_e z ()).trans (q.slot ()).symm
  · exact (q.plug_substituteArcs z (fun _ => y (.inl ()))).trans
      (congrArg q.cut.plug (funext (by
        rintro (_|j)
        · rfl
        · exact (h j).symm)))

lemma mappedCut_partialSubstitution (q : Resolution R A) (p : PlacementMap F) (δ : Arcs R X)
    (y : ∀ k, ClosedTerm Y True (F.site (q.idx.sites (fun _ : Unit => s) k)))
    (h : ∀ j, y (.inr j) = F.mapRegular (δ (q.idx.key j))) :
    (p.term q.cut).partialSubstitution y (.inl ()) = F.context (q.resolvedTerm δ) := by
  let z : q.Inserts := fun j => δ (q.idx.key j)
  let v : ∀ k, ClosedTerm X True (q.idx.sites (fun _ : Unit => s) k) :=
    sumElim (fun _ => ClosedTerm.movingContext X s) z
  have e : q.cut.partialSubstitution v (.inl ()) = q.resolvedTerm δ :=
    q.cut_partialSubstitution z _ (fun _ => rfl)
  rw [← e, p.partialSubstitution]
  apply Term.partialSubstitution_eq
  rintro (_|j) n
  · exact (n rfl).elim
  · exact (h j).symm

end Resolution

abbrev ResolutionFamily.fill {s : P → Site M} {a : P → Site N}
    {A : ∀ p, Context X True (s p) (a p)}
    {x : ∀ p, ClosedTerm X True (s p)}
    (q : ResolutionFamily R A) (r : ResolutionFamily R x) :
    ResolutionFamily R (fun p => (A p).fill (x p)) :=
  q.plug (fun _ => r)

structure ArcEquivalences (R : Subdivision.LocalModels) (δ : Arcs R X)
    (F : TermMap X Y True) (V : RestrictedTransport E False) where
  placementMap : PlacementMap F
  arc (k : R.Key) : Arrow E (F.site (R.site k))
  route_arc (k) : (arc k).Route (F.mapRegular (δ k)) (F.mapRegular (wire R X k))
  iso_arc (k) : (arc k).IsIso

namespace ArcEquivalences

variable {x y : ClosedTerm X True s}
variable (m : ArcEquivalences R δ F V)

def ofIso (p : PlacementMap F)
    (i : ∀ k, E.iso (F.mapRegular (δ k)) (F.mapRegular (wire R X k))) :
    ArcEquivalences R δ F V where
  placementMap := p
  arc k := E.isoArrow _ _ (i k)
  route_arc _ := E.route_isoArrow ..
  iso_arc _ := E.iso_isoArrow ..

def patch (r : Resolution R x) : Arrow E (F.site s) :=
  V.multiAction (m.placementMap.term r.arcContext) (fun j => m.arc (r.idx.key j))

lemma patch_eq (m' : ArcEquivalences R δ F V) (h : ∀ k, m.arc k = m'.arc k)
    (r : Resolution R x) : m.patch r = m'.patch r := by
  unfold patch
  rw [m.placementMap.same_term m'.placementMap, funext h]

private lemma plug_mapRegular_resolvedTerm (r : Resolution R x) (ε : Arcs R X) :
    (m.placementMap.term r.arcContext).plug (fun j => F.mapRegular (ε (r.idx.key j))) =
      F.mapRegular (r.resolvedTerm ε) :=
  (m.placementMap.plug ..).symm.trans (congrArg F.mapRegular (r.plug_arcContext_resolvedTerm ε))

private lemma plug_mapRegular_wire (r : Resolution R x) :
    (m.placementMap.term r.arcContext).plug (fun j => F.mapRegular (wire R X (r.idx.key j))) =
      F.mapRegular x :=
  (m.plug_mapRegular_resolvedTerm r _).trans (congrArg F.mapRegular r.resolvedTerm_wire)

lemma route_patch (r : Resolution R x) :
    (m.patch r).Route (F.mapRegular (r.resolvedTerm δ)) (F.mapRegular x) := by
  have := V.multiAction_route (m.placementMap.term r.arcContext) _
    (x := fun j => F.mapRegular (δ (r.idx.key j)))
    (y := fun j => F.mapRegular (wire R X (r.idx.key j)))
    (fun j => m.route_arc _)
  rw [m.plug_mapRegular_wire, m.plug_mapRegular_resolvedTerm] at this
  exact this

lemma iso_patch (r : Resolution R x) : (m.patch r).IsIso :=
  V.multiAction_iso _ _ (fun _ => m.iso_arc _) (Term.hasFiniteFibers_false _)
    (fun _ => Arrow.hasFiniteFibers_false _)

def patchIso (r : Resolution R x) : E.iso (F.mapRegular (r.resolvedTerm δ)) (F.mapRegular x) :=
  (m.iso_patch r).asIso (m.route_patch r)

lemma isoArrow_patchIso (r : Resolution R x) : E.isoArrow _ _ (m.patchIso r) = m.patch r :=
  (m.iso_patch r).isoArrow_asIso ..

private lemma patch_plug_src (r : Resolution R x) :
    (m.placementMap.term r.arcContext).plug (fun j => (m.arc (r.idx.key j)).src) =
      F.mapRegular (r.resolvedTerm δ) :=
  (congrArg _ (funext (fun _ => (m.route_arc _).1))).trans (m.plug_mapRegular_resolvedTerm r δ)

lemma patch_congr {r v : Resolution R x} (h : r.marks = v.marks) :
    m.patch r = m.patch v := by
  exact V.multiAction_tag
    (b := fun a : Subdivision.Mark R M => F.site (R.site a.1))
    (fun a => m.arc a.1)
    (fun a => m.placementMap.placement a.2)
    r.mark v.mark r.marks_inj v.marks_inj h
    (m.placementMap.term r.arcContext) (m.placementMap.term v.arcContext)
    (fun j => (m.placementMap.slot ..).trans (congrArg m.placementMap.placement (r.arcContext_e j)))
    (fun j => (m.placementMap.slot ..).trans (congrArg m.placementMap.placement (v.arcContext_e j)))
    ((m.patch_plug_src r).trans
      ((congrArg F.mapRegular (Resolution.resolvedTerm_congr h δ)).trans (m.patch_plug_src v).symm))
    (Term.hasFiniteFibers_false _) (Term.hasFiniteFibers_false _)
    (fun _ => Arrow.hasFiniteFibers_false _) (fun _ => (m.iso_arc _).grade)

lemma patch_nil (h : x.HasFiniteFibers True) :
    m.patch (Resolution.nil R h) = E.idArrow (F.mapRegular x) := by
  unfold patch
  let : IsEmpty (Resolution.nil R h).idx.J := ⟨Empty.elim⟩
  rw [V.multiAction_empty, m.patch_plug_src, Resolution.nil_resolvedTerm]

lemma patch_unit (k : R.Key) :
    m.patch (Resolution.unit R X k) = m.arc k := by
  have h := (congrArg m.placementMap.term (Resolution.unit_arcContext R X k)).trans
    ((m.placementMap.context (Context.id X _)).trans (m.placementMap.context_id _))
  unfold patch
  rw [h]
  exact (V.multiAction_context (Context.id Y (F.site (R.site k))) (fun _ => m.arc k)
    (Term.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _)).trans
    (V.applyContext_id _ (Arrow.hasFiniteFibers_false _))

section Graft
variable {B : Term X True t s} {z : ∀ i, ClosedTerm X True (t i)}

/-- Patch on a graft is the joint whiskering of inner patches. -/
lemma patch_graft (h : B.HasFiniteFibers True) (r : ∀ i, Resolution R (z i)) :
    m.patch (Resolution.graft h r) = V.multiAction (m.placementMap.term B)
      (fun i => m.patch (r i)) := by
  have w :=
    (congrArg m.placementMap.term (Resolution.graft_arcContext h r)).trans
      (m.placementMap.splice ..)
  unfold patch
  rw [w]
  exact V.multiAction_splice (m.placementMap.term B)
    (fun j => F.site (arcSites (Grafting.index B r) j))
    (clusterSplit (fun i => (r i).idx))
    (fun i => m.placementMap.term (r i).arcContext)
    (fun j => m.arc ((Grafting.index B r).key j))
    (.zero (fun _ => (m.iso_arc _).grade))
    (Term.hasFiniteFibers_false _) (fun _ => Term.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _)

lemma patch_plug (q : Resolution R B) (r : ∀ i, Resolution R (z i)) :
    m.patch (q.plug r) = V.multiAction (m.placementMap.term q.cut)
      (sumElim (fun i => m.patch (r i)) (fun j => m.arc (q.idx.key j))) := by
  refine (m.patch_graft q.hasFiniteFibers (q.child r)).trans
    (congrArg (V.multiAction (m.placementMap.term q.cut)) (funext ?_))
  rintro (i|j)
  · rfl
  · exact m.patch_unit _

end Graft

/-- Whiskering via a resolved chord takes patch squares to patch squares. No hypothesis on grade
or invertibility of horizontal maps. -/
lemma patch_applyContext {A : Context X True s a}
    (q : Resolution R A) (r : Resolution R x) (v : Resolution R y)
    {u w : Arrow E (F.site s)}
    (sq : Arrow.Square (m.patch r) (m.patch v) u w) :
    Arrow.Square (m.patch (q.fill r)) (m.patch (q.fill v))
      (V.applyContext (F.context (q.resolvedTerm δ)) u)
      (V.applyContext (F.context A) w) := by
  let side (p : Arrow E (F.site s)) :
      ∀ k, Arrow E (F.site (q.idx.sites (fun _ : Unit => s) k)) :=
    sumElim (fun _ => p) (fun j => m.arc (q.idx.key j))
  have g {p : Arrow E (F.site s)} (h : p.IsIso) : ∀ k, (side p k).grade 0 := by
    rintro (_|j)
    · exact h.grade
    · exact (m.iso_arc _).grade
  have z := V.multiAction_side (m.placementMap.term q.cut) (.inl ())
    (side (m.patch r)) (side (m.patch v)) u w
    (by rintro (_|_) n; exact (n rfl).elim; rfl)
    sq (g (m.iso_patch _)) (g (m.iso_patch _))
    (Term.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _)
  have top := q.mappedCut_partialSubstitution m.placementMap δ
    (fun k => (side (m.patch r) k).src) (fun _ => (m.route_arc _).1)
  have bot := (q.mappedCut_partialSubstitution m.placementMap (wire R X)
    (fun k => (side (m.patch r) k).tgt) (fun _ => (m.route_arc _).2)).trans
    (congrArg F.context q.resolvedTerm_wire)

  rw [top, bot] at z
  unfold Resolution.fill
  rw [m.patch_plug, m.patch_plug]
  exact z

lemma parallel_arc (k : R.Key) (p q : P) :
    V.Parallel (fun _ => F.mapRegular (δ k)) (fun _ => F.mapRegular (wire R X k))
      p q (m.arc k) (m.arc k) :=
  .const V _ _ (m.route_arc k) (Term.hasFiniteFibers_false _) (Term.hasFiniteFibers_false _)

/-- Patches move in resolution families. -/
lemma parallel_patch {s : P → Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (r : ResolutionFamily R x) (p q : P) :
    V.Parallel (fun w => F.mapRegular ((r.pt w).resolvedTerm δ)) (fun w => F.mapRegular (x w))
      p q (m.patch (r.pt p)) (m.patch (r.pt q)) := by
  have z := V.parallel_multiAction (m.placementMap.plot r.plot_arcContext).finitePlot
    (fun _ j => F.mapRegular (δ (r.idx.key j)))
    (fun _ j => F.mapRegular (wire R X (r.idx.key j)))
    p q
    (fun j => m.arc (r.idx.key j)) (fun j => m.arc (r.idx.key j))
    (fun j => m.parallel_arc _ _ _)
  rw [← funext (fun w => m.plug_mapRegular_resolvedTerm (r.pt w) δ),
    ← funext (fun w => m.plug_mapRegular_wire (r.pt w))]
  exact z

section Bend
variable {k : R.Key}

def transition (l : Resolution R (wire R X k)) : Arrow E (F.site (R.site k)) :=
  (m.patch l).reverseOrZero * m.arc k

lemma route_transition (l : Resolution R (wire R X k)) :
    (m.transition l).Route (F.mapRegular (δ k)) (F.mapRegular (l.resolvedTerm δ)) :=
  (m.route_patch l).reverseOrZero.mul (m.route_arc k)

lemma iso_transition (l : Resolution R (wire R X k)) : (m.transition l).IsIso :=
  (m.iso_patch l).reverseOrZero.mul (m.iso_arc k)
    ((m.route_patch l).reverseOrZero.join (m.route_arc k))

lemma patch_transition (l : Resolution R (wire R X k)) :
    m.patch l * m.transition l = m.arc k := by
  rw [transition, ← mul_assoc, (m.iso_patch _).cancel,
    (m.route_patch _).2, (m.route_arc _).after]

lemma transition_unit (k : R.Key) :
    m.transition (Resolution.unit R X k) = E.idArrow (F.mapRegular (δ k)) := by
  rw [transition, patch_unit, (m.iso_arc _).cancel', (m.route_arc _).1]

lemma transition_congr {l l' : Resolution R (wire R X k)}
    (h : l.marks = l'.marks) : m.transition l = m.transition l' := by
  unfold transition
  rw [m.patch_congr h]

lemma transition_eq (m' : ArcEquivalences R δ F V) (h : ∀ k, m.arc k = m'.arc k)
    (l : Resolution R (wire R X k)) : m.transition l = m'.transition l := by
  unfold transition
  rw [m.patch_eq m' h, h]

lemma parallel_transition (l : MovingResolution P R (wire R X k)) (p q : P) :
    V.Parallel (fun _ => F.mapRegular (δ k)) (fun w => F.mapRegular ((l.pt w).resolvedTerm δ))
      p q (m.transition (l.pt p)) (m.transition (l.pt q)) :=
  ((m.parallel_patch l p q).rev (m.iso_patch _)).mul (m.parallel_arc k p q)

end Bend

lemma patch_expand {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    m.patch v = V.multiAction (m.placementMap.term r.arcContext) (fun j => m.patch (l j)) :=
  (m.patch_congr h.marks).trans (m.patch_graft r.hasFiniteFibers_arcContext l)

lemma patch_finer {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    m.patch v * V.multiAction (m.placementMap.term r.arcContext) (fun j => m.transition (l j)) =
      m.patch r := by
  rw [m.patch_expand h,
    ← V.multiAction_mul_left _ _ _
      (fun j => (m.route_patch (l j)).join (m.route_transition (l j)))
      (fun _ => (m.iso_patch _).grade) (Term.hasFiniteFibers_false _)
      (fun _ => Arrow.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _)]
  exact congrArg (V.multiAction _) (funext (fun j => m.patch_transition (l j)))

lemma route_finer {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    (V.multiAction (m.placementMap.term r.arcContext) (fun j => m.transition (l j))).Route
      (F.mapRegular (r.resolvedTerm δ)) (F.mapRegular (v.resolvedTerm δ)) := by
  rw [h.resolvedTerm, ← r.plug_arcContext, m.placementMap.plug, ← m.plug_mapRegular_resolvedTerm r δ]
  exact V.multiAction_route _ _ (fun j => m.route_transition (l j))

variable {E' : Interpretation Z} {G : TermMap Y Z True} {W : RestrictedTransport E' False}
variable (dkt : RestrictedMap V W G) (q : PlacementMap G)

def compose : ArcEquivalences R δ (F.compose G) W where
  placementMap := m.placementMap.compose q
  arc k := dkt.mapArrow (m.arc k)
  route_arc k := (m.route_arc k).mapRestricted dkt.toRestrictedHomMap
  iso_arc k := (m.iso_arc k).mapRestricted dkt.toRestrictedHomMap (Arrow.hasFiniteFibers_false _)

lemma over_patch (r : Resolution R x) :
    dkt.mapArrow (m.patch r) = (m.compose dkt q).patch r :=
  dkt.sets.multiAction q _ _ (Term.hasFiniteFibers_false _) (fun _ => Arrow.hasFiniteFibers_false _)

lemma over_transition {k} (l : Resolution R (wire R X k)) :
    dkt.mapArrow (m.transition l) = (m.compose dkt q).transition l := by
  rw [transition, dkt.mapArrow_mul _ _ ((m.route_patch l).reverseOrZero.join (m.route_arc _))
      (Arrow.hasFiniteFibers_false _) (Arrow.hasFiniteFibers_false _),
    (m.iso_patch l).mapRestricted_reverseOrZero dkt.toRestrictedHomMap (Arrow.hasFiniteFibers_false _), m.over_patch dkt q]
  rfl

end ArcEquivalences
end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

namespace SubdivisionTransport

variable {R : Subdivision.LocalModels} {δ : Arcs R X} {V : RestrictedTransport E False}

open Set
open Subdivision.Mark (post)

namespace Resolution

variable {x : Term X True t s}

def window (r : Resolution R x) (l : r.Layers) : Set (Subdivision.Mark R M) :=
  ⋃ j, post (r.spot j) '' (l j).marks

lemma Becomes.eq {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    v.marks = r.window l := h

private lemma spot_separate (r : Resolution R x) {i j}
    {p : Subdivision.Mark R (R.chamber (r.idx.key i))}
    {q : Subdivision.Mark R (R.chamber (r.idx.key j))}
    (h : post (r.spot i) p = post (r.spot j) q) :
    i = j := by
  rcases p with ⟨k, f⟩
  rcases q with ⟨_, g⟩
  obtain ⟨rfl, e⟩ := Sigma.mk.inj h
  have e' := eq_of_heq e
  obtain ⟨b⟩ := R.nonempty_interior k
  by_contra ne
  exact r.cut.distinct (i := .inr i) (k := .inr j)
    (fun h => ne (Sum.inr.inj h)) (f.f b)
    ⟨g.f b, congrArg (fun F => F.f b) e'.symm⟩

private lemma post_inj (e : Placement N M) :
    Injective (post (R := R) e) := by
  rintro ⟨k, f⟩ ⟨_, g⟩ h
  obtain ⟨rfl, v⟩ := Sigma.mk.inj h

  have e' := eq_of_heq v
  have efg : f.f = g.f := funext fun b =>
    e.inj (congrArg (fun F => F.f b) e')
  cases f
  cases g
  cases efg
  rfl

lemma recover (r : Resolution R x) (l : r.Layers) (j) :
    post (r.spot j) ⁻¹' r.window l = (l j).marks := by
  refine Set.ext (fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
  · obtain ⟨i, q, hq, e⟩ := mem_iUnion.mp hp
    cases r.spot_separate e
    exact post_inj _ e ▸ hq
  · exact mem_iUnion.mpr ⟨j, p, hp, rfl⟩

lemma Becomes.same_layers {r v : Resolution R x} {l k : r.Layers}
    (h : r.Becomes l v) (h' : r.Becomes k v) (j) :
    (l j).marks = (k j).marks := by
  rw [← recover r l j, ← recover r k j, ← h.eq, ← h'.eq]

def trivialLayers (r : Resolution R x) : r.Layers := fun j => unit R X (r.idx.key j)

lemma window_trivial (r : Resolution R x) :
    r.window r.trivialLayers = r.marks := by
  unfold window trivialLayers
  simp_rw [unit_marks, image_singleton]
  change (⋃ j, {r.mark j}) = range r.mark
  exact (range_eq_iUnion _).symm

lemma becomes_trivial (r : Resolution R x) :
    r.Becomes r.trivialLayers r := r.window_trivial.symm

lemma window_unit (k : R.Key) (l : Resolution R (wire R X k)) :
    (unit R X k).window (fun _ => l) = l.marks := by

  change (⋃ _ : Unit, post ((unit R X k).spot ()) '' l.marks) = l.marks
  rw [unit_spot, iUnion_const]
  exact image_id _

abbrev Palette (R : Subdivision.LocalModels) (X : Labels) (M : Manifold.Collars.CollaredPiece 2) :=
  ∀ m : Subdivision.Mark R M, Resolution R (wire R X m.1)

def color (r : Resolution R x) (f : Palette R X M) : r.Layers :=
  fun j => f (r.mark j)

private lemma extend_aux {A : Type*} {B : Type*} {H : B → Type*}
    (g : A → B) (hg : Injective g) (l : ∀ a, H (g a))
    (s : ∀ b, H b) :
    ∃ f : ∀ b, H b, (fun a => f (g a)) = l := by
  classical
  refine ⟨fun b => if h : b ∈ range g then Eq.ndrec (motive := H) (l h.choose) h.choose_spec else s
      b, funext ?_⟩
  intro a
  beta_reduce
  rw [dite_eq_left (show g a ∈ range g from mem_range_self a)]
  have use : ∀ a' (e : g a' = g a), Eq.ndrec (motive := H) (l a') e = l a := by
    intro a' e
    cases hg e
    rfl
  exact use _ _

lemma palette (r : Resolution R x) (l : r.Layers) :
    ∃ f : Palette R X M, r.color f = l :=
  extend_aux (H := fun m => Resolution R (wire R X m.1)) r.mark r.marks_inj l
    (fun m => unit R X m.1)

lemma window_color (r : Resolution R x) (f : Palette R X M) :
    r.window (r.color f) =
      ⋃ m ∈ r.marks, post m.2 '' (f m).marks := by
  unfold marks
  rw [biUnion_range]
  rfl

lemma window_congr {r v : Resolution R x} (h : r.marks = v.marks)
    (f : Palette R X M) :
    r.window (r.color f) = v.window (v.color f) := by
  rw [window_color, window_color, h]

section Graft
variable {y : ∀ i, ClosedTerm X True (t i)}

lemma window_graft (h : x.HasFiniteFibers True) (q : ∀ i, Resolution R (y i))
    (l : (graft h q).Layers) :
    (graft h q).window l =
      ⋃ i, post (x.placements i) '' (q i).window (fun j => l ⟨i, j⟩) := by
  unfold window
  refine (iUnion_sigma (γ := fun i => (q i).idx.J)
    (fun p => post ((graft h q).spot p) '' (l p).marks)).trans ?_
  refine iUnion_congr (fun i => ?_)
  rw [image_iUnion]
  refine iUnion_congr (fun j => ?_)
  rw [graft_spot, image_image]
  rfl

def childLayers (r : Resolution R x) (q : ∀ i, Resolution R (y i))
    (l : r.Layers) (n : ∀ i, (q i).Layers) :
    ∀ k, (r.child q k).Layers :=
  sumElim n (fun j _ => l j)

def plugLayers (r : Resolution R x) (q : ∀ i, Resolution R (y i))
    (l : r.Layers) (n : ∀ i, (q i).Layers) :
    (r.plug q).Layers :=
  fun p => r.childLayers q l n p.1 p.2

lemma window_plug (r : Resolution R x) (q : ∀ i, Resolution R (y i))
    (l : r.Layers) (n : ∀ i, (q i).Layers) :
    (r.plug q).window (r.plugLayers q l n) =
      r.window l ∪ ⋃ i, post (x.placements i) '' (q i).window (n i) := by
  refine (window_graft r.hasFiniteFibers (r.child q) (r.plugLayers q l n)).trans ?_
  rw [iUnion_sum, union_comm]
  refine congrArg₂ (· ∪ ·) (iUnion_congr (fun j => ?_)) (iUnion_congr (fun i => ?_))
  · exact congrArg ((post (r.spot j)) '' ·) (window_unit _ (l j))
  · rw [r.slot]
    rfl

lemma Becomes.plug {r r' : Resolution R x} {q q' : ∀ i, Resolution R (y i)}
    {l : r.Layers} {n : ∀ i, (q i).Layers}
    (h : r.Becomes l r') (hq : ∀ i, (q i).Becomes (n i) (q' i)) :
    (r.plug q).Becomes (r.plugLayers q l n) (r'.plug q') := by
  change (r'.plug q').marks = (r.plug q).window _
  rw [plug_marks, window_plug, h.eq]
  simp_rw [fun i => (hq i).eq]

end Graft

variable {x : ClosedTerm X True s}

def deepen (r : Resolution R x) (l : r.Layers) (n : (r.expand l).Layers) :
    r.Layers :=
  fun i => (l i).expand (fun j => n ⟨i, j⟩)

lemma window_expand (r : Resolution R x) (l : r.Layers) (n : (r.expand l).Layers) :
    (r.expand l).window n = r.window (r.deepen l n) := by
  refine (window_graft r.hasFiniteFibers_arcContext l n).trans (iUnion_congr (fun i => ?_))
  rw [r.arcContext_e]
  exact congrArg ((post (r.spot i)) '' ·) ((l i).becomes_expand _).eq.symm

lemma Becomes.deepen {r v : Resolution R x} {l : r.Layers} {n : (r.expand l).Layers}
    (h : (r.expand l).Becomes n v) :
    r.Becomes (r.deepen l n) v :=
  h.eq.trans (window_expand ..)

end Resolution

namespace ResolutionFamily
variable {t : P → ∀ i, Site (L i)} {s : P → Site M}
variable {x : ∀ p, Term X True (t p) (s p)}

abbrev Layers (r : ResolutionFamily R x) :=
  ∀ j : r.idx.J, MovingResolution P R (wire R X (r.idx.key j))

abbrev layerPt (r : ResolutionFamily R x) (l : r.Layers) (p : P) : (r.pt p).Layers :=
  fun j => (l j).pt p

abbrev Becomes (r : ResolutionFamily R x) (l : r.Layers) (v : ResolutionFamily R x) :=
  ∀ p, (r.pt p).Becomes (r.layerPt l p) (v.pt p)

def trivialLayers (r : ResolutionFamily R x) : r.Layers :=
  fun j => (Resolution.unit R X (r.idx.key j)).const P

lemma becomes_trivial (r : ResolutionFamily R x) : r.Becomes r.trivialLayers r :=
  fun p => (r.pt p).becomes_trivial

abbrev resolvedTerm (r : ResolutionFamily R x) (δ : Arcs R X) (p : P) :=
  (r.pt p).resolvedTerm δ

end ResolutionFamily

end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
