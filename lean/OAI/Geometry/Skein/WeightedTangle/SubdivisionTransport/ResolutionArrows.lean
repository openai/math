import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ArcEquivalences

/-!
The comparison arrow of a resolution is compatible with elementary refinements and isotopies.
Trivial resolutions give identity arrows.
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

/-! `ExtensionData` packages all hypotheses. -/

structure ExtensionData (D : RestrictedTransport C True) (red : InterpretationMap C E F)
    (m : ArcEquivalences R δ F V) : Prop where
  coherent : Coherent R X
  compatible : PreservesRestrictedTransport (red.restrictedHomMap True) D V
  hasFiniteFibers (k) : (δ k).HasFiniteFibers True
  liftsLocalIsos (k) (r : Resolution R (wire R X k)) :
    LiftsIsomorphisms red (δ k) (r.resolvedTerm δ)
  hasGlobalLift {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
    ¬ x.HasFiniteFibers True →
    ∃ (r : Resolution R x) (i : C.iso (r.resolvedTerm δ) x),
      red.map (x := r.resolvedTerm δ) (y := x) i.val = (m.patchIso r).val

structure ExtendedTransport (D : RestrictedTransport C True) (red : InterpretationMap C E F)
    (m : ArcEquivalences R δ F V) where
  transport : RestrictedTransport C False
  extendsRestricted : D.Extends transport
  compatible : PreservesRestrictedTransport (red.restrictedHomMap False) transport V
  arcIso (k) : C.iso (δ k) (wire R X k)
  sent (k) : red.mapArrow (C.isoArrow _ _ (arcIso k)) = m.arc k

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
variable {D : RestrictedTransport C True} {red : InterpretationMap C E F}
  {m : ArcEquivalences R δ F V}
  {x y z : ClosedTerm X True s}

namespace ExtensionData

variable (H : ExtensionData D red m)

include H

lemma hasFiniteFibers_resolvedTerm {B : Term X True t s} (q : Resolution R B) :
    (q.resolvedTerm δ).HasFiniteFibers True :=
  q.hasFiniteFibers_resolvedTerm δ H.hasFiniteFibers

lemma finitePlot_resolvedTerm {s : P → Site M} {t : P → ∀ i, Site (L i)}
    {B : ∀ p, Term X True (t p) (s p)} (q : ResolutionFamily R B) :
    FinitePlot True (q.resolvedTerm δ) :=
  ⟨q.plot_resolvedTerm δ, fun _ => H.hasFiniteFibers_resolvedTerm _⟩

section Twist
variable {k : R.Key}

private lemma transition_exists (l : Resolution R (wire R X k)) :
    ∃ b : Arrow C (R.site k),
      b.Route (δ k) (l.resolvedTerm δ) ∧ b.IsIso ∧ red.mapArrow b = m.transition l :=
  (H.liftsLocalIsos k l).arrow (m.route_transition l) (m.iso_transition l)

def transition (l : Resolution R (wire R X k)) : Arrow C (R.site k) :=
  (H.transition_exists l).choose

lemma route_transition (l : Resolution R (wire R X k)) :
    (H.transition l).Route (δ k) (l.resolvedTerm δ) :=
  (H.transition_exists l).choose_spec.1

lemma iso_transition (l : Resolution R (wire R X k)) : (H.transition l).IsIso :=
  (H.transition_exists l).choose_spec.2.1

lemma red_transition (l : Resolution R (wire R X k)) :
    red.mapArrow (H.transition l) = m.transition l :=
  (H.transition_exists l).choose_spec.2.2

lemma hasFiniteFibers_transition (l : Resolution R (wire R X k)) :
    (H.transition l).HasFiniteFibers True :=
  (H.route_transition l).hasFiniteFibers (H.hasFiniteFibers k) (H.hasFiniteFibers_resolvedTerm l)

lemma transition_unique (l : Resolution R (wire R X k)) {a : Arrow C (R.site k)}
    (r : a.Route (δ k) (l.resolvedTerm δ)) (i : a.IsIso)
    (e : red.mapArrow a = m.transition l) :
    H.transition l = a :=
  (H.liftsLocalIsos k l).detect (H.route_transition l) r (H.iso_transition l) i
    ((H.red_transition l).trans e.symm)

lemma transition_unit (k : R.Key) : H.transition (Resolution.unit R X k) = C.idArrow (δ k) := by
  refine H.transition_unique _ ⟨rfl, (Resolution.unit_resolvedTerm ..).symm⟩ (.point ..) ?_
  rw [red.mapArrow_idArrow, m.transition_unit]

lemma transition_congr {l l' : Resolution R (wire R X k)} (h : l.marks = l'.marks) :
    H.transition l = H.transition l' := by
  refine H.transition_unique _ ?_ (H.iso_transition _) ?_
  · rw [Resolution.resolvedTerm_congr h]
    exact H.route_transition l'
  · rw [H.red_transition, m.transition_congr h]

lemma parallel_transition (l : MovingResolution P R (wire R X k)) (p q : P) :
    D.Parallel (fun _ => δ k) (l.resolvedTerm δ) p q
      (H.transition (l.pt p)) (H.transition (l.pt q)) := by
  obtain ⟨a, b⟩ := RestrictedTransport.Parallel.exists_next D (.const (H.hasFiniteFibers k))
    (H.finitePlot_resolvedTerm l) (p := p) q (H.route_transition (l.pt p))
  have e : red.mapArrow a = m.transition (l.pt q) := by
    apply (b.roll H.compatible).unique
    change V.Parallel (s := fun _ => F.site (R.site k)) _ _ p q (red.mapArrow _) _
    rw [H.red_transition]
    exact m.parallel_transition l p q
  rw [H.transition_unique (l.pt q) b.finish (b.iso (H.iso_transition _)) e]
  exact b

end Twist

/-- Comparison along a refinement, in terms of the layers. -/
def refinementArrow (r : Resolution R x) (l : r.Layers) : Arrow C s :=
  D.multiAction r.arcContext (fun j => H.transition (l j))

lemma iso_refinementArrow (r : Resolution R x) (l : r.Layers) : (H.refinementArrow r l).IsIso :=
  D.multiAction_iso _ _ (fun _ => H.iso_transition _) r.hasFiniteFibers_arcContext
    (fun _ => H.hasFiniteFibers_transition _)

lemma hasFiniteFibers_refinementArrow (r : Resolution R x) (l : r.Layers) :
    (H.refinementArrow r l).HasFiniteFibers True :=
  D.multiAction_hasFiniteFibers _ _ r.hasFiniteFibers_arcContext
    (fun _ => H.hasFiniteFibers_transition _)

lemma route_refinementArrow {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    (H.refinementArrow r l).Route (r.resolvedTerm δ) (v.resolvedTerm δ) := by
  rw [h.resolvedTerm, ← r.plug_arcContext, ← r.plug_arcContext_resolvedTerm]
  exact D.multiAction_route _ _ (fun _ => H.route_transition _)

lemma refinementArrow_trivial (r : Resolution R x) :
    H.refinementArrow r r.trivialLayers = C.idArrow (r.resolvedTerm δ) := by
  unfold refinementArrow Resolution.trivialLayers
  rw [funext (fun j => H.transition_unit (r.idx.key j)), ← r.plug_arcContext_resolvedTerm]
  exact D.multiAction_idArrow _ _ r.hasFiniteFibers_arcContext (fun _ => H.hasFiniteFibers _)

lemma refinementArrow_unit (k : R.Key) (l : Resolution R (wire R X k)) :
    H.refinementArrow (Resolution.unit R X k) (fun _ => l) = H.transition l := by
  unfold refinementArrow
  rw [Resolution.unit_arcContext]
  exact (D.multiAction_context (Context.id X _) (fun _ => H.transition l)
    Term.HasFiniteFibers.id (fun _ => H.hasFiniteFibers_transition _)).trans
    (D.applyContext_id _ (H.hasFiniteFibers_transition _))

lemma refinementArrow_unique {r v : Resolution R x} {l n : r.Layers}
    (h : r.Becomes l v) (h' : r.Becomes n v) :
    H.refinementArrow r l = H.refinementArrow r n :=
  congrArg (D.multiAction r.arcContext)
    (funext (fun j => H.transition_congr (h.same_layers h' j)))

lemma red_refinementArrow (r : Resolution R x) (l : r.Layers) :
    red.mapArrow (H.refinementArrow r l) =
      V.multiAction (m.placementMap.term r.arcContext) (fun j => m.transition (l j)) :=
  (H.compatible.multiAction m.placementMap r.arcContext _ r.hasFiniteFibers_arcContext
      (fun _ => H.hasFiniteFibers_transition _)).trans
    (congrArg _ (funext (fun j => H.red_transition (l j))))

lemma patch_refinementArrow {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    m.patch v * red.mapArrow (H.refinementArrow r l) = m.patch r := by
  rw [H.red_refinementArrow]
  exact m.patch_finer h

lemma transition_finer {k} {r v : Resolution R (wire R X k)} {l : r.Layers}
    (h : r.Becomes l v) :
    H.transition v = H.refinementArrow r l * H.transition r := by
  have j := (H.route_refinementArrow h).join (H.route_transition r)

  have t := (H.route_refinementArrow h).mul (H.route_transition r)
  apply H.transition_unique _ t ((H.iso_refinementArrow r l).mul (H.iso_transition r) j)
  apply (m.iso_patch v).mono ((m.route_patch v).join (t.mapArrow red))
    ((m.route_patch v).join (m.route_transition v))
  rw [red.mapArrow_mul _ _ j, ← mul_assoc, H.patch_refinementArrow h, H.red_transition,
    m.patch_transition, m.patch_transition]

private lemma refinementArrow_color_src (r : Resolution R x) (l : r.Layers) :
    r.arcContext.plug (fun j => (H.transition (l j)).src) = r.resolvedTerm δ :=
  (congrArg _ (funext (fun j => (H.route_transition (l j)).1))).trans
    (r.plug_arcContext_resolvedTerm δ)

lemma refinementArrow_color {r v : Resolution R x} (h : r.marks = v.marks)
    (f : Resolution.Palette R X M) :
    H.refinementArrow r (r.color f) = H.refinementArrow v (v.color f) :=
  D.multiAction_tag
    (b := fun a : Subdivision.Mark R M => R.site a.1)
    (fun a => H.transition (f a)) (fun a => a.2)
    r.mark v.mark r.marks_inj v.marks_inj h
    r.arcContext v.arcContext r.arcContext_e v.arcContext_e
    ((H.refinementArrow_color_src r (r.color f)).trans
      ((Resolution.resolvedTerm_congr h δ).trans (H.refinementArrow_color_src v (v.color f)).symm))
    r.hasFiniteFibers_arcContext v.hasFiniteFibers_arcContext
    (fun _ => H.hasFiniteFibers_transition _) (fun _ => (H.iso_transition _).grade)

lemma refinementArrow_transfer {r r' v : Resolution R x} (e : r.marks = r'.marks)
    {l : r.Layers} (h : r.Becomes l v) :
    ∃ l', r'.Becomes l' v ∧ H.refinementArrow r l = H.refinementArrow r' l' := by
  obtain ⟨f, rfl⟩ := r.palette l
  exact ⟨r'.color f, h.eq.trans (Resolution.window_congr e f), H.refinementArrow_color e f⟩

section Graft
variable {B : Term X True t s} {u : ∀ i, ClosedTerm X True (t i)}

lemma refinementArrow_graft (h : B.HasFiniteFibers True) (r : ∀ i, Resolution R (u i))
    (l : (Resolution.graft h r).Layers) :
    H.refinementArrow (Resolution.graft h r) l = D.multiAction B
      (fun i => H.refinementArrow (r i) (fun j => l ⟨i, j⟩)) := by
  unfold refinementArrow
  rw [Resolution.graft_arcContext]
  exact D.multiAction_splice B (arcSites (Grafting.index B r))
    (clusterSplit (fun i => (r i).idx))
    (fun i => (r i).arcContext) (fun j => H.transition (l j))
    (.zero (fun _ => (H.iso_transition _).grade)) h
    (fun i => (r i).hasFiniteFibers_arcContext) (fun _ => H.hasFiniteFibers_transition _)

lemma refinementArrow_plug (q : Resolution R B) (r : ∀ i, Resolution R (u i))
    (l : q.Layers) (n : ∀ i, (r i).Layers) :
    H.refinementArrow (q.plug r) (q.plugLayers r l n) =
      D.multiAction q.cut
        (sumElim (fun i => H.refinementArrow (r i) (n i)) (fun j => H.transition (l j))) := by
  refine (H.refinementArrow_graft q.hasFiniteFibers (q.child r) (q.plugLayers r l n)).trans
    (congrArg (D.multiAction q.cut) (funext ?_))
  rintro (i|j)
  · rfl
  · exact H.refinementArrow_unit _ (l j)

end Graft

lemma refinementArrow_deepen (r : Resolution R x) (l : r.Layers)
    (n : (r.expand l).Layers) :
    H.refinementArrow (r.expand l) n * H.refinementArrow r l = H.refinementArrow r
      (r.deepen l n) := by
  let sub (i) : (l i).Layers := fun j => n ⟨i, j⟩
  have e : H.refinementArrow (r.expand l) n = D.multiAction r.arcContext
      (fun i => H.refinementArrow (l i) (sub i)) :=
    H.refinementArrow_graft r.hasFiniteFibers_arcContext l n
  rw [e]
  change D.multiAction r.arcContext _ *
    D.multiAction r.arcContext (fun i => H.transition (l i)) =
    D.multiAction r.arcContext (fun i => H.transition ((l i).expand (sub i)))
  rw [← D.multiAction_mul_left _ _ _
    (fun i =>
      (H.route_refinementArrow ((l i).becomes_expand (sub i))).join (H.route_transition _))
    (fun _ => (H.iso_refinementArrow _ _).grade) r.hasFiniteFibers_arcContext
    (fun _ => H.hasFiniteFibers_refinementArrow ..) (fun _ => H.hasFiniteFibers_transition _)]
  exact congrArg (D.multiAction r.arcContext)
    (funext (fun i => (H.transition_finer ((l i).becomes_expand (sub i))).symm))

lemma refinementArrow_triangle {r v w : Resolution R x}
    {l : r.Layers} {n : v.Layers} {p : r.Layers}
    (h : r.Becomes l v) (g : v.Becomes n w) (t : r.Becomes p w) :
    H.refinementArrow v n * H.refinementArrow r l = H.refinementArrow r p := by
  obtain ⟨n', g', e⟩ := H.refinementArrow_transfer h.marks g
  rw [e, H.refinementArrow_deepen]
  exact H.refinementArrow_unique g'.deepen t

lemma parallel_refinementArrow {s : P → Site M} {x : ∀ p, ClosedTerm X True (s p)}
    {r v : ResolutionFamily R x} {l : r.Layers}
    (h : r.Becomes l v) (p q : P) :
    D.Parallel (r.resolvedTerm δ) (v.resolvedTerm δ) p q
      (H.refinementArrow (r.pt p) (r.layerPt l p))
      (H.refinementArrow (r.pt q) (r.layerPt l q)) := by
  have e : r.resolvedTerm δ = fun w =>
      (r.pt w).arcContext.plug (fun j => δ (r.idx.key j)) :=
    funext (fun w => ((r.pt w).plug_arcContext_resolvedTerm δ).symm)
  have f : v.resolvedTerm δ = fun w =>
      (r.pt w).arcContext.plug (fun j => (l j).resolvedTerm δ w) :=
    funext (fun w => ((h w).resolvedTerm δ).trans ((r.pt w).plug_arcContext _).symm)
  rw [e, f]
  exact D.parallel_multiAction ⟨r.plot_arcContext, fun w => (r.pt w).hasFiniteFibers_arcContext⟩
    (fun _ j => δ (r.idx.key j)) (fun w j => (l j).resolvedTerm δ w)
    p q
    (fun j => H.transition ((l j).pt p))
    (fun j => H.transition ((l j).pt q))
    (fun j => H.parallel_transition (l j) p q)

end ExtensionData

variable {A : Context X True s a}

abbrev Resolution.fillLayers (q : Resolution R A) (r : Resolution R x)
    (l : q.Layers) (n : r.Layers) : (q.fill r).Layers :=
  q.plugLayers (fun _ => r) l (fun _ => n)

lemma Resolution.Becomes.fill {q q' : Resolution R A} {r r' : Resolution R x}
    {l : q.Layers} {n : r.Layers} (h : q.Becomes l q') (g : r.Becomes n r') :
    (q.fill r).Becomes (q.fillLayers r l n) (q'.fill r') :=
  h.plug (fun _ => g)

namespace ExtensionData
variable (H : ExtensionData D red m)

/-- Whiskering across a simultaneous refinement. -/
lemma refinementArrow_applyContext {q q' : Resolution R A} {l : q.Layers}
    (h : q.Becomes l q')
    {r : Resolution R x} {v : Resolution R y}
    {n : r.Layers} {o : v.Layers}
    {u w : Arrow C s}
    (sq : Arrow.Square (H.refinementArrow r n) (H.refinementArrow v o) u w) :
    Arrow.Square
      (H.refinementArrow (q.fill r) (q.fillLayers r l n))
      (H.refinementArrow (q.fill v) (q.fillLayers v l o))
      (D.applyContext (q.resolvedTerm δ) u)
      (D.applyContext (q'.resolvedTerm δ) w) := by
  let side (p : Arrow C s) :
      ∀ k, Arrow C (q.idx.sites (fun _ : Unit => s) k) :=
    sumElim (fun _ => p) (fun j => H.transition (l j))
  have g {p : Arrow C s} (i : p.IsIso) : ∀ k, (side p k).grade 0 := by
    rintro (_|j)
    · exact i.grade
    · exact (H.iso_transition _).grade
  have f {p : Arrow C s} (b : p.HasFiniteFibers True) : ∀ k, (side p k).HasFiniteFibers True := by
    rintro (_|j)
    · exact b
    · exact H.hasFiniteFibers_transition _

  have z := D.multiAction_side q.cut (.inl ())
    (side (H.refinementArrow r n)) (side (H.refinementArrow v o)) u w
    (by rintro (_|_) ne; exact (ne rfl).elim; rfl)
    sq (g (H.iso_refinementArrow _ _)) (g (H.iso_refinementArrow _ _)) q.hasFiniteFibers
    (f (H.hasFiniteFibers_refinementArrow _ _)) (f (H.hasFiniteFibers_refinementArrow _ _))
  have top := q.cut_partialSubstitution (fun j => δ (q.idx.key j))
    (fun k => (side (H.refinementArrow r n) k).src)
    (fun _ => (H.route_transition _).1)
  have bot := (q.cut_partialSubstitution (fun j => (l j).resolvedTerm δ)
    (fun k => (side (H.refinementArrow r n) k).tgt)
    (fun _ => (H.route_transition _).2)).trans
    (h.resolvedTerm δ).symm
  rw [top, bot] at z
  unfold Resolution.fillLayers Resolution.fill
  rw [H.refinementArrow_plug, H.refinementArrow_plug]
  exact z

end ExtensionData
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
variable {D : RestrictedTransport C True} {red : InterpretationMap C E F}
  {m : ArcEquivalences R δ F V}
  {x y z : ClosedTerm X True s}

lemma Coherent.constant (g : Coherent R X) {B : Term X True t s}
    {K : Sort*} (f : Resolution R B → K)
    (h : ∀ {r v}, Step r v → f r = f v)
    (r v : Resolution R B) : f r = f v := by
  induction g.connected r v with
  | rel _ _ p => exact h p
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e f => exact e.trans f

def Coherent.pick (g : Coherent R X) (B : Term X True t s) : Resolution R B :=
  (g.exists_resolution B).some

open _root_.CategoryTheory

namespace ExtensionData

variable (H : ExtensionData D red m)

abbrev isotopyArrow (_H : ExtensionData D red m) (r : MovingResolution P R x) (p q : P) :
    Arrow C s :=
  D.transportId (r.resolvedTerm δ) p q

lemma route_isotopyArrow (r : MovingResolution P R x) (p q : P) :
    (H.isotopyArrow r p q).Route ((r.pt p).resolvedTerm δ) ((r.pt q).resolvedTerm δ) :=
  ⟨rfl, rfl⟩

lemma iso_isotopyArrow (r : MovingResolution P R x) (p q : P) : (H.isotopyArrow r p q).IsIso :=
  D.transportId_iso (H.finitePlot_resolvedTerm r) p q

lemma patch_isotopyArrow (r : MovingResolution P R x) (p q : P) :
    m.patch (r.pt q) * red.mapArrow (H.isotopyArrow r p q) = m.patch (r.pt p) := by
  have run : red.mapArrow (H.isotopyArrow r p q) =
      V.transportId (fun w => F.mapRegular ((r.pt w).resolvedTerm δ)) p q :=
    RestrictedTransport.transportId_roll H.compatible (H.finitePlot_resolvedTerm r) p q
  have e := (m.parallel_patch r p q).balance.comm
  rw [V.transportId_const _ (Term.hasFiniteFibers_false _), (m.route_patch _).after] at e
  rw [run]
  exact e.symm

private def fineIso {r v : Resolution R x} (h : Refine r v) :
    gradedObject C (r.resolvedTerm δ) ≅ gradedObject C (v.resolvedTerm δ) :=
  isoOfArrow (H.iso_refinementArrow r h.choose) (H.route_refinementArrow h.choose_spec)

private lemma fineIso_underlyingArrow {r v : Resolution R x} {l : r.Layers}
    (g : Refine r v) (h : r.Becomes l v) :
    underlyingArrow (H.fineIso g) = H.refinementArrow r l :=
  (underlyingArrow_isoOfArrow (H.iso_refinementArrow r _)
      (H.route_refinementArrow g.choose_spec)).trans
    (H.refinementArrow_unique g.choose_spec h)

private def isotopyArrowIso (r : MovingResolution P R x) (p q : P) :
    gradedObject C ((r.pt p).resolvedTerm δ) ≅ gradedObject C ((r.pt q).resolvedTerm δ) :=
  isoOfArrow (H.iso_isotopyArrow r p q) (H.route_isotopyArrow r p q)

private lemma isotopyArrowIso_underlyingArrow (r : MovingResolution P R x) (p q : P) :
    underlyingArrow (H.isotopyArrowIso r p q) = H.isotopyArrow r p q :=
  underlyingArrow_isoOfArrow ..

private def diagram (x : ClosedTerm X True s) :
    SubdivisionTransport.Diagram R x (GradedObject (C.category s)) where
  val r := gradedObject C (r.resolvedTerm δ)
  finer := H.fineIso
  triangle h k l := by
    refine underlyingArrow_inj ?_
    rw [underlyingArrow_trans,
      H.fineIso_underlyingArrow h h.choose_spec,
      H.fineIso_underlyingArrow k k.choose_spec,
      H.fineIso_underlyingArrow l l.choose_spec]
    exact H.refinementArrow_triangle h.choose_spec k.choose_spec l.choose_spec
  move := H.isotopyArrowIso
  move_trans r p q z := by
    refine underlyingArrow_inj ?_
    rw [underlyingArrow_trans, H.isotopyArrowIso_underlyingArrow, H.isotopyArrowIso_underlyingArrow,
        H.isotopyArrowIso_underlyingArrow]
    exact D.transportId_trans (H.finitePlot_resolvedTerm r) p q z
  move_resolution r f p q := by
    refine underlyingArrow_inj ?_
    refine (H.isotopyArrowIso_underlyingArrow (r.pull f) p q).trans
      (Eq.trans ?_ (H.isotopyArrowIso_underlyingArrow r (f p) (f q)).symm)
    exact D.transportId_pull (H.finitePlot_resolvedTerm r) f p q
  square {P r v} h p q := by
    obtain ⟨l, Hl⟩ := h
    change r.Becomes l v at Hl
    refine underlyingArrow_inj ?_
    rw [underlyingArrow_trans, underlyingArrow_trans, H.isotopyArrowIso_underlyingArrow,
        H.isotopyArrowIso_underlyingArrow,
      H.fineIso_underlyingArrow _ (Hl p), H.fineIso_underlyingArrow _ (Hl q)]
    exact (H.parallel_refinementArrow Hl p q).balance.comm

private def coherence (x : ClosedTerm X True s) : Coherence (H.diagram x) :=
  (H.coherent.coherence _).some

private def coherenceIso (r v : Resolution R x) :
    gradedObject C (r.resolvedTerm δ) ≅ gradedObject C (v.resolvedTerm δ) :=
  (H.coherence x).cmp r v

private def cmp (r v : Resolution R x) : Arrow C s :=
  underlyingArrow (H.coherenceIso r v)

private lemma route_cmp (r v : Resolution R x) :
    (H.cmp r v).Route (r.resolvedTerm δ) (v.resolvedTerm δ) :=
  route_underlyingArrow _

private lemma iso_cmp (r v : Resolution R x) : (H.cmp r v).IsIso :=
  iso_underlyingArrow _

private lemma cmp_trans (r v w : Resolution R x) :
    H.cmp v w * H.cmp r v = H.cmp r w := by
  have e : H.coherenceIso r v ≪≫ H.coherenceIso v w = H.coherenceIso r w :=
    (H.coherence x).trans r v w
  exact (underlyingArrow_trans ..).symm.trans (congrArg underlyingArrow e)

private lemma cmp_refinementArrow {r v : Resolution R x} {l : r.Layers}
    (h : r.Becomes l v) :
    H.cmp r v = H.refinementArrow r l := by
  have e : H.fineIso ⟨l, h⟩ = H.coherenceIso r v :=
    (H.coherence x).finer ⟨l, h⟩
  exact (congrArg underlyingArrow e.symm).trans (H.fineIso_underlyingArrow _ h)

private lemma cmp_isotopyArrow (r : MovingResolution P R x) (p q : P) :
    H.cmp (r.pt p) (r.pt q) = H.isotopyArrow r p q := by
  have e : H.isotopyArrowIso r p q = H.coherenceIso (r.pt p) (r.pt q) :=
    (H.coherence x).move r p q
  exact (congrArg underlyingArrow e.symm).trans (H.isotopyArrowIso_underlyingArrow ..)

private lemma cmp_self (r : Resolution R x) : H.cmp r r = C.idArrow (r.resolvedTerm δ) :=
  (H.cmp_refinementArrow r.becomes_trivial).trans (H.refinementArrow_trivial r)

private structure BaseResolution (_H : ExtensionData D red m) (x : ClosedTerm X True s) where
  root : Resolution R x
  comparison : Arrow C s
  route : comparison.Route (root.resolvedTerm δ) x
  iso : comparison.IsIso
  sent : red.mapArrow comparison = m.patch root
  hasFiniteFibers (hx : x.HasFiniteFibers True) : root = Resolution.nil R hx ∧ comparison = C.idArrow x

private lemma baseResolution_exists (x : ClosedTerm X True s) :
    Nonempty (BaseResolution H x) := by
  by_cases hx : x.HasFiniteFibers True
  · exact ⟨⟨Resolution.nil R hx, C.idArrow x, ⟨(Resolution.nil_resolvedTerm ..).symm, rfl⟩,
      .point .., (red.mapArrow_idArrow x).trans (m.patch_nil hx).symm,
      fun _ => ⟨rfl, rfl⟩⟩⟩
  obtain ⟨r, i, e⟩ := H.hasGlobalLift x hx
  refine ⟨⟨r, C.isoArrow _ _ i, C.route_isoArrow .., C.iso_isoArrow ..,
    ?_, fun h => (hx h).elim⟩⟩
  unfold Interpretation.isoArrow
  rw [red.mapArrow_arrow, e]
  exact m.isoArrow_patchIso r

private def baseResolution (x : ClosedTerm X True s) : BaseResolution H x :=
  (H.baseResolution_exists x).some

def resolutionArrow (r : Resolution R x) : Arrow C s :=
  (H.baseResolution x).comparison * H.cmp r (H.baseResolution x).root

lemma route_resolutionArrow (r : Resolution R x) :
    (H.resolutionArrow r).Route (r.resolvedTerm δ) x :=
  (H.baseResolution x).route.mul (H.route_cmp ..)

lemma iso_resolutionArrow (r : Resolution R x) : (H.resolutionArrow r).IsIso :=
  (H.baseResolution x).iso.mul (H.iso_cmp ..) ((H.baseResolution x).route.join (H.route_cmp ..))

private lemma resolutionArrow_cmp (r v : Resolution R x) :
    H.resolutionArrow v * H.cmp r v = H.resolutionArrow r := by
  unfold resolutionArrow
  rw [mul_assoc, H.cmp_trans]

lemma resolutionArrow_refinementArrow {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    H.resolutionArrow v * H.refinementArrow r l = H.resolutionArrow r := by
  rw [← H.cmp_refinementArrow h, H.resolutionArrow_cmp]

lemma resolutionArrow_isotopyArrow (r : MovingResolution P R x) (p q : P) :
    H.resolutionArrow (r.pt q) * H.isotopyArrow r p q = H.resolutionArrow (r.pt p) := by
  rw [← H.cmp_isotopyArrow, H.resolutionArrow_cmp]

private lemma patch_cmp_of_step {r v : Resolution R x} (h : Step r v) :
    m.patch v * red.mapArrow (H.cmp r v) = m.patch r := by
  cases h with
  | finer e =>
    obtain ⟨l, h⟩ := e
    rw [H.cmp_refinementArrow h, H.patch_refinementArrow h]
  | move r p q => rw [H.cmp_isotopyArrow,H.patch_isotopyArrow]

private lemma baseResolution_resolutionArrow (x : ClosedTerm X True s) :
    H.resolutionArrow (H.baseResolution x).root = (H.baseResolution x).comparison := by
  rw [resolutionArrow, H.cmp_self, (H.baseResolution x).route.before]

lemma red_resolutionArrow (r : Resolution R x) :
    red.mapArrow (H.resolutionArrow r) = m.patch r := by
  let ok (w : Resolution R x) := red.mapArrow (H.resolutionArrow w) = m.patch w
  have step {v w : Resolution R x} (h : Step v w) : ok v = ok w := by
    unfold ok
    rw [← H.resolutionArrow_cmp v w, ← H.patch_cmp_of_step h,
      red.mapArrow_mul _ _ ((H.route_resolutionArrow _).join (H.route_cmp ..))]
    have t := (H.route_cmp v w).mapArrow red

    exact propext ⟨
      ((H.iso_cmp v w).mapArrow red).epi
        (((H.route_resolutionArrow w).mapArrow red).join t) ((m.route_patch w).join t),
      fun e => congrArg (· * _) e⟩
  rw [show (red.mapArrow (H.resolutionArrow r) = m.patch r) = ok r from rfl,
    H.coherent.constant ok step r (H.baseResolution x).root]
  unfold ok
  rw [H.baseResolution_resolutionArrow]
  exact (H.baseResolution x).sent

lemma resolutionArrow_nil (hx : x.HasFiniteFibers True) :
    H.resolutionArrow (Resolution.nil R hx) = C.idArrow x := by
  rw [← ((H.baseResolution x).hasFiniteFibers hx).1, H.baseResolution_resolutionArrow]
  exact ((H.baseResolution x).hasFiniteFibers hx).2

lemma resolutionArrow_same {r : Resolution R x} {v : Resolution R y} (e : x = y)
    (h : r.marks = v.marks) : H.resolutionArrow r = H.resolutionArrow v := by
  cases e
  have t : r.Becomes r.trivialLayers v :=
    h.symm.trans r.becomes_trivial.eq
  rw [← H.resolutionArrow_refinementArrow t, H.refinementArrow_trivial,
      Resolution.resolvedTerm_congr h,
    (H.route_resolutionArrow v).before]

lemma resolutionArrow_empty (r : Resolution R x) (h : r.marks = ∅) (hx : x.HasFiniteFibers True) :
    H.resolutionArrow r = C.idArrow x :=
  (H.resolutionArrow_same rfl (h.trans (Resolution.nil_marks R hx).symm)).trans
    (H.resolutionArrow_nil hx)

include H in
lemma wire_lift (k : R.Key) :
    ∃ i : C.iso (δ k) (wire R X k), red.mapArrow (C.isoArrow _ _ i) = m.arc k := by
  have r := H.route_resolutionArrow (Resolution.unit R X k)
  rw [Resolution.unit_resolvedTerm] at r

  obtain ⟨i, e⟩ := (H.iso_resolutionArrow _).write r
  exact ⟨i, by rw [e, H.red_resolutionArrow, m.patch_unit]⟩

end ExtensionData
end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
