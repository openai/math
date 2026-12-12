import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ResolutionArrows

/-!
Resolution arrows define the action of a context on unrestricted terms. The actions commute at
distinct inputs.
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
variable {D : RestrictedTransport C True} {red : InterpretationMap C E F}
  {m : ArcEquivalences R δ F V}
  {x y z : ClosedTerm X True s}

namespace ExtensionData

variable (H : ExtensionData D red m)

def Lift (r : Resolution R x) (v : Resolution R y) (b u : Arrow C s) : Prop :=
  Arrow.Square (H.resolutionArrow r) (H.resolutionArrow v) b u

structure ResolutionIso (r r' : Resolution R x) (p : Arrow C s) : Prop where
  route : p.Route (r.resolvedTerm δ) (r'.resolvedTerm δ)
  iso : p.IsIso
  resolutionArrow : H.resolutionArrow r' * p = H.resolutionArrow r

lemma resolutionIso_refinementArrow {r v : Resolution R x} {l : r.Layers} (h : r.Becomes l v) :
    H.ResolutionIso r v (H.refinementArrow r l) :=
  ⟨H.route_refinementArrow h, H.iso_refinementArrow .., H.resolutionArrow_refinementArrow h⟩

lemma resolutionIso_isotopyArrow (r : MovingResolution P R x) (p q : P) :
    H.ResolutionIso (r.pt p) (r.pt q) (H.isotopyArrow r p q) :=
  ⟨H.route_isotopyArrow .., H.iso_isotopyArrow .., H.resolutionArrow_isotopyArrow ..⟩

lemma span_lift (r : Resolution R x) (v : Resolution R y) :
    Arrow.InducedByHomMap (r.resolvedTerm δ) (v.resolvedTerm δ) x y (H.Lift r v) :=
  (Arrow.InducedByHomMap.down (H.iso_resolutionArrow r) (H.iso_resolutionArrow v)).ends
    (H.route_resolutionArrow _).1 (H.route_resolutionArrow _).1
    (H.route_resolutionArrow _).2 (H.route_resolutionArrow _).2

lemma span_lift' (r : Resolution R x) (v : Resolution R y) :
    Arrow.InducedByHomMap x y (r.resolvedTerm δ) (v.resolvedTerm δ) (fun u b => H.Lift r v b u) :=
  (Arrow.InducedByHomMap.up (H.iso_resolutionArrow r) (H.iso_resolutionArrow v)).ends
    (H.route_resolutionArrow _).2 (H.route_resolutionArrow _).2
    (H.route_resolutionArrow _).1 (H.route_resolutionArrow _).1

def up (r : Resolution R x) (v : Resolution R y) : Arrow C s → Arrow C s :=
  Arrow.ascend (H.resolutionArrow r) (H.resolutionArrow v)

def down (r : Resolution R x) (v : Resolution R y) : Arrow C s → Arrow C s :=
  Arrow.descend (H.resolutionArrow r) (H.resolutionArrow v)

lemma lift_up (r : Resolution R x) (v : Resolution R y)
    {u : Arrow C s} (h : u.Route x y) :
    H.Lift r v (H.up r v u) u := by
  refine Arrow.Square.up ?_ (H.iso_resolutionArrow v)
  rw [(H.route_resolutionArrow r).2, (H.route_resolutionArrow v).2]
  exact h

lemma lift_down (r : Resolution R x) (v : Resolution R y)
    {b : Arrow C s} (h : b.Route (r.resolvedTerm δ) (v.resolvedTerm δ)) :
    H.Lift r v b (H.down r v b) := by
  refine Arrow.Square.down ?_ (H.iso_resolutionArrow r)
  rw [(H.route_resolutionArrow r).1, (H.route_resolutionArrow v).1]
  exact h

lemma lift_exists (r : Resolution R x) (v : Resolution R y)
    {u : Arrow C s} (h : u.Route x y) : ∃ b, H.Lift r v b u :=
  ⟨_, H.lift_up r v h⟩

lemma lift_point (r : Resolution R x) :
    H.Lift r r (C.idArrow (r.resolvedTerm δ)) (C.idArrow x) := by
  have := Arrow.Square.point (H.resolutionArrow r)
  rw [(H.route_resolutionArrow r).1, (H.route_resolutionArrow r).2] at this
  exact this

lemma lift_nil (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    {u : Arrow C s} (h : u.Route x y) :
    H.Lift (Resolution.nil R hx) (Resolution.nil R hy) u u := by
  unfold Lift
  rw [resolutionArrow_nil, resolutionArrow_nil, ← h.1, ← h.2]
  exact .refl u

variable {r : Resolution R x} {v : Resolution R y} {b u : Arrow C s}

namespace Lift
variable {H}

lemma sq (h : H.Lift r v b u) : Arrow.Square (H.resolutionArrow r) (H.resolutionArrow v) b u := h

lemma resolved_ends (h : H.Lift r v b u) : b.Route (r.resolvedTerm δ) (v.resolvedTerm δ) :=
  ⟨h.sq.top.1.trans (H.route_resolutionArrow r).1, h.sq.top.2.trans (H.route_resolutionArrow v).1⟩

lemma unrestricted (h : H.Lift r v b u) : u.Route x y :=
  ⟨h.sq.bot.1.trans (H.route_resolutionArrow r).2, h.sq.bot.2.trans (H.route_resolutionArrow v).2⟩

lemma hasFiniteFibers (h : H.Lift r v b u) : b.HasFiniteFibers True :=
  h.resolved_ends.hasFiniteFibers (H.hasFiniteFibers_resolvedTerm r)
    (H.hasFiniteFibers_resolvedTerm v)

lemma unique_resolved (h : H.Lift r v b u) {b'} (k : H.Lift r v b' u) : b = b' :=
  h.sq.top_unique k (H.iso_resolutionArrow v)

lemma unrestricted_unique (h : H.Lift r v b u) {u'} (k : H.Lift r v b u') : u = u' :=
  h.sq.bot_unique k (H.iso_resolutionArrow r)

lemma grade (h : H.Lift r v b u) {i} (g : u.grade i) : b.grade i :=
  (h.sq.grade_iff (H.iso_resolutionArrow r) (H.iso_resolutionArrow v)).mpr g

lemma mul {w : Resolution R z} {c t} (h : H.Lift v w c t) (k : H.Lift r v b u) :
    H.Lift r w (c * b) (t * u) :=
  h.sq.mul k

lemma smul (h : H.Lift r v b u) (k : ℂ) : H.Lift r v (k • b) (k • u) :=
  h.sq.smul k

lemma same {x' y' : ClosedTerm X True s} {r' : Resolution R x'} {v' : Resolution R y'}
    (h : H.Lift r v b u) (ex : x = x') (ey : y = y')
    (er : r.marks = r'.marks) (ev : v.marks = v'.marks) :
    H.Lift r' v' b u := by
  unfold Lift
  rw [← H.resolutionArrow_same ex er, ← H.resolutionArrow_same ey ev]
  exact h

lemma send (h : H.Lift r v b u) :
    Arrow.Square (m.patch r) (m.patch v) (red.mapArrow b) (red.mapArrow u) := by
  rw [← H.red_resolutionArrow, ← H.red_resolutionArrow]
  exact h.sq.mapArrow red

variable {r' : Resolution R x} {v' : Resolution R y} {b' p q : Arrow C s}

lemma before (h : H.Lift r' v' b' u)
    (hp : H.ResolutionIso r r' p) (hq : H.ResolutionIso v v' q)
    (sq : Arrow.Square p q b b') :
    H.Lift r v b u := by
  have := sq.stack h.sq
  rw [hp.resolutionArrow, hq.resolutionArrow] at this
  exact this

lemma between (h : H.Lift r v b u) (h' : H.Lift r' v' b' u)
    (hp : H.ResolutionIso r r' p) (hq : H.ResolutionIso v v' q) :
    Arrow.Square p q b b' := by
  have t : b'.Route p.tgt q.tgt := by
    rw [hp.route.2, hq.route.2]
    exact h'.resolved_ends
  have sq := Arrow.Square.up t hq.iso
  rw [h.unique_resolved (h'.before hp hq sq)]
  exact sq

end Lift

variable {A : Context X True s a}

private def candidate (q : Resolution R A) (r : Resolution R x) (v : Resolution R y)
    (u : Arrow C s) : Arrow C a :=
  H.down (q.fill r) (q.fill v) (D.applyContext (q.resolvedTerm δ) (H.up r v u))

private lemma lift_candidate (q : Resolution R A) (h : H.Lift r v b u) :
    H.Lift (q.fill r) (q.fill v)
      (D.applyContext (q.resolvedTerm δ) b) (H.candidate q r v u) := by
  unfold candidate
  rw [← h.unique_resolved (H.lift_up r v h.unrestricted)]
  apply H.lift_down
  rw [Resolution.fill_resolvedTerm, Resolution.fill_resolvedTerm]
  exact h.resolved_ends.applyContext D.toContextAction _

private lemma candidate_finer {q q' : Resolution R A}
    {r' : Resolution R x} {v' : Resolution R y}
    {l : q.Layers} {n : r.Layers} {o : v.Layers}
    (hq : q.Becomes l q') (hr : r.Becomes n r') (hv : v.Becomes o v')
    (ru : u.Route x y) :
    H.candidate q r v u = H.candidate q' r' v' u := by
  obtain ⟨c, h⟩ := H.lift_exists r v ru
  obtain ⟨c', h'⟩ := H.lift_exists r' v' ru
  have sq := h.between h' (H.resolutionIso_refinementArrow hr) (H.resolutionIso_refinementArrow hv)
  exact (H.lift_candidate q h).unrestricted_unique
    ((H.lift_candidate q' h').before
      (H.resolutionIso_refinementArrow (hq.fill hr)) (H.resolutionIso_refinementArrow (hq.fill hv))
      (H.refinementArrow_applyContext hq sq))

include H in
lemma parallel_fill {s : P → Site M} {a : P → Site N}
    {x y : ∀ p, ClosedTerm X True (s p)}
    {A : ∀ p, Context X True (s p) (a p)}
    (q : ResolutionFamily R A) (r : ResolutionFamily R x) (v : ResolutionFamily R y)
    {p k : P} {c c'}
    (h : D.Parallel (r.resolvedTerm δ) (v.resolvedTerm δ) p k c c') :
    D.Parallel ((q.fill r).resolvedTerm δ) ((q.fill v).resolvedTerm δ) p k
      (D.applyContext ((q.pt p).resolvedTerm δ) c) (D.applyContext ((q.pt k).resolvedTerm δ)
          c') := by
  have er : (q.fill r).resolvedTerm δ =
      fun w => Context.fill ((q.pt w).resolvedTerm δ) ((r.pt w).resolvedTerm δ) :=
    funext (fun w => (q.pt w).fill_resolvedTerm (r.pt w) δ)
  have ev : (q.fill v).resolvedTerm δ =
      fun w => Context.fill ((q.pt w).resolvedTerm δ) ((v.pt w).resolvedTerm δ) :=
    funext (fun w => (q.pt w).fill_resolvedTerm (v.pt w) δ)
  rw [er, ev]
  exact h.applyContext (H.finitePlot_resolvedTerm q)

private lemma candidate_movingResolution (q : MovingResolution P R A) (r : MovingResolution P R x)
    (v : MovingResolution P R y) (p k : P) (ru : u.Route x y) :
    H.candidate (q.pt p) (r.pt p) (v.pt p) u =
      H.candidate (q.pt k) (r.pt k) (v.pt k) u := by
  obtain ⟨c, h⟩ := H.lift_exists (r.pt p) (v.pt p) ru
  obtain ⟨c', h'⟩ := H.lift_exists (r.pt k) (v.pt k) ru
  have sq := h.between h' (H.resolutionIso_isotopyArrow r p k) (H.resolutionIso_isotopyArrow v p k)
  have beam := RestrictedTransport.Parallel.of_balance (D := D) (p := p) (q := k)
    (H.finitePlot_resolvedTerm r) (H.finitePlot_resolvedTerm v) sq
  exact (H.lift_candidate (q.pt p) h).unrestricted_unique
    ((H.lift_candidate (q.pt k) h').before
      (H.resolutionIso_isotopyArrow (q.fill r) p k) (H.resolutionIso_isotopyArrow (q.fill v) p k)
      (H.parallel_fill q r v beam).balance)

private lemma candidate_same
    (q : Resolution R A) (r : Resolution R x) (v : Resolution R y)
    (q' : Resolution R A) (r' : Resolution R x) (v' : Resolution R y)
    (ru : u.Route x y) :
    H.candidate q r v u = H.candidate q' r' v' u := by
  calc
    _ = H.candidate q' r v u := by
      refine H.coherent.constant (fun t => H.candidate t r v u) ?_ q q'
      intro _ _ h
      cases h with
      | finer e =>
        exact H.candidate_finer e.choose_spec r.becomes_trivial v.becomes_trivial ru
      | move t p k =>
        exact H.candidate_movingResolution t (r.const _) (v.const _) p k ru

    _ = H.candidate q' r' v u := by
      refine H.coherent.constant (fun t => H.candidate q' t v u) ?_ r r'
      intro _ _ h
      cases h with
      | finer e =>
        exact H.candidate_finer q'.becomes_trivial e.choose_spec v.becomes_trivial ru
      | move t p k =>
        exact H.candidate_movingResolution (q'.const _) t (v.const _) p k ru
    _ = _ := by
      refine H.coherent.constant (fun t => H.candidate q' r' t u) ?_ v v'
      intro _ _ h
      cases h with
      | finer e =>
        exact H.candidate_finer q'.becomes_trivial r'.becomes_trivial e.choose_spec ru
      | move t p k =>
        exact H.candidate_movingResolution (q'.const _) (r'.const _) t p k ru

private lemma candidate_spans (q : Resolution R A) (r : Resolution R x) (v : Resolution R y) :
    Arrow.InducedByHomMap x y (A.fill x) (A.fill y)
      (fun u w => w = H.candidate q r v u) := by
  have act : Arrow.InducedByHomMap (r.resolvedTerm δ) (v.resolvedTerm δ)
      ((q.fill r).resolvedTerm δ) ((q.fill v).resolvedTerm δ)
      (fun c f => f = D.applyContext (q.resolvedTerm δ) c) := by
    rw [Resolution.fill_resolvedTerm, Resolution.fill_resolvedTerm]
    exact .applyContext ..
  refine ((H.span_lift' r v).compose
    (act.compose (H.span_lift (q.fill r) (q.fill v)))).imply ?_
  rintro u w _ _ ⟨c, h, f, rfl, k⟩
  exact k.unrestricted_unique (H.lift_candidate q h)

def contextAction : ContextAction C where
  act A := (H.candidate_spans (H.coherent.pick A) (H.coherent.pick _) (H.coherent.pick _)).lift

private lemma applyContext_eq (q : Resolution R A) (r : Resolution R x) (v : Resolution R y)
    (hu : u.Route x y) :
    H.contextAction.applyContext A u = H.candidate q r v u := by
  refine Eq.trans ?_
    (H.candidate_same (H.coherent.pick A) (H.coherent.pick x) (H.coherent.pick y) q r v hu)
  obtain ⟨c, rfl⟩ := hu.write
  exact (H.candidate_spans _ _ _).lift_rel c

lemma Lift.applyContext {H : ExtensionData D red m} (h : H.Lift r v b u) (q : Resolution R A) :
    H.Lift (q.fill r) (q.fill v)
      (D.applyContext (q.resolvedTerm δ) b) (H.contextAction.applyContext A u) := by
  rw [H.applyContext_eq q r v h.unrestricted]
  exact H.lift_candidate q h

lemma red_applyContext (A : Context X True s a) (u : Arrow C s) :
    red.mapArrow (H.contextAction.applyContext A u) = V.applyContext (F.context A)
      (red.mapArrow u) := by
  let q := H.coherent.pick A
  obtain ⟨c, h⟩ := H.lift_exists (H.coherent.pick _) (H.coherent.pick _) u.route
  have w := m.patch_applyContext q _ _ h.send
  have top : red.mapArrow (D.applyContext (q.resolvedTerm δ) c) =
      V.applyContext (F.context (q.resolvedTerm δ)) (red.mapArrow c) :=
    H.compatible.action _ c (H.hasFiniteFibers_resolvedTerm q) h.hasFiniteFibers
  rw [← top] at w
  exact (h.applyContext q).send.bot_unique w (m.iso_patch _)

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

/-! To transfer equations we choose resolutions for the terms. -/

open Set
open Subdivision.Mark (post)

variable {B : Manifold.Collars.CollaredPiece 2} {b : Site B}
  {A : Context X True s a} {J : Context X True a b}

namespace Resolution

lemma fill_marks (q : Resolution R A) (r : Resolution R x) :
    (q.fill r).marks = q.marks ∪ post (A.placements ()) '' r.marks := by
  refine (q.plug_marks _).trans (congrArg (q.marks ∪ ·) ?_)
  change (⋃ _ : Unit, post (A.placements ()) '' r.marks) = _
  rw [iUnion_const]

lemma id_marks (r : Resolution R x) :
    ((nil R (x := Context.id X s) Term.HasFiniteFibers.id).fill r).marks = r.marks := by
  rw [fill_marks, nil_marks, empty_union, Context.id_e]
  exact image_id _

lemma fill_nil_marks (h : A.HasFiniteFibers True) (hx : x.HasFiniteFibers True) :
    ((nil R h).fill (nil R hx)).marks = ∅ := by
  rw [fill_marks, nil_marks, nil_marks, image_empty, empty_union]

lemma fill_pre_marks (p : Resolution R J) (q : Resolution R A) (r : Resolution R x) :
    ((p.pre q).fill r).marks = (p.fill (q.fill r)).marks := by
  rw [fill_marks, pre_marks, fill_marks, fill_marks, Context.pre_e,
    image_union, image_image, union_assoc]
  rfl

variable {T : Term X True t s}
  {c f : ∀ i, ClosedTerm X True (t i)}

lemma fill_partialSubstitution_marks (q : Resolution R T)
    (r : ∀ i, Resolution R (c i)) (v : ∀ i, Resolution R (f i)) (i : I)
    (h : ∀ j, j ≠ i → (r j).marks = (v j).marks) :
    ((q.partialSubstitution r i).fill (v i)).marks = (q.plug v).marks := by
  rw [fill_marks, partialSubstitution_marks, plug_marks, Term.partialSubstitution_placements,
      union_assoc]
  refine congrArg (q.marks ∪ ·) (Set.ext fun m => ⟨?_, ?_⟩)
  · rintro (g|g)
    · obtain ⟨j, g⟩ := mem_iUnion.mp g
      obtain ⟨ne, g⟩ := mem_iUnion.mp g
      rw [h j ne] at g
      exact mem_iUnion.mpr ⟨j, g⟩
    · exact mem_iUnion.mpr ⟨i, g⟩
  · intro g
    obtain ⟨j, g⟩ := mem_iUnion.mp g
    by_cases e : j = i
    · subst j
      exact Or.inr g
    · rw [← h j e] at g
      exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨e, g⟩⟩)

end Resolution

namespace ExtensionData

variable (H : ExtensionData D red m)

private lemma applyContext_idArrow (A : Context X True s a) (x : ClosedTerm X True s) :
    H.contextAction.applyContext A (C.idArrow x) = C.idArrow (A.fill x) := by
  let q := H.coherent.pick A
  let r := H.coherent.pick x
  have h := (H.lift_point r).applyContext q
  rw [D.applyContext_idArrow _ _ (H.hasFiniteFibers_resolvedTerm q)
      (H.hasFiniteFibers_resolvedTerm r),
    ← q.fill_resolvedTerm r δ] at h
  exact h.unrestricted_unique (H.lift_point _)

private lemma applyContext_mul (A : Context X True s a) (u v : Arrow C s)
    (e : u.src = v.tgt) :
    H.contextAction.applyContext A (u * v) = H.contextAction.applyContext A u *
      H.contextAction.applyContext A v := by
  let q := H.coherent.pick A
  obtain ⟨c, h⟩ := H.lift_exists (H.coherent.pick v.tgt) (H.coherent.pick u.tgt)
    (u := u) ⟨e, rfl⟩
  obtain ⟨c', k⟩ := H.lift_exists (H.coherent.pick _) (H.coherent.pick _) v.route
  have w := (h.mul k).applyContext q
  rw [D.applyContext_mul _ _ _ (h.resolved_ends.join k.resolved_ends)
      (H.hasFiniteFibers_resolvedTerm q) h.hasFiniteFibers k.hasFiniteFibers] at w
  exact w.unrestricted_unique ((h.applyContext q).mul (k.applyContext q))

private lemma applyContext_id (u : Arrow C s) :
    H.contextAction.applyContext (Context.id X s) u = u := by
  obtain ⟨c, h⟩ := H.lift_exists (H.coherent.pick _) (H.coherent.pick _) u.route
  have w := h.applyContext (Resolution.nil R (x := Context.id X s) Term.HasFiniteFibers.id)
  rw [Resolution.nil_resolvedTerm, D.applyContext_id _ h.hasFiniteFibers] at w
  exact (w.same (Context.fill_id _) (Context.fill_id _)
    (Resolution.id_marks _) (Resolution.id_marks _)).unrestricted_unique h

private lemma applyContext_pre (J : Context X True a b) (A : Context X True s a)
    (u : Arrow C s) :
    H.contextAction.applyContext (J.pre A) u = H.contextAction.applyContext J
      (H.contextAction.applyContext A u) := by
  let p := H.coherent.pick J
  let q := H.coherent.pick A
  obtain ⟨c, h⟩ := H.lift_exists (H.coherent.pick _) (H.coherent.pick _) u.route
  have w := h.applyContext (p.pre q)
  rw [Resolution.pre_resolvedTerm,
    D.applyContext_pre _ _ _ (H.hasFiniteFibers_resolvedTerm p) (H.hasFiniteFibers_resolvedTerm q) h.hasFiniteFibers] at w
  exact (w.same (Context.fill_pre ..) (Context.fill_pre ..)
    (p.fill_pre_marks ..) (p.fill_pre_marks ..)).unrestricted_unique
    ((h.applyContext q).applyContext p)

lemma extendsRestricted_applyContext (h : A.HasFiniteFibers True) {u : Arrow C s}
    (hu : u.HasFiniteFibers True) :
    H.contextAction.applyContext A u = D.applyContext A u := by
  have w := ((H.lift_nil hu.1 hu.2 u.route).applyContext (Resolution.nil R h)).sq
  rw [H.resolutionArrow_empty _ (Resolution.fill_nil_marks h hu.1) (h.fill hu.1),
      H.resolutionArrow_empty _ (Resolution.fill_nil_marks h hu.2) (h.fill hu.2),
      Resolution.nil_resolvedTerm] at w
  exact w.of_point_point.symm

section Interchange

variable {T : Term X True t s}
  {x y : ∀ i, ClosedTerm X True (t i)}

private abbrev picked (x : ∀ i, ClosedTerm X True (t i)) (i) :=
  H.coherent.pick (x i)

private abbrev resolvedFamily (x : ∀ i, ClosedTerm X True (t i)) (i) :=
  (H.picked x i).resolvedTerm δ

private lemma side (q : Resolution R T)
    (c : ∀ i, ClosedTerm X True (t i)) (i)
    (hx : ∀ j, j ≠ i → x j = c j)
    (hy : ∀ j, j ≠ i → y j = c j)
    {b u} (h : H.Lift (H.coherent.pick (x i)) (H.coherent.pick (y i)) b u) :
    H.Lift (q.plug (H.picked x)) (q.plug (H.picked y))
      (D.applyContext ((q.resolvedTerm δ).partialSubstitution (H.resolvedFamily c) i) b)
      (H.contextAction.applyContext (T.partialSubstitution c i) u) := by
  have w := h.applyContext (q.partialSubstitution (H.picked c) i)
  rw [Resolution.partialSubstitution_resolvedTerm] at w
  exact w.same (T.fill_partialSubstitution_at c i x hx) (T.fill_partialSubstitution_at c i y hy)
    (q.fill_partialSubstitution_marks (H.picked c) (H.picked x) i
      (fun j ne => congrArg (fun z => (H.coherent.pick z).marks) (hx j ne).symm))
    (q.fill_partialSubstitution_marks (H.picked c) (H.picked y) i
      (fun j ne => congrArg (fun z => (H.coherent.pick z).marks) (hy j ne).symm))

private lemma corner (q : Resolution R T)
    (x y : ∀ i, ClosedTerm X True (t i))
    {i j} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    {b u c v}
    (hi : H.Lift (H.coherent.pick (x i)) (H.coherent.pick (y i)) b u)
    (hj : H.Lift (H.coherent.pick (x j)) (H.coherent.pick (y j)) c v) :
    H.Lift (q.plug (H.picked x)) (q.plug (H.picked y))
      (D.applyContext ((q.resolvedTerm δ).partialSubstitution (H.resolvedFamily y) i) b *
       D.applyContext ((q.resolvedTerm δ).partialSubstitution (H.resolvedFamily x) j) c)
      (H.contextAction.applyContext (T.partialSubstitution y i) u * H.contextAction.applyContext
          (T.partialSubstitution x j) v) := by
  classical
  let z (k) := if k = j then y k else x k
  have zx (k) (n : k ≠ j) : z k = x k := ite_eq_right n
  have zy (k) (n : k ≠ i) : z k = y k := by
    by_cases m : k = j
    · exact ite_eq_left m
    exact (zx k m).trans (rest k n m)
  have hi' : H.Lift (H.coherent.pick (z i)) (H.coherent.pick (y i)) b u := by
    rw [zx i ne]
    exact hi
  have hj' : H.Lift (H.coherent.pick (x j)) (H.coherent.pick (z j)) c v := by
    rw [zy j ne.symm]
    exact hj
  exact (H.side (x := z) (y := y) q y i zy (fun _ _ => rfl) hi').mul
    (H.side (x := x) (y := z) q x j (fun _ _ => rfl) zx hj')

private lemma swap (T : Term X True t s) (x y : ∀ i, ClosedTerm X True (t i))
    {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (u : Arrow C (t i)) (v : Arrow C (t j))
    (sx : u.src = x i) (sy : u.tgt = y i)
    (tx : v.src = x j) (ty : v.tgt = y j)
    {d e} (gu : u.grade d) (gv : v.grade e) :
    H.contextAction.applyContext (T.partialSubstitution y i) u * H.contextAction.applyContext
      (T.partialSubstitution x j) v =
      koszulSign d e •
      (H.contextAction.applyContext (T.partialSubstitution y j) v * H.contextAction.applyContext
          (T.partialSubstitution x i) u) := by
  let q := H.coherent.pick T
  obtain ⟨b, hi⟩ := H.lift_exists (H.coherent.pick (x i)) (H.coherent.pick (y i))
    (u := u) ⟨sx, sy⟩
  obtain ⟨c, hj⟩ := H.lift_exists (H.coherent.pick (x j)) (H.coherent.pick (y j))
    (u := v) ⟨tx, ty⟩
  have w := H.corner q x y ne rest hi hj
  rw [D.swap (q.resolvedTerm δ) (H.resolvedFamily x) (H.resolvedFamily y) ne
    (fun k a b => congrArg (fun z => (H.coherent.pick z).resolvedTerm δ) (rest k a b))
    b c hi.resolved_ends.1 hi.resolved_ends.2 hj.resolved_ends.1 hj.resolved_ends.2 (hi.grade gu) (hj.grade gv)
    (H.hasFiniteFibers_resolvedTerm q)
    (fun i => H.hasFiniteFibers_resolvedTerm (H.coherent.pick (x i)))
    (fun i => H.hasFiniteFibers_resolvedTerm (H.coherent.pick (y i)))] at w

  exact w.unrestricted_unique
    ((H.corner q x y ne.symm (fun k a b => rest k b a) hj hi).smul _)

end Interchange

def functorialAction : FunctorialAction C where
  toContextAction := H.contextAction
  applyContext_idArrow := H.applyContext_idArrow
  applyContext_mul := H.applyContext_mul
  applyContext_id := H.applyContext_id
  applyContext_pre := H.applyContext_pre
  swap := H.swap

end ExtensionData
end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
