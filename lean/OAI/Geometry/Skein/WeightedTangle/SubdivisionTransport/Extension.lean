import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ContextAction
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ParallelFamilies

/-!
Locally compatible comparisons of resolutions extend restricted transport to arbitrary term paths
and commute with reduction.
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

open _root_.CategoryTheory Filter _root_.Topology Set

private lemma via_eqv {A B : Type*} {r : A → A → Prop}
    (f : A → B) (h : ∀ {a b}, r a b → f a = f b)
    {a b} (e : Relation.EqvGen r a b) :
    f a = f b := by
  induction e with
  | rel _ _ p => exact h p
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e f => exact e.trans f

abbrev Nearby (P : Topology.Prism) (h : ∀ {Q : Topology.Prism}, (Q ⟶ P) → Prop) :=
  ∀ p, ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ U → h f

lemma Nearby.pair {h k : ∀ {Q : Topology.Prism}, (Q ⟶ P) → Prop}
    (a : Nearby P h) (b : Nearby P k) : Nearby P (fun f => h f ∧ k f) := by
  intro p
  obtain ⟨u, hu, r⟩ := a p
  obtain ⟨v, hv, t⟩ := b p
  exact ⟨u ∩ v, inter_mem hu hv, fun f hf =>
    ⟨r f (hf.trans inter_subset_left), t f (hf.trans inter_subset_right)⟩⟩

lemma Nearby.imply {h k : ∀ {Q : Topology.Prism}, (Q ⟶ P) → Prop}
    (a : Nearby P h) (e : ∀ {Q : Topology.Prism} (f : Q ⟶ P), h f → k f) :
    Nearby P k := by
  intro p
  obtain ⟨u, hu, r⟩ := a p
  exact ⟨u, hu, fun f hf => e f (r f hf)⟩

namespace ExtensionData

variable (H : ExtensionData D red m)
variable {s : P → Site M} {x y z : ∀ p, ClosedTerm X True (s p)}

include H in
lemma near_resolutionFamily {t : P → ∀ i, Site (L i)} {B : ∀ p, Term X True (t p) (s p)}
    (h : TermPlot B) :
    Nearby P (fun f => Nonempty (ResolutionFamily R (fun w => B (f w)))) :=
  (H.coherent.locallyResolvable h).exists_resolutionFamily

def liftParallelTransport (r : ResolutionFamily R x) (v : ResolutionFamily R y) :
    ParallelTransport C x y :=
  (ParallelTransport.ofParallel D (H.finitePlot_resolvedTerm r) (H.finitePlot_resolvedTerm v)).drop
    x y
    (fun p => H.resolutionArrow (r.pt p)) (fun p => H.resolutionArrow (v.pt p))
    (fun _ => H.route_resolutionArrow _) (fun _ => H.route_resolutionArrow _)
    (fun _ => H.iso_resolutionArrow _) (fun _ => H.iso_resolutionArrow _)

lemma liftParallelTransport_rel (r : ResolutionFamily R x) (v : ResolutionFamily R y) (p q u w) :
    (H.liftParallelTransport r v).Rel p q u w ↔
    ∃ a b, H.Lift (r.pt p) (v.pt p) a u ∧
      D.Parallel (r.resolvedTerm δ) (v.resolvedTerm δ) p q a b ∧
      H.Lift (r.pt q) (v.pt q) b w :=
  Iff.rfl

lemma resolution_liftParallelTransport (r : ResolutionFamily R x) (v : ResolutionFamily R y)
    (f : Q ⟶ P) :
    (H.liftParallelTransport r v).resolution f = H.liftParallelTransport (r.pull f) (v.pull f) := by
  apply ParallelTransport.ext
  intro p q u w h
  obtain ⟨a, b, i, m, j⟩ := (H.liftParallelTransport_rel ..).mp h
  exact ⟨a, b, i, m.pull f, j⟩

private def Passage (r r' : ResolutionFamily R x) :=
  ∃ c : ∀ p, Arrow C (s p),
    (∀ p, H.ResolutionIso (r.pt p) (r'.pt p) (c p)) ∧
    ∀ p q, D.Parallel (r.resolvedTerm δ) (r'.resolvedTerm δ) p q (c p) (c q)

private lemma via_passage {r r' : ResolutionFamily R x} {v v' : ResolutionFamily R y}
    (h : H.Passage r r') (k : H.Passage v v') :
    H.liftParallelTransport r v = H.liftParallelTransport r' v' := by
  obtain ⟨c, hc, bc⟩ := h
  obtain ⟨d, hd, bd⟩ := k
  symm
  apply ParallelTransport.ext
  intro p q u w m
  obtain ⟨a', b', i', beam', j'⟩ := (H.liftParallelTransport_rel ..).mp m
  obtain ⟨a, i⟩ := H.lift_exists (r.pt p) (v.pt p) i'.unrestricted
  obtain ⟨b, beam⟩ := RestrictedTransport.Parallel.exists_next D
    (H.finitePlot_resolvedTerm r) (H.finitePlot_resolvedTerm v) (p := p) q i.resolved_ends
  have sq := beam.square (bc p q) (bd p q) beam'
    (i.between i' (hc p) (hd p))
  exact ⟨a, b, i, beam, j'.before (hc q) (hd q) sq⟩

private lemma passage {r r' : ResolutionFamily R x} (h : ResolutionFamilyStep r r') :
    H.Passage r r' := by
  cases h with
  | finer g =>
    obtain ⟨l, h⟩ := g
    change r.Becomes l r' at h
    exact ⟨_, fun p => H.resolutionIso_refinementArrow (h p), H.parallel_refinementArrow h⟩
  | @move Q t a b =>
    let slide (p : P) : MovingResolution Q R (x p) := t.pull (Topology.Prism.onRight p Q)
    exact ⟨fun p => H.isotopyArrow (slide p) a b,
      fun p => H.resolutionIso_isotopyArrow (slide p) a b,
      fun p q => D.parallel_transportId_square (H.finitePlot_resolvedTerm t) p q a b⟩

private lemma self_passage (r : ResolutionFamily R x) : H.Passage r r :=
  H.passage (.finer ⟨r.trivialLayers, r.becomes_trivial⟩)

private lemma via_resolutionFamily {r r' : ResolutionFamily R x} {v v' : ResolutionFamily R y}
    (h : Relation.EqvGen ResolutionFamilyStep r r')
    (k : Relation.EqvGen ResolutionFamilyStep v v') :
    H.liftParallelTransport r v = H.liftParallelTransport r' v' :=
  (via_eqv (fun t => H.liftParallelTransport t v)
    (fun e => H.via_passage (H.passage e) (H.self_passage v)) h).trans
  (via_eqv (fun t => H.liftParallelTransport r' t)
    (fun e => H.via_passage (H.self_passage r') (H.passage e)) k)

include H in
private lemma near_compare (r r' : ResolutionFamily R x) :
    Nearby P (fun f => Relation.EqvGen ResolutionFamilyStep (r.pull f) (r'.pull f)) :=
  (H.coherent.locallyResolvable r.plot_term).compare r r'

lemma liftParallelTransport_same (r r' : ResolutionFamily R x) (v v' : ResolutionFamily R y) :
    H.liftParallelTransport r v = H.liftParallelTransport r' v' := by
  apply ParallelTransport.ext_local
  change Nearby P (fun f => (H.liftParallelTransport r v).resolution f =
      (H.liftParallelTransport r' v').resolution f)
  refine ((H.near_compare r r').pair (H.near_compare v v')).imply ?_
  intro Q f h
  rw [resolution_liftParallelTransport, resolution_liftParallelTransport]
  exact H.via_resolutionFamily h.1 h.2

private def localTransport (hx : TermPlot x) (hy : TermPlot y) : LocalTransport C x y where
  fits f l :=
    ∃ (r : ResolutionFamily R (fun w => x (f w))) (v : ResolutionFamily R (fun w => y (f w))),
      l = H.liftParallelTransport r v
  sep := by
    rintro _ _ _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
    exact H.liftParallelTransport_same ..
  pull := by
    rintro _ _ _ _ ⟨r, v, rfl⟩ g
    exact ⟨r.pull g, v.pull g, H.resolution_liftParallelTransport r v g⟩
  cover p := by
    obtain ⟨u, hu, t⟩ := ((H.near_resolutionFamily hx).pair (H.near_resolutionFamily hy)) p
    refine ⟨u, hu, ?_⟩
    intro Q f k
    obtain ⟨⟨r⟩, ⟨v⟩⟩ := t f k
    exact ⟨_, r, v, rfl⟩

private lemma resolution_parallelTransport (hx : TermPlot x) (hy : TermPlot y)
    (f : Q ⟶ P) (r : ResolutionFamily R (fun w => x (f w))) (v : ResolutionFamily R
        (fun w => y (f w))) :
    (H.localTransport hx hy).parallelTransport.resolution f = H.liftParallelTransport r v :=
  (H.localTransport hx hy).resolution_parallelTransport ⟨r, v, rfl⟩

def parallelFamilies : ParallelFamilies C where
  parallelTransport hx hy := (H.localTransport hx hy).parallelTransport
  resolution hx hy f := by
    apply ParallelTransport.ext_local
    intro p
    obtain ⟨u, hu, t⟩ := ((H.near_resolutionFamily (hx.reindex f)).pair
      (H.near_resolutionFamily (hy.reindex f))) p
    refine ⟨u, hu, ?_⟩
    intro S g k
    obtain ⟨⟨r⟩, ⟨v⟩⟩ := t g k
    exact (H.resolution_parallelTransport hx hy (g ≫ f) r v).trans
      (H.resolution_parallelTransport (hx.reindex f) (hy.reindex f) g r v).symm

lemma resolution_parallel (hx : TermPlot x) (hy : TermPlot y)
    (f : Q ⟶ P) (r : ResolutionFamily R (fun w => x (f w))) (v : ResolutionFamily R
        (fun w => y (f w))) :
    (H.parallelFamilies.parallelTransport hx hy).resolution f = H.liftParallelTransport r v :=
  H.resolution_parallelTransport hx hy f r v

lemma via_resolution (hx : TermPlot x) (hy : TermPlot y)
    (f : Q ⟶ P) (r : ResolutionFamily R (fun w => x (f w))) (v : ResolutionFamily R
        (fun w => y (f w)))
    (p q u w) :
    (H.parallelFamilies.parallelTransport hx hy).Rel (f p) (f q) u w ↔

    ∃ a b, H.Lift (r.pt p) (v.pt p) a u ∧
      D.Parallel (r.resolvedTerm δ) (v.resolvedTerm δ) p q a b ∧
      H.Lift (r.pt q) (v.pt q) b w := by
  change ((H.parallelFamilies.parallelTransport hx hy).resolution f).Rel p q u w ↔ _
  rw [H.resolution_parallel hx hy f r v]
  exact H.liftParallelTransport_rel ..

lemma parallel_point (hx : TermPlot x) :
    ∀ p q, (H.parallelFamilies.parallelTransport hx hx).Rel p q (C.idArrow (x p))
      (C.idArrow (x q)) := by
  let G := H.parallelFamilies.parallelTransport hx hx
  refine relay (fun p q => G.Rel p q (C.idArrow (x p)) (C.idArrow (x q)))
    (fun _ _ _ h k => G.trans h k) ?_
  intro p
  obtain ⟨u, hu, t⟩ := H.near_resolutionFamily hx p
  refine ⟨u, hu, ?_⟩
  intro Q f k l n
  obtain ⟨r⟩ := t f k
  exact (H.via_resolution hx hx f r r l n _ _).mpr
    ⟨_, _, H.lift_point _, .idArrow D (H.finitePlot_resolvedTerm r) l n, H.lift_point _⟩

lemma parallel_mul (hx : TermPlot x) (hy : TermPlot y) (hz : TermPlot z) :
    ∀ p q u v a b,
      (H.parallelFamilies.parallelTransport hy hz).Rel p q u v →
      (H.parallelFamilies.parallelTransport hx hy).Rel p q a b →
      (H.parallelFamilies.parallelTransport hx hz).Rel p q (u * a) (v * b) := by
  let A := H.parallelFamilies.parallelTransport hy hz
  let B := H.parallelFamilies.parallelTransport hx hy
  let G := H.parallelFamilies.parallelTransport hx hz

  refine relay (fun p q => ∀ u v a b,
    A.Rel p q u v → B.Rel p q a b → G.Rel p q (u * a) (v * b)) ?_ ?_
  · intro p q t h k _ _ _ _ i j
    obtain ⟨_, i₁, i₂⟩ := A.split i q
    obtain ⟨_, j₁, j₂⟩ := B.split j q
    exact G.trans (h _ _ _ _ i₁ j₁) (k _ _ _ _ i₂ j₂)
  · intro p
    obtain ⟨w, hw, t⟩ := (((H.near_resolutionFamily hx).pair (H.near_resolutionFamily hy)).pair
      (H.near_resolutionFamily hz)) p
    refine ⟨w, hw, ?_⟩
    intro Q f k l n _ _ _ _ i j
    obtain ⟨⟨⟨r⟩, ⟨v⟩⟩, ⟨d⟩⟩ := t f k
    obtain ⟨_, _, i₁, i₂, i₃⟩ := (H.via_resolution hy hz f v d l n _ _).mp i
    obtain ⟨_, _, j₁, j₂, j₃⟩ := (H.via_resolution hx hy f r v l n _ _).mp j
    exact (H.via_resolution hx hz f r d l n _ _).mpr
      ⟨_, _, i₁.mul j₁, i₂.mul j₂, i₃.mul j₃⟩

lemma parallel_applyContext {a : P → Site N} {A : ∀ p, Context X True (s p) (a p)}
    (ha : TermPlot A) (hx : TermPlot x) (hy : TermPlot y) :
    ∀ p q u v, (H.parallelFamilies.parallelTransport hx hy).Rel p q u v →
      (H.parallelFamilies.parallelTransport (ha.fill hx) (ha.fill hy)).Rel p q
        (H.contextAction.applyContext (A p) u) (H.contextAction.applyContext (A q) v) := by
  let B := H.parallelFamilies.parallelTransport hx hy
  let G := H.parallelFamilies.parallelTransport (ha.fill hx) (ha.fill hy)
  refine relay (fun p q => ∀ u v, B.Rel p q u v →
    G.Rel p q (H.contextAction.applyContext (A p) u) (H.contextAction.applyContext (A q) v)) ?_ ?_
  · intro p q t h k _ _ i
    obtain ⟨_, i₁, i₂⟩ := B.split i q
    exact G.trans (h _ _ i₁) (k _ _ i₂)
  · intro p
    obtain ⟨w, hw, t⟩ := (((H.near_resolutionFamily hx).pair (H.near_resolutionFamily hy)).pair
      (H.near_resolutionFamily ha)) p
    refine ⟨w, hw, ?_⟩
    intro Q f k l n _ _ i
    obtain ⟨⟨⟨r⟩, ⟨v⟩⟩, ⟨d⟩⟩ := t f k
    obtain ⟨_, _, i₁, i₂, i₃⟩ := (H.via_resolution hx hy f r v l n _ _).mp i
    exact (H.via_resolution (ha.fill hx) (ha.fill hy) f
      (d.fill r) (d.fill v) l n _ _).mpr
      ⟨_, _, i₁.applyContext (d.pt l), H.parallel_fill d r v i₂, i₃.applyContext (d.pt n)⟩

lemma parallel_laws : H.parallelFamilies.Laws H.contextAction :=
  ⟨H.parallel_point, H.parallel_mul, H.parallel_applyContext⟩

lemma red_liftParallelTransport (r : ResolutionFamily R x) (v : ResolutionFamily R y) {p q u w}
    (h : (H.liftParallelTransport r v).Rel p q u w) :
    V.Parallel (fun z => F.mapRegular (x z)) (fun z => F.mapRegular (y z)) p q
      (red.mapArrow u) (red.mapArrow w) := by
  obtain ⟨a, b, i, g, j⟩ := (H.liftParallelTransport_rel ..).mp h
  have t := g.roll H.compatible
  have l := m.parallel_patch r p q
  have n := m.parallel_patch v p q
  obtain ⟨w', k⟩ :=
    RestrictedTransport.Parallel.exists_next (p := p) V l.tgt n.tgt q (i.unrestricted.mapArrow red)
  rw [j.send.bot_unique (t.square l n k i.send) (m.iso_patch _)]
  exact k

lemma red_parallel (hx : TermPlot x) (hy : TermPlot y) :
    ∀ p q u w, (H.parallelFamilies.parallelTransport hx hy).Rel p q u w →
      V.Parallel (fun z => F.mapRegular (x z)) (fun z => F.mapRegular (y z)) p q
        (red.mapArrow u) (red.mapArrow w) := by
  let G := H.parallelFamilies.parallelTransport hx hy
  refine relay (fun p q => ∀ u w, G.Rel p q u w →
    V.Parallel (fun z => F.mapRegular (x z)) (fun z => F.mapRegular (y z)) p q
      (red.mapArrow u) (red.mapArrow w)) ?_ ?_
  · intro p q t h k _ _ i
    obtain ⟨_, i₁, i₂⟩ := G.split i q
    exact (h _ _ i₁).trans (k _ _ i₂)

  · intro p
    obtain ⟨w, hw, t⟩ := ((H.near_resolutionFamily hx).pair (H.near_resolutionFamily hy)) p
    refine ⟨w, hw, ?_⟩
    intro Q f k l n a b i
    obtain ⟨⟨r⟩, ⟨v⟩⟩ := t f k
    have h : (H.liftParallelTransport r v).Rel l n a b := by
      rw [← H.resolution_parallel hx hy f r v]
      exact i
    refine RestrictedTransport.Parallel.of_pull (l := l) (r := n) f ?_ ?_
      (H.red_liftParallelTransport r v h)
    · exact (F.regular.plot hx).finitePlot
    · exact (F.regular.plot hy).finitePlot

lemma extendsRestricted_parallel {p q u w} (h : D.Parallel x y p q u w) :
    (H.parallelFamilies.parallelTransport h.src.plot h.tgt.plot).Rel p q u w := by
  let r := ResolutionFamily.nil R h.src.plot h.src.hasFiniteFibers
  let v := ResolutionFamily.nil R h.tgt.plot h.tgt.hasFiniteFibers
  have er : r.resolvedTerm δ = x :=
    funext (fun a => Resolution.nil_resolvedTerm (h.src.hasFiniteFibers a) δ)
  have ev : v.resolvedTerm δ = y :=
    funext (fun a => Resolution.nil_resolvedTerm (h.tgt.hasFiniteFibers a) δ)
  have g : D.Parallel (r.resolvedTerm δ) (v.resolvedTerm δ) p q u w := by
    rw [er, ev]
    exact h
  exact (H.via_resolution h.src.plot h.tgt.plot (𝟙 P) r v p q u w).mpr
    ⟨u, w, H.lift_nil (h.src.hasFiniteFibers p) (h.tgt.hasFiniteFibers p) h.start, g,
      H.lift_nil (h.src.hasFiniteFibers q) (h.tgt.hasFiniteFibers q) h.finish⟩

def unrestricted : RestrictedTransport C False :=
  H.parallelFamilies.restrictedTransport H.functorialAction H.parallel_laws

lemma extendsRestricted_move {p q}
    (x y : ClosedPath X True s p q) (c : C.homology x.lo y.lo)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) :
    H.unrestricted.move x y c = D.move x y c :=
  H.parallelFamilies.move_eq x y (H.extendsRestricted_parallel (D.parallel_move x y c hx hy))

lemma extendsRestricted : D.Extends H.unrestricted where
  preservesFiniteness _ := Term.hasFiniteFibers_false _
  context _ := Term.hasFiniteFibers_false _
  action _ _ h hu := (H.extendsRestricted_applyContext h hu).symm
  closedPath x y c hx hy := (H.extendsRestricted_move x y c hx hy).symm

lemma red_move {p q}
    (x y : ClosedPath X True s p q) (c : C.homology x.lo y.lo) :
    red.map (x := x.hi) (y := y.hi) (H.unrestricted.move x y c) =
      V.move (F.closedPath x) (F.closedPath y)
        (red.map (x := x.lo) (y := y.lo) c) := by
  have e := H.red_parallel x.plot y.plot p q _ _ (H.parallelFamilies.reach x y c)
  rw [red.mapArrow_arrow, red.mapArrow_arrow] at e
  exact E.arrow_injective _ _ (e.unique
    (V.parallel_move (F.closedPath x) (F.closedPath y) (red.map (x := x.lo) (y := y.lo) c)
      (F.closedPath x).hasFiniteFibers_false (F.closedPath y).hasFiniteFibers_false))

lemma red_unrestricted :
    PreservesRestrictedTransport (red.restrictedHomMap False) H.unrestricted V where
  preservesFiniteness _ := Term.hasFiniteFibers_false _
  context _ := Term.hasFiniteFibers_false _
  action A u _ _ := H.red_applyContext A u
  closedPath x y c _ _ := H.red_move x y c

def extension : ExtendedTransport D red m where
  transport := H.unrestricted
  extendsRestricted := H.extendsRestricted
  compatible := H.red_unrestricted
  arcIso k := (H.wire_lift k).choose
  sent k := (H.wire_lift k).choose_spec

end ExtensionData

end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
