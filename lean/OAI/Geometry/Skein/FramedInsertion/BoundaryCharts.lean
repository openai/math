import OAI.Geometry.Skein.FramedInsertion.FillingSlots

/-!
Compatible parametrizations at the ports extend to insertion charts with disjoint slots.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily PhasedTangle WeightedTangle

variable {X Y : Type} {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l}
  {M N : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : Set A.X}

abbrev boundaryFilter [TopologicalSpace X] (s : Set X) (p : X) : Filter (X × (Plane × OpenUnit)) :=
  𝓝[s] p ×ˢ ((𝓝 0) ×ˢ comap Subtype.val (𝓝 (0 : ℝ)))

lemma boundaryFilter_sn [TopologicalSpace X] (s : Set X) (p : X) (b : Bool) :
    Tendsto (fun y => (y.1, inc b y.2)) (boundaryFilter s p)
      (fiberNhds s (p, (0 : PortCoordinates))) := by
  have f : Tendsto Prod.fst (boundaryFilter s p) (𝓝 p) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  · refine f.prodMk_nhds (tendsto_fst.comp tendsto_snd |>.prodMk_nhds ?_)

    have t : Tendsto (fun y => y.2.2.val) (boundaryFilter s p) (𝓝 (0 : ℝ)) :=
      tendsto_comap.comp (tendsto_snd.comp tendsto_snd)
    cases b
    · exact t
    · have g := (continuous_neg.tendsto (0 : ℝ)).comp t
      rw [neg_zero] at g
      exact g
  · exact tendsto_fst self_mem_nhdsWithin

lemma boundaryFilter_neBot [TopologicalSpace X] (s : Set X) {p : X} (hp : p ∈ s) :
    (boundaryFilter s p).NeBot := by
  have : (comap (Subtype.val : OpenUnit → ℝ) (𝓝 0)).NeBot := by
    rw [comap_neBot_iff_frequently]
    have r : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ range (Subtype.val : OpenUnit → ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with y hy yh
      exact ⟨⟨y, hy, yh⟩, rfl⟩
    exact r.frequently.filter_mono nhdsWithin_le_nhds
  have := nhdsWithin_neBot_of_mem hp
  unfold boundaryFilter
  infer_instance

lemma boundaryFilter_base [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}
    {r : Y → X} {p : Y} (h : Tendsto r (𝓝[t] p) (𝓝[s] (r p))) :
    Tendsto (prodMapLeft r) (boundaryFilter t p) (boundaryFilter s (r p)) :=
  (h.comp tendsto_fst).prodMk tendsto_snd

def OppositeHalf (b : Bool) (z : PortCoordinates) :=
  if b then 0 ≤ z.2 else z.2 ≤ 0

lemma OppositeHalf.inc {a b : Bool} (h : a ≠ b) (z) : OppositeHalf b (inc a z) := by
  cases a <;> cases b
  · contradiction
  · exact z.2.prop.1.le
  · exact neg_nonpos.mpr z.2.prop.1.le
  · contradiction

abbrev ParametrizedChart (M : Manifold.Collars.CollaredPiece 2) (X : Type) :=
  X × PortCoordinates → M.inside.X

structure PortChart (A : OpenManifold k) (s : Set A.X) (e : A.X → Slots L M) (w : A.X → Profile M)
    (p : A.X) (i : I) (a : Port (L i)) (f : ParametrizedChart M A.X) : Prop where
  fiber : FiberwiseDiffeoAt A PortSpace (Inner M) f s (p, (0 : PortCoordinates))
  collar_eq : ∀ᶠ y in boundaryFilter s p, (e y.1 i).f (a.half y.2) = f (y.1, inc a.out y.2)
  oppositeHalf : ∀ᶠ y in fiberNhds s (p, (0 : PortCoordinates)), OppositeHalf a.out y.2 → f y ∈ Exterior (e y.1)
  through : ∀ᶠ y in fiberNhds s (p, (0 : PortCoordinates)), ∀ c,
    pullFrame PortSpace (fun z => f (y.1, z)) (w y.1 c) y.2 = weightedAxis a.weight c y.2

abbrev LocallyExterior [TopologicalSpace X] (s : Set X) (e : X → Slots L M) (z : X × M.inside.X) :=
  ∀ᶠ y in fiberNhds s z, y.2 ∈ Exterior (e y.1)

structure PortConditions (A : OpenManifold k) (s : Set A.X)
    (t : ∀ i, WeightedTangle.Site (L i)) (e : A.X → Slots L M) (w : A.X → Profile M) : Prop where
  hasPortChart (p) : p ∈ s → ∀ i j, ∃ f, PortChart A s e w p i ((t i).port j) f
  clear (p) : p ∈ s → ∀ c : ℝ, c ≠ 0 → ∀ x ∈ Exterior (e p), w p c x ≠ 0 →
    LocallyExterior s e (p, x) ∨
      ∃ i j f, PortChart A s e w p i ((t i).port j) f ∧ f (p, 0) = x

structure ExtendibleAtPorts (A : OpenManifold k) (s : Set A.X) (t : ∀ i, WeightedTangle.Site (L i))
    (b : WeightedTangle.Site M) (e : A.X → Slots L M) (w : A.X → Profile M) : Prop where
  portConditions : PortConditions A s t e w
  extension (c) : ExtendibleFamily A s (fun i => (t i).fiber c) (b.fiber c) (fun p => w p c) e
  compactlyContained : CompactlyContained s e univ
  finiteColors : {c | ∃ p ∈ s, w p c ≠ 0}.Finite
  inside : ∀ i, Nonempty (L i).inside.X

variable {t : ∀ i, WeightedTangle.Site (L i)} {e : A.X → Slots L M} {w : A.X → Profile M}
    {p : A.X} {i : I} {a : Port (L i)} {f : ParametrizedChart M A.X} {b : WeightedTangle.Site M}

section reparam

variable {u : Set B.X} {r : B.X → A.X} {q : B.X}

lemma cc_sn {j : ℕ} (Z : OpenManifold j) (h : SmoothChangeOn B A u s r) (hq : q ∈ u)
    (z : Z.X) : Tendsto (prodMapLeft r) (fiberNhds u (q, z)) (fiberNhds s (r q, z)) :=
  let c := h.crossing Z
  ((c.smooth _ hq).continuous hq).tendsto_nhdsWithin c.maps

lemma PortChart.reparam (h : SmoothChangeOn B A u s r) (hq : q ∈ u)
    (m : PortChart A s e w (r q) i a f) :
    PortChart B u (e ∘ r) (w ∘ r) q i a (f ∘ prodMapLeft r) where
  fiber := by
    let c := h.crossing PortSpace
    exact ⟨hq, SmoothGermWithin.comp (A := B.prod PortSpace) (B := A.prod PortSpace)
        (f := prodMapLeft r)
      (x := (q, _)) (g := f)
      m.fiber.smoothGermWithin (c.smooth _ hq) hq (c.near _), m.fiber.localDiffeoAt⟩
  collar_eq := (boundaryFilter_base (((h.smooth _ hq).continuous hq).tendsto_nhdsWithin h.maps)).eventually m.collar_eq
  oppositeHalf := (cc_sn PortSpace h hq _).eventually m.oppositeHalf
  through := (cc_sn PortSpace h hq _).eventually m.through

lemma PortConditions.reparam (g : PortConditions A s t e w) (h : SmoothChangeOn B A u s r) :
    PortConditions B u t (e ∘ r) (w ∘ r) where
  hasPortChart y hy i j :=
    let ⟨_, m⟩ := g.hasPortChart _ (h.maps hy) i j
    ⟨_, m.reparam h hy⟩
  clear y hy c cn x hx wx := by
    rcases g.clear _ (h.maps hy) c cn x hx wx with a | ⟨i,j,f,m,k⟩
    · exact .inl ((cc_sn (Inner M) h hy x).eventually a)
    · exact .inr ⟨_, _, _, m.reparam h hy, k⟩

lemma ExtendibleAtPorts.reparam [T2Space A.X] [T2Space B.X] (g : ExtendibleAtPorts A s t b e w)
    (h : SmoothChangeOn B A u s r) (cu : IsCompact u) : ExtendibleAtPorts B u t b (e ∘ r)
      (w ∘ r) where
  portConditions := g.portConditions.reparam h
  extension c := (g.extension c).reparam h
  compactlyContained := g.compactlyContained.reparam cu h
  finiteColors := g.finiteColors.subset (by rintro _ ⟨_, hy, m⟩; exact ⟨_, h.maps hy, m⟩)
  inside := g.inside

end reparam

lemma PortChart.color {c} (m : PortChart A s e w p i a f)
    (h : w p c (f (p, 0)) ≠ 0) : a.weight = c := by
  by_contra ne
  have k := m.through.self_of_nhdsWithin m.fiber.mem c
  rw [weightedAxis, ite_eq_right ne] at k
  exact h ((m.fiber.localDiffeoAt.cancel (b := w p c) (b' := 0)).mp (by rw [pullFrame_zero]; exact k))

lemma PortChart.center (m : PortChart A s e w p i a f)
    {K : Set (A.X × M.inside.X)} (ck : IsClosed K)
    (cap : ∀ q ∈ s, ∀ x, (q, (e q i).f x) ∈ K) :
    (p, f (p, 0)) ∈ K := by
  have := boundaryFilter_neBot s m.fiber.mem
  exact ck.mem_of_tendsto ((m.fiber.tendsto_fiberNhds.mono_right nhdsWithin_le_nhds).comp
    (boundaryFilter_sn s p a.out))
    (by
      filter_upwards [m.collar_eq, tendsto_fst self_mem_nhdsWithin] with y ey hy
      change (y.1, f _) ∈ K
      rw [← ey]
      exact cap _ hy _)

abbrev pullColoredFrame (d : X → Embedding N M) (w : X → Profile M) :=
  fun p c => pullFrame (Inner N) (d p).f (w p c)

namespace Factors

variable [Nonempty N.inside.X] {d : A.X → Embedding N M} {g : A.X → Slots L N}

lemma portChart (h : Factors s e d g) (de : SmoothEmbeddingFamily A s d)
    (m : PortChart A s e w p i a f)
    (inside : f (p, 0) ∈ range (d p).f) :
    PortChart A s g (pullColoredFrame d w) p i a (inverseApply d ∘ «over» f) := by
  have ff := m.fiber.comp (de.inverseApply_fiber m.fiber.mem inside)
  have ok :
      ∀ᶠ y in fiberNhds s (p, (0 : PortCoordinates)), (d y.1).f ((inverseApply d ∘ «over» f) y) =
        f y :=
    (m.fiber.tendsto_fiberNhds.eventually (de.in_open m.fiber.mem inside)).mono fun _ hy => applyEmbedding_inverseApply hy
  refine ⟨ff, ?_, ?_, ?_⟩
  · filter_upwards [m.collar_eq, tendsto_fst self_mem_nhdsWithin] with y eq hy
    change _ = inverseApply d (y.1, f _)
    rw [← eq, ← h y.1 hy, inverseApply_applyEmbedding]
  · filter_upwards [m.oppositeHalf, ok, self_mem_nhdsWithin] with y oy eq hy o
    rw [← h.mem_exterior_iff (p := y.1) hy, eq]
    exact oy o
  · filter_upwards [ff.near, m.through, eventually_eventually_nhdsWithin.mpr ok]
      with y fy ty ey c
    exact (fy.localDiffeoAt.smoothAt.pullFrame_comp (place_here (d y.1) _).smoothAt _).trans
      ((pullFrame_germ (A := PortSpace) (x := y.2)
        (f := (d y.1).f ∘ fun z => (inverseApply d ∘ «over» f) (y.1, z))
        (f' := fun z => f (y.1, z)) (w y.1 c) ((tends_slice fy.mem).eventually ey)).trans (ty c))

lemma portConditions [T2Space A.X] (h : Factors s e d g)
    (de : SmoothEmbeddingFamily A s d) (lt : LiesIn s e d) (k : PortConditions A s t e w) :
    PortConditions A s t g (pullColoredFrame d w) where
  hasPortChart q hq i j := by
    obtain ⟨f, m⟩ := k.hasPortChart q hq i j
    obtain ⟨_, ck, sub, _, cover⟩ := lt
    exact ⟨_, h.portChart de m (sub (m.center ck.isClosed (fun q hq => cover q hq i)))⟩
  clear q hq c cn x hx wx := by
    have hot : w q c ((d q).f x) ≠ 0 := by
      intro z
      apply wx
      have h := ((place_here (d q) x).cancel (b := w q c) (b' := 0)).mpr z
      rw [pullFrame_zero] at h
      exact h
    rcases k.clear q hq c cn _ ((h.mem_exterior_iff hq x).mpr hx) hot with m | ⟨i,j,f,m,y⟩
    · left
      filter_upwards [(de.fiber (z := (q, x)) hq).tendsto_fiberNhds.eventually m,
        self_mem_nhdsWithin] with z hz zs
      exact (h.mem_exterior_iff (p := z.1) zs _).mp hz
    · exact .inr ⟨i, j, _, h.portChart de m ⟨x, y.symm⟩,
        show inverseApply d (q,f (q,0)) = x by rw [y,inverseApply_applyEmbedding]⟩

lemma extendibleAtPorts [T2Space A.X] (h : Factors s e d g)
    (de : SmoothEmbeddingFamily A s d) (lt : LiesIn s e d) (k : ExtendibleAtPorts A s t b e w)
    {r : WeightedTangle.Site N} (n : ∀ c, PullbackAgreesAtInfinity s (r.fiber c) d
        (fun p => w p c)) :
    ExtendibleAtPorts A s t r g (pullColoredFrame d w) where
  portConditions := h.portConditions de lt k.portConditions
  extension c := h.extension de (n c) (k.extension c)
  compactlyContained := h.compactlyContained de lt
  finiteColors := k.finiteColors.subset (by
    rintro c ⟨p, hp, i⟩
    refine ⟨p, hp, fun z => i ?_⟩
    unfold pullColoredFrame
    rw [z, pullFrame_zero])
  inside := k.inside

end Factors

/-! Production of captured fans. -/

structure RealizesExtension (A : OpenManifold k) (s : Set A.X) {t : ∀ i, WeightedTangle.Site (L i)}
    {b : WeightedTangle.Site M}
    (e : A.X → Slots L M) (w : A.X → Profile M)
    (D : A.X → ColoredOp t b) : Prop where
  smoothFamily (c) : InsertionFamilyOn A s (fun p => (D p).fiber c)
  placed : ∀ p ∈ s, (D p).placements = e p
  exterior : ∀ p ∈ s, ∀ c, (D p).profile c = (Exterior (e p)).indicator (w p c)

lemma RealizesExtension.eq {D : A.X → ColoredOp t b}
    (h : RealizesExtension A s e w D) (hp : p ∈ s) {x} (hx : x ∈ Exterior (e p)) (c) :
    (D p).profile c x = w p c x := by rw [h.exterior p hp, indicator_of_mem hx]

lemma RealizesExtension.extendsExterior {D : A.X → ColoredOp t b}
    (h : RealizesExtension A s e w D) (hp : p ∈ s) (c) :
    ExtendsExterior (w p c) (e p) ((D p).fiber c) where
  exact_e := ((D p).placements_eq c).trans (h.placed p hp)
  out x y hy := by
    have m := congrFun ((D p).out c x) y
    rw [h.placed p hp, indicator_of_mem hy] at m
    exact m.trans (h.eq hp hy c)

lemma ExtendibleAtPorts.realizesExtension [Finite I] [T2Space A.X]
    (h : ExtendibleAtPorts A s t b e w)
    (cs : IsCompact s) (ns : s.Nonempty) :
    ∃ D : A.X → ColoredOp t b, RealizesExtension A s e w D := by
  choose F wf cap using fun c => (h.extension c).extension cs ns
    (fun i => ⟨(t i).realizable.choose c⟩) ⟨b.realizable.choose c⟩
  let D (p : s) : ColoredOp t b := {
    placements := e p.val
    fiber := fun c => F c p.val
    placements_eq := fun c => (cap c p.val p.prop).exact_e
    profile := fun c => (Exterior (e p.val)).indicator (w p.val c)
    out := fun c x => indicator_congr (cap c p.val p.prop |>.out x)
    finiteWeights := h.finiteColors.subset (by
      intro c hc
      refine ⟨p.val, p.prop, fun z => hc ?_⟩
      dsimp only
      rw [z]; exact indicator_zero _ _)
    nondegenerateInputs := fun i => .inl (h.inside i) }
  obtain ⟨ρ, hρ⟩ := exists_retract ns
  refine ⟨D ∘ ρ, fun c => (wf c).reparam hρ.change, ?_, ?_⟩
  · intro p hp; exact congrArg e (hρ.fix hp)
  · intro p hp c
    exact congrArg (fun y => (Exterior (e y)).indicator (w y c)) (hρ.fix hp)

variable {P : Topology.Prism}

private lemma cover_tends {Z : Type} [TopologicalSpace Z] (p : P) (x : Z) :
    Tendsto (fun y => (y.1.val, y.2)) (𝓝 (p, x)) (fiberNhds P.s (p.val, x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt)
    (.of_forall fun y => y.1.prop)

private lemma halfGerm_tendsto_boundaryFilter (p : P) :
    Tendsto (fun y => (y.1.val, y.2)) (halfGerm p) (boundaryFilter P.s p.val) :=
  ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    continuous_subtype_val.continuousAt (.of_forall fun p => p.prop)).comp
      tendsto_fst).prodMk tendsto_snd

variable {ep : P.E → Slots L M} {wp : P.E → Profile M} {D : P.E → ColoredOp t b}

abbrev Sample (P : Topology.Prism) (D : P.E → ColoredOp t b) := fun p : P => D p.val

variable (h : RealizesExtension (vec P.E) P.s ep wp D)

include h

private lemma extend_portChart {q : P} {j : (t i).ports} {g : ParametrizedChart M P.E}
    (m : PortChart (vec P.E) P.s ep wp q.val i ((t i).port j) g) :
    let g' := fun r : P => fun z => g (r.val, z)
    let u := (t i).port j
    Seam (Sample P D) q g' u.weight ∧
    AtInput (Sample P D) q g' u.weight u.out i (fun _ => u) := by
  intro g' u
  have seat : AtInput (Sample P D) q g' u.weight u.out i (fun _ => u) := by
    refine ⟨rfl, rfl, ?_⟩
    filter_upwards [(halfGerm_tendsto_boundaryFilter q).eventually m.collar_eq] with y r
    unfold Sample
    rw [h.placed _ y.1.prop]
    exact r
  refine ⟨⟨?_, m.fiber.localDiffeoAt, ?_, ?_, ?_⟩, seat⟩
  · obtain ⟨f, hf, e⟩ := m.fiber.smoothGermWithin
    exact .of_forall fun _ _ => ⟨f, hf,
      ((cover_tends q _).eventually e).mono fun _ k _ => k⟩
  · have a : Tendsto (fun y : P × Plane => (y.1, (y.2, (0 : ℝ))))
        (𝓝 (q, 0)) (𝓝 (q, (0 : PortCoordinates))) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    filter_upwards [((cover_tends q _).comp a).eventually m.oppositeHalf] with y o
    unfold Sample
    rw [h.placed _ y.1.prop]
    exact o (by unfold OppositeHalf; split <;> exact le_rfl)

  · filter_upwards [(cover_tends q _).eventually m.through] with y o v c
    unfold Sample at v
    rw [h.placed _ y.1.prop] at v
    exact (pullFrame_mono (h.eq y.1.prop v c)).trans (o c)
  · intro b
    by_cases a : b = u.out
    · rw [a]
      exact .inr ⟨i, _, ⟨fun _ => j, fun _ _ => rfl, fun _ => rfl⟩, seat⟩
    · left
      filter_upwards [((boundaryFilter_sn _ _ b).comp (halfGerm_tendsto_boundaryFilter q)).eventually
          m.oppositeHalf] with y r
      unfold Sample
      rw [h.placed _ y.1.prop]
      exact r (OppositeHalf.inc a _)

omit h in
private lemma runs_fixed {f} (hf : IsPortSection (fun _ : P => b) f) :
    ∃ j, f = fun _ => b.port j := by
  obtain ⟨u, r, z⟩ := hf
  exact ⟨u P.point, funext fun p => (z p).trans (congrArg b.port (Fin.ext (r p P.point)))⟩

omit h in
private lemma halfGerm_tendsto_nearBoundary (p : P) (v : P → Port M) :
    Tendsto (fun y => ((v y.1).chart y.2.1, y.2.2)) (halfGerm p) (nearBoundary M) := by
  have t : Tendsto (fun y => y.2.2.val) (halfGerm p) (𝓝 (0 : ℝ)) :=
    tendsto_comap.comp (tendsto_snd.comp tendsto_snd)
  rintro _ ⟨d, hd⟩
  exact mem_of_superset (t (gt_mem_nhds d.prop.1)) (fun _ hy => hd _ hy)

private lemma away (g : ExtendibleAtPorts (vec P.E) P.s t b ep wp) (p : P)
    (v : P → Port M) :
    ∀ᶠ y in halfGerm p, (v y.1).half y.2 ∈ Exterior (Sample P D y.1).placements := by
  obtain ⟨K, k, _, _, cover⟩ := g.compactlyContained
  have m : Tendsto (fun y => (v y.1).half y.2) (halfGerm p) (cocompact M.inside.X) :=
    (nearBoundary_tends M).comp (halfGerm_tendsto_nearBoundary p v)
  filter_upwards [m (k.image continuous_snd).compl_mem_cocompact] with y miss
  have miss : (v y.1).half y.2 ∉ Prod.snd '' K := miss
  unfold Sample
  rw [h.placed _ y.1.prop]
  intro r
  obtain ⟨i, x, e⟩ := mem_iUnion.mp r
  exact miss ⟨_, cover _ y.1.prop i x, e⟩

private lemma RealizesExtension.clear (g : ExtendibleAtPorts (vec P.E) P.s t b ep wp) (p : P) :
    MatchedPorts (Sample P D) p where
    input := fun i _ r => by
      obtain ⟨j, rfl⟩ := runs_fixed r
      obtain ⟨f, m⟩ := g.portConditions.hasPortChart _ p.prop i j
      exact .inr ⟨_, extend_portChart h m⟩
    output := fun v _ => .inl (away h g p v)
    free_or_seam := fun c x cn wx => by
      unfold Sample at wx
      rw [h.exterior _ p.prop] at wx
      have m : x ∈ Exterior (ep p.val) := by_contradiction fun n => wx (indicator_of_notMem n _)
      rw [indicator_of_mem m] at wx
      rcases g.portConditions.clear p.val p.prop c cn x m wx with f | ⟨i,j,y,r,rfl⟩
      · left
        filter_upwards [(cover_tends p x).eventually f] with z hz
        unfold Sample
        rw [h.placed _ z.1.prop]
        exact hz
      · rw [← r.color wx]
        exact .inr ⟨_, (extend_portChart h r).1, rfl⟩

lemma RealizesExtension.pp (g : ExtendibleAtPorts (vec P.E) P.s t b ep wp) :
    ColoredOpPlot (Sample P D) where
  dom _ := .const _
  cod := .const _
  fiber c := (h.smoothFamily c).family.plot
  uniformlyFiniteWeights := g.finiteColors.subset (by
    intro c hc
    by_contra! n
    apply hc
    funext p
    change (D p.val).profile c = 0
    rw [h.exterior _ p.prop, show wp p.val c = 0 from by_contradiction fun z => n ⟨_, p.prop, z⟩]; exact indicator_zero _ _)
  clear := h.clear g

omit h

theorem ExtendibleAtPorts.open_fan [Finite I] (g : ExtendibleAtPorts (vec P.E) P.s t b ep wp) :
    ∃ F : P → AdmissibleOp t b,
      AdmissibleOpPlot F ∧
      (∀ c, InsertionFamily (vec P.E) (fun p => (F p).fiber c)) ∧
      ∀ p,
        (F p).placements = ep p.val ∧
        (∀ c, (F p).profile c = (Exterior (ep p.val)).indicator (wp p.val c)) ∧
        (∀ c, ExtendsExterior (wp p.val c) (ep p.val) ((F p).fiber c)) := by
  obtain ⟨D, h⟩ := g.realizesExtension P.cell.compact ⟨_, P.point.prop⟩
  have k := h.pp g
  exact ⟨fun p => ⟨Sample P D p, k.pt p⟩, k,
    fun c => (h.smoothFamily c).family,
    fun p => ⟨h.placed _ p.prop, h.exterior _ p.prop, h.extendsExterior p.prop⟩⟩

end

end OAI.Geometry.Skein.FramedInsertion
