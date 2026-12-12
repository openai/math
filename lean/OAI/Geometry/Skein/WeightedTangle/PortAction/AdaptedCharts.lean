import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope
import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeCharts

/-!
A compatible system of tube charts realizes the port matching of an operation along its marked
lines.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category
open SpatialAlgebra (Operation ObjectFamily Color allSignatures)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

abbrev BareSiteFamily (P : Topology.Prism) := Color (allSignatures .bare) P

abbrev Interior (c : BareSiteFamily P) := c.chamber.inside.X

abbrev BareTangle (c : BareSiteFamily P) (p : P) := DecoratedTangle (c.signature p)

variable {J : Type} {B : I → BareSiteFamily P} {c : BareSiteFamily P} {D : J → BareSiteFamily P}

def embeddingAt (U : Operation B c) (p : P) {i} (hi : i ∈ U.used) :
    Interior (B i) → Interior c :=
  (U.placement p hi).f

def evalAt (U : Operation B c) (p) (a : ∀ i, BareTangle (B i) p) : BareTangle c p :=
  (U.op p).insert (fun i => a i)

section

variable (U : Operation B c)

lemma loc_unique {p} {i j} {u : i ∈ U.used} {v : j ∈ U.used} {x y}
    (e : embeddingAt U p u x = embeddingAt U p v y) : i = j := by
  by_contra n
  exact disjoint_left.mp ((U.op p).disjoint_ranges
    (show (⟨i, u⟩ : U.used) ≠ ⟨j, v⟩ from fun k => n (congrArg Subtype.val k)))
    ⟨x, e⟩ ⟨y, rfl⟩

lemma loc_inj (p) {i} (u : i ∈ U.used) :
    Injective (embeddingAt U p u) := (U.placement p u).inj

lemma loc_plot {i} (u : i ∈ U.used) :
    Cylinder.PlacementPiecewiseSmooth (fun p => U.placement p u) :=
  U.operationFamily.pp.slot _

def Off (p) (y : Interior c) :=
  ∀ i (u : i ∈ U.used), y ∉ range (embeddingAt U p u)

lemma loc_act (p) {i} (u : i ∈ U.used) (a) :
    pullFrame (Inner (B i).chamber) (B := Inner c.chamber)
      (embeddingAt U p u) (frame (evalAt U p a)) = frame (a i) :=
  congrArg Field.frame ((U.op p).pull_insert (fun i => a i) ⟨i, u⟩)

lemma off_eq {p y} (h : Off U p y) (a b) :
    frame (evalAt U p a) y = frame (evalAt U p b) y :=
  congrArg Fiber.frame ((U.op p).insert_eq_off (fun i => a i) (fun i => b i)
    (fun e => by obtain ⟨i,k⟩ := mem_iUnion.mp e; exact h i i.prop k))

lemma loc_ext {U V : Operation B c} (e : U.used = V.used)
    (k : ∀ p, ∃ a, evalAt U p a = evalAt V p a)
    (l : ∀ p i (u : i ∈ U.used) (v : i ∈ V.used), embeddingAt U p u = embeddingAt V p v) :
    U = V := by
  cases U; cases V; cases e
  congr 1
  refine SpatialAlgebra.OperationFamily.ext (fun p => ?_) (funext fun _ => funext fun _ => rfl)
  obtain ⟨a, h⟩ := k p
  exact Insertion.insertionSample_ext (funext fun i => Manifold.Collars.OrientedEmbedding.ext_fun
      (l p i i.prop i.prop)) (fun i => a i) h

variable [Finite I] (V : ∀ i, Operation D (B i)) (a : SpatialAlgebra.DisjointUses V)

lemma loc_sub (p) {i} (u : i ∈ U.used) {j} (v : j ∈ (V i).used) :
    embeddingAt (U.sub V a) p ⟨⟨i, u⟩, v⟩ = embeddingAt U p u ∘ embeddingAt (V i) p v :=
  congrArg (Manifold.Collars.OrientedEmbedding.f ∘ SpatialAlgebra.Leg.embedding) (U.leg_sub V a p u v)

lemma evalAt_sub (p) (b) :
    evalAt (U.sub V a) p b = evalAt U p (fun i => evalAt (V i) p b) := rfl

lemma off_sub {p y} (h : Off U p y) : Off (U.sub V a) p y := by
  rintro j ⟨⟨i, u⟩, v⟩ ⟨x, e⟩
  rw [loc_sub U V a _ u v] at e
  exact h i u ⟨_, e⟩

lemma off_sub_slot {p i} (u : i ∈ U.used) {y} (h : Off (V i) p y) :
    Off (U.sub V a) p (embeddingAt U p u y) := by
  rintro j ⟨⟨i', u'⟩, v⟩ ⟨x, e⟩
  rw [loc_sub U V a _ u' v, comp_apply] at e
  obtain rfl := loc_unique _ e
  exact h j v ⟨x, loc_inj U p u e⟩

end

lemma bareTangle_ext {p} {a b : BareTangle c p} (h : frame a = frame b) : a = b :=
  DecoratedTangle.unphased_ext (tangle_ext h)

structure PortCharts (c : BareSiteFamily P) (s : PortShape) where
  chart {n} : n < s.count → TubeChart P c.chamber

variable {x : I → PortShape} {s : PortShape}

namespace PortCharts

def pull (T : PortCharts c s) (j : Q ⟶ P) : PortCharts (c.pull j) s where
  chart h q := T.chart h (j q)

def Core (T : PortCharts c s) (p : P) (x : Interior c) :=
  ∀ n (h : n < s.count), x ∉ T.chart h p '' s.chartDomain (some n)

def Clean (T : PortCharts c s) (p) (a : BareTangle c p) :=
  ∀ n (h : n < s.count), ∀ z ∈ s.chartDomain (some n),
    (T.chart h).Straightens p (frame a) z

def DisjointNearCore (T : PortCharts c s) :=
  ∀ p x, T.Core p x →
    ∀ᶠ y in 𝓝 (p, x), ∀ n (h : n < s.count), ∀ z ∈ s.chartDomain (some n),
      T.chart h y.1 z = y.2 → (1:ℝ)/2 ≤ |z.2|

structure Good (T : PortCharts c s) : Prop where
  validTube {n} (h : n < s.count) : (T.chart h).Regular (s.chartDomain (some n))
  separate {n m} {h : n < s.count} {k : m < s.count}
      {p z z'} (hz : z ∈ s.chartDomain (some n)) (hz' : z' ∈ s.chartDomain (some m))
      (e : T.chart h p z = T.chart k p z') : n = m ∧ z = z'
  site {p x} : T.Core p x → s ≠ strand
  disjointNearCore : T.DisjointNearCore
  sample : ∃ a : ObjectFamily c, ∀ p, T.Clean p (a.get p)

variable {T : PortCharts c s}

lemma split (T : PortCharts c s) (p x) :
    T.Core p x ∨ ∃ (n : ℕ) (h : n < s.count), x ∈ T.chart h p '' s.chartDomain (some n) :=
  or_iff_not_imp_right.mpr fun k n h e => k ⟨n, h, e⟩

lemma Good.unique (g : T.Good) (solo : s = strand)
    {p a b} (ha : T.Clean p a) (hb : T.Clean p b) :
    a = b := by
  apply bareTangle_ext
  funext x
  rcases T.split p x with h | ⟨n,h,z,hz,rfl⟩
  · exact (g.site h solo).elim
  · exact ((g.validTube h).detect hz (hb n h z hz)).mp (ha n h z hz)

lemma Good.pull (g : T.Good) (j : Q ⟶ P) :
    (T.pull j).Good where
  validTube h := (g.validTube h).pull j
  separate hz hz' e := g.separate hz hz' e
  site h := g.site h
  disjointNearCore q x h := (prism_left j x).eventually (g.disjointNearCore _ _ h)
  sample := by
    obtain ⟨a, h⟩ := g.sample
    exact ⟨a.pull j, fun q => h (j q)⟩

def All (R : ∀ i, PortCharts (B i) (x i)) (p) (a : ∀ i, BareTangle (B i) p) :=
  ∀ i, (R i).Clean p (a i)

lemma all_sample {R : ∀ i, PortCharts (B i) (x i)} (g : ∀ i, (R i).Good) :
    ∃ a : ∀ i, ObjectFamily (B i), ∀ p, All R p (fun i => (a i).get p) := by
  choose a ha using fun i => (g i).sample
  exact ⟨a, fun p i => ha i p⟩

end PortCharts

open PortCharts (All)

def Enabled (s : PortShape) : Option ℕ → Prop
  | none => True
  | some n => n < s.count

structure TubeOverLine (R : ∀ i, PortCharts (B i) (x i)) (T : PortCharts c s)
    (U : Operation B c) (F : Wiring I)
    (t : Option ℕ) (l : List (InputPort I)) (w : TubeChart P c.chamber) : Prop where
  line : F.Line t l
  enabled : Enabled s t
  regular : w.Regular (s.chartDomain t)
  root {n} (e : t = some n) (h : n < s.count) (p) :
    EqOn (w p) (T.chart h p) (s.chartDomain t)
  inlet {i n} (ha : ⟨i, n⟩ ∈ l) (h : n < (x i).count) (u : i ∈ U.used) (p)
      {z} (hz : z ∈ (x i).chartDomain (some n)) :
    embeddingAt U p u ((R i).chart h p z) = w p z
  cut (e : t = none) (p) {z} (hz : z ∈ s.chartDomain t) (k : z.2 = 0) : Off U p (w p z)
  through {p} {a : ∀ i, BareTangle (B i) p} (r : All R p a)
      {z} (hz : z ∈ s.chartDomain t) :
    w.Straightens p (frame (evalAt U p a)) z

structure CompatibleCharts (R : ∀ i, PortCharts (B i) (x i)) (T : PortCharts c s)
    (U : Operation B c) (F : Wiring I) : Prop where
  dom (i) : (R i).Good
  cod : T.Good
  valid : F.Valid x s
  used {i} : i ∈ U.used ↔ i ∈ F.used ∧ x i ≠ strand

structure AdaptedCharts (R : ∀ i, PortCharts (B i) (x i)) (T : PortCharts c s)
    (U : Operation B c) (F : Wiring I) : Prop extends CompatibleCharts R T U F where
  provide {t l} (e : F.Line t l) (k : Enabled s t) :
    ∃ w, TubeOverLine R T U F t l w

variable {R : ∀ i, PortCharts (B i) (x i)} {T : PortCharts c s} {U : Operation B c}
    {F : Wiring I} {t : Option ℕ} {l : List (InputPort I)} {w : TubeChart P c.chamber}

namespace CompatibleCharts
variable (d : CompatibleCharts R T U F)
include d

lemma enabled (e : F.Line t l) {a} (h : a ∈ l) : Enabled s t := by
  cases t
  · trivial
  cases e
  by_contra k
  rw [d.valid.past k] at h
  cases h

lemma site {i} (u : i ∈ U.used) : s ≠ strand :=
  fun e => (d.used.mp u).2 (d.valid.pure e (d.used.mp u).1)

lemma site_joinsInputs (e : F.Line none l) : s ≠ strand := by
  intro h
  change l ∈ F.joinsInputs at e
  rw [d.valid.pure_joinsInputs h] at e
  cases e

lemma reach (e : F.Line t l) {i n} (h : ⟨i, n⟩ ∈ l) (u : i ∈ U.used) :
    (x i).chartDomain (some n) ⊆ s.chartDomain t := by
  have pin : (x i).Pin n ((x i).outgoing n) :=
    ⟨(d.used.mp u).2, (d.valid.validPort e h).2, rfl⟩
  apply tube_mono
  rw [pin.axialInterval]
  exact bit_axialInterval (d.valid.optionalPort_of_pin e h pin)

lemma find_inputPort (e : F.Line t l) (k : Enabled s t) (r : s ≠ strand)
    {z} (hz : z ∈ s.chartDomain t) (q : t = none → z.2 ≠ 0) :
    ∃ i n, ⟨i, n⟩ ∈ l ∧ i ∈ U.used ∧ z ∈ (x i).chartDomain (some n) := by
  have a : ∃ b, s.optionalPort t b ∧ z.2 ∈ halfInterval b := by
    cases t with
    | some n =>
      have p : s.Pin n (s.outgoing n) := ⟨r, k, rfl⟩
      exact ⟨_, p, p.axialInterval ▸ hz.2⟩
    | none =>
      rcases lt_or_gt_of_ne (q rfl) with a|a
      · exact ⟨true, trivial, hz.2.1, a⟩
      · exact ⟨false, trivial, a, hz.2.2⟩
  obtain ⟨b, bit, w⟩ := a
  obtain ⟨⟨i, n⟩, m, p⟩ := (d.valid.bit e).mp bit
  change (x i).Pin n b at p
  exact ⟨i, n, m, d.used.mpr ⟨(d.valid.validPort e m).1, p.1⟩, hz.1, p.axialInterval.symm ▸ w⟩

end CompatibleCharts

lemma TubeOverLine.inlet_of_loc (o : TubeOverLine R T U F t l w) (d : CompatibleCharts R T U F)
    {p i y} (u : i ∈ U.used) {z} (hz : z ∈ s.chartDomain t)
    (e : embeddingAt U p u y = w p z) :
    ∃ (n : ℕ) (h : n < (x i).count), ⟨i, n⟩ ∈ l ∧ z ∈ (x i).chartDomain (some n) ∧
      y = (R i).chart h p z := by
  obtain ⟨j, n, m, v, zn⟩ := d.find_inputPort o.line o.enabled (d.site u) hz
    (fun k h => o.cut k p hz h _ u ⟨y, e⟩)
  have a := e.trans (o.inlet m (d.valid.validPort o.line m).2 v p zn).symm
  obtain rfl := loc_unique _ a
  exact ⟨n, _, m, zn, loc_inj _ _ _ a⟩

abbrev flanks : Set PortCoordinates := {z | z.2 ≠ 0}

lemma flanks_neBot (z : PortCoordinates) : (𝓝[flanks] z).NeBot := by
  rcases z with ⟨y, t⟩
  by_cases e : t = 0
  · subst t
    have m : Tendsto (fun t => (y, t)) (𝓝[≠] (0 : ℝ)) (𝓝[flanks] (y, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
        self_mem_nhdsWithin
    exact m.neBot
  · exact mem_closure_iff_nhdsWithin_neBot.mp (subset_closure (show (y, t) ∈ flanks from e))

namespace TubeOverLine
variable (o : TubeOverLine R T U F t l w) {w' : TubeChart P c.chamber}
include o

lemma unique (d : CompatibleCharts R T U F)
    (k : TubeOverLine R T U F t l w') (p) : EqOn (w p) (w' p) (s.chartDomain t) := by
  intro z hz
  cases t with
  | some n =>
    exact (o.root rfl o.enabled p hz).trans (k.root rfl o.enabled p hz).symm
  | none =>
    let : T2Space (Interior c) := c.chamber.inside.hausdorff
    have := flanks_neBot z
    refine tendsto_nhds_unique_of_eventuallyEq
      ((o.regular.localDiffeoAt p hz).continuous.tendsto.mono_left (nhdsWithin_le_nhds (s := flanks)))
      ((k.regular.localDiffeoAt p hz).continuous.tendsto.mono_left nhdsWithin_le_nhds)
      ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartDomain_open s _).mem_nhds hz)] with z hz z'
    obtain ⟨i, n, m, u, zn⟩ := d.find_inputPort o.line o.enabled
      (d.site_joinsInputs o.line) z' (fun _ => hz)
    exact (o.inlet m (d.valid.validPort o.line m).2 u p zn).symm.trans
      (k.inlet m _ u p zn)

lemma separate (d : CompatibleCharts R T U F) {t' l'}
    (k : TubeOverLine R T U F t' l' w')
    {p z z'} (hz : z ∈ s.chartDomain t) (hz' : z' ∈ s.chartDomain t')
    (e : w p z = w' p z') :
    t = t' ∧ l = l' ∧ z = z' := by
  by_cases solo : s = strand
  · cases t
    · exact (d.site_joinsInputs o.line solo).elim
    cases t'
    · exact (d.site_joinsInputs k.line solo).elim
    rw [o.root rfl o.enabled p hz, k.root rfl k.enabled p hz'] at e
    obtain ⟨rfl, eq⟩ := d.cod.separate hz hz' e
    exact ⟨rfl, Eq.trans o.line (Eq.symm k.line), eq⟩
  have h := k.regular.localDiffeoAt p hz'
  have := flanks_neBot z
  have a : Tendsto (w p) (𝓝[flanks] z) (𝓝 (w' p z')) :=
    e ▸ (o.regular.localDiffeoAt p hz).continuous.tendsto.mono_left nhdsWithin_le_nhds
  have b := h.tendsto_inv.comp a
  have r : ∀ᶠ y in 𝓝[flanks] z,
      t = t' ∧ l = l' ∧ y = h.inv (w p y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((chartDomain_open s _).mem_nhds hz),
      a.eventually h.right, b ((chartDomain_open s _).mem_nhds hz')]
      with y flank hy j y'
    obtain ⟨i, n, m, u, yn⟩ := d.find_inputPort o.line o.enabled solo hy (fun _ => flank)
    obtain ⟨n', _, m', yn', yn_eq⟩ := k.inlet_of_loc d u
      (z := h.inv (w p y)) y'
      ((o.inlet m (d.valid.validPort o.line m).2 u p yn).trans j.symm)
    obtain ⟨rfl, kz⟩ := (d.dom i).separate yn yn' yn_eq
    obtain ⟨one, two⟩ := d.valid.only o.line k.line m m'
    exact ⟨one, two, kz⟩
  obtain ⟨_, one, two, -⟩ := r.exists
  exact ⟨one, two, tendsto_nhds_unique_of_eventuallyEq
    (show Tendsto id (𝓝[flanks] z) (𝓝 z) from tendsto_id.mono_left nhdsWithin_le_nhds) b
    (r.mono fun _ k => k.2.2)⟩

lemma avoid (d : CompatibleCharts R T U F) {p i y} (u : i ∈ U.used)
    (hy : (R i).Core p y) :
    embeddingAt U p u y ∉ w p '' s.chartDomain t := by
  rintro ⟨z, hz, e⟩
  obtain ⟨n, h, _, zn, rfl⟩ := o.inlet_of_loc d u hz e.symm
  exact hy n h ⟨_, zn, rfl⟩

lemma agree {p a b} (r : All R p a) (r' : All R p b)
    {z} (hz : z ∈ s.chartDomain t) :
    frame (evalAt U p a) (w p z) = frame (evalAt U p b) (w p z) :=
  (o.regular.detect hz (o.through r' hz)).mp (o.through r hz)

lemma pull (j : Q ⟶ P) :
    TubeOverLine (fun i => (R i).pull j) (T.pull j) (U.pull j) F t l (fun q => w (j q)) where
  line := o.line
  enabled := o.enabled
  regular := o.regular.pull j
  root e h q := o.root e h (j q)
  inlet m h u q _ hz := o.inlet m h u (j q) hz
  cut e q _ hz z := o.cut e (j q) hz z
  through r _ hz := o.through r hz

end TubeOverLine

namespace AdaptedCharts

variable (b : AdaptedCharts R T U F)
include b

lemma pull (j : Q ⟶ P) :
    AdaptedCharts (fun i => (R i).pull j) (T.pull j) (U.pull j) F where
  dom i := (b.dom i).pull j
  cod := b.cod.pull j
  valid := b.valid
  used := b.used
  provide e k := by
    obtain ⟨_, o⟩ := b.provide e k
    exact ⟨_, o.pull j⟩

lemma tubeOverLine_root {n} (h : n < s.count) :
    TubeOverLine R T U F (some n) (F.root n) (T.chart h) := by
  obtain ⟨w, o⟩ := b.provide (F.root_line n) h
  exact {
    line := o.line
    enabled := o.enabled
    regular := b.cod.validTube h
    root := by rintro n' e; cases e; intro _ _ _ _; rfl
    inlet := fun m h' u p _ hz =>
      (o.inlet m h' u p hz).trans (o.root rfl h p (b.reach o.line m u hz))
    cut := by intro e; cases e
    through := by
      intro p a r z hz
      have e : w p =ᶠ[𝓝 z] T.chart h p :=
        ((chartDomain_open s _).eventually_mem hz).mono fun _ hy => o.root rfl h p hy
      exact (pullFrame_germ _ e.symm).trans (o.through r hz)
  }

lemma find {i n} (u : i ∈ F.used) (h : n < (x i).count) :
    ∃ t l w, TubeOverLine R T U F t l w ∧ (⟨i, n⟩ : InputPort I) ∈ l := by
  obtain ⟨t, l, e, m⟩ := b.valid.locate (a := ⟨i, n⟩) ⟨u, h⟩
  obtain ⟨w, o⟩ := b.provide e (b.enabled e m)
  exact ⟨t, l, w, o, m⟩

lemma clean {p a} (r : All R p a) : T.Clean p (evalAt U p a) :=
  fun _ h _ hz => (b.tubeOverLine_root h).through r hz

lemma core {p i y} (u : i ∈ U.used) (hy : (R i).Core p y) :
    T.Core p (embeddingAt U p u y) :=
  fun _ h => (b.tubeOverLine_root h).avoid b.toCompatibleCharts u hy

lemma joinsInputs_core (o : TubeOverLine R T U F none l w) {p z} (hz : z ∈ s.chartDomain none) :
    T.Core p (w p z) := by
  rintro _ h ⟨_, hz', e⟩
  cases (o.separate b.toCompatibleCharts (b.tubeOverLine_root h) hz hz' e.symm).1

lemma differ {p a a'} (r : All R p a) (r' : All R p a') {y}
    (e : frame (evalAt U p a) y ≠ frame (evalAt U p a') y) :
    ∃ (i : I) (u : i ∈ U.used), ∃ x, (R i).Core p x ∧ embeddingAt U p u x = y := by
  have z : ¬Off U p y := fun k => e (off_eq U k a a')
  unfold Off at z
  push Not at z
  obtain ⟨i, u, x, rfl⟩ := z
  refine ⟨i, u, x, ?_, rfl⟩
  rintro n h ⟨v, hv, rfl⟩
  obtain ⟨_, _, _, o, m⟩ := b.find (b.used.mp u).1 h
  rw [o.inlet m h u p hv] at e
  exact e (o.agree r r' (b.reach o.line m u hv))

end AdaptedCharts

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
