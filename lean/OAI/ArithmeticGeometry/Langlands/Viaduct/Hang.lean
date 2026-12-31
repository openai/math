module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Calibration
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Heading
public import OAI.NumberTheory.Langlands.UFrame.SpotRadon

/-!
# Hanging compact displays

First, universal testing of coordinates that converge not just in
law but on spots. Then, hanging the experiment's motion, rank and
extra readings together to make the index space for our exhibit.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory ArithmeticIntersections FundamentalCurve
open scoped Topology

namespace Hanging

variable {B : Base} {c : Camera}

/-- A good observable for all draws. -/
structure Dry {E : Type} [TopologicalSpace E] (a : FrameNo → PPoint B.P → E)
    (c : Camera) : Prop where
  meas (i) : AEStronglyMeasurable (a i) (c.draw B i)
  compact : ∃ K : Set E, IsCompact K ∧ ∀ i x, a i x ∈ K

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {a : FrameNo → PPoint B.P → E} {b : FrameNo → PPoint B.P → F}

namespace Dry

theorem tame (h : Dry a c) : c.frame.Tame (c.draw B) a where
  meas := .of_forall h.meas
  compact := h.compact.imp fun _ hk => ⟨hk.1, .of_forall fun i => .of_forall (hk.2 i)⟩

theorem const (e : E) : Dry (B := B) (fun _ _ => e) c where
  meas _ := aestronglyMeasurable_const
  compact := ⟨{e}, isCompact_singleton, fun _ _ => rfl⟩

theorem comp (h : Dry a c) {p : E → F} (hp : Continuous p) : Dry (fun i => p ∘ a i) c where
  meas i := hp.comp_aestronglyMeasurable (h.meas i)
  compact := by
    obtain ⟨k,hk,m⟩ := h.compact
    exact ⟨_, hk.image hp, fun i x => ⟨_, m i x, rfl⟩⟩

theorem prod (ha : Dry a c) (hb : Dry b c) :
    Dry (fun i q => (a i q, b i q)) c where
  meas i := (ha.meas i).prodMk (hb.meas i)
  compact := by
    obtain ⟨k,hk,m⟩ := ha.compact
    obtain ⟨l,hl,n⟩ := hb.compact
    exact ⟨_, hk.prod hl, fun i x => ⟨m i x, n i x⟩⟩

theorem ofMeasurable [CompactSpace E] (ha : ∀ i, AEStronglyMeasurable (a i) (c.draw B i)) :
    Dry a c where
  meas := ha
  compact := ⟨_, isCompact_univ, fun _ _ => Set.mem_univ _⟩

theorem limits [T3Space E] (ha : Dry a c) :
    ∃ f : c.Spot B → E, Continuous f ∧
      ∀ w, Tendsto (fun z => a z.1 z.2) w.f (𝓝 (f w)) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨e⟩ : Nonempty (B.P.Eval p) := inferInstance
  have : Nonempty E := ⟨a (0, 0, 0) ⟨p, e⟩⟩
  exact ⟨_, ha.tame.continuous, ha.tame.tendsto⟩

end Dry

variable {X : Type} [TopologicalSpace X]

structure Reads (hang : c.Spot B → X) (f : X → E) (a : FrameNo → PPoint B.P → E) : Prop where
  continuous : Continuous f
  dry : Dry a c
  atSpot (w) : Tendsto (fun z => a z.1 z.2) w.f (𝓝 (f (hang w)))


namespace Reads

variable {hang : c.Spot B → X} {f : X → E} {g : X → F}

theorem comp (h : Reads hang f a) {p : E → F} (hp : Continuous p) :
    Reads hang (p ∘ f) (fun i => p ∘ a i) where
  continuous := hp.comp h.continuous
  dry := h.dry.comp hp
  atSpot w := (hp.tendsto _).comp (h.atSpot w)

theorem prod (h : Reads hang f a) (k : Reads hang g b) :
    Reads hang (fun x => (f x, g x)) (fun i q => (a i q, b i q)) where
  continuous := h.continuous.prodMk k.continuous
  dry := h.dry.prod k.dry
  atSpot w := (h.atSpot w).prodMk_nhds (k.atSpot w)

theorem test {r : X → ℝ} {u} (h : Reads hang r u) : UFrame.SpotTest hang r u :=
  ⟨h.continuous, h.dry.tame, h.atSpot⟩

end Reads

variable (hang : c.Spot B → X)

def Same (x y : X) : Prop :=
  ∀ (f : X → ℝ) a, UFrame.SpotTest hang f a → f x = f y

theorem Same.eq [T4Space E] {hang : c.Spot B → X}
    {x y : X} (h : Same hang x y) {f : X → E} (r : Reads hang f a) : f x = f y := by
  by_contra hn
  obtain ⟨p, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hn)
  exact zero_ne_one' ℝ ((h0 rfl).symm.trans ((h _ _ (r.comp p.continuous).test).trans (h1 rfl)))

variable [MeasurableSpace X]

def traces (law : Measure X) (r : UFrame.RepresentsSpots hang law) : Traces B c law where
  reads := Reads hang
  continuous h := h.continuous
  const e := ⟨continuous_const, Dry.const e, fun _ => tendsto_const_nhds⟩
  comp _ hp h := h.comp hp
  prod := Reads.prod
  measurable h := h.dry.meas
  compact h := h.dry.compact
  tendsto h := r h.test

theorem law [BandKit] [CompactSpace X] [T2Space X] [BorelSpace X]
    (surj : Function.Surjective hang) (sep : ∀ x y, Same hang x y → x = y) :
    ∃ law : Measure X, UFrame.RepresentsSpots hang law ∧ law.Regular ∧
      law.IsOpenPosMeasure ∧ IsProbabilityMeasure law := by
  obtain ⟨law, reg, _, r⟩ := UFrame.exists_representsSpots hang (c.thick B)
  refine ⟨law, r, reg, r.openPos (c.thick B) surj ?_, ?_⟩
  · intro x y hn
    by_contra! h
    exact hn (sep x y h)
  have m : law.real Set.univ = 1 := by
    refine tendsto_nhds_unique r.tends_mass (tendsto_const_nhds.congr' ?_)
    filter_upwards [c.draw_prob B] with _ hi using probReal_univ.symm
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  exact m

end Hanging

open Hanging

variable {B : Base} [B.R.NeutralTensor] {c : Camera}

structure Plate (T : Tower B) (N : Negative B c.U) (F : Film B c) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [t2 : T2Space X]
  hang : c.Spot B → X
  surj : Function.Surjective hang
  g : X → T.K
  val (j : F.Index) : X → F.Target j
  stat {Y} (t : MixedTerm N Y) : X → ℝ
  motion : Reads hang g (fun _ => Camera.Spot.compass T)
  extra (j) : Reads hang (val j) (F.draw j)
  mixed {Y} (t : MixedTerm N Y) : Reads hang (stat t) t.readout
  ext (x y) : g x = g y → (∀ j, val j x = val j y) →
    (∀ {Y} (t : MixedTerm N Y), stat t x = stat t y) → x = y

attribute [instance] Plate.top Plate.compact Plate.t2

namespace Plate

variable (T : Tower B) (N : Negative B c.U) (F : Film B c)

omit [B.R.NeutralTensor] in
private theorem extraDry (j : F.Index) : Dry (F.draw j) c := Dry.ofMeasurable (F.meas j)

private theorem rankDry {Y} (t : MixedTerm N Y) : Dry t.readout c where
  meas i := (t.measurable i).aestronglyMeasurable
  compact := ⟨_, isCompact_Icc, t.readout_mem⟩


theorem nonempty [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] :
    Nonempty (Plate T N F) := by
  have gd : Dry (fun _ => Camera.Spot.compass T) c :=
    Dry.ofMeasurable fun _ => (Camera.Spot.measurable_compass T).aestronglyMeasurable
  obtain ⟨g, gc, gl⟩ := gd.limits
  choose v vc vl using fun j => (extraDry F j).limits
  choose s sc sl using fun Y (t : MixedTerm N Y) => (rankDry N t).limits
  let f (w : c.Spot B) := (g w, fun j => v j w, fun Y t => s Y t w)
  have fc : Continuous f :=
    gc.prodMk ((continuous_pi vc).prodMk (continuous_pi fun Y => continuous_pi (sc Y)))
  refine ⟨{
    X := Set.range f
    compact := isCompact_iff_compactSpace.mp (isCompact_range fc)
    hang := Set.rangeFactorization f
    surj := Set.rangeFactorization_surjective
    g := fun x => x.val.1
    val := fun j x => x.val.2.1 j
    stat := fun t x => x.val.2.2 _ t
    motion := ⟨continuous_subtype_val.fst, gd, gl⟩
    extra := fun j =>
      ⟨(continuous_apply _).comp continuous_subtype_val.snd.fst, extraDry F j, vl _⟩
    mixed := fun t => ⟨(continuous_apply _).comp ((continuous_apply _).comp
      continuous_subtype_val.snd.snd), rankDry N t, sl _ _⟩
    ext := ?_ }⟩
  intro x y g v s
  exact Subtype.ext (Prod.ext g (Prod.ext (funext v) (funext fun _ => funext s)))


variable {T N F} (P : Plate T N F)

theorem sep (x y) (h : Same P.hang x y) : x = y :=
  P.ext _ _ (h.eq P.motion) (fun j => h.eq (P.extra j)) (fun t => h.eq (P.mixed t))

theorem g_hang [BandKit] (w : c.Spot B) : P.g (P.hang w) = w.angle T :=
  tendsto_nhds_unique (P.motion.atSpot w) (w.tendsto_compass T)

theorem reads_straight [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [BandKit]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion B.P G} (hm : m.IsLevel)
    {f} (hf : T.Proj m (TimeGroup.map f))
    (a : PPoint B.P → G) (ha : ∀ p, p ∈ m.retained → ∀ e, a ⟨p, e⟩ = m.h p e) (ma : Measurable a) :
    Reads P.hang (f ∘ P.g) (fun _ => a) where
  continuous := f.continuous.comp P.motion.continuous
  dry := Dry.ofMeasurable fun _ => ma.aestronglyMeasurable
  atSpot w := by rw [Function.comp_apply, g_hang]; exact w.tendsto_straight T hm hf a ha


structure Realizes (J : P.X → Splice N) : Prop where
  stat_eq {Y} (t : MixedTerm N Y) :
    P.stat t = fun x => rk (t.eval (J x).left (J x).right)

theorem exists_realizes [BandKit] [RankQuotients.{0}]
    [Arith.EvalRank] [Arith.EvalSimplex] [B.Regular] [B.R.IsDense] [B.R.Excess]
    [(p : Nat.Primes) → (B.prime p).canSpec.Good] :
    ∃ J, P.Realizes J := by
  have h (x : P.X) : ∃ w : Splice N,
      ∀ {Y} (t : MixedTerm N Y), P.stat t x = rk (t.eval w.left w.right) := by
    obtain ⟨u, rfl⟩ := P.surj x
    obtain ⟨w, hw⟩ := u.calibrated.develop N
    exact ⟨w, fun t => tendsto_nhds_unique ((P.mixed t).atSpot u) (hw t)⟩
  choose J hJ using h
  exact ⟨J, ⟨fun t => funext fun x => hJ x t⟩⟩

namespace Realizes

variable {P} {J : P.X → Splice N} {Y : B.R.N}

theorem pair (h : P.Realizes J) (x : B.R.wires.pred Y) {y : N.L.pred Y} {a}
    (ha : N.Rep y a) :
    Reads P.hang (fun z => rk ((J z).left x ⊓ (J z).right y))
      (fun i => Exposure.pair x (a i.n) i.k) := by
  have m := P.mixed (.meet (.atom (.high x)) (.atom (.low y a ha)))
  rw [h.stat_eq] at m
  exact m

theorem align [BandKit] [LevelSourceAPI] [Arith.EvalRank] [B.Valid] [T.Valid]
    [(p : Nat.Primes) → (B.prime p).canSpec.Good] [SecondCountableTopology T.K]
    (h : P.Realizes J) (low : T.D.sub.sys.Emb N.L) (x : T.D.sub.sys.pred Y)
    (early : N.Rep (low x) (fun n => c.early T.D n x)) (z : P.X) :
    (J z).right (low x) = (J z).left (T.D.sub.incl (T.D.action.act (1, P.g z) x)) := by
  obtain ⟨w, rfl⟩ := P.surj z
  rw [g_hang]
  let y := T.D.sub.incl (T.D.action.act (1, w.angle T) x)
  have b := w.alignment x ((h.pair y early).atSpot w)
  refine Eq.trans (b := (J _).left y ⊓ (J _).right (low x)) ?_ ?_
  · exact (eq_of_le_of_rk_ge inf_le_right (by
      rw [(J _).right.rk_app, low.rk_app]
      exact b)).symm
  · exact eq_of_le_of_rk_ge inf_le_left (by
      rw [(J _).left.rk_app, T.D.sub.incl.rk_app, WireSys.Emb.rk_app]
      exact b)

end Realizes

end Plate

end OAI.ArithmeticGeometry.Langlands.Viaduct
