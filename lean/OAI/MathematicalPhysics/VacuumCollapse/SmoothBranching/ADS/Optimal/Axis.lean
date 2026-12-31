module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalAPIBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height.EnergyEstimates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# The long bootstrap

Proof of `AxisAPI`. `Rapid` will package some elementary energy
estimates.

### Plan

Box bounds:
* curvature size ε,
* full-history size `ε + β * exp(-t)`.

Crossover x, large, beyond which this envelope is O(ε).
We have about ε⁻² / x units of time to cover.

* Early (until x + O(1)): crude energy estimates give strict
  improvement. And curvature slice L² doesn't shrink (up to a constant).
* Late (from x on): `TideAPI` (improved energy) with O(1)-size
  cushions handled by the crude estimates.
* Throughout: `RepairAPI` improves the remaining bounds.

To initialize the curvature bounds, we use a low slice norm at time
10 (and all-order smallness). Transient gauge effects are allowed for
by β; it needn't be bounded by any particular power of the energy.

Finally a coercivity estimate for the energy, just at the crossover,
ensures the time achieved dominates the target time.

We also check the empty background facts of `StillAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Axis

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section
open scoped PolyFamily
open Ultra Action CEFE Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

open scoped NoPump
open Action.Adapter

private lemma split (p : ESU) : toSplit 0 p = (still p).toSplit := by
  unfold toSplit Phase.split
  rw [show ((0 : ESU → Phase) p).a = 0 from rfl, add_zero]
  rfl

private lemma rzero [GeoExterior] : toRaw 0 = still := by
  funext p
  rw [toRaw, split]
  have h : CmAt ESU 1 (0 : ESU → Frm LorAlg) p := cm_const p
  have e : (splitDeriv (toSplit 0) p).da = 0 := by
    change Ed₁ (0 : ESU → Frm LorAlg) p = 0
    simpa using (Ed₁_add h h).symm
  rw [e, Raw.toSplit_raw]

private lemma cv [GeoExterior] (p : ESU) : curvature 0 p = 0 := by
  have : (fun x => (toSplit 0 x).U) = fun _ => ESU.A₀ := by
    funext x; rw [split]; rfl
  unfold curvature
  rw [this]
  exact flat_A₀ p

private lemma uns (I : Tcr) (A : Frm TAlg) (i a) :
    unsplit (I, A, 0) i a 0 0 = (par I A i, a + tSquare A, 0, 0) := by
  have g : IsLinearMap ℝ (fun z : Two LorAlg × Tri LorAlg × Current =>
      resG I A z.1 z.2.1 z.2.2) := by poly_fam
  have k : IsLinearMap ℝ (fun z : Two LorAlg × Current => resH I.Ω (legs A) z.1 z.2) := by poly_fam
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext g.map_zero k.map_zero))
  change _ - map₂ (insertJ I) 0 = _
  rw [(plin% (map₂ (insertJ I))).map_zero, sub_zero]
  rfl

private lemma res [GeoExterior] [RawAPI] : residual 0 = 0 := by
  funext p
  change _ = (0 : Res)
  rw [← rawError_toRaw_eq_zero_iff (f := 0) (cm_const p), rzero]
  have h : CmAt ESU 1 (0 : ESU → Two LorAlg) p := cm_const p
  have e : Ed₂ (0 : ESU → Two LorAlg) p = 0 := by simpa using (Ed₂_add h h).symm
  change unsplit (ESU.I₀ p, ESU.A₀, 0) (Ed ESU.I₀ p) (Ed₁ (fun _ => ESU.A₀) p) (Ed₂ 0 p) 0 = 0
  rw [e, uns, par_I₀, flat_A₀]
  rfl

private lemma good [SplitAPI] (p : ESU) : (0 : Phase).Good p := by
  constructor
  · intro i
    change Fixes p 0
    simpa using fixes_sub (fixes_insert p 0) (fixes_insert p 0)
  · change 0 = conjugateB (packSplit (ESU.I₀ p) 0)
    obtain ⟨g⟩ := grading
    simpa using congr_arg Prod.snd (g.conn (ESU.I₀ p) 0 0).symm

private lemma back [SplitAPI] [ReflectionAPI] [RM.Period] : Background 0 := by
  have other (p : ESU) : otherConn 0 p = 0 :=
    ((ReflectionAPI.turnOne_unit ReflectionAPI.turnAlg_unit).lin p.2).map_zero
  refine ⟨fun _ => rfl, cm_const, good, fun _ => rfl,
    ?_, fun p _ => (other p).symm, ?_⟩
  · funext p
    exact ((ReflectionAPI.viaPhase_unit .inversion).lin p.2).map_zero
  · intro w _ p _
    have e : otherSolder 0 = fun _ => (0 : Phase).solder := by
      funext x
      simp only [otherSolder, other]; rfl
    rw [e]; rfl

private lemma wall [GeoExterior] [RawAPI] [SplitAPI] (p : ESU) : BackgroundWall 0 p := by
  refine ⟨(rawEdge_zero p).trace, ?_, ?_⟩
  · rw [cv]
    exact (plin% (pull₂ (E := TAlg) (tangent p))).map_zero
  · rw [res]
    rfl

variable [GeoExterior] [RawAPI] [SplitAPI]

private theorem live {a b : ℝ} {f : Script} (h : Book a b f) : Live a b (toRaw f) := by
  refine ⟨cm_toRaw h.smooth, ?_, ?_, ?_⟩
  · intro p hp
    exact good_toRaw (h.good p ⟨hp.1.2, hp.2⟩)
  · intro p hp
    exact (rawError_toRaw_eq_zero_iff ((h.smooth p).of_le (by decide))).mpr (h.actual p hp)
  · intro p hp hz
    have wall (q : ESU) (hq : q.1 ≤ b) (hz : ESU.z q = 0) : traceOne q (f q).c := by
      have hw : Edge q (f q - 0) := h.wall q hq hz
      rw [sub_zero] at hw
      exact hw.c
    rw [← rzero, ← edge_iff hz (h.good p ⟨hp.2, hz.ge⟩) (fun _ => rfl)
      (wall p hp.2 hz) (trace_highDiff ((cm_phase_c h.smooth p).of_le (by decide))
        wall hp.2 hz)]
    exact h.wall p hp.2 hz

theorem provideStill [ReflectionAPI] : StillAPI where
  toRaw_zero := rzero
  residual_zero := res
  background_zero := back
  wall_zero := wall
  live_of_book := live
  cm_paper h := (paper_eq _).symm ▸ graph_cm h
  cm_weyl h := h.snd.snd
  cm_conn h := h.snd.fst.sub cm_const

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Axis.provideStill

section
open Ultra Action CEFE Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed
open scoped NoPump

variable [RM.Primitive]

def pulse (t : ℝ) (f : Script) := slice t (weyl (toRaw f))

def Speck (ε : Hy ℝ) := Ev (0 < ε) ∧ ε ≺ 1

structure Boot (d : ℕ) (ε β t : Hy ℝ) (f : Hy Script) : Prop where
  small : Speck ε
  little : Speck β
  len : Ev (400 ≤ t)
  solo : Ev (Solo t f)
  cap : Ev (Bounded d ε β 1 t f)

/-- Auxiliary estimates to be proved along the way. -/
class Rapid : Prop where
  /-- Slice norm on the seed. -/
  start {s : Hy Script} (hs : Bud s) : pulse 10 s ≺ 1
  /-- Persistence of seed bounds, and interpolation. -/
  init {s : Hy Script} (hs : Bud s) (d n : ℕ) {ρ : Hy ℝ} (hr : Speck ρ)
      (tiny : pulse 10 s ≲ ρ ^ (n + 2)) :
    ∃ β : Hy ℝ, Speck β ∧ ∀ (t : Hy ℝ) (f : Hy Script), Ev (Through s t f) →
      Ev (pulse 10 f = pulse 10 s) ∧
      (∀ u : Hy ℝ, Ev (Fits 10 400 u) → core d u f ≺ ρ ^ n) ∧
      (∀ u : Hy ℝ, Ev (Fits 0 400 u) → silk d u f ≺ β)
  /-- Crude energy estimates, including the j=0 lower bound. -/
  short {d : ℕ} (hd : 1000 ≤ d) {ε β t : Hy ℝ} {f : Hy Script}
      (h : Boot d ε β t f) {a b : Hy ℝ}
      (ha : Ev (Fits 10 t a)) (hb : Ev (Fits 10 t b)) (ab : Ev (a ≤ b))
      (brief : (b - a) * ε ≺ 1) :
    pulse a f ≲ pulse b f ∧
    (core d a f ≺ ε → core d b f ≺ ε)
  /-- Simple Sobolev bounds on a box. -/
  first {k d : ℕ} (hd : k + 1000 ≤ d) {t r : Hy ℝ}
      {f : Hy Script} (sm : Ev (Cm ESU ∞ f)) (hr : Speck r)
      (h : silk d t f ≲ r) :
    cost (d + 1) t (conn (toRaw f)) ≲ r ∧
    ∀ w : List (Fin 4), w.length ≤ k →
      ∀ p : Hy ESU, Ev (p ∈ iSlab (box t)) →
        ‖Ederivs w (toRaw f - still) p‖ ≲ r ∧
        ‖Ederivs w (weyl (toRaw f)) p‖ ≲ r ∧
        ‖Ederivs w (conn (toRaw f)) p‖ ≲ r

/-! ## Some bookkeeping -/

section
variable {ε β : Hy ℝ}

attribute [local price_def] Speck envelope Fits

omit [RM.Primitive] in
lemma envSmall (hε : Speck ε) (hβ : Speck β) {u : Hy ℝ} (hu : Ev (0 ≤ u)) :
    Speck (envelope ε β u) := by aprice [hε, hβ, hu]

omit [RM.Primitive] in
lemma envClose (hε : Speck ε) (hβ : Speck β) {u v : Hy ℝ} (hu : Ev (v - 100 ≤ u)) :
    envelope ε β u ≲ envelope ε β v := by aprice [hε, hβ, hu]

variable {d : ℕ} {t u : Hy ℝ} {f : Hy Script}

lemma Boot.cr (h : Boot d ε β t f) (hu : Ev (Fits 10 t u)) :
    core d u f ≲ ε := by
  have g : Ev (0 ≤ core d u f ∧ core d u f ≤ ε) :=
    (h.cap.and hu).mono fun h => ⟨core_nonneg, (h.1.curvature u h.2).trans_eq (one_mul _)⟩
  aprice [g]

lemma Boot.sk (h : Boot d ε β t f) (hu : Ev (Fits 0 t u)) :
    silk d u f ≲ envelope ε β u := by
  have g : Ev (0 ≤ silk d u f ∧ silk d u f ≤ envelope ε β u) :=
    (h.cap.and hu).mono fun h => ⟨silk_nonneg, (h.1.history u h.2).trans_eq (one_mul _)⟩
  aprice [g]

lemma Boot.cm (h : Boot d ε β t f) : Ev (Cm ESU ∞ f) :=
  h.solo.mono fun h => h.smooth

end

/-! ## The crossover -/

structure Span (ε β x T : Hy ℝ) : Prop where
  he : Speck ε
  hb : Speck β
  big : 1 ≺ x
  fits : Ev (Fits 400 T x)
  fast : x * ε ≺ 1
  slow : T * ε ^ 2 ≺ 1
  cover : envelope ε β x ≲ ε

attribute [local price_def] Fits Speck

section
variable {ε β x T t : Hy ℝ} {d : ℕ} {f : Hy Script}

lemma Boot.skLate (h : Boot d ε β t f) (g : Span ε β x T)
    (u : Hy ℝ) (hu : Ev (Fits x t u)) : silk d u f ≲ ε := by
  have fit : Ev (Fits 0 t u) := by aprice [hu, g.fits]
  exact (h.sk fit).trans
    ((envClose g.he g.hb (v := x) (by aprice [hu])).trans g.cover)

variable [Rapid] (hd : 1000 ≤ d)

include hd in
lemma Boot.coolLate (h : Boot d ε β t f) (g : Span ε β x T) :
    Cool d ε x t (toRaw f) where
  curvature _ hu := h.cr (by aprice [hu, g.fits])
  connection u hu := (Rapid.first (k := 0) (by omega) h.cm g.he (h.skLate g u hu)).1

variable [StillAPI] [TideAPI] [RepairAPI]

include hd

/-- Strict curvature improvement. -/
lemma Boot.better (h : Boot d ε β t f) (g : Span ε β x T)
    (len : Ev (t ≤ T)) (start : core d 10 f ≺ ε)
    (u : Hy ℝ) (hu : Ev (Fits 10 t u)) : core d u f ≺ ε := by
  -- early
  have early (v : Hy ℝ) (hv : Ev (Fits 10 t v)) (hfast : Ev (v ≤ x + 50000)) :
      core d v f ≺ ε :=
    (Rapid.short hd h (by aprice [hv]) hv (hv.mono fun h => h.1)
      (by aprice [hv, hfast, g.he, g.fast])).2 start
  by_cases fast : Ev (u ≤ x + 50000)
  · exact early u hu fast
  have wide : Ev (x + 30000 ≤ t) := by aprice [fast, hu]
  have startx : Ev (10 ≤ x) := by aprice [g.fits]
  -- late
  have live : Ev (Live x t (toRaw f)) := by
    filter_upwards [h.solo, startx] with _ hf hx
    exact (live_of_book hf.toBook).mono (by linarith) le_rfl
  have cool := h.coolLate hd g
  have turn := RepairAPI.turns hd g.he.1 g.he.2 startx h.solo (h.skLate g) cool
  have slow : (t - x) * ε ^ 2 ≺ 1 := by aprice [wide, startx, len, g.slow]
  have inner : core d (u - 10000) f ≺ ε :=
    TideAPI.long hd g.he.1 g.he.2 wide slow live cool turn
      (fun v hv => early v (by aprice [hv, wide, startx]) (by aprice [hv]))
      (u - 10000) (by aprice [fast, hu])
  -- cushion
  exact (Rapid.short hd h (by aprice [fast, hu, startx]) hu (by aprice [])
    (by aprice [g.he])).2 inner

lemma Boot.polish (h : Boot d ε β t f) (g : Span ε β x T)
    (len : Ev (t ≤ T)) (start : core d 10 f ≺ ε)
    (u : Hy ℝ) (hu : Ev (Fits 200 t u)) :
    silk d u f ≺ envelope ε β u := by
  have r := envSmall (u := u) g.he g.hb (by aprice [hu])
  apply RepairAPI.improve hd r.1 r.2 h.solo hu
  · intro v hv
    have s : ε ≲ envelope ε β u := by
      unfold envelope; aprice [g.he, g.hb]
    aprice [h.better hd g len start v (by aprice [hv, hu]), s, r]
  · intro v hv
    exact (h.sk (by aprice [hv, hu])).trans (envClose g.he g.hb (hv.mono fun h => h.1))
end

/-! ## Starting, unrolling and finishing -/

/-- Prepared scales and seed bounds. -/
structure Pack (d : ℕ) (s : Hy Script) (θ : ℝ) (E ε β x T : Hy ℝ) : Prop where
  span : Span ε β x T
  seed : Ev (Seed s)
  init (t : Hy ℝ) (f : Hy Script) : Ev (Through s t f) →
    Ev (pulse 10 f = pulse 10 s) ∧
    (∀ u : Hy ℝ, Ev (Fits 10 400 u) → core d u f ≺ ε) ∧
    (∀ u : Hy ℝ, Ev (Fits 0 400 u) → silk d u f ≺ envelope ε β u)
  time :
    pulse 10 s ^ 4 ≲ ε ^ 2 * (E + ε ^ 3) →
      (E ^ (-1 + θ) ≺ T ∧ ε ^ 3 ≺ E)

namespace Pack

variable {ε β x T E : Hy ℝ} {θ : ℝ} {d : ℕ} {s : Hy Script}
    (p : Pack d s θ E ε β x T)

omit [RM.Primitive] in
private lemma bound {t : Hy ℝ} {f : Hy Script} {c : ℝ} (cpos : 0 < c)
    (he : Speck ε) (hb : Speck β)
    (cr : ∀ u : Hy ℝ, Ev (Fits 10 t u) → core d u f ≺ ε)
    (sk : ∀ u : Hy ℝ, Ev (Fits 0 t u) → silk d u f ≺ envelope ε β u) :
    Ev (Bounded d ε β c t f) := by
  have b : Ev (∀ u, Fits 10 t u → core d u f ≤ c * ε) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => by aprice [cr u hu, he, cpos]
  have a : Ev (∀ u, Fits 0 t u → silk d u f ≤ c * envelope ε β u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => by
      aprice [sk u hu, envSmall he hb (hu.mono fun h => h.1), cpos]
  filter_upwards [b, a] with _ b a using ⟨b, a⟩

include p

lemma begin : Ev (Bounded d ε β 1 400 s) :=
  have h := p.init 400 s (p.seed.mono Seed.through)
  bound zero_lt_one p.span.he p.span.hb h.2.1 h.2.2

lemma boot {t : Hy ℝ} {f : Hy Script} (hf : Ev (Through s t f))
    (hb : Ev (Bounded d ε β 1 t f)) : Boot d ε β t f :=
  ⟨p.span.he, p.span.hb, hf.mono (·.length), hf.mono (·.toSolo), hb⟩

variable [Rapid]

lemma improve [StillAPI] [TideAPI] [RepairAPI] (hd : 1000 ≤ d) :
    Ev (∀ t ≤ T, ∀ f, Through s t f → Bounded d ε β 1 t f →
      Bounded d ε β (1 / 2) t f) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun len => ev_forall.mpr fun f =>
    ev_imp.mpr fun hf => ev_imp.mpr fun hb => ?_
  have boot := p.boot hf hb
  obtain ⟨-, cr, sk⟩ := p.init t f hf
  have start := cr 10 (by aprice [])
  refine bound (by norm_num) boot.small boot.little (boot.better hd p.span len start) ?_
  intro u hu
  by_cases hu' : Ev (Fits 200 t u)
  · exact boot.polish hd p.span len start u hu'
  exact sk u (by aprice [hu, hu'])

omit [RM.Primitive] [Rapid] p in
private lemma cover {T : ℝ} (hT : 400 ≤ T)
    {q : ESU} (hq : q ∈ iSlab (Icc 0 T)) :
    ∃ u, Fits 0 T u ∧ q ∈ iSlab (box u) := by
  obtain ⟨⟨h₁, h₂⟩, hq⟩ := hq
  rcases le_total q.1 (T - 1) with ht | ht
  · exact ⟨q.1, ⟨h₁, by linarith⟩, ⟨le_rfl, by linarith⟩, hq⟩
  · exact ⟨T - 1, ⟨by linarith, by linarith⟩, ⟨ht, by linarith⟩, hq⟩

lemma done {f : Hy Script} {k : ℕ} (hd : k + 1000 ≤ d)
    (hf : Ev (Through s T f)) (hb : Ev (Bounded d ε β 1 T f)) :
    Branch θ k s E f T ε x := by
  have boot := p.boot hf hb
  refine ⟨hf, ?_, p.span.he.1, p.span.he.2, p.span.big, p.span.fits, ?_, ?_⟩
  · intro w hw q hq
    obtain ⟨u, hu⟩ := ev_exists.mp (show Ev (∃ u, Fits 0 T u ∧ q ∈ iSlab (box u)) from
      (boot.len.and hq).mono fun h => cover h.1 h.2)
    obtain ⟨fit, box⟩ := ev_and.mp hu
    have r := envSmall boot.small boot.little (fit.mono fun h => h.1)
    aprice [(Rapid.first hd boot.cm r (boot.sk fit)).2 w hw q box |>.1, r]
  · intro w hw q hq
    have sk := boot.skLate p.span x (by aprice [p.span.fits])
    exact ((Rapid.first hd boot.cm boot.small sk).2 w hw q hq).2
  · intro h
    change pulse x f ^ 4 ≲ _ at h
    have short : pulse 10 f ≲ pulse x f :=
      (Rapid.short (by omega) boot (by aprice [boot.len])
        (by aprice [p.span.fits]) (by aprice [p.span.fits])
        (by aprice [p.span.fast, boot.small])).1
    apply p.time
    aprice [short, (p.init T f hf).1, h]

end Pack

/-! ## Choosing scales -/

section
omit [RM.Primitive]

variable {ρ β : Hy ℝ} {n : ℕ} (hr : Speck ρ) (hn : 100 ≤ n)

include hr hn

lemma span (hb : Speck β) :
    Span (ρ ^ n) β (ρ⁻¹) (ρ / (ρ ^ n) ^ 2) where
  he := by aprice [hr, hn]
  hb := hb
  big := by aprice [hr]
  fits := by aprice [hr, hn]
  fast := by aprice [hr, hn]
  slow := by aprice [hr]
  cover := by
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_exp_div_pow_atTop n).eventually (Filter.eventually_ge_atTop 1))
    have x : Ev (1 ≤ Real.exp (ρ⁻¹) / (ρ⁻¹) ^ n) :=
      (show Ev (a ≤ ρ⁻¹) by aprice [hr]).mono fun h => ha _ h
    unfold envelope
    aprice [x, hb, hr]

lemma duration {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (hnθ : 100 < θ * n)
    {E z : Hy ℝ} (hE : Speck E) (defn : Ev (Real.sqrt E + z = ρ ^ (n + 2)))
    (h : z ^ 4 ≲ (ρ ^ n) ^ 2 * (E + (ρ ^ n) ^ 3)) :
    E ^ (-1 + θ) ≺ ρ / (ρ ^ n) ^ 2 ∧ (ρ ^ n) ^ 3 ≺ E := by
  have low : Ev (ρ ^ (2 * n + 9) ≤ E) := by
    by_contra e
    have small : z ≺ ρ ^ (n + 2) := by aprice [h, hE, hr, hn, e]
    aprice [small, defn, e, hE, hr, hn]
  have y : Ev (E ^ (-1 + θ) ≤ ρ ^ (-2 * (n : ℝ) + 2)) := by
    filter_upwards [low, show Ev (ρ ∈ Ioo (0 : ℝ) 1) from
      show Ev (0 < ρ ∧ ρ < 1) by aprice [hr]] with _ low hr
    refine (Real.rpow_le_rpow_of_nonpos (pow_pos hr.1 _) low
      (show -1 + θ ≤ 0 by linarith [hθ.2])).trans ?_
    rw [← Real.rpow_natCast_mul hr.1.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le
    push_cast; linarith [hθ.1]
  exact ⟨by aprice [y, hr, hE], by aprice [low, hr, hn]⟩

end

lemma pack [Rapid] {s : Hy Script} (hs : Bud s) (d : ℕ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {E : Hy ℝ} (hE : Speck E) :
    ∃ ε β x T : Hy ℝ, Pack d s θ E ε β x T := by
  obtain ⟨n, hnθ⟩ := exists_nat_gt (100 / θ)
  have hnθ := (div_lt_iff₀' hθ.1).mp hnθ
  have hn : 100 ≤ n := by
    suffices (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast this
    exact hnθ.le.trans (mul_le_of_le_one_left (by positivity) hθ.2.le)
  have pos : Ev (0 ≤ pulse 10 s) := .of_forall (lpNorm_nonneg ..)
  have small : Speck (Real.sqrt E + pulse 10 s) := by aprice [Rapid.start hs, hE, pos]
  obtain ⟨ρ, hr, defn⟩ : ∃ ρ : Hy ℝ, Speck ρ ∧ Ev (Real.sqrt E + pulse 10 s = ρ ^ (n + 2)) := by
    refine ⟨(Real.sqrt E + pulse 10 s) ^ (((n : ℝ) + 2)⁻¹), ?_⟩
    aprice [small]
  have tiny : pulse 10 s ≲ ρ ^ (n + 2) := by aprice [pos, defn]
  obtain ⟨β, hb, seed⟩ := Rapid.init hs d n hr tiny
  have g := span hr hn hb
  refine ⟨_, _, _, _, g, hs.seed, ?_, duration hr hn hθ hnθ hE defn⟩
  intro t f hf
  obtain ⟨eq, cr, sk⟩ := seed t f hf
  refine ⟨eq, cr, fun u hu => ?_⟩
  unfold envelope
  aprice [g.he, hb, hu, sk u hu]

theorem provide [StillAPI] [TideAPI] [RepairAPI] [UnrollAPI] [Rapid] : AxisAPI where
  grow := by
    intro θ hθ k s hs E pos tiny
    obtain ⟨d₀, cont⟩ := UnrollAPI.criterion
    let d := max d₀ (k + 1000)
    have hd : k + 1000 ≤ d := le_max_right ..
    obtain ⟨r, hr, ext⟩ := cont d (le_max_left ..)
    obtain ⟨ε, β, x, T, p⟩ := pack hs d hθ (E := E) ⟨pos, tiny⟩
    have ok : Ev ((0 < ε ∧ ε < r) ∧ (0 < β ∧ β < r) ∧ 400 ≤ T) := by
      aprice [p.span.he, p.span.hb, hr, p.span.fits]
    have endpt : Ev (∃ f, Through s T f ∧ Bounded d ε β 1 T f) := by
      filter_upwards [ok, p.seed, p.begin, p.improve (by omega)] with _ h hs hb improve
      exact ext h.1 h.2.1 h.2.2 hs hb improve
    obtain ⟨f, hf⟩ := ev_exists.mp endpt
    obtain ⟨hf, hb⟩ := ev_and.mp hf
    exact ⟨f, T, ε, x, p.done hd hf hb⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Axis.provide

/-!
# Crude energy estimates

`Axis.Rapid`: the short-time bounds. For a small script on a
fixed-size box the `Height` energy estimates give control on increments
of the temporal energies. Propagate over many boxes with a varying
envelope. At order zero this just compares the slice norm at the two
ends.

Also handle the fixed initial slab by these estimates and interpolation.
-/

section
open scoped Ultra.Grow
open Ultra Action CEFE Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

open Action.Height hiding cost
open Action.Energy hiding Fits
open scoped NoPump

attribute [local price_def] Speck Fits
variable {d : ℕ} {f : Hy Script} {w : Box} {b c : Hy ℝ}

section
open scoped RealLinear

lemma of_silk [StillAPI] {t : Hy ℝ} (sm : Smooth f) (h : silk d t f ≲ b) :
    Big (unit t) (d + 1) f b :=
  have g : Big (unit t) (d + 1) (paper f) b := ⟨sm.mono cm_paper, h⟩
  (g.congr (.of_forall (paper_eq f))).vals'

lemma at_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [RM.LocalPWAPI]
    {u : Hy (ESU → E)} (h : Big w d u b) (wide : w.Wide)
    {is : List (Fin 4)} (len : is.length + 3 ≤ d)
    {p : Hy ESU} (hp : Ev (p ∈ w.S)) : ‖Ederivs is u p‖ ≲ b := by
  obtain ⟨c, hc, hal⟩ := (h.eds is (j := 3) (by omega)).cap wide le_rfl
  exact Ultra.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    ((hal.and hp).mono fun h => h.1 p h.2)) hc

variable [System] [API]

lemma gap_cost (h : Big w d f b) (wide : w.Wide) (short : w.Short) (hd : 6 ≤ d) :
    Big w d (gap f) b :=
  ((coeff short _ rawConn_smooth).act h wide hd le_rfl).pay (by ugrow [])

lemma conn_cost (h : Big w d f b) (wide : w.Wide) (short : w.Short) (hd : 6 ≤ d) :
    Big w d (conn (toRaw f)) b := by
  apply (gap_cost h wide short hd).congr
  apply Ev.of_forall; intro; funext p
  change _ = (toRaw f p).A - ESU.A₀
  rw [raw_A, add_sub_cancel_left]

lemma weyl_cost [Adapter.SplitAPI] (h : Big w (d + 1) f b)
    (wide : w.Wide) (short : w.Short) (hd : 6 ≤ d) (small : b ≲ 1) :
    Big w d (weyl (toRaw f)) b := by
  have hp := h.down (Nat.le_succ d)
  have ht := ((h.clm pot).high).add (hp.clm curv)
  have h₁ := (coeff short _ grade.smooth_B₀).act (hp.clm red) wide hd le_rfl
  have h₂ := h₁.act (hp.clm pair) wide hd le_rfl
  have hb : Big w d (bend f) b := h₂.pay (by ugrow [small])
  exact (ht.add hb).congr (.of_forall (W_eq f).symm)

lemma first [Adapter.SplitAPI] [RM.LocalPWAPI] [StillAPI]
    {k : ℕ} (hd : k + 1000 ≤ d) {t : Hy ℝ} (sm : Smooth f) (hb : Speck b)
    (h : silk d t f ≲ b) :
    cost (d + 1) t (conn (toRaw f)) ≲ b ∧
    ∀ is : List (Fin 4), is.length ≤ k →
      ∀ p : Hy ESU, Ev (p ∈ iSlab (box t)) →
        ‖Ederivs is (toRaw f - still) p‖ ≲ b ∧
        ‖Ederivs is (weyl (toRaw f)) p‖ ≲ b ∧
        ‖Ederivs is (conn (toRaw f)) p‖ ≲ b := by
  have hf := of_silk sm h
  have hc := conn_cost hf unit_wide unit_short (by omega)
  have hw := weyl_cost hf unit_wide unit_short (by omega) (by aprice [hb])
  have g : Big (unit t) d (toRaw f - still) b := by
    have hg : Big (unit t) d (fun p => ((0, conn (toRaw f) p, weyl (toRaw f) p) : Raw)) b :=
      Cost.zero.prod ((hc.down (Nat.le_succ d)).prod hw)
    apply hg.congr
    apply Ev.of_forall; intro; funext p
    change _ = ((ESU.I₀ p - ESU.I₀ p, conn (toRaw f) p, weyl (toRaw f) p - 0) : Raw)
    rw [sub_self, sub_zero]
  exact ⟨hc.ample, fun _ hi _ hp => ⟨at_point g unit_wide (by omega) hp,
    at_point hw unit_wide (by omega) hp, at_point hc unit_wide (by omega) hp⟩⟩

/-! ## Setup on one box -/

structure Cell (w : Box) (d : ℕ) (f : Hy Script) (b : Hy ℝ) : Prop where
  hd : 12 ≤ d
  wide : w.Wide
  short : w.Short
  small : Speck b
  state : Big w d f b
  fits : Energy.Fits w (a f)
  law : Ev (∀ p ∈ w.S, aligned p (a f p) ∧ pec p (Z f p) ∧
    recoError f p = 0 ∧ dirError f p = 0)

lemma Cell.of_book [RM.LocalPWAPI] [StillAPI]
    (wide : w.Wide) (short : w.Short) (hd : 12 ≤ d) {t : Hy ℝ}
    (bk : Ev (Book 1 t f)) (fit : Ev (1 ≤ w.l ∧ w.r ≤ t))
    (small : Speck b) (h : Big w d f b) :
    Cell w d f b := by
  have g : Energy.Fits w (a f) := by
    obtain ⟨c, hc, hal⟩ := (h.clm av).cap wide (by omega)
    have hband : Ev (c ≤ band) := by aprice [hc, small, API.band_pos]
    exact (hal.and hband).mono fun k p hp => (k.1 p hp).trans k.2
  refine ⟨hd, wide, short, small, h, g, ?_⟩
  filter_upwards [bk, wide, fit, g] with _ bk wide fit g p hp
  have ht : 1 < t := by rlinear [wide, fit.1, fit.2]
  let : RM.Period := ⟨1, le_rfl⟩
  exact API.book background_zero bk ht p ⟨Icc_subset_Icc fit.1 fit.2 hp.1, hp.2⟩
    (g p hp) (fun _ => wall_zero p)

def Y (j : ℕ) (f : Script) := tank j (a f) (Z f)

namespace Cell
variable (s : Cell w d f b) {j : ℕ} {σ : Strength}
include s

omit [API] in
lemma six : 6 ≤ d := le_trans (by decide) s.hd

omit [API] in
lemma three : 3 ≤ d := le_trans (by decide) s.hd

omit [API] in
lemma one : b ≲ 1 := by aprice [s.small]

omit [API] in
lemma coeff_b : Big w d (a f) b := s.state.clm av

omit [API] in
lemma coeff : Big w d (a f) 1 := s.coeff_b.pay s.one

lemma cmW : Smooth (W f) := s.state.sm.mono API.cm_W
lemma cmZ : Smooth (Z f) := s.state.sm.mono API.cm_Z

lemma cont (j) : Ev (Continuous (Y j f)) :=
  (s.coeff.sm.and s.cmZ).mono fun h => API.continuous_tank _ h.1.continuous h.2

variable [RM.LocalPWAPI]

lemma enc : Big w d (encode ∘ a f) 1 :=
  s.coeff.compose s.wide s.short s.three API.smooth_encode

lemma recov : Big w d (reco ∘ a f) 1 :=
  s.coeff.compose s.wide s.short s.three API.smooth_reco

lemma enc_cost (hj : j ≤ d) (h : Cost σ w j (W f) c) : Cost σ w j (Z f) c :=
  (s.enc.act h s.wide s.six hj).pay (by ugrow [])

lemma reco_cost (hj : j ≤ d) (h : Cost σ w j (Z f) c) : Cost σ w j (W f) c :=
  ((s.recov.act h s.wide s.six hj).pay (by ugrow [])).eqOn s.cmW
    (s.law.mono fun law p hp => (sub_eq_zero.mp (law p hp).2.2.1).symm)

lemma lower : Big w d (fun p => B f p - B₀) b := by
  have h₁ := (s.coeff.compose s.wide s.short s.three API.smooth_low).act
    (gap_cost s.state s.wide s.short s.six) s.wide s.six le_rfl
  have h₂ := ((s.coeff_b.sub Cost.zero).diffuse s.wide s.three Cost.zero s.one
    API.smooth_low).act (Cost.const s.short _ ESU.A₀) s.wide s.six le_rfl
  apply ((h₁.pay (by ugrow [])).add (h₂.pay (by ugrow []))).congr
  apply Ev.of_forall; intro; funext p
  change _ + (Height.low (a f p) ESU.A₀ - B₀) = B f p - B₀
  rw [B, raw_A, map_add, ← add_sub_assoc, add_comm]; rfl

lemma force_bound (hj : j ≤ d) (h : Cost σ w j (Z f) c) :
    Cost σ w j (force (a f) (Z f)) (b * c) := by
  apply (s.lower.act h s.wide s.six hj).eqOn
  · exact (s.coeff.sm.and s.cmZ).mono fun h => API.cm_force h.1 h.2
  filter_upwards [s.law] with _ law p hp
  have e : Height.dir (a f) (Z f) p = _ := sub_eq_zero.mp (law p hp).2.2.2
  rw [force, e]; rfl

lemma dir_bound (hj : j ≤ d) (h : Cost σ w j (Z f) c) :
    Cost σ w j (Height.dir (a f) (Z f)) c :=
  (((s.force_bound hj h).pay (by ugrow [s.one])).add (h.clm B₀)).congr
    (.of_forall (funext fun _ => sub_add_cancel ..))

variable {t : Hy ℝ}

lemma slice_cmp (ht : Ev (t ∈ w.I)) :
    pulse t f ≲ slice t (Z f) ∧ slice t (Z f) ≲ pulse t f := by
  have h : Page .big t (Z f) (slice t (Z f)) := ⟨s.cmZ, Bound.rfl⟩
  have g : Page .big t (W f) (pulse t f) := ⟨s.cmW, Bound.rfl⟩
  have h₁ := (h.mult (s.recov.cap s.wide s.three) s.recov.sm ht (app ..)).eqOn s.cmW
    ((s.law.and ht).mono fun law q hq => (sub_eq_zero.mp
      (law.1 (t, q) ⟨law.2, hq⟩).2.2.1).symm)
  have h₂ := g.mult (s.enc.cap s.wide s.three) s.enc.sm ht (app ..)
  exact ⟨h₁.ample.trans (by ugrow []), h₂.ample.trans (by ugrow [])⟩

end Cell

lemma fuel_slice {a : ESU → Gap} {z : ESU → Signal}
    (ha : Continuous a) (hz : Continuous z) {C : ℝ}
    (cmp : ∀ u : Gap, ‖u‖ ≤ band → ∀ x,
      fuel u x ≤ C * ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ C * fuel u x)
    {t : ℝ} (fit : ∀ q ∈ north, ‖a (t, q)‖ ≤ band) :
    let y := ∫ q, fuel (a (t, q)) (z (t, q)) ∂patch
    y ≤ C * slice t z ^ 2 ∧ slice t z ^ 2 ≤ C * y := by
  have hc := API.smooth_fuel.continuous.comp (ha.prodMk hz)
  have cp : Continuous (fun q : S3 => (t, q)) := continuous_const.prodMk continuous_id
  have hi : Integrable (fun q => fuel (a (t, q)) (z (t, q))) patch := int_patch (hc.comp cp)
  have ki : Integrable (fun q => ‖z (t, q)‖ ^ 2) patch := int_patch ((hz.norm.pow _).comp cp)
  rw [slice_square hz]
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae hi (ki.const_mul _) (ae_patch.mono fun q hq => (cmp _ (fit q hq) _).1),
    integral_mono_ae ki (hi.const_mul _) (ae_patch.mono fun q hq => (cmp _ (fit q hq) _).2)⟩

namespace Cell
variable (s : Cell w d f b) {j : ℕ} {t : Hy ℝ}
include s

lemma y_cmp (ht : Ev (t ∈ w.I)) (j) :
    Y j f t ≲ slice t (Ederivs (dt j) (Z f)) ^ 2 ∧
      slice t (Ederivs (dt j) (Z f)) ^ 2 ≲ Y j f t := by
  obtain ⟨C, hC, cmp⟩ := API.fuel_bounds
  have g : Ev (Y j f t ≤ C * slice t (Ederivs (dt j) (Z f)) ^ 2 ∧
      slice t (Ederivs (dt j) (Z f)) ^ 2 ≤ C * Y j f t) := by
    filter_upwards [s.coeff.sm, s.cmZ.eds (dt j), s.fits, ht] with _ ha hz fit ht
    exact fuel_slice ha.continuous hz.continuous cmp (fun q hq => fit _ ⟨ht, hq⟩)
  aprice [g, hC]

variable [RM.LocalPWAPI]

lemma pulse_cmp (ht : Ev (t ∈ w.I)) :
    Y 0 f t ≲ (pulse t f) ^ 2 ∧ (pulse t f) ^ 2 ≲ Y 0 f t :=
  have g : Y 0 f t ≲ slice t (Z f) ^ 2 ∧ slice t (Z f) ^ 2 ≲ Y 0 f t := s.y_cmp ht 0
  by aprice [g, s.slice_cmp ht]

omit [RM.LocalPWAPI] in
lemma y_small (hy : ∀ t : Hy ℝ, Ev (t ∈ w.I) → Y j f t ≺₀ c ^ 2) :
    Tiny w 0 (Ederivs (dt j) (Z f)) c := by
  have hh : Ev (w.l ≤ w.r) := s.wide.mono fun g => by rlinear [g]
  apply Cost.of_slice (s.cmZ.eds _) s.short hh
  intro t ht
  show _ ≺₀ _
  aprice [hy t ht, s.y_cmp ht j]

lemma y_recover (h : Big w d (W f) c)
    (hy : ∀ j ≤ d, ∀ t : Hy ℝ, Ev (t ∈ w.I) → Y j f t ≺₀ c ^ 2) :
    Tiny w d (W f) c := by
  apply s.reco_cost le_rfl
  have low : Tiny w 0 (Z f) c := s.y_small (hy 0 (Nat.zero_le _))
  have mid : Tiny w (d - 1) (Z f) c :=
    (s.enc_cost le_rfl h).compact low s.wide (by have := s.hd; omega)
  have hl : Ev (w.l ∈ w.I) := s.wide.mono fun g => ⟨le_rfl, by rlinear [g]⟩
  exact spatial s.coeff s.wide s.fits s.hd hl (s.law.mono fun l p hp => (l p hp).2.1)
    mid (s.y_small (hy d le_rfl)) (s.dir_bound (Nat.sub_le ..) mid)
    (Cost.empty s.cmZ (.of_forall le_rfl))

lemma y_sample (h : Tiny w d (W f) c) (hj : j ≤ d) :
    ∃ t : Hy ℝ, Ev (t ∈ w.I) ∧ Y j f t ≺₀ c ^ 2 := by
  have hw : Ev (w.l + 1 / 4 ≤ w.r) := s.wide
  obtain ⟨t, ht, -, hs⟩ := sample s.coeff.sm s.cmZ (by aprice [hw]) s.fits j
  have g := ((s.enc_cost le_rfl h).eds (dt j) (j := 0) (by simpa [dt])).small
  refine ⟨t, ht, ?_⟩
  unfold Y
  aprice [g, hs, hw]

end Cell

variable [Plus]

lemma Cell.increment [RM.LocalPWAPI] (s : Cell w d f b)
    {j : ℕ} (hj : j ≤ d) (h : Big w j (W f) c)
    {x y : Hy ℝ} (hxy : Ev (w.l ≤ x ∧ x ≤ y ∧ y ≤ w.r)) :
    Y j f y - Y j f x ≲ b * c ^ 2 := by
  obtain ⟨M, hm⟩ := s.coeff.control s.wide s.fits
  obtain ⟨C, -, hc⟩ := Plus.temporal s.hd M
  have hz := s.enc_cost hj h
  have hf := s.force_bound hj hz
  let v : Box := ⟨x, y⟩
  have sub : v.Sub w := hxy.mono fun h => ⟨h.1, h.2.2⟩
  have e : Ev (|Y j f y - Y j f x| ≤
      C * v.fee j (Z f) * (v.fee j (force (a f) (Z f)) +
        w.fee d (a f) * w.fee j (Z f))) := by
    filter_upwards [hm, hxy, hz.sm, s.law] with _ hm hxy sm law
    have incl : v.S ⊆ w.S := fun p hp =>
      ⟨Icc_subset_Icc hxy.1 hxy.2.2 hp.1, hp.2⟩
    exact hc j hj hm sm x y hxy.1 hxy.2.1 hxy.2.2
      (fun p hp => (law p (incl hp)).1)
      (fun p hp => (law p (incl hp)).2.1)
  ugrow [e, s.coeff_b.ample, hz.ample, (hz.shrink sub).ample, (hf.shrink sub).ample]

/-! ## Propagation

We use the maximum of an increment divided by a barrier. The barrier
simply pays for the short steps up to each time. -/

section
omit [System] [API] [Plus]

def pay (l ε β y : ℝ) := ε * (y - l + 1) + β * (2 - Real.exp (-y))

lemma pay_low {l ε β y : ℝ} (hl : 0 ≤ l) (he : 0 < ε) (hb : 0 < β) (hy : l ≤ y) :
    ε + β ≤ pay l ε β y := by
  have h : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold pay; nlinarith

lemma pay_step {l ε β x y : ℝ} (he : 0 < ε) (hb : 0 < β) (e : x + 1 = y) :
    envelope ε β x ≤ 2 * (pay l ε β y - pay l ε β x) := by
  subst y
  have h : 2 * Real.exp (-(x + 1)) ≤ Real.exp (-x) := calc
    _ ≤ Real.exp 1 * Real.exp (-(x + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, show (1 : ℝ) + -(x + 1) = -x by ring]
  unfold pay envelope
  linarith [mul_le_mul_of_nonneg_left h hb.le]

lemma max_inc {l r ε β : ℝ} (hl : 0 ≤ l) (he : 0 < ε) (hb : 0 < β) (lr : l + 1 ≤ r)
    {g : ℝ → ℝ} (gc : Continuous g) :
    ∃ M x y, Fits l r x ∧ x ≤ y ∧ y ≤ x + 1 ∧
      0 ≤ M ∧ M * envelope ε β x ≤ 2 * |g y - g x| ∧
      ∀ t ∈ Icc l r, |g t - g l| ≤ M * pay l ε β t := by
  have pos (y) (hy : y ∈ Icc l r) : 0 < pay l ε β y :=
    (add_pos he hb).trans_le (pay_low hl he hb hy.1)
  let m y := |g y - g l| / pay l ε β y
  have cont : ContinuousOn m (Icc l r) := by
    have p : Continuous (pay l ε β) := by unfold pay; fun_prop
    exact ((gc.sub continuous_const).abs.continuousOn).div p.continuousOn
      (fun y hy => (pos y hy).ne')
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) cont
  let M := m y
  have peak : |g y - g l| = M * pay l ε β y :=
    (div_mul_cancel₀ _ (pos y hy).ne').symm
  have nn : 0 ≤ M := div_nonneg (abs_nonneg _) (pos y hy).le
  have bound (t) (ht : t ∈ Icc l r) := (div_le_iff₀ (pos t ht)).mp (high ht)
  rcases le_total y (l + 1) with early | late
  · refine ⟨M, l, y, ⟨le_rfl, lr⟩, hy.1, early, nn, ?_, bound⟩
    have h : envelope ε β l ≤ ε + β := by
      have g : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      unfold envelope; nlinarith
    refine (mul_le_mul_of_nonneg_left (h.trans (pay_low hl he hb hy.1)) nn).trans ?_
    rw [← peak]
    linarith [abs_nonneg (g y - g l)]
  · let x := y - 1
    have e : x + 1 = y := sub_add_cancel ..
    have lx : l ≤ x := by linarith
    have xy : x ≤ y := by linarith
    refine ⟨M, x, y, ⟨lx, e.trans_le hy.2⟩, xy, e.ge, nn, ?_, bound⟩
    refine (mul_le_mul_of_nonneg_left (pay_step (l := l) he hb e) nn).trans ?_
    have atx : |g x - g l| ≤ M * pay l ε β x := bound _ ⟨lx, xy.trans hy.2⟩
    linarith [abs_sub_le (g y) (g x) (g l)]

end

structure Train (l r ε β : Hy ℝ) (d : ℕ) (f : Hy Script) : Prop where
  lr : Ev (0 ≤ l ∧ l + 1 ≤ r)
  small : Speck ε
  little : Speck β
  short : (r - l) * ε ≺ 1
  cell (x : Hy ℝ) : Ev (Fits l r x) → Cell (unit x) d f (envelope ε β x)

variable {l r ε β : Hy ℝ}

namespace Train
variable (s : Train l r ε β d f)
include s

omit [API] [Plus] in
lemma left : Ev (Fits l r l) := s.lr.mono fun h => ⟨le_rfl, h.2⟩

omit [API] [Plus] in
lemma cheap {t : Hy ℝ} (ht : Ev (l ≤ t ∧ t ≤ r)) :
    pay l ε β t ≺ 1 := by
  unfold pay
  have step : ε * (t - l + 1) ≺ 1 := by
    have g : t - l + 1 ≲ r - l := by aprice [ht, s.lr]
    ugrow [g, s.short]
  have tail : β * (2 - Real.exp (-t)) ≺ 1 := by aprice [ht, s.lr, s.little]
  ugrow [step, tail]

variable [RM.LocalPWAPI]

lemma travel {j : ℕ} (hj : j ≤ d)
    (base : ∀ x : Hy ℝ, Ev (Fits l r x) → Big (unit x) j (W f) c)
    {t : Hy ℝ} (ht : Ev (l ≤ t ∧ t ≤ r)) :
    Y j f t - Y j f l ≺₀ c ^ 2 := by
  have cont := (s.cell l s.left).cont j
  have g : Ev (∃ M x y, Fits l r x ∧ x ≤ y ∧ y ≤ x + 1 ∧
      0 ≤ M ∧ M * envelope ε β x ≤ 2 * |Y j f y - Y j f x| ∧
      |Y j f t - Y j f l| ≤ M * pay l ε β t) := by
    filter_upwards [s.lr, s.small.1, s.little.1, cont, ht] with _ lr he hb gc ht
    obtain ⟨M, x, y, p, q, r', n, e, b⟩ := max_inc lr.1 he hb lr.2 gc
    exact ⟨M, x, y, p, q, r', n, e, b _ ht⟩
  obtain ⟨M, g⟩ := ev_exists.mp g
  obtain ⟨x, g⟩ := ev_exists.mp g
  obtain ⟨y, g⟩ := ev_exists.mp g
  obtain ⟨fit, g⟩ := ev_and.mp g
  have step := s.cell x fit
  have inc := step.increment hj (base x fit) (x := x) (y := y)
    (g.mono fun g => ⟨le_rfl, g.1, g.2.1⟩)
  aprice [g, inc, step.small, s.cheap ht]

omit [Plus] in
lemma pulseY {t : Hy ℝ} (ht : Ev (l ≤ t ∧ t ≤ r)) :
    Y 0 f t ≲ (pulse t f) ^ 2 ∧ (pulse t f) ^ 2 ≲ Y 0 f t := by
  have fit : Ev (Fits l r (min t (r - 1))) := by aprice [ht, s.lr]
  exact (s.cell _ fit).pulse_cmp (show Ev (min t (r - 1) ≤ t ∧ t ≤ min t (r - 1) + 1) by
    aprice [ht])

omit [Plus] [RM.LocalPWAPI] in
lemma pay_W (ps : ∀ t : Hy ℝ, Ev (l ≤ t ∧ t ≤ r) → pulse t f ≲ c)
    {x : Hy ℝ} (fit : Ev (Fits l r x)) :
    Big (unit x) 0 (W f) c :=
  Cost.of_slice (s.cell x fit).cmW unit_short (.of_forall (le_add_of_nonneg_right zero_le_one))
    fun t ht => ps t ((fit.and ht).mono fun g => g.1.sub g.2)

lemma compare {x y : Hy ℝ} (hx : Ev (l ≤ x ∧ x ≤ r)) (hy : Ev (l ≤ y ∧ y ≤ r)) :
    pulse x f ≲ pulse y f := by
  have g : Ev (∃ t ∈ Icc l r, ∀ z ∈ Icc l r, 0 ≤ pulse z f ∧ pulse z f ≤ pulse t f) := by
    filter_upwards [(s.cell l s.left).cmW, hx] with _ sm hx
    obtain ⟨t, ht, high⟩ := isCompact_Icc.exists_isMaxOn
      (s := Icc l r) ⟨x, hx⟩ (continuous_slice sm.continuous).continuousOn
    exact ⟨t, ht, fun z hz => ⟨slice_nn, high hz⟩⟩
  obtain ⟨t, g⟩ := ev_exists.mp g
  obtain ⟨ht, high⟩ := ev_and.mp g
  have ps (z : Hy ℝ) (hz : Ev (l ≤ z ∧ z ≤ r)) : pulse z f ≲ pulse t f :=
    .of_le (.of_forall slice_nn) ((high.and hz).mono fun h => (h.1 z h.2).2)
  have p (z : Hy ℝ) := s.travel (Nat.zero_le d) (fun _ => s.pay_W ps) (t := z)
  exact (ps x hx).trans (by aprice [p t ht, p y hy, s.pulseY ht, s.pulseY hy])

lemma ride
    (base : ∀ x : Hy ℝ, Ev (Fits l r x) → Big (unit x) d (W f) c)
    (start : Tiny (unit l) d (W f) c)
    {x : Hy ℝ} (fit : Ev (Fits l r x)) :
    Tiny (unit x) d (W f) c := by
  apply (s.cell x fit).y_recover (base x fit)
  intro j hj t ht
  obtain ⟨u, hu, tiny⟩ := (s.cell l s.left).y_sample start hj
  have p (z : Hy ℝ) := s.travel hj (fun x h => (base x h).down hj) (t := z)
  have pt := p t ((fit.and ht).mono fun h => h.1.sub h.2)
  have pu := p u ((s.left.and hu).mono fun h => h.1.sub h.2)
  aprice [pt, pu, tiny]

end Train

lemma short [RM.Primitive] [RM.LocalPWAPI] [StillAPI]
    (hd : 1000 ≤ d) {t : Hy ℝ}
    (h : Boot d ε β t f)
    (hl : Ev (Fits 10 t l)) (hr : Ev (Fits 10 t r)) (lr : Ev (l ≤ r))
    (brief : (r - l) * ε ≺ 1) :
    pulse l f ≲ pulse r f ∧
      (core d l f ≺ ε → core d r f ≺ ε) := by
  have s : Train l (r + 1) ε β d f := by
    refine ⟨by aprice [hl, lr], h.small, h.little, by aprice [brief, h.small], ?_⟩
    intro x hx
    have fit : Ev (Fits 0 t x) := by aprice [hx, hl, hr]
    exact Cell.of_book unit_wide unit_short (by omega)
      (h.solo.mono fun h => h.toBook)
      (show Ev (1 ≤ x ∧ x + 1 ≤ t) by aprice [hx, hl, hr])
      (envSmall h.small h.little (by aprice [fit]))
      ((of_silk h.cm (h.sk fit)).down (Nat.le_succ _))
  refine ⟨s.compare (by aprice [lr]) (by aprice [lr]), ?_⟩
  intro start
  have cm := (s.cell l s.left).cmW
  have g := s.ride (c := ε)
    (fun _ hx => ⟨cm, h.cr (by aprice [hx, hl, hr])⟩)
    ⟨cm, show core d l f ≺₀ ε by aprice [start]⟩
    (x := r) (by aprice [lr])
  have : core d r f ≺₀ ε := g.small
  aprice [this, h.small]

end

/-! ## Initialization -/

abbrev cradle : Box := ⟨0, 400⟩

lemma low_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (ESU → E)} (hw : w.Short) (hu : Smooth u)
    (h : ∀ p : Hy ESU, Ev (p ∈ w.S) → ‖u p‖ ≺ 1) :
    Tiny w 0 u 1 := by
  suffices ∃ c : Hy ℝ, c ≺ 1 ∧ Cap w u c by
    obtain ⟨c, hc, cap⟩ := this
    unfold Box.Short at hw
    exact (cap.ltwo hu).save (by ugrow [hc, hw])
  by_cases ne : Ev (w.S.Nonempty)
  · have g : Ev (∃ p ∈ w.S, ∀ q ∈ w.S, ‖u q‖ ≤ ‖u p‖) := by
      filter_upwards [ne, hu] with _ ne hu
      have k : IsCompact w.S := isCompact_Icc.prod northCompact
      obtain ⟨p, hp, m⟩ := k.exists_isMaxOn ne hu.continuous.norm.continuousOn
      exact ⟨p, hp, fun _ hq => m hq⟩
    obtain ⟨p, g⟩ := ev_exists.mp g
    obtain ⟨hp, m⟩ := ev_and.mp g
    exact ⟨_, h p hp, _, Bound.rfl, m⟩
  · have e : Ev (¬ w.S.Nonempty) := ev_not.mpr ne
    exact ⟨0, by aprice [], 0, Bound.rfl, e.mono fun n p hp => (n ⟨p, hp⟩).elim⟩

variable [RM.Primitive]

lemma cheap_seed (hf : Bud f) (k : ℕ) :
    Tiny cradle k f 1 := by
  have sm : Smooth f := hf.seed.mono fun h => h.smooth
  have short : cradle.Short := by show 400 - 0 ≲ 1; ugrow []
  exact Cost.of_eds sm fun is hi => low_tiny short (sm.eds is) (hf.tiny k is hi)

variable [System] [API] [Adapter.SplitAPI]

lemma cheap_W (hf : Bud f) (k : ℕ) (hk : 6 ≤ k) :
    Tiny cradle k (W f) 1 := by
  have h := cheap_seed hf (k + 1)
  have wide : cradle.Wide := by show Ev ((0 : ℝ) + 1 / 4 ≤ 400); aprice []
  have short : cradle.Short := by show 400 - 0 ≲ 1; ugrow []
  exact (weyl_cost (Cost.self cradle _ h.sm) wide short hk h.small.bound).save h.small

lemma start (hf : Bud f) : pulse 10 f ≺ 1 := by
  have wide : cradle.Wide := by show Ev ((0 : ℝ) + 1 / 4 ≤ 400); aprice []
  have h : pulse 10 f ≺₀ 1 :=
    ((cheap_W hf 6 le_rfl).down (by decide)).page wide (t := 10)
      (.of_forall ⟨by norm_num, by norm_num⟩) |>.small
  aprice [h]

lemma copy_seed {s f : Script} {t} (hs : Seed s) (hf : Through s t f) :
    pulse 10 f = pulse 10 s ∧
    ∀ x, Fits 0 400 x → core d x f = core d x s ∧ silk d x f = silk d x s := by
  have raw := toRaw_congr hf.smooth hs.smooth (Adapter.slab_thick _) hf.agrees
  have we : EqOn (W f) (W s) (iSlab (Iic 400)) := fun _ hp => congrArg Raw.r (raw hp)
  constructor
  · change slice _ (W f) = slice _ (W s)
    rw [slice_sqrt (API.cm_W hf.smooth).continuous, slice_sqrt (API.cm_W hs.smooth).continuous]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [ae_patch] with q hq
    rw [we (x := (10, q)) ⟨show (10 : ℝ) ≤ 400 by norm_num, hq⟩]
  intro x fit
  have pe : EqOn (paper f) (paper s) (iSlab (Iic 400)) := by
    rw [paper_eq, paper_eq]
    exact graph_congr hf.smooth hs.smooth (Adapter.slab_thick _) hf.agrees
  have sub : iSlab (box x) ⊆ iSlab (Iic 400) := fun _ hp => ⟨(fit.sub hp.1).2, hp.2⟩
  exact ⟨dNorm_box_congr (we.mono sub), dNorm_box_congr (pe.mono sub)⟩

variable {ρ : Hy ℝ}

omit [System] [API] [Adapter.SplitAPI] in
lemma looser (hf : Bud f) (hr : Speck ρ) (k : ℕ) :
    ∃ β : Hy ℝ, Speck β ∧ Tiny cradle k f β := by
  have h := cheap_seed hf k
  refine ⟨ρ + Real.sqrt (cradle.fee k f), ?_, h.sm, ?_⟩
  · aprice [h.small, hr]
  · show _ ≺₀ _
    aprice [h.small, hr, cradle.nn k f]

omit [System] [API] [Adapter.SplitAPI] in
lemma seed_silk (hf : Bud f) (hr : Speck ρ) (d : ℕ) :
    ∃ β : Hy ℝ, Speck β ∧ ∀ x : Hy ℝ, Ev (Fits 0 400 x) → silk d x f ≺ β := by
  obtain ⟨β, hb, h⟩ := looser hf hr (d + 1 + 1)
  have g : Tiny cradle (d + 1) (paper f) β := by
    have gr := (h.down (Nat.le_succ _)).graph (h.clm av)
    exact gr.congr (.of_forall (paper_eq f).symm)
  refine ⟨β, hb, fun x fit => ?_⟩
  have : silk d x f ≺₀ β := (g.shrink (v := unit x) fit).small
  aprice [this, hb]

variable [Plus] [RM.LocalPWAPI] [StillAPI]

lemma seed_core (hf : Bud f) (d n : ℕ) (hr : Speck ρ) (tiny : pulse 10 f ≲ ρ ^ (n + 2))
    (x : Hy ℝ) (fit : Ev (Fits 10 400 x)) :
    core d x f ≺ ρ ^ n := by
  obtain ⟨β, hb, h⟩ := looser hf hr 12
  have incl {y : Hy ℝ} (hy : Ev (Fits 10 400 y)) : (unit y).Sub cradle :=
    hy.mono fun h => h.mono (by norm_num) le_rfl
  have s : Train 10 400 β β 12 f := by
    refine ⟨by aprice [], hb, hb, by aprice [hb], fun y hy => ?_⟩
    exact Cell.of_book unit_wide unit_short le_rfl
      (hf.seed.mono fun h => h.toBook)
      (show Ev (1 ≤ y ∧ y + 1 ≤ 400) by aprice [hy])
      (envSmall hb hb (by aprice [hy]))
      ((h.big.shrink (incl hy)).pay (by unfold envelope; aprice [hb]))
  have low := s.pay_W
    (fun _ ht => (s.compare ht (y := 10) (by aprice [])).trans tiny) fit
  have high := (cheap_W hf ((d + 6) * (n + 2)) (by nlinarith)).big.shrink (incl fit)
  obtain ⟨q, pos, pay, save⟩ : ∃ q : Hy ℝ, Ev (0 < q) ∧
      1 ≲ ρ ^ (n + 2) * q ^ ((d + 6) * (n + 2)) ∧ ρ ^ (n + 2) * q ^ d ≺ ρ ^ n := by
    obtain ⟨q, pos, big, e⟩ : ∃ q : Hy ℝ, Ev (0 < q) ∧ Ev (1 ≤ q) ∧ Ev (ρ * q ^ (d + 6) = 1) := by
      refine ⟨ρ ^ (-((d : ℝ) + 6)⁻¹), ?_⟩
      refine ⟨?_, ?_, ?_⟩ <;> aprice [hr]
    refine ⟨q, pos, Bound.of_ev_eq ?_, ?_⟩
    · filter_upwards [e] with _ e
      rw [pow_mul, ← mul_pow, e, one_pow]
    · aprice [hr, big, e]
  have g : core d x f ≲ ρ ^ (n + 2) * q ^ d :=
    ((high.pay pay).interp low unit_wide pos (by nlinarith)).ample
  aprice [g, save]

theorem rapid : Rapid where
  start := start
  first := by
    intro k d hd t r f sm hr h
    exact first hd sm hr h
  short := by
    intro d hd ε β t f h a b ha hb ab brief
    exact short hd h ha hb ab brief
  init := by
    intro s hs d n ρ hr tiny
    obtain ⟨β, hb, silk⟩ := seed_silk hs hr d
    refine ⟨β, hb, fun t f hf => ?_⟩
    have pair := hs.seed.and hf
    refine ⟨pair.mono fun h => (copy_seed (d := d) h.1 h.2).1, ?_, ?_⟩
    · intro x fit
      have e : Ev (core d x f = core d x s) := by
        filter_upwards [pair, fit] with _ h fit
        exact ((copy_seed h.1 h.2).2 _ (fit.mono (by norm_num) le_rfl)).1
      aprice [e, seed_core hs d n hr tiny x fit]
    · intro x fit
      have e : Ev (Optimal.silk d x f = Optimal.silk d x s) := by
        filter_upwards [pair, fit] with _ h fit
        exact ((copy_seed h.1 h.2).2 _ fit).2
      aprice [e, silk x fit]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Axis.rapid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Axis
