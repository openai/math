module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame

/-!
# Scores for interaction kernels

See ADS Xray. We connect the strand estimates to nets of rays:

* Palette and Tune: handling finite-mode interactions with continuous tests.
* Voice and Choir: strand and net playing at an event, with global ray
  extension (`rail`) prepared. Debit: estimates passing through net summation.
* Emission: volume, slice, point and force estimates.
* Off-band bounds, and completion of the one-ray estimate (except dispersion).
* Completion of the two-ray estimates, including dispersion: `Reprise`
  says the score on a pair of strands costs their path credits, and much
  less in absence of a near crossing. Sourced by `Both` and `Hush`
  (primitives in each variable, and a tail bound).
* Dispersion in the one-ray estimate, using localized mixed estimates.
* Assembles RayAPI.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix DecArith RealArith Ultra.Auction Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Null.Diag Front
open scoped Real RailPrices Years.TimePrice Prices

/-! ## Finite-dimensional algebra -/

section
variable {I X : Type} [TopologicalSpace X]

/-- Continuous in a fixed finite palette of modes. -/
structure Palette (f : X → Arr I) : Prop where
  cont : Continuous f
  few : ∃ s : Set I, s.Finite ∧ ∀ x, Function.support (f x) ⊆ s

namespace Palette

variable {f g : X → Arr I}

lemma fin (h : Palette f) (x) : FinSupp (f x) :=
  let ⟨_, hs, ht⟩ := h.few
  hs.subset (ht x)

lemma add (hf : Palette f) (hg : Palette g) : Palette (fun x => f x + g x) := by
  obtain ⟨_, hs, hs'⟩ := hf.few
  obtain ⟨_, ht, ht'⟩ := hg.few
  exact ⟨hf.cont.add hg.cont, _, hs.union ht, fun x =>
    (Function.support_add ..).trans (union_subset_union (hs' x) (ht' x))⟩

lemma comp {Y : Type} [TopologicalSpace Y] (h : Palette f) {g : Y → X} (hg : Continuous g) :
    Palette (fun y => f (g y)) :=
  let ⟨_, hs, ht⟩ := h.few
  ⟨h.cont.comp hg, _, hs, fun y => ht (g y)⟩

variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Arbitrary right inverse on the range. -/
lemma section_of (B : E →ₗ[ℂ] Arr I) :
    ∃ R : Arr I →ₗ[ℂ] E, ∀ z ∈ B.range, B (R z) = z := by
  obtain ⟨g, hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨R, rfl⟩ := g.exists_extend
  exact ⟨R, fun z hz => congrArg Subtype.val (LinearMap.congr_fun hg ⟨z, hz⟩)⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

lemma test (h : Palette f) (L : X → (Arr I →ₗ[ℂ] E))
    (hc : ∀ v, FinSupp v → Continuous (fun x => L x v)) :
    Continuous (fun x => L x (f x)) := by
  classical
  obtain ⟨_, hs, ht⟩ := h.few
  have eq x : f x = ∑ i ∈ hs.toFinset, f x i • unit i := by
    funext j
    simp [Finset.sum_apply, unit, Pi.single_apply]
    exact not_imp_comm.mp fun g => ht x g
  simp only [show ∀ x, L x (f x) = _ from fun x => congrArg (L x) (eq x), map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h.cont).smul (hc _ (.unit i))

lemma map (h : Palette f) (L : Arr I →ₗ[ℂ] E) : Continuous (fun x => L (f x)) :=
  h.test (fun _ => L) fun _ _ => continuous_const

lemma test_range {F : Type} [AddCommGroup F] [Module ℂ F] (h : Palette f)
    (L : X → (Arr I →ₗ[ℂ] E)) (B : F →ₗ[ℂ] Arr I) (hb : ∀ x, f x ∈ B.range)
    (hc : ∀ v, Continuous (fun x => L x (B v))) :
    Continuous (fun x => L x (f x)) := by
  obtain ⟨R, hR⟩ := section_of B
  exact (h.test (fun x => L x ∘ₗ B ∘ₗ R) (fun v _ => hc (R v))).congr
    fun x => congrArg (L x) (hR _ (hb x))

lemma of_range {J : Type} {B : MatOp J I} (hb : RectFin B) (hc : Continuous f)
    (h : ∀ x, ∃ y, B y = f x) : Palette f := by
  refine ⟨hc, _, hb.rows, fun x => ?_⟩
  obtain ⟨y, hy⟩ := h x
  rw [← hy]
  intro i hi
  obtain ⟨_, hj, _⟩ := exists_of_ap_ne hi
  exact ⟨_, hj⟩

end Palette

def synth [Period] (x : ESU) : CField I →ₗ[ℂ] Arr I := (LinearMap.proj x).comp toFn

lemma Palette.synth [Period] [BaseAPI] [Fintype I] {f : X → CField I} (h : Palette f)
    {y : X → ESU} (hy : Continuous y) :
    Continuous (fun x => toFn (f x) (y x)) :=
  h.test (fun x => RayPrice.synth (y x)) fun _ hv =>
    (cm_toFn_fin hv).continuous.comp hy

def rightPair [Swap I] (v : CField I) : CField I →ₗ[ℂ] ℂ where
  toFun z := cbra v z
  map_add' _ _ := pair_add_right _ _ _
  map_smul' _ _ := pair_smul_right _ _ _

end

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def currentMap (e : Event) (y : ESU) (a : S2) : RawField →ₗ[ℂ] ℂ where
  toFun := e.current .actual y a
  map_add' x z := by
    simp only [Event.current, map_add, Pi.add_apply, dotProduct_add, smul_add]
  map_smul' c x := by
    simp only [Event.current, map_smul, Pi.smul_apply, dotProduct_smul, RingHom.id_apply]
    exact smul_comm ..

/-- Exact ingredients for evaluating a strand interaction. -/
structure Tune (e : Event) (p : Rail) : Prop where
  one : 1 ≤ e.k
  eye : Optics e .actual
  place : Continuous p.y
  angle : Continuous p.a

namespace Tune

variable [CutAPI]
  {e f : Event} {p q : Rail} (he : Tune e p) (hf : Tune f q)
include he

lemma palette : Palette (sound e p) :=
  Palette.of_range (cut_laws he.one).finite
    (he.eye.response_cont.comp (he.place.prodMk he.angle))
    (fun _ => he.eye.response_range ..)

omit [CutAPI] in
lemma ribbon : Continuous (p.ribbon e) := he.eye.signed_cont.comp he.place

include hf in
lemma ring_cont : Continuous (Function.uncurry (ringK e p f q)) :=
  (he.palette.comp continuous_fst).test (fun z => leftPair (opK (sound f q z.2)))
    fun v _ => (hf.palette.comp continuous_snd).map (rightPair v ∘ₗ opK.run)

variable [ReflectionAPI]

omit [CutAPI] in
lemma faced : Continuous (fun t => (e.turn (p.y t), e.turnAngle (p.y t) (p.a t))) :=
  ((turn_cont e).comp he.place).prodMk ((turnAngle_cont e).comp (he.place.prodMk he.angle))

lemma modes {u : ESU → S2 → RawField} (hc : Continuous (Function.uncurry u))
    (hu : ∀ y a, ∃ v, cut e.k v = u y a) :
    Palette (fun t => u (e.turn (p.y t)) (e.turnAngle (p.y t) (p.a t))) :=
  Palette.of_range (cut_laws he.one).finite (hc.comp he.faced) (fun _ => hu ..)

lemma j : Palette (fun t =>
    RayBG.actual.j e.k (e.turn (p.y t)) (e.turnAngle (p.y t) (p.a t))) :=
  he.modes he.eye.j_cont he.eye.j_range

lemma spray_modes : Palette (fun t => spray e (p.y t) (p.a t)) := by
  apply he.j.add
  have echo := he.modes he.eye.echo_cont he.eye.echo_range
  exact Palette.of_range (vent_laws he.one).finite
    (echo.map ((vent e.k).run ∘ₗ opK.run)) (fun _ => ⟨_, rfl⟩)

lemma fog_cont [BaseAPI] : Continuous (Function.uncurry (fog e p)) :=
  (he.ribbon.comp continuous_fst).smul
    ((he.spray_modes.comp continuous_fst).synth continuous_snd)

lemma flash_cont (v : RawField) : Continuous (fun t => flash e p t v) :=
  he.ribbon.smul (he.spray_modes.map (leftPair (e.turnRaw v)))

lemma current_cut (v : RawField) :
    Continuous (fun t => e.current .actual (p.y t) (p.a t) (cut e.k v)) := by
  simp only [he.eye.current_test]
  exact he.ribbon.smul (he.j.map (leftPair (e.turnRaw v)))

include hf in
lemma chime_cont (hk : e.k = f.k) :
    Continuous (Function.uncurry (chime e p f q none)) :=
  (hf.palette.comp continuous_snd).test_range
    (fun z => currentMap e (p.y z.1) (p.a z.1)) (cut e.k).run
    (by rw [hk]; exact fun _ => hf.eye.response_range ..)
    (fun v => (he.current_cut v).comp continuous_fst)

end Tune

end

/-! ## Net algebra -/

abbrev Query := ESU → S2 → ℂ
abbrev Query₂ := ESU → S2 → Query

def traceOn (F : Query₂) (p q : Rail) (t s : ℝ) :=
  F (p.y t) (p.a t) (q.y s) (q.a s)

def score (F : Query₂) (w z : Strand) :=
  w.integral (fun y a => z.integral (F y a))

def total {I E : Type} [AddMonoid E] (l : List I) (f : I → E) :=
  (l.map f).sum

def total₂ (n m : Net) (f : Strand → Strand → ℂ) :=
  total n fun w => total m (f w)

lemma tally (n : Net) (F : Query) : n.integral F = total n fun w => w.integral F := by
  rw [Net.integral]; rfl

lemma tally_right (m : Net) (F : Query₂) (w : Strand) :
    w.integral (fun y a => m.integral (F y a)) = total m (score F w) := by
  simp only [tally, total]
  induction m with
  | nil =>
    simp [Strand.integral, ← Pi.zero_def]
  | cons z m ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    simp only [score, Strand.integral, mul_add, ← Pi.add_def, map_add]

lemma tally₂ (n m : Net) (F : Query₂) :
    n.integral (fun y a => m.integral (F y a)) = total₂ n m (score F) := by
  rw [tally]
  simp only [tally_right, total₂]

section

variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym] [CutAPI]
  {e f : Event}

def kc (e f : Event) : Query₂ :=
  fun y a z b => cbra (e.response .actual y a) (opK (f.response .actual z b))

lemma tallyB (hk : 1 ≤ f.k) (hf : Optics f .actual) (n m : Net) :
    crossB e n f m = total₂ n m (score (seedB e f)) := by
  rw [crossB, ask, ← tally₂]
  exact n.integral_congr fun y a =>
    emit_through hk hf m _ (currentMap e y a).isLinear

lemma tallyC (hk : 1 ≤ e.k) (hl : 1 ≤ f.k)
    (he : Optics e .actual) (hf : Optics f .actual) (n m : Net) :
    crossC e n f m = total₂ m n (score (kc f e)) := by
  rw [crossC, ← tally₂]
  apply (emit_through hl hf m _ (leftPair _).isLinear).trans
  exact m.integral_congr fun y a =>
    emit_through hk he n _ (rightPair _ ∘ₗ opK.run).isLinear

end

/-! ## Audible strands -/

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

/-- Agreement with a rail on the patch. -/
structure Pitch (e : Event) (w : Strand) (p : Rail) : Prop extends Tune e p where
  signal : Signal e w.weight
  follows {t} (ht : t ∈ (patch e).time) : w.path t = (p.x t, p.a t)

namespace Pitch

variable {e f : Event} {w z : Strand} {p q : Rail} (hw : Pitch e w p) (hz : Pitch f z q)
include hw

lemma tpath : Tpath w.weight := hw.signal.test.1

lemma integ {F : ℝ → ℂ} (h : Continuous F) :
    Integrable (fun t => w.weight t * F t) volume :=
  (hw.tpath.continuous.mul h).integrable_of_hasCompactSupport hw.tpath.supp.mul_right

lemma integral {G : Query} {F : ℝ → ℂ} (h : Continuous F)
    (he : ∀ t, G (p.y t) (p.a t) = F t) :
    w.integral G = ∫ t, w.weight t * F t := by
  rw [← hintegral_eq volume (hw.integ h)]
  unfold Strand.integral
  refine congrArg _ (funext fun t => ?_)
  by_cases ht : w.weight t = 0
  · simp [ht]
  rw [hw.follows (hw.signal.supp ht), ← he]
  rfl

include hz in
lemma tally_pair {G : Query₂} (hc : Continuous (Function.uncurry (traceOn G p q))) :
    score G w z = duet (traceOn G p q) w.weight z.weight :=
  hw.integral (duet_cont hc hz.tpath) fun _ =>
    hz.integral (hc.comp (continuous_const.prodMk continuous_id)) fun _ => rfl

end Pitch

def bell (w : Strand) (e : Event) (p : Rail) (v : RawField) :=
  ∫ t, w.weight t * flash e p t v

end

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]
  [CutAPI] [ReflectionAPI] {e : Event} {p : Rail} {w : Strand}

omit [RawKit] [TieSym] [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt]
  [CutAPI] [ReflectionAPI] in
lemma turn_sub (e : Event) (x y) : e.turnRaw (x - y) = e.turnRaw x - e.turnRaw y := by
  unfold Event.turnRaw
  split
  · rw [map_sub]
  · rfl

lemma Pitch.sub (h : Pitch e w p) (v u) :
    bell w e p (v - u) = bell w e p v - bell w e p u := by
  unfold bell
  rw [← integral_sub (h.integ (h.flash_cont v)) (h.integ (h.flash_cont u))]
  simp only [flash, turn_sub, cbra, pair_sub_right, smul_sub, mul_sub]

variable [MirrorOK]

lemma Pitch.split (h : Pitch e w p) (v) :
    ∑ j, bell w e p (cut (tray e.k j) v) = bell w e p v := by
  unfold bell
  rw [← integral_finsetSum _ (fun j _ => h.integ (h.flash_cont _))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [flash, ← Finset.mul_sum, ← Finset.smul_sum]
  simp_rw [fun j => turn_cut e (tray_size h.one j).1]
  rw [tray_cbra_right h.one (spray_support h.one h.eye _ _)]

end

open WGeo

def rail [StagePt] (e : Event) (w : Strand) : Rail :=
  let z := w.path e.center.1
  Rail.fromPoint bothMetric e.center.1 (z.1, z.2.val)

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

structure Voice (e : Hy Event) (w : Hy Strand) : Prop extends Route e (rail e w) where
  pitch : Ev (Pitch e w (rail e w))

structure Choir (e : Hy Event) (n : Hy Net) (A : Hy ℝ) : Prop extends Stand e where
  voice {w : Hy Strand} (hw : Ev (w ∈ n)) : Voice e w
  credit : n.credit e ≲[faint] A

variable {e : Hy Event}

lemma Voice.signal {w : Hy Strand} (h : Voice e w) :
    Ev (Signal e w.weight) := h.pitch.mono fun h => h.signal

lemma Voice.tune {w : Hy Strand} (h : Voice e w) :
    Ev (Tune e (rail e w)) := h.pitch.mono fun h => h.toTune

variable [Yard] [Soft.Geo.Match] [Ray.FlowTheory] [ReflectionAPI] [CutAPI] [BaseAPI]

lemma Stand.voice (he : Stand e) (h : Geometry)
    {w : Hy Strand} (hw : Ev (w.Good e (Ray.flow Yard.dome))) : Voice e w := by
  have hr : Riding (rail e w) :=
    ⟨h, h.good.mono fun hg => Rail.follows_fromPoint hg _ (sph.incl_ne_zero _)⟩
  have ht : Ev (Pitch e w (rail e w)) := by
    filter_upwards [he.one, he.eye, h.good, hr.follows, hw, he.radius_ok, both_eq]
      with i hk ho hg hr hw ha he
    rw [← he] at hw
    exact ⟨⟨hk, ho, hr.cont_y hg, hr.cont_a hg⟩, ⟨ha.2, hw.c1, hw.supp⟩, hw.ray _⟩
  exact ⟨⟨he, hr, ht.mono fun a => a.fog_cont⟩, ht⟩

lemma Stand.choir (he : Stand e) (h : Geometry)
    {n : Hy Net} {A : Hy ℝ} (hn : Paid e n A) :
    Choir e n A :=
  ⟨he, fun hw => he.voice h ((hn.good.and hw).mono fun g => g.1 _ g.2), hn.credit⟩

end

/-! ## Passing estimates through totals -/

section

variable {I E : Type}

lemma total_eq [AddCommMonoid E] (l : List I) (f : I → E) :
    total l f = ∑ i, f (l.get i) := by
  simpa only [total, List.ofFn_get, List.sum_ofFn, Function.comp_apply] using
    congrArg List.sum (List.map_ofFn (f := l.get) (g := f))

lemma total_filter [AddMonoid E] (l : List I) (p : I → Prop) [DecidablePred p] (f : I → E) :
    total l (fun i => if p i then f i else 0) = total (l.filter p) f := by
  unfold total
  induction l with
  | nil => simp
  | cons i l ih => by_cases p i <;> simp_all

lemma total₂_swap (n m : Net) (f : Strand → Strand → ℂ) :
    total₂ n m f = total₂ m n (fun z w => f w z) := by
  simp only [total₂, total_eq]
  rw [Finset.sum_comm]

variable [NormedAddCommGroup E]

/-- Paid at list slots. -/
def Debit (b : Budget) (l : Hy (List I)) (f : Hy (I → ℝ)) (A : Hy ℝ) :=
  total l (fun i => |f i|) ≲[b] A

namespace Debit
variable {b : Budget} {l : Hy (List I)} {f g : Hy (I → ℝ)} {A B : Hy ℝ}

lemma weaken (h : Debit b l f A) (hg : A ≲[b] B) : Debit b l f B :=
  Budget.Bound.trans h hg

lemma mul (h : Debit b l f A) (z : Hy ℝ) :
    Debit b l (fun i => f i * z) (A * z) := by
  simp only [Debit, total_eq, abs_mul, ← Finset.sum_mul] at *
  ugrow [h]

lemma add (hf : Debit b l f A) (hg : Debit b l g A) :
    Debit b l (fun i => |f i| + |g i|) A := by
  simp only [Debit, total_eq, abs_of_nonneg (add_nonneg (abs_nonneg (_ : ℝ)) (abs_nonneg _)),
    Finset.sum_add_distrib] at *
  ugrow [hf, hg]

variable [Nonempty I]

lemma pay (h : Debit b l f A) {F : Hy (I → E)}
    (check : ∀ i : Hy I, Ev (i ∈ l) → ‖F i‖ ≲[b] f i) :
    ‖total l F‖ ≲[b] A := by
  obtain ⟨C, hc, hp, hb⟩ := b.uniform (fun i => i ∈ l) (fun i => ‖F i‖) f check
  apply Budget.Bound.trans _ h
  refine ⟨C, hc, hp, ?_⟩
  filter_upwards [hb] with i hb
  rw [total_eq, total_eq, abs_norm, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)),
    Finset.mul_sum]
  exact norm_sum_le_of_le _ fun j _ => (le_abs_self _).trans (hb _ (l.get_mem j))

lemma mono (h : Debit b l f A) (check : ∀ i : Hy I, Ev (i ∈ l) → g i ≲[b] f i) :
    Debit b l g A := by
  unfold Debit
  ugrow [h.pay (F := fun i => |g i|) (fun i hi => by ugrow [check i hi])]

end Debit
end

namespace ScoreTools

scoped instance : Nonempty Strand := ⟨⟨Classical.ofNonempty, 0⟩⟩

@[scoped price_rule Strand.cost]
lemma cost_nonneg (w : Strand) (e : Event) : 0 ≤ w.cost e := T_nonneg ..

end ScoreTools

open scoped ScoreTools

lemma debit_credit {b : Budget} {n : Hy Net} {e : Hy Event} {A : Hy ℝ}
    (h : n.credit e ≲[b] A) : Debit b n (fun w => w.cost e) A := by
  simp only [Debit, abs_of_nonneg (ScoreTools.cost_nonneg _ _)]
  exact h

section

variable [Request] [Design] [Scene]

def rebate [Moment] := N ^ (-1000 * nullGain)

def thinPay [Moment] := N ^ (-cross₂ / 10^8)

lemma rebate_rates :
    (rebate ≐[coarse] 1) ∧ rebate ≺[faint] 1 ∧
      thinPay ≲[faint] rebate ^ 2 := by
  unfold thinPay rebate
  price [Prices.rates]

lemma hit_debit {n : Hy Net} {e : Hy Event} {A : Hy ℝ}
    (h : Spread e n A) (q : Hy (ℝ → S3)) (hq : Ev ((patch e).Speed q cross₂)) :
    open Classical in
    Debit faint n (fun w => if w.Hit e q then w.cost e else 0) (A * thinPay) := by
  classical
  simp only [Debit, apply_ite abs, abs_zero, total_filter]
  exact debit_credit (h q hq)

variable [Stage] [Kit] [RawKit] [TieSym] [Span]

namespace Choir
variable {E : Type} [NormedAddCommGroup E] {n : Hy Net} {e : Hy Event} {A : Hy ℝ}
  (h : Choir e n A)
include h

lemma debit : Debit faint n (fun w => w.cost e) A := debit_credit h.credit

lemma pay {F : Hy (Strand → E)} (B : Hy ℝ)
    (check : ∀ w : Hy Strand, Voice e w → ‖F w‖ ≲[faint] w.cost e * B) :
    ‖total n F‖ ≲[faint] A * B :=
  (h.debit.mul B).pay fun _ hw => check _ (h.voice hw)

lemma pay_less {F : Hy (Strand → E)} (hs : Spread e n A) (q : Hy (ℝ → S3))
    (hq : Ev ((patch e).Speed q cross₂)) (B : Hy ℝ)
    (check : ∀ w : Hy Strand, Voice e w → Payoff ‖F w‖ (w.cost e * B) (¬Ev (w.Hit e q))) :
    ‖total n F‖ ≲[faint] A * rebate * B := by
  apply ((Debit.add ((hit_debit hs q hq).weaken (by ugrow [rebate_rates]))
    (h.debit.mul rebate)).mul B).pay
  intro w hw
  by_cases hi : Ev (w.Hit e q)
  · classical
    price [show Ev ((if w.Hit e q then w.cost e else 0) = w.cost e) from hi.mono fun a => ite_eq_left a,
      (check w (h.voice hw)).cost]
  · have h := (check w (h.voice hw)).gain hi
    unfold rebate
    price [h]

end Choir

end

/-! ## Absolute testing at strands -/

def lag [Period] (e : Event) (s t : ℝ) := e.k⁻¹ + arc s t

namespace ScoreTools
attribute [scoped price_def] lag
attribute [scoped price_rule arc] arc_nonneg
end ScoreTools
open scoped ScoreTools

lemma patch_arc [Period] {e : Event} {t} (ht : t ∈ (patch e).time) :
    arc t e.center.1 ≤ e.tile.R ∧ arc e.center.1 t ≤ e.tile.R := by
  rw [arc_comm e.center.1, and_self]
  change |t - e.center.1| ≤ 0.001 * e.tile.R at ht
  exact (arc_le ..).trans (by darith [ht, abs_nonneg (t - e.center.1)])

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

lemma Stand.watch (he : Stand e) {t : Hy ℝ} (ht : Ev (t ∈ (patch e).time)) :
    Ev (t ∈ RayPrice.watch e) :=
  (he.radius_ok.and ht).mono fun h => in_watch h.1.2 h.2

lemma Stand.lag_bound (he : Stand e) (s t : Hy ℝ) :
    Ev (0 < lag e s t) ∧ 1 ≲ e.k * lag e s t := by price [he.rule]

lemma Stand.lag_center (he : Stand e) {t : Hy ℝ} (ht : Ev (t ∈ (patch e).time)) (s : Hy ℝ) :
    (lag e e.center.1 t ≲ e.tile.R) ∧
    lag e s e.center.1 ≲ lag e s t + e.tile.R := by
  price [he.rule, ht.mono fun a => patch_arc a,
    Ev.of_forall (arc_triangle s t e.center.1)]

namespace Voice

variable {w : Hy Strand} (h : Voice e w)
include h

lemma sup (t : Hy ℝ) : ‖w.weight t‖ ≲ w.cost e :=
  .of_le (.of_forall (norm_nonneg _)) (h.pitch.mono fun a => eval_le_T _ a.tpath t)

lemma test {s : Hy ℝ} {F : Hy (ℝ → ℂ)} {B : Hy ℝ}
    (check : ∀ t : Hy ℝ, Ev (t ∈ (patch e).time) → lag e s t * ‖F t‖ ≲[faint] B) :
    ‖∫ t, w.weight t * F t‖ ≲[faint] w.cost e * B := by
  apply (h.frequency.row e.center.1 s).norm_integral
  intro t v _ row
  by_cases hz : Ev (w.weight t = 0)
  · vgrow [hz]
  have ht := (h.signal.and (ev_not.mpr hz)).mono fun a => a.1.supp a.2
  have small := row ((h.watch ht).mono fun a => watch_len a)
  change v * (lag e s t)⁻¹ ≲[faint] 1 at small
  vgrow [small, check _ ht, h.sup t, h.lag_bound s t]

lemma simple {F : Hy (ℝ → ℂ)} {B : Hy ℝ}
    (check : ∀ t : Hy ℝ, Ev (t ∈ (patch e).time) → ‖F t‖ ≲[faint] B) :
    ‖∫ t, w.weight t * F t‖ ≲[faint] w.cost e * (e.tile.R * B) :=
  h.test (s := e.center.1) fun _ ht => by ugrow [h.lag_center ht 0, check _ ht]

end Voice

lemma Choir.emit_test [CutAPI] {n : Hy Net} {A : Hy ℝ} (h : Choir e n A)
    (L : Hy (RawField →ₗ[ℂ] ℂ)) (s : Hy ℝ) (B : Hy ℝ)
    (check : ∀ (p : Hy Rail) (t : Hy ℝ), Ev (t ∈ (patch e).time) →
      lag e s t * ‖L (sound e p t)‖ ≲[faint] B) :
    ‖L (emit e n)‖ ≲[faint] A * B := by
  have he := (h.one.and h.eye).mono fun g =>
    (emit_through g.1 g.2 n _ L.isLinear).trans (tally ..)
  apply Budget.Bound.trans (.of_ev_eq (he.mono fun a => congrArg norm a))
  apply h.pay
  intro w hw
  have hh := hw.pitch.mono fun g => g.integral
    (G := fun y a => L (e.response .actual y a)) (g.palette.map L) (fun _ => rfl)
  exact Budget.Bound.trans (.of_ev_eq (hh.mono fun a => congrArg norm a))
    (hw.test (check _))

end

/-! ## Emission

The envelope also gives point, slice and volume costs. On a slice we
get an L² cost for each point response with a time-decay factor;
transport it through the strands by duality.
-/

lemma lag_le [Request] [Design] [Moment] (e : Event) (x : ESU) (p : Rail) (t : ℝ) :
    lag e x.1 t ≤ sep e x (p.y t) :=
  add_le_add le_rfl (le_max_left ..)

def sliceMap [Period] (s : ℝ) (u : SField RawIx) : RawField →ₗ[ℂ] ℂ where
  toFun v := pair u (atTime v s)
  map_add' _ _ := by rw [map_add, Pi.add_apply, pair_add_right]
  map_smul' _ _ := by rw [map_smul, Pi.smul_apply, pair_smul_right]; rfl

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

lemma Stand.emits [CutAPI] (h : Stand e) (n : Hy Net) :
    Ev (Window e.k (emit e n)) := by
  filter_upwards [h.one, h.eye] with i hk ho
  obtain ⟨v, hv⟩ := emit_range hk ho n
  exact hv ▸ cut_window hk v

variable [BaseAPI]

lemma Stand.emit_lit [CutAPI] (h : Stand e) (n : Hy Net) :
    Ev (Lit (emit e n)) :=
  (h.emits n).mono fun a => ⟨a.fin.fits _, (cm_toFn_fin a.fin).continuous⟩

variable [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]

lemma Stand.sound_size (h : Stand e) (p : Hy Rail) (t : Hy ℝ) (x : Hy ESU) :
    sep e x (p.y t) ^ 3 * ‖toFn (sound e p t) x‖ ≲[faint] 1 := by
  unfold sound
  ugrow [h.response_iso 0 (p.y t) (p.a t) x]

lemma Stand.sound_slice [LocalGeoAPI] [TimeAPI] (h : Stand e)
    (p : Hy Rail) (s t : Hy ℝ) :
    wnorm 1 (atTime (sound e p t) s) ≲[faint] lag e s t ^ (-1.5 : ℝ) := by
  let g : Hy (S3 → Fiber) := fun q => toFn (sound e p t) (s, q)
  have hr : Ev (SRep (atTime (sound e p t) s) g) :=
    (h.sound_lit p t).mono fun a => a.slice s
  have hb :
      ‖∫ q, star (g q) ⬝ᵥ g q ∂area3‖ ≲[faint] (lag e s t ^ (-1.5 : ℝ)) ^ 2 := by
    apply (h.frequency.spatial s (p.y t)).norm_integral
    intro q v _ hv
    change v ≲[faint] sep e (s, q) (p.y t) ^ 3 at hv
    vgrow [hv, dot_cost (star (g q)) (g q), h.sound_size p t (s, q),
      h.lag_bound s t, Ev.of_forall (lag_le e (s, q) p t),
      Ev.of_forall (norm_star (g q))]
  vgrow [hb, h.lag_bound s t, hr.mono fun r => r.pair_eq r, hr.mono fun r => r.fits.pair_self]

namespace Choir

variable [CutAPI] {n : Hy Net} {A : Hy ℝ} (h : Choir e n A)
include h

lemma point (x : Hy ESU) : ‖toFn (emit e n) x‖ ≲[faint] A * e.k ^ 2 := by
  cases isEmpty_or_nonempty Ix.State
  · have : Ev (toFn (emit e n) x = (0 : Fiber)) := .of_forall (Subsingleton.elim ..)
    vgrow [this]
  let v : Hy Fiber := toFn (emit e n) x
  obtain ⟨i, hi⟩ : ∃ i : Hy RawIx, Ev (‖v‖ ≤ ‖v i‖) := by
    refine (ev_exists (P := fun i => ‖v‖ ≤ ‖v i‖)).mp ?_
    apply Ev.of_forall
    intro
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => hi _ (Finset.mem_univ _))⟩
  apply Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) hi)
  refine h.emit_test ((LinearMap.proj i).comp (synth x)) x.1 _ fun p t _ => ?_
  change _ * ‖toFn (sound e p t) x i‖ ≲[faint] _
  ugrow [h.sound_size p t x, h.lag_bound x.1 t, Ev.of_forall (lag_le e x p t),
    Ev.of_forall (norm_le_pi_norm (toFn (sound e p t) x) i)]

variable [TimeAPI] [LocalGeoAPI]

lemma slice (s : Hy ℝ) :
    wnorm 1 (atTime (emit e n) s) ≲[faint]
      A * √(e.k * e.tile.R / (e.tile.R + lag e s e.center.1)) := by
  let u : Hy (SField RawIx) := atTime (emit e n) s
  have hu := (h.emit_lit n).mono fun a => (a.slice s).fits
  have hb :
      ‖pair u u‖ ≲[faint]
        A * (wnorm 1 u * √(e.k * e.tile.R / (e.tile.R + lag e s e.center.1))) := by
    apply h.emit_test (sliceMap s u) s
    intro p t ht
    have hv := (h.sound_lit p t).mono fun a => (a.slice s).fits
    change _ * ‖pair _ _‖ ≲[faint] _
    vgrow [(hu.and hv).mono (fun g => g.1.self.pair_le_one g.2.self),
      h.sound_slice p s t, h.lag_bound s t, h.lag_bound s e.center.1,
      h.lag_center ht s, h.rule]
  vgrow [hu.mono (fun a => a.pair_self), hb]

lemma volume :
    wnorm 1 (emit e n) ≲[faint] A * √(e.k * e.tile.R) := by
  have ae : Ev (∀ᵐ s ∂timeVol, |s - Period.len / 2| ≤ Period.len / 2) := by
    apply Ev.of_forall
    intro
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      abs_le.mpr ⟨by rarith [hs.1], by rarith [hs.2]⟩
  have hb :
      ∫ s, wnorm 1 (atTime (emit e n) s) ^ 2 ∂timeVol ≲[faint] (A * √(e.k * e.tile.R)) ^ 2 := by
    apply (((h.frequency.row _ e.center.1).restrict _).and (Pass.ae ae)).integral
    rintro s v _ ⟨row, hs⟩
    have small := row hs
    change v * (lag e e.center.1 s)⁻¹ ≲[faint] 1 at small
    have eq : Ev (lag e e.center.1 s = lag e s e.center.1) := by
      apply Ev.of_forall
      intro
      rw [lag, lag, arc_comm]
    ugrow [small, eq, h.lag_bound s e.center.1, h.slice s, h.rule]
  ugrow [hb, (h.emit_lit n).mono fun a => wnorm_sq_eq_atTime_one a.fits]

theorem emits_cost : EmitCost e n A where
  volume := h.volume
  slice t := by ugrow [h.slice t, h.rule, h.lag_bound t e.center.1]
  point := h.point

end Choir

end

/-! ## Force -/

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

lemma Stand.win (h : Stand e) (hs : Spacious e) :
    bonus e ≲[faint] rebate := by
  unfold rebate bonus Spacious at *
  price [h.rule, hs, Prices.rates]

lemma Stand.payoff (h : Stand e) {x p : Hy ℝ} (hx : x ≲[faint] p * bonus e) :
    Payoff x p (Spacious e) where
  cost := by
    unfold bonus at hx
    ugrow [hx, h.rule]
  gain hs := by
    change _ ≲[faint] p * rebate
    ugrow [hx, h.win hs]

theorem Choir.force [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
    [CutAPI] [LocalGeoAPI] {n : Hy Net} {A : Hy ℝ} (h : Choir e n A) (hk : e.k ≺ overflow)
    {F : Hy RawField} (hF : GoodForce F) :
    Payoff ‖cbra (emit e n) F‖ (A * m) (Spacious e) := by
  apply h.payoff
  simp only [mul_assoc]
  refine h.emit_test (leftPair F) e.center.1 _ fun p t ht => ?_
  have hb : ‖(leftPair F) (sound e p t)‖ ≲[faint] m / pitch e :=
    h.force_point hk hF _ _
  unfold bonus
  ugrow [hb, h.lag_center ht 0, h.rule, h.pitch_fee]

end

/-! ## Off-band Hessian interactions -/

section

variable [Period]

/-- The emitted field and its conjugate precisely occupy the shell
(in the sense that they vanish off it). -/
def InShell (k : ℝ) (v : RawField) : Prop :=
  (∀ i, v i ≠ 0 → lam i.1 ∈ bandShell k) ∧
  (∀ i, cbar v i ≠ 0 → lam i.1 ∈ bandShell k)

namespace InShell
variable {k l : ℝ} {v u : RawField} (h : InShell k v)
include h

lemma insert (x) : cbra v (lamSlice (bandShell k) x) = cbra v x := by
  unfold cbra pair
  refine congrArg _ (funext fun i => ?_)
  by_cases hi : cbar v i = 0
  · simp [hi]
  rw [lamSlice_ap, ite_eq_left (h.2 i hi)]

lemma pair [KitPt] (hu : InShell l u) :
    cbra v (opK u) =
      cbra v ((lamSlice (bandShell k) ⊚ opK ⊚ lamSlice (bandShell l)) u) := by
  rw [lamSlice_mul_ap _ hu.1, h.insert]

lemma vent [KitPt] [CutAPI] (hk : 1 ≤ k) (x) :
    cbra v (opK ((1 - vent k) x)) =
      cbra v ((lamSlice (bandShell k) ⊚ opK ⊚ (1 - vent k)) x) := by
  rw [← h.insert]
  unfold lamSlice
  rw [MatOp.diag_mul_ap, MatOp.mul_sub, MatOp.mul_one]
  simp only [(vent_laws hk).finite.mul_ap, MatOp.sub_ap, MatOp.one_ap, map_sub]

end InShell

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] [CutAPI]

lemma Stand.sheet {e : Hy Event} (h : Stand e) (n : Hy Net) :
    Ev (InShell e.k (emit e n)) := by
  filter_upwards [h.one, h.eye] with i hk ho
  obtain ⟨u, hu⟩ := emit_range hk ho n
  unfold InShell
  rw [← hu, ← (cut_laws hk).bar_ap]
  exact ⟨fun _ => (cut_laws hk).shell_ap, fun _ => (cut_laws hk).shell_ap⟩

end

section
variable [Request] [Design] [Scene]

lemma cbra_pay {A B : Hy ℝ} {x y : Hy RawField} (hx : OBall faint 1 x A) (hy : OBall faint 1 y B) :
    ‖cbra (I := RawIx) x y‖ ≲[faint] A * B := by
  have h : Ev (‖cbra x y‖ ≤ wnorm 1 x * wnorm 1 y) :=
    (hx.fits.and hy.fits).mono fun h =>
      by
        rw [cbra, cbar]
        exact (cbarSigned.bar_ball (fun _ => rfl) h.1.self).pair_le_one h.2.self
  vgrow [h, hx.norm, hy.norm]

end

namespace Choir

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
  [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI]
  {e f : Hy Event} {n m' : Hy Net} {A B : Hy ℝ}
  (h : Choir e n A) (g : Choir f m' B)
include h

lemma l2 : OBall faint 1 (emit e n) (A * √(e.k * e.tile.R)) :=
  RBall.iff.mpr ⟨(h.emit_lit n).mono fun a => a.fits, h.volume⟩

variable [KitSym] [ThroughAPI]

include g in
lemma gap (hn : ¬Ev (Matched e f)) :
    Payoff ‖crossC e n f m'‖ (A * B) (LargeTile e ∨ LargeTile f) := by
  have hi : Ev (256 * f.k ≤ e.k ∨ 256 * e.k ≤ f.k) := by
    filter_upwards [ev_not.mpr hn, h.one, g.one] with i hn h g
    rcases not_and_or.mp hn with hx | hx
    · exact .inl (by rarith [g, hx])
    · exact .inr (by rarith [h, hx])
  have hb := ThroughAPI.actual.band_gap g.one h.one hi
  have hz : ‖crossC e n f m'‖ ≲[faint]
      B * √(f.k * f.tile.R) * (1 / (f.k * e.k) * (A * √(e.k * e.tile.R))) := by
    have he := ((g.sheet m').and (h.sheet n)).mono fun z => congrArg norm (z.1.pair z.2)
    exact Budget.Bound.trans (.of_ev_eq he) (cbra_pay g.l2
      ((hb.mono (Budget.base_le faint)).ap h.l2))
  refine ⟨by ugrow [hz, h.rule, g.rule], fun hl => ?_⟩
  unfold LargeTile at hl
  price [hz, h.rule, g.rule, hl, Prices.rates]

lemma off [SlotAPI] {x : Hy RunField} (hx : Modest x) :
    ‖cbra (emit e n) (opK ((1 - vent e.k) (injectPair x)))‖ ≲[faint] A * bonus e := by
  have hb : OBall faint (full (-1)) (injectPair x) 1 := by
    apply (hx.half .plain).wmono
    intro i
    exact .of_le (.of_forall (Wt.pos _ i).le) (.of_forall (lesser (by norm_num) i))
  have he := ((h.sheet n).and h.one).mono fun s =>
    congrArg norm (s.1.vent s.2 (injectPair x))
  refine Budget.Bound.trans (.of_ev_eq he) ((cbra_pay h.l2
    (((ThroughAPI.actual.vent_gap_l2 h.one).mono (Budget.base_le faint)).ap hb)).trans ?_)
  unfold bonus
  ugrow [h.rule]

end Choir

/-! ## One ray -/

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def note (e : Event) (w : Strand) (v : RawField) := bell w e (rail e w) v

def chorus (e : Event) (n : Net) (v : RawField) := total n (fun w => note e w v)

lemma cross_song [BaseAPI] [MirrorOK] [CutAPI] [ReflectionAPI]
    (hK : SymK) {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
    (n : Net) (hn : ∀ w ∈ n, Pitch e w (rail e w)) (v : RawField) :
    crossA e n v = (∑ j, chorus e n (cut (tray e.k j) v)) +
      cbra (emit e n) (opK ((1 - vent e.k) v)) := by
  simp only [crossA, probe_split hK hk ho, Net.integral_add]
  apply congrArg₂ (· + ·)
  · simp only [tally, chorus, note, total_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hn _ (n.get_mem i)
    rw [h.split]
    exact h.integral (h.flash_cont _) (fun _ => rfl)
  · exact (emit_through hk ho n _ (leftPair _).isLinear).symm

end

def piece [Period] [KitPt] (p : ℝ) (x : RunField) := cut p (injectPair x)

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

/-- A frequency in the tray of bands for testing the interaction. -/
structure Tone (e : Hy Event) (p : Hy ℝ) : Prop extends Stand e where
  unit : Ev (1 ≤ p)
  close : p ≐ e.k

lemma Stand.tone (h : Stand e) (j : Fin 81) : Tone e (tray e.k j) :=
  ⟨h, (h.tray_cost j).1, (h.tray_cost j).2⟩

namespace Tone

variable {p : Hy ℝ} (h : Tone e p)
include h

lemma poly_p : p ≐[coarse] 1 := by ugrow [h.close, h.poly]

lemma sel [BandsAPI] : Selector p (cut p) (cutSym p) := BandsAPI.cut h.unit

lemma slot [KitSym] [BandsAPI] [SlotAPI] {x : Hy RunField} (hx : Modest x) :
    SlotPrice p (piece p x) :=
  hx.price h.sel h.poly_p.1 .plain

end Tone

namespace Voice
variable {w : Hy Strand} (g : Voice e w)
  [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI] [Ray.FlowTheory] [Ray.GaugeTheory]
include g

lemma price_note {B : Hy ℝ} (hb : Ticket e w.weight B)
    {v : Hy RawField} (hv : Ev (Lit v)) :
    ‖note e w v‖ ≲[faint] B * edgeNorm v / e.k ^ (1.5 : ℝ) :=
  g.single g.signal hb hv

lemma note_cost {v : Hy RawField} (hv : Ev (Lit v)) {B : Hy ℝ}
    (hp : edgeNorm v ≲[faint] B * e.k ^ (1.5 : ℝ)) :
    ‖note e w v‖ ≲[faint] w.cost e * B := by
  ugrow [g.price_note (B := w.cost e) (.inl .rfl) hv, g.rule, hp]

/-- The edge payment can use a replacement field if accurate in a thin tube. -/
lemma note_local {v u : Hy RawField} (hv : Ev (Lit v)) (hu : Ev (Lit u))
    (huv : ∀ x : Hy ESU, ‖toFn v x‖ ≲[coarse] 1 ∧ ‖toFn u x‖ ≲[coarse] 1)
    {B : Hy ℝ} (hb : 1 ≲[coarse] B)
    (hp : edgeNorm u ≲[faint] B * e.k ^ (1.5 : ℝ))
    (eq : ∀ t : Hy ℝ, Ev (t ∈ (patch e).time) →
      let y : Hy ESU := (rail e w).y t
      Ev (active e y) → ∀ x : Hy ESU, CloseBy e y x → Ev (toFn v x = toFn u x)) :
    ‖note e w v‖ ≲[faint] w.cost e * B := by
  have diff : Ev (note e w (v - u) = note e w v - note e w u) :=
    g.pitch.mono fun a => a.sub ..
  have bd : ‖note e w (v - u)‖ ≲[faint] w.cost e * (e.tile.R * B) := by
    apply g.simple
    intro t ht
    have z : ‖flash e (rail e w) t (v - u)‖ ≺[coarse] 1 := by
      apply g.flash_tiny (g.watch ht) ((hv.and hu).mono fun h => h.1.sub h.2)
      intro ha x
      simp only [map_sub, Pi.sub_apply]
      refine ⟨by vgrow [huv x], fun h => ?_⟩
      vgrow [(eq t ht ha x h).mono fun a => sub_eq_zero.mpr a]
    ugrow [z, hb, widen]
  vgrow [g.note_cost hu hp, bd, g.rule, diff.mono fun a => sub_eq_iff_eq_add.mp a.symm]

lemma original [KitSym] [SlotAPI] [BandsAPI] {p : Hy ℝ} (h : Tone e p)
    {x : Hy RunField} (hx : Modest x) {B : Hy ℝ} (hb : Ticket e w.weight B) :
    ‖note e w (piece p x)‖ ≲[faint] B := by
  have hs := h.slot hx
  ugrow [g.price_note hb hs.lit, h.close, h.unit, h.rule, hs.edge]

end Voice

namespace Choir

variable {n : Hy Net} {A : Hy ℝ} (h : Choir e n A)
  [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI] [KitSym] [SlotAPI] [ThroughAPI] [KitBasic]
  {x : Hy RunField} (hx : Modest x)
include h hx

lemma via_chorus {D : Hy ℝ} (hd : A * bonus e ≲[faint] D)
    (check : ∀ p : Hy ℝ, Tone e p → ‖chorus e n (piece p x)‖ ≲[faint] D) :
    ‖crossA e n (injectPair x)‖ ≲[faint] D := by
  have hp : Ev (∀ w ∈ n, Pitch e w (rail e w)) := by
    apply ev_forall.mpr
    intro w
    exact ev_imp.mpr fun hw => (h.voice hw).pitch
  have eq := (((symK.and h.one).and h.eye).and hp).mono fun a =>
    cross_song a.1.1.1 a.1.1.2 a.1.2 n a.2 (injectPair x)
  have bd : ‖∑ j, chorus e n (cut (tray e.k j) (injectPair x))‖ ≲[faint] D :=
    Focus.sum_bound _ fun j => check _ (h.tone j)
  vgrow [bd, hd, eq, h.off hx]

variable [Ray.FlowTheory] [Ray.GaugeTheory] [BandsAPI]

theorem solo : ‖crossA e n (injectPair x)‖ ≲[faint] A :=
  h.via_chorus hx (by unfold bonus; ugrow [h.rule]) fun _ ht =>
    h.debit.pay fun _ hw => (h.voice hw).original ht hx (.inl .rfl)

omit h in
theorem smooth {w : Hy Strand} (g : Voice e w)
    (h : Choir e [w] (w.cost e)) (hs : Spacious e) (ha : Ev (Away e)) :
    ‖crossA e [w] (injectPair x)‖ ≲[faint] w.expense e * rebate := by
  have hb : Ticket e w.weight (w.expense e * rebate) := by
    apply Or.inr
    refine ⟨ha, ?_⟩
    change bonus e * w.expense e ≲[faint] _
    ugrow [h.win hs]
  refine h.via_chorus hx ?_ fun p ht => ?_
  · simp only [mul_comm _ (bonus _)]
    exact h.discount g.signal hb
  simp only [chorus, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact g.original ht hx hb

end Choir

end

/-! ## Incidence at pairs

For a spacious shell, the decay neighborhood `CloseBy` is so thin that
a fixed second strand poses only a small target to a spread-out net.
-/

section

variable [Request] [Design] [Scene]

lemma density :
    Ev (cross₂ ≤ 1 ∧ 1 ≤ N ∧ 0 < N ^ (-cross₂) ∧ N ^ (-cross₂) ≤ 1) ∧
      N ^ (-cross₂) ≺[faint] 1 := by
  price [Prices.rates]

lemma more_space {e : Hy Event} (h : LargeTile e) : Spacious e := by
  unfold Spacious LargeTile at *
  price [h, Prices.rates]

def radiusHit [Moment] (e : Event) := e.tile.R * N ^ (-cross₂)

def SpeedOK (e : Hy Event) (q : Hy (ℝ → S3)) := Ev ((patch e).Speed q cross₂)

variable [Stage] [Kit] [RawKit] [TieSym] [Span] {e f : Hy Event}

namespace Stand
variable (h : Stand e)
include h

lemma place : Ev (Leak.width e.center ≤ 4 * e.tile.R) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact hs.mono fun a => a.place

lemma resonant (hs : Spacious e) {x y : Hy ESU} (hc : CloseBy e x y) :
    cdist x y ≺ radiusHit e := by
  unfold Spacious CloseBy radiusHit at *
  price [hc, hs, h.pitch_fee, h.rule, Prices.rates]

lemma speed_const (b : Hy S3) : SpeedOK e (fun _ => b) := by
  unfold SpeedOK
  filter_upwards [h.rule, density.1] with i a d
  intro t _ s _
  rw [sub_self, rad_zero]
  have hp : 0 < (patch e).R := a.2.1
  have hd := d.2.2.1
  split <;> positivity

variable [Leak.Rays.Stripe]

lemma speed_fair {q : Hy (ℝ → S3)} (hq : Ev (Fair q)) {t : Hy ℝ}
    (ht : Ev (t ∈ (patch e).time)) (hd : Ev (dist (q t) e.center.2 ≤ 2 * e.tile.R)) :
    SpeedOK e q := by
  unfold SpeedOK
  filter_upwards [hq, h.rule, h.place, ht, hd, density.1] with i hq a hp ht hd d
  exact hq.speed (S := patch e) (a := t) (δ := cross₂) a.2.1 hp ht hd d.2.1 d.1

lemma speed_match {q : Hy (ℝ → S3)} (hq : Ev (Fair q)) :
    ∃ r : Hy (ℝ → S3), SpeedOK e r ∧
      ∀ t : Hy ℝ, Ev (t ∈ (patch e).time) → Ev (dist (q t) e.center.2 ≤ 2 * e.tile.R) →
        Ev (r t = q t) := by
  by_cases h' : SpeedOK e q
  · exact ⟨_, h', fun _ _ _ => .of_forall rfl⟩
  · exact ⟨_, h.speed_const e.center.2,
      fun _ ht hd => (h' (h.speed_fair hq ht hd)).elim⟩

end Stand

lemma Voice.hit {w : Hy Strand} (h : Voice e w) {t : Hy ℝ} {q : Hy (ℝ → S3)}
    (ht : Ev (t ∈ (patch e).time))
    (hc : Ev (dist ((rail e w).x t) e.center.2 ≤ 0.001 * e.tile.R))
    (hd : Ev (dist ((rail e w).x t) (q t) ≤ radiusHit e)) :
    Ev (w.Hit e q) := by
  filter_upwards [h.pitch, ht, hc, hd] with i g ht hc hd
  exact ⟨t, ht, by rw [g.follows ht]; exact ⟨hc, hd⟩⟩

def Contact (e f : Hy Event) (w z : Hy Strand) :=
  ∃ t s : Hy ℝ, Ev (t ∈ (patch e).time) ∧ Ev (s ∈ (patch f).time) ∧
    Ev (active e ((rail e w).y t)) ∧ CloseBy e ((rail e w).y t) ((rail f z).y s)

omit [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma rail_max [Period] (p q : Rail) (t s) :
    cdist (p.y t) (q.y s) = max (arc t s) (dist (p.x t) (q.x s)) := rfl

lemma catches [Ray.FlowTheory] [Leak.Rays.Stripe] (h : Stand e) (hs : Spacious e)
    {z : Hy Strand} (hz : Voice f z) :
    ∃ q : Hy (ℝ → S3), SpeedOK e q ∧
      ∀ w : Hy Strand, Voice e w → Contact e f w z → Ev (w.Hit e q) := by
  let u : Hy ℝ := delay e.center.1 f.center.1
  let r : Hy (ℝ → S3) := fun t => (rail f z).x (t + u)
  have fair : Ev (Fair r) := (hz.retime e.center.1 f.center.1).fair
  obtain ⟨q, hq, eq⟩ := h.speed_match fair
  refine ⟨q, hq, ?_⟩
  rintro w hw ⟨t, s, ht, hv, ha, hc⟩
  have close : dist ((rail e w).x t) (r t) ≺ radiusHit e := by
    have dt := ((on_watch' (h.watch ht)).and (on_watch' (hz.watch hv))).mono fun g =>
      delay_dist g.1 g.2
    have hc' := h.resonant hs hc
    simp only [rail_max] at hc'
    unfold r
    price [hc', dt, hz.x_lip s (t + u),
      Ev.of_forall (dist_triangle ((rail e w).x t) ((rail f z).x s) (r t)),
      Ev.of_forall (dist_comm s (t + u))]
  have hd : Ev (dist ((rail e w).x t) (r t) ≤ radiusHit e) := by
    unfold radiusHit at *
    price [close, density, h.rule]

  have narrow : Ev (dist ((rail e w).x t) e.center.2 ≤ 0.001 * e.tile.R) := by
    filter_upwards [ha, h.radius_ok] with i a rp
    exact (le_max_right ..).trans (a.le.trans (by darith [rp.1]))
  have he := eq t ht (by
    filter_upwards [hd, narrow, h.radius_ok, density.1] with i hd hn rp d
    apply (dist_triangle_left (r t) e.center.2 ((rail e w).x t)).trans
    unfold radiusHit at hd
    darith [hn, hd, mul_le_mul_of_nonneg_left d.2.2.2 rp.1.le, rp.1])
  exact hw.hit ht narrow ((he.and hd).mono fun g => g.1.symm ▸ g.2)
end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

def Reprise (e f : Hy Event) (G : Hy (Strand → Strand → ℂ)) :=
  ∀ w z : Hy Strand, Voice e w → Voice f z →
    Payoff ‖G w z‖ (w.cost e * z.cost f)
      (¬(Contact e f w z ∧ Contact f e z w))

namespace Reprise
variable {e f : Hy Event} {G : Hy (Strand → Strand → ℂ)} (r : Reprise e f G)
include r

lemma swap : Reprise f e (fun z w => G w z) := by
  intro z w hz hw
  simpa only [mul_comm, and_comm] using r w z hw hz

variable {n n' : Hy Net} {A B : Hy ℝ}
  (h : Choir e n A) (g : Choir f n' B)
include h g

lemma cost : ‖total₂ n n' G‖ ≲[faint] A * B := by
  refine h.pay B fun w hw => ?_
  refine (g.pay (w.cost e) fun z hz => ?_).trans (by ugrow [])
  ugrow [(r w z hw hz).cost]

variable [Ray.FlowTheory] [Leak.Rays.Stripe]

lemma less (hs : Spacious f) (hd : Spread f n' B) :
    ‖total₂ n n' G‖ ≲[faint] A * B * rebate := by
  simp only [mul_assoc]
  refine h.pay _ fun w hw => ?_
  obtain ⟨q, hq, cap⟩ := catches g.toStand hs hw
  refine (g.pay_less hd q hq (w.cost e) fun z hz => ?_).trans (by ugrow [])
  have pay := r.swap z w hz hw
  exact ⟨pay.cost, fun hn => pay.gain (fun hc => hn (cap _ hz hc.1))⟩

lemma estimate :
    Payoff ‖total₂ n n' G‖ (A * B)
      ((Spacious e ∧ Spread e n A) ∨ (Spacious f ∧ Spread f n' B)) where
  cost := r.cost h g
  gain := by
    rintro (a | a)
    · refine Budget.Bound.trans (.of_ev_eq
        (.of_forall (congrArg norm (total₂_swap n n' G)))) ?_
      exact (r.swap.less g h a.1 a.2).trans (by unfold rebate; ugrow [])
    · exact r.less h g a.1 a.2

end Reprise

/-- Events with comparable frequencies and radii. -/
structure Chord (e f : Hy Event) : Prop where
  matched : Ev (Matched e f)
  radius : e.tile.R ≐ f.tile.R

namespace Chord
variable {e f : Hy Event} (h : Chord e f)
include h

omit [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma swap : Chord f e :=
  ⟨h.matched.mono fun g => ⟨g.2, g.1⟩, h.radius.symm⟩

lemma concert {p q : Hy Rail} (he : Route e p) (hf : Route f q) : Concert e p f q :=
  ⟨he, hf, h.matched, h.radius⟩

lemma large (he : Stand e) (hf : Stand f) (hl : LargeTile e ∨ LargeTile f) :
    Spacious e := by
  have hm := h.matched
  apply more_space
  unfold Matched LargeTile at *
  ugrow [he.rule, hf.rule, hl, hm, h.radius]

lemma reprise [GeoMetric] (F : Hy Query₂)
    (ok : ∀ (p q : Hy Rail), Concert e p f q →
      let G : Hy (ℝ → ℝ → ℂ) := traceOn F p q
      Ev (Continuous (Function.uncurry G)) ∧ Both e f G ∧ Hush e p f q G) :
    Reprise e f (score F) := by
  intro w z hw hz
  have con := h.concert hw.toRoute hz.toRoute
  let G : Hy (ℝ → ℝ → ℂ) := traceOn F (rail e w) (rail f z)
  obtain ⟨hc, hb, hush⟩ := ok _ _ con
  have eq : Ev (score F w z = duet G w.weight z.weight) := by
    filter_upwards [hw.pitch, hz.pitch, hc] with i h k c using h.tally_pair k c
  constructor
  · exact Budget.Bound.trans (.of_ev_eq (eq.mono fun a => congrArg norm a))
      (hb.pair hc hw.toStand hz.toStand hw.signal hz.signal)
  intro no
  have quiet (t s : Hy ℝ) (ht : Ev (t ∈ (patch e).time)) (hs : Ev (s ∈ (patch f).time)) :
      ‖G t s‖ ≲[faint] rebate := by
    have small : ‖G t s‖ ≺[coarse] 1 := by
      intro big
      obtain ⟨ha, near⟩ := hush t s (hw.watch ht) (hz.watch hs) big
      exact no ⟨⟨t, s, ht, hs, ha.left, near⟩, ⟨s, t, hs, ht, ha.right, con.swap.close near⟩⟩
    ugrow [small, rebate_rates, widen]
  have l : ‖duet G w.weight z.weight‖ ≲[faint]
      w.cost e * (e.tile.R * (z.cost f * (f.tile.R * rebate))) :=
    hw.simple fun t ht => hz.simple fun s hs => quiet t s ht hs
  change _ ≲[faint] _ * rebate
  vgrow [hw.rule, hz.rule, eq, l]

variable [Ray.FlowTheory] [Leak.Rays.Stripe]

lemma estimate {F : Hy (Strand → Strand → ℂ)} (ok : Reprise e f F)
    {n n' : Hy Net} {A B : Hy ℝ} (he : Choir e n A) (hf : Choir f n' B) :
    Payoff ‖total₂ n n' F‖ (A * B)
      ((LargeTile e ∨ LargeTile f) ∧ (Spread e n A ∨ Spread f n' B)) where
  cost := ok.cost he hf
  gain h' := (ok.estimate he hf).gain (h'.2.imp
    (And.intro (h.large he.toStand hf.toStand h'.1))
    (And.intro (h.swap.large hf.toStand he.toStand (or_comm.mp h'.1))))

end Chord

lemma chord {e f : Hy Event} (he : Stand e) (hf : Stand f) (hn : Ev (Neighbors e f))
    (hm : Ev (Matched e f)) : Chord e f := by
  have r := hn.mono fun h => h.1
  unfold NearRadius at r
  exact ⟨hm, by ugrow [r, he.rule, hf.rule]⟩

variable [Ray.FlowTheory] {e f : Hy Event}

lemma Route.tune {p : Hy Rail} (h : Route e p) : Ev (Tune e p) := by
  filter_upwards [h.one, h.eye, h.cont] with i hk ho hc using ⟨hk, ho, hc.1, hc.2⟩

namespace Choir
variable [Ray.GaugeTheory] [Glaze.GlazeAPI] [Sparse] [ReflectionAPI] [CovarianceAPI]
  [RayCurrentAPI] [StageCost] [MirrorOK] [CutAPI] [Leak.Rays.Stripe]
  {n n' : Hy Net} {A B : Hy ℝ} (he : Choir e n A) (hf : Choir f n' B)
include he hf

theorem pairB [GeoMetric] (hm : Ev (MaskB e f)) :
    Payoff ‖crossB e n f n'‖ (A * B)
      ((LargeTile e ∨ LargeTile f) ∧ (Spread e n A ∨ Spread f n' B)) := by
  have h := chord he.toStand hf.toStand (hm.mono fun h => h.1) (by
    filter_upwards [hm, hf.one] with i hm hk
    unfold Matched
    rw [hm.2]
    constructor <;> rarith [hk])
  have ok : Reprise e f (score (seedB e f)) := by
    have ho : Ev (Glaze.testable f.k none) := .of_forall (by intro; simp [Glaze.testable])
    refine h.reprise _ fun p q c => ⟨?_, c.both_chime ho, c.hush_chime ho⟩
    filter_upwards [c.left.tune, c.right.tune, hm] with i hu hv hm using hu.chime_cont hv hm.2
  have b := h.estimate ok he hf
  have eq := (hf.one.and hf.eye).mono fun a => tallyB (e := e) a.1 a.2 n n'
  exact ⟨by vgrow [eq, b.cost], fun hl => by vgrow [eq, b.gain hl]⟩

theorem pairC [KitSym] [LocalGeoAPI] [ThroughAPI] [KitBasic] [BaseAPI] [TimeAPI]
    (hm : Ev (MaskC e f)) :
    Payoff ‖crossC e n f n'‖ (A * B)
      ((LargeTile e ∨ LargeTile f) ∧ (Spread e n A ∨ Spread f n' B)) := by
  by_cases sep : Ev (Matched e f)
  swap
  · have pay := he.gap hf sep
    exact ⟨pay.cost, fun hl => pay.gain hl.1⟩
  have h := (chord he.toStand hf.toStand (hm.mono fun h => h.1) sep).swap
  have ok : Reprise f e (score (kc f e)) := by
    refine h.reprise _ fun p q c => ⟨?_, c.both_ring, c.hush_ring⟩
    exact (c.left.tune.and c.right.tune).mono fun g => g.1.ring_cont g.2
  have b := h.estimate ok hf he
  have eq := (((he.one.and hf.one).and he.eye).and hf.eye).mono fun a =>
    tallyC a.1.1.1 a.1.1.2 a.1.2 a.2 n n'
  exact ⟨by vgrow [eq, b.cost],
    fun hl => by vgrow [eq, b.gain ⟨or_comm.mp hl.1, or_comm.mp hl.2⟩]⟩

end Choir
end

/-!
# The one-ray dispersion test

Using localized mixed estimates (`Vigil`) to get the savings in the
one-ray estimate. If the player has a dispersed wave, we get a saving
on each testing strand. If instead it is the testing strands that
spread out, we average over them against tube incidences.

Also assembles RayAPI.
-/

/-! ## Tube geometry -/

def liftAt [Period] (x y : ESU) : ESU := (x.1 + delay x.1 y.1, x.2)

lemma lift_dist [Period] (x y : ESU) :
    dist (liftAt x y) y = cdist y x := by
  have he : cdist y x = cdist x y := by
    rw [cdist, cdist, arc_comm, dist_comm]
  rw [he, Prod.dist_eq, Real.dist_eq]
  simp only [liftAt, delay]
  rw [show x.1 + _ - y.1 = fold (x.1 - y.1) by rarith]
  rfl

lemma lifted [Period] (v : RawField) (x y : ESU) :
    toFn v (liftAt x y) = toFn v x := by
  have per : Function.Periodic (fun s => toFn v (s, x.2)) Period.len :=
    fun s => toFn_per v (s, x.2)
  obtain ⟨n, hn⟩ := delay_eq x.1 y.1
  unfold liftAt
  rw [hn]
  exact per.zsmul n x.1

section

variable [Request] [Design] [Scene]

def tube [Moment] (e : Event) (p : Rail) : Set ESU :=
  {z ∈ (patch e).patch | dist z.2 (p.x z.1) ≤ radiusHit e / 2}

variable [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

namespace Stand
variable (h : Stand e)
include h

lemma hit_size :
    Ev (0 < radiusHit e) ∧ radiusHit e ≺ e.tile.R := by
  unfold radiusHit
  price [density, h.rule]

lemma actual {y : Hy ESU} (ht : Ev (y.1 ∈ (patch e).time))
    (ha : Ev (RayPrice.active e y)) :
    Ev (dist y e.center < 0.00001 * e.tile.R) := by
  filter_upwards [ht, ha, h.radius_ok] with i ht ha r
  change |_ - e.center.1| ≤ 0.001 * e.tile.R at ht
  have hlen : 2 ≤ Period.len := by
    unfold Period.len
    rarith [Period.valid, Real.two_le_pi, Real.pi_pos * Period.valid]
  have hd : |y.1 - e.center.1| < Period.len / 2 := ht.trans_lt <|
    (mul_le_mul_of_nonneg_left r.2 (by norm_num)).trans_lt <|
      lt_of_lt_of_le (by norm_num) (div_le_div_of_nonneg_right hlen (by norm_num))
  rw [Prod.dist_eq, Real.dist_eq, ← fold_self hd]
  exact ha

lemma lift_mem [Ray.FlowTheory] (hs : Spacious e) {p : Hy Rail} (hp : Riding p)
    {t : Hy ℝ} (ht : Ev (t ∈ (patch e).time)) (ha : Ev (RayPrice.active e (p.y t)))
    {x : Hy ESU} (hc : CloseBy e (p.y t) x) :
    Ev (liftAt x (p.y t) ∈ tube e p) := by
  let z : Hy ESU := liftAt x (p.y t)
  have hd : dist z (p.y t) ≺ radiusHit e := by
    have eq : Ev (dist z (p.y t) = cdist (p.y t) x) := .of_forall (lift_dist ..)
    ugrow [eq, h.resonant hs hc]
  have h1 : Ev (dist z (p.y t) ≤ 0.0001 * e.tile.R) := by
    price [hd, h.hit_size, h.radius_ok]
  have h2 : Ev (dist z.2 (p.x z.1) ≤ radiusHit e / 2) := by
    have eq : Ev (dist z (p.y t) = max (dist z.1 t) (dist z.2 (p.x t))) := .of_forall rfl
    price [eq, hd, hp.x_lip z.1 t, h.hit_size,
      Ev.of_forall (dist_triangle_right z.2 (p.x z.1) (p.x t))]
  change Ev (z ∈ tube e p)
  filter_upwards [h1, h.actual (y := p.y t) ht ha, h2] with i d a b
  refine ⟨?_, b⟩
  change dist z e.center ≤ 0.0003 * e.tile.R
  exact (dist_triangle _ (p.y t) _).trans (by darith [d, a, dist_nonneg (x := z) (y := p.y t)])

lemma on_tube {p : Hy Rail} {z : Hy ESU} (hz : Ev (z ∈ tube e p)) :
    Ev (z.1 ∈ (patch e).time ∧ dist (p.x z.1) e.center.2 ≤ 0.001 * e.tile.R ∧
      dist (p.x z.1) e.center.2 ≤ 2 * e.tile.R) := by
  have hr : Ev (radiusHit e ≤ 0.001 * e.tile.R) := by price [h.hit_size, h.radius_ok]
  filter_upwards [hz, hr, h.radius_ok] with i hz hr r
  have d : dist z e.center ≤ 0.0003 * e.tile.R := hz.1
  rw [Prod.dist_eq, Real.dist_eq, max_le_iff] at d
  have n : dist (p.x z.1) e.center.2 ≤ 0.001 * e.tile.R :=
    (dist_triangle_left _ _ z.2).trans (by darith [hz.2, d.2, hr, r.1])
  refine ⟨?_, n, by darith [n, r.1]⟩
  change |z.1 - e.center.1| ≤ 0.001 * e.tile.R
  exact d.1.trans (mul_le_mul_of_nonneg_right (by norm_num) r.1.le)

lemma tube_speed [Leak.Rays.Stripe] {p : Hy Rail} (hp : Ev (Fair p.x)) :
    ∃ q : Hy (ℝ → S3), SpeedOK e q ∧ Ev ((patch e).inTube cross₂ (tube e p) q) := by
  obtain ⟨q, hq, g⟩ := h.speed_match hp
  refine ⟨_, hq, ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_⟩
  have b := h.on_tube hz
  filter_upwards [g z.1 b.left b.right.right, hz] with i eq hz
  rw [eq]
  exact hz.2

end Stand

def fleet [StagePt] [Moment] (e : Event) (w : Strand) := tube e (rail e w)

lemma Voice.hit_of_meets {w : Hy Strand} (h : Voice e w)
    {q : Hy (ℝ → S3)} (hm : Ev ((patch e).meets cross₂ (fleet e w) q)) :
    Ev (w.Hit e q) := by
  obtain ⟨z, hz⟩ := ev_exists.mp hm
  have b := h.on_tube hz.left
  apply h.hit b.left b.right.left
  filter_upwards [hz, h.hit_size.1] with i hz pos
  refine (dist_triangle_left _ _ z.2).trans ?_
  have d : dist z.2 (q z.1) ≤ radiusHit e / 8 := hz.2
  rarith [d, hz.1.2, pos]

end

/-! ## Trace speeds -/

lemma rail_pos [Ray.FlowTheory]
    {p R tc : ℝ} (hp : 0 < p) (hr : 0 < R) {r : Rake} (h : r.Structured p R tc)
    {g : Ray.Metric} (hg : Ray.Good g)
    (eq : ∀ t₀ t s j, Ray.flow g s t₀ t (r.pos t₀ s j, r.freq t₀ s j) =
      (r.pos t s j, r.freq t s j)) (s : Sense) (j : Fin r.n) :
    ∃ l : Rail, l.Follows g ∧ l.x = fun t => r.pos t s j := by
  let z : Ray.Point := (r.pos tc .pos j, r.freq tc .pos j)
  refine ⟨.fromPoint g tc z, Rail.follows_fromPoint hg tc ?_, ?_⟩
  · have bd := h.freq_band tc (by rw [sub_self, abs_zero]; positivity) .pos j
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) bd.1)
  funext t
  dsimp only [Rail.fromPoint, z]
  rw [eq]
  cases s
  · rfl
  · exact (h.pos_neg t .pos j).symm

namespace Tone

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
  {e : Hy Event} {p : Hy ℝ} (h : Tone e p) (hs : Spacious e)
include h hs

lemma scale : RakeScale p e.tile.R := by
  refine ⟨?_, h.radius_ok.left, h.radius_ok.right, ?_, h.poly_p.1⟩
  · price [h.unit]
  · unfold Spacious at hs
    price [hs, Prices.rates, h.close]

lemma wide :
    1 ≺[faint] p ∧ p⁻¹ ≲[faint] thinPay ^ 2 := by
  unfold Spacious thinPay at *
  price [h.rule, hs, h.close, Prices.rates]

variable [Ray.FlowTheory] [Leak.Rays.Stripe] [RakeData] [Yard]
  [Soft.Geo.Match] [RakeDynamics] [RakeBasic]

lemma speed (hg : Geometry) {q : Hy (ℝ → S3)}
    (hq : Ev ((patch e).traces p q)) : SpeedOK e q := by
  rcases ev_or.mp hq with hc | hr
  · obtain ⟨x, hx⟩ := ev_exists.mp hc
    unfold SpeedOK
    filter_upwards [hx, h.speed_const x] with i hx hc
    rw [hx]
    exact hc
  have ex : Ev (∃ r : Rail, r.Follows bothMetric ∧ r.x = q ∧
      ∃ t ∈ (patch e).time, dist (q t) e.center.2 ≤ 2 * e.tile.R) := by
    let hrake := h.scale hs
    filter_upwards [hr, RakeDynamics.rays hrake e.center.1, both_eq,
      RakeBasic.structured hrake e.center.1, hrake.p_pos, hrake.R_pos, hg.good]
      with i hr hray eq ht hp hR good
    rw [← eq] at hray
    obtain ⟨l, ⟨t, ht', hd⟩, he⟩ := hr
    obtain ⟨r, hf, hh⟩ := rail_pos hp hR ht good hray l.2.1 l.1
    rw [he]
    exact ⟨r, hf, hh, t, ht', hd.trans (mul_le_mul_of_nonneg_right (by norm_num) hR.le)⟩
  have : Nonempty Rail := ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
  obtain ⟨r, hr⟩ := ev_exists.mp ex
  obtain ⟨t, ht⟩ := ev_exists.mp hr.right.right
  refine h.speed_fair ?_ ht.left ht.right
  have a : Riding r := ⟨hg, hr.left⟩
  exact (a.fair.and hr.right.left).mono fun g => g.2 ▸ g.1

end Tone

/-! ## The incidence payment

Vigil charges square costs to incidences with a trace.
Applied to the family of strand tubes.
-/

section

variable [Request] [Design] [Moment] [StagePt]

abbrev Coin := Set ESU → ℝ

lemma fleet_patch (e : Event) (w : Strand) : fleet e w ⊆ (patch e).patch :=
  fun _ h => h.1

open Classical in
def levy (e : Event) (q : ℝ → S3) (w : Strand) :=
  if (patch e).meets cross₂ (fleet e w) q then w.cost e else 0

lemma tally_charge [RakePt] {e : Event} {n : Net} {coin : Coin} {p C E : ℝ}
    (h : (patch e).charges p cross₂ coin C)
    (he : ∀ q, (patch e).traces p q → total n (levy e q) ≤ E) :
    total n (fun w => |w.cost e * coin (fleet e w)|) ^ 2 ≤
      n.credit e * (C * (E + n.credit e / p ^ 2)) := by
  have hc (j) := ScoreTools.cost_nonneg (n.get j) e
  have hh := h _ Finset.univ (fun j => fleet e (n.get j))
    (fun j => (n.get j).cost e) E (fun _ _ => fleet_patch ..) (fun j _ => hc j) (by
      intro q hq
      simpa only [LocalScale.toll, Finset.sum_filter, total_eq, levy] using he q hq)
  have cr : n.credit e = ∑ j, (n.get j).cost e := total_eq n _
  rw [total_eq, cr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg (fun j _ => hc j)))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hc j)
    (fun j _ => mul_nonneg (hc j) (sq_nonneg _))
    (fun j _ => by rw [sq_abs]; rarith)

end

section

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

lemma Choir.levy_cost {e : Hy Event} {n : Hy Net} {A : Hy ℝ}
    (h : Choir e n A) (sp : Spread e n A) (q : Hy (ℝ → S3)) (hq : SpeedOK e q) :
    total n (levy e q) ≲[faint] A * thinPay := by
  classical
  have hh := hit_debit sp q hq
  have b : ‖total n (levy e q)‖ ≲[faint] A * thinPay := by
    apply hh.pay
    intro w hw
    by_cases hm : Ev ((patch e).meets cross₂ (fleet e w) q)
    · have hw' := (h.voice hw).hit_of_meets hm
      have eq : Ev (levy e q w = if w.Hit e q then w.cost e else 0) := by
        filter_upwards [hm, hw'] with i hm hi
        rw [levy, ite_eq_left hm, ite_eq_left hi]
      ugrow [eq]
    have eq : Ev (levy e q w = 0) := (ev_not.mpr hm).mono fun m => ite_eq_right m
    ugrow [eq]
  ugrow [b]

variable [Pace] [RakeData]

/-- Coins for the session. -/
structure Seat (i : HPane) (e : Hy Event) (p : Hy ℝ) (x : Hy RunField)
    (coin : Hy Coin) : Prop extends Tone e p where
  space : Spacious e
  modest : Modest x
  vigil : Vigil i (patch e) p cross₂ x coin

namespace Seat

variable {i : HPane} {e : Hy Event} {p : Hy ℝ} {x : Hy RunField} {coin : Hy Coin}
  (h : Seat i e p x coin) {n : Hy Net} {A : Hy ℝ}
include h

variable [Ray.FlowTheory] [Leak.Rays.Stripe]

lemma spread [Yard] [RakeBasic] [RakeDynamics] [Soft.Geo.Match]
    (hg : Geometry) (hn : Choir e n A) (sp : Spread e n A) :
    Debit faint n (fun w => w.cost e * coin (fleet e w)) (A * rebate) := by
  obtain ⟨C, _, hc, prices⟩ := h.vigil.charges
  obtain ⟨B, hb, _, hp⟩ := faint.uniform ((patch e).traces p)
    (fun q => total n (levy e q)) (fun _ => A * thinPay)
    (fun q hq => hn.levy_cost sp q (h.speed h.space hg hq))
  have hh := (prices.and hp).mono fun g => tally_charge g.1
    (fun q hq => (le_abs_self _).trans (g.2 q hq))
  unfold Debit
  ugrow [hh, h.wide h.space, rebate_rates, hn.credit, hc, hb]

lemma lively (hd : Dispersed i (wavePart x)) (hl : Moot (ellPart x)) (hn : Choir e n A) :
    Debit faint n (fun w => w.cost e * coin (fleet e w)) (A * rebate) := by
  refine (hn.debit.mul rebate).mono fun w hw => ?_
  obtain ⟨q, hq, hi⟩ := h.tube_speed (hn.voice hw).fair
  have discount : coin (fleet e w) ≲[faint] thinPay :=
    h.vigil.dispersed hd hl _ (.of_forall (fun g => g.1)) q hi hq
  ugrow [discount, rebate_rates]

variable [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI]
  [Ray.GaugeTheory] [KitSym] [SlotAPI] [BandsAPI]

omit [Leak.Rays.Stripe] in
lemma discount (hn : Choir e n A)
    (hb : Debit faint n (fun w => w.cost e * coin (fleet e w)) (A * rebate)) :
    ‖chorus e n (piece p x)‖ ≲[faint] A * rebate := by
  apply hb.pay
  intro w hw
  let G : Hy (Set ESU) := fleet e w
  have hG : Ev (G ⊆ (patch e).patch) := .of_forall (fun g => g.1)
  obtain ⟨v, eq, hv⟩ := h.vigil.extend h.sel .plain G hG
  have hx := h.slot h.modest
  have high := h.vigil.upper G hG
  have low := h.vigil.lower.mono fun b => b G
  have g := hn.voice hw
  refine g.note_local hx.lit hv.lit (fun z => ?_) ?_ ?_ ?_
  · ugrow [hx.point z, hv.point z, h.poly_p, high, widen]
  · change _ ≲[coarse] coin G
    price [low, h.unit, h.poly_p]
  · change _ ≲[faint] coin G * _
    ugrow [hv.edge, h.close, h.unit, h.one]
  · intro t ht _ ha z hc
    filter_upwards [eq, h.lift_mem h.space g.toRiding ht ha hc] with j eq hm
    exact ((lifted _ _ _).symm.trans (eq hm)).trans (lifted ..)

end Seat

end

/-! ## The dispersion estimate -/

section

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
  {e : Hy Event} {p : Hy ℝ} {n : Hy Net} {A : Hy ℝ} {x : Hy RunField}

section
variable [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI]
  [Ray.GaugeTheory] [KitSym] [SlotAPI] [BandsAPI] [Ray.FlowTheory]

lemma Tone.soft (h : Tone e p) (hl : LargeTile e) (hx : Modest x)
    (soft : Confined lam (N ^ (2 * zed)) x) (hn : Choir e n A) :
    ‖chorus e n (piece p x)‖ ≲[faint] A * rebate := by
  have wide := h.wide (more_space hl)
  have lo : N ^ (2 * zed) ≲[faint] p ^ (0.5 : ℝ) := by
    unfold LargeTile at hl
    price [hl, h.rule, h.close, h.unit, Prices.rates]
  have m : EllPrice p (p ^ (-0.5 : ℝ)) (piece p x) :=
    hx.price_soft h.sel h.poly_p.1 wide.1 lo soft .plain
  refine hn.pay _ fun w hw => hw.note_cost m.lit ?_
  ugrow [m.edge, wide, h.unit, h.close, h.one, rebate_rates]

end

variable [Pace] [RakeData] [Mosaic] [GoodSpan] [SiteAPI] [VigilAPI]
  {i : HPane} (he : Diag.Ready i e) (hx : Modest x)
include he hx

lemma Tone.seat (h : Tone e p) (hs : Spacious e) (hb : BaseRadius i e) :
    ∃ coin, Seat i e p x coin := by
  have ok : Session i (patch e) p := by
    refine ⟨he.visit, hb, ?_, by price [h.close, he.gap, Prices.rates]⟩
    unfold Spacious at hs
    change Ev (_ ≤ p * e.tile.R)
    price [hs, h.close, h.rule, h.unit, Prices.rates]
  obtain ⟨coin, c⟩ := hx.vigil ok _ (.inr rfl)
  exact ⟨_, h, hs, hx, c⟩

variable [BaseAPI] [MirrorOK] [ReflectionAPI] [Glaze.GlazeAPI] [Sparse]
  [CutAPI] [LocalGeoAPI] [TimeAPI]
  [Ray.GaugeTheory] [KitSym] [SlotAPI] [BandsAPI]
  [Ray.FlowTheory] [Leak.Rays.Stripe] [Yard]
  [Soft.Geo.Match] [RakeDynamics] [RakeBasic] [ThroughAPI] [KitBasic]

theorem Choir.probe (hn : Choir e n A) (hg : Geometry) :
    Payoff ‖crossA e n (injectPair x)‖ A
      ((BaseRadius i e ∧ Spacious e ∧ Spread e n A) ∨ (LargeTile e ∧ Lively i x)) := by
  refine ⟨hn.solo hx, fun imp => ?_⟩
  have hs : Spacious e := imp.elim (fun h => h.2.1) (fun h => more_space h.1)
  have hb : BaseRadius i e :=
    imp.elim And.left (fun h => base_radius he.toPlaying h.1)
  change _ ≲[faint] A * rebate
  refine hn.via_chorus hx (by ugrow [hn.win hs]) fun p hp => ?_
  obtain ⟨_, h⟩ := hp.seat he hx hs hb
  rcases imp with spread | ⟨hl, live⟩
  · exact h.discount hn (h.spread hg hn spread.2.2)
  rcases live.either with soft | hard
  · exact hp.soft hl hx soft hn
  refine h.discount hn (h.lively hard.1 ?_ hn)
  exact RBall.zero.congr (hard.2.mono fun h => h.symm)

end

/-! ## Assembly -/

variable [Request] [Design] [Scene] [Yard]

lemma paid_one {e : Hy Event} {w : Hy Strand}
    (hw : Ev (w.Good e (Ray.flow Yard.dome))) : Paid e [w] (w.cost e) where
  good := hw.mono fun h _ a => (List.mem_singleton.mp a).symm ▸ h
  credit := .of_ev_eq (.of_forall (by intro; simp [Net.credit]))

variable [Stage] [Kit] [RawKit] [TieSym] [Pace] [Mosaic] [SiteAPI]
  [OpticsAPI] [CutAPI] [Timing] [Soft.Geo.Match]
  [Ray.FlowTheory] [ReflectionAPI] [BaseAPI]

lemma choir [Span] [GoodSpan] (hg : Geometry) {i : HPane} {e : Hy Event}
    (he : Diag.Ready i e) {n : Hy Net} {A : Hy ℝ} (hn : Paid e n A) :
    Choir e n A :=
  (stand (ready_event he)).choir hg hn

variable [Ray.ShortTheory] [YardOK] [Leak.Rays.RayShape] [StageCost]
  [StageDuo] [KitSym] [TieSymOK] [YardOptics] [Leak.Rays.Stripe]
  [RakeData] [MirrorOK] [Glaze.GlazeAPI] [Sparse] [LocalGeoAPI] [TimeAPI]
  [Ray.GaugeTheory] [SlotAPI] [BandsAPI] [VigilAPI] [RakeDynamics]
  [RakeBasic] [ThroughAPI] [KitBasic] [CovarianceAPI] [RayCurrentAPI]

theorem rayAPI : RayAPI :=
  have g := geometry YardOptics.circ.close
  { base_radius h := base_radius h
    emission he _ _ h := (choir g he h).emits_cost
    force he _ _ h _ hf := (choir g he h).force (headroom he) hf
    solo he _ _ h _ _ hx := (choir g he h).solo hx.modest
    probe he _ _ h _ hx := (choir g he h).probe he hx.modest g
    smooth he hs ha _ hw _ hx := by
      have h := choir g he (paid_one hw)
      exact h.smooth hx.modest (h.voice (.of_forall (List.mem_singleton_self _))) hs ha
    pairB he hf hm _ _ _ _ h k := (choir g he h).pairB (choir g hf k) hm
    pairC he hf hm _ _ _ _ h k := (choir g he h).pairC (choir g hf k) hm }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.RayPrice.rayAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice
