module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet.ScaleGrid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI

/-!
# Mixdown, [V] J2

Finite-difference forcing for the trial metrics of a pair interaction.
Core estimate: `Show.Album.error`, from the local symbolic calculation,
the reader estimates and the elliptic cancellation in the mixed slot.

Then arguments for high-but-finite regularity, uniform up to and including
the source, and extensions to the whole lab cylinder. Finally we send
the power in our FD step `k^(-n)` to infinity by saturation. Result:
`Show.release`. Leaves the exact assembly of the play grid and waveform
properties for later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance

open scoped Accelerate FastAdditive

open Beat Tail Aug

open ER Veil
open Source (Config)

open Set Filter Topology

variable {c : Config}

/-! ## Reading the ER input trial -/

namespace Head
variable (m : Head) (d : ℝ) {y : Pt}

lemma apply₂ {ι κ E : Type} [AddCommGroup E] [Module ℝ E]
    (t : Trial (ι → κ → E)) (i j) :
    m.read d (fun k => t k i j) = m.read d t i j := by
  rw [m.apply, m.apply]

lemma partials {ι : Type} [Fintype ι] (w : List (Fin 4)) {t : Trial (Pt → ι → ℝ)}
    (ht : ∀ k, CAt w.length (t k) y) (i) :
    m.read d (fun k => pds w (t k) y i) = pds w (m.read d t) y i :=
  (m.rel (u := t) (v := fun k => pds w (t k) y i) d (fun u v => CAt w.length u y ∧ v = pds w u y i)
    (fun h g => ⟨h.1.sub g.1, by rw [h.2, g.2]; exact congrFun (pds_sub w h.1 g.1).symm i⟩)
    (fun h c => ⟨h.1.const_smul c, by rw [h.2, pds_const_real_smul]; rfl⟩)
    (fun k => ⟨ht k, rfl⟩)).2

lemma input {G F : Trial TenF} {A : Trial AuxF} {L : Trial ScalF}
    (hg : ∀ k, CAt 2 (G k) y) (ha : ∀ k, CAt 1 (A k) y) :
    m.read d (fun k => (Frozen.mk (A k) (L k) (F k)).input (G k)) y =
      (Frozen.mk (m.read d A) (m.read d L) (m.read d F)).input (m.read d G) y := by
  funext i
  rw [← m.apply₂]
  match i with
  | .g i => exact m.apply₂ d G y i
  | .p j i => exact m.partials d [j] (fun k => (hg k).lower (by simp)) i
  | .q j l i => exact m.partials d [j, l] hg i
  | .data (.a i) => exact m.apply₂ d A y i
  | .data (.da j i) => exact m.partials d [j] ha i
  | .data .lam => exact (m.apply d L y).symm
  | .data (.f i) => exact m.apply₂ d F y i

end Head

lemma input_error {K : Scale} {x : ℋ Pt} {s : ℋ ℝ}
    {a : ℋ AuxF} {f : ℋ TenF} (ha : Slow K x s a) (hf : Slow K x s f)
    (g : ℋ TenF) :
    Slow K x s ((Frozen.mk a 0 f).input g - variations g) := by
  have hs : Slow K x s ((Frozen.mk a 0 f).input 0) :=
    Frozen.input_sym .zero (Frozen.data_sym (ha.lower le_top) .zero hf)
  exact hs.congr (Ev.all (EventuallyEq.of_eq (by
    rw [variations, Frozen.input_split, add_sub_cancel_left])))

/-! ## The two stages for constraint feedback -/

open Key (side both)

def Trial.act {E F : Type} (t : Trial E) (f df : E → F) : Trial F
  | .take i j => f (t (.take i j))
  | .dot i a => df (t (.dot i a))

namespace Show
variable (p : Show c)

abbrev constraintTrial (t : Trial TenF) :=
  t.act p.law.C (p.law.linC p.g)

abbrev forceTrial (t : Trial TenF) :=
  t.act p.law.F (p.law.linF p.g)

abbrev stopHere := Trial.const (p.law.ic (p.law.C p.g))

abbrev continueWith (t : Trial TenF) : Trial TenF :=
  p.law.ic ∘ p.constraintTrial t

def aux (t : Trial TenF) : Trial AuxF :=
  Trial.const p.law.base.a + (p.law.ia ∘ t)

def src (t stop : Trial TenF) : Trial TenF :=
  Trial.const p.law.base.f + (p.law.cap ∘ t) - stop

/-- Trial of local inputs, freezing the constraint feedback as a parameter.

* With `stopHere` (hold at the central feedback), we can evaluate C:
  this does not need the force-source slot.
* With `continueWith t` the source slot is correct too, and we can
  evaluate F.
* At a trial with center p.g, stage center takes the full
  background value in both cases.
* Scale offset response vanishes by setup, so the `lam` trial is constant. -/
def stage (t stop : Trial TenF) : Trial (Pt → P) :=
  fun k => (Frozen.mk (p.aux t k) (Trial.const (p.law.pre p.g).lam k) (p.src t stop k)).input (t k)

lemma stage_read {t : Trial TenF} {y}
    (ht : ∀ k, CAt 2 (t k) y)
    (ha : ∀ k, CAt 1 (p.aux t k) y)
    (stop d) (m : Head) :
    m.read d (p.stage t stop) y =
      (Frozen.mk (m.read d (p.law.ia ∘ t)) 0
        (m.read d (p.law.cap ∘ t) - m.read d stop)).input (m.read d t) y := by
  unfold stage
  rw [m.input d ht ha]
  simp only [aux, src, Head.sub, Head.add, Head.const, zero_add]

lemma var_lam (u : TenF) : (p.law.varPre p.g u).lam = 0 :=
  funext fun _ => mul_zero _

lemma stage_dot (t stop : Trial TenF) (i a) :
    p.stage t stop (.dot i a) =
      {(p.law.varPre p.g (t (.dot i a))) with
        f := p.law.cap (t (.dot i a)) - stop (.dot i a)}.input (t (.dot i a)) := by
  change (Frozen.mk (0 + _) 0 ((0 + _) - _)).input _ = _
  rw [zero_add, zero_add, ← p.var_lam (t (.dot i a))]
  rfl

lemma dot_C (t stop : Trial TenF) (i a) {y} (h : (p.bed y).Good) :
    p.constraintTrial t (.dot i a) y =
      fderiv ℝ Inp.localC (p.bed y) (p.stage t stop (.dot i a) y) := by
  rw [p.stage_dot, Inp.fderiv_localC h.1]
  -- Like Law.varC_freeze: constraint variation ignores the force slots.
  have set_f (t dt : Frozen) (g h f df : TenF) :
      {t with f}.varC g {dt with f := df} h = t.varC g dt h := rfl
  exact (congrFun (set_f (p.law.pre p.g) (p.law.varPre p.g (t (.dot i a))) p.g
    (t (.dot i a)) (p.law.freeze p.g).f _) y).symm

lemma dot_F (t : Trial TenF) (i a) {y} (h : (p.bed y).Good) :
    p.forceTrial t (.dot i a) y =
      fderiv ℝ Inp.localF (p.bed y) (p.stage t (p.continueWith t) (.dot i a) y) := by
  rw [p.stage_dot, Inp.fderiv_localF h]
  rfl

end Show

/-! ## Frequency of forecasts -/

lemma Vibes.cast {K : Scale} {y : ℋ Pt} {f : Bool → ScalF} {b : ℝ}
    {v : ℋ (Key → TenF)} (hv : Vibes K y f b v)
    (hf : ∀ i, Slow K y 1 (f i)) :
    Vibes K y f (2+b) (fun e => variations (v e)) :=
  ⟨fun i => ((hv.side i).cast (hf i)).mono (by dominance),
    (hv.both.cast (hf _) (hf _)).mono (by dominance)⟩

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma periodic_forecast {v : Key → Pt → E} {u : Pt → E} {L : ℝ}
    (hv : ∀ e, Cyl.Periodic (v e) L) (hu : Cyl.Periodic u L)
    (g : E → F) (e) :
    Cyl.Periodic (forecast g u v e) L := by
  intro z
  cases e <;> simp only [forecast, hu z, hv _ z]

lemma Vibes.forecast [FiniteDimensional ℝ E] {K : Scale} {y : ℋ Pt} {f : Bool → ScalF} {b : ℝ}
    {v : ℋ (Key → Pt → E)} (hv : Vibes K y f b v)
    {u : ℋ (Pt → E)} (hu : Slow K y 1 u) {a} (cv : Cv (u y) a)
    {g : E → F} (hg : CAt ⊤ g a) :
    Vibes K y f (max b (2*b)) (forecast g u v) := by
  have h₁ : CAt ⊤ (fderiv ℝ g) a := hg.fderiv_c (by simp)
  have d₁ := hu.drift.post_smooth_cv cv h₁
  have d₂ := hu.drift.post_smooth_cv cv (h₁.fderiv_c (by simp))
  have le : K.g.Dom (1 * K.val ^ b) (K.val ^ max b (2*b)) := by
    dominance only [le_max_left b (2*b)]
  refine ⟨fun i => ((hv.side i).map d₁).mono le,
    (((hv.side false).bilinear (hv.side true) d₂).mono ?_).add ((hv.both.map d₁).mono le)⟩
  dominance only [le_max_right b (2*b)]

end

namespace Show
open scoped Price Sat.Tactic
variable (p : Show c)

/-- The FD metric table (except center). Used unchanged for the
ultra-small grid after the saturation step. -/
def band (u : ℋ FourVoices) : ℋ (Key → TenF) := fun
  | side i a => fun z => p.line i z a
  | both a b => fun z => u z a b

abbrev cast (u : ℋ FourVoices) : ℋ (Key → Pt → P) :=
  fun e => variations (p.band u e)

def notesC (u : ℋ FourVoices) : ℋ (Key → VecF) :=
  forecast Inp.localC p.bed (p.cast u)

def notesF (u : ℋ FourVoices) : ℋ (Key → TenF) :=
  forecast Inp.localF p.bed (p.cast u)

variable {p} {u : ℋ FourVoices} {a : ℝ} {x : Pt} {y : ℋ Pt}

lemma Album.per_band (l : p.Album u) :
    Ev (∀ e, Cyl.Periodic (p.band u e) p.L) := by
  apply eventually_all.mpr
  rintro (⟨i, a⟩|⟨a, b⟩)
  · exact (p.line_per i).mono fun g z => congrFun (g z) _
  · exact l.per.mono fun g z => congrFun (congrFun (g z) _) _

lemma Album.per_cast (l : p.Album u) :
    Ev (∀ e, Cyl.Periodic (p.cast u e) p.L) := by
  evt [l.per_band] with h
  intro e z
  exact Frozen.input_eq_of_jets (fun w _ => (h e).on_pds w z)
    (by rw [Frozen.data_zero]; rfl)

variable [c.Ready]

lemma Album.cast_bound (l : p.Album u) (h : p.Room x y) (e : Key) :
    p.Bound y (e.cost (p.vol y)) (p.cast u e) := by
  cases e with
  | side i a => exact (h.1.cast_line i).apply a
  | both a b => exact ((l.scored h).apply a).apply b

lemma Album.band_bound (l : p.Album u) (h : p.Room x y) (e : Key) :
    p.Bound y (e.cost (p.vol y)) (p.band u e) :=
  Gauge.Sym.pi fun i => (l.cast_bound h e).apply (.g i)

lemma Near.bed_g (h : p.Near x y) : p.Bound y 1 p.g :=
  Gauge.Sym.pi fun i => h.bed.apply (.g i)

lemma Album.wave (l : p.Album u) : Frequencies p.j p.K (p.band u) where
  per := l.per_band
  loc z hz := by
    have eq : p.φ (p.ψ z) = z := p.charts.phi_psi z
    obtain ⟨f, hf, hl⟩ := l.modes (show p.φ (p.ψ z) ∈ p.patch from eq.symm ▸ hz)
    rw [eq] at hf
    refine ⟨f, 0, hf, fun t cv => ?_⟩
    obtain ⟨hs, hd⟩ := hl t (p.in_room hz cv)
    exact ⟨fun i => (hs i).mono (by dominance), hd.mono (by dominance)⟩

lemma Album.wave_C (l : p.Album u) : Frequencies p.j p.K (p.notesC u) where
  per := l.per_cast.mono fun hp => periodic_forecast hp (p.input_per p.g_per) _
  loc z hz := by
    obtain ⟨f, b, hf, hl⟩ := l.wave.loc z hz
    refine ⟨f, max (2+b) (2*(2+b)), hf, fun t cv => ?_⟩
    have hb := (p.in_room hz cv).1.calm (interior_subset (p.root.psi_arena hz))
    obtain ⟨_, hc, hg⟩ := hb.standard
    exact ((hl t cv).cast (fun i => fixed_slow cv (hf.single i).reg)).forecast
      hb.slow hc (Inp.localC_cAt hg.1)

/-! ## Tuning -/

abbrev gridG (p : Show c) (u : ℋ FourVoices) : ℋ (ℝ → Cube TenF) :=
  fun δ => grid δ p.g (p.band u)

/-- Metric trial on the test step. -/
def track (p : Show c) (u : ℋ FourVoices) (a : ℝ) : ℋ (Trial TenF) := fun
  | .take i j => p.gridG u (p.step a) i j
  | .dot i b => p.band u (side i b)

omit [c.Ready] in
lemma read_track (p : Show c) (u : ℋ FourVoices) (a) (m : Head) :
    Ev (m.read (p.step a) (p.track u a) = p.band u m.key) := by
  cases m
  · exact (p.step_ne a).mono fun hd => grid_fd hd ..
  · exact Ev.all rfl

lemma Near.aux_reg (h : p.Near x y) (t : ℋ (Trial TenF)) (i) :
    UCAt ⊤ (p.aux t i) y := by
  have fix : UCAt ⊤ (Trial.const p.law.base.a i) y := by
    cases i
    · exact (fixed_slow (K := p.K) h.cv (p.fixed_reg h.wedge).fst).uc
    · exact UCAt.const 0
  exact fix.add fun _ _ => Ev.all (CAt.lower (p.root.ia.cd _).contDiffAt le_top)

lemma Near.bed_good (h : p.Near x y) : Ev (∀ᶠ z in 𝓝 y, (p.bed z).Good) :=
  h.cv.ev ((p.bed_cont h.wedge).eventually
    (Inp.good_eventually (p.good_input h.wedge))).eventually_nhds

namespace Album
variable (l : p.Album u) (ha : a ≤ -10)
include l ha

lemma metric_tuned : p.Tuned ha (p.track u a) p.g (p.band u) :=
  fun _ _ h => ⟨(h.tune ha).same h.1.bed_g, fun m =>
    ((h.tune ha).same (l.band_bound h _)).left
      ((p.read_track u a m).mono fun e => EventuallyEq.of_eq e)⟩

/-- Input heads modeled by pure metric variations. Constraint feedback
as a parameter: its heads should already be error size. -/
lemma stage_tuned (h : p.Room x y) {stop : ℋ (Trial TenF)}
    (center : ∀ [Cur], (p.stage (p.track u a) stop).cube.center = p.bed)
    (small : ∀ m : Head, Slow p.K y (p.fee a m y) (m.read (p.step a) stop)) :
    (h.tune ha).Good (p.stage (p.track u a) stop) p.bed (p.cast u) where
  core := ((h.tune ha).same h.1.bed).left (Ev.all (EventuallyEq.of_eq center))
  test m := by
    have ia := p.play_down p.root.ia l.wave (l.metric_tuned ha) h.1 m
    have cap := p.play_down p.root.cap l.wave (l.metric_tuned ha) h.1 m
    have e := input_error ia (cap.sub (small m)) (p.band u m.key)
    refine ⟨l.cast_bound h _, (e.cost (fun _ => h.1.co)).congr ?_⟩
    evt [p.read_track u a m,
      eventually_all.mpr fun i => ((l.metric_tuned ha h).uc i).near_top 2,
      eventually_all.mpr fun i => (h.1.aux_reg (p.track u a) i).near_top 1] with eq ht ha
    filter_upwards [eventually_all.mpr ht, eventually_all.mpr ha] with z h₁ h₂
    rw [Pi.sub_apply, p.stage_read h₁ h₂, eq]
    rfl

lemma constraint_tuned :
    p.Tuned ha (p.constraintTrial (p.track u a)) (p.law.C p.g) (p.notesC u) := by
  intro x y h
  have base := l.stage_tuned ha h (stop := p.stopHere) rfl
    (fun m => Gauge.Sym.zero.congr (Ev.all (EventuallyEq.of_eq (m.const ..))))
  exact base.post h.1.bed_cv (Inp.localC_cAt (p.good_input h.1.wedge).1) (Ev.all rfl)
    (fun _ _ => h.1.bed_good.mono fun g => g.mono fun _ hz => p.dot_C _ _ _ _ hz)

lemma force_tuned :
    p.Tuned ha (p.forceTrial (p.track u a)) (p.law.F p.g) (p.notesF u) := by
  intro x y h
  have base := l.stage_tuned ha h (stop := p.continueWith (p.track u a)) rfl
    (p.play_down p.root.ic l.wave_C (l.constraint_tuned ha) h.1)
  exact base.post h.1.bed_cv (Inp.localF_cAt (p.good_input h.1.wedge)) (Ev.all rfl)
    (fun _ _ => h.1.bed_good.mono fun g => g.mono fun _ hz => p.dot_F _ _ _ hz)

end Album

abbrev gridF (p : Show c) (u : ℋ FourVoices) : ℋ (ℝ → Cube TenF) :=
  fun δ i j => p.law.F (p.gridG u δ i j)

def anticipated (p : Show c) : ℋ (Key → TenF) := fun
  | side i b => p.law.linF p.g (p.voice i b).g
  | both .. => 0

/-- All non-center differences are small with **two** weights,
after subtracting the full single linearization on the sides.

Indeed the side FD and linearization have the same model,
and in a mixed FD even the model is low by the Album construction
(the cancellation for the equation with frozen data). -/
lemma Album.error (l : p.Album u) (ha : a ≤ -10) (h : p.Room x y) (hs : x ∈ p.slab)
    (e : Key) :
    p.Bound y (p.step a * p.loud * p.vol y ^ 2)
      (e.fd (p.step a) (p.gridF u (p.step a)) - p.anticipated e) := by
  have g := l.force_tuned ha h
  have price : p.K.g.Dom (p.step a * p.vol y * e.cost (p.vol y))
      (p.step a * p.loud * p.vol y ^ 2) := by
    have hv := h.1.vu
    unfold loud at hv ⊢
    cases e <;> simp only [Key.cost] <;> dominance only [hv]
  -- Cancel the model between the two estimates.
  have low : p.Bound y (p.step a * p.loud * p.vol y ^ 2)
      (p.anticipated e - p.notesF u e) := by
    cases e with
    | side i b => exact (g.test (.tangent i b)).error.mono price
    | both i b =>
      have n := (((l.seat h hs).low_noise h.1).proj i).proj b
      exact Gauge.Sym.zero.sub ((n a).mono (by unfold loud step; dominance))
  exact (((g.test (.sec e)).error.mono price).sub low).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm))

/-! ## Global bounds -/

private lemma flatten {K : Scale} {cost s b : ℋ ℝ} {f : ℋ TenF} {n : ℕ}
    (h : K.g.Sym ⊤ f y (fun _ => cost) s)
    (hc : K.g.Dom (1 : ℋ ℝ) cost)
    (hs : K.g.Dom (s * cost ^ n) b) :
    K.g.Sym n f y 1 b := by
  refine .of_one_cost (h.lower le_top).uc fun w hw _ =>
    (h.bound_iso w le_top).trans (Gauge.Dom.trans ?_ hs)
  have len : (w.length : ℝ) ≤ n := by exact_mod_cast hw
  dominance only [hc, len]

lemma mod_of_sym {K : Scale} {g : ℋ TenF} {n : ℕ} {s : ℋ ℝ} (hs : K.Modt s)
    (h : ∀ y : ℋ Pt, K.g.Sym n g y 1 s) :
    CMod K n g := by
  obtain ⟨M, hM, hb⟩ := Gauge.cb_of_sym h
  exact ⟨M, by dominance only [hs, hM], hb⟩

namespace Album
open scoped Source.Config
variable (l : p.Album u)
include l

omit [c.Ready] in
lemma mixed_mod (a b) (n : ℕ) : CMod p.K n (p.band u (both a b)) :=
  mod_of_sym (s := p.K.val ^ n) (by dominance) fun y =>
    flatten (((l.speed y).apply a).apply b) (by dominance) (by dominance)

omit [c.Ready] in
lemma band_mod (e) : CMod p.K (99*c.r/100) (p.band u e) := by
  cases e with
  | side i a => exact (p.good i a).metric
  | both a b => exact l.mixed_mod a b _

omit [c.Ready] in
lemma band_reg (e) : Ev (ContDiff ℝ (mid c) (p.band u e)) := by
  obtain ⟨_, -, h⟩ := l.band_mod e
  refine h.mono fun g => g.reg.of_le ?_
  unfold mid; norm_cast; omega

lemma grid_reg : Ev (∀ δ i j, COn (mid c) (p.gridG u δ i j) p.domain) := by
  evt [eventually_all.mpr l.band_reg] with h
  intro δ i j z hz
  exact grid_closed δ (CAt (mid c) · z) (fun a b => a.add b) (fun a r => a.const_smul r)
    (p.g_reg z hz) (fun e => (h e).contDiffAt) i j

lemma grid_per : Ev (∀ δ i j, Cyl.Periodic (p.gridG u δ i j) p.L) :=
  l.per_band.mono fun hv _ => grid_periodic _ p.g_per hv

lemma temporal {a} (ha : a ≤ -10) (i j) :
    Ev (∀ y ∈ p.domain, Temporal (tensor (p.gridG u (p.step a) i j) y)) := by
  let q : ℋ TenF := p.gridG u (p.step a) i j
  have per : Ev (Cyl.Periodic q p.L) := l.grid_per.mono fun g => g _ _ _
  have inside (z : ℋ Pt) (hz : Ev (z ∈ interior p.domain)) : p.K.Bd (-1) (q z - p.g z) := by
    obtain ⟨n, _, -, r⟩ := p.through_inside hz
    exact ((l.metric_tuned ha r).corner i j).bd.congr
      (per.mono fun hp => congrArg₂ (·-·) (hp.int_mul n z) (p.g_per.int_mul n z))
  refine Ev.forall_imp.mpr fun z hz => ?_
  have bd : p.K.Bd (-1) (q z - p.g z) := by
    intro t ht
    have h : Ev (∀ y ∈ interior p.domain, ‖q y - p.g y‖ ≤ p.K.val ^ t) :=
      Ev.forall_imp.mpr fun y hy => inside y hy t ht
    evt [hz, l.grid_reg, h] with hz reg h
    have hc : ContinuousAt q z := (reg _ _ _ _ hz).continuousAt
    exact le_of_tendsto_of_tendsto_of_frequently (hc.sub (p.g_reg z hz).continuousAt).norm
      tendsto_const_nhds ((mem_closure_iff_frequently.mp (p.domain_dense hz)).mono h)
  obtain ⟨n, x, hx, -, cv⟩ := p.through hz
  have cg : Cv (p.g z) (p.g (p.φ x)) :=
    (cv.post (p.g_two hx).continuousAt).congr_ev (Ev.all (p.g_per.int_mul n z))
  exact (cg.perturb_bd bd (by norm_num)).ev (temporal_eventually (p.temporal hx))

lemma force_cont {a} (ha : a ≤ -10) :
    Ev (∀ i j, ContinuousOn (p.gridF u (p.step a) i j) p.domain) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  evt [l.grid_reg, l.temporal ha i j] with reg temp
  rintro _ ⟨x, hx, rfl⟩
  have hy : p.φ x ∈ p.domain := ⟨_, hx, rfl⟩
  exact (Frozen.F_cAt (k := 0) ((reg _ _ _ _ hy).lower (by budget c [])) (temp _ hy)
    ((p.data_reg _ hx).lower le_top)).continuousAt.continuousWithinAt

end Album

abbrev loss (c : Config) : ℝ := 30 + forceReg c

/-- From the error bound to a slow symbol to high order. Two weights
pay even for the highest derivative (`m_lower`), up to a fixed
polynomial loss. -/
lemma Near.clearance (h : p.Near x y) (a : ℝ) {f : ℋ TenF}
    (hf : p.Bound y (p.step a * p.loud * p.vol y ^ 2) f) :
    p.K.g.Sym (forceReg c+1) f y (fun _ => 1) (p.step (a + loss c)) := by
  refine flatten (n := forceReg c+1) hf h.co ?_
  unfold vol cap loss loud step
  dominance only [p.m_lower, h.rp, p.r_one y]

omit [c.Ready] in
lemma anticipated_bound (h : p.Room x y) (b : ℝ) (e : Key) :
    p.K.g.Sym (forceReg c+1) (p.anticipated e) y (fun _ => 1) (p.step b) := by
  cases e with
  | both => exact Gauge.Sym.zero
  | side i a =>
    obtain ⟨r, small, cb⟩ := (p.good i a).force
    refine (((Gauge.Sym.of_cb cb y).lower ?_).mono (small b).dom).congr ?_
    · unfold forceReg; norm_cast; price only
    · evt [(p.good i a).lin, h.2] with hl hy
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
      exact hl.wave (p.lab_slab.symm ▸ hz)

/-- The assembled crucial estimate before saturation: all the force
differences can be pressed to the full cylinder, small in high C norms. -/
theorem Album.extend (h : p.Album u) {a : ℝ} (ha : a ≤ -10) (e : Key) :
    ∃ g : ℋ TenF, Ev (Cyl.Periodic g p.L ∧
      EqOn g (e.fd (p.step a) (p.gridF u (p.step a))) p.domain ∧
      CBd (forceReg c) g (p.step a * p.step (loss c + 1))) := by
  let f : ℋ TenF := e.fd (p.step a) (p.gridF u (p.step a))
  have per : Ev (Cyl.Periodic f p.L) := h.grid_per.mono fun hy =>
    e.closed _ (Cyl.Periodic · p.L)
      (fun x y z => congrArg₂ (·-·) (x z) (y z))
      (fun x r z => congrArg (r • ·) (x z))
      (fun _ _ => p.force_per (hy _ _ _))
  have cont : Ev (ContinuousOn f p.domain) := (h.force_cont ha).mono fun hy =>
    e.closed _ (ContinuousOn · p.domain)
      (fun x y => x.sub y) (fun x r => x.const_smul r) hy
  have b (x) (hs : x ∈ p.slab) (y : ℋ Pt) (r : p.Room x y) :
      p.K.g.Sym (forceReg c + 1) f y (fun _ => 1) (p.step (a + loss c)) :=
    ((r.1.clearance a (h.error ha r hs e)).add (anticipated_bound r _ e)).congr
      (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  obtain ⟨g, hg, bg⟩ := p.record per cont (.refl) b
  obtain ⟨M, hm, cb⟩ := Gauge.cb_of_sym bg
  refine ⟨g, ?_⟩
  have hb : p.K.Bd (a + loss c) M := Scale.bd_iff_dom.mpr hm
  evt [hg, cb, hb _ (show a + loss c < a + (loss c + 1) by price)] with hg cb le
  exact ⟨hg.1, hg.2, cb.mono (by
    unfold step
    rw [← Real.rpow_add p.K.pos]
    exact (le_abs_self M).trans le)⟩

variable (p)

/-- Results of a successful pressing of the force table. -/
structure Press (u : ℋ FourVoices) (δ : ℝ) (v : Key → TenF) [Cur] : Prop where
  temporal (i j) (y : Pt) : y ∈ p.domain → Temporal (tensor (p.gridG u δ i j) y)
  per (e) : Cyl.Periodic (v e) p.L
  agree (e) : EqOn (v e) (e.fd δ (p.gridF u δ)) p.domain
  force (e) : CBd (forceReg c) (v e) (δ * p.step (loss c + 1))

variable {p}

theorem Album.press (h : p.Album u) {a} (ha : a ≤ -10) :
    Ev (∃ v, p.Press u (p.step a) v) := by
  have all := eventually_all.mpr fun i => eventually_all.mpr (h.temporal ha i)
  choose g hg using h.extend ha
  have table := eventually_all.mpr hg
  evt [all, table] with all hv
  let v := fun e => g e
  exact ⟨v, all, fun e => (hv e).1, fun e => (hv e).2.1, fun e => (hv e).2.2⟩

variable (p)

/-- The mixed field, ultra-small step, and FD of force
already extended to the whole lab cylinder, with estimates. -/
structure Release where
  mixed : ℋ FourVoices
  album : p.Album mixed
  J : Scale
  step : IsStep p.K J.val⁻¹
  force : ℋ (Key → TenF)
  pressed : Ev (p.Press mixed J.val⁻¹ force)
  cost : J.Bd (-1) (J.val⁻¹ * p.step (loss c + 1))

/-- Send the step exponent to infinity *after* all symbol estimates. -/
theorem release : Nonempty p.Release := by
  obtain ⟨u, h⟩ := p.publish
  -- Saturate on the reciprocal step z (taken ≥ k).
  let X : ℋ (Type) := {z : ℝ // p.K.val ≤ z}
  have sat : Sat fun z : ℋ X => Ev (∃ v, p.Press u z.val⁻¹ v) :=
    Sat.ev fun z : X => ∃ v, p.Press u z.val⁻¹ v
  have start (n : ℕ) :
      ∃ z : ℋ X, Ev (∃ v, p.Press u z.val⁻¹ v) ∧ ∀ i : ℕ, i ≤ n → p.K.Lo i z.val := by
    have hz [Cur] : p.K.val ≤ p.K.val ^ (10 + (n : ℝ)) :=
      Real.self_le_rpow_of_one_le p.K.one_lt.le (by price)
    refine ⟨⟨_, hz⟩, ?_, fun i hi => (p.K.pow_mag _).lo.mono (by price only [hi])⟩
    evt [h.press (show -(10 + (n : ℝ)) ≤ -10 by price)] with hp
    rwa [step, Real.rpow_neg p.K.pos.le] at hp
  obtain ⟨z, press, lo⟩ := sat.compact_nat_in (Q := fun i (z : ℋ X) => p.K.Lo i z.val)
    (fun i => by sati) start
  let J : Scale := {
    val := z.val
    one_lt := p.K.one_lt.trans_le z.property
    large := fun a => (p.K.large a).mono fun h => h.trans z.property }
  have big : J.Bd 0 p.K.val := Scale.bigger_iff.mpr fun ⟨a, b⟩ =>
    let ⟨n, hn⟩ := exists_nat_gt a
    hn.not_ge ((lo n).le b)
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp press
  have inv := J.val_mag.inv.bd
  refine ⟨⟨u, h, J, ⟨Ev.all (inv_pos.mpr J.pos), .of_boost big inv (by norm_num)⟩, v, hv, ?_⟩⟩
  simpa only [add_zero] using inv.mul ((p.K.pow_mag (loss c + 1)).bd.modt.boost big)

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet
