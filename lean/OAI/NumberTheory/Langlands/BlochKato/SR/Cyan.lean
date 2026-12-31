module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Azure
public import OAI.NumberTheory.Langlands.UFrame.SpotMean
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Strings
import OAI.NumberTheory.Langlands.BlochKato.SR.Pulp
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.SR.Fleck
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Sky gap transfer

Proof of the Blue interface, SR §§28,30:

* Cyan.Ink: the priced horizontal axis edit supplies an Impact. Its
  scale tends to zero like reciprocal logPrime. This gives concavity
  and peak slope (given the assay conclusion Sky.Lead). Ember saturation
  is also compared with Watch readings at spots.
* Cyan.Clear: given sufficiently small gap for each camera, we can
  transfer to reading through that camera at each spot.
* Front camera: mass logPrime² beats the tiny Impact scale; all
  increments transfer.
* Leg: for any spot with given pitch, local temperature profile across
  a Pod, yielding fixed both-side impact budget: all increments transfer
  even at compact ribbons.
* Compact listener: only Glow lines needed for axes; gap control
  prefactor stays bounded through compact ribbons, use on_line.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
namespace Cyan

open Analysis.Langlands

open _root_.MeasureTheory EN Lab Cal _root_.Filter
open scoped Topology ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {Y : Sky T} {a : T.R}

lemma cap (h : Y.Ready) (o : Bool) (p : ℕ) :
    ((Y.A p).G o).Capped (bound n m) := by
  cases o
  · exact (h.arena p).capped
  · exact (h.arena p).capped.flip

lemma platform (h : Y.Ready) (o : Bool) :
    Platform (Y.Z.orient o) (bound n m) where
  toSeed := (h.crown.orient o).toSeed
  nn := by unfold bound mass; positivity
  cap := .of_forall (cap h o)

/-- Normalized axis impulse. -/
def impact (Y : Sky T) (o : Bool) (t : ℕ → Brush T (T.reg · a)) (α : ℝ) :
    Impact (Y.Z.orient o) a where
  d p := (Y.A p).edited o (Note.axis (t p)).edit
  J p x := (Y.A p).axis o (t p) x / α
  f x := Y.ember o t x / α

def step (Y : Sky T) (α : ℝ) (p : ℕ) :=
  α⁻¹ / ((Y.A p).s.vac * (Y.A p).s.P)

/-- Priced axis input. -/
structure Ink (Y : Sky T) (t : ℕ → Brush T (T.reg · a)) (α : ℝ) : Prop extends Y.Ready where
  priced : Sky.Priced t α
  pos : 0 < α

namespace Ink

variable {t : ℕ → Brush T (T.reg · a)} {α : ℝ} (h : Ink Y t α) (o : Bool)
include h

lemma limited (p) : (t p).Limited α := by
  simpa only [Real.sqrt_sq h.pos.le] using ((h.prices p).axis (h.priced p)).1.limited

lemma buy (p) : (Y.A p).Buys o (Note.axis (t p)).edit 0 :=
  ((h.prices p).axis (h.priced p)).2 o 1

lemma rep (x : Y.g.X a) :
    Tendsto (fun p => (Y.A p).axis o (t p) (Y.Z.rep _ x p))
      Y.U.f (𝓝 (Y.ember o t x)) := by
  have d := ((Y.Z.sees_rep x).dist_tends (h.crown.origin a)).const_mul α
  refine limit_of_bounds d.neg d (.of_forall fun p => ?_)
  have b := (h.capital p).horiz o (h.limited p)
  simpa only [b.center, sub_zero] using abs_le.mp (b.lip (Y.Z.rep _ x p) ((Y.A p).g.o _))

lemma tends {x : Y.g.X a} {u} (s : Y.Z.Sees u x) :
    Tendsto (fun p => (Y.A p).axis o (t p) (u p)) Y.U.f (𝓝 (Y.ember o t x)) := by
  apply (h.rep o x).congr_dist
  have d := ((Y.Z.sees_rep x).dist_tends s).const_mul α
  rw [dist_self, mul_zero] at d
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) d
  rw [Real.dist_eq]
  exact ((h.capital p).horiz o (h.limited p)).lip _ _

lemma step_pos (p) : 0 < step Y α p :=
  div_pos (inv_pos.mpr h.pos)
    (mul_pos ((by norm_num : (0:ℝ)<1/2).trans_le (Y.A p).s.vac_ge) (Y.A p).s.p_pos)

lemma tiny : Tiny Y.U (step Y α) where
  pos := .of_forall h.step_pos
  tends := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_mono
      (fun p => mul_le_mul_of_nonneg_right (Y.A p).s.vac_ge (Y.A p).s.p_pos.le)
      (h.P.const_mul_atTop (by norm_num))

lemma good : (impact Y o t α).Good (bound n m) (step Y α) 1 where
  toPlatform := platform h.toReady o
  tiny := h.tiny
  tap := .of_forall fun p => by
    have hp := (h.capital p).tap_h (u := 1) o (h.step_pos p) (h.limited p)
    have hv := (by norm_num : (0:ℝ)<1/2).trans_le (Y.A p).s.vac_ge
    have hpP := (Y.A p).s.p_pos
    rw [show step Y α p * ↑(1:unitInterval) * (Y.A p).s.vac * (Y.A p).s.P = α⁻¹ by
          unfold step; rw [show ((1:unitInterval):ℝ) = 1 by rfl, mul_one, mul_assoc]
          exact div_mul_cancel₀ _ (mul_pos hv hpP).ne',
        inv_mul_cancel₀ h.pos.ne'] at hp
    simpa only [impact, div_eq_inv_mul] using! hp
  same := .of_forall fun p => by
    have tap := (h.capital p).tap_v (u := 1) o one_pos (h.limited p)
    refine ⟨tap.dom, fun x hx => ?_⟩
    simpa only [one_mul, Pi.zero_apply, add_zero] using! tap.hit x hx
  reserve := .of_forall fun p =>
    (h.capital p).reserve o (h.buy o p).valid (h.buy o p).pays
  tends s := (h.tends o s).div_const α

lemma lip (x y) : Y.ember o t y - Y.ember o t x ≤ α * dist x y := by
  rw [mul_comm, ← div_le_iff₀ h.pos, sub_div]
  simpa only [one_mul] using! (h.good o).lip x y

lemma prox (x r) (hr : 0 < r) :
    Y.ember o t x ≤ Y.ember o t (((Y.G o).d a).v.prox r x) := by
  have := h.rich
  exact (div_le_div_iff_of_pos_right h.pos).mp ((h.good o).gain_v x hr)

lemma concave (x y s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1-s)*Y.ember o t x + s*Y.ember o t y ≤ Y.ember o t (interp x y s) := by
  have := h.rich
  rw [← div_le_div_iff_of_pos_right h.pos, add_div, mul_div_assoc, mul_div_assoc]
  exact (h.good o).concave x y s hs hs'

end Ink

lemma peak (r : Y.Ready) (lead : Y.Lead) (o l α) (ha : 0 < α)
    (price : Sky.Priced (fun p => (Y.A p).cantus o l α) α) :
    Peak (fun x => Y.ember o (fun p => (Y.A p).cantus o l α) x / α)
      (Y.g.o (T.spotlight o l)) :=
  (Ink.good ⟨r, price, ha⟩ o).peak (lead o l α ha)

section Mean
open UFrame

variable {I : Type*} {U : UFrame I}
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
variable {f g : ∀ i, Ω i → ℝ}

/-- L¹-vanishing passes to all spots. -/
lemma spot_zero (hf : ∀ᶠ i in U.f, Integrable (f i) (μ i))
    (t : Tendsto (fun i => ∫ x, |f i x| ∂μ i) U.f (𝓝 0))
    (w : U.Spot μ) :
    Tendsto (fun z => f z.1 z.2) w.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => w.le_tail ?_
  apply eventually_tail.mpr
  have hp : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have u := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal t) (.inr hp)
  rw [ENNReal.ofReal_zero, ENNReal.zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds u (.of_forall fun _ => bot_le) ?_
  filter_upwards [hf] with i hi
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (.of_forall fun _ => abs_nonneg _)]
  refine le_trans ?_ (meas_ge_le_lintegral_div hi.abs.aemeasurable.ennreal_ofReal hp
    ENNReal.ofReal_ne_top)
  refine measure_mono fun x hx => ENNReal.ofReal_le_ofReal ?_
  simpa [Real.dist_eq] using hx

lemma mean_congr (hf : U.Tame μ f) (hg : U.Tame μ g) (hm : U.Thick μ)
    (h : ∀ w : U.Spot μ, w.eval f = w.eval g) :
    U.mean μ f = U.mean μ g :=
  le_antisymm (hf.mean_mono hg hm fun w => (h w).le)
    (hg.mean_mono hf hm fun w => (h w).ge)

/-- Equality case of `Tame.mean_mono`. -/
lemma mean_sat (hf : U.Tame μ f) (hg : U.Tame μ g) (hm : U.Thick μ)
    (h : ∀ w : U.Spot μ, w.eval f ≤ w.eval g)
    (e : U.mean μ g ≤ U.mean μ f) (w : U.Spot μ) :
    w.eval f = w.eval g := by
  have hs := hg.sub hf
  have ha := hs.comp continuous_abs
  have t := ha.tendsto_mean hm
  rw [mean_congr ha hs hm (fun v => by
        have t := (hg.tendsto v).sub (hf.tendsto v)
        rw [v.eval_eq t.abs, v.eval_eq (g := fun i x => g i x - f i x) t,
          abs_of_nonneg (sub_nonneg.mpr (h v))]),
      hg.mean_sub hf hm, sub_eq_zero.mpr (le_antisymm e (hf.mean_mono hg hm h))] at t
  exact (sub_eq_zero.mp (tendsto_nhds_unique ((hg.tendsto w).sub (hf.tendsto w))
    (spot_zero (hs.integrable hm) t w))).symm

variable [∀ i, IsProbabilityMeasure (μ i)]

lemma thick_prob : U.Thick μ :=
  ⟨1, .of_forall fun i => by simp⟩

lemma mean_prob (c : ℝ) : U.mean μ (fun _ _ => c) = c := by
  exact mean_eq (tendsto_const_nhds.congr fun _ => by simp)

end Mean

section Axis

def trace (A : Venue T) (o : Bool) (i : T.I) {L : Lab finiteKit}
    (t : T.Label i → Tone L) (x : State (T.E i).X L) (z : A.Arm i) :=
  ((T.view o i).axis false A.p).J x (t (T.mark i z)) z

variable {A : Venue T} (h : A.Good) (o : Bool) (i : T.I) {L : Lab finiteKit}
    (t : T.Label i → Tone L)
include h

lemma axis_eq (x) :
    A.axis o i t x = ∫ z, trace A o i t x z ∂A.axisLaw i := by
  rw [Venue.axis, h.prime, Venue.axisLaw, Lightbox.axis, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (A.light i).span_pos.le), smul_eq_mul, div_eq_inv_mul]
  rfl

lemma trace_lip {σ} (s : ∀ g, dist ((t g).state (T.E i).X) 0 ≤ σ)
    (x y z) :
    |trace A o i t y z - trace A o i t x z| ≤ σ * dist x y := by
  have := (h.sound o i).cone
  rw [dist_comm, mul_comm]
  exact ((h.axis o i _ A.p h.good).1.J_lip ..).trans
    (mul_le_mul_of_nonneg_left (s _) dist_nonneg)

lemma trace_int {σ} (s : ∀ g, dist ((t g).state (T.E i).X) 0 ≤ σ) (x) :
    Integrable (trace A o i t x) (A.axisLaw i) := by
  have m : Measurable (fun z : A.Arm i => t (T.mark i z)) :=
    fun u _ => (B.C.surface S _).m_le _ _ (B.C.meas_mark S _ _ h.good (t ⁻¹' u))
  have b := (h.sound o i).axis false A.p
  have m' := b.meas x _ m.aemeasurable
  refine Integrable.of_bound (m'.smul_measure _).aestronglyMeasurable
    (σ * dist 0 x) (.of_forall fun z => ?_)
  simpa only [trace, b.zero_left, sub_zero, Real.norm_eq_abs] using!
    trace_lip h o i t s 0 x z

end Axis

def shade (Y : Sky T) (o : Bool) (t : ℕ → Brush T (T.reg · a))
    (x y : Y.g.X a) (j : ℕ × T.I) (z : (Y.stage.light j).Arm) :=
  trace (Y.stage.A j) o j.2 (t j.1 j.2) (Y.rep j y) z -
    trace (Y.stage.A j) o j.2 (t j.1 j.2) (Y.rep j x) z

namespace Ink
open UFrame

variable {t : ℕ → Brush T (T.reg · a)} {α : ℝ} (h : Ink Y t α) (o : Bool)
include h

lemma tame (x y) : Y.V.Tame Y.stage.axisLaw (shade Y o t x y) := by
  refine Tame.of_bound (.of_forall fun j => ?_) (α*dist x y+1) ?_
  · have m := trace_int (h.stage.venue j) o j.2 (t j.1 j.2) ((h.limited j.1).speed j.2)
    exact ((m _).sub (m _)).aestronglyMeasurable
  · filter_upwards [(((h.forest.metric a).metric x y).const_mul α).eventually_le_const
      (lt_add_one _)] with j hj
    refine .of_forall fun z => le_trans ?_ hj
    exact trace_lip (h.stage.venue j) o j.2 _ ((h.limited j.1).speed j.2)
      (Y.rep j x) (Y.rep j y) z

lemma mean (x y) :
    Y.V.mean Y.stage.axisLaw (shade Y o t x y) = Y.ember o t y - Y.ember o t x := by
  refine mean_eq (tendsto_twin ((h.rep o y).sub (h.rep o x)) (.of_forall fun p => ?_))
  refine (((h.capital p).horiz o (h.limited p)).tends _ _ (Arena.sees_rep _) (Arena.sees_rep _))
    |>.congr fun i => ?_
  rw [axis_eq (h.arena p).toGood, axis_eq (h.arena p).toGood]
  have m := trace_int (h.arena p).toGood o i _ ((h.limited p).speed i)
  rw [← integral_sub (m _) (m _)]
  rfl

lemma spot (w : Y.stage.ArmSpot) (x y) :
    Tendsto (fun z => shade Y o t x y z.1 z.2) w.f
      (𝓝 (Y.arm o false w (Y.armProbe t) y - Y.arm o false w (Y.armProbe t) x)) :=
  (h.stage.axis o false w).watch.reads (t := Y.armProbe t)
    ((h.forest.over w).metric a)
    ⟨α, .of_forall fun z => (h.limited z.1.1).speed z.1.2 _⟩ x y

lemma eval (w : Y.stage.ArmSpot) (x y) :
    w.eval (shade Y o t x y) =
      Y.arm o false w (Y.armProbe t) y - Y.arm o false w (Y.armProbe t) x :=
  w.eval_eq (h.spot o w x y)

lemma spot_lip (w : Y.stage.ArmSpot) (x y) :
    |Y.arm o false w (Y.armProbe t) y - Y.arm o false w (Y.armProbe t) x| ≤ α * dist x y := by
  rw [dist_comm, mul_comm]
  exact (h.stage.axis o false w).watch.lip ((h.forest.over w).metric a)
    (.of_forall fun z => (h.limited z.1.1).speed z.1.2 _) x y

lemma agrees {x y c} (s : ∀ w, Y.arm o false w (Y.armProbe t) y -
    Y.arm o false w (Y.armProbe t) x = c) :
    Y.ember o t y - Y.ember o t x = c := by
  rw [← h.mean, ← mean_prob (U := Y.V) (μ := Y.stage.axisLaw) c]
  refine mean_congr (h.tame o x y) (.const c) thick_prob (fun w => ?_)
  rw [h.eval, s]
  exact (w.eval_eq tendsto_const_nhds).symm

lemma saturated {x y} (s : α * dist x y ≤ Y.ember o t y - Y.ember o t x)
    (w : Y.stage.ArmSpot) :
    Y.arm o false w (Y.armProbe t) y - Y.arm o false w (Y.armProbe t) x =
      α * dist x y := by
  rw [← h.eval]
  refine (mean_sat (h.tame o x y) (.const (α * dist x y)) thick_prob
    (fun v => ?_) ?_ w).trans (w.eval_eq tendsto_const_nhds)
  · rw [h.eval, v.eval_eq tendsto_const_nhds]
    exact (abs_le.mp (h.spot_lip o v x y)).2
  · rw [h.mean, mean_prob]
    exact s

lemma glow {l} (g : Y.Glow o t α l) (w : Y.stage.ArmSpot) (r s) :
    Y.arm o false w (Y.armProbe t) (l s) - Y.arm o false w (Y.armProbe t) (l r) =
      α * (r-s) := by
  wlog hrs : s ≤ r generalizing s r
  · linear_combination -this s r (le_of_not_ge hrs)
  rw [← (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hrs)).mp (g.metric r s)]
  exact h.saturated o (by rw [g.gain,
    (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hrs)).mp (g.metric r s)]) w

end Ink

/-! ## Listening to a note through a camera -/

abbrev window (Y : Sky T) (f : T.Camera) (p) :=
  (Y.A p).toVenue.window f

def volume (Y : Sky T) (f : T.Camera) (u v : ℝ) (p) :=
  4 * Real.sqrt (1 / ((window Y f p).mass * u * v))

def waves (Y : Sky T) (o : Bool) (N : ℕ → Note T a) (f : T.Camera) (p : ℕ) :
    ((Y.A p).G o).X a → ((Y.A p).G o).X a → ℝ :=
  (Y.A p).hears o 1 (window Y f p) (N p)

abbrev noise (Y : Sky T) (o : Bool) (N : ℕ → Note T a) (f : T.Camera) :=
  echo (Y.Z.orient o) (waves Y o N f)

def signal (Y : Sky T) (o : Bool) (N : ℕ → Note T a) (f : T.Camera)
    (y x : Y.g.X a) (j : ℕ × T.I) (z : (Y.stage.light j).Face) : ℝ :=
  (window Y f j.1).obs o 1 (N j.1) j.2 (Y.rep j y) z -
    (window Y f j.1).obs o 1 (N j.1) j.2 (Y.rep j x) z

structure Clear (Y : Sky T) (o : Bool) (N : ℕ → Note T a) (f : T.Camera)
    (L χ : ℝ) : Prop extends Y.Ready where
  limited (p) : (N p).Limited L
  price (p) : (Y.A p).Guarantees o (N p).edit χ
  opens (p) : (Y.A p).fits f → (window Y f p).Opens (N p)

namespace Clear

variable {o : Bool} {N : ℕ → Note T a} {f : T.Camera} {L χ : ℝ}
    (h : Clear Y o N f L χ)
include h

lemma effort : ∀ᶠ p in Y.U.f, (Y.A p).Effort o 1 (window Y f p) (N p) L :=
  (Y.fits h.toStable f).mono fun p hp =>
    h.listens p o (h.limited p) one_pos ((Y.A p).valid hp) (h.opens p hp)

lemma audible : Audible Y.U (waves Y o N f) :=
  ⟨_, h.effort.mono fun _ hp => hp.quiet⟩

lemma int (y x) :
    ∀ᶠ j in Y.V.f, Integrable (signal Y o N f y x j) (Y.stage.rayLaw f j) := by
  refine Y.U.eventually_prod.mpr (h.effort.mono fun p hp =>
    .of_forall fun i => ?_)
  have e := hp.int i (Y.rep (p,i) y) (Y.rep (p,i) x)
  rw [← Venue.factor_law, integrable_smul_measure
    (ENNReal.ofReal_pos.mpr ((Y.A p).factor_pos f)).ne' ENNReal.ofReal_ne_top] at e
  exact e

lemma mean (y x) :
    Tendsto (fun j => ∫ z, |signal Y o N f y x j z| ∂Y.stage.rayLaw f j)
      Y.V.f (𝓝 (noise Y o N f y x * area f)) := by
  refine tendsto_twin ((h.audible.rep (Y.Z.orient o) y x).mul_const _)
    (h.effort.mono fun p hp => ?_)
  refine ((hp.tends _ _ (Arena.sees_rep _) (Arena.sees_rep _)).mul_const _).congr fun i => ?_
  rw [Window.echo, ← Venue.factor_law, Venue.camera_mass, integral_smul_measure,
    ENNReal.toReal_ofReal ((Y.A p).factor_pos _).le, smul_eq_mul,
    mul_div_mul_left _ _ ((Y.A p).factor_pos _).ne',
    div_mul_cancel₀ _ (area_pos _).ne']
  rfl

lemma spot_zero {y x} (s : noise Y o N f y x = 0) (w : Y.stage.FaceSpot f) :
    Tendsto (fun z => signal Y o N f y x z.1 z.2) w.f (𝓝 0) :=
  Cyan.spot_zero (h.int y x) (by simpa only [s, zero_mul] using h.mean y x) w

lemma silence {u : ℕ → ℝ} {u₀} (tu : Tendsto u Y.U.f (𝓝 u₀))
    (tm : Tendsto (fun p => (window Y f p).mass * u p) Y.U.f atTop)
    (H V : ℝ) (taps : ∀ᶠ p in Y.U.f,
      ∃ J K,
        Tap (((Y.A p).G o).d a).h ((Y.A p).edited o (N p).edit).h ((Y.A p).g.o a) (u p) J H ∧
        Tap (((Y.A p).G o).d a).v ((Y.A p).edited o (N p).edit).v ((Y.A p).g.o a) 1 K V) :
    ∀ y x, noise Y o N f y x = 0 := by
  have := h.rich
  have p := platform h.toReady o
  have t : Tendsto (fun i => volume Y f (u i) 1 i) Y.U.f (𝓝 0) := by
    simpa [volume] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tm).sqrt.const_mul 4
  refine h.audible.silent p.toSeed (bound n m) H V χ tu (tendsto_const_nhds (x := (1:ℝ))) t ?_
  filter_upwards [p.cap, taps, h.effort] with i c a e
  obtain ⟨_, _, j, k⟩ := a
  exact (e.listens (h.price i) j.pos k.pos).paid (by positivity) j k
    (c.roof p.nn _ false) (c.roof p.nn _ true)

end Clear

/-! ## Axis: front-ray transfer -/

abbrev note (t : ℕ → Brush T (T.reg · a)) (p : ℕ) := Note.axis (t p)

namespace Ink
variable {t : ℕ → Brush T (T.reg · a)} {α : ℝ} (h : Ink Y t α) (o : Bool)
include h

lemma lower (p : ℕ) : α⁻¹ ≤ (Y.A p).s.P * step Y α p := by
  have hv : (Y.A p).s.vac ≤ 1 :=
    sub_le_self _ (Finset.sum_nonneg fun j _ => ((Y.A p).s.π_pos j).le)
  have hp := (Y.A p).s.p_pos
  have hz := (by norm_num : (0:ℝ)<1/2).trans_le (Y.A p).s.vac_ge
  calc
    _ = (Y.A p).s.vac * (Y.A p).s.P * step Y α p :=
      (mul_div_cancel₀ _ (mul_pos hz hp).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.le hv) (h.step_pos p).le

lemma clear (f) : Clear Y o (note t) f α 0 :=
  ⟨h.toReady, h.limited, fun p => (h.buy o p).pays, fun _ _ => trivial⟩

lemma front_silence : ∀ y x, noise Y o (note t) none y x = 0 := by
  refine (h.clear o _).silence h.tiny.tends ?_ 1 0 ((h.good o).tap.mono fun p j =>
    ⟨_, _, j, (h.capital p).tap_v o one_pos (h.limited p)⟩)
  refine tendsto_atTop_mono (fun p => ?_) (h.P.atTop_mul_const (inv_pos.mpr h.pos))
  rw [window, Venue.window, ← (h.arena p).prime]
  dsimp; rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.lower p) (Y.A p).s.p_pos.le

lemma transfer {f y x c} (s : noise Y o (note t) f y x = 0)
    (w : Y.stage.FaceSpot f)
    (e : ∀ v, Y.arm o false v (Y.armProbe t) y - Y.arm o false v (Y.armProbe t) x = c) :
    Y.face o w (Y.frontProbe t) y - Y.face o w (Y.frontProbe t) x = c := by
  obtain ⟨v, hv⟩ := (h.stage_fits f).arm false w
  rw [← e v]
  have r := (h.stage.ray o one_pos w).watch.reads
    ((h.forest.over w).metric a) (t := Y.frontProbe t)
    ⟨α, .of_forall fun z => (h.limited z.1.1).speed z.1.2 _⟩ x y
  refine sub_eq_zero.mp (tendsto_nhds_unique (r.sub ((h.spot o v x y).comp hv)) ?_)
  exact ((h.clear o f).spot_zero s w).congr fun z => sub_sub_sub_comm _ _ _ _

lemma front {x y} (s : α * dist x y ≤ Y.ember o t y - Y.ember o t x)
    (w : Y.stage.FaceSpot none) :
    Y.face o w (Y.frontProbe t) y - Y.face o w (Y.frontProbe t) x = α * dist x y :=
  h.transfer o (h.front_silence o y x) w (h.saturated o s)

end Ink

/-! ## Relative notes -/

private lemma local_pod {z : T.music.Time} {r : Ribbon T.music}
    (hz : z ∈ r.band) (v : Bool) {t} (ht : 0 < t) :
    ∃ p : Pod T.music v t, z ∈ p.core.band ∧ p.coat.band ⊆ r.band := by
  let x := z.1.toAdd
  have zx : r.lo < x ∧ x < r.hi := hz.1
  obtain ⟨d, hd, h, h₁, h₂⟩ : ∃ d : ℝ, 0 < d ∧ d < 1/100 ∧ d < x-r.lo ∧ d < r.hi-x := by
    simp only [← lt_min_iff]
    exact exists_between (lt_min (by norm_num)
      (lt_min (sub_pos.mpr zx.1) (sub_pos.mpr zx.2)))
  let a : Ribbon T.music := ⟨x-d,x+d,by linarith,r.hue⟩
  let b : Ribbon T.music := ⟨x-d/2,x+d/2,by linarith,r.hue⟩
  obtain ⟨p, ha, hb⟩ := T.music.podRich v t ht a b
    (by simp only [Ribbon.width,a]; linarith)
    ⟨by dsimp [a,b]; linarith, by dsimp [a,b]; linarith, rfl⟩
  refine ⟨p, ?_⟩
  rw [ha, hb]
  refine ⟨⟨⟨?_,?_⟩, hz.2⟩, Ribbon.Nests.sub ⟨?_, ?_, rfl⟩⟩ <;>
    dsimp [a,b,x] <;> linarith

structure Tint (Y : Sky T) (o : Bool) (t : Brush T (T.reg · a)) (M : ℝ)
    (r : Ribbon T.music) (f : Age B.C.base.G) : Prop extends Y.Ready where
  deal : ∃ χ, ∀ p, (Y.A p).RelDeal o t M f χ
  short : Surface.Short f
  nonneg : 0 ≤ f
  cont : Continuous (⇑f)
  supp (z) : f z ≠ 0 → z ∈ r.band

private lemma sig_bounded (f : Age B.C.base.G) : ∃ C, ∀ z, f.sig z ≤ C := by
  obtain ⟨C, hc, h⟩ := f.regular.bound
  exact ⟨C, fun z => (le_abs_self _).trans ((h z).trans
    (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))))⟩

lemma pick (h : Y.Ready) {o : Bool} {t : Brush T (T.reg · a)} {z s M}
    (e : t.Eligible o z s M) (hs : 0 < s) {r : Ribbon T.music} (hz : z ∈ r.band) :
    ∃ f : Age B.C.base.G, f z = s ∧ Tint Y o t M r f := by
  suffices ∃ v, ∀ p : Pod T.music v (air v z * s),
      ∃ χ, ∀ j, (Y.A j).RelDeal o t M p.f χ by
    obtain ⟨v,hv⟩ := this
    obtain ⟨p,m,sub⟩ := local_pod hz v (mul_pos (air_pos v z) hs)
    exact ⟨_, mul_left_cancel₀ (air_pos v z).ne' (p.plateau z m),
      h, hv p, (Show.patch p).short, p.tile.nonneg, p.tile.continuous,
      fun x ne => sub (p.supp x ne)⟩
  rcases e with cool | ⟨rfl,bare⟩ | ⟨v,masked,le⟩
  · exact ⟨false, fun p => ⟨_, fun j =>
      (h.prices j).cool o cool p.tile.nonneg (Show.patch p).short⟩⟩
  · refine ⟨false, fun p => ?_⟩
    obtain ⟨_,b⟩ := sig_bounded p.f
    exact ⟨_, fun j => (h.prices j).bare bare p.tile.nonneg p.narrow b⟩
  · refine ⟨v, fun p => ⟨_, fun j =>
      (h.prices j).masked masked (Show.patch p) (fun x => ?_)⟩⟩
    have d := (h.arena j).d_pos
    apply le_trans _ (le.trans (by linarith))
    cases v
    · simpa [air] using p.cover x
    · exact p.cover x

namespace Tint

variable {o : Bool} {t : Brush T (T.reg · a)} {M : ℝ} {r : Ribbon T.music}
    {f : Age B.C.base.G} (h : Tint Y o t M r f)
include h

lemma strength : t.Strength M := by
  obtain ⟨_,e⟩ := h.deal
  exact (e 0).1

lemma clear : ∃ L χ, Clear Y o (fun _ => .rel f t) (some r) L χ := by
  obtain ⟨C,b⟩ := f.bounded
  obtain ⟨_,e⟩ := h.deal
  refine ⟨_, _, h.toReady, fun _ => ⟨h.nonneg,h.short,_,h.strength.limited,
      fun z => mul_le_mul_of_nonneg_right (le_of_abs_le (b z)) (Real.sqrt_nonneg _)⟩,
    fun p => (e p).2.pays, fun p hp i z hz n ne => ?_⟩
  by_contra hn
  exact (Y.A p).isolation hp (by rfl) hz ne (h.supp _ hn)

lemma silence : ∀ y x, noise Y o (fun _ => .rel f t) (some r) y x = 0 := by
  obtain ⟨_,_,c⟩ := h.clear
  have tap (p b) := (h.capital p).tap_rel o b one_pos h.nonneg h.short h.strength.limited
  refine c.silence (tendsto_const_nhds (x := 1)) ?_ _ _
    (.of_forall fun p => ⟨_,_, tap p false, tap p true⟩)
  exact (h.P.atTop_mul_const r.area_pos).congr fun p => by
    rw [mul_one, (h.arena p).prime]; rfl

end Tint

/-! ### Varying temperature through a spot -/

section Variable
variable {I : Type} {X : I → Geo finiteKit} {U : UFrame I}
    {L : I → Lab finiteKit} {Z : Type} [MetricSpace Z]

lemma reads_temp {w : Watch U X} (h : w.Valid) {g : Scape X L Z} (b : g.Good U)
    {t : Probes L} {σ}
    (good : ∀ i, (t i).Good)
    (speed : ∀ i, dist (Tone.state (X i) (t i)) 0 ≤ σ)
    {a : I → ℝ} {s} (ha : ∀ i, 0 ≤ a i) (lim : Tendsto a U.f (𝓝 s))
    (x : Z) :
    Tendsto (fun i => w.K (fun j => a j • t j) i (g.pt i x) -
        w.K (fun j => a j • t j) i (g.pt i g.o)) U.f
      (𝓝 (w.J g (fun j => s • t j) x)) := by
  have hs := ge_of_tendsto' lim ha
  have calm : Calm U X (fun j => s • t j) := by
    refine ⟨s * σ, .of_forall fun i => ?_⟩
    obtain ⟨cone,_⟩ := h.ok i
    rw [Tone.state_smul _ (good i) hs, dist_dilate_zero _ hs]
    exact mul_le_mul_of_nonneg_left (speed i) hs
  have e := h.reads b calm g.o x
  rw [show w.J g (fun j => s • t j) g.o = 0 from
      (tendsto_const_nhds.congr (fun _ => (sub_self _).symm)).limUnder_eq, sub_zero] at e
  apply e.congr_dist
  have d := (b.metric x g.o).mul (((tendsto_const_nhds (x := s)).sub lim).abs.mul_const σ)
  rw [sub_self, abs_zero, zero_mul, mul_zero] at d
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) d
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
  rw [Real.dist_eq, sub_sub_sub_comm]
  refine le_trans (law.J_mixed ..) (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  rw [Tone.state_smul _ (good i) hs, Tone.state_smul _ (good i) (ha i),
    dist_dilate_dilate _ hs (ha i)]
  exact mul_le_mul_of_nonneg_left (speed i) (abs_nonneg _)

end Variable

lemma Tint.transfer {o : Bool} {t : Brush T (T.reg · a)} {M : ℝ} {r : Ribbon T.music}
    {f : Age B.C.base.G} (h : Tint Y o t M r f)
    {w v z} (focus : Y.stage.Focus r w v) (pitch : Y.stage.Pitch v z) (x) :
    Y.face o w (Y.faceProbe r t (min 1 (Age.u z) * f z)) x =
      min 1 (Age.u z) * Y.leg o v (Y.legProbe t (f z)) x := by
  -- Temperatures indexed by the leg; pull back to the face.
  let ℓ (j : Y.stage.LegIx) := Y.stage.blur j.1 j.2
  let k (j : Y.stage.LegIx) := min 1 (Age.u (ℓ j))
  let mark (j : Y.stage.LegIx) := t j.1.2 (Y.stage.record j.1 j.2)
  have tf : Tendsto (fun j => f (ℓ j)) v.f (𝓝 (f z)) :=
    (h.cont.tendsto z).comp pitch
  have tk : Tendsto k v.f (𝓝 (min 1 (Age.u z))) := by
    apply tendsto_const_nhds.min
    exact (Age.continuous_u.tendsto z).comp pitch
  have non (j) : 0 ≤ k j * f (ℓ j) :=
    mul_nonneg (le_min zero_le_one (Age.u_pos _).le) (h.nonneg _)
  have leg := reads_temp (h.stage.leg o v).watch ((h.forest.over v).metric a) (t := mark)
    (fun j => h.strength.good _ _) (fun j => h.strength.limited.speed _ _)
    (fun j => h.nonneg (ℓ j)) tf x
  have face := reads_temp (h.stage.ray o one_pos w).watch ((h.forest.over w).metric a)
    (t := fun j => mark (Y.stage.focus r j))
    (fun j => h.strength.good _ _) (fun j => h.strength.limited.speed _ _)
    (fun j => non (Y.stage.focus r j)) ((tk.mul tf).comp focus) x
  refine sub_eq_zero.mp (tendsto_nhds_unique (face.sub ((tk.mul leg).comp focus)) ?_)
  obtain ⟨_,_,c⟩ := h.clear
  refine (c.spot_zero (h.silence x (Y.g.o a)) w).congr fun j => ?_
  simp only [signal, Window.obs, one_mul, ← mul_smul, Function.comp_apply]
  rw [mul_sub]
  exact sub_sub_sub_comm _ _ _ _

/-! ## Compact listener budget -/

lemma Ink.listen {t : ℕ → Brush T (T.reg · a)} {α : ℝ} (h : Ink Y t α)
    (o : Bool) (r : Ribbon T.music) (v) (hv : 0 < v) :
    ∃ k, ∀ᶠ p in Y.U.f, Listens (waves Y o (note t) (some r) p)
      (((Y.A p).G o).d a) ((impact Y o t α).d p) 0 (step Y α p) v k := by
  refine ⟨4 * Real.sqrt (1 / (α⁻¹ * r.area * v)), ?_⟩
  filter_upwards [(h.clear o (some r)).effort] with p hp
  have hm : α⁻¹ * r.area ≤ (window Y (some r) p).mass * step Y α p := by
    rw [window, Venue.window, ← (h.arena p).prime]
    dsimp
    rw [mul_right_comm (Y.A p).s.P]
    exact mul_le_mul_of_nonneg_right (h.lower p) r.area_pos.le
  have pos := mul_pos (inv_pos.mpr h.pos) r.area_pos
  intro y hy z hz x x'
  have e := hp.listens (h.buy o p).pays (h.step_pos p) hv y hy z hz x x'
  have d := mul_pos (pos.trans_le hm) hv
  refine e.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (one_div_le_one_div_of_le
      (mul_pos pos hv) (mul_le_mul_of_nonneg_right hm hv.le))) (by norm_num)
  · exact nonneg_of_mul_nonneg_right ((hp.quiet.nonneg y z).trans e) (by positivity)

lemma Ink.axis {t : ℕ → Brush T (T.reg · a)} {α : ℝ} (h : Ink Y t α) (o : Bool) :
    Y.AzureArm o t α where
  tends := h.rep o
  lip := h.lip o
  concave := h.concave o
  prox := h.prox o
  agrees := h.agrees o
  saturated s w := (h.saturated o s w).ge
  front s w := (h.front o s w).ge
  compact {l} g f w s t' := by
    have := h.rich
    refine h.transfer o ?_ w fun v => h.glow o g v s t'
    cases f with
    | none => exact h.front_silence o _ _
    | some r =>
        refine (h.clear o (some r)).audible.on_line (h.good o) (h.listen o r) l
          g.metric (fun x y => ?_) g.level g.fixed t' s
        rw [impact]; dsimp
        rw [← sub_div, g.gain, mul_div_cancel_left₀ _ h.pos.ne', one_mul]

theorem blue : Blue := by
  intro K _ _ _ n m B S T Y h
  refine ⟨fun {_} o {_ _} ha e => Ink.axis ⟨h, e, ha⟩ o, peak h, ?_⟩
  intro a o t z s M e hs
  constructor
  · let r : Ribbon T.music := ⟨z.1.toAdd - 1, z.1.toAdd + 1, by linarith, z.2⟩
    obtain ⟨_, _, c⟩ := pick h e hs (r := r) ⟨⟨sub_one_lt _, lt_add_one _⟩, rfl⟩
    exact c.strength
  · intro r w v hz focus pitch x
    obtain ⟨_, rfl, c⟩ := pick h e hs hz
    exact c.transfer focus pitch x

end Cyan
end OAI.NumberTheory.Langlands.BlochKato.SR
