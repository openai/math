module

public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Service
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# Earning K ribbons

Methods used in `Tie`.

* Conservation of vorticity yields lighting.
* `Gust`: along one temporal slit with cheap Catch data, interpolate
  velocity and pair prices.
* `Charge`: mixed-width ledger prices by filing at some cost, then
  improving via temporal slits. `Receipt`: the joint spatial-shift
  certificate buys slip; issue full ribbons.
* `Lunar`: waking the dwell sky, given cheap temporal rates again.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3

lemma frame_hasLineExtensionBound {S : MovingDomain.Sheet ST} {Y : ST → AsymptoticVector3}
    (h : S.OK) (hf : MovingDomain.HasLineExtensionBound S Y) :
    MovingDomain.HasLineExtensionBound S (MovingDomain.frame Y) := by
  have k := LineExtensionBound.pi_jetMax
    (fun i => (hf.cd h (0, asymptoticUnitVec i)).loan)
  refine LineExtensionBound.filed (k.matrix_of.transpose.congr (fun p hp => ?_))
  exact Matrix.ext (fun i j => MovingDomain.frame_apply
    ((hf.reg h).regAt (h.open_dom.mem_nhds hp)) i j)

/-!
## Vorticity on an epoch

Freeze the swept invariant (vorticity two-form pulled back to
label space) at epoch end. Thus if the motion is lit on one of
the skies, so is its vorticity, under qualitative filing hypotheses.
-/

section

abbrev swept (Y : ST → AsymptoticVector3) (q : ST) :=
  (MovingDomain.frame Y q)ᵀ * Geo.skew Y q * MovingDomain.frame Y q

variable {S K : Set ST} {Y h : ST → AsymptoticVector3}

lemma norm_skew (Y : ST → AsymptoticVector3) (q) :
    ‖Geo.skew Y q‖ = ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ :=
  (norm_axial_eq _).symm

lemma ink (e : MovingDomain.Euler S K Y h 0) : MovingDomain.Inside S K (Geo.skew Y) :=
  fun _ hp ne => e.inside hp (norm_pos_iff.mp ((norm_pos_iff.mpr ne).trans_eq (norm_skew _ _)))

lemma sweep (e : MovingDomain.Euler S K Y h 0) (q : ST) (b : 𝓡)
    (path : ∀ t ∈ uIcc b q.1, (t, q.2) ∈ S) :
    swept Y q = swept Y (b, q.2) := by
  have rep (p) (hp : p ∈ S) :
      swept Y p = (crossHat (MovingDomain.swirl Y (MovingDomain.dot Y) p))ᵀ :=
    Geo.skew_pull (e.move.vol p hp)
      (e.move.frame_swirl (e.reg.regAt (e.move.nhds hp)) hp).symm
  rw [rep q (path _ right_mem_uIcc), rep _ (path _ left_mem_uIcc),
      e.cauchy_free path (fun _ _ => MovingDomain.curlY_const 0)]

variable [EpochAPI]
variable {L : MovingDomain.Ledger AsymptoticVector3} {k : Sky AsymptoticVector3}

lemma season {a b stars} (ep : Epoch L a b stars)
    (e : MovingDomain.Euler S K Y h 0) (sub : L.dom ⊆ S)
    (file : MovingDomain.HasLineExtensionBound L Y)
      (charge : MovingDomain.HasLineExtensionBound L (Geo.skew Y))
    (hk : k ∈ stars) (lit : Lit k Y) :
    Lit k (Geo.skew Y) := by
  have fit := ep.fit hk
  have f := (frame_hasLineExtensionBound ep.ok.sheet file).loan
  have s : MovingDomain.HasLineExtensionBound L (swept Y) :=
    ((f.transpose.matMul charge.loan).matMul f).filed
  have stat : Lit k (fun q => swept Y (b, q.2)) :=
    (ep.static (s.slice ep.ok ep.stop)).2 _ hk
  have frame_light : Lit k (MovingDomain.frame Y) :=
    Lit.of_entry fun i j => (lit.dirDerivWithin_slice fit file (asymptoticUnitVec j)).apply i
  have adj := frame_light.adjugate
  refine ((adj.transpose.matMul stat).matMul adj).congr fit.stable (fun q hq => ?_)
  obtain ⟨ht, hx⟩ := ep.mk_mem.mp (fit.sub hq)
  have ss := sweep e q b fun _ hs => sub (ep.mk_mem.mpr
    ⟨ep.connected.uIcc_subset ep.stop ht hs, hx⟩)
  have vol := e.move.vol q (sub (fit.sub hq))
  beta_reduce
  rw [← ss, swept, ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul,
    Matrix.mul_adjugate, vol, one_smul, Matrix.transpose_one, one_mul,
    mul_assoc, Matrix.mul_adjugate, vol, one_smul, mul_one]

end

/-!
## Temporal gust under Catch

Velocity has a pair bound from Catch along the temporal slit.
Small Gronwall gives real control of the chords and their change
(`drift`). Interpolate to an analytic price (`Fare`) using
jet width strictly beyond slit speed, all along that slit; thus
temporal slip and velocity Lips price.

This parallels `PressureFeedback.Geo.Issued.drift`, but uses no spatial widths.
-/

/-- Temporal line. -/
structure Gust (S : Set ST) (Y : ST → AsymptoticVector3) (t w : 𝓡) (r P : ℝ) : Prop where
  open_S : IsOpen S
  reg : RegularOn Y S
  width : ‖w‖ < r
  pos : 0 ≤ P
  small : ‖w‖ * P < 1
  catchJets : ∀ z ∈ MovingDomain.slit, Geo.Catch Y (MovingDomain.fibre S (t + z * w)) (t + z * w) r P

namespace Gust
variable {S : Set ST} {Y : ST → AsymptoticVector3} {t w z : 𝓡} {r P : ℝ} {a b : AsymptoticVector3}
variable (g : Gust S Y t w r P)
variable (ha : ∀ z ∈ MovingDomain.slit, (t + z * w, a) ∈ S)
  (hb : ∀ z ∈ MovingDomain.slit, (t + z * w, b) ∈ S)

include g ha

lemma deriv (hz : z ∈ MovingDomain.slit) :
    HasDerivAt (fun z => Y (t + z * w, a)) (w • MovingDomain.dot Y (t + z * w, a)) z := by
  have e : HasDerivAt (fun z => t + z * w) w z := by
    simpa using ((hasDerivAt_id' z).mul_const w).const_add t
  exact (g.reg.regAt (g.open_S.mem_nhds (ha z hz))).hasDerivAt_dot.scomp z e

omit g in
lemma gleam {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : ST → E} {c : 𝓡}
    (reg : RegularOn f S) (hc : 1 < ‖c‖) (cw : ‖c‖ * ‖w‖ < r)
    (jet : ∀ z ∈ MovingDomain.slit, JetBound {v | ‖v‖ ≤ r} (fun s => f (s, a)) (t + z * w) P) :
    Geo.Gleam c (fun z => f (t + z * w, a)) :=
  Geo.Gleam.ray (g := fun s => f (s, a))
    (reg.comp (f := fun s => (s, a)) (S := {s | (s, a) ∈ S}) (by fun_prop) (fun _ h => h))
    ha jet hc ((norm_smul ..).trans_le cw.le)

lemma light {c} (hc : 1 < ‖c‖) (cw : ‖c‖ * ‖w‖ < r) :
    Geo.Gleam c (fun z => Y (t + z * w, a)) :=
  gleam ha g.reg hc cw fun z h => (g.catchJets _ h).position _ (ha z h)

lemma lightDot {c} (hc : 1 < ‖c‖) (cw : ‖c‖ * ‖w‖ < r) :
    Geo.Gleam c (fun z => MovingDomain.dot Y (t + z * w, a)) :=
  gleam ha (g.reg.cds_univ g.open_S [_]) hc cw fun z h => (g.catchJets _ h).velocity _ (ha z h)

lemma position : Fare (fun z => Y (t + z * w, a)) P :=
  have ⟨_, hc, cw⟩ := MovingDomain.exists_dilator g.width
  (g.light ha hc cw).fare fun z h => ((g.catchJets _ h).position _ (ha z h)).norm

abbrev chord (f : ST → AsymptoticVector3) (t w) (a b) (z) := f (t + z * w, a) - f (t + z * w, b)

include hb

lemma lips (hz : z ∈ MovingDomain.slit) :
    ‖chord (MovingDomain.dot Y) t w a b z‖ ≤ P * ‖chord Y t w a b z‖ :=
  ((g.catchJets _ hz).pair _ (ha _ hz) _ (hb _ hz)).norm

lemma drift (hz : z ∈ MovingDomain.slit) :
    let D := chord Y t w a b
    ‖D z‖ ≤ ‖D 0‖ ∧ ‖D z - D 0‖ ≤ (‖w‖ * P) * ‖D 0‖ := by
  intro D
  let V := chord (MovingDomain.dot Y) t w a b
  obtain ⟨c, hc, cw⟩ := MovingDomain.exists_dilator g.width
  have d : Geo.Gleam c D := (g.light ha hc cw).sub (g.light hb hc cw)
  have j := MovingDomain.ordConnected_slit.uIcc_subset MovingDomain.zero_mem_slit hz
  have pos := mul_nonneg (norm_nonneg w) g.pos
  have le : (‖w‖ * P) * ‖z - 0‖ ≤ ‖w‖ * P :=
    mul_le_of_le_one_right pos (by simpa using MovingDomain.norm_le_of_slit hz)
  obtain ⟨p, q⟩ := (d.reg.ni.mono j).small_gronwall (f' := fun x => w • V x)
    (fun _ h => by
      have hj := j h
      have hd := (g.deriv ha hj).sub (g.deriv hb hj)
      rw [← smul_sub] at hd
      exact hd.hasDerivWithinAt)
    (fun _ h => by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (g.lips ha hb (j h)) (norm_nonneg _))
    pos (le.trans_lt g.small)
  exact ⟨p, q.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

lemma keel : MovingDomain.Keel (chord Y t w a b) := by
  obtain ⟨_, hc, cw⟩ := MovingDomain.exists_dilator g.width
  have d := (g.light ha hc cw).sub (g.light hb hc cw)
  exact (Keel.const (chord Y t w a b 0)).perturb_rel
    ((d.sub (.const hc _)).fare fun _ h => (g.drift ha hb h).2) g.small

/-- Also used to price the transverse prongs. -/
lemma fare_bound {A : ℝ} (hp : 0 ≤ A) {c} {f : 𝓡 → AsymptoticVector3} (hf : Geo.Gleam c f)
    (hb' : ∀ z ∈ MovingDomain.slit, ‖f z‖ ≤ A * ‖chord Y t w a b z‖) :
    Fare f (A * ‖Y (t, a) - Y (t, b)‖) :=
  hf.fare fun _ h => (hb' _ h).trans <| mul_le_mul_of_nonneg_left
    (by simpa only [chord, zero_mul, add_zero] using (g.drift ha hb h).1) hp

lemma velocity : Fare (chord (MovingDomain.dot Y) t w a b) (P * ‖Y (t, a) - Y (t, b)‖) :=
  have ⟨_, hc, cw⟩ := MovingDomain.exists_dilator g.width
  g.fare_bound ha hb g.pos ((g.lightDot ha hc cw).sub (g.lightDot hb hc cw))
    fun _ => g.lips ha hb

end Gust

/-!
## Prices from Charge

Position price by spatial filing + temporal prices. Now file the
frame and its inverse, the velocity and its gradient, etc. by
differentiation and algebra (determinant one). Improve each with
the temporal prices again, or combine good prices directly.
-/

namespace Charge
variable {L : MovingDomain.Ledger AsymptoticVector3}
  {Y : ST → AsymptoticVector3} {r : 𝓡 → ℝ} {P C : ℝ}
variable (h : Charge L Y r P C)
include h

variable {t w : 𝓡}

lemma gust (ht : t ∈ L.clock.dom) (hw : w ∈ L.clock.width t) :
    Gust L.dom Y t w (r t) P where
  open_S := h.ok.open_dom
  reg := h.reg
  width := (h.ok.clock.norm_le ht hw).trans_lt (h.span _ ht)
  pos := h.pos
  small := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (h.ok.clock.norm_le ht hw) h.pos).trans_lt (h.small _ ht)
  catchJets _ haz := by
    have e := h.ok.clock.same_slit ht hw haz
    rw [← h.day _ ht _ e]
    exact h.catchJets _ (h.ok.clock.mem ht e)

lemma stay {a} (ha : (t, a) ∈ L.dom) (hw : w ∈ L.clock.width t) :
    ∀ z ∈ MovingDomain.slit, (t + z * w, a) ∈ L.dom :=
  fun _ hz => h.ok.time_mem ha (h.ok.clock.same_slit (h.ok.time ha) hw hz)

lemma position : MovingDomain.LineExtensionBound L Y P := by
  refine LineExtensionBound.of_slice h.ok h.pos h.reg.ni ?_
    (fun _ ha _ hw => (h.gust (h.ok.time ha) hw).position (h.stay ha hw))
  intro t ht
  obtain ⟨A, k⟩ := h.filed
  exact (LineExtensionBound.slice_of_cjet h.ok ht (le_max_left 0 A) (h.reg.freeze t)
    fun _ hx => (k _ hx).mono (le_max_right ..)).filed

lemma earn {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {f : ST → E} {A} (hf : MovingDomain.HasLineExtensionBound L f) (pos : 0 ≤ A)
    (jet : ∀ q ∈ L.dom, JetBound {w | ‖w‖ ≤ r q.1} (fun s => f (s, q.2)) q.1 A) :
    MovingDomain.LineExtensionBound L f A := by
  apply hf.improve h.ok pos
  rintro ⟨t, a⟩ ha w hw
  have stay := h.stay ha hw
  have ht := h.ok.time ha
  obtain ⟨_, hc, cw⟩ := MovingDomain.exists_dilator (h.gust ht hw).width
  refine (Gust.gleam (P := A) stay (hf.reg h.ok.sheet) hc cw ?_).fare
    fun z hz => (jet _ (stay z hz)).norm
  intro z hz
  rw [← h.day _ ht _ (h.ok.clock.same_slit ht hw hz)]
  exact jet _ (stay z hz)

lemma velocity : MovingDomain.LineExtensionBound L (MovingDomain.dot Y) P :=
  h.earn (h.position.filed.cd h.ok.sheet _) h.pos fun _ hq =>
    (h.catchJets _ (h.ok.time hq)).velocity _ hq

lemma jac : MovingDomain.LineExtensionBound L (MovingDomain.frame Y) C := by
  refine h.earn (frame_hasLineExtensionBound h.ok.sheet h.position.filed)
    (zero_le_one.trans h.cost) ?_
  intro q hq
  have k := (h.catchJets _ (h.ok.time hq)).frame (q := q) hq (h.det _ hq)
  exact k.mono (h.bound _ hq)

lemma inv : MovingDomain.LineExtensionBound L (fun q => (MovingDomain.frame Y q)⁻¹) (C ^ 2) :=
  h.jac.inv_unit_det h.det

lemma accel : MovingDomain.LineExtensionBound L (MovingDomain.dot (MovingDomain.dot Y)) P :=
  h.earn (h.velocity.filed.cd h.ok.sheet _) h.pos fun _ hq =>
    (h.catchJets _ (h.ok.time hq)).accel _ hq

lemma grad : MovingDomain.LineExtensionBound L (Geo.strain Y) P :=
  h.earn ((frame_hasLineExtensionBound h.ok.sheet h.velocity.filed).loan.matMul h.inv).filed
    h.pos fun _ hq => (h.catchJets _ (h.ok.time hq)).grad _ hq

lemma curl : MovingDomain.LineExtensionBound L (Geo.skew Y) P :=
  h.grad.transpose.sub_same h.grad

lemma dotGrad : MovingDomain.LineExtensionBound L (MovingDomain.dot (Geo.strain Y)) P :=
  h.earn (h.grad.filed.cd h.ok.sheet _) h.pos fun _ hq =>
    (h.catchJets _ (h.ok.time hq)).dotGrad _ hq

end Charge

/-!
## Receipt: issuing ribbons
-/

namespace Receipt

variable {L : MovingDomain.Ledger AsymptoticVector3}
  {Y : ST → AsymptoticVector3} {r : 𝓡 → ℝ} {P C : ℝ}
variable (h : Receipt L Y r P C)
include h

lemma lips {G} (hg : P ≤ G) : L.Lips Y (MovingDomain.dot Y) G where
  nonneg := h.pos.trans hg
  fare {_ _ _} ha hb _ hw := ((h.gust (h.ok.time ha) hw).velocity
    (h.stay ha hw) (h.stay hb hw)).mono (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

lemma slip : L.Slip Y := by
  rintro t a b ha hb ⟨w, v⟩ (⟨(rfl : v = 0), hw⟩ | ⟨(rfl : w = 0), hv⟩)
  · simpa [Gust.chord] using
      (h.gust (h.ok.time ha) hw).keel (h.stay ha hw) (h.stay hb hw)
  · have lin := h.ok.linear (h.ok.time ha)
    -- Test on the spatial slit at a larger speed. The chord has a
    -- priori analytic price from the ledger. Sharpen by the real
    -- spatial joint-shift bound. On shrinking back down the variation
    -- is then strictly small relative to initial length (if nonzero).
    obtain ⟨c, hc, hcv⟩ := MovingDomain.cap_dilates lin _ hv
    let u (z : 𝓡) := Y (t, a + z • (c • v)) - Y (t, b + z • (c • v))
    have fare : Fare u P := (h.position.space_fare h.ok ha hcv).sub_same
      (h.position.space_fare h.ok hb hcv)
    have disc : BDisc u ‖u 0‖ := by
      refine ⟨fare.bdisc.tate, fun {z} hz => ?_⟩
      have k : ‖u z - u 0‖ ≤ ‖u 0‖ := by
        simpa [u] using h.joint t a b _ ha hb
          (MovingDomain.cap_move lin hcv (MovingDomain.slit_of_norm_lt hz))
      exact (sub_add_cancel (u z) (u 0)) ▸
        (IsUltrametricDist.norm_add_le_max ..).trans (max_le k le_rfl)
    have ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
    refine (Keel.of_bdisc disc (r := c⁻¹)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)).congr fun z _ => ?_
    simp [u, smul_smul, mul_right_comm c⁻¹ z c, ne]

lemma ribbon {G V} (hg : P ≤ G) (hv : C ^ 2 ≤ V) : Geo.Ribbon L Y G V :=
  ⟨h.position.mono hg, h.velocity.mono hg, h.accel.mono hg,
    h.grad.mono hg, h.dotGrad.mono hg, h.curl.mono hg,
    h.jac.mono ((le_self_pow₀ h.cost (by decide)).trans hv),
    h.inv.mono hv, h.slip⟩

end Receipt

/-!
## Dwell color from cheap temporal motion
-/

/-- Certificate for `Awake` in a purely temporal dwell color.
Dwell requires disc control through a prescribed radius where
available inside the period; here Catch buys *throughout* the
period a strictly larger temporal jet radius. -/
structure Lunar (k : Sky AsymptoticVector3) (S : Set ST)
    (Y : ST → AsymptoticVector3) (r B P : ℝ) : Prop where
  axis : k.axis = 0
  dwell : k.color.Dwell r
  speed : r < B
  pos : 0 ≤ P
  small : r * P < 1
  sub : k.box ⊆ S
  open_S : IsOpen S
  reg : RegularOn Y S
  catchJets : ∀ t ∈ k.color.period, Geo.Catch Y (MovingDomain.fibre S t) t B P

namespace Lunar

variable {k : Sky AsymptoticVector3} {S : Set ST} {Y : ST → AsymptoticVector3} {r B P : ℝ}
variable (h : Lunar k S Y r B P)
include h

/-- For a regularly defined function available at a uniform
analytic price (may depend on launch time) along each tested slit. -/
lemma glow {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {f : 𝓡 → E} (reg : RegularOn f k.color.period) {C : 𝓡 → ℝ}
    (fare : ∀ t w, Gust S Y t w B P →
      (∀ x ∈ k.dom, ∀ z ∈ MovingDomain.slit, (t + z * w, x) ∈ S) →
      Fare (fun z => f (t + z * w)) (C t))
    {d : 𝓡} (hd : ‖d‖ < k.color.width) :
    Glow (k.color.hue hd) (fun q => f q.1) := by
  refine (h.dwell.glow _ hd).mpr ⟨reg.ni, fun t w hw ht =>
    ⟨C t, MovingDomain.bdisc_iff_fare.mpr (fun u hu => ?_)⟩⟩
  have rate : ‖u * w‖ ≤ r := (norm_mul ..).trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) hu.le).trans hw)
  have m (z) (hz : z ∈ MovingDomain.slit) : t + z * (u * w) ∈ k.color.period := by
    rw [← mul_assoc]
    apply ht
    exact (norm_mul ..).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)).trans_lt hu)
  have g : Gust S Y t (u * w) B P :=
    ⟨h.open_S, h.reg, rate.trans_lt h.speed, h.pos,
      (mul_le_mul_of_nonneg_right rate h.pos).trans_lt h.small,
      fun z hz => h.catchJets _ (m z hz)⟩
  simpa only [mul_assoc, mul_left_comm u] using
    fare t _ g (fun _ hx z hz => h.sub ⟨m z hz, hx⟩)

lemma freeze {x} (hx : x ∈ k.dom) :
    RegularOn (fun t => Y (t, x)) k.color.period :=
  h.reg.comp (by fun_prop) (fun _ ht => h.sub ⟨ht, hx⟩)

lemma awake : Awake k Y where
  lit := by
    intro x hx d hd
    simp only [Sky.line, h.axis, smul_zero, add_zero]
    exact h.glow (h.freeze hx) (fun _ _ g m => g.position (m _ hx)) hd
  dist := by
    -- Soft distances via Keel. No thickness loss.
    refine ⟨1, zero_lt_one, fun δ hδ _ x hx y hy d hd => ?_⟩
    simp only [Sky.line, h.axis, smul_zero, add_zero]
    refine h.glow ((Plummer.regularOn_rad δ).comp ((h.freeze hx).sub (h.freeze hy))
      (fun _ _ => .inr hδ)) (C := fun t => (max ‖Y (t, x) - Y (t, y)‖ ‖δ‖)⁻¹) ?_ hd
    intro t w g m
    simpa only [Gust.chord, zero_mul, add_zero] using
      (g.keel (m _ hx) (m _ hy)).rad δ

end Lunar

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
