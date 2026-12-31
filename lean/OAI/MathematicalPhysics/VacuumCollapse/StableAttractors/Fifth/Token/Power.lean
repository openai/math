module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Readout
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd

/-!
# Token calibration, part 2: graded inversion

See `Readout` for the linear laws (before calibration),
multiplier approximation and construction of a slow reciprocal `R`.
Definitions (including the internal calibration prescription)
are in `Correction`.

* `equation`, `unique`: the internally chosen power solution.
  Iterate (`stage`), pass to a power limit and reconstruct.
  The analytic translation and blank-cell properties iterate as
  well and pass to the limit.
* `calibrated` and `compose`: composing now with the payload
  preparation gives the desired linear laws and nominal prescription.
* Finally actual programming: deliver up to high precision with a
  certificate.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Price

open Scale
open Ep (K)
open Dac (Low M SharpLF)

/-! ## Profile estimates -/

variable {d c c' : ℝ} {F G : ℋ Scalar}

namespace Target

private theorem times (h : Target d 0 F) (h' : Target d c G) : Target d c (F*G) :=
  (h.mul h').mono le_rfl (zero_add _).ge

private theorem sum (h : Target d c F) (h' : Target d c' G) :
    Target d (min c c') (F+G) :=
  (h.mono le_rfl (min_le_left ..)).add (h'.mono le_rfl (min_le_right ..))

private theorem diff (h : Target d c F) (h' : Target d c' G) :
    Target d (min c c') (F-G) :=
  (h.mono le_rfl (min_le_left ..)).sub (h'.mono le_rfl (min_le_right ..))

private theorem similar (h : Target d c F)
    {G' : ℋ Scalar} (he : K.Similar G G') :
    K.Similar (F*G) (F*G') := by
  intro y
  simp only [Pi.mul_apply, ← mul_sub]
  exact (h.pays y).modt.mul_negl (he y)

private theorem blank [Epoch] (h : Target d c F) {x : ℋ (X 3)} (hh : Blank G x) :
    Blank (F*G) x :=
  fun y hy => (h.pays y).modt.mul_negl (hh y hy)

end Target

/-! ## Iterating the calibration -/

variable [Epoch] [lad : Ladder] [Ep.SplitGood] {t : ℋ Token}
variable {x w : ℋ (X 3)} {k : PlotKind}

namespace Loaded
variable (H : Loaded t)
include H

variable {Y Z : ℋ Scalar}

/-- Contraction gain: `step` cancels the principal multiplier. -/
theorem gain (F : ℋ Scalar)
    (hY : Target band c Y) (hZ : Target band c' Z) {p : ℝ} (h : K.Pays p (Y-Z)) :
    K.Pays (p + stepSize) (t.step F Y - t.step F Z) := by
  have b := H.multiplier_error ((hY.diff hZ).renew h)
  have e := b.of_similar (.sub .refl (H.sub hY.pays hZ.pays))
  suffices h : K.Pays (p + stepSize) (t.R * (t.m * (Y-Z) - (t.T Y - t.T Z))) by
    apply h.congr
    evt []
    rw [step, step, ← mul_sub, add_sub_add_left_eq_sub, mul_sub t.m, sub_sub_sub_comm]
  exact fun x => ((H.reciprocal_target.pays x).mul (e x)).mono (by price)

theorem step_add (F G : ℋ Scalar) (hY : Target band c Y) (hZ : Target band c' Z) :
    K.Similar (t.step (F+G) (Y+Z)) (t.step F Y + t.step G Z) := by
  simp only [step, ← mul_add]
  refine H.reciprocal_target.similar ?_
  refine (Similar.refl.add (Similar.refl.sub (H.add hY.pays hZ.pays))).congr (Ev.all rfl) ?_
  evt []
  rw [mul_add]
  abel

theorem step_smul (F : ℋ Scalar) (hY : Target band c Y) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (t.step (z • F) (z • Y)) (z • t.step F Y) := by
  simp only [step, ← mul_smul_comm]
  refine H.reciprocal_target.similar ?_
  simp only [smul_add, smul_sub, mul_smul_comm]
  exact .add .refl (.sub .refl (H.smul hY.pays hz))

theorem stage_target (hd : 0 ≤ d) (hle : d ≤ band) (hF : Target d c F) (n : ℕ) :
    Target d c (t.stage F n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    exact (H.reciprocal_target.mono hd le_rfl).times (hF.add
      (((H.multiplier.mono hd le_rfl).times ih).sub (H.target hd hle ih)))

theorem stage_band (hF : Target band c F) (n : ℕ) :
    Target band c (t.stage F n) :=
  H.stage_target band_nonneg le_rfl hF n

theorem stage_blank (hF : Target band c F) (h : Blank F x) (n : ℕ) :
    Blank (t.stage F n) x := by
  induction n with
  | zero => exact fun _ _ => .zero
  | succ n ih =>
    exact H.reciprocal_target.blank fun y hy => (h y hy).add
      ((H.multiplier.blank ih y hy).sub (H.blank (H.stage_band hF n).pays (ih.at' hy)))

theorem stage_travel (hs : Shift k w) {F : ℋ (ℝ → Scalar)}
    (hF : ∀ z : ℋ ℝ, K.PlotDom k z → Target band c (F z))
    (h : K.Plots k (fun z x => F z (x + z • w))) (n : ℕ) :
    K.Plots k (fun z x => t.stage (F z) n (x + z • w)) := by
  induction n with
  | zero => exact fun _ => .zero
  | succ n ih =>
    have g := H.travel hs (fun z hz => H.stage_band (hF z hz) n) ih
    exact fun x => (hs.travel H.reciprocal_target x).mul ((h x).add
      (((hs.travel H.multiplier x).mul (ih x)).sub (g x)))

theorem stage_step (hF : Target band c F) (n : ℕ) :
    K.Pays (c + n*stepSize) (t.stage F (n+1) - t.stage F n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact (H.stage_band hF _).pays.sub (H.stage_band hF _).pays
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact H.gain F (H.stage_band hF _) (H.stage_band hF _) ih

end Loaded

/-! ## Taking a power limit

Normalize by a rough input amplitude for the universal limit selector:
it needs a decay modulus, yet the construction must work at every cost.
`interim`: approximation, initially in value only. All iterates are
sharp symbols, so universal reconstruction can restore this regularity.
-/

omit lad [Ep.SplitGood] in
theorem step_pos : 0 < stepSize := div_pos (Epoch.tiny_pos _) (by norm_num)

omit lad [Ep.SplitGood] in
theorem step_many (c p : ℝ) : ∃ n : ℕ, p ≤ c + n*stepSize := by
  simpa only [nsmul_eq_mul, sub_le_iff_le_add'] using Archimedean.arch (p-c) step_pos

namespace Loaded
open scoped Dominance
variable (H : Loaded t)
include H

theorem interim (hF : Target band c F) (n : ℕ) :
    K.Pays (min 0 c + n*stepSize) (t.provisional F - t.stage F n) := by
  intro x
  obtain ⟨s, _, le, hs, h⟩ := Bd.breadth hF.pays
  change K.Mag s (amplitude F) at hs
  let u : ℋ (ℕ → ℂ) := fun j => (amplitude F)⁻¹ • t.stage F j x
  have step (j : ℕ) : K.Bd (cadence j) (u (j+1) - u j) := by
    have h' : K.Pays (-s) F := fun x => (h x).mono (neg_neg s).ge
    have b := H.stage_step (hF.renew h') j x
    simp only [u, ← smul_sub]
    exact (hs.lo.inv.smul b).mono (by unfold cadence; price)
  have anti : Antitone cadence :=
    fun _ _ le => neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) step_pos.le)
  have d : K.Bd (cadence n) ((K.ball ℂ).iterLimit cadence u - u n) :=
    (K.isSat_ball ℂ).iterLimit_step anti step n
  refine ((hs.bd.smul d).mono (by unfold cadence; price only [le])).congr ?_
  evt [hs.lo.ne_zero] with hn
  rw [smul_sub, show u n = (amplitude F)⁻¹ • t.stage F n x from rfl, smul_inv_smul₀ hn]
  rfl

theorem reconstruct (hd : 0 ≤ d) (hle : d ≤ band) (hF : Target d c F) (x : ℋ (X 3)) :
    K.Sym d (-c) (t.prepared F) x ∧ K.Negl (t.prepared F x - t.provisional F x) := by
  refine recon_of_approx (d₀ := 0) (by price) (by norm_num) (fun a => ?_)
  obtain ⟨n, hn⟩ := step_many (min 0 c) (-a)
  exact ⟨_, fun y _ => ⟨H.stage_target hd hle hF n y,
    (H.interim (hF.mono hle le_rfl) n y).mono (by price)⟩⟩

theorem prep_target (hd : 0 ≤ d) (hle : d ≤ band) (hF : Target d c F) :
    Target d c (t.prepared F) := fun x => (H.reconstruct hd hle hF x).1

theorem prep_band (hF : Target band c F) :
    Target band c (t.prepared F) := H.prep_target band_nonneg le_rfl hF

theorem prep_approx (hF : Target band c F) (n : ℕ) :
    K.Pays (min 0 c + n*stepSize) (t.prepared F - t.stage F n) :=
  (H.interim hF n).of_similar (.sub
    (.symm fun x => (H.reconstruct band_nonneg le_rfl hF x).2) .refl)

theorem prep_blank (hF : Target band c F) (h : Blank F x) : Blank (t.prepared F) x := by
  intro y hy a
  obtain ⟨n, hn⟩ := step_many (min 0 c) (-a)
  exact ((H.prep_approx hF n y |>.mono (by price)).add (H.stage_blank hF h n y hy a)).congr
    (Ev.all (sub_add_cancel _ _))

theorem prep_travel (hs : Shift k w) {F : ℋ (ℝ → Scalar)}
    (hF : ∀ z : ℋ ℝ, K.PlotDom k z → Target band c (F z))
    (h : K.Plots k (fun z x => F z (x + z • w))) :
    K.Plots k (fun z x => t.prepared (F z) (x + z • w)) := by
  intro x
  refine .of_approx fun a => ?_
  obtain ⟨n, hn⟩ := step_many (min 0 c) (-a)
  exact ⟨_, H.stage_travel hs hF h n x, fun z hz =>
    (H.prep_approx (hF z hz) n _).mono (by price)⟩

/-- Calibration equation: the internal choice solves through all powers,
by the contraction gain and finite-stage approximation. -/
theorem equation (hF : Target band c F) :
    K.Similar (t.prepared F) (t.step F (t.prepared F)) := by
  refine Vanish.of_pays fun a => ?_
  obtain ⟨n, hn⟩ := step_many (min 0 c) a
  have d := H.gain F (H.prep_band hF) (H.stage_band hF n) (H.prep_approx hF n)
  have e := H.prep_approx hF (n+1)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at e
  exact ((e.sub d).mono (by price)).congr (Ev.all (sub_sub_sub_cancel_right ..))

/-- Read the equation near the center (and use invariance under epoch shift).
If payload supported in the ball, use locality for the exterior. -/
theorem calibrated (i : ℋ ℤ) (hF : Target band c F)
    (h : Ev (‖x‖ ≤ t.radius) ∨ Local t F) :
    K.Negl (t.out.pos (t.linear 0 i F) x - F x) := by
  have b := (H.prep_band hF).pays
  refine ((H.nominal i b x).add (show K.Negl (t.T (t.prepared F) x - F x) from ?_)).congr
    (Ev.all (sub_add_sub_cancel ..))
  by_cases hx : Ev (‖x‖ ≤ 2*t.radius)
  · apply (H.multiplier.similar (H.equation hF) x).congr
    evt [H.reciprocal hx] with h
    simp only [step, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ← mul_assoc, h, one_mul]
    abel
  rcases h with h | h
  · exact (hx (h.mono fun h => by linarith only [h, norm_nonneg x])).elim
  have e : Blank F x := by
    refine fun y hy => h y ?_
    have hr : Ev (0 < t.radius) := H.positive
    have lo : K.Lo 0 t.radius := H.radius.lo
    have d : Ev (‖y-x‖ < t.radius) := by dominance only [lo, hr, hy]
    evt [Ev.not_iff.mpr hx, d] with hx d
    rw [norm_sub_rev] at d
    linarith only [hx, d, norm_sub_norm_le x y]
  exact (H.blank b (H.prep_blank hF e)).sub e.center

/-! ### Linearity of the prescription -/

theorem unique (hF : Target band c F) (hG : Target band c' G)
    (h : K.Similar G (t.step F G)) :
    K.Similar (t.prepared F) G := by
  have e := (H.equation hF).sub h
  have s := H.prep_band hF
  refine Vanish.of_pays fun a => ?_
  rw [← neg_neg a]
  refine arch_back (fun b => K.Pays (-b) (t.prepared F - G)) step_pos (-min c c')
    (fun b hb => (pays_sub s.pays hG.pays).mono (by price)) fun b _ ih => ?_
  exact ((H.gain F s hG ih).of_similar e.symm).mono (by price)

theorem prep_add (hF : Target band c F) (hG : Target band c' G) :
    K.Similar (t.prepared (F+G)) (t.prepared F + t.prepared G) := by
  have u := H.prep_band hF
  have v := H.prep_band hG
  exact H.unique (hF.sum hG) (u.sum v)
    (((H.equation hF).add (H.equation hG)).trans (H.step_add F G u v).symm)

theorem prep_smul (hF : Target band c F) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (t.prepared (z • F)) (z • t.prepared F) := by
  obtain ⟨a, b⟩ := hz
  have u := H.prep_band hF
  exact H.unique (hF.smul b) (u.smul b)
    (((H.equation hF).smul b.modt).trans (H.step_smul F u b.modt).symm)

end Loaded

/-! ## Composition -/

variable {v : ℝ} {f : ℋ LF}
variable {s : ℋ Socket} {A : ℋ (Mat 3)} {r : ℝ} {op : ℋ Op}

omit lad [Ep.SplitGood] in
private theorem LinearLaw.respect (h : LinearLaw s A r op)
    (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ)
    (hF : Target band c F) (hG : Target band c' G) (e : K.Similar F G) :
    K.Similar (op f i F) (op f i G) := by
  have d := hF.diff hG
  have b := h.add hv hf i d hG
  simp only [sub_add_cancel] at b
  refine b.trans ?_
  have z : K.Vanish (op f i (F-G)) := Vanish.of_pays fun p =>
    (h.fit hv hf i band_nonneg le_rfl
      (d.renew (e.vanish.pays (p+1-r)))).rapid.pays.mono (by price)
  intro x
  simp only [add_sub_cancel_right]
  exact z x

namespace Loaded
variable (H : Loaded t)
include H

theorem prep_plot {F : ℋ (ℝ → Scalar)}
    (hF : ∀ z : ℋ ℝ, K.PlotDom k z → Target band c (F z))
    (h : K.Plots k F) :
    K.Plots k (fun z => t.prepared (F z)) := by
  have p := H.prep_travel (.inl (Ev.all rfl)) hF
  simp only [smul_zero, add_zero] at p
  exact p h

/-- The linear laws still hold if we run the calibration prescription first. -/
theorem compose (h : LinearLaw s A r op) :
    LinearLaw s A r (fun f i F => op f i (t.prepared F)) where
  fit hv hf i _ _ hd le _ hF := h.fit hv hf i hd le (H.prep_target hd le hF)
  add hv hf i _ _ _ _ hF hG :=
    (h.respect hv hf i (H.prep_band (hF.sum hG))
      ((H.prep_band hF).sum (H.prep_band hG)) (H.prep_add hF hG)).trans
        (h.add hv hf i (H.prep_band hF) (H.prep_band hG))
  smul hv hf i _ _ hF _ hz := by
    obtain ⟨a, b⟩ := hz
    exact (h.respect hv hf i (H.prep_band (hF.smul b))
      ((H.prep_band hF).smul b) (H.prep_smul hF b.modt)).trans
        (h.smul hv hf i (H.prep_band hF) b.modt)
  sync hv hf hf' _ he i hi _ _ hF := h.sync hv hf hf' he i hi (H.prep_band hF)
  local_zero hv hf i _ _ hF x hx := h.local_zero hv hf i (H.prep_band hF) x (H.prep_blank hF hx)
  plot hv _ _ hf hp i _ _ hF he :=
    h.plot hv hf hp i (fun z hz => H.prep_band (hF z hz)) (H.prep_plot hF he)
  translate hv _ hf hp i _ _ hF w hw he :=
    h.translate hv hf hp i (fun z hz => H.prep_band (hF z hz)) w hw
      (H.prep_travel (.inr ⟨rfl, hw.mono hv.1⟩) hF he)

end Loaded

/-! ## Programming and actual delivery -/

@[expose] def encoded [Cur] (t : Token) (F : ℤ → Scalar) (j : ℤ) : Scalar :=
  t.encode (F ((j + ticks) % Ep.B))

namespace Loaded
variable (H : Loaded t)
include H

omit lad [Ep.SplitGood] in
theorem live_out : Live t.out :=
  H.installed.gives (H.pass.build.wiring.mono fun h => h.output (Multiset.mem_singleton_self _))

omit lad [Ep.SplitGood] in
theorem live_leaf [Ep.Designed] : Live t.leaf := by
  evt [H.pass.chain.build.wiring, H.line.installed, Ep.design_ok.wired] with h hi hw
  obtain ⟨g, hg, hs⟩ := Layout.mem_takes.mp (h.input (Multiset.mem_singleton_self _))
  rw [← hw.balance]
  exact Layout.mem_takes.mpr ⟨g, Multiset.mem_of_le hi hg, hs⟩

theorem payload (h : Target band minimum F) : Dac.Payload (t.encode F) := by
  have g : Target M 0 (t.encode F) :=
    (H.load_target (H.prep_band h)).mono band_M (by price)
  intro x
  simpa only [neg_zero] using g x

section
variable {F : ℋ (ℤ → Scalar)} (data : ∀ i : ℋ ℤ, Target band minimum (F i))
include data

theorem works : Dac.Works t.dac t.leaf (Dac.token t.dacRegion t.leafId) (t.encoded F)
    (Dac.program t.dacRegion t.leafId (t.encoded F)) :=
  H.dac.works _ (fun _ => H.payload (data _))

variable [Ep.Designed]

theorem cert : Cert t.layout (t.program F) := by
  have ho : Ev (¬ t.out.Osc) := by
    evt [H.pass.uncut] with he
    simp [Socket.Osc, he]
  exact .union H.installed (H.works data).cert (H.line.cert ho)

/-- Leaf replacement. DAC accuracy nearly survives the gain line (even through full
nonlinear steps); comparison with the *linear* token is to lower accuracy. -/
theorem delivery {r : ℋ Run} (hr : HasSupply t.layout (t.program F) r) :
    Delivery t F r := by
  -- Assembly
  have dac : HasSupply t.dac (Dac.program t.dacRegion t.leafId (t.encoded F)) r :=
    hr.sub (Ev.all le_self_add) .left
  have line : HasSupply t.line.layout t.line.program r :=
    hr.sub (Ev.all le_add_self) (.right H.installed)
  have join := hr.exec.join H.live_leaf (Ev.all (by simp [Socket.Open, leaf, Dac.output]))
  have raw := hr.exec.take H.live_leaf
  have allowed (i : ℋ ℤ) : Relay.Allowed Relay.topCap (r.take t.leaf i) :=
    (raw i).safe.mono le_rfl (by price only)
  have sent (i : ℋ ℤ) : K.TrSimilar (r.give t.out i)
      (t.line.send r.lf (i-ticks) (r.take t.leaf (i-ticks))) := by
    refine (H.line.sent line.bank (i-ticks)).congr ?_ (Ev.all rfl)
    evt []
    rw [show t.line.ticks = ticks from rfl, sub_add_cancel]
    rfl
  -- Leaf
  have sharp {v : ℝ} (hf : Dac.FullLF v r.lf) : SharpLF v r.lf :=
    hf.mono le_rfl le_rfl (by dsimp [Zone.lfcost]; price only)
  have driving {v : ℝ} (hv : Low v) (hf : Dac.FullLF v r.lf) (i : ℋ ℤ) :
      K.TrPays (100 * Ep.s) (r.take t.leaf (i - ticks) -
        fundamental (t.drive r.lf i (F (i % Ep.B)))) := by
    have h := (H.works data).matches_ hv dac hf (i-ticks)
    simp only [encoded, Int.emod_add_emod, sub_add_cancel] at h
    exact h.of_similar ((join.symm _).sub .refl)
  have drive {v : ℝ} (hv : Low v) (hf : Dac.FullLF v r.lf) (i : ℋ ℤ) :
      K.Rapid Relay.topCap (-gainBudget) (t.drive r.lf i (F (i % Ep.B))) :=
    (H.pre_top hv (sharp hf) i (H.prep_band (data _)).pays).mono le_rfl (by price only)
  refine ⟨line, ?_, driving, ?_, ?_⟩
  · -- Caps
    intro d hd hf
    have leaf := ((H.works data).caps hd dac hf).of_similar raw join.symm
    refine ⟨leaf, fun i => ?_⟩
    have b := hr.exec.give H.live_out i
    have take := (leaf (i-ticks)).safe
    rw [add_sub_cancel_right] at take
    have send := (H.line.transport (i-ticks)).safe (by price only [hd.1]) (by price only [hd.2])
      (.inl (by price only [hd.1])) (light (sharp hf))
      (take.mono le_rfl (by price only)) (Ev.all le_rfl)
    refine ⟨?_, b.real⟩
    rw [add_sub_cancel_right]
    exact (send.of_similar b.safe (sent i).symm).renew b.pays
  · -- Gain
    intro v hv hf i
    have g := ready hv (sharp hf)
    have d := (H.line.transport (i-ticks)).lip g g (allowed _)
      (safe_fundamental (drive hv hf i))
      (by simp only [sub_self]; exact fun _ _ => .zero)
      (driving hv hf i) (Ev.all le_rfl)
    exact (d.mono (by price only)).of_similar ((sent i).symm.sub .refl)
  · -- Linear
    intro v hv hf i p hp
    have hs : p ≤ Ep.s := by
      apply Ev.const_iff.mp
      evt [hp, H.pass.upper] with hp hu
      exact hp.trans hu
    have hi : Ev (p ≤ t.line.input.price) := by
      change Ev (p ≤ Dac.U + 4 * Ep.ε)
      evt []; price only [hs]
    have d := (H.line.transport (i-ticks)).approx (ready hv (sharp hf))
      (allowed _) (raw _).real
      (drive hv hf i) hi hp
      ((driving hv hf i).mono (by price only [hs]))
    exact d.of_similar ((sent i).symm.sub .refl)

end

/-- Installed supplier contract (including actual delivery). -/
theorem active [Ep.Designed] : Active t where
  pass := H.pass
  installed := H.installed
  chain := H.line
  linear := H.compose H.law_post
  drive := H.compose H.law_pre
  radius := H.radius
  positive := H.positive
  mask := H.unit_target
  support := H.support
  one := H.one
  provenance hv _ hf i _ _ hF :=
    H.provenance hv hf i (H.prep_band hF).pays
  nominal i _ _ hF _ hx := H.calibrated i hF (.inl hx)
  nominal_local i _ _ hF h _ := H.calibrated i hF (.inr h)
  cert h := H.cert h
  delivers h _ hr := H.delivery h hr

end Loaded

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
