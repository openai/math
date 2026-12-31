module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- Negl.trans
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Lift to the tensor wave equation

We return from branch profile variables to fields (still in print
coordinates). First the calculus:
* `Zone.On.fixed`: intertwining the stencil actions at neighboring
  frozen momenta via a frequency translation. As a result, the
  action `T` composes (`Zone.On.compose`).
* Use a local WKB test at **any point** (`Port`) in the comoving
  tube. `Port.dem` demodulates there at frozen spacetime frequency.
  This field is slow enough to apply our full stencil
  (`Port.run_dem`) and identify its action with `T`. Differentiating
  in time corresponds exactly to `Route.diff` on profiles (`Port.pd_dem`).
  These two comparisons yield `leibniz`: a Leibniz rule for that
  derivative through an action.

Then the solution:

* We mask (clip in space, exit in time as the probe leaves the
  workspace). In the tube before the exit switch (`Day`), masking
  doesn't affect agreement in local tests: the profile already
  satisfies a tighter support condition (`Travels`).
* The demodulated branch profile solves the local evolution
  equation; lifting it gives the demodulation of the masked tensor.
  By `Patch.Fits.lift_model` that tensor is a `Pulse`; thus solves
  the wave equation. Moreover applying the velocity symbol to the
  lifted profile gives its time derivative.
* Project to real waves. `Port.beam_wave` etc.

Throughout, equations and support are modulo negligible errors.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive FastComplex EstAuto MatrixEst MatrixEntries Auto

attribute [-instance] instTopologicalSpaceMatrix -- as in Ground

variable [Epoch] {P : Probe} {t : ℋ ℝ} {m n d ℓ : ℝ}
variable {D : Labels} {x y k : ℋ (X 3)}
variable {ι μ ν : Type} [Fintype ι] [Fintype μ] [Fintype ν]

/-! ## Symbol products -/

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

lemma prod_congr_right {N : ℕ} [Dim N]
    {a : ℋ (Z N → A)} {f g : ℋ (Z N → B)} {w : ℋ (Z N)}
    (ha : plan.S 0 a w d n m)
    (hf : ∀ z : ℋ (X N), plan.inBox 0 w (z, w.2) →
      K.Negl (f (z, w.2) - g (z, w.2))) :
    K.Negl (plan.prod 1 a f w - plan.prod 1 a g w) := by
  intro c
  simp only [← Plan.prod_sub_right]
  -- Right input is only used at momentum `w.2`.
  let r : ℋ (Z N → B) := fun v => f (v.1, w.2) - g (v.1, w.2)
  change K.Bd c (plan.prod 1 a r w)
  rw [← add_sub_cancel m c]
  exact plan.prod_bd unit_small (fun _ h => (ha.move h).bd)
    (fun _ h => hf _ ⟨h.1, (plan.inBox_refl _ w).2⟩ _)

variable {a : ℋ (Z3 → A)} {f : ℋ (Z3 → B)}

lemma Bound.prod [Ladder] (ha : Bound P t m a) (hf : Bound P t n f) :
    Bound P t (m + n) (plan.prod 1 a f) := fun _ hw =>
  plan.prod_bd unit_small (fun _ h => ha _ (hw.plan_move h)) (fun _ h => hf _ (hw.plan_move h))

end

lemma right_timed [Cur] (t : ℝ) (w : Z3) (r : X 3) :
    plan.right (timed t w) r = timed t (plan.right w r) := by
  unfold Plan.right timed
  refine Prod.ext ?_ rfl
  let v := plan.K.val ^ (-plan.d) • r
  change X.cons t w.1 + X.cons 0 v = X.cons t (w.1 + v)
  rw [← X.cons_add, add_zero]

lemma prod_frozen [Cur] {A B C : Type} [Join A B C] [AddCommMonoid C] [SMul ℂ C]
    (a : Z4 → A) (b : Z4 → B) (t : ℝ) :
    slice (plan.prod 1 a b) t = plan.prod 1 (slice a t) (slice b t) := by
  funext w
  simp only [slice, Plan.prod_eq, right_timed]
  rfl

/-! ## Frozen carrier -/

omit [Epoch] in
lemma osc_add (a b : ℝ) : osc a * osc b = osc (a + b) := by simp [osc, ← Complex.exp_add, mul_add]

namespace Auto
open scoped Est
omit [Epoch] in
@[scoped est] lemma osc_bd (r : ℋ ℝ) : K.Bd 0 (osc r) :=
  (K.const_bd (1 : ℝ)).mono_left (Ev.all (by simp [osc, Complex.norm_exp]))
end Auto
open scoped Auto

namespace Route
omit [Epoch] [Fintype ι]
variable (B : Route) (t : ℝ) (r : ℂ) (k : X 3) (f : PlaneV ι)

/-- On a slice, demodulate in space at fixed `k`; constant multiplier
`r` to allow e.g. the amplitude and a phase offset. -/
def fixed (w : Z3) :=
  (r * osc (B.Φ (t, B.label t w.1) - w.1 ⬝ᵥ k)) • f (B.label t w.1)

def baseAngle (y : X 3) := B.Φ (t, y) - B.x (t, y) ⬝ᵥ B.p (t, y)

/-- Express this envelope from a moving center: `pad` (with quadratic
chirp), modulated for the difference in momenta. -/
lemma fixed_eq (y : X 3) (h : B.Ok t) (w : Z3) :
    B.fixed t r k f w =
      (r * osc (B.baseAngle t y)) • plane (B.p (t, y) - k) w • B.pad t f (B.x (t, y)) w := by
  let v := w.1 - B.x (t, y)
  have hw : B.x (t, y) + v = w.1 := add_sub_cancel _ _
  have hl := h.shift y v
  rw [hw] at hl
  unfold fixed pad baseAngle
  have hp : plane (B.p (t, y) - k) w = osc (w.1 ⬝ᵥ (B.p (t, y) - k)) := rfl
  rw [hl, h.quad, hp]
  simp only [smul_smul, mul_assoc, osc_add, v, sub_dotProduct, dotProduct_sub]
  congr 3; abel

lemma fixed_pad (y : X 3) (h : B.Ok t) :
    B.fixed t (osc (-B.baseAngle t y)) (B.p (t, y)) f = B.pad t f (B.x (t, y)) := by
  funext w
  rw [B.fixed_eq _ _ _ _ y h]
  have hp : plane 0 w = 1 := by change osc (w.1 ⬝ᵥ (0 : X 3)) = _; rw [dotProduct_zero, osc_zero]
  simp [hp, osc_add, osc_zero]

end Route

section
variable [Ground] [Ladder]

/-- Symbol action on such an envelope intertwines with `T`, provided
the difference is slow enough. Indeed, `modulate` says modulation can
be pulled through the product by translating the momentum; at the
translated momentum the product gives `T`. -/
lemma Zone.On.fixed {r : ℋ ℂ} {a : ℋ (Sym3 ι μ)} {f : ℋ (PlaneV μ)}
    (h : D.On m f) (ha : Stamp P t n a) (ht : Safe P t)
    (hx : D.has ((route P).label t x))
    (hk : K.Bd (0.61*q) ((route P).p (t, (route P).label t x) - k)) (hr : K.Modt r) :
    K.Negl (plan.prod 1 a ((route P).fixed t r k f) (x, k) -
      (route P).fixed t r k ((route P).T t a f) (x, k)) := by
  let y : ℋ (X 3) := (route P).label t x
  let B : ℋ Route := route P
  have ht' := (ha.stencil (ht.cell (D.incl hx))).modulate (h.pad ht hx)
    unit_small (by plan_price) (by plan_price) hk (by plan_price)
  refine ((hr.mul (Auto.osc_bd (B.baseAngle t y)).modt).smul_negl_sub ht').congr ?_
  evt [ht.ok] with ok
  rw [funext ((route P).fixed_eq t r k f y ok), (route P).fixed_eq t _ _ _ y ok,
    plan.prod_smul_right]
  have hl : B.pad t (B.T t a f) (B.x (t, y)) (B.x (t, y), k) = B.T t a f y := ok.pad _ _
  simp only [Route.node, B, y, one_smul, sub_sub_cancel, ok.right] at hl ⊢
  rw [hl, Route.T, Route.node, ok.right]
  rfl

/-- Specialize to an envelope frozen at a nearby label `y`. -/
lemma Zone.On.fix_pad {a : ℋ (Sym3 ι μ)} {f : ℋ (PlaneV μ)}
    (h : D.On m f) (ha : Stamp P t n a) (ht : Safe P t) (hy : D.has y)
    (hx : K.Bd (-0.6*q) (x - (route P).x (t, y))) :
    K.Negl (plan.prod 1 a ((route P).pad t f ((route P).x (t, y))) (x, (route P).p (t, y)) -
      (route P).pad t ((route P).T t a f) ((route P).x (t, y)) (x, (route P).p (t, y))) := by
  have hw := ht.label_near hy hx
  have hk : K.Bd (0.61*q) ((route P).p (t, (route P).label t x) - (route P).p (t, y)) := by
    have h₁ := (ht.phase (D.incl hw)).close
    have h₂ := (ht.phase (D.incl hy)).close
    dsimp only at h₁ h₂
    vdom [h₁, h₂]
  exact (h.fixed ha ht hw hk (Auto.osc_bd (-((route P).baseAngle t y))).modt).congr
    (ht.ok.mono fun ok => by rw [Route.fixed_pad _ _ _ _ ok, Route.fixed_pad _ _ _ _ ok])

/-- Composition law on a slice. -/
lemma Zone.On.compose {a : ℋ (Sym3 ι μ)} {b : ℋ (Sym3 μ ν)} {f : ℋ (PlaneV ν)}
    (h : D.On m f) (ha : Stamp P t n a) (hb : Stamp P t d b) (ht : Safe P t) (hy : D.has y) :
    K.Negl ((route P).T t (plan.prod 1 a b) f y -
      (route P).T t a ((route P).T t b f) y) := by
  have hw := ht.cell (D.incl hy)
  have ha' := ha.stencil hw
  have h₁ := (ha'.mono (by price) le_rfl le_rfl).assoc
    ((hb.stencil hw).mono (by price) le_rfl le_rfl) (h.pad ht hy)
    unit_small (by plan_price) (by plan_price) (fun _ _ _ => (Matrix.mulVec_mulVec ..).symm)
  simp only [Route.T]
  exact h₁.trans (prod_congr_right ha'
    (fun _ hr => h.fix_pad hb ht hy (hr.fst.mono (by plan_price))))

end

/-! ## Fields -/

lemma Station.move [Ladder] [Ground] (st : Station P t ℓ) {u : ℋ ℝ}
    (hu : K.Bd (-0.03*q) (u - t)) : Station P u ℓ := by
  refine ⟨⟨st.lower, st.upper, ?_⟩, st.safe.move hu⟩
  have h : K.Mag 0 (Real.exp (u - t)) := by
    have ho : ordinary.Dom (u - t) 1 := by vdom [hu]
    simpa only [sub_self, mul_zero] using (Geometry.start ho).exp
  simpa only [← Real.exp_add, add_sub_cancel, add_zero] using st.exp.mul h

/-- Cost of the field amplitude, up to `±slack`. -/
@[price_unfold] def weight (ℓ : ℝ) := q / 2 + (s - 1/2) * (q - ℓ)

lemma Station.amplitude [Ground] [Ladder] (st : Station P t ℓ) :
    K.Sym slack (weight ℓ + slack) (route P).amplitude t := by
  unfold Route.amplitude
  estonly [st.safe.reg.jac, st.safe.reg.time, st.exp.bd]

lemma Station.amplitude_lo [Ground] (st : Station P t ℓ) :
    K.Lo (weight ℓ + -slack) ((route P).amplitude t) :=
  (((K.pow_mag _).mul st.exp).lo.mul st.safe.reg.jacInv)

open Complex (I)

namespace Route

section
omit [Epoch]

lemma Ok.cancel {B : Route} {x : X 4} (h : B.Ok (x 0)) :
    B.pt (B.here x) = x := by simp [pt, here, h.right]

lemma Ok.cancel' {B : Route} {w : ZY} (h : B.Ok w.1) :
    B.here (B.pt w) = w := by simp [pt, here, h.left]

lemma pd_here {B : Route} {x : X 4} (h : B.Ok (x 0)) (hd : DifferentiableAt ℝ B.here x) :
    pd 0 B.here x = B.timeDir (B.here x) := by
  apply Prod.ext
  · refine (pd_clm 0 (ContinuousLinearMap.fst ..) hd).symm.trans ?_
    change pd 0 (fun x => x 0) x = 1
    apply PD.id.apply.eq.trans
    change (Pi.single 0 1 : X 4) 0 = _
    rw [Pi.single_eq_same]
  · have hw : B.pt (x 0, (B.here x).2) = x := h.cancel
    exact (pd_clm 0 (ContinuousLinearMap.snd ..) hd).symm.trans
      (hw ▸ h.dot (B.here x).2)

end

variable [Cur] (B : Route)

def factor (x : X 4) : ℂ := B.amplitude (x 0) * osc (B.phi x)

omit [Fintype ι] in
lemma field_eq (u : Profile ι) : B.field u = fun x => B.factor x • u (B.here x) := rfl

lemma amplitude_deriv {t : ℝ} (h : B.Ok t) (hj : DifferentiableAt ℝ B.jacAmp t) :
    HasDerivAt B.amplitude (B.amplitude t * (1 + B.rate t)) t := by
  convert! (((Real.hasDerivAt_exp t).const_mul (K.val ^ (q / 2))).mul hj.hasDerivAt) using 1
  unfold amplitude rate
  have := h.jac_ne
  field_simp

end Route

section
omit [Epoch]
variable {E F ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ρ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (E → F)} {a a' : ℋ E} {c : ρ → ℝ}

lemma asym_base (h : K.ASym c m f a) (he : Ev (a = a')) : K.ASym c m f a' := by
  refine ⟨fun n hn => ?_, fun w hw h' => (h.bound w hw h').congr
    (he.mono fun h => congrArg (pds w f) h)⟩
  evt [h.uc n hn, he] with ha e
  rwa [← e]

end

variable [Ladder]

/-- Point of the comoving tube (at a specified station level). -/
structure Port (P : Probe) (x : ℋ (X 4)) (ℓ : ℝ) : Prop extends Station P (x 0) ℓ where
  label : Y.has ((route P).here x).2

lemma Station.port [Ground] (st : Station P t ℓ) (hy : Y.has y) :
    Port P ((route P).pt (t, y)) ℓ :=
  ⟨st, Labels.congr hy (st.safe.ok.mono fun h => by rw [h.cancel'])⟩

namespace Port
variable [Ground] {a : ℋ (X 4)} (pt : Port P a ℓ)
include pt

lemma cancel : Ev ((route P).pt ((route P).here a) = a) :=
  pt.safe.ok.mono fun h => h.cancel

lemma phase : Route.Phase (route P) ((route P).here a) := pt.safe.phase pt.label

lemma here : K.Sym slack 0 (route P).here a :=
  asym_base pt.phase.here pt.cancel

lemma carrier : K.Sym ℓ 0 (fun x => osc ((route P).phi x)) a :=
  asym_base (pt.phase.carrier pt.toLevel) pt.cancel

lemma amp : K.Sym slack (weight ℓ + slack) (fun x : X 4 => ((route P).amplitude (x 0) : ℂ)) a := by
  exact (Zone.comp_sym ((Gauge.Drift.kid a).clm (ContinuousLinearMap.proj 0))
    pt.amplitude).clm Complex.ofRealCLM

lemma factor : K.Sym ℓ (weight ℓ + slack) (route P).factor a := by
  unfold Route.factor
  estonly [pt.carrier, pt.amp, pt.lower]

variable {u : ℋ (Profile ι)}

lemma label_pull (h : Joint Y (a 0) m u) :
    K.Sym mild m (fun x => u ((route P).here x)) a :=
  Zone.comp_sym (pt.here.drift.kpay (by price) (by price)) (h _ pt.label)

lemma field (h : Joint Y (a 0) m u) :
    K.Sym ℓ (weight ℓ + slack + m) ((route P).field u) a := by
  simp only [Route.field_eq]
  estonly [pt.factor, pt.label_pull h, pt.lower]

end Port

/-! ## Planar tests -/

variable {a b : ℋ (X 4)}

@[price_unfold] def lens : ℝ := 0.63*q

/-- Patch `spot` neighborhood. -/
def Spot (a b : ℋ (X 4)) : Prop := K.Bd (-lens) (b - a)

omit [Ladder] in
lemma Spot.refl : Spot a a := by unfold Spot; vdom []

omit [Ladder] in
lemma Spot.time (h : Spot a b) : K.Bd (-lens) (b 0 - a 0) := by
  exact (show K.Bd (-lens) (b - a) from h).coord 0

namespace Port
variable [Ground] (pt : Port P a ℓ)
include pt

lemma close (hb : Spot a b) : K.Bd (-0.6*q) (b - (route P).pt ((route P).here a)) :=
  ((show K.Bd (-lens) (b - a) from hb).mono (by price)).congr (pt.cancel.mono fun e => by rw [e])

lemma move (hb : Spot a b) : Port P b ℓ :=
  ⟨pt.toStation.move (hb.time.mono (by price)), Y.move pt.label
    (((pt.phase.move (pt.close hb)).1.snd).mono (by price))⟩

def τ (_ : Port P a ℓ) : ℋ ℝ := (route P).τ ((route P).here a)

def ξ (_ : Port P a ℓ) : ℋ (X 3) := (route P).p ((route P).here a)

lemma τ_bd : K.Bd q pt.τ := .of_dom pt.phase.τ.val

lemma cell : Cell P (a 0) (X.tail a, pt.ξ) := by
  have h := pt.safe.cell pt.label
  exact ⟨h.x.congr (pt.safe.ok.mono fun ok => by simp [Route.node, Route.here, ok.right]), h.k⟩

lemma lens_box : pt.patch.box (a, pt.ξ) := by
  simpa only [timed, X.cons_tail] using pt.box pt.cell

def lensPatch : Patch qScope := pt.patch.atBox pt.lens_box

lemma momentum (hb : Spot a b) : K.Bd (0.61*q) ((pt.move hb).ξ - pt.ξ) :=
  (pt.phase.move (pt.close hb)).2.mono (by price)

section
variable [Cur]

def tone (x : X 4) := osc (-(X.cons pt.τ pt.ξ ⬝ᵥ x))

def coef (x : X 4) :=
  (route P).amplitude (x 0) * osc ((route P).phi x - x ⬝ᵥ X.cons pt.τ pt.ξ)

/-- Field associated to a profile, demodulated at our point (`drop`). -/
def dem (u : Profile ι) : CF ι := fun x => pt.coef x • u ((route P).here x)

omit [Ground] [Fintype ι] in
lemma dem_eq (u : Profile ι) :
    pt.dem u = fun x => pt.tone x • (route P).field u x := by
  funext x
  rw [Route.field_eq, smul_smul]
  unfold dem coef tone Route.factor
  rw [mul_left_comm (osc _), osc_add, neg_add_eq_sub, dotProduct_comm _ x]

omit [Ground] [Fintype ι] in
lemma dem_fixed (u : Profile ι) (t : ℝ) :
    slice (fun w => pt.dem u w.1) t =
      (route P).fixed t ((route P).amplitude t * osc (-(t * pt.τ))) pt.ξ (part u t) := by
  funext w
  change pt.dem u (X.cons t w.1) = _
  have hd : X.cons t w.1 ⬝ᵥ X.cons pt.τ pt.ξ = t * pt.τ + w.1 ⬝ᵥ pt.ξ := by
    simp [dotProduct, Fin.sum_univ_succ]
  unfold dem coef Route.fixed Route.phi
  rw [hd, mul_assoc, osc_add]
  simp only [Route.here, X.cons_zero, X.tail_cons]
  rw [add_comm (t * pt.τ), sub_add_eq_sub_sub, neg_add_eq_sub]
  rfl

end

lemma coef_sym (hb : Spot a b) : K.Sym lens (weight ℓ + slack) pt.coef b := by
  have hlo : K.Sym bend 0 (fun x => osc ((route P).phi x - x ⬝ᵥ X.cons pt.τ pt.ξ)) b :=
    pt.phase.localize (pt.close hb)
  unfold coef
  estonly [hlo, (pt.move hb).amp]

lemma coef_lo : K.Lo (weight ℓ + -slack) (pt.coef a) :=
  Scale.Lo.of_norm (pt.amplitude_lo.norm.congr (by
    evt []; simp [coef, osc, Complex.norm_exp]))

variable {u : ℋ (Profile ι)}

lemma dem_sym (hb : Spot a b) (h : Joint Y (b 0) m u) :
    K.Sym lens (weight ℓ + slack + m) (pt.dem u) b := by
  unfold dem
  estonly [pt.coef_sym hb, (pt.move hb).label_pull h]

lemma pd_coef (hb : Spot a b) :
    Ev (pd 0 pt.coef b = pt.coef b * ((route P).loss ((route P).here b) - I * pt.τ)) := by
  let B : ℋ Route := route P
  have p := pt.move hb
  evt [p.safe.ok, p.safe.reg.jac.uc.diff le_top, p.amplitude.uc 1 le_top,
    (asym_base p.phase.phi p.cancel).uc 1 le_top] with ok hj ha hf
  have hd : fderiv ℝ B.amplitude (b 0) 1 = B.amplitude (b 0) * (1 + B.rate (b 0)) :=
    (B.amplitude_deriv ok hj).deriv
  have hf' : pd 0 B.phi b = B.τ (B.here b) := by
    have h : pd 0 B.phi (B.pt (B.here b)) = B.grad (B.here b) 0 := ok.grad _ _
    simpa only [B, ok.cancel, Route.grad, X.cons_zero] using h
  -- Differentiate amplitude and phase:
  -- `coef = amplitude * exp(I * (phi - x • k))`, `k` constant.
  refine ((PD.chain (f := fun x : X 4 => x 0) ha PD.id.apply).ofReal.mul
    ((PD.leaf hf).sub (PD.id.dot (PD.const _))).ofReal.const_mul.cexp).eq.trans ?_
  dsimp only [B] at hf' hd
  rw [show axis (Fin 4 → ℝ) 0 = Pi.single 0 1 from rfl, Pi.single_eq_same,
    single_dotProduct, one_mul, X.cons_zero, dotProduct_zero, add_zero, hd, hf',
    Complex.ofReal_mul, Complex.ofReal_sub _ pt.τ]
  unfold coef osc Route.loss
  dsimp only [Route.here]
  ring

/-- `diff` corresponds to time differentiation in the demodulated variables
(so add `I*τ` in order to represent time differentiation on actual fields). -/
lemma pd_dem (hb : Spot a b) (h : Joint Y (b 0) m u) :
    Ev (pd 0 (pt.dem u) b + (I * pt.τ) • pt.dem u b =
      pt.dem ((route P).diff u) b) := by
  have p := pt.move hb
  evt [pt.pd_coef hb, p.safe.ok, p.here.uc.diff le_top, (pt.coef_sym hb).uc.diff le_top,
    h.reg p.label] with he ok hh hc hu
  have hd : DifferentiableAt ℝ (fun x => u ((route P).here x)) b := hu.comp b hh
  change DifferentiableAt ℝ u ((route P).here b) at hu
  unfold dem
  rw [pd_smul 0 hc hd, pd_chain 0 hu hh, Route.pd_here ok hh, he]
  simp only [Route.diff, smul_add, smul_smul, mul_sub, sub_smul, mul_comm (I * _)]
  abel

/-- `lensPatch.run`. -/
def run [Cur] (S : Symbol μ ι) (v : CF ι) : CF μ :=
  fun x => plan.prod 1 S (fun w => v w.1) (x, pt.ξ)

/-- Throughout the spot, representing the action by the fixed stencil. -/
lemma run_dem {S : ℋ (Symbol μ ι)}
    (hb : Spot a b) (h : Joint Y (b 0) m u) (hS : Seal P (b 0) n S) :
    K.Negl (pt.run S (pt.dem u) b - pt.dem ((route P).act S u) b) := by
  have hx : Y.has ((route P).label (b 0) (X.tail b)) := (pt.move hb).label
  have hr := ((pt.move hb).amp.kval.mul (Auto.osc_bd (-(b 0 * pt.τ)))).modt
  refine (h.part.fixed hS.stamp (pt.move hb).safe hx (pt.momentum hb) hr).congr ?_
  evt []
  rw [← dem_fixed, ← prod_frozen]
  have e : (route P).T (b 0) (slice S (b 0)) (part u (b 0)) =
      part ((route P).act S u) (b 0) := rfl
  rw [e, ← dem_fixed, slice, slice, timed, X.cons_tail]
  rfl

end Port

/-!
## Leibniz law

Express `act` in demodulated variables; first differentiate the identity
in that frame (errors under derivative by interpolation on the spot),
then rewrite via `pd_dem`. We prove this even when our symbol has only
the local `Seal` bounds with our costs (not necessarily those of a
`Patch` symbol), so use the direct stencil product rule here. Compare
the Leibniz rules of local WKB modules in the third-part packet calculus.
-/

def Focus (t : ℋ ℝ) (R : (ℋ ℝ) → Prop) : Prop :=
  ∀ t' : ℋ ℝ, K.Bd (-lens) (t' - t) → R t'

omit [Ladder] in
lemma Focus.here {R : (ℋ ℝ) → Prop} (h : Focus t R) : R t := h t (by vdom [])

omit [Ladder] in -- include explicitly because used only by price tactics
lemma Spot.box [Ladder] {k : ℋ (X 3)} {w : ℋ Z4} (h : Spot a b) (hw : plan.inBox 0 (b, k) w) :
    Spot a w.1 := by
  have hx : K.Bd (-lens) (w.1 - b) := hw.fst.mono (by plan_price)
  unfold Spot at *
  vdom [hx, h]

omit [Ladder] in
lemma Spot.pd_close {f g : ℋ (CF ι)}
    (h : ∀ b : ℋ (X 4), Spot a b → K.Sym lens m f b ∧ K.Sym lens n g b ∧
      K.Negl (f b - g b)) :
    K.Negl (pd 0 f a - pd 0 g a) := by
  intro c
  have hs : K.Sym lens (c - lens) (fun x => f x - g x) a := by
    apply K.renew_ball (a := max m n)
    intro b hb
    obtain ⟨hf, hg, h0⟩ := h b hb
    exact ⟨(hf.kmono (le_max_left ..)).sub (hg.kmono (le_max_right ..)), h0 _⟩
  obtain ⟨hf, hg, -⟩ := h _ .refl
  refine (((hs.kpd 0).kval).mono (by simp)).congr ?_
  evt [hf.uc.diff le_top, hg.uc.diff le_top] with hf hg
  exact pd_sub 0 hf hg

namespace Port

variable [Ground] (pt : Port P a ℓ)
  {u : ℋ (Profile ι)} {S : ℋ (Symbol μ ι)}
  (h : Focus (a 0) (fun t => Joint Y t m u))
  (hS : Focus (a 0) (fun t => Seal P t n S))
include pt

include hS in
lemma stencil_seal (hb : Spot a b) : plan.S 0 S (b, pt.ξ) lens kCost n := by
  refine Plan.S.mono (x := xCost) ?_ (by price) le_rfl le_rfl
  intro w hw
  have hx := hb.box hw
  have hc : Cell P (w.1 0) (X.tail w.1, w.2) :=
    (pt.move hx).cell.move (by dsimp; vdom []) (by
      have he : K.Bd (-kCost) (w.2 - pt.ξ) := hw.snd.mono (by plan_price)
      dsimp
      vdom [pt.momentum hx, he])
  have hs := hS _ hx.time _ hc
  unfold Scale.ASym costs at hs
  rw [pair_pow] at hs
  simpa only [timed, X.cons_tail] using! hs

include h in
lemma stencil_dem (hb : Spot a b) :
    plan.S 0 (fun w => pt.dem u w.1) (b, pt.ξ) lens kCost (weight ℓ + slack + m) :=
  fun _ hw =>
    let hx := hb.box hw
    (pt.dem_sym hx (h _ hx.time)).liftLeft

include h hS

/-- Differentiate `run_dem`. -/
lemma run_pd_negl :
    K.Negl (pd 0 (pt.run S (pt.dem u)) a - pd 0 (pt.dem ((route P).act S u)) a) :=
  Spot.pd_close fun _ hb =>
    let hu := h _ hb.time
    let hs := hS _ hb.time
    ⟨((pt.stencil_seal hS hb).prod (pt.stencil_dem h hb) unit_small).sym.curryLeft
        (fun _ _ => trivial),
      pt.dem_sym hb (hu.act hs (pt.move hb).safe),
      pt.run_dem hb hu hs⟩

/-- Differentiate in the stencil action. -/
lemma run_pd :
    K.Negl (pd 0 (pt.run S (pt.dem u)) a + (I * pt.τ) • pt.run S (pt.dem u) a -
      (pt.run (pd (.inl 0) S) (pt.dem u) a +
        pt.run S (pt.dem ((route P).diff u)) a)) := by
  let D : ℋ (Z4 → Vec ι) := fun w => pt.dem u w.1
  let w : ℋ Z4 := (a, pt.ξ)
  have hs := pt.stencil_seal hS .refl
  have hd := pt.stencil_dem h .refl
  -- When the derivative falls on the right input:
  have he : K.Negl (plan.prod 1 S (fun v => pd (.inl 0) D v + (I * pt.τ) • D v) w -
      pt.run S (pt.dem ((route P).diff u)) a) := by
    apply prod_congr_right hs
    intro z hz
    have hb := Spot.refl.box hz
    refine Scale.Negl.zero.congr ?_
    evt [pt.pd_dem hb (h _ hb.time), (hd.move hz).sym.uc.diff le_top] with hp hg
    exact (sub_eq_zero.mpr ((congrArg (· + _) (pd_inl 0 hg)).trans hp)).symm
  -- Thus immediate from stencil product rule:
  refine he.congr ?_
  evt [hs.pd_prod hd unit_small (.inl 0), (hs.prod hd unit_small).sym.uc.diff le_top] with hp hg
  rw [pd_inl 0 hg] at hp
  unfold run
  rw [Plan.prod_add_right, Plan.prod_smul_right, hp]
  abel

lemma leibniz_dem :
    K.Negl (pt.dem ((route P).diff ((route P).act S u)) a -
      (pt.dem ((route P).act (pd (.inl 0) S) u) a +
        pt.dem ((route P).act S ((route P).diff u)) a)) := by
  -- Transfer `run_pd` to the action; `ha`, `hb` handle the two sides respectively.
  have hr := pt.run_dem .refl h.here hS.here
  have hd := pt.pd_dem .refl (h.here.act hS.here pt.safe)
  have hc : K.Bd q (I * pt.τ) := by estonly [pt.τ_bd]
  have ha := (pt.run_pd_negl h hS).add (hc.modt.smul_negl hr)
  have hb := (pt.run_dem .refl h.here (hS.here.pd (.inl 0))).add
    (pt.run_dem .refl (h.here.diff pt.safe) hS.here)
  refine (((pt.run_pd h hS).sub ha).add hb).congr (hd.mono fun e => ?_)
  rw [smul_sub, ← e]
  abel

lemma leibniz :
    K.Negl ((route P).diff ((route P).act S u) ((route P).here a) -
      ((route P).act (pd (.inl 0) S) u ((route P).here a) +
        (route P).act S ((route P).diff u) ((route P).here a))) := by
  -- Cancel the scalar `coef`.
  have h' := pt.leibniz_dem h hS
  simp only [dem, ← smul_add, ← smul_sub] at h'
  vdom [pt.coef_lo, h']

end Port

namespace Route
omit [Ladder]
variable [Cur] (B : Route) (S R : Symbol μ ι) (u : Profile ι)

lemma act_sub_left : B.act (S - R) u = B.act S u - B.act R u :=
  funext fun w => congrFun (B.T_sub_left _ (slice S _) (slice R _) (part u _)) w.2

lemma act_smul_left (r : ℝ) : B.act (r • S) u = r • B.act S u :=
  funext fun w => congrFun (B.T_smul_left _ (slice S _) (part u _) r) w.2

lemma act_smul (r : ℝ) : B.act S (r • u) = r • B.act S u :=
  funext fun w => congrFun (B.T_smul _ (slice S _) (part u _) r) w.2

lemma defect_eq (G : Symbol ι ι) : B.defect G u = B.diff u - B.act G u := rfl

end Route

section
variable [Ground] {u : ℋ (Profile ι)}

/-- Composition law on spacetime. -/
lemma Joint.compose {R : ℋ (Symbol ν μ)} {S : ℋ (Symbol μ ι)}
    (h : Joint D t m u) (hR : Seal P t n R) (hS : Seal P t d S)
    (ht : Safe P t) (hy : D.has y) :
    K.Negl ((route P).act (plan.prod 1 R S) u (t, y) -
      (route P).act R ((route P).act S u) (t, y)) :=
  (h.part.compose hR.stamp hS.stamp ht hy).congr (by evt []; rw [← prod_frozen]; rfl)

/-- Covariant derivative between two generators, on symbols. -/
def bridge [Cur] (U : Symbol ι ι) (G : Symbol μ μ) (S : Symbol μ ι) :=
  pd (.inl 0) S - (plan.prod 1 G S - plan.prod 1 S U)

/-- Leibniz law: commute the equation defect past an action by
a symbol; this brings in the bridge. -/
lemma leibniz {U : ℋ (Symbol ι ι)} {G : ℋ (Symbol μ μ)} {S : ℋ (Symbol μ ι)}
    (ht : Safe P t)
    (h : Focus t (fun t => Joint Y t m u))
    (hS : Focus t (fun t => Seal P t n S))
    (hU : Seal P t d U) (hG : Seal P t d G)
    (hy : Y.has y) :
    K.Negl ((route P).defect G ((route P).act S u) (t, y) -
      (route P).act S ((route P).defect U u) (t, y) -
      (route P).act (bridge U G S) u (t, y)) := by
  obtain ⟨_, st⟩ := ht.station
  have hf := (st.port hy).leibniz h hS
  have hg := h.here.compose hG hS.here ht hy
  refine ((hf.add hg).sub (h.here.compose hS.here hU ht hy)).congr ?_
  evt [ht.ok] with ok
  rw [ok.cancel']
  simp only [Route.defect_eq, Route.act_sub, bridge, Route.act_sub_left, Pi.sub_apply]
  abel

end

variable {i : ℋ ℤ} {f : ℋ LF} {u : ℋ (Profile BIndex)}

/-! ## Exit and mask -/

open Filter Topology

/-- Still well before the exit switch. -/
def Day (P : Probe) (t : ℋ ℝ) : Prop :=
  Ev (t < probeStop P) ∧ ¬ K.Bd (-0.02*q) (probeStop P - t)

lemma Core.day [Ground] (ht : Core t) (P : Probe) : Day P t := by
  constructor
  · by_contra e
    exact ht (by vdom [Ev.not_iff.mpr e, (flight P).room, (flight P).stop])
  · intro h
    exact ht (by vdom [h, (flight P).room, (flight P).stop])

omit [Ladder] in -- include explicitly because used only by price tactics
lemma Day.move [Ladder] (ht : Day P t) {r : ℋ ℝ} (hr : K.Bd (-lens) (r - t)) : Day P r := by
  constructor
  · by_contra e
    exact ht.2 (by vdom [Ev.not_iff.mpr e, hr, ht.1])
  · exact fun h => ht.2 (by vdom [h, hr])

lemma exit_high (hd : Day P (a 0)) :
    Ev ((fun x : X 4 => exit P (x 0)) =ᶠ[𝓝 a] (fun _ => 1)) := by
  apply Patch.ev_nhds (K := K) (b := -lens)
  intro x hx
  have hx := hd.move (Spot.time hx)
  have h : Ev (1 ≤ (probeStop P - x 0) * K.val ^ (0.02*q) - 1) := by
    by_contra e
    exact hx.2 (by vdom [hx.1, Ev.not_iff.mpr e])
  exact h.mono fun h => Real.smoothTransition.one_of_one_le h

def Sleep (P : Probe) (a : ℋ (X 4)) : Prop :=
  Ev (mask P =ᶠ[𝓝 a] 0)

/-- Off tube, show mask vanishes on some neighborhood. -/
lemma range [Ground] (P : Probe) (ht : Ev (-1.1*Δ ≤ a 0)) :
    Sleep P a ∨ ∃ ℓ, Port P a ℓ := by
  refine or_iff_not_imp_right.mpr fun he => Patch.ev_nhds (K := K) (b := -lens) ?_
  intro x hx
  by_cases h : Ev ((probeStop P - x 0) * K.val ^ (0.02*q) - 1 ≤ 0)
  · have h : Ev (exit P (x 0) = 0) := h.mono fun h => Real.smoothTransition.zero_of_nonpos h
    exact h.mono fun h => by simp [mask, h]
  have hs : Safe P (x 0) := by
    intro r hr
    simp only [probeWindow, interior_Icc, mem_Ioo]
    vdom [ht, Ev.not_iff.mpr h, hr, one_le_Δ, Spot.time hx]
  obtain ⟨ℓ, st⟩ := hs.station
  have hy : ¬ Y.has ((route P).here x).2 := by
    intro hy
    have pt : Port P x ℓ := ⟨st, hy⟩
    exact he ⟨ℓ, pt.move (by unfold Spot; vdom [hx])⟩
  evt [clip_outer hy] with hc
  simp [mask, hc.self_of_nhds]

omit [Ladder] in
lemma Sleep.beam (hs : Sleep P a) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) :
    Ev (beam P i f u =ᶠ[𝓝 a] 0) :=
  Ev.mono hs fun h => h.mono fun _ e => by unfold Q.beam; rw [e]; simp

namespace Port
variable [Ground] (pt : Port P a ℓ)
include pt

lemma mask_sym (hd : Day P (a 0)) : K.Sym cap 0 (mask P) a := by
  refine (Zone.comp_sym (pt.here.snd.drift.kpay (by price) (by price)) (clip_sym _)).congr ?_
  evt [exit_high hd] with h
  filter_upwards [h] with x hx
  unfold mask
  rw [hx, one_mul]

end Port

def twice : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM

def twiceL : Vec ι →L[ℝ] (ι → ℝ) := .piMap fun _ => twice

/-- Masked complex field, before projection on real part. -/
def veil [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) : CF IdS :=
  fun x => mask P x • (route P).tensor (current i f) u x

omit [Ladder] in
lemma beam_eq [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) :
    beam P i f u = fun x => twiceL (veil P i f u x) := by
  funext
  unfold veil
  rw [map_smul]
  rfl

/-! ## Tensor-wave solution -/

/-- Wave profile with negligible tail. -/
structure Travels (P : Probe) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) : Prop
    extends Tracks P i f u where
  away {t : ℋ ℝ} : Safe P t → Silent Away (part u t)

namespace Port
variable [Ground] (pt : Port P a ℓ)
include pt

lemma fits_lens (i : ℋ ℤ) (hf : Good f) : pt.lensPatch.Fits (current i f) :=
  (pt.fits i hf).atBox _

lemma root (i : ℋ ℤ) (hf : Good f) :
    K.Bd (0.82*q) (pt.τ + (current i f).ham (a, pt.ξ)) := by
  have hr : K.Bd (-0.2*q) (pt.τ + nominal.ham (a, pt.ξ)) :=
    pt.phase.eikonal.congr (pt.cancel.mono fun h => by unfold Route.point; rw [h]; rfl)
  have hw : K.Bd (-0.1) ((current i f).ham (a, pt.ξ) - nominal.ham (a, pt.ξ)) := by
    simpa only [slice, timed, X.cons_tail] using! pt.lip_ham i hf _ pt.cell
  vdom [hr, hw]

lemma spot_iff : pt.lensPatch.spot b ↔ Spot a b := by
  unfold Patch.spot
  rw [neg_mul]
  rfl

lemma veil_sym (hd : Day P (a 0)) (i : ℋ ℤ) (hf : Good f)
    (h : Joint Y (a 0) m u) :
    K.Sym ℓ (weight ℓ + slack + (-ℓ / 2 + m)) (veil P i f u) a := by
  unfold veil
  have hf : K.Sym ℓ _ ((route P).tensor (current i f) u) a :=
    pt.field (h.act (pt.seal_lift i hf) pt.safe)
  estonly [pt.mask_sym hd, hf, pt.lower]

lemma beam_sym (hd : Day P (a 0)) (i : ℋ ℤ) (hf : Good f)
    (h : Joint Y (a 0) m u) :
    K.Sym ℓ (weight ℓ + slack + (-ℓ / 2 + m)) (beam P i f u) a := by
  simp only [beam_eq]
  exact (pt.veil_sym hd i hf h).clm twiceL

variable (hd : Day P (a 0)) (h : Travels P i f u)
include hd h

lemma veil_close : K.Negl (veil P i f u a - (route P).tensor (current i f) u a) := by
  let v := fun [Cur] => (route P).tensor (current i f) u a
  have hv (hy : Away.has ((route P).here a).2) : K.Negl v :=
    pt.factor.kval.modt.smul_negl ((h.away pt.safe).T
      (pt.seal_lift i h.good).stamp.bound pt.safe _ hy)
  refine (clip_close pt.label hv).congr ?_
  evt [exit_high hd] with he
  rw [veil, mask, show exit P (a 0) = 1 from he.self_of_nhds, one_mul]

lemma dem_close (hb : Spot a b) :
    K.Negl (pt.lensPatch.drop pt.τ (veil P i f u) b -
      pt.dem ((route P).act (lift i f) u) b) := by
  simp only [dem_eq]
  exact (Auto.osc_bd _).modt.smul_negl_sub ((pt.move hb).veil_close (hd.move hb.time) h)

lemma dem_veil_sym (hb : Spot a b) :
    K.Sym lens (weight ℓ + slack + (-ℓ / 2 + budget))
      (pt.lensPatch.drop pt.τ (veil P i f u)) b := by
  have pt' := pt.move hb
  have hm := pt'.mask_sym (hd.move hb.time)
  have hu := pt.dem_sym hb ((h.reg.joint pt'.safe).act (pt'.seal_lift i h.good) pt'.safe)
  have he [Cur] : pt.lensPatch.drop pt.τ (veil P i f u) = fun x =>
      mask P x • pt.dem ((route P).act (lift i f) u) x := by
    rw [dem_eq]; exact funext fun x => smul_comm ..
  simp only [he]
  estonly [hm, hu]

/-- Wave solution via the planar test theorem. -/
lemma pulse : pt.lensPatch.Pulse pt.τ (current i f) (veil P i f u) := by
  have hu (b : ℋ (X 4)) (hb : Spot a b) := h.reg.joint (pt.move hb).safe
  refine (pt.fits_lens i h.good).lift_model (f := pt.dem u)
    (fun _ hb => pt.dem_sym (pt.spot_iff.mp hb) (hu _ (pt.spot_iff.mp hb))) (pt.root i h.good)
    ?_ (fun _ hb => pt.dem_veil_sym hd h (pt.spot_iff.mp hb)) ?_
  · -- Demodulation solves the branch equation on this spot.
    intro b hb
    have hb := pt.spot_iff.mp hb
    have pt' := pt.move hb
    have hr := pt.run_dem hb (hu _ hb) (pt'.seal_gen i h.good)
    have he : K.Negl (pt.dem ((route P).diff u) b - pt.dem ((route P).act (gen i f) u) b) :=
      (pt.coef_sym hb).kval.modt.smul_negl_sub (h.eqn pt'.safe pt'.label)
    refine (he.trans hr.symm).congr ?_
    evt [pt.pd_dem hb (hu _ hb)] with hp
    rw [← hp]
    rfl
  · -- Masked field represents its lift.
    intro b hb
    have hb := pt.spot_iff.mp hb
    exact (pt.dem_close hd h hb).trans
      (pt.run_dem hb (hu _ hb) ((pt.move hb).seal_lift i h.good)).symm

/-- Velocity profile for a wave: lift the profile, then apply `vel`. -/
lemma velocity :
    K.Negl (pd 0 (veil P i f u) a -
      (route P).field ((route P).act (vel i f) ((route P).act (lift i f) u)) a) := by
  have hp := (pt.pulse hd h).velocity a (pt.spot_iff.mpr .refl)
  have hs : Focus (a 0) (fun t => Seal P t ℓ (vel i f)) :=
    fun _ ht => (pt.toStation.move (ht.mono (by price))).seal_vel i h.good
  have hu := (h.reg.joint pt.safe).act (pt.seal_lift i h.good) pt.safe
  -- Apply `vel` on the spot: demodulated field or lifted profile,
  -- the result agrees.
  have he : K.Negl (pt.run (vel i f) (pt.lensPatch.drop pt.τ (veil P i f u)) a -
      pt.run (vel i f) (pt.dem ((route P).act (lift i f) u)) a) :=
    prod_congr_right (pt.stencil_seal hs .refl) (fun _ hz => pt.dem_close hd h (Spot.refl.box hz))
  have he := hp.trans (he.trans (pt.run_dem .refl hu hs.here))
  -- Remodulate.
  refine ((Auto.osc_bd (X.cons pt.τ pt.ξ ⬝ᵥ a)).modt.smul_negl he).congr ?_
  evt []
  have k (u : CF IdS) : pt.lensPatch.drop pt.τ u a = pt.tone a • u a := rfl
  rw [dem_eq, k, ← smul_sub, smul_smul]
  simp [tone, osc_add, osc_zero]

lemma beam_close : K.Negl (beam P i f u a - twiceL ((route P).tensor (current i f) u a)) := by
  simp only [beam_eq, ← map_sub]
  exact (pt.veil_close hd h).fixL twiceL

lemma beam_vel :
    K.Negl (pd 0 (beam P i f u) a -
      twiceL ((route P).field ((route P).act (vel i f) ((route P).act (lift i f) u)) a)) := by
  refine ((pt.velocity hd h).fixL twiceL).congr ?_
  evt [(pt.veil_sym hd i h.good (h.reg.joint pt.safe)).uc.diff le_top] with hr
  rw [beam_eq, pd_clm 0 _ hr, map_sub]

open Wave in
/-- Finally, real field solves the wave equation. -/
lemma beam_wave :
    K.Negl ((current i f).fr.linF (current i f).g (beam P i f u) a) := by
  have hw := (pt.pulse hd h).wave a (pt.spot_iff.mpr .refl)
  refine (hw.fixL twiceL).congr ?_
  have ht : Ev (Temporal (ER.tensor (current i f).g a)) :=
    (pt.fits_lens i h.good).reg.mono fun h => h.metric
  have hr := h.reg.joint pt.safe
  evt [ht, (pt.beam_sym hd i h.good hr).uc 2 le_top,
    (pt.veil_sym hd i h.good hr).uc 2 le_top] with ht hb hv
  have hd : pd 0 (pd 0 (beam P i f u)) a = twiceL (pds [0, 0] (veil P i f u) a) := by
    rw [beam_eq]; exact pds_clm _ [0, 0] hv
  rw [Frozen.linF_eq_acc _ ht hb, hd, ShortWave.P, map_sub, beam_eq]
  exact congrArg (_ - ·) (Coeff.acc_clm _ twice hv).symm

end Port

/-! ## Plots and locality -/

omit [Ladder] in
lemma beam_at [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) (x : X 4) :
    beam P i f u x =
      twiceL (mask P x • ((route P).factor x •
        (route P).T (x 0) (slice (lift i f) (x 0))
          (part u (x 0)) ((route P).here x).2)) := by
  rw [beam_eq]; rfl

omit [Ladder] in
lemma beam_add [Cur] (P : Probe) (i : ℤ) (f : LF) (u v : Profile BIndex) :
    beam P i f (u + v) = beam P i f u + beam P i f v := by
  funext x
  simp only [Pi.add_apply, beam_at, Route.part_add, Route.T_add, smul_add, map_add]

namespace Port

variable [Ground] (pt : Port P a ℓ) (hd : Day P (a 0))
include pt hd

lemma beam_plot (i : ℋ ℤ) {f : ℋ (ℝ → LF)} (hf : Drive f)
    {u : ℋ (ℝ → Profile BIndex)} (hu : (region P).Family m u) :
    K.Plot .arc (fun r => beam P i (f r) (u r) a) := by
  simp only [beam_at]
  refine Scale.Plot.map ?_ _
  refine (Scale.Plot.const (pt.mask_sym hd).kval.modt).smul ?_
  refine (Scale.Plot.const pt.factor.kval.modt).smul ?_
  refine plot_T pt.safe (fun _ hx => pt.plot_lift i hf hx) ?_ pt.label
  exact fun y hy => hu.plot (a 0, y) ⟨pt.safe, hy⟩

lemma beam_sync {j : ℋ ℤ} {g : ℋ LF} {v : ℋ (Profile BIndex)}
    (hu : Tracks P i f u) (hg : Good g)
    (hs : Silent Y (part u (a 0) - part v (a 0)))
    (hb : Blank P (a 0) (slice (lift i f) (a 0) - slice (lift j g) (a 0))) :
    K.Negl (beam P i f u a - beam P j g v a) := by
  have hv := silent_T (b' := slice (lift j g) (a 0)) ((hu.reg.joint pt.safe).part.sup) hs
    (pt.seal_lift j hg).stamp.bound hb pt.safe _ pt.label
  simp only [beam_at, ← map_sub, ← smul_sub]
  exact ((pt.mask_sym hd).kval.modt.smul_negl (pt.factor.kval.modt.smul_negl hv)).fixL twiceL

end Port

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
