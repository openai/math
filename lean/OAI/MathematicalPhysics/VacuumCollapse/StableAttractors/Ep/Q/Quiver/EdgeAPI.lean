module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver.EdgeBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Asym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilCosts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Edge probe recovery (symbol-bundle part)

With `Quiver`, the result `Edge.recovery` upgrades sparse measurements on pulses to
the frame gap bound.

Solve the reset transport equation modulo negligible errors on an
extended stencil parameter arc (`run_exists`). Transfer it back
to the pulse tube for measurement. Then recover bounds on a
whole box by interpolation. This gives exactly the hypothesis of
`gap_bound`, an independent low-jet argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver

set_option autoImplicit false

noncomputable section

open scoped Dominance Est EvRW Price VDom

open Filter Topology PS Packet Fifth
open scoped Matrix.Norms.Elementwise
open scoped EstAuto SymbolEst.Linear Accelerate FastAdditive

-- Use topology via normed spaces (transparency when taking CLMs).

attribute [-instance] instTopologicalSpaceMatrix

open Gap (Symb)
open ER

variable [Epoch]

abbrev plan := qScope.plan

@[price_unfold] abbrev momentum := -q + cost
@[price_unfold] abbrev discount := reach+cost+momentum

variable {X Z : ℋ Z4} {m n e : ℝ} {r a : ℋ ℝ}
variable {f g : ℋ Sheet}

/-! ## Stencil algebra on the bundle

The product preserves plotted dependence on the extended stencil
parameter (`Family.prod`), by expansion to arbitrary order. -/

theorem stencil_sym {B : ℋ Symb} :
    plan.K.g.Sym ⊤ B Z (Sum.elim (fun _ => plan.K.val ^ cost)
      (fun _ => plan.K.val ^ momentum)) (plan.K.val ^ m) ↔
      K.ASym (cap cost) m B Z := by
  have h [Cur] : Sum.elim (fun _ => plan.K.val ^ cost)
      (fun _ => plan.K.val ^ momentum) = fun i => K.val ^ cap cost i := by
    funext i
    cases i <;> rfl
  simp only [h]; rfl

variable [Ladder]

theorem discount_neg : discount < 0 := by price

theorem Here.box (hx : Here X) (hb : plan.inBox reach X Z) : Here Z := by
  have h₁ : K.Bd (-(0.7*q)) (Z.1-X.1) := hb.fst
  have h₂ : K.Bd (0.7*q+reach) (Z.2-X.2) := hb.snd
  refine Near.move hx ?_
  simp only [← unitlessL_apply, ← map_sub]
  simp only [unitlessL_apply, unitless, Prod.fst_sub, Prod.snd_sub]
  refine .prodMk ((h₁.coord 0).mono (by price)) ?_
  est [show K.Bd (-q) charge⁻¹ from by dominance]

theorem Family.stencil (h : Family m f) (hr : K.Bd 0 r) (hx : Here X) :
    plan.S reach (f r) X cost momentum m :=
  fun _ hb => stencil_sym.mpr (h.sym hr (hx.box hb))

theorem Family.expansion (h : Family m f) (hg : Family n g)
    (hr : K.Bd 0 r) (hx : Here X) (N : ℕ) :
    K.Bd (m+n+N*discount)
      (plan.prod (step r) (f r) (g r) X - approx (step r) N (f r) (g r) X) :=
  ((h.stencil hr hx).expansion (hg.stencil hr hx) (step_bd hr)
    (show cost < 0.7*q by price) (show momentum < -(0.7*q+reach) by price) N).bd

theorem late_order (a b : ℝ) : ∃ N : ℕ, a+((N+1 : ℕ) : ℝ)*discount ≤ b := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a-b) / -discount)
  rw [div_lt_iff₀ (neg_pos.mpr discount_neg)] at hN
  exact ⟨N, by push_cast; linarith only [discount_neg, hN]⟩

theorem Family.contract (h : Family m f) (hg : Family n g) (hx : Here X) (k : ℕ) :
    K.Plot .arc (fun r => contract k (f r) (g r) X) := by
  induction k generalizing m n f g with
  | zero =>
    exact (h.plot hx).bilin (hg.plot hx) matmul
  | succ k ih =>
    simp only [PS.contract]
    exact Scale.Plot.sum _ (fun _ _ => ih (h.pd _) (hg.pd _))

theorem Family.approx (h : Family m f) (hg : Family n g) (hx : Here X) (N : ℕ) :
    K.Plot .arc (fun r => approx (step r) N (f r) (g r) X) := by
  unfold PS.approx
  refine Scale.Plot.sum _ (fun k _ => ?_)
  est [h.contract hg hx k, plot_step]

theorem Family.prod (h : Family m f) (hg : Family n g) :
    Family (m+n) (fun r => plan.prod (step r) (f r) (g r)) := by
  refine ⟨fun hr hx => stencil_sym.mp
    (((h.stencil hr hx).prod (hg.stencil hr hx) (step_bd hr)).sym), ?_⟩
  intro X hx
  refine Scale.Plot.of_approx fun b => ?_
  obtain ⟨N, hN⟩ := late_order (m+n) b
  exact ⟨_, h.approx hg hx (N+1), fun _ hr => (h.expansion hg hr hx (N+1)).mono hN⟩

omit [Ladder] [Epoch] in
theorem approx_zero (N : ℕ) (A B : Symb) (X : Z4) :
    approx 0 (N+1) A B X = A X * B X := by
  unfold approx
  rw [Finset.sum_range_succ']
  change _ = contract 0 A B X
  simp

omit [Ladder] in
theorem step_zero [Cur] : step 0 = 0 := by simp [step]

theorem Family.prod_zero (h : Family m f) (hg : Family n g) (hx : Here X) :
    K.Negl (plan.prod 0 (f 0) (g 0) X - f 0 X * g 0 X) := by
  intro b
  obtain ⟨N, hN⟩ := late_order (m+n) b
  simpa only [step_zero, approx_zero] using
    (h.expansion hg (r := 0) .zero hx (N+1)).mono hN

variable [QuiverStock]

theorem Family.spin (h : Family m f) :
    Family (m+cost) (fun r X => central (X.1 0) (f r X)) := by
  apply Family.from_lift
  simp only [inflate, X.cons_zero]
  change region.Family (m+cost) (fun r w => central w.1 (f r (inflate w)))
  constructor
  · intro r hr w hw
    est [h.sym_w hr hw, (Near.noon hw).central]
  · intro w hw
    exact (h.lift.plot _ hw).clm (Near.noon hw).central.kval.modt

/-! ## Residual gain

The stencil commutator minus step-size times the model propagator
generator gains `l` compared with the step size. To use this gain
**after** dividing by the step size, we also need negligibility at zero.
-/

section
variable [Cur]

/-- Stencil commutator with the nominal generator. -/
def bracket (a : ℝ) (B : Symb) (Z : Z4) : M :=
  plan.prod a (Gap.base a) B Z - plan.prod a B (Gap.base a) Z

def error (f : Sheet) (r : ℝ) (Z : Z4) : M :=
  bracket (step r) (f r) Z - step r • (central (Z.1 0) (f r Z) - drive (f r) Z)

end

theorem Family.error (h : Family m f) : Family (m+reach-l) (error f) := by
  have hc : Family (m+q) (fun r => bracket (step r) (f r)) :=
    ((base_family.prod h).mono (by price)).sub (h.prod base_family)
  have hs : Family (m+q) (Quiver.error f) :=
    hc.sub (((h.spin.sub h.drive).scale (fun _ => step_bd) plot_step).mono (by price))
  refine hs.renew ?_
  intro r Z hr hx
  have ha := base_family.expansion h hr hx 2
  have hb := h.expansion base_family hr hx 2
  unfold Quiver.error bracket
  have ht := approx_error (step_bd hr) hx (h.sym hr hx)
  refine (ht.add ((ha.mono ?_).sub (hb.mono ?_))).congr (.all ?_)
  · price
  · price
  · intro; abel

theorem Family.error_at_zero (h : Family m f) (hx : Here X) :
    K.Negl (Quiver.error f 0 X) := by
  have ha := base_family.prod_zero h hx
  have hb := h.prod_zero base_family hx
  simp only [step_zero] at ha hb
  have hz : K.Negl (commutator (Gap.base 0 X - prin X) (f 0 X)) := by
    intro b
    est [base_zero hx (b-m), h.bd (r := 0) .zero hx]
  simp only [map_sub, comm_prin, sub_zero] at hz
  change K.Negl (Gap.base 0 X * f 0 X - f 0 X * Gap.base 0 X) at hz
  simp only [Quiver.error, bracket, step_zero, zero_smul, sub_zero]
  exact (hz.add (ha.sub hb)).congr (.all (by intro; abel))

theorem error_diff (hf : Family m f) (hg : Family m g)
    (hd : Family n (f-g)) :
    Family (n+reach-l) (error f - error g) := by
  apply (hf.error.sub hg.error).renew
  intro r X hr hx
  refine (hd.error.bd hr hx).congr ?_
  have hfd := (hf.sym_w hr hx).uc.diff le_top
  have hgd := (hg.sym_w hr hx).uc.diff le_top
  evt [hfd, hgd]
  simp only [Pi.sub_apply, error, bracket, drive,
    fderiv_fun_sub hfd hgd, map_sub, smul_sub, sub_apply]
  rw [show f r - g r = (fun X => f r X - g r X) from rfl, Plan.prod_sub_left,
    Plan.prod_sub_right]
  abel

/-! ## Solving on the extended arc

Follow the comoving frame (labels), using the solver for a gaining
perturbation of the model polarisation transport (`central`).
Here `force` is the source term: the delta given by the variation
plus the divided residual. `plant` is how we view a label-based
function in physical phase space.
-/

abbrev RowFn := ℝ → W → M

section
variable [Cur]

def input (h : TenF) (i : ℤ) (r : ℝ) (y : Y) :=
  ride (fun r => reading h (i-1) (step r)) r (-Δ, y)

def force (h : TenF) (i : ℤ) (u : RowFn) : RowFn :=
  ride (fun r => Gap.delta i h (step r)) + ride (divide (error (plant u)))

end

variable {h : ℋ TenF} {i : ℋ ℤ} {u : ℋ RowFn}

theorem problem (hh : Clean h) (i : ℋ ℤ) :
    Zone.Problem times labels (-Δ) central 100 l (input h i) (force h i) := by
  refine ⟨lead, ?_, by price, ?_, ?_⟩
  · have hi := (reading_family (i-1) hh).ride
    refine ⟨?_, fun y hy => hi.plot _ ⟨lead.start, hy⟩⟩
    intro r hr y hy
    have he : K.Wander cost (-cost) (fun y => (-Δ, y)) y := by est
    have hc := Zone.comp_sym he (hi.on_ r hr _ ⟨lead.start, hy⟩)
    exact hc
  · exact (delta_family i hh).ride.add
      ((plant_family (m := 100) .zero).error.divide.ride.mono (by price))
  · intro u v e hu hv hd
    have he := error_diff (plant_family hu) (plant_family hv) (plant_family hd)
    simp only [force, add_sub_add_left_eq_sub]
    have hz := he.divide.ride
    simp only [divide_sub] at hz
    exact hz.mono (by price)

abbrev Soln (h : ℋ TenF) (i : ℋ ℤ) (u : ℋ RowFn) :=
  Zone.Sol times labels (-Δ) central 100 (input h i) (force h i) u

theorem Soln.start (hs : Soln h i u) (hx : Here X) (hr : K.Bd 0 r)
    (ht : Ev (X.1 0 = -Δ)) :
    K.Negl (plant u r X - reading h (i-1) (step r) X) := by
  have hz := hs.initial hr _ (Near.mark hx).2
  apply hz.congr
  evt [ht, spread_mark hx] with ht he
  simp only [plant, input, ride,
    show ((-Δ, (mark (unitless X)).2) : W) = mark (unitless X) from by rw [← ht]; rfl,
    he, inflate_unitless]

theorem Soln.ride_eq (hs : Soln h i u) (hx : Here X) (hr : K.Bd 0 r) :
    K.Negl (pd (.inl 0) (plant u r) X + drive (plant u r) X -
      (central (X.1 0) (plant u r X) +
        (Gap.delta i h (step r) X + divide (error (plant u)) r X))) := by
  refine (hs.evolves hr _ (Near.mark hx)).congr ?_
  evt [spread_mark hx, plant_advect hs.toFamily hr hx] with he ht
  rw [ht]
  simp only [force, Pi.add_apply, ride, he, inflate_unitless]
  rfl

theorem Soln.evolve (hs : Soln h i u) (hx : Here X) (hr : K.Bd 0 r) :
    K.Negl (step r • pd (.inl 0) (plant u r) X -
      (bracket (step r) (plant u r) X + step r • Gap.delta i h (step r) X)) := by
  have hf := plant_family hs.toFamily
  have herr : K.Negl (step r • divide (error (plant u)) r X - error (plant u) r X) :=
    ((hf.error.step_divide hr hx).sub (hf.error_at_zero hx)).congr (.all (by intro; abel))
  have ht := (step_bd hr).modt.smul_negl (hs.ride_eq hx hr)
  apply (ht.add herr).congr
  refine .all ?_
  intro
  simp only [error, smul_sub, smul_add]
  abel

/-- Drift before imposing the measured gap bound at the exit. -/
structure Run (h : ℋ TenF) (i : ℋ ℤ) (f : ℋ Sheet) : Prop where
  clean : Clean h
  family : Family 100 (fun r => f (step r))
  start {Z : ℋ Z4} {a : ℋ ℝ} : Here Z → K.Bd 0 a → Ev (Z.1 0 = -Δ) →
    K.Negl (f a Z - reading h (i-1) a Z)
  evolve {Z : ℋ Z4} {a : ℋ ℝ} : Here Z → K.Bd 0 a →
    K.Negl (a • pd (.inl 0) (f a) Z -
      (bracket a (f a) Z + a • Gap.delta i h a Z))

theorem run_exists (hh : Clean h) (i : ℋ ℤ) : ∃ f, Run h i f := by
  obtain ⟨u, hs⟩ : ∃ u, Soln h i u := (problem hh i).solve
  refine ⟨fun a => plant u (param a), hh, ?_, ?_, ?_⟩
  · simp only [param, step, fun [Cur] => inv_mul_cancel_left₀ zoom_ne]
    exact plant_family hs.toFamily
  · intro Z a hx ha ht
    simpa using hs.start hx (param_small ha) ht
  · intro Z a hx ha
    simpa using hs.evolve hx (param_small ha)

def miss [Cur] (h : TenF) (i : ℤ) (f : Sheet) : Sheet :=
  f - reading h i

omit [Ladder] [QuiverStock] in
theorem Run.unzoom (hf : Run h i f) : Family 100 f := by
  simpa only [step_param] using hf.family.unzoom

theorem Run.miss (hf : Run h i f) : Family 100 (fun r => miss h i f (step r)) :=
  hf.family.sub (reading_family i hf.clean)

theorem Run.mismatch (hf : Run h i f) : Family 100 (Quiver.miss h i f) := by
  simpa only [step_param] using hf.miss.unzoom

omit [Ladder] [QuiverStock] in
theorem Run.drift (hf : Run h i f)
    (hb : ∀ Z : ℋ Z4, Gap.box j Z → Ev (Z.1 0 = 0) → ∀ a : ℋ ℝ, K.Bd 0 a →
      K.Bd (-0.432) (Quiver.miss h i f a Z)) :
    Gap.Drift h i f := by
  refine ⟨fun hx _ ha => hf.unzoom.sym ha (Here.of_during hx),
    fun hx => hf.unzoom.plot (Here.of_during hx),
    fun hx _ ha => hf.evolve (Here.of_during hx) ha _, ?_, ?_⟩
  · intro Z hx ht a ha
    have hn : Noon (Z.1 0) := by
      unfold Noon
      evrw [ht]
      dominance
    exact hf.start (here_iff.mpr ⟨hn, hx⟩) ha ht _
  · intro Z hx ht a ha
    apply (hb Z hx ht a ha).congr
    evt [ht]
    simp [Quiver.miss, reading_self _ _ _ _ ht]

/-! ## Dilation to the physical reading equation -/

/-- Pullback to unit step size of a degree-one symbol at step `a`. -/
def tint (a : ℝ) (B : Symb) (Z : Z4) : M := a⁻¹ • B (stretch a Z)

section
omit [Ladder] [QuiverStock]

theorem tint_prod [Cur] (a : ℝ) (A B : Symb) (Z : Z4) :
    plan.prod 1 (tint a A) (tint a B) Z =
      a⁻¹ • a⁻¹ • plan.prod a A B (stretch a Z) := by
  have mul (X Y : M) : Join.m X Y = X * Y := rfl
  simp only [Plan.prod, tint, stretch, mul, mul_one, smul_add, smul_smul, Finset.smul_sum]
  simp [mul_comm a, smul_smul, smul_comm _ (a⁻¹ * a⁻¹)]

open ContinuousLinearMap in
def stretchL (a : ℝ) : Z4 →L[ℝ] Z4 :=
  (fst ℝ _ _).prod (a • snd ℝ _ _)

omit [Epoch] in
theorem stretch_axis (a : ℝ) (i) :
    stretchL a (axis Z4 i) = (Sum.elim (fun _ => 1) (fun _ => a) i) • axis Z4 i := by
  change stretch a _ = _
  cases i <;> simp [stretch]

omit [Epoch] in
theorem pd_tint (a : ℝ) (B : Symb) (Z : Z4)
    (hd : DifferentiableAt ℝ B (stretch a Z)) :
    pd (.inl 0) (tint a B) Z = a⁻¹ • pd (.inl 0) B (stretch a Z) := by
  have hs := ((hd.hasFDerivAt.comp Z (stretchL a).hasFDerivAt).const_smul a⁻¹).fderiv
  change pd _ (a⁻¹ • B ∘ stretch a) _ = _
  simp only [pd, hs, smul_apply, ContinuousLinearMap.comp_apply, stretch_axis, Sum.elim_inl, one_smul]

theorem tint_sym {fB : ℋ Symb} (ha : Ratio a) (h : K.ASym (cap cost) m fB (stretch a X)) :
    K.ASym (cap cost) m (tint a fB) X := by
  have hs : K.ASym (cap cost) m (fun Z => fB (stretch a Z)) X := by
    apply h.comp
    apply Gauge.Fits.of_linear (stretchL a)
    intro i j
    simp only [stretch_axis, map_smul, Axes.coord_axis, smul_eq_mul]
    by_cases hij : j = i
    · subst j
      simp only [↓reduceIte, mul_one]
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> dominance [ha.mag]
    · simp only [ite_eq_right hij, mul_zero]; dominance
  unfold tint
  est [ha.mag]

end

omit [QuiverStock] in
theorem Here.stretch_box (hb : Here (stretch a X)) (ha : Ratio a)
    (hx : plan.inBox reach X Z) : Here (stretch a Z) := by
  apply hb.box
  exact ⟨hx.1, by simpa [stretch, ← smul_sub] using! ha.mag.bd.smul hx.2⟩

theorem Run.tint_bracket (hf : Run h i f) (ha : Ratio a) (hx : Here (stretch a X)) :
    K.Negl (bracket 1 (tint a (f a)) X -
      a⁻¹ • a⁻¹ • bracket a (f a) (stretch a X)) := by
  intro b
  have hb (Z : ℋ Z4) (hz : plan.inBox reach X Z) :
      K.Bd 100 (tint a (f a) Z) := by
    unfold tint
    est [ha.inv.mag.bd, hf.unzoom.bd ha.mag.bd (hx.stretch_box ha hz)]
  have he (Z : ℋ Z4) (hz : plan.inBox reach X Z) :
      K.Bd (b-100) (Gap.base 1 Z - tint a (Gap.base a) Z) :=
    base_scale ha (hx.stretch_box ha hz) _
  have ho : K.Bd reach (1 : ℋ ℝ) := by dominance [reach_pos]
  have h₁ := plan.prod_bd (a := fun Z => Gap.base 1 Z - tint a (Gap.base a) Z) ho he hb
  have h₂ := plan.prod_bd (b := fun Z => Gap.base 1 Z - tint a (Gap.base a) Z) ho hb he
  simp only [Plan.prod_sub_left, Plan.prod_sub_right, tint_prod] at h₁ h₂
  refine ((h₁.mono (by price)).sub (h₂.mono (by price))).congr (.all ?_)
  intro
  simp only [bracket, smul_sub]
  abel

theorem Run.tint_evolve (hf : Run h i f) (ha : Ratio a) (hx : Here (stretch a X)) :
    K.Negl (pd (.inl 0) (tint a (f a)) X -
      (bracket 1 (tint a (f a)) X + Gap.delta i h 1 X)) := by
  have hm := ha.inv.mag.bd.modt
  have he := hm.smul_negl (hm.smul_negl (hf.evolve hx ha.mag.bd))
  apply ((he.sub (hf.tint_bracket ha hx)).sub (delta_scale i hf.clean ha hx)).congr
  evt [ha.pos, hf.unzoom.diff ha.mag.bd hx] with hp hd
  rw [pd_tint _ _ _ hd]
  simp only [smul_sub, smul_add, inv_smul_smul₀ hp.ne']
  abel

theorem Run.tint_start (hf : Run h i f) (ha : Ratio a) (hx : Here (stretch a X))
    (ht : Ev (X.1 0 = -Δ)) :
    K.Negl (tint a (f a) X - reading h (i-1) 1 X) := by
  have hs := ha.inv.mag.bd.modt.smul_negl_sub (hf.start hx ha.mag.bd ht)
  exact (hs.sub (reading_scale (i-1) hf.clean ha hx)).congr
    (.all (sub_sub_sub_cancel_right ..))

open Edge

theorem Run.tint_gap (hf : Run h i f) (ha : Ratio a) (hx : Here (stretch a X))
    (ht : Ev (X.1 0 = 0)) :
    K.Negl (a⁻¹ • Quiver.miss h i f a (stretch a X) -
      Edge.mismatch h i (tint a (f a)) X) := by
  apply (reading_scale i hf.clean ha hx).congr
  evt [ht]
  simp only [Edge.mismatch, tint, Pi.sub_apply, Quiver.miss, reading_self _ _ _ _ ht, smul_sub]
  abel

omit [Ladder] [QuiverStock] in
theorem tube_point (P : Probe) : tube P (point P) := by
  simp only [tube, point, X.tail_cons, X.cons_zero, sub_self]
  refine ⟨.zero, .zero, .all ?_⟩
  intro
  constructor <;> linarith only [Δ_pos]

def better (d : ℝ) : ℝ := max (d - 0.02*q) (-0.434)

/-- Using the dilation, turn one measurement into an improved estimate
at a point on the stretched tube. -/
theorem Run.test (hf : Run h i f) (hm : Measured h i) (ha : Ratio a)
    {P : Probe} (hp : P.trip = false)
    (hs : ∀ Z : ℋ Z4, tube P Z → Here (stretch a Z))
    {d : ℝ}
    (hb : ∀ Z : ℋ Z4, tube P Z → Ev (Z.1 0 = 0) → K.Bd d (Quiver.miss h i f a (stretch a Z)))
    (k : Fin 2) :
    K.Bd (better d) (Quiver.miss h i f a (stretch a (point P)) k (index P)) := by
  have ht : Test h i P (tint a (f a)) d := by
    constructor
    · intro Z hx
      exact (tint_sym ha (hf.unzoom.sym ha.mag.bd (hs Z hx))).mono (by dominance)
    · intro Z hx; exact hf.tint_evolve ha (hs Z hx) _
    · intro Z hx hz; exact hf.tint_start ha (hs Z hx) hz _
    · intro Z hx hz
      vdom [ha.inv.mag.bd, hb Z hx hz, hf.tint_gap ha (hs Z hx) hz d]
  let Z : ℋ Z4 := point P
  let val : ℋ M := Quiver.miss h i f a (stretch a Z)
  let obs : ℋ M := Edge.mismatch h i (tint a (f a)) Z
  have ho : K.Bd (better d) (obs k (index P)) := by
    have hc : K.Bd (better d) (obs.mulVec (Pi.single (index P) 1)) := hm _ hp _ _ ht
    simpa using hc.coord k
  have he : K.Bd (better d) (a⁻¹ • val - obs) :=
    hf.tint_gap ha (hs Z (tube_point P)) (.all (by intro; simp [Z, point])) _
  have he' : K.Bd (better d) (a⁻¹ • val k (index P) - obs k (index P)) :=
    (he.coord k).coord _
  have hj : K.Bd (better d) (a⁻¹ • val k (index P)) := by vdom [he', ho]
  change K.Bd (better d) (val k (index P))
  dominance [ha.mag]

/-! ## Box used for the measurement iteration

In unit frequencies we test on the prism at exit with an additional
radial constraint. -/

structure Panel (y : ℋ Y) : Prop where
  pos : PrismPos y.1
  angle (k : Fin 2) : K.Bd (-prismP k) (y.2 k.succ)
  radial : K.Bd (-j) (y.2 0 + 1)

variable {y y' : ℋ Y}

omit [Ladder] in
theorem Panel.move (h : Panel y) (hd : K.Bd (-j) (y'-y)) : Panel y' := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · exact (((hd.fst.coord k).mono (neg_le_neg (PrismWindow.x k).2)).add (h.pos k)).congr
      (.all (by intro; simp))
  · exact (((hd.snd.coord k.succ).mono (neg_le_neg (PrismWindow.p k).2)).add (h.angle k)).congr
      (.all (by intro; simp))
  · exact ((hd.snd.coord 0).add h.radial).congr (.all (by intro; simp [← add_assoc]))

omit [Ladder] [QuiverStock] in
theorem panel_core : Panel (core 0) := by
  refine ⟨fun _ => .zero, fun _ => ?_, ?_⟩
  · simp only [core, Gap.front, X.cons_succ, Pi.zero_apply]
    exact .zero
  · simp only [core, Gap.front, mul_zero, Real.exp_zero, X.cons_zero, neg_add_cancel]
    exact .zero

theorem Panel.thin (h : Panel y) : K.Bd (-(10*l)) (y - core 0) := by
  have hp : K.Bd (-(10*l)) (y.2 - (core 0).2) := by
    refine .pi fun k => ?_
    induction k using Fin.cases with
    | zero => simpa [core, Gap.front] using h.radial.mono (show -j ≤ -(10*l) by price)
    | succ k =>
      simpa [core, Gap.front] using (h.angle k).mono (neg_le_neg (PrismWindow.p k).1)
  have hx : K.Bd (-(10*l)) (y.1 - (core 0).1) := by simpa [core] using h.pos.bd
  exact hx.prodMk hp

theorem Panel.near (h : Panel y) : Near (0, y) :=
  ⟨Noon.const _, h.thin.mono (by price)⟩

omit [Ladder] [QuiverStock] in
theorem Panel.test (h : Panel y) : TestBox y := by
  have hj : 0 < j := Epoch.tiny_pos _
  have hs : Cv (y.2 0 + 1) 0 := by rw [cv_zero_iff]; dominance [h.radial]
  have ht : Cv (y.2 0) (-1) := by simpa using hs.sub_const 1
  exact ⟨h.pos, ht.eventually (gt_mem_nhds (by norm_num)), by dominance [h.radial], h.angle⟩

open Fifth.Sense

/- Seven axes: position (3), angle (2), radius, and step size (called
`freq`). Each argument varies independently over tame values. -/

abbrev Args := EdgeAxis → ℝ

def grid (x : Args) : StableAttractors.X 5 := fun k => x (.grid k)

def args (v : StableAttractors.X 5) (r a : ℝ) : Args
  | .grid k => v k
  | .radial => r
  | .freq => a

def radius [Cur] (x : Args) : ℝ := 1 + K.val ^ (-j) * x .radial

def target [Cur] (x : Args) : Y :=
  Ray.dil (radius x) (test (grid x))

abbrev Tame (x : ℋ Args) : Prop := ∀ k, K.Bd 0 (x k)

variable {x : ℋ Args}

section
omit [Ladder] [QuiverStock]

theorem panel (hx : Tame x) : Panel (target x) := by
  have ht : TestBox (test (grid x)) := test_box (.pi fun _ => hx _)
  have hj : 0 < j := Epoch.tiny_pos _
  have hr : K.Bd 0 (radius x) := by unfold radius; est [hx .radial]
  refine ⟨ht.pos, fun k => ?_, ?_⟩
  · exact (hr.mul (ht.dir.angle k)).mono (by price)
  · simp only [target, Ray.dil, radius, Pi.smul_apply, test_zero, smul_eq_mul, mul_neg, mul_one,
      neg_add_rev, neg_add_cancel_right]
    dominance [hx .radial]

theorem Panel.cover (hy : Panel y) (ha : K.Bd 0 a) :
    ∃ x : ℋ Args, Tame x ∧ Ev (target x = y ∧ x .freq = a) := by
  let r : ℋ ℝ := -(K.val ^ j * (y.2 0 + 1))
  refine ⟨args (testInv y) r a, ?_, ?_⟩
  · rintro (k|_|_)
    · exact hy.test.bd_testInv.coord k
    · change K.Bd 0 r
      unfold r; dominance [hy.radial]
    · exact ha
  · evt [hy.test.dir.neg] with h
    refine ⟨?_, rfl⟩
    have hr : 1 + K.val ^ (-j) * r = -y.2 0 := by
      simp [r, ← mul_assoc, ← Real.rpow_add K.pos]
    change Ray.dil (1 + K.val ^ (-j) * r) (Ep.test (testInv y)) = y
    rw [hr, test_testInv y h.ne]

end

/-! ## Coding the probe grid

`code`: exact parameters corresponding to each measurement (`aim_code`).
They form a perturbed grid in each polarisation (`sampled`). Crucially
the `freq` coordinate can be chosen (`rate`): a dilation degree of
freedom. This is used in designing probe frequencies (`sampleFreq`),
so the radial coordinate (`ringArg`) is sampled too. -/

abbrev Nodes := EdgeAxis → Fifth.Sense.Node

def marks (n : Nodes) (k : EdgeAxis) := Poly.node degree (n k)

def ringArg (n : Nodes) := 0.001 * marks n .radial
def rate (n : Nodes) := 0.999 + 0.002 * marks n .freq

def code [Cur] (b : Bool) (n : Nodes) : Args :=
  args (testInv (probeRay (.edge b n) 0)) (ringArg n) (rate n)

def pivot [Cur] : Args := args probeCenter 0 0.999
def width [Cur] : Args := args (fun _ => cluster ^ 2) 0.001 0.002

omit [Ladder] [QuiverStock] in
theorem rate_pos (n : Nodes) : 0 < rate n := by
  have h := (Poly.node_mem degree (n .freq)).1
  unfold rate marks; linarith

omit [Ladder] [QuiverStock] in
theorem rate_ratio (n : Nodes) : Ratio (rate n) :=
  ⟨.all (rate_pos n), K.const_mag (rate_pos n).ne'⟩

omit [Ladder] in
theorem pivot_bd (k : EdgeAxis) : K.Bd 0 (pivot k) := by
  have hp : K.Bd 0 probeCenter := by dominance [ProbeGeometry.center]
  cases k with
  | grid k => exact hp.coord k
  | radial => exact .zero
  | freq => exact K.const_bd _

omit [Ladder] [QuiverStock] in
theorem width_mag (k : EdgeAxis) : K.Mag 0 (width k) := by
  cases k <;> simp only [width, args] <;> dominance [cluster_mag]

omit [Ladder] in
theorem sampled (b : Bool) (n : Nodes) (k : EdgeAxis) :
    Cv ((code b n k - pivot k) / width k) (marks n k) := by
  cases k with
  | grid k =>
    let P : Probe := .edge b n
    have hs := (ProbeGeometry.flight P).sample.add_const P.grid
    simp only [sub_add_cancel, zero_add] at hs
    simpa only [code, pivot, width, args, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      ← div_eq_inv_mul] using! tendsto_pi_nhds.mp hs k
  | radial =>
    simp only [code, args, ringArg, pivot, sub_zero, width, tendsto_const_nhds_iff]
    ring
  | freq =>
    simp only [code, args, rate, pivot, add_sub_cancel_left, width, tendsto_const_nhds_iff]
    ring

omit [Ladder] in
theorem coded (b : Bool) (n : Nodes) : Tame (code b n) := by
  intro k
  dominance [(sampled b n k).dom, width_mag k, pivot_bd k]

def sampleFreq [Cur] (b : Bool) (n : Nodes) := (Probe.edge b n).freq K.val

omit [Ladder] [QuiverStock] in
theorem freq_pos [Cur] (b : Bool) (n : Nodes) : 0 < sampleFreq b n :=
  lt_of_lt_of_le (by norm_num) ((Probe.edge b n).freq_mem K.one_lt.le).1

omit [Ladder] [QuiverStock] in
theorem radius_code [Cur] (b : Bool) (n : Nodes) :
    radius (code b n) = rate n * sampleFreq b n := by
  change 1 + _ * ringArg n = _ * ((1 + 0.001 * _ * marks n .radial) / rate n)
  rw [mul_div_cancel₀ _ (rate_pos n).ne']
  unfold ringArg; ring

omit [Ladder] in
theorem target_code (b : Bool) (n : Nodes) :
    Ev (target (code b n) = Ray.dil (rate n) (probeDim (.edge b n) 0)) := by
  evt [(ProbeGeometry.flight (.edge b n)).freq] with hf
  let y := probeRay (.edge b n) 0
  change -y.2 0 = charge * sampleFreq b n at hf
  have hn : y.2 0 ≠ 0 := neg_ne_zero.mp (hf ▸ mul_ne_zero charge_ne (freq_pos b n).ne')
  have he := test_testInv y hn
  change Ray.dil _ (test (testInv y)) = Ray.dil _ (Ray.dil _ y)
  conv_rhs => rw [← charge_inv, ← he]
  simp [Ray.dil, hf, smul_smul, radius_code, inv_mul_cancel_left₀ charge_ne]

def aim [Cur] (x : Args) := inflate (0, target x)

theorem aimed (hx : Tame x) : Here (aim x) :=
  here_inflate.mpr (panel hx).near

omit [Ladder] in
theorem aim_code (b : Bool) (n : Nodes) :
    Ev (aim (code b n) = stretch (rate n) (point (.edge b n))) := by
  evt [target_code b n] with he
  simp [aim, he, probeDim, Ray.dil, inflate, stretch, point, ← charge_inv,
    smul_comm charge (rate n), charge_ne]

/-! ## Stretched probe tubes

Show they are within our bundle (`tube_here`) and exit in the panel
(`tube_panel`). Thus if we have a bound on the panel, measurements
improve it on the grid (`Run.reading`). -/

omit [QuiverStock] in
theorem tube_close {P : Probe} (hx : tube P Z) (ha : Ratio a) :
    K.Bd (-j) ((unitless (stretch a Z)).2 - Ray.dil a (probeDim P (Z.1 0))) := by
  simp only [unitless, stretch, probeDim, Ray.dil, Prod.mk_sub_mk, ← charge_inv,
    (fun [Cur] => smul_comm (α := StableAttractors.X 3) a charge⁻¹), ← smul_sub]
  est [hx.1, hx.2.1, ha.mag.bd, show K.Bd (-q) charge⁻¹ by dominance]

omit [Ladder] in
theorem tube_window {P : Probe} (hx : tube P Z) :
    Ev (Z.1 0 ∈ probeWindow P) := by
  have hp := ProbeGeometry.flight P
  evt [hx.2.2, hp.stop, hp.late (0.01*Δ)] with ht hs hl
  obtain ⟨hl', hu⟩ := ht
  constructor
  · linarith only [Δ_pos, hl']
  · exact hu.trans (hl.trans hs).le

omit [QuiverStock] in
theorem Near.slight {t : ℋ ℝ} (hy : Near (t, y)) (ha : K.Bd (-j) (a - 1)) :
    Near (t, Ray.dil a y) := by
  have hd : K.Bd (-cost) (y.2 - Gap.front t) := hy.gap.snd
  have hp : K.Bd 0 y.2 := by vdom [hd, (show Noon t from hy.noon).front_mag.bd]
  apply hy.move
  simp only [Ray.dil, Prod.mk_sub_mk, sub_self]
  have he : K.Bd (-cost) (a • y.2 - y.2) := by
    simpa [sub_smul] using (ha.smul hp).mono (show -j + 0 ≤ -cost by price)
  exact .prodMk .zero (.prodMk (by simp only [sub_self]; exact .zero) he)

variable {b : Bool} {nodes : Nodes}

theorem tube_here (hx : tube (.edge b nodes) Z) :
    Here (stretch (rate nodes) Z) := by
  let t : ℋ ℝ := Z.1 0
  let y : ℋ Y := probeDim (.edge b nodes) t
  have ht : Noon t :=
    .mid (.const _) (.const _) (hx.2.2.mono fun h => Set.Icc_subset_uIcc h)
  have hy : Near (t, Ray.dil (sampleFreq b nodes)⁻¹ y) :=
    ⟨ht, (PhotoExtra.radial _ t (tube_window hx) ht).mono (by price)⟩
  have ha : K.Bd (-j) (radius (code b nodes) - 1) := by
    simp only [radius, add_sub_cancel_left]
    dominance [coded b nodes .radial]
  have hs := hy.slight ha
  simp only [Ray.dil, radius_code, smul_smul,
    fun [Cur] => mul_inv_cancel_right₀ (freq_pos b nodes).ne'] at hs
  apply hs.move
  have hd : K.Bd (-cost) ((unitless (stretch (rate nodes) Z)).1 - t) := by
    change K.Bd _ (t-t)
    simp only [sub_self]
    exact .zero
  exact hd.prodMk ((tube_close hx (rate_ratio nodes)).mono (by price))

theorem tube_panel (hx : tube (.edge b nodes) Z) (ht : Ev (Z.1 0 = 0)) :
    Panel (unitless (stretch (rate nodes) Z)).2 := by
  apply (panel (coded b nodes)).move
  apply (tube_close hx (rate_ratio nodes)).congr
  evt [ht, target_code b nodes] with ht he
  rw [ht, he]

/-! ## Improvement of values on the grid -/

def Bound (h : ℋ TenF) (i : ℋ ℤ) (f : ℋ Sheet) (d : ℝ) : Prop :=
  ∀ x : ℋ Args, Tame x → K.Bd d (miss h i f (x .freq) (aim x))

variable {d : ℝ}

omit [QuiverStock] [Ladder] in
theorem Bound.gives (hb : Bound h i f d) (hz : Panel (unitless Z).2)
    (ht : Ev (Z.1 0 = 0)) (ha : K.Bd 0 a) :
    K.Bd d (miss h i f a Z) := by
  obtain ⟨x, hx, he⟩ := hz.cover ha
  apply (hb x hx).congr
  evt [ht, he]
  rw [he.2, aim, he.1, ← ht]
  change miss h i f a (inflate (unitless Z)) = _
  rw [inflate_unitless]

theorem Run.seed (hf : Run h i f) : Bound h i f 100 :=
  fun _ hx => hf.mismatch.bd (hx _) (aimed hx)

def checkAt [Cur] (h : TenF) (i : ℤ) (f : Sheet) (x : Args) :=
  miss h i f (x .freq) (aim x)

def col (b : Bool) : Fin 2 := if b then 1 else 0

theorem Run.reading (hf : Run h i f) (hm : Measured h i) (hb : Bound h i f d)
    (k : Fin 2) (b : Bool) (n : Nodes) :
    K.Bd (better d) (checkAt h i f (code b n) k (col b)) := by
  unfold checkAt
  evrw [aim_code b n]
  exact hf.test hm (rate_ratio n) (P := .edge b n) rfl (fun _ => tube_here)
    (fun _ hx ht => hb.gives (tube_panel hx ht) ht (rate_ratio n).mag.bd) k

/-! ## Interpolation

To improve throughout the panel, use that the value is approximately a
polynomial in each argument (`Run.approx`): by plot series truncation
in `freq` and ordinary Taylor along short lines in the other arguments. -/

omit [Epoch] [QuiverStock] [Ladder] in
theorem part_uni (n : ℕ) (c : ℤ → M) : Poly.Uni n (PlotKind.arc.part n c) := by
  unfold PlotKind.part
  apply Poly.Uni.sum
  intro j hj
  simp only [PlotKind.range, ↓reduceIte, Finset.mem_Icc] at hj
  lift j to ℕ using hj.1
  simp only [PlotKind.arc_mono]
  exact .mono_pow (by omega) _

theorem Run.approx_rate (hf : Run h i f) (hz : Here Z) :
    Poly.Approx K degree (-1) (fun a => Quiver.miss h i f a Z) := by
  let curve : ℋ (ℝ → M) := fun r => Quiver.miss h i f (step r) Z
  have hp : K.Plot .arc curve := hf.miss.plot hz
  refine ⟨fun a => PlotKind.arc.part degree (K.pcoeff .arc curve) (param a), .all ?_, ?_⟩
  · intro
    have hl : Poly.Uni 1 param := Poly.Uni.id.const_smul _
    simpa using (part_uni degree (K.pcoeff .arc curve)).comp hl
  · intro a ha
    have ht := hp.taylor (fun _ hr => hf.miss.bd hr hz) degree (param_bd ha) (by price)
    simp only [curve, step_param] at ht
    exact ht.mono (by unfold degree; price)

open Function (update)

section
omit [QuiverStock] [Ladder]

omit [Epoch] in
theorem Tame.update (hx : Tame x) (k : EdgeAxis) (ha : K.Bd 0 a) :
    Tame (update x k a) := by
  intro i
  by_cases h : i = k
  · subst i; simpa
  · simpa [h] using hx i

def lane [Cur] (x : Args) : W := (0, target x)

theorem lane_line [Cur] (x : Args) (k : EdgeAxis) (t : ℝ) :
    lane (update x k t) =
      lane (update x k 0) + t • (lane (update x k 1) - lane (update x k 0)) := by
  refine Prod.ext (by simp [lane]) (Prod.ext ?_ ?_) <;>
    funext i <;>
    simp only [lane, target, Ray.dil, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [test_pos, grid, Function.update_apply]
    split <;> ring
  · induction i using Fin.cases with
    | zero =>
      simp only [test_zero, radius, Function.update_apply]
      split <;> ring
    | succ i =>
      -- Radial times angular: they depend on different coordinates.
      simp only [radius, test_angle, grid, Function.update_apply]
      split_ifs with h h' h'
      · cases h'.trans h.symm
      all_goals ring

theorem aim_freq [Cur] (x : Args) (t : ℝ) :
    aim (update x .freq t) = aim x := by
  have he : grid (update x .freq t) = grid x := by ext; simp [grid]
  simp [aim, target, radius, he]

end

theorem lane_box {x' : ℋ Args} (hx : Tame x) (hx' : Tame x') :
    K.g.Box (fun _ => K.val ^ cost) (lane x - lane x') (K.val ^ (-8*l)) := by
  rw [Gauge.Box.iso (by evt []; exact (Real.rpow_pos_of_pos K.pos _).ne')]
  have hd : K.Bd (-(10*l)) (target x - target x') := by
    simpa using (panel hx).thin.sub (panel hx').thin
  have he : K.Bd (-(10*l)) (lane x - lane x') := by
    simpa [lane, Prod.mk_sub_mk] using (show K.Bd (-(10*l)) (0 : ℋ ℝ) from .zero).prodMk hd
  dominance

theorem Run.approx (hf : Run h i f) :
    Poly.ApproxSep K degree (-1) (checkAt h i f) := by
  intro x hx k
  by_cases hk : EdgeAxis.freq = k
  · subst k
    simp only [checkAt, aim_freq, Function.update_self]
    exact hf.approx_rate (aimed hx)
  simp only [checkAt, Function.update_of_ne hk]
  let u : ℋ W := lane (update x k 0)
  let v : ℋ W := lane (update x k 1) - u
  let F : ℋ (W → M) := fun w => Quiver.miss h i f (x .freq) (inflate w)
  change Poly.Approx K degree (-1) (fun t => F (lane (update x k t)))
  have he [Cur] (t : ℝ) : lane (update x k t) = u + t • v := lane_line x k t
  simp only [he]
  change Tame x at hx
  have hs (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Sym cost 100 F (u+t • v) := by
    simp only [← he]
    exact hf.mismatch.sym_w (hx _) (panel (hx.update k ht)).near
  exact Poly.Approx.line hs (lane_box (hx.update k (K.const_bd 1)) (hx.update k .zero))
    (by unfold degree; price)

set_option backward.isDefEq.respectTransparency.types false in
theorem Run.entry (hf : Run h i f) (r c : Fin 2) :
    Poly.ApproxSep K degree (-1) (fun x => checkAt h i f x r c) := by
  intro x hx k
  obtain ⟨g, hg, he⟩ := hf.approx x hx k
  refine ⟨fun t => g t r c, ?_, ?_⟩
  · evt [hg]
    exact hg.linear
      { toFun := fun B => B r c
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
  · intro t ht
    change K.Bd _ ((checkAt h i f (update x k t) - g t) r c)
    est [he t ht]

omit [Epoch] [Ladder] [QuiverStock] in
theorem col_onto : Function.Surjective col := by
  intro c
  fin_cases c
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem Run.improve (hf : Run h i f) (hm : Measured h i) (hb : Bound h i f d) :
    Bound h i f (better d) := by
  intro x hx
  change K.Bd _ (checkAt h i f x)
  refine Scale.Bd.pi fun r => .pi fun c => ?_
  obtain ⟨b, rfl⟩ := col_onto c
  have hp := (hf.entry r (col b)).mono le_rfl (show -1 ≤ better d by unfold better; price)
  exact hp.of_grid_cell (Poly.node_injective degree)
    pivot width pivot_bd width_mag (code b) (sampled b) (hf.reading hm hb r b) x hx

theorem Run.recovers (hf : Run h i f) (hm : Measured h i) : Bound h i f (-0.434) := by
  refine Worth.bootstrap (show 0 < 0.02*q by price) ⟨100, by norm_num, hf.seed⟩ fun d _ hb => ?_
  rw [max_comm]
  exact hf.improve hm hb

/-- Recovery on the low frame reading box by the measured grid. -/
public theorem drift_exists (hh : Clean h) (hm : Measured h i) :
    ∃ f, Gap.Drift h i f := by
  obtain ⟨f, hf⟩ := run_exists hh i
  refine ⟨f, hf.drift ?_⟩
  intro Z hz ht a ha
  have hp : Panel (unitless Z).2 := by
    apply panel_core.move
    obtain ⟨hx, hk⟩ := hz
    evrw [ht] at hk
    simpa [unitless, core, Prod.mk_sub_mk, charge_inv] using hx.prodMk hk
  exact ((hf.recovers hm).gives hp ht ha).mono (by norm_num)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver
