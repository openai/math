module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Propagate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Inner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Wash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

/-!
# Matched correction, outer and joining (L6)

Here we prove bridgeability in four steps:

* Obtain smoothed profiles with the necessary generator and principal
  estimates. Use spacetime mollification at scale `k⁻¹`, respecting
  the past condition.
* Make the outer geometric-optics ansatz using these as modulators
  in front of quarter-shifted beams. Expand against the wave operator;
  bound residual and identify jets up to the desired accuracy.
* Blend with the inner correction from `Inner`, preserving these estimates.
* Verify all `Match` bounds. E.g. obtain angular bound in the outer region
  just by contracting jet identification with the rotation vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

noncomputable section

open scoped Est Price VPrice

open ER

open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad)
open Robust (principal)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real

variable {K : Scale} {M : ℝ}
local notation "k" => (K.val)
local notation "ε" => (a K.val)
variable {d L b : ℋ ℝ} {B : ℋ Plate}
variable {F Y : ℋ (Bool → ScalF)} {T : ℋ ScalF}
variable (t : Table K M B) (D : Drive K B d L b F) (p : Profile K B d L b F Y T)

/-! ## Smoothing the profiles

The profiles are smooth already! But we only control one ordinary
derivative (and boxed second derivatives). We smooth quantitatively,
to afford a second derivative in the jet estimates. -/

def polished (k' : ℝ) := spray (E := ℝ) .full k'⁻¹ kernel

namespace Profile

include t p in
lemma test_polished (s) : Ev (Test B.tau (polished k (Y s))) := by
  evt [p.test s, t.ok] with h o
  exact h.spray _ _ _ o.clock (inv_nonneg.mpr K.pos.le)

include p in
lemma size_polished (s) : Size K (polished k (Y s)) (fun _ => d ^ 4) := by
  apply size_spray kernel _ _ (regular (p.test s)) (Ev.all continuous_const)
  intro y hy
  exact (p.size s).shift (dom_send hy .full _)

variable (K L) in
lemma cont_wt : Ev (Continuous (fun x => (L + rho k x) / rho k x)) :=
  Ev.all <| (continuous_const.add (rho_cont k)).div (rho_cont k)
    (fun x => (rho_pos K.pos x).ne')

include D p

lemma grad_shift (s) (y : ℋ Pt) (hy : K.g.Dom y k⁻¹) :
    Size K (fun x => grad4 (Y s) (x-y)) (fun x => (L + rho k x) / rho k x) :=
  ((p.grad s).shift hy).mono (fun x => by weigh! [hy, rho_shift K x y, D.bands.scales])

lemma difference (s) :
    Size K (Y s - polished k (Y s))
      (fun x => k⁻¹ * ((L + rho k x) / rho k x)) :=
  size_wash_error .full _ (regular (p.test s)) (cont_wt K L) (p.grad_shift D s)

/-- Similarly, half-period gap for original profiles. -/
lemma gap (s) :
    Size K (gap k (Y s)) (fun x => k⁻¹ * ((L + rho k x) / rho k x)) :=
  size_diff (regular (p.test s)) (half_vec K) (cont_wt K L) (p.grad_shift D s)

lemma spray_grad (s) (u : Seed) (j) :
    Size K (spray .full k⁻¹ u (pd j (Y s))) (fun x => (L + rho k x) / rho k x) :=
  size_spray u _ _ ((p.test s).mono fun h => (h.pd_right j).reg)
    (cont_wt K L) (fun _ hy => (p.grad_shift D s _ (dom_send hy .full k⁻¹)).coord j)

lemma grad_polished (s) :
    Size K (grad4 (polished k (Y s))) (fun x => (L + rho k x) / rho k x) :=
  Size.tuple fun j => (p.spray_grad D s kernel j).congr <| (p.test s).mono fun h =>
    (pd_spray .full _ kernel h.reg j).symm

lemma hes_polished (s) :
    Size K (hes4 (polished k (Y s))) (fun x => k * ((L + rho k x) / rho k x)) := by
  refine Size.tuple fun i => Size.tuple fun j => ?_
  filter_upwards [p.spray_grad D s (kernel.diff i) j] with z h
  change K.g.Dom (pd i (pd j (spray .full k⁻¹ kernel (Y s))) z.x) _
  apply reshape
  · evt [p.test s] with hy
    rewrite [pd_spray _ _ kernel hy.reg j, pd_spray _ _ kernel (hy.reg.pd' j)]
    rw [spray_pd .full kernel (inv_ne_zero K.pos.ne') (hy.reg.pd' j) i (.inl rfl), inv_inv]
  est
  weigh

end Profile

/-! ### Commutator with principal -/

lemma con_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Pt → E)} (h : ∀ x : ℋ Pt, ordinary.Sym ⊤ f x (con k x) 1)
    (x : ℋ Pt) {v : ℋ Pt} (hv : K.g.Dom v k⁻¹) :
    K.g.Dom (f x - f (x-v)) (k⁻¹ * (rho k x)⁻¹) := by
  apply Gauge.dom_segment_coord
  intro z hz
  have hd : K.g.Dom (x - z) k⁻¹ := by
    apply hv.mono_left
    evt [hz]
    rw [norm_sub_rev]
    rw [segment_symm] at hz
    simpa using norm_sub_le_of_mem_segment hz
  refine ⟨(h z).uc.diff le_top, fun i => ?_⟩
  simp only [sub_sub_cancel]
  apply ((hv.coord i).smul ((h z).con_grad.val.of_ordinary.coord i)).trans
  have hr := rho_shift K x (x-z)
  simp only [sub_sub_cancel] at hr
  weigh [hd, hr]

lemma bag_shift {y : ℋ Pt} (hy : Ev (y ∈ bag)) :
    K.g.Dom (k⁻¹ • y) k⁻¹ :=
  dom_send hy .full k⁻¹

namespace Profile
include t D p

omit D in
lemma div_wave (s) :
    Size K (Robust.divPrincipal B.W.G (Y s))
      (fun x => (L + rho k x) / rho k x ^ 2) := by
  filter_upwards [p.grad s, p.wave s] with z h g
  apply reshape
  · evt [t.ok, p.test s] with o h
    exact div_expand o.smooth_G h.reg _
  have hd : K.g.Dom (grad4 B.W.G z.x) (rho k z.x)⁻¹ :=
    (t.G z.x).con_grad.val.of_ordinary.trans (by weigh)
  est
  weigh

/-- Important: the polished second derivatives are much cheaper
when contracted against the principal matrix. Use a commutation
formula in divergence form that only needs controlled derivatives. -/
lemma wave_polished (s) :
    Size K (principal B.W.G (polished k (Y s)))
      (fun x => (L + rho k x) / rho k x ^ 2) := by
  let f : ℋ (Pt → Pt → ℝ) := fun y x =>
    kernel y • Robust.divPrincipal B.W.G (Y s) (x - k⁻¹ • y) +
      ∑ i, ∑ j, (k⁻¹)⁻¹ • pd i kernel y •
        (B.W.G x - B.W.G (x - k⁻¹ • y)) i j • pd j (Y s) (x - k⁻¹ • y)
  have e : Ev ((fun x => ∫ y, f y x ∂bagMeasure) =
      principal B.W.G (polished k (Y s))) := by
    evt [t.ok, p.test s] with o h
    exact funext fun x =>
      (principal_wash (inv_ne_zero K.pos.ne') h.reg o.smooth_G x).symm
  apply Size.congr _ e
  apply size_bag (f := f)
  · evt [t.ok, p.test s] with o h
    apply ContDiff.continuous (n := ∞) (𝕜 := ℝ)
    apply Smooth.contDiff
    intro z
    unfold Function.uncurry
    dsimp only [f, Robust.divPrincipal]
    est [o.smooth_G, h.reg]
  · exact Ev.all <| (continuous_const.add (rho_cont k)).div ((rho_cont k).pow 2)
      (fun _ => pow_ne_zero _ (rho_pos K.pos _).ne')
  intro y hy
  have h := bag_shift (K := K) hy
  have kg : K.g.Dom (grad4 kernel y) 1 := by
    apply Gauge.Dom.pi
    exact fun i => dom_seed (kernel.diff i) y
  filter_upwards [(p.div_wave t s).shift h, p.grad_shift D s _ h] with z h₁ h₂
  dsimp only [f]
  est [fun (i j : ℋ (Fin 4)) =>
    ((con_sub t.G z.x h).coord i).coord j]
  weigh! [h, rho_shift K z.x (k⁻¹ • y), D.bands.scales]

end Profile

/-! ### Advection error

On the exterior annulus a backward read by the mollifier still
lies where the transport equation holds. Extend the generator
smoothly away from this region to estimate a global commutator
error.
-/

/-- Smooth extension at cost `con`. -/
def drift (k' : ℝ) (B : Plate) (s : Bool) :=
  belt k'⁻¹ 1 (B.W.dirV s)

include t in
lemma drift_sym (s) (x : ℋ Pt) :
    ordinary.Sym ⊤ (drift k B s) x (con k x) 1 := by
  have hk : Ev (k⁻¹ ≤ 1) := by weigh
  by_cases hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)
  · exact ((sym_band ((Ev.all le_rfl).and hk) (hk.and (Ev.all le_rfl)) x).smul
      (t.dirV hx s)).mono (by weigh)
  apply Gauge.Sym.zero.congr
  evt [Ev.not_iff.mpr hx] with hx
  exact (belt_zero (inv_pos.mpr K.pos) one_pos _ (by price only [hx]))

/-- Integrand of the advection error. -/
def buffet (k' : ℝ) (B : Plate) (s : Bool) (F Y : ScalF) (y x : Pt) : ℝ :=
  let z := x - k'⁻¹ • y
  kernel y • ((∑ i, (drift k' B s x - drift k' B s z) i • pd i Y z)
    - (F x - F z))

namespace Profile
include t D p

lemma advect_size (s) :
    Size K (fun x => ∫ y, buffet k B s (F s) (Y s) y x ∂bagMeasure)
      (fun x => k⁻¹ * (L + rho k x) / rho k x ^ 2) := by
  have hc : Ev (∀ x, CAt 1 (drift k B s) x) :=
    Ev.forall_iff.mpr (fun x => (drift_sym t s x).uc 1 le_top)
  apply size_bag (f := buffet k B s (F s) (Y s))
  · evt [p.test s, D.test s, hc] with hy hf hc
    apply continuous_iff_continuousAt.mpr
    intro x
    have e : CAt 1 (Function.uncurry (buffet k B s (F s) (Y s))) x := by
      unfold Function.uncurry
      dsimp only [buffet]
      est [hy.reg, hf.reg]
    exact e.continuousAt
  · exact Ev.all <| (continuous_const.mul (continuous_const.add (rho_cont k))).div
      ((rho_cont k).pow 2) (fun _ => pow_ne_zero _ (rho_pos K.pos _).ne')
  intro y hy
  have h := bag_shift (K := K) hy
  filter_upwards [p.grad_shift D s _ h, (D.energy s).shift_X (regular (D.test s)) h] with z e f
  dsimp only [buffet]
  est [(con_sub (drift_sym t s) z.x h).coord]
  weigh [D.bands.scales, rhoP K z.x]

/-- We don't need any regularity for the error itself, just a Size
estimate on the annulus, and it's convenient to prove this by comparing
to a global expression (`advect_size`). -/
lemma gen_polished (s) :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x ∧ rad z.x ≤ 1/4) →
      K.g.Dom (B.W.gen s (polished k (Y s)) z.x - F s z.x)
        (k⁻¹ * (L + rho k z.x) / rho k z.x ^ 2 * z.b) := by
  filter_upwards [p.advect_size t D s] with z h
  intro hx
  refine reshape ?_ h
  evt [p.test s, p.equation s, D.bands.room, hx] with hy eqn hs hx
  have hk := inv_pos.mpr K.pos
  have good {x} (h : 3/4*b ≤ rad x) (h' : rad x ≤ 2/5) :
      drift k B s x = B.W.dirV s x := by
    exact (belt_open hk one_pos _
      (by price only [hs, hk, h]) (by price only [h'])).self_of_nhds
  rw [Twist.gen, polished, advect_wash _ hy.reg]
  apply integral_congr_ae
  filter_upwards [bag_ae] with y h
  let w := z.x - k⁻¹ • y
  have e : |rad z.x - rad w| ≤ 2*k⁻¹ := by
    unfold w
    vprice only [rad_lip z.x (z.x - k⁻¹ • y), hk, (show ‖y‖ ≤ 1 from (send_bounds h .full).1)]
  obtain ⟨ha, hb⟩ : 3/4*b ≤ rad w ∧ rad w ≤ 2/5 := by price only [hs, hx, e]
  dsimp only [buffet]
  rw [good (x := z.x) (by price only [hk, hs, hx]) (by price only [hx]), good ha hb,
    ← eqn _ ha hb, Twist.gen]
  simp only [w, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_sub_sub_cancel_right]

end Profile

/-! ## Outer ansatz

Use as carrier the quarter-shifted polarization of the leading
perturbation, modulated by the smoother profile. This avoids arbitrary
interaction coefficients being driven onto the singular focus.
-/

/-- Carrier for the matched correction; quarter-shifted so
one derivative on the oscillation produces the beam polarization. -/
def chime (k' : ℝ) (B : Plate) (s : Bool) :=
  carrier k' (signedTime s) (quarter (B.A s))

def pulse (k' : ℝ) (B : Plate) (s : Bool) (f : ScalF) (x : Pt) :=
  a k' • (f x • chime k' B s x)

/-- Outer ansatz. -/
def anthem (k' : ℝ) (B : Plate) (Y : Bool → ScalF) (x : Pt) :=
  ∑ s, pulse k' B s (polished k' (Y s)) x

namespace PlateOK
variable {B : Plate} (o : PlateOK M B) (k' : ℝ)
include o

lemma chime_smooth (s) : Smooth (chime k' B s) := by
  intro x
  by_cases hx : rad x = 0
  · refine (contDiffAt_const (c := (0 : Val))).congr_of_eventuallyEq
      ((o.center s x hx).mono fun y hy => ?_)
    change B.A s y = 0 at hy
    rw [chime, carrier, quarter, hy, smul_zero, osc_zero]
  · unfold chime
    est [regular_signedTime s hx, smooth_cpt (o.amp s)]

lemma pulse_test (s) {f} (hf : Test B.tau f) :
    Test B.tau (pulse k' B s f) :=
  (hf.smul_left (o.chime_smooth k' s)).smul (r := fun _ => a k') (by intro; est)

lemma anthem_supp (Y) : RadSupp (1/4) (anthem k' B Y) := by
  intro x hx
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [pulse, chime, carrier, quarter, o.far s x hx, smul_zero, osc_zero, smul_zero, smul_zero]

local notation "g" => (B.W.G)
local notation "c" => (low B.W.G B.c)

/-- The exact transport identity producing the beam source. -/
lemma pulse_wave (s) {x : Pt} (hx : 0 < rad x)
    {f : ScalF} (hf : Smooth f) (z : ℝ) :
    wave g c (pulse k' B s f) x - z • B.beam k' s x =
      (B.W.gen s f x - z) • B.beam k' s x +
      a k' • (k' • (-f x) •
        front g c (signedTime s) (osc (k' * signedTime s x) ∘ B.A s) x +
        wave g c (fun y => f y •
          (osc (k' * signedTime s x) ∘ quarter (B.A s)) y) x) := by
  let A := quarter (B.A s)
  let C : CTenF := fun y => f y • A y
  let θ := k' * signedTime s x
  have h := smooth_cpt (o.amp s)
  have hC : Smooth C := by intro; unfold C A; est
  have e : (fun y => f y • chime k' B s y) = carrier k' (signedTime s) C :=
    funext fun _ => (osc_smul ..).symm
  have ec : osc θ ∘ C = (fun y => f y • (osc θ ∘ A) y) :=
    funext fun _ => osc_smul ..
  have eq : osc θ ∘ quarter C = fun y => (-f y) • (osc θ ∘ B.A s) y := by
    funext y
    change osc θ (Complex.I • f y • A y) = _
    rw [smul_comm Complex.I]
    change osc θ (f y • quarter (quarter (B.A s)) y) = _
    rw [quarter_quarter, Pi.neg_apply, osc_smul, osc_neg, smul_neg, neg_smul]
    rfl
  have en : B.W.gen s (fun y => -f y) x = -B.W.gen s f x := by
    simp only [Twist.gen, pd_neg, smul_neg, Finset.sum_neg_distrib]
  unfold pulse
  rw [wave_smul_const _ _ (u := fun y => f y • chime k' B s y)
        (by est [o.chime_smooth k' s]), e,
    wave_carrier _ _ _ (A := C) (G_symm B.W x) (cAt_signed s hx) (by est),
    B.W.optical s hx, zero_smul, smul_zero, zero_add, eq, ec,
    front_smul _ _ _ (x := x) (u := osc θ ∘ B.A s) (f := fun y => -f y)
      (by est) (by unfold Function.comp; est),
    B.W.gen_front s hx, en, neg_mul_neg, Plate.beam]
  dsimp only [θ, A, Function.comp]
  vprice only

end PlateOK

variable {x : ℋ Pt}

namespace Table
include t

lemma tone (s) (θ : ℋ ℝ) (x : ℋ Pt) :
    K.g.Sym ⊤ (osc θ ∘ quarter (B.A s)) x (con k x) (rho k x)⁻¹ := by
  exact sym_osc (sym_quarter (t.amp s x)) θ

lemma chime_error (s) (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    K.g.Dom (jet k (chime k B s) x - B.ideal k s x) (k⁻¹ / rho k x ^ 2) := by
  exact (carrier_error (sym_quarter (t.amp s x)) s hx).trans (by weigh)

lemma chime_bound (s) (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    K.g.Dom (jet k (chime k B s) x) (rho k x)⁻¹ :=
  fill_diff ((t.chime_error s hx).trans (by weigh [radial K x])) (t.ideal_bound s x)

/-! Convenience estimates for lower-order terms. -/

lemma principal_matrix (x : ℋ Pt) : K.g.Dom (B.W.G x) 1 :=
  (t.G x).val.of_ordinary

lemma wave_lower (x : ℋ Pt) : K.g.Dom (low B.W.G B.c x) (rho k x)⁻¹ :=
  (t.lower x).val.of_ordinary.trans (by weigh [radial K x])

lemma wave_tone (s) (θ : ℋ ℝ) (x : ℋ Pt) :
    K.g.Dom (wave B.W.G (low B.W.G B.c) (osc θ ∘ quarter (B.A s)) x)
      ((rho k x)⁻¹ ^ 3) := by
  have h := t.tone s θ x
  unfold wave
  est [t.principal_matrix x, t.wave_lower x, h.con_grad.val, h.con_hes.val]
  weigh

end Table

/-! ### Modulator cross terms

Leibniz estimates used here and for the cutoff joining. -/

lemma jet_product {f : ℋ ScalF} {u : ℋ TenF} {r q : ℋ ℝ}
    (hf : Ev (Smooth f)) (hu : Ev (Smooth u))
    (hd : K.g.Dom (grad4 f x) r) (he : K.g.Dom (hes4 f x) (k*r))
    (hj : K.g.Dom (jet k u x) q) :
    K.g.Dom (jet k (fun y => f y • u y) x - f x • jet k u x) (k⁻¹ * r * q) := by
  apply reshape
  · evt [hf, hu]; exact jet_mul k (by est) (by est)
  est [jet_dom0 hj, jet_dom1 hj]
  weigh

/-- Background operator, expanded rather than divergence form
(compare `Q₀`). -/
def Plate.wave (B : Plate) := Radar.wave B.W.G (low B.W.G B.c)

include t in
lemma Table.wave_product {f : ℋ ScalF} {u : ℋ TenF} {r q n : ℋ ℝ}
    (hf : Ev (Smooth f)) (hu : Ev (Smooth u))
    (hd : K.g.Dom (grad4 f x) r)
    (hw : K.g.Dom (principal B.W.G f x) (r / rho k x))
    (hv : K.g.Dom (u x) q) (he : K.g.Dom (grad4 u x) (n * q))
    (hn : K.g.Dom (rho k x)⁻¹ n) :
    K.g.Dom (B.wave (fun y => f y • u y) x - f x • B.wave u x) (n * r * q) := by
  apply reshape
  · evt [hf, hu]
    unfold Plate.wave
    rewrite [wave_smul _ _ (x := x) (f := f) (u := u) (by est) (by est)]
    exact reorder ..
  est [t.principal_matrix x, t.wave_lower x]
  weigh [hn]
where
  reorder (a b c d : Val) : a+b+c+d-b = a+c+d := by abel

/-! ### Bounds for the ansatz -/

namespace Profile

include t p in
lemma anthem_test :
    Ev (Test B.tau (anthem k B Y)) := by
  evt [t.ok, ev_bool (p.test_polished t)] with o h
  exact Test.sum fun s => o.pulse_test k s (h s)

include t D p

lemma pulse_jet (s) :
    ∀ᶠ z in cell K, Ev (k⁻¹ ≤ rad z.x ∧ rad z.x ≤ 2) →
      K.g.Dom
        (jet k (pulse k B s (polished k (Y s))) z.x -
          (ε * Y s z.x) • B.ideal k s z.x)
        (ε * k⁻¹ * (L + rho k z.x) / rho k z.x ^ 2 * z.b) := by
  filter_upwards [p.size_polished s, p.difference D s, p.grad_polished D s,
    p.hes_polished D s] with z h e hd hh
  intro hx
  have hf := regular (p.test_polished t s)
  have hu := t.ok.mono (fun o => o.chime_smooth k s)
  apply reshape
  · evt [hf, hu]
    unfold pulse
    rewrite [jet_smul _ (x := z.x) (u := fun y => polished k (Y s) y • chime k B s y)
      (by est)]
    exact shift _ (polished k (Y s) z.x) _ _ (jet k (chime k B s) z.x) _
  simp only [Pi.sub_apply] at e
  est [jet_product hf hu hd (hh.trans (by weigh)) (t.chime_bound s hx),
    t.chime_error s hx, t.ideal_bound s z.x]
  weigh [D.bands, rhoP K z.x]
where
  shift (a f y : ℝ) (j u i : Jet Val) :
      a • j - (a * y) • i = a • ((j - f • u) + f • (u - i) - (y-f) • i) := by
    rw [mul_smul, ← smul_sub, smul_sub f, sub_smul]
    congr 1
    abel

/-- Frozen-phase contribution to the residual. -/
lemma no_phase_wave (s) :
    ∀ᶠ z in cell K, ∀ θ : ℋ ℝ,
      K.g.Dom
        (B.wave (fun y =>
          polished k (Y s) y • (osc θ ∘ quarter (B.A s)) y) z.x)
        ((L + rho k z.x) / rho k z.x ^ 3 * z.b) := by
  filter_upwards [p.size_polished s, p.grad_polished D s, p.wave_polished t D s] with z h hd hw
  intro θ
  have hu : Ev (Smooth (osc θ ∘ quarter (B.A s))) := by
    evt [t.ok] with o
    intro
    unfold Function.comp
    est [smooth_cpt (o.amp s)]
  have m := t.tone s θ z.x
  exact fill_diff
    ((t.wave_product (regular (p.test_polished t s)) hu hd (hw.trans (by weigh)) m.val
      m.con_grad.val .refl).trans (by weigh))
    ((h.smul (t.wave_tone s θ z.x)).trans (by weigh [D.bands, rhoP K z.x]))

lemma residual (s) :
    ∀ᶠ z in cell K, Ev (B.cut z.x ≠ 0) → Ev (b ≤ rad z.x ∧ rad z.x ≤ 1/4) →
      K.g.Dom
        (B.wave (pulse k B s (polished k (Y s))) z.x -
          F s z.x • B.beam k s z.x)
        (d / ε / rho k z.x ^ 2 * z.b) := by
  filter_upwards [p.size_polished s, p.gen_polished t D s, p.no_phase_wave t D s] with z h g w
  intro hc hx
  have ht : Ev (ε ^ 3 ≤ rad z.x) := by
    evt [D.bands.room, hx] with r hx; price only [r, hx, inv_pos.mpr K.pos]
  have hv := visible K (hx.mono fun h => by price only [h] : Ev (rad z.x ≤ 1))
  apply reshape
  · evt [p.test_polished t s, t.ok, hx, D.bands.bp] with hs o hx i
    exact o.pulse_wave k s (lt_of_lt_of_le i hx.1) hs.reg _
  unfold Plate.wave at w
  est [g hx, t.beam s z.x, t.transport s (k * signedTime s z.x) _ (hc.and ht)]
  weigh [D.bands, hx, hv, rhoP K z.x]

end Profile

variable (K) in
/-- Outer correction, or after joining, full correction with the same
outer estimates. -/
structure Outer (B : ℋ Plate) (d L b : ℋ ℝ)
    (F Y : ℋ (Bool → ScalF)) (v : ℋ TenF) : Prop where
  test : Ev (Test B.tau v)
  supp : Ev (RadSupp (1/4) v)
  close : ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
    K.g.Dom (jet k v z.x - model k B Y z.x)
      (ε * k⁻¹ * (L + rho k z.x) / rho k z.x ^ 2 * z.b) ∧
    (Ev (B.cut z.x ≠ 0) →
      K.g.Dom (B.wave v z.x - B.source k F z.x) (d / ε / rho k z.x ^ 2 * z.b))

lemma wave_zero (B : Plate) {u : TenF} {x} (h : u =ᶠ[𝓝 x] 0) :
    B.wave u x = 0 := by
  unfold Plate.wave wave
  simp only [principal_zero _ h, pd_congr _ (g := fun _ => 0) h, pd_const, mulV_zero,
    Finset.sum_const_zero, zero_add]

lemma PlateOK.model_supp {B : Plate} (o : PlateOK M B) (k' : ℝ) (Y) :
    RadSupp (1/4) (model k' B Y) := by
  intro x hx
  apply Finset.sum_eq_zero
  intro s _
  apply smul_eq_zero_of_right
  rw [Plate.ideal, o.far s x hx]
  simp only [oscJet, smul_zero, osc_zero]
  rfl

lemma PlateOK.source_supp {B : Plate} (o : PlateOK M B) (k' : ℝ) (F) :
    RadSupp (1/4) (B.source k' F) := by
  intro x hx
  apply Finset.sum_eq_zero
  intro s _
  rw [Plate.beam, o.far s x hx, osc_zero, smul_zero, smul_zero]

include t p D in
lemma Profile.outer : Outer K B d L b F Y (anthem k B Y) := by
  have hs : Ev (∀ s, Smooth (pulse k B s (polished k (Y s)))) := by
    evt [ev_bool (p.test_polished t), t.ok] with h o
    exact fun s => (o.pulse_test k s (h s)).reg
  refine ⟨p.anthem_test t, t.ok.mono (fun o => o.anthem_supp _ _), ?_⟩
  filter_upwards [eventually_all.mpr (p.pulse_jet t D), eventually_all.mpr (p.residual t D)]
    with z j w
  intro hx
  by_cases hf : Ev (1/4 < rad z.x)
  · constructor
    · refine reshape ?_ Gauge.Dom.zero
      evt [hf, t.ok] with hf o
      rw [jet_zero _ ((o.anthem_supp _ _).away hf), o.model_supp _ _ _ hf, sub_self]
    · refine fun _ => reshape ?_ Gauge.Dom.zero
      evt [hf, t.ok] with hf o
      rw [wave_zero _ ((o.anthem_supp _ _).away hf), o.source_supp _ _ _ hf, sub_self]
  have hz := hx.and ((Ev.not_iff.mpr hf).mono fun h => le_of_not_gt h)
  constructor
  · have h : Ev (k⁻¹ ≤ rad z.x ∧ rad z.x ≤ 2) := by
      evt [hz, D.bands.span] with hz hb; price only [hz, hb]
    refine reshape ?_ ((j true h).add (j false h))
    evt [hs]
    unfold anthem
    simp only [model, Fintype.sum_bool]
    rw [jet_add _ (by est) (by est), add_sub_add_comm]
  · intro hc
    refine reshape ?_ ((w true hc hz).add (w false hc hz))
    evt [hs]
    unfold anthem
    simp only [Plate.wave, Plate.source, Fintype.sum_bool]
    rw [wave_add _ _ (by est) (by est), add_sub_add_comm]

/-! ## Joining

Blend with radial cutoff around r=b. Show the result retains
the outer estimates for all r ≥ b. For r < b it agrees with the
inner field.
-/

def patch (b : ℝ) (u w : TenF) (x : Pt) := hood b x • ((w - u) x)

def blend (b : ℝ) (u w : TenF) (x : Pt) := u x + patch b u w x

lemma patch_zero {b : ℝ} (hb : 0 < b) {x} (hx : 2*b ≤ rad x) (u w) :
    patch b u w =ᶠ[𝓝 x] 0 :=
  (hood_zero hb hx).mono fun _ e => smul_eq_zero_of_left e _

variable {w u : ℋ TenF}
variable (out : Outer K B d L b F Y u) (inn : Inner K B d b Y w)

lemma Bands.outer (s : Bands K d L b) (hx : Ev (b ≤ rad x)) :
    Ev (b ≤ rho k x ∧ rho k x ≤ 2) := by
  evt [hx, radial K x, s.span] with hx h hs
  exact ⟨(le_min hs.2 hx).trans (le_add_of_nonneg_right (inv_pos.mpr K.pos).le), h.2⟩

include inn in
lemma Inner.smooth : Ev (Smooth w) := inn.ribbon.mono fun h => h.smooth

include inn t D in
lemma Inner.wave_residual :
    ∀ᶠ z in cell K, Ev (rad z.x ≤ 2*b) →
      K.g.Dom (B.wave w z.x - B.source k F z.x) (d / ε / rho k z.x ^ 2 * z.b) := by
  filter_upwards [inn.wave] with z h
  intro hx
  refine reshape ?_ (h hx)
  evt [hx, t.ok, inn.smooth, D.bands.bp, ev_bool D.supp] with hx o hw hb hf
  have e : B.source k F z.x = 0 := Finset.sum_eq_zero fun s _ =>
    smul_eq_zero_of_left (hf s z.x (.inl (by price only [hx, hb]))) _
  rw [e, sub_zero, o.Q₀_eq hw]
  rfl

namespace Outer

include out

lemma smooth : Ev (Smooth u) := regular out.test

include D in
lemma match_coarse :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (jet k u z.x - model k B Y z.x) (d * ε^3 / rho k z.x * z.b) := by
  filter_upwards [out.close] with z h
  exact fun hx => (h hx).1.trans (by weigh [D.bands.outer hx, D.bands])

include t D inn

/-- On the exterior, adding the patch costs as little as the errors
we're trying to preserve. -/
lemma patch_close :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (jet k (patch b u w) z.x)
        (ε * k⁻¹ * (L + rho k z.x) / rho k z.x ^ 2 * z.b) ∧
      (Ev (B.cut z.x ≠ 0) →
        K.g.Dom (B.wave (patch b u w) z.x) (d / ε / rho k z.x ^ 2 * z.b)) := by
  filter_upwards [inn.join, out.match_coarse D, out.close, inn.wave_residual t D]
    with z jw ju hu hw
  intro hx
  by_cases hf : Ev (2*b ≤ rad z.x)
  · have h : Ev (patch b u w =ᶠ[𝓝 z.x] 0) := by
      evt [hf, D.bands.bp] with hf hb; exact patch_zero hb hf u w
    exact ⟨reshape (h.mono fun hz => jet_zero k hz) Gauge.Dom.zero,
      fun _ => reshape (h.mono fun hz => wave_zero _ hz) Gauge.Dom.zero⟩
  have hi := (Ev.not_iff.mpr hf).mono fun h => (lt_of_not_ge h).le
  -- Matching on the overlap; both jets there get compared to the same model.
  have hj : K.g.Dom (jet k (w-u) z.x) (d * ε^3 / rho k z.x * z.b) := by
    refine reshape ?_ ((jw (hx.and hi)).sub (ju hx))
    evt [inn.smooth, out.smooth] with g h
    rw [jet_sub k (by est) (by est), sub_sub_sub_cancel_right]
  have c := D.bands.hood_sym z.x
  have hc : Ev (Smooth (hood b)) := Ev.all (hood_smooth _)
  have hd : Ev (Smooth (w-u)) := by
    evt [inn.smooth, out.smooth] with g h; intro; est
  constructor
  · refine fill_diff
      ((jet_product hc hd c.con_grad.val
        (c.con_hes.val.trans (by weigh [radial K z.x])) hj).trans ?_)
      ((c.val.smul hj).trans ?_) <;> weigh [D.bands, D.bands.close hi]
  · intro hit
    have he : K.g.Dom (B.wave (w-u) z.x) (d / ε / rho k z.x ^ 2 * z.b) := by
      refine reshape ?_ ((hw hi).sub ((hu hx).2 hit))
      evt [inn.smooth, out.smooth] with g h
      rw [sub_sub_sub_cancel_right]
      exact wave_sub _ _ (by est) (by est)
    exact fill_diff
      ((t.wave_product hc hd c.con_grad.val
        ((dom_principal (t.principal_matrix z.x) c.con_hes.val).trans (by weigh))
        (jet_dom0 hj) (jet_dom1 hj) (by weigh [radial K z.x])).trans (by weigh))
      ((c.val.smul he).trans (by weigh))

lemma stitch :
    ∃ v : ℋ TenF, Outer K B d L b F Y v ∧
      Ev (∀ x, rad x < b → v =ᶠ[𝓝 x] w) := by
  have hp : Ev (Test B.tau (patch b u w)) := by
    evt [out.test, inn.ribbon, D.bands.bp, t.ok] with hu hw hb o
    have e : patch b u w = (fun x => hood b x • w x) - (fun x => hood b x • u x) :=
      funext fun _ => smul_sub ..
    rw [e]
    exact (hw.hood_test hb o.clock.continuous).sub (hu.smul (hood_smooth _))
  refine ⟨blend b u w, ⟨?_, ?_, ?_⟩, ?_⟩
  · evt [out.test, hp] with hu hp
    exact hu.add hp
  · evt [out.supp, D.bands.bp, D.bands.tiny 8] with hu hb ht
    intro x hx
    rw [blend, hu x hx, zero_add]
    exact (patch_zero hb (by price only [hx, ht] : 2*b ≤ rad x) u w).self_of_nhds
  · filter_upwards [out.close, out.patch_close t D inn] with z h g
    intro hx
    constructor
    · refine reshape ?_ ((h hx).1.add (g hx).1)
      evt [out.smooth, regular hp] with hu hp
      unfold blend
      rw [jet_add _ (by est) (by est), add_sub_right_comm]
    · refine fun hc => reshape ?_ (((h hx).2 hc).add ((g hx).2 hc))
      evt [out.smooth, regular hp] with hu hp
      unfold blend Plate.wave
      rw [wave_add _ _ (by est) (by est), add_sub_right_comm]
  · evt [D.bands.bp] with hb
    intro x hx
    filter_upwards [hood_one hb hx] with y hy
    rw [blend, patch, hy, one_smul, Pi.sub_apply, add_sub_cancel]

end Outer

/-! ## Outer parity mechanism

Anti-parity of ideal jets, including with transported profiles.
-/

lemma cell_back {p : LProbe Pt → Prop} (h : ∀ᶠ z in cell K, p z) :
    ∀ᶠ z in cell K, p ⟨back k z.x, z.b⟩ := by
  have e : Ev (MeasurePreserving (back k) volume volume) :=
    Ev.all (measurePreserving_sub_right ..)
  rw [cell, eventually_map] at h ⊢
  refine Eventually.mono ((LProbe.tendsto_mp e).eventually h) fun z hz => ?_
  change p ⟨back k z.x, √(rho k (back k z.x)) ^ 3 * z.b⟩ at hz
  simp only [rho_back] at hz
  exact hz

lemma rad_back (k' : ℝ) (x : Pt) : rad (back k' x) = rad x := by
  rw [Corner.rad, tail_back]
  rfl

lemma ray_back (k' : ℝ) (s) (x : Pt) : ray s (back k' x) = ray s x := by
  unfold ray normal Corner.dir
  simp only [tail_back]

include t in
lemma Table.ideal_parity (s) (x : ℋ Pt) :
    K.g.Dom (B.ideal k s x + B.ideal k s (back k x)) (k⁻¹ * (rho k x)⁻¹) := by
  apply reshape
  · apply Ev.all; intro
    unfold Plate.ideal
    rewrite [signedTime_back k K.pos.ne', ray_back, oscJet_sub_pi]
    rw [← sub_eq_add_neg, oscJet_sub, ← smul_sub]
  refine dom_oscJet ?_ (dom_ray s x) _
  change K.g.Dom (Complex.I • gap k (B.A s) x) _
  est [(con_gap k (s := fun r => r⁻¹) (t.amp s) x).val]
  weigh

include t D p in
lemma Profile.model_parity :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (model k B Y z.x + model k B Y (back k z.x))
        (d * ε^3 / rho k z.x * z.b) := by
  filter_upwards [eventually_all.mpr p.size, eventually_all.mpr (p.gap D)] with z h g
  intro hx
  unfold model
  simp only [← Finset.sum_add_distrib]
  apply Gauge.Dom.sum
  intro s _
  have hi := t.ideal_bound s (back k z.x)
  simp only [rho_back] at hi
  apply reshape
  · exact Ev.all (reorder ..)
  dsimp only [Radar.gap, slide, Function.comp, Pi.sub_apply] at g
  est [t.ideal_parity s z.x]
  weigh [D.bands.outer hx, D.bands]
where
  reorder (a y z : ℝ) (i j : Jet Val) :
      (a*y) • i + (a*z) • j = (a*y) • (i+j) - (a*(y-z)) • j := by
    rw [smul_add, mul_sub, sub_smul]
    abel

include out t D p in
lemma Outer.parity :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (both k (jet k u) z.x) (d * ε^3 / rho k z.x * z.b) := by
  filter_upwards [out.match_coarse D, cell_back (out.match_coarse D),
    p.model_parity t D] with z h g e
  intro hx
  simp only [rad_back, rho_back] at g
  refine fill_diff ?_ (e hx)
  unfold both slide
  simp only [Pi.add_apply, Function.comp_apply, add_sub_add_comm]
  exact (h hx).add (g hx)

/-! ### Contracting Hessians -/

def pinch (v : Pt) : Jet Val →ₗ[ℝ] Four Val where
  toFun j := ∑ i, v i • j.2.2 i
  map_add' _ _ := by
    simp only [Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
      RingHom.id_apply]

lemma pinch_eq (v : Pt) (j) (i) :
    pinch v j i = ∑ n, v n • j.2.2 n i :=
  Finset.sum_apply i Finset.univ (fun n => v n • j.2.2 n)

lemma pinch_model (m) (x : Pt) (k' : ℝ) (B : Plate) (Y) :
    pinch (omega m x) (model k' B Y x) = 0 := by
  rw [model, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_smul]
  apply smul_eq_zero_of_right
  funext i
  have h := omega_ray s x m
  unfold dotProduct at h
  simp only [Plate.ideal, oscJet, pinch_eq, smul_smul, mul_neg, ← mul_assoc, ← Finset.sum_smul,
    Finset.sum_neg_distrib, ← Finset.sum_mul, h, zero_mul, neg_zero, zero_smul, Pi.zero_apply]

lemma pinch_jet (m) (x : Pt) {u : TenF} (hu : Smooth u) {k' : ℝ} (h : k' ≠ 0) :
    turn m (grad4 u) x = k'^2 • pinch (omega m x) (jet k' u x) := by
  funext i
  rw [turn_grad _ (by est), turn_sum_pd, Pi.smul_apply, pinch_eq, jet, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  change _ = k'^2 • omega m x n • (k'⁻¹)^2 • hes4 u x n i
  rw [smul_comm (k'^2), inv_pow, smul_inv_smul₀ (pow_ne_zero _ h)]
  rfl

lemma pinch_bound (m) {j : ℋ (Jet Val)} {r : ℋ ℝ} (h : K.g.Dom j r) :
    K.g.Dom (pinch (omega m x) j) (rad x * r) := by
  change K.g.Dom (∑ i, omega m x i • j.2.2 i) _
  est

lemma grad_local {u v : TenF} {x} (h : u =ᶠ[𝓝 x] v) :
    grad4 u =ᶠ[𝓝 x] grad4 v :=
  h.eventuallyEq_nhds.mono fun _ h => grad_congr h

include out D in
lemma Outer.angle (m) :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (turn m (grad4 u) z.x) (ε * k / rho k z.x * z.b) := by
  filter_upwards [out.close] with z h
  intro hx
  apply reshape
  · evt [out.smooth] with hu; exact pinch_jet m z.x hu K.pos.ne'
  by_cases hz : Ev (rad z.x ≤ 1)
  · have g := pinch_bound m (x := z.x) (h hx).1
    simp only [map_sub, pinch_model, sub_zero] at g
    est
    weigh [visible K hz, radial K z.x, D.bands]
  refine reshape ?_ Gauge.Dom.zero
  evt [Ev.not_iff.mpr hz, out.supp] with hz hs
  rw [jet_zero _ (hs.away (by price only [hz])), map_zero, smul_zero]

/-! ### Interaction on exterior

Applying the fast coefficients on the exterior costs little in the
forcing norm thanks to model cancellation. This applies to our
patched solution on the whole exterior. On the overlap apply it
also to the unblended inner field since that's used for the peal.
-/

include t D in
lemma Table.hit_outer {z : LProbe Pt} (hx : Ev (b ≤ rad z.x))
    (hy : ∀ s, K.g.Dom (Y s z.x) (d^4 * z.b))
    (hj : K.g.Dom (jet k u z.x - model k B Y z.x) (d * ε^3 / rho k z.x * z.b)) :
    K.g.Dom (applyJet k B.H u z.x) (d / rho k z.x ^ 2 * z.b) := by
  refine fill_diff ?_ ((t.model_cancel hy).trans (by weigh [D.bands, D.bands.outer hx]))
  simp only [applyJet, ← Op.run_sub]
  exact (dom_run (t.fast _).val hj).trans (by weigh)

include t D inn p in
lemma Inner.peal_outer :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (Radar.peal k B b w z.x) (d / rho k z.x ^ 2 * z.b) := by
  filter_upwards [eventually_all.mpr p.size, inn.join] with z hy hj
  intro hx
  by_cases hf : Ev (2*b ≤ rad z.x)
  · refine reshape ?_ Gauge.Dom.zero
    evt [hf, D.bands.bp] with hf hb
    exact smul_eq_zero_of_left (hood_zero hb hf).self_of_nhds _
  have hi := (Ev.not_iff.mpr hf).mono fun h => (lt_of_not_ge h).le
  exact ((hood_dom K b _).smul (t.hit_outer D hx hy (hj (hx.and hi)))).trans (by weigh)

include out t D p in
lemma Outer.size :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x) →
      K.g.Dom (jet k u z.x) (d * ε / rho k z.x * z.b) := by
  filter_upwards [out.match_coarse D, eventually_all.mpr p.size] with z h hy
  intro hx
  refine fill_diff ((h hx).trans (by weigh)) ?_
  refine Gauge.Dom.sum _ fun s _ => ?_
  est [t.ideal_bound s z.x]
  weigh [D.bands]

lemma core (s : Bands K d L b) (h : ¬ Ev (b ≤ rad x)) :
    Ev (rad x < b) ∧ Ev (rad x ≤ 2*b) ∧ Ev (rad x ≤ 1) := by
  have hx := (Ev.not_iff.mpr h).mono fun h => lt_of_not_ge h
  have hi : Ev (rad x ≤ 2*b) := by evt [hx, s.bp] with hx hb; price only [hx, hb]
  exact ⟨hx, hi, s.inside hi⟩

/-! ## The resulting match -/

lemma fill_inner {E : Type} [Norm E] {f g : ℋ (Pt → E)} {r q : ℋ ℝ}
    (s : Bands K d L b)
    (ho : ∀ᶠ z in cell K, Ev (b ≤ rad z.x) → K.g.Dom (f z.x) (r / rho k z.x * z.b))
    (hi : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) → K.g.Dom (g z.x) (q / rho k z.x * z.b))
    (h : K.g.Dom q r) (e : Ev (∀ x, rad x < b → f x = g x)) : XB K f r := by
  filter_upwards [ho, hi] with z u v
  by_cases hz : Ev (b ≤ rad z.x)
  · exact u hz
  obtain ⟨hx, _, hi⟩ := core s hz
  exact reshape (by evt [e, hx]; exact e _ hx) ((v hi).trans (by weigh [h]))

include out inn D t p in
lemma Outer.toMatch (he : Ev (∀ x, rad x < b → u =ᶠ[𝓝 x] w)) :
    Match K B d F u := by
  refine ⟨out.test, ?_, ?_, ?_, ?_, ?_⟩
  · refine fill_inner D.bands (out.size t D p) inn.size (by weigh [D.bands]) ?_
    evt [he]; exact fun x hx => jet_congr k (he x hx)
  · intro m
    refine fill_inner D.bands (out.angle D m) (inn.angle m) (by weigh [D.bands]) ?_
    evt [he]; exact fun x hx => turn_congr _ (grad_local (he x hx))
  · refine fill_inner D.bands (out.parity t D p) inn.parity (by weigh [D.bands]) ?_
    evt [he]
    intro x hx
    exact congrArg₂ (· + ·) (jet_congr k (he x hx))
      (jet_congr k (he (back k x) (by rw [rad_back]; exact hx)))
  · filter_upwards [out.close, inn.wave_residual t D] with z h g
    by_cases hz : Ev (B.cut z.x = 0)
    · refine reshape ?_ Gauge.Dom.zero
      evt [hz]; rw [hz, zero_smul]
    have hc : K.g.Dom (B.cut z.x) 1 := .of_le <| by
      evt [t.ok] with o
      simpa only [Real.norm_eq_abs, abs_one] using o.cut_bound z.x
    refine reshape (y := B.cut z.x • (B.wave u z.x - B.source k F z.x)) ?_ ?_
    · evt [t.ok, out.smooth] with o hu; rw [o.Q₀_eq hu]; rfl
    refine (hc.smul ?_).congr_right (Ev.all (one_mul _))
    by_cases hx : Ev (b ≤ rad z.x)
    · exact (h hx).2 (Ev.not_iff.mpr hz)
    obtain ⟨hx, hi, _⟩ := core D.bands hx
    refine reshape ?_ (g hi)
    evt [hx, he]
    unfold Plate.wave
    rw [wave_congr _ _ (he _ hx)]
  · refine ⟨peal k B b w, inn.peal, ?_⟩
    filter_upwards [inn.peal_outer t D p, out.match_coarse D, eventually_all.mpr p.size]
      with z g h hy
    by_cases hx : Ev (b ≤ rad z.x)
    · exact (t.hit_outer D hx hy (h hx)).sub (g hx)
    refine reshape ?_ Gauge.Dom.zero
    evt [he, D.bands.bp, (core D.bands hx).1] with he hb hx
    rw [Pi.sub_apply, peal, (hood_one hb hx).self_of_nhds, one_smul]
    unfold applyJet
    rw [jet_congr k (he _ hx), sub_self]

/-- The coefficient table suffices to bridge the vertex in the game,
for arbitrary driving profiles meeting the rough energy requirements. -/
public theorem Table.bridgeable {K : Scale} {M : ℝ} {B : ℋ Plate} (t : Table K M B)
    (d : ℋ ℝ) : Bridgeable K B d := by
  intro L b F D
  obtain ⟨Y, T, p⟩ := t.profiles D
  obtain ⟨w, inn⟩ := p.inner t D.bands
  obtain ⟨u, out, he⟩ := (p.outer t D).stitch t D inn
  exact ⟨u, out.toMatch t D p inn he⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
