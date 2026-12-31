module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.Analysis.AsymptoticField.StandardScale.Definition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.RippleAux.ArclengthFourierTesting

/-!
# Ripple, III: Fourier response and assembly

Main density variation: the pulse derivative times the mixed Hessian, with a
speed factor. Speed itself and all other density terms only respond at order
the *undifferentiated* pulse; the phase drift is handled by parts. Sampling
the phases on the narrow pulse windows gives the Fourier response.

After column normalization, the test matrix is, up to small errors:

sample matrix × diagonal (phase at each site) × Vandermonde (sites).

The determinant is a unit even with only poly-log losses.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Meridian
open scoped FastCol

namespace RippleAux

variable [Scale]
open Filter Function Topology

variable {m : ℕ} {L ε : 𝓡} {Y X Z : 𝓡 → Plane}

/-! ## Pointwise response -/

theorem hess_error (k : ℕ) {x u v w : Plane} {q : 𝓡}
    (hx : cmag x ≼ₚ 1) (hu : cmag u ≼ₚ 1)
    (hv : cmag v ≼ₚ 1) (hw : cmag w ≼ₚ 1) (hq : q ≼ₚ 1) :
    hess k (x + q • v) (u + q • w) (u + q • w) - hess k x u u ≼ₚ q := by
  let f (t : 𝓡) := hess k (x + t • v) (u + t • w) (u + t • w)
  obtain ⟨s, hs, e⟩ := mvt (show Regular f by unfold f; fun_prop) 0 q
  have hs' := abs_sub_left_of_mem_uIcc hs
  rw [sub_zero, sub_zero] at hs'
  have hs : s ≼ₚ 1 := by ctrop [hs', hq]
  have line {x v : Plane} (hx : cmag x ≼ₚ 1) (hv : cmag v ≼ₚ 1) :
      Smooth (fun t => x + t • v) s := by
    simpa only [sub_zero] using smooth_line hx hv (show (0 : 𝓡) ≼ₚ 1 by ctrop) hs
  have jet : Smooth f s := (line hx hv).hess_jet (line hu hw) (line hu hw) k
  rw [sub_zero, show f 0 = hess k x u u by simp [f]] at e
  actrop [e, (jet_deriv jet).scalar]

theorem expand (k : ℕ) (x u v : Plane) (b : 𝓡) :
    hess k x (u + b • v) (u + b • v) =
      hess k x u u + 2 * b * hess k x u v + b ^ 2 * hess k x v v := by
  rw [hess_add, hess_smul, hess_comm _ _ u, hess_add, hess_smul,
    hess_comm _ _ v (u + b • v), hess_add, hess_smul, hess_comm _ _ v u]
  ring

theorem turn (v : Plane) (b : 𝓡) (hv : 1 ≼ₐ rad v) (hu : rad v ≼ₐ 1) :
    rad (v + b • perp v) - rad v ≼ₐ b ^ 2 := by
  let u := v + b • perp v
  have eq : (rad u + rad v) * (rad u - rad v) = b ^ 2 * rad v ^ 2 := by
    rw [← sq_sub_sq, sq_rad, sq_rad]
    unfold u
    rw [rsq_add, dot_smul_right, dot_perp, wedge_self, neg_zero, mul_zero, mul_zero,
      add_zero, add_sub_cancel_left, rsq_smul, rsq_perp]
  ctrop [eq, hv, hu, rad_nonneg v, rad_nonneg u]

variable {p : Sites m L ε} {a k : 𝓡}

namespace Train

variable (h : Train p X Z a) {s : 𝓡}
include h

theorem quadratic (s) : deriv (p.pulse a) s ^ 2 ≼ₚ a * p.weight s := by
  ctrop [p.deriv_bound a s, h.tiny 3, p.weight_ge s, δpos]

theorem speed_err (hs : s ∈ Icc 0 L) :
    speed Z s - speed X s ≼ₚ a * p.weight s := by
  let u := deriv X s + deriv (p.pulse a) s • normal X s
  have e : rad u - speed X s ≼ₚ a * p.weight s := by
    have t := turn (deriv X s) (deriv (p.pulse a) s) (h.old.speed_big s) (h.old.speed_small s)
    change rad u - speed X s ≼ₐ _ at t
    ctrop [t, h.quadratic s]
  have w := abs_rad_sub_rad_le (deriv Z s) u
  rw [show deriv Z s - u = _ from sub_eq_iff_eq_add'.mpr (h.vel s hs)] at w
  rw [← sub_add_sub_cancel _ (rad u), speed]
  ptrop [e, w, p.pulse_bound a s, (h.old.toLoop.normal_loop.der.smooth s).eval]

theorem test_err (hs : s ∈ Icc 0 L) (i) :
    test Z i s - test X i s - 2 * deriv (p.pulse a) s * mixed X i s ≼ₚ a * p.weight s := by
  let u := deriv X s + deriv (p.pulse a) s • normal X s
  have x := h.old.smooth s
  have n := h.old.toLoop.normal_loop.smooth s
  have hu : cmag u ≼ₚ 1 := by
    actrop [(jet_deriv x).eval, n.eval, p.deriv_bound a s, h.tiny 1]
  have he : test Z i s - hess (i + 1) (X s) u u ≼ₚ p.pulse a s := by
    rw [test, h.move s hs, h.vel s hs]
    exact hess_error _ x.eval hu n.eval (jet_deriv n).eval (p.smooth h.tiny s).scalar
  unfold u at he
  rw [expand, ← sub_sub, ← sub_sub] at he
  rw [mixed]
  nth_rw 2 [test]
  ctrop [he, p.pulse_bound a s, h.quadratic s, (x.hess_jet n n (i + 1)).scalar]

theorem arc_err (hs : s ∈ Icc 0 L) :
    arc Z s - arc X s ≼ₚ a * δ := by
  have z := h.new.run.reg.ni
  have x := h.old.run.reg.ni
  rw [arc, arc, ← intervalIntegral_sub z.onSet x.onSet]
  have e := p.paid (b := a) hs (z.sub x) (fun _ ht => by actrop [h.speed_err ht])
  actrop [e]

theorem phase_err (hs : s ∈ Icc 0 L) (k) :
    cmag (phase L Z k s - phase L X k s) ≼ₚ k * (a * δ) := by
  have q : arc Z s / arc Z L - arc X s / arc X L ≼ₚ (a * δ) := by
    rw [div_sub_div _ _ h.new.arc_ne h.old.arc_ne]
    -- telescope numerator
    rw [show arc Z s * arc X L - arc Z L * arc X s =
      (arc Z s - arc X s) * arc X L - arc X s * (arc Z L - arc X L) by ring]
    ctrop [h.arc_err hs, h.arc_err (right_mem_Icc.mpr h.old.Lpos.le),
      h.old.arc_big, h.old.arc_small, h.new.arc_big,
      h.old.arc_size s, hs.1, hs.2, h.old.Lsmall]
  unfold phase cchar
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  have lip := wave_lip (2 * cpi * k * (arc Z s / arc Z L)) (2 * cpi * k * (arc X s / arc X L))
  rw [← mul_sub] at lip
  ptrop [lip, q]

/-! ## Separating the background and the derivative signal -/

/-- Before-pulse density per arclength. -/
def drift (X : 𝓡 → Plane) (i : ℕ) (s) := density X i s / speed X s

def ratio (X Z : 𝓡 → Plane) (i : ℕ) (s) := mixed X i s / speed Z s

theorem drift_loop (i) : Loop L (drift X i) :=
  h.old.divide (h.old.density_loop i)

theorem ratio_loop (i) : Loop L (ratio X Z i) :=
  h.new.divide (h.old.toLoop.mixed_loop i)

/-- Background, expressed with new arclength element. -/
def background (X Z : 𝓡 → Plane) (i : ℕ) (s) :=
  drift X i s * speed Z s

/-- Main change in density is the derivative of this. -/
def front (p : Sites m L ε) (X Z : 𝓡 → Plane) (a : 𝓡) (i : ℕ) (s) :=
  2 * p.pulse a s * ratio X Z i s

theorem regular_background (i) : Regular (background X Z i) :=
  (h.drift_loop i).reg.mul h.new.run.reg

theorem regular_front (i) : Regular (front p X Z a i) :=
  ((RegularOn.const _).mul (p.regular_pulse a)).mul (h.ratio_loop i).reg

theorem density_err (hs : s ∈ Icc 0 L) (i) :
    density Z i s - background X Z i s - deriv (front p X Z a i) s ≼ₚ a * p.weight s := by
  let e := a * p.weight s
  have r := h.ratio_loop i
  have de : deriv (front p X Z a i) s * speed Z s -
      2 * deriv (p.pulse a) s * mixed X i s ≼ₚ e := by
    unfold front
    have ratio_val : ratio X Z i s * speed Z s = mixed X i s :=
      div_mul_cancel₀ _ (h.new.speed_pos s).ne'
    rw [deriv_fun_mul ((diff (p.regular_pulse a) s).const_mul _) (diff r.reg s),
      deriv_const_mul_field, add_mul, mul_assoc (_ * _), ratio_val, add_sub_cancel_left]
    ctrop [p.pulse_bound a s, (r.der.smooth s).scalar, h.new.speed_small s]
  have be : background X Z i s * speed Z s - test X i s ≼ₚ e := by
    have old : drift X i s * speed X s ^ 2 = test X i s := by
      rw [drift, sq, ← mul_assoc, div_mul_cancel₀ _ (h.old.speed_pos s).ne',
        density, div_mul_cancel₀ _ (h.old.speed_pos s).ne']
    rw [background, mul_assoc, ← sq, ← old, ← mul_sub, sq_sub_sq]
    ctrop [((h.drift_loop i).smooth s).scalar, h.speed_err hs,
      h.new.speed_small s, h.old.speed_small s]
  suffices (density Z i s - background X Z i s - deriv (front p X Z a i) s) * speed Z s ≼ₚ e by
    ctrop [this, h.new.speed_big s]
  rw [sub_mul, sub_mul, density, div_mul_cancel₀ _ (h.new.speed_pos s).ne']
  rw [← sub_sub_sub_cancel_right (test Z i s) _ (test X i s), sub_right_comm,
    ← sub_sub_sub_cancel_right (test Z i s - _) _ (2 * deriv (p.pulse a) s * mixed X i s)]
  ctrop [be, de, h.test_err hs i]

/-- Though phase change has a frequency cost, parts gains it back. -/
theorem background_small (hk : k ∈ band) (i : Fin m) :
    cmag (osc L Z k (background X Z i.val)) ≼ₚ a * δ := by
  let d := drift X i.val
  have m := mode hk
  have hd := h.drift_loop i.val
  have zero := hd.periodic 0
  rw [zero_add] at zero
  -- Compare after integration by parts, so now the integrand is
  -- the old density-per-arclength's derivative.
  have cmp : cmag (osc L Z k (deriv d) - osc L X k (deriv d)) ≼ₚ k * (a * δ) := by
    have z := h.new.ni_osc hd.der.reg.ni k
    have x := h.old.ni_osc hd.der.reg.ni k
    rw [osc, osc, ← intervalIntegral_sub z x]
    obtain ⟨s, hs, e⟩ := NearlyInternalOn.exists_cmag_intervalIntegral_le (z.sub x)
    rw [uIcc_of_le p.Lpos.le] at hs
    rw [sub_zero, ← smul_sub] at e
    actrop [e, p.Lsmall, (hd.der.smooth s).scalar, h.phase_err hs k]
  have noise : cmag (osc L X k (deriv d)) ≼ₚ k * (a * δ) := by
    have e : osc L X k (deriv d) = -(freq L X k * coeff L X i.val k) :=
      h.old.ibp_div (h.old.density_loop i.val) m.int
    rw [e, cmag_neg, mag_mul]
    ctrop [h.old.freq_size k, h.low k hk i]
  have e : osc L Z k (deriv d) = -(freq L Z k * osc L Z k (background X Z i.val)) :=
    h.new.ibp hd.reg zero m.int
  have bd : cmag (osc L Z k (deriv d)) ≼ₚ k * (a * δ) := by actrop [cmp, noise]
  rw [e, cmag_neg, mag_mul] at bd
  ctrop [bd, h.new.freq_size k, m.big]

/-- The density pulse after integrating by parts: differentiating
phase contributes a speed factor, canceled exactly. The frequency factor
is kept outside (it is essential to dominate lower-order errors). -/
def signal (p : Sites m L ε) (X : 𝓡 → Plane) (a : 𝓡) (i : ℕ) (s) :=
  2 * p.pulse a s * mixed X i s

theorem respond (hk : k ∈ band) (i : Fin m) :
    cmag (coeff L Z i.val k + freq L Z k * osc L Z k (signal p X a i.val)) ≼ₚ a * δ := by
  have z := (h.new.density_loop i.val).reg
  have b := h.regular_background i.val
  have f := h.regular_front i.val
  have ff := regular_deriv f
  have err : cmag (osc L Z k (fun s => density Z i.val s - background X Z i.val s -
      deriv (front p X Z a i.val) s)) ≼ₚ a * δ :=
    p.paid (right_mem_Icc.mpr p.Lpos.le) (((z.sub b).sub ff).ni.smul (h.new.ni_phase k))
      (fun s hs => by actrop [h.density_err hs i.val, mag_phase L Z k s])
  have ends : front p X Z a i.val L = front p X Z a i.val 0 := by
    rw [front, front, (p.off a (.inr p.end_le)).eq_of_nhds,
      (p.off a (.inl rfl)).eq_of_nhds, mul_zero, zero_mul, zero_mul]
  have eq : (fun s => front p X Z a i.val s * speed Z s) = signal p X a i.val := by
    funext s
    rw [signal, front, ratio, mul_assoc, div_mul_cancel₀ _ (h.new.speed_pos s).ne']
  rw [h.new.osc_sub (z.sub b) ff, h.new.osc_sub z b, h.new.ibp f ends (mode hk).int,
    eq, sub_right_comm, sub_neg_eq_add] at err
  unfold coeff
  actrop [err, h.background_small hk i]

/-! ## Sampling -/

/-- After normalization by amplitude × width × frequency, each
sample site's contribution is sampled Hessian × phase. -/
def lead (p : Sites m L ε) (X Z : 𝓡 → Plane) (i : Fin m) (k : 𝓡) : 𝓒 :=
  ∑ j, sampleMatrix p X i j • phase L Z k (p.c j)

theorem sample (hk : k ∈ band) (i : Fin m) :
    cmag (osc L Z k (signal p X a i.val) - (2 * a * δ) • lead p X Z i k) ≼ₚ a * (k * δ) * δ := by
  let g s := (2 * a) • mixed X i.val s • phase L Z k s
  have m := h.old.toLoop.mixed_loop i.val
  have lip s t : cmag (g s - g t) ≼ₚ a * k * (s - t) := by
    obtain ⟨u, _, e⟩ := mvt m.reg t s
    unfold g
    rw [← smul_sub, ← sub_add_sub_cancel _ (mixed X i.val t • phase L Z k s),
        ← sub_smul, ← smul_sub]
    actrop [e, (m.der.smooth u).scalar, (m.smooth t).scalar, mag_phase L Z k s,
      h.new.phase_lip k s t, (mode hk).big]
  let samp s := ∑ j, bump (p.c j) δ s • g (p.c j)
  have term j : NearlyInternal (fun s => bump (p.c j) δ s • g (p.c j)) :=
    (regular_bump _ _).ni.smul (NearlyInternalOn.const _)
  have ns : NearlyInternal samp := NearlyInternalOn.sum fun _ _ => term _
  have eq : intervalIntegral 0 L samp = (2 * a * δ) • lead p X Z i k := by
    unfold samp lead
    rw [intervalIntegral_sum (fun _ _ => (term _).onSet), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = intervalIntegral 0 L (bump (p.c j) δ) • g (p.c j) :=
        intervalIntegral_smul_const (regular_bump _ _).ni.onSet _
      _ = _ := by rw [p.mass, mul_comm _ δ, mul_smul]; rfl
  have n : NearlyInternal (fun s => signal p X a i.val s • phase L Z k s) :=
    (((RegularOn.const _).mul (p.regular_pulse a)).mul m.reg).ni.smul (h.new.ni_phase k)
  rw [osc, ← eq, ← intervalIntegral_sub n.onSet ns.onSet]
  refine p.paid (right_mem_Icc.mpr p.Lpos.le) (n.sub ns) fun s _ => ?_
  have fact : signal p X a i.val s • phase L Z k s = p.windows s • g s := by
    rw [signal, Sites.pulse, ← mul_assoc, mul_comm _ (p.windows s), mul_smul, mul_smul]
  rw [fact, Sites.windows, Finset.sum_smul]
  unfold samp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ (fun x => cmag x ≼ₚ _) (fun _ _ u v => by actrop [u, v])
    (by actrop) (fun j _ => ?_)
  rw [← smul_sub]
  by_cases near : s - p.c j ≼ₐ δ
  · actrop [lip s (p.c j), near, p.bump_le j s, bump_nonneg (p.c j) δ s]
  · rw [(bump_off δpos near).eq_of_nhds, zero_smul]
    actrop

end Train

/-! ## The small error in the normalized determinant -/

/-- Approximate equality on poly-log-bounded elements forms a subring of
pairs, hence is preserved by taking fixed-size determinants. -/
structure Approx (x y : 𝓒) : Prop where
  small : cmag y ≼ₚ 1
  err : cmag (x - y) ≺ₚ 1

namespace Approx

variable {x y u v : 𝓒}

theorem zero : Approx 0 0 :=
  ⟨by actrop, by rw [sub_self]; actrop⟩

theorem one : Approx 1 1 :=
  ⟨by rw [mag_abs, cabs_one]; ctrop, by rw [sub_self]; actrop⟩

theorem add (h : Approx x y) (g : Approx u v) : Approx (x + u) (y + v) :=
  ⟨by actrop [h.small, g.small], by rw [add_sub_add_comm]; actrop [h.err, g.err]⟩

theorem neg (h : Approx x y) : Approx (-x) (-y) :=
  ⟨by actrop [h.small], by rw [← neg_sub', cmag_neg]; exact h.err⟩

theorem mul (h : Approx x y) (g : Approx u v) : Approx (x * u) (y * v) := by
  constructor
  · rw [mag_mul]
    actrop [h.small, g.small]
  · rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
    actrop [h.err, g.err, h.small, g.small, mag_mul (x - y) u, mag_mul y (u - v)]

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝓒}
    (h : ∀ i j, Approx (A i j) (B i j)) : Approx A.det B.det := by
  let R : Subring (𝓒 × 𝓒) := {
    carrier := {x | Approx x.1 x.2}
    zero_mem' := zero
    one_mem' := one
    add_mem' := add
    mul_mem' := mul
    neg_mem' := neg
  }
  let M : Matrix ι ι R := .of fun i j => ⟨(A i j, B i j), h i j⟩
  let f := (RingHom.fst _ _).comp R.subtype
  let g := (RingHom.snd _ _).comp R.subtype
  have hx : Approx (f M.det) (g M.det) := M.det.property
  rw [RingHom.map_det, RingHom.map_det] at hx
  exact hx

theorem norm (h : Approx x y) (hy : 1 ≼ₚ cmag y) : ‖x‖ = 1 := by
  have up : cmag x ≼ₚ 1 := by actrop [h.small, h.err]
  have dn : 1 ≼ₚ cmag x := by actrop [hy, h.err]
  actrop (mode := fine) [up, dn]

end Approx

theorem mul_big {x y : 𝓒} (hx : 1 ≼ₚ cmag x) (hy : 1 ≼ₚ cmag y) :
    1 ≼ₚ cmag (x * y) := by rw [mag_mul]; ctrop [hx, hy]

theorem mag_prod_big {ι : Type} {S : Finset ι} {f : ι → 𝓒}
    (h : ∀ i ∈ S, 1 ≼ₚ cmag (f i)) : 1 ≼ₚ cmag (∏ i ∈ S, f i) :=
  Finset.prod_induction _ (fun x => 1 ≼ₚ cmag x) (fun _ _ => mul_big)
    (by rw [mag_abs, cabs_one]; ctrop) h

/-! ## The leading matrix -/

theorem phase_step (L X k s) (n : ℕ) :
    phase L X (k + n) s = phase L X k s * phase L X 1 s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, pow_succ, ← mul_assoc, ← ih]
    exact cchar_add_left ..

namespace Train

variable (h : Train p X Z a)
include h

theorem lead_small (k i) : cmag (lead p X Z i k) ≼ₚ 1 := by
  refine Finset.sum_induction _ (fun x => cmag x ≼ₚ 1) (fun _ _ b c => by actrop [b, c])
    (by actrop) (fun j _ => ?_)
  have s : sampleMatrix p X i j ≼ₚ 1 :=
    ((h.old.toLoop.mixed_loop i.val).smooth (p.c j)).scalar
  actrop [s, mag_phase L Z k (p.c j)]

/-- Fourier response after a (frequency-dependent) unit rescaling. -/
theorem normalized (hk : k ∈ band) :
    ∃ b : 𝓒, ‖b‖ = 1 ∧ ∀ i : Fin m, Approx (coeff L Z i.val k * b) (lead p X Z i k) := by
  let f := freq L Z k
  let b := -((2 * a * δ) • f)
  have mk := mode hk
  have size : cmag b ≼ₚ a * k * δ ∧ a * k * δ ≼ₚ cmag b := by
    constructor <;> actrop [h.new.freq_size k]
  have unit : ‖b‖ = 1 := by actrop (mode := fine) [size, mk.norm, h.norm, δnorm]
  have nz : b ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have na : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)
  refine ⟨b⁻¹, by rw [norm_inv, unit, inv_one], fun i => ⟨h.lead_small k i, ?_⟩⟩
  let r := osc L Z k (signal p X a i.val)
  -- Sampling error after factoring out frequency is relative size k*δ.
  have er : cmag ((-(f * r)) - b * lead p X Z i k) ≺ₚ a * k * δ := by
    unfold b
    rw [neg_mul, ← neg_sub', cmag_neg, smul_mul_assoc, ← mul_smul_comm, ← mul_sub, mag_mul]
    actrop [h.sample hk i, h.new.freq_size k, mk.tiny, mk.big, na, δpos]
  -- Combine, using also the response error (relative size 1/k).
  rw [← div_eq_mul_inv, div_sub' nz, mag_div,
    ← sub_add_sub_cancel (coeff L Z _ _) (-(f * r)), sub_neg_eq_add]
  actrop [size, h.respond hk i, er, mk.big]

def model (p : Sites m L ε) (X Z : 𝓡 → Plane) (k : 𝓡) :
    Matrix (Fin m) (Fin m) 𝓒 :=
  .of fun i j => lead p X Z i (k + j.val)

theorem model_big (k) : 1 ≼ₚ cmag (model p X Z k).det := by
  have eq : model p X Z k =
      (algebraMap 𝓡 𝓒).mapMatrix (sampleMatrix p X) *
      (Matrix.diagonal (fun q => phase L Z k (p.c q)) *
        Matrix.vandermonde (fun q => phase L Z 1 (p.c q))) := by
    ext i j : 1
    rw [Matrix.mul_apply, model, Matrix.of_apply, lead]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [phase_step, Matrix.diagonal_mul, Matrix.vandermonde_apply, Algebra.smul_def]
    rfl
  rw [eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde,
    ← RingHom.map_det]
  refine mul_big ?_ (mul_big (mag_prod_big fun q _ => ?_)
    (mag_prod_big fun i _ => mag_prod_big fun j hj =>
      h.new.phase_gap p (Finset.mem_Ioi.mp hj).ne'))
  · change 1 ≼ₚ cmag ((sampleMatrix p X).det : 𝓒)
    rw [mag_ofReal]
    ctrop [h.det]
  · rw [mag_phase]; ctrop

theorem ripple : Ripple m L Z := by
  refine h.new.ripple (fun k hk hr => ?_)
  let A := Matrix.of fun i j : Fin m => coeff L Z i.val (k + j.val)
  choose b unit approx using fun j : Fin m => h.normalized (band_add hk hr j.val)
  have mat i j : Approx ((A * Matrix.diagonal b) i j) (model p X Z k i j) := by
    rw [Matrix.mul_diagonal]
    exact approx j i
  have d := (Approx.det mat).norm (h.model_big k)
  rw [Matrix.det_mul, norm_mul, Matrix.det_diagonal, norm_prod] at d
  simp_rw [unit, Finset.prod_const_one, mul_one] at d
  exact d

end Train

end RippleAux

open RippleAux Filter Topology

/-- Independent harmonic moments by a localized `C¹`-small edit. The short
arc width and error margin can be as small as desired on poly-log scales.
Here the input is given in arclength, the result in the same label. -/
public theorem exists_ripple [Scale] (m : ℕ) (L : 𝓡) (hL : 0 < L) (hb : L ≼ₚ 1) (hl : 1 ≼ₚ L)
    (Y : 𝓡 → Plane) (hr : Regular Y) (hp : Function.Periodic Y L)
    (hj : ∀ s, VJet .poly {1} Y s 1)
    (hs : ∀ s, rsq (deriv Y s) = 1)
    (ε : 𝓡) (hε : 0 < ε) (he : 1 ≼ₚ ε) :
    ∃ Z : 𝓡 → Plane, Regular Z ∧ Function.Periodic Z L ∧
      (∀ s, VJet .poly {1} Z s 1) ∧
      (∀ s, cmag (Z s - Y s) ≤ ε) ∧
      (∀ s, cmag (deriv Z s - deriv Y s) ≤ ε) ∧
      (∀ s, Z =ᶠ[𝓝 s] Y ∨ ∃ k ∈ cInt, s - k * L ∈ Icc 0 ε) ∧
      Ripple m L Z := by
  let e := min (min ε 1) L
  have le : e ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have ep : 0 < e := by ctrop [hε, hL]
  obtain ⟨p⟩ := sites hL hl hb (min_le_right ..) ep (by ctrop [he, hl, hε, hL])
    (by ctrop [hε, hL]) m
  obtain ⟨_, Z, _, edit, t⟩ := train p ⟨hr, hj, hp⟩ hs
  refine ⟨Z, t.new.reg, t.new.periodic, t.new.smooth,
    fun s => by actrop [edit.val s, hε, ep, le],
    fun s => by actrop [edit.der s, hε, ep, le],
    fun s => (edit.away s).imp_right ?_, t.ripple⟩
  rintro ⟨k, hk, lo, hi⟩
  exact ⟨k, hk, lo, hi.trans le⟩

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
