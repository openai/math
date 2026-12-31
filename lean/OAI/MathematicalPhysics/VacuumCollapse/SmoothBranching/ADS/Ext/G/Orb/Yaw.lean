module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.Deflection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Sharp stationary estimates

* Stroke: One oscillation and the log layer
* Yaw: Sharp yaw frequency
* Oar: Radial dynamics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Rule KArith

/-!
## Stroke: One oscillation and the log layer

Auxiliaries for the stationary photon calculation. At the equatorial
crossing (latitude 0), normalize longitude momentum to -1. Use signed
latitude momentum as amplitude coordinate x; inclination then equals
`pitch x` and in a target oscillation the latitude sine is
`profile x θ`.

* Estimating integrals over a lap with weights given by layer
  depth. Uses a log primitive trick in `Damp`. Also the
  one-lap inverse kernel `fade` for a scalar hyperbolic equation.
* Testing costs in the amplitude direction by additive `probe`
  at the working width, controlling one or two derivatives.
  Division by x including near zero (`peel` and `thin`).
* Two explicit model lap averages (`Wake`): one for a correction
  to the frequency, one for a correction to crossing radius.
  After differentiating in x and dividing by x, the integrals have
  definite sign and sharp valuations. Lower bounds by subintervals.
-/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK
variable [Request] [Design] [Block]

abbrev turn := 2 * K.pi

abbrev lap := boxZ 0 turn

theorem turn_exact : ExactPrice 0 turn := by unfold turn; zprice []

theorem turn_pos : 0 < turn := by unfold turn; zprice +sign []

theorem lap_set : lap.set = Icc 0 turn := by rw [boxZ_set_k, uIcc_of_le turn_pos.le]

theorem lap_mass : lap.mass = turn := by rw [boxZ_mass_k, sub_zero]

theorem lap_price : Price 0 lap.mass := lap_mass.symm ▸ turn_exact.price

theorem lap_nonempty : lap.set.Nonempty := by rw [lap_set]; exact nonempty_Icc.mpr turn_pos.le

variable {p q r : ℝ}

section
variable [IntegrationTheory] [GenericTheory] {f : K → K}

theorem integrate_weighted {g : K → K}
    (a : LiftsOn f lap.set) (b : LiftsOn g lap.set) (c : ∀ x ∈ lap.set, 0 < g x)
    (d : Price p (integralZ lap g)) (e : ∀ x ∈ lap.set, Price q (f x / g x)) :
    Price (p + q) (integralZ lap f) := by
  obtain ⟨x, hx, m⟩ := lap.compact_set.exists_isMaxOn lap_nonempty
    (a.div b (fun y h => (c y h).ne')).abs
  let M := |f x / g x|
  have u : ∀ y ∈ lap.set, |f y| ≤ M * g y := fun y h =>
    (div_le_iff₀ (c y h)).mp (by rw [← abs_of_pos (c y h), ← abs_div]; exact m h)
  have j : 0 ≤ lap.mass := lap_mass.symm ▸ turn_pos.le
  have := pos_of_mass_nonneg j
  have l : |integralZ lap f| ≤ M * integralZ lap g := by
    rw [← integralZ_const_mul]
    exact (abs_integralZ_le_integralZ_abs a.integrableZ).trans
      (integralZ_mono_finite j a.abs ((LiftsOn.const M).mul b) u)
  unfold M at l
  zprice +sign [e x hx, l, d]

theorem integrate_low (a : LiftsOn f lap.set) (b : ∀ x ∈ lap.set, 0 ≤ f x)
    {c d : K} (l : 0 ≤ c) (m : c ≤ d) (r' : d ≤ turn)
    (u : Low p (d - c)) (v : ∀ x ∈ Icc c d, Low q (f x)) :
    Low (p + q) (integralZ lap f) ∧ 0 < integralZ lap f := by
  let F (x y : K) := integralZ (boxZ x y) f
  have sub {x y : K} (i : 0 ≤ x) (j : x ≤ y) (k : y ≤ turn) : uIcc x y ⊆ lap.set := by
    rw [lap_set, uIcc_of_le j]
    exact Icc_subset_Icc i k
  have nn {x y : K} (i : 0 ≤ x) (j : x ≤ y) (k : y ≤ turn) : 0 ≤ F x y := by
    have g : (boxZ x y).set ⊆ lap.set := (boxZ_set_k x y).symm ▸ sub i j k
    have := pos_of_mass_nonneg
      (show 0 ≤ (boxZ x y).mass by rw [boxZ_mass_k]; exact sub_nonneg.mpr j)
    exact integralZ_nonneg (a.mono g).integrableZ (fun x h => b x (g h))
  have k := sub l m r'
  have t : F c d ≤ integralZ lap f := by
    rw [← boxZ_add_k (a.mono
      (union_subset (sub le_rfl l (m.trans r')) (sub l (m.trans r') le_rfl))),
      ← boxZ_add_k (a.mono (union_subset k (sub (l.trans m) r' le_rfl)))]
    exact le_add_of_nonneg_of_le (nn le_rfl l (m.trans r'))
      (le_add_of_nonneg_right (nn (l.trans m) r' le_rfl))
  have g : (boxZ c d).set ⊆ lap.set := (boxZ_set_k c d).symm ▸ k
  obtain ⟨x, hx, e⟩ :=
    (boxZ c d).compact_set.exists_isMinOn (by rw [boxZ_set_k]; exact nonempty_uIcc) (a.mono g)
  have h := integralZ_mono_finite
    (show 0 ≤ (boxZ c d).mass by rw [boxZ_mass_k]; exact sub_nonneg.mpr m)
     (LiftsOn.const (f x)) (a.mono g) (fun y hy => e hy)
  rw [integralZ_const, boxZ_mass_k, smul_eq_mul] at h
  zprice +sign [h.trans t, b x (g hx), u, sub_nonneg.mpr m,
    v x (by rwa [boxZ_set_k, uIcc_of_le m] at hx)]

private theorem integrate_sin (a : LiftsOn f lap.set) (b : ∀ x ∈ lap.set, 0 ≤ f x)
    (n : 0 ≤ p) (v : ∀ x ∈ lap.set, ExactPrice p (K.sin x) → Low q (f x)) :
    Low (p + q) (integralZ lap f) ∧ 0 < integralZ lap f := by
  have s : 0 < mon p := mon_pos p
  have e : mon p ≤ 1 := by
    rcases n.eq_or_lt with rfl|h
    · exact mon_zero.le
    · zprice +sign [h]
  have d : mon p ≤ turn := by unfold turn; karith [e, pi_bounds.1]
  apply integrate_low a b (show 0 ≤ mon p / 2 by karith [s]) (show mon p / 2 ≤ mon p by karith [s]) d
    (by rw [show mon p - mon p / 2 = mon p / 2 by karith]; zprice [])
  intro x hx
  obtain ⟨l, u⟩ := hx
  have z : 0 < x := by karith [s, l]
  apply v x (by rw [lap_set]; exact ⟨z.le, u.trans d⟩)
  have y : 0 ≤ K.pi / 2 - x := by karith [u, e, pi_bounds.1]
  obtain ⟨i, j⟩ := lat_cos (show |K.pi / 2 - x| < K.pi / 2 by rw [abs_of_nonneg y]; karith [z])
  have h : K.cos (K.pi / 2 - x) = K.sin x := by simp [sub_eq_add_neg, K.cos_add]
  rw [h, abs_of_nonneg y, sub_sub_cancel] at i j
  zprice +sign [i, j, l, u, s]

end

def fade (θ : K) : K := K.exp (-θ) / (1 - K.exp (-turn))

theorem tail_pos : 0 < 1 - K.exp (-turn) := by
  have h : K.exp (-turn) < K.exp 0 := K.exp_lt_exp .zero (by simp) (neg_lt_zero.mpr turn_pos)
  simpa using h

theorem fade_prop (θ : K) (h : θ ∈ lap.set) : ExactPrice 0 (fade θ) ∧ 0 < fade θ := by
  have e : K.exp (-turn) = K.real (Real.exp (-(2 * Real.pi))) :=
    by rw [← K.exp_real, map_neg, map_mul, map_ofNat]; rfl
  have r : ExactPrice 0 (1 - K.exp (-turn)) := by
    rw [e, ← map_one K.real, ← map_sub]
    refine .real (sub_ne_zero.mpr ?_)
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos zero_lt_two Real.pi_pos))).ne'
  have z : 0 < K.exp (-turn) := by
    rw [e, ← map_zero K.real]
    exact K.real_strictMono (Real.exp_pos _)
  have w : ExactPrice 0 (K.exp (-turn)) := by rw [e]; exact .real (Real.exp_pos _).ne'
  rw [lap_set] at h
  have n := neg_nonpos.mpr h.1
  have l := K.exp_le_exp (.of_nonpos n) (neg_le_neg h.2)
  have u := K.exp_le_exp .zero n; rw [K.exp_zero] at u
  unfold fade
  zprice +sign [w, r, z, l, u, tail_pos]

theorem lifts_fade : LiftsOn fade lap.set :=
  (LiftsOn.id.neg.exp (fun _ h => .of_nonpos (neg_nonpos.mpr (((lap_set) ▸ h).1)))).div
    (.const _) (fun _ _ => tail_pos.ne')

variable [ElemTheory] in
theorem dif_fade (θ : K) (h : θ ∈ lap.set) : HasDifZ fade θ 1 (-fade θ) := by
  rw [lap_set] at h
  unfold fade
  simp only [div_eq_mul_inv]
  simpa using ((HasDifZ.id (x := θ) (v := 1)).neg.exp (.of_nonpos (neg_nonpos.mpr h.1))).mul
    (.const (1 - K.exp (-turn))⁻¹)

theorem lap_ftc [IntegrationTheory] {f g : K → K} (a : LiftsOn f lap.set) (b : LiftsOn g lap.set)
    (d : ∀ θ ∈ lap.set, HasDifZ f θ 1 (g θ)) :
    integralZ lap g = f turn - f 0 := by
  rw [boxZ_set_k] at *
  exact integralZ_eq_sub a b (fun θ h => d θ (uIoo_subset_uIcc_self h))

theorem fade_stroke [IntegrationTheory] [ElemTheory] {f g : K → K}
    (a : LiftsOn f lap.set) (b : LiftsOn g lap.set)
    (d : ∀ θ ∈ lap.set, HasDifZ f θ 1 (f θ - g θ)) (e : f turn = f 0) :
    f 0 = integralZ lap (fun θ => fade θ * g θ) := by
  rw [lap_ftc (lifts_fade.neg.mul a) (lifts_fade.mul b)]
  · rw [e]
    unfold fade; rw [neg_zero, K.exp_zero]
    field_simp [tail_pos.ne']; karith
  intro θ h
  refine Eq.mp (congrArg (HasDifZ _ θ 1) ?_) ((dif_fade θ h).neg.mul (d θ h))
  karith

variable {b : K}

/-- The depth function (given the price). -/
def layer (b θ : K) : ℝ := by
  classical
  exact if h : Price 0 b then
    (depth_exists (show Price 0 (b * K.sin θ) by zprice [h])).choose else 0

theorem Depth.layer_spec (a : Depth p b) (θ : K) :
    Depth (layer b θ) (b * K.sin θ) := by
  rw [layer, dite_eq_left (a.price.mono a.small)]; exact
    (depth_exists (by zprice [a.price, a.small])).choose_spec

theorem Depth.layer_bounds (a : Depth p b) (θ : K) :
    p ≤ layer b θ ∧ layer b θ ≤ S ∧ Price (layer b θ - p) (K.sin θ) := by
  have e := a.layer_spec θ
  zprice [a.price, a.low, a.le, e.price, e.low, e.le]

namespace Damp

def mist (b θ : K) : K := K.sqrt (spin ^ 2 + (b * K.sin θ) ^ 2)

theorem mist_pos (b θ : K) : 0 < mist b θ := by unfold mist; zprice +sign []

theorem mist_exact (a : Depth p b) (θ : K) : ExactPrice (layer b θ) (mist b θ) := by
  have e := a.layer_spec θ
  unfold mist; zprice +sign [e.price, e.low, e.le]

def ink (b θ : K) : K := K.log (mist b θ + b * K.sin θ)

theorem ink_ne (b θ : K) : mist b θ + b * K.sin θ ≠ 0 := by
  intro e
  have h : mist b θ ^ 2 = spin ^ 2 + (b * K.sin θ) ^ 2 := K.sq_sqrt (by zprice +sign [])
  rw [eq_neg_of_add_eq_zero_left e, neg_sq] at h
  karith [h, show 0 < spin ^ 2 by zprice +sign []]

theorem lifts_mist (b : K) : LiftsOn (mist b) lap.set :=
  ((LiftsOn.const _).add (((LiftsOn.const _).mul LiftsOn.id.sin).pow 2)).sqrt

theorem lifts_inv (b : K) : LiftsOn (fun θ => (mist b θ)⁻¹) lap.set :=
  (lifts_mist b).inv (fun θ _ => (mist_pos b θ).ne')

theorem lifts_ink (b : K) : LiftsOn (ink b) lap.set :=
  ((lifts_mist b).add ((LiftsOn.const _).mul LiftsOn.id.sin)).log (fun θ _ => ink_ne b θ)

variable [ElemTheory]

theorem dif_ink (b θ : K) : HasDifZ (ink b) θ 1 (b * K.cos θ * (mist b θ)⁻¹) := by
  have s : HasDifZ (fun x => b * K.sin x) θ 1 (b * K.cos θ) := by
    simpa using (HasDifZ.const b).mul (hasDifZ_sin θ 1)
  have m : HasDifZ (mist b) θ 1 ((b * K.sin θ) * (b * K.cos θ) / mist b θ) := by
    unfold mist
    refine Eq.mp (congrArg (HasDifZ _ θ 1) ?_)
      (((HasDifZ.const (spin ^ 2)).add (s.pow 2)).sqrt (by zprice +sign []))
    ring
  refine Eq.mp (congrArg (HasDifZ _ θ 1) ?_) ((m.add s).log (ink_ne b θ))
  field_simp [ink_ne b θ, (mist_pos b θ).ne']; karith

theorem integral_inv [IntegrationTheory] [GenericTheory] (a : Depth p b) :
    Price (-p) (integralZ lap (fun θ => (mist b θ)⁻¹)) := by
  have l := lifts_inv b
  rcases a.le.eq_or_lt with rfl|h
  · rw [← zero_add (-S)]
    exact price_integralZ_finite lap_price l
      (fun θ _ => by zprice [mist_exact a θ, a.layer_bounds θ])
  let waste (θ : K) := b * K.sin θ * (mist b θ)⁻¹ * K.sin θ + K.sin θ * ink b θ
  have w : LiftsOn waste lap.set :=
    ((((LiftsOn.const b).mul LiftsOn.id.sin).mul l).mul LiftsOn.id.sin).add
      (LiftsOn.id.sin.mul (lifts_ink b))
  have i (θ : K) : Price 0 (ink b θ) := .log _
  have d := lap_ftc (LiftsOn.id.cos.mul (lifts_ink b))
    (((LiftsOn.const b).mul l).sub w) (fun θ _ => by
      refine Eq.mp (congrArg (HasDifZ _ θ 1) ?_) ((hasDifZ_cos θ 1).mul (dif_ink b θ))
      unfold waste; karith [K.sin_sq_add_cos_sq θ * (b * (mist b θ)⁻¹)])
  rw [integralZ_sub, integralZ_const_mul] at d
  have e := price_integralZ_finite (q := 0) lap_price w (fun θ _ => by
    unfold waste; zprice [(a.layer_spec θ).price, mist_exact a θ, i θ])
  zprice [d, e, a.low h, i 0, i turn]

end Damp

open Damp

section
variable [IntegrationTheory] [GenericTheory] [ElemTheory]

-- convenient price layer

theorem Depth.integrate (a : Depth p b) {f : K → K} (l : LiftsOn f lap.set)
    (e : ∀ θ ∈ lap.set, Price (r + p - layer b θ) (f θ)) :
    Price r (integralZ lap f) := by
  rw [show r = -p + (r + p) by ring]
  apply integrate_weighted l (lifts_inv b) (fun θ _ => inv_pos.mpr (mist_pos b θ)) (integral_inv a)
  intro θ h; zprice [e θ h, mist_exact a θ]

theorem Depth.swing_integrate [ArcTheory] (a : Depth p b) {k : Tempo} {f : K → K → K}
    (l : ∀ i ∈ delta, LiftsOn (f i) lap.set)
    (e : ∀ θ ∈ lap.set, Swing k (r + p - layer b θ) (fun i => f i θ)) :
    Swing k r (fun i => integralZ lap (f i)) := by
  apply Swing.integrate e l
  intro _ g m n
  exact a.integrate m (fun θ h => (n θ h).mono (by price []))

end

/-! ### Signed amplitude calculus -/

def probe (x i : K) : K := x + i * mon W

def cost (p : ℝ) : ℝ := p + s 271

def highTempo (p : ℝ) : Tempo := ⟨S - p, 2 * (S - p), by price []⟩

def lowTempo (p : ℝ) : Tempo := ⟨S - p, min (2 * (S - p)) 0, by price []⟩

theorem probe_mem (x : K) {i : K} (hi : i ∈ delta) :
    probe x i ∈ disc W x := add_mem_disc (by zprice [hi])
@[simp] theorem probe_zero (x : K) : probe x 0 = x := by simp [probe]

variable {x : K}

theorem Depth.still (a : Depth p x) {y : K} (h : y ∈ disc W x) :
    Depth p y := a.near (by zprice [a.le, h])

theorem halftone (p : ℝ) : (lowTempo p).two ≤ 0 := min_le_right ..

theorem probe_hol : Hol (probe x) univ := .add (.const _) (Hol.id.mul (.const _))

theorem probe_arc : Arc (probe x) := (Arc.const _).add (Arc.id.mul (.const _))

theorem probe_dif (i : K) : HasDifZ (probe x) i 1 (mon W) :=
  by simpa using! (HasDifZ.const x).add ((HasDifZ.id (x := i) (v := 1)).mul (.const (mon W)))

theorem probe_swing {k : Tempo} (a : Price p x) (u : p ≤ W)
    (e : p + k.one ≤ W) : Swing k p (probe x) := by
  refine ⟨probe_arc, fun i hi => by zprice [probe_mem x hi, a, u], ?_, ?_⟩
  · rw [d1, (probe_dif _).difZ]; zprice [e]
  · simp [d2, d1, (probe_dif _).difZ]

variable [ArcTheory] {f : K → K}

theorem hol_probe_iff : Hol f (disc W x) ↔ Arc (fun i => f (probe x i)) := by
  refine ⟨fun h => h probe_arc (fun _ hi => probe_mem x hi), ?_⟩
  intro a y h m
  refine (a.hol ((h.sub (.const x)).mul (.const (mon W)⁻¹)) (fun t ht => by zprice [m ht])).congr ?_
  intro i _
  simp [probe, (mon_pos W).ne']

theorem probe_deriv (h : Hol f (disc W x)) :
    EqOn (fun i => difZ (fun j => f (probe x j)) i 1)
      (fun i => mon W * difZ f (probe x i) 1) delta := by
  intro i hi
  have u := h.at_disc (probe_mem x hi)
  dsimp only; rw [u.difZ_comp (probe_arc.atZ hi), (probe_dif _).difZ, u.difZ_eq_smul, smul_eq_mul]

theorem probe_price {k : Tempo} (a : Swing k q (fun i => f (probe x i))) :
    Price (q + k.one - W) (difZ f x 1) := by
  have u := a.one
  have e := probe_deriv (hol_probe_iff.mpr a.arc) zero_mem_delta
  dsimp only at e
  rw [d1, e, probe_zero] at u
  zprice [u]

theorem probe_derivative
    (a : ∀ y ∈ disc W x, Swing (highTempo p) q (fun i => f (probe y i))) :
    Swing (lowTempo p) (q - cost p) (fun i => difZ f (probe x i) 1) := by
  have t := a x mem_disc_self
  have h := hol_probe_iff.mpr t.arc
  have b := hol_probe_iff.mp (h.hol_difZ_const (.disc ..) 1)
  refine Swing.first b (fun i hi => (probe_price (a _ (probe_mem x hi))).mono
    (by change _ ≤ q + (S - p) - W; unfold cost; price [])) ?_ (halftone p)
  have u := t.two
  rw [d2, d1, difZ_congr ((probe_deriv h).eventuallyEq_of_mem (WideZ.delta.near zero_mem_delta)),
    (HolAt.const _).difZ_mul (b.atZ zero_mem_delta), difZ_const, zero_mul, zero_add] at u
  change Price (q + 2 * (S - p)) _ at u
  change Price (q - (p + s 271) + (S - p)) (difZ _ _ _)
  exact (show ∀ v : K, Price (q + 2 * (S - p)) (mon W * v) → Price
    (q - (p + s 271) + (S - p)) v from by intro v hv; zprice [hv]) _ u

theorem Depth.peel (a : Depth p x) (h : Hol f (disc W x))
    (e : ∀ y ∈ disc W x, Price q (y * f y)) : Price (q - cost p) (f x) := by
  by_cases l : Low (cost p) x
  · zprice [l, e _ mem_disc_self]
  unfold cost at *
  have u : p = S := by zprice [a.low, a.le, l]
  have z : (0 : K) ∈ disc W x := by zprice [l, u]
  have g := Hol.id.mul h
  by_cases n : x = 0
  · have j := g.price_difZ_disc e z Price.one
    rw [HolAt.id.difZ_mul (h.at_disc z), difZ_id, one_mul, zero_mul, add_zero, add_zero] at j
    rw [n]; exact j.mono (by price [u])
  obtain ⟨r, t⟩ := exists_exact n
  have j := g.price_sub_disc e mem_disc_self z (q := r) (by simpa using t.price)
  rw [zero_mul, sub_zero] at j
  zprice [j, t, u]

theorem Depth.thin (a : Depth p x)
    (h : Hol f (disc W x)) (b : Swing (lowTempo p) q (fun i => probe x i * f (probe x i))) :
    Swing (lowTempo p) (q - cost p) (fun i => f (probe x i)) := by
  rcases a.le.eq_or_lt with u|u; swap
  · have k : Swing (lowTempo p) p (probe x) := probe_swing a.price
      (by price [u]) (by change p + (S - p) ≤ W; price [])
    apply ((b.div k (by simpa using a.low u)).mono (by unfold cost; price [])).congr
    intro i hi; exact mul_div_cancel_left₀ _ (by zprice [(a.still (probe_mem x hi)).low u])
  have e : ∀ y ∈ disc W x, Price q (y * f y) := by
    intro y hy
    have t := b.bound ((y - x) / mon W) (by zprice [hy])
    simpa [probe, (mon_pos W).ne'] using t
  have w := Swing.rest (hol_probe_iff.mp h) (fun i hi =>
    (a.still (probe_mem x hi)).peel ((disc_eq (probe_mem x hi)).symm ▸ h)
      ((disc_eq (probe_mem x hi)).symm ▸ e))
  exact w.slow (by change S - p ≤ 0; price [u]) (halftone p)

section

omit [ArcTheory]

def bandMass (x : K) : K := K.sqrt (1 + x ^ 2)

def pitch (x : K) : K := (bandMass x)⁻¹

def amplitude (x : K) : K := x * pitch x

def profile (x θ : K) : K := amplitude x * K.sin θ

theorem mass_sq (x : K) : (bandMass x) ^ 2 = 1 + x ^ 2 := K.sq_sqrt (by zprice +sign [])

theorem mass_pos (x : K) : 0 < bandMass x := by unfold bandMass; zprice +sign []

theorem pitch_pos (x : K) : 0 < pitch x := inv_pos.mpr (mass_pos x)

theorem pitch_exact (h : Price 0 x) : ExactPrice 0 (pitch x) :=
  by unfold pitch bandMass; zprice +sign [h]

@[simp] theorem pitch_zero : pitch 0 = 1 := by simp [pitch, bandMass]

theorem Depth.sea (a : Depth p x) : ExactPrice 0 (pitch x) := pitch_exact (a.price.mono a.small)

theorem Depth.wave (a : Depth p x) : Depth p (amplitude x) :=
  ⟨a.small, a.le, by unfold amplitude; zprice [a.price, a.sea],
    fun t => by unfold amplitude; zprice [a.low t, a.sea]⟩

theorem Depth.patch (a : Depth p x) (θ : K) :
    Depth (layer (amplitude x) θ) (profile x θ) := a.wave.layer_spec θ

variable [ElemTheory]

theorem pitch_dif (x : K) : HasDifZ pitch x 1 (-(x * pitch x ^ 3)) := by
  have m : HasDifZ bandMass x 1 (x * pitch x) := by
    refine Eq.mp (congrArg (HasDifZ _ x 1) ?_)
      (((HasDifZ.const 1).add ((HasDifZ.id (x := x) (v := 1)).pow 2)).sqrt (by zprice +sign []))
    unfold pitch bandMass; ring
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) (m.inv (mass_pos x).ne')
  unfold pitch; ring

theorem amplitude_dif (x : K) : HasDifZ amplitude x 1 (pitch x ^ 3) := by
  unfold amplitude
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) (HasDifZ.id (x := x) (v := 1) |>.mul (pitch_dif x))
  unfold pitch; field_simp [(mass_pos x).ne']; karith [mass_sq x]

end

omit [ArcTheory] in
theorem Depth.testBeat (a : Depth p x) : Swing (highTempo p) p (probe x) :=
  probe_swing a.price (by price [a.le]) (by change p + (S - p) ≤ W; price [])

omit [ArcTheory] in
theorem Swing.low {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] {F : K → A}
    (h : Swing (highTempo p) q F) : Swing (lowTempo p) q F :=
  h.slow le_rfl (min_le_left ..)

variable [ElemTheory]

theorem Depth.pitch_swing (a : Depth p x) : Swing (highTempo p) 0 (fun i => pitch (probe x i)) := by
  unfold pitch bandMass
  have h := a.testBeat.mono a.small
  have u : ExactPrice 0 (1 + probe x 0 ^ 2) := by zprice +sign [h.front]
  have v : Low 0 (K.sqrt (1 + probe x 0 ^ 2)) := by zprice +sign [u]
  swing [h, u, v]

theorem Depth.amp_swing (a : Depth p x) : Swing (highTempo p) p
    (fun i => amplitude (probe x i)) := by
  unfold amplitude; swing [a.testBeat, a.pitch_swing]

theorem Depth.disc_swing (a : Depth p x) (θ : K) :
    Swing (highTempo p) (layer (amplitude x) θ) (fun i => profile (probe x i) θ) := by
  unfold profile; swing [a.amp_swing, (a.wave.layer_bounds θ).2.2]

/-! ### The two positive profiles -/
variable [Aurora] [Aurora.Sound]

def pulse : K := weight * T.hZ ^ 2

omit [ArcTheory] [ElemTheory] in
theorem pulse_prop : ExactPrice (2 * H) pulse ∧ 0 < pulse := by
  unfold pulse; zprice +sign [weight_exact, weight_pos]

namespace Wake

def pool (x θ : K) : K := pit (profile x θ)

def roll (x θ : K) : K := pulse * (K.log (pool x θ) / 2)

def reach (x θ : K) : K := 3 * pulse * modelR (profile x θ)

def leaf (x θ : K) : K := 9 * pulse * pitch x ^ 4 * K.sin θ ^ 2 / pool x θ

def iron (x θ : K) : K := 18 * ledge * leaf x θ / pool x θ

-- derivative pool=18*x*pitch^4 sin²; reach=9*pulse*ledge/pool, derivative=-x*iron

def swell (x : K) : K := turn⁻¹ * integralZ lap (roll x)

def strut (x : K) : K := integralZ lap (fun θ => fade θ * reach x θ)

def swellSlope (x : K) : K := turn⁻¹ * integralZ lap (leaf x)

def strutSlope (x : K) : K := integralZ lap (fun θ => fade θ * iron x θ)

section

omit [ArcTheory] [ElemTheory]

theorem pool_pos (x θ : K) : 0 < pool x θ := by unfold pool pit; zprice +sign [ledge_prop]

theorem pool_exact (a : Depth p x) (θ : K) :
    ExactPrice (2 * layer (amplitude x) θ) (pool x θ) := (pit_prop (a.patch θ)).1

theorem leaf_nn (x θ : K) : 0 ≤ leaf x θ :=
  by unfold leaf; zprice +sign [pulse_prop, pitch_pos x, pool_pos x θ]

theorem iron_nn (x θ : K) : 0 ≤ iron x θ :=
  by unfold iron; zprice +sign [ledge_prop, leaf_nn x θ, pool_pos x θ]

theorem leaf_price (a : Depth p x) (θ : K) : Price (2 * H - 2 * p) (leaf x θ) := by
  unfold leaf; zprice [pulse_prop, a.sea, a.wave.layer_bounds θ, pool_exact a θ]

theorem iron_price (a : Depth p x) (θ : K) : Price
    (2 * H - 2 * p - layer (amplitude x) θ) (iron x θ) := by
  unfold iron; zprice [ledge_prop, leaf_price a θ, a.wave.layer_bounds θ, pool_exact a θ]

theorem lifts_pool (x : K) : LiftsOn (pool x) lap.set :=
  (LiftsOn.const _).add ((LiftsOn.const _).mul (((LiftsOn.const _).mul LiftsOn.id.sin).pow 2))

theorem lifts_roll (x : K) : LiftsOn (roll x) lap.set :=
  (LiftsOn.const _).mul
    (((lifts_pool x).log (fun θ _ => (pool_pos x θ).ne')).div (.const _) (by intros; norm_num))

theorem lifts_reach (x : K) : LiftsOn (reach x) lap.set :=
  (LiftsOn.const _).mul ((LiftsOn.const _).div (lifts_pool x) (fun θ _ => (pool_pos x θ).ne'))

theorem lifts_leaf (x : K) : LiftsOn (leaf x) lap.set :=
  ((LiftsOn.const _).mul (LiftsOn.id.sin.pow 2)).div (lifts_pool x) (fun θ _ => (pool_pos x θ).ne')

theorem lifts_iron (x : K) : LiftsOn (iron x) lap.set :=
  ((LiftsOn.const _).mul (lifts_leaf x)).div (lifts_pool x) (fun θ _ => (pool_pos x θ).ne')

end
variable [IntegrationTheory] [GenericTheory]

omit [ArcTheory] [ElemTheory] in
theorem swell_prop (a : Depth p x) : ExactPrice (2 * H - 2 * p)
    (swellSlope x) ∧ 0 < swellSlope x := by
  have u := price_integralZ_finite lap_price (lifts_leaf x) (fun θ _ => leaf_price a θ)
  have l := integrate_sin (lifts_leaf x) (fun θ _ => leaf_nn x θ)
    (le_refl 0) (q := 2 * H - 2 * p) (fun θ _ h => by
      unfold leaf; zprice [pulse_prop, a.sea, h, pool_exact a θ, a.wave.layer_bounds θ])
  unfold swellSlope
  zprice +sign [u, l, turn_exact, turn_pos]

omit [ArcTheory] in
theorem strut_prop (a : Depth p x) : ExactPrice (2 * H - 3 * p)
    (strutSlope x) ∧ 0 < strutSlope x := by
  have b := lifts_fade.mul (lifts_iron x)
  have u := a.wave.integrate (r := 2 * H - 3 * p) b
    (fun θ h => by zprice [fade_prop θ h, iron_price a θ])
  have l := integrate_sin b (fun θ h => mul_nonneg (fade_prop θ h).2.le (iron_nn x θ))
    (sub_nonneg.mpr a.le) (q := 2 * H - 2 * p - S) (fun θ h e => by
      have v : Price S (profile x θ) := by unfold profile; zprice [a.wave.price, e]
      have j := a.patch θ
      unfold iron leaf
      zprice [fade_prop θ h, ledge_prop, pulse_prop, a.sea, e, pool_exact a θ, v, j.low])
  unfold strutSlope; zprice +sign [u, l]

omit [GenericTheory]

omit [Aurora] [Sound] [ElemTheory] in
private theorem lap_rule {f : K → K → K} {g : K → K}
    (b : ∀ θ ∈ lap.set, Arc (fun i => f (probe x i) θ))
    (l : ∀ y, LiftsOn (f y) lap.set)
    (d : ∀ θ ∈ lap.set, HasDifZ (fun y => f y θ) x 1 (g θ)) :
    Hol (fun y => integralZ lap (f y)) (disc W x) ∧ difZ
      (fun y => integralZ lap (f y)) x 1 = integralZ lap g := by
  have h := hol_integralZ (fun θ t => (hol_probe_iff (f := fun y => f y θ)).mpr (b θ t))
    (fun y _ => (l y).integrableZ)
  refine ⟨h, ?_⟩
  have e := probe_deriv h zero_mem_delta
  dsimp only at e
  apply mul_left_cancel₀ (mon_pos W).ne'
  rw [(hasDifZ_integralZ_arc 1 b (fun i _ => (l _).integrableZ) zero_mem_delta).difZ,
    probe_zero] at e
  rw [← e, ← integralZ_const_mul]
  apply integralZ_congr
  intro θ t
  have u := probe_deriv ((hol_probe_iff (f := fun y => f y θ)).mpr (b θ t)) zero_mem_delta
  simpa only [probe_zero, (d θ t).difZ] using u

section

omit [IntegrationTheory]

theorem pool_swing (a : Depth p x) (θ : K) :
    Swing (highTempo p) (2 * layer (amplitude x) θ) (fun i => pool (probe x i) θ) := by
  unfold pool pit; swing [ledge_prop.1, a.disc_swing θ, (a.patch θ).le]

theorem roll_swing (a : Depth p x) (θ : K) :
    Swing (highTempo p) (2 * H) (fun i => roll (probe x i) θ) := by
  have l : ExactPrice (2 * layer (amplitude x) θ) (pool (probe x 0) θ) :=
    by simpa using pool_exact a θ
  unfold roll; swing [pulse_prop.1, pool_swing a θ, l]

theorem reach_swing (a : Depth p x) (θ : K) :
    Swing (highTempo p) (2 * H - layer (amplitude x) θ) (fun i => reach (probe x i) θ) := by
  have l : ExactPrice (2 * layer (amplitude x) θ) (pool (probe x 0) θ) :=
    by simpa using pool_exact a θ
  change Swing _ _ (fun i => 3 * pulse * (3 * ledge / pool (probe x i) θ))
  swing [pulse_prop.1, pool_swing a θ, l, ledge_prop.1, (a.patch θ).le]

omit [ArcTheory]

theorem pool_dif (x θ : K) : HasDifZ (fun y => pool y θ) x 1
    (18 * x * pitch x ^ 4 * K.sin θ ^ 2) := by
  unfold pool pit profile
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) ((HasDifZ.const (3 * ledge ^ 2)).add
    ((HasDifZ.const 9).mul (((amplitude_dif x).mul (.const (K.sin θ))).pow 2)))
  unfold amplitude; ring

theorem roll_dif (x θ : K) : HasDifZ (fun y => roll y θ) x 1 (x * leaf x θ) := by
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_)
    ((HasDifZ.const pulse).mul
      (((pool_dif x θ).log (pool_pos x θ).ne').div (.const 2) (by norm_num)))
  unfold leaf; karith

theorem reach_dif (x θ : K) : HasDifZ (fun y => reach y θ) x 1 (-x * iron x θ) := by
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) ((HasDifZ.const (3 * pulse)).mul
    ((HasDifZ.const (3 * ledge)).div (pool_dif x θ) (pool_pos x θ).ne'))
  unfold iron leaf pool; ring
end

theorem swell_dif (a : Depth p x) : Hol swell (disc W x) ∧ difZ swell x 1 = x * swellSlope x := by
  obtain ⟨h, e⟩ := lap_rule (f := roll) (fun θ _ => (roll_swing a θ).arc) lifts_roll
    (fun θ _ => roll_dif x θ)
  refine ⟨(Hol.const _).mul h, ?_⟩
  unfold swell
  rw [(HolAt.const _).difZ_mul (h.at_disc mem_disc_self), difZ_const,
    e, integralZ_const_mul, swellSlope]; karith

theorem strut_dif (a : Depth p x) : Hol strut (disc W x) ∧ difZ strut x 1 = -x * strutSlope x := by
  rw [strutSlope, ← integralZ_const_mul]
  exact lap_rule (f := fun y θ => fade θ * reach y θ)
    (fun θ _ => (Arc.const _).mul (reach_swing a θ).arc) (fun y => lifts_fade.mul (lifts_reach y))
    (fun θ _ => by
      refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) ((HasDifZ.const (fade θ)).mul (reach_dif x θ))
      karith)

omit [IntegrationTheory] in
theorem veins (a : Depth p x) (θ : K) :
    Hol (fun y => leaf y θ) (disc W x) ∧ Hol (fun y => iron y θ) (disc W x) := by
  have l : ExactPrice (2 * layer (amplitude x) θ) (pool (probe x 0) θ) :=
    by simpa using pool_exact a θ
  have u : Swing (highTempo p) (2 * H - 2 * p) (fun i => leaf (probe x i) θ) := by
    unfold leaf; swing [pulse_prop.1, pool_swing a θ, l, a.pitch_swing, (a.wave.layer_bounds θ).2.2]
  have v := ((Swing.const (show Price S (18 * ledge) by zprice [ledge_prop])).mul u).div
    (pool_swing a θ) l.low
  exact ⟨hol_probe_iff.mpr u.arc, hol_probe_iff.mpr v.arc⟩

theorem hol_swellSlope (a : Depth p x) : Hol swellSlope (disc W x) :=
  (Hol.const _).mul (hol_integralZ (fun θ _ => (veins a θ).1)
    (fun y _ => (lifts_leaf y).integrableZ))

theorem hol_strutSlope (a : Depth p x) : Hol strutSlope (disc W x) :=
  hol_integralZ (fun θ _ => (Hol.const _).mul (veins a θ).2)
    (fun y _ => (lifts_fade.mul (lifts_iron y)).integrableZ)

end Wake
end

/-!
## Yaw: Sharp yaw frequency

On a target circle `run x`, normalized by longitude momentum = -1,
signed amplitude parameter x. For a stationary solution in
`Sextant`, divide the (normalized) target energy at foot by total
angular momentum: this gives the scalar toric function, whose negative
inclination-derivative yields yaw frequency.

Subtract a vacuum Kerr model through second order. The advection
estimate for the generating function gives an exact representation
of what is left (`delay`) as lap-average of a function
(`rebirth`) whose leading term is the metric correction. This
permits comparison with `Wake.swell`, including after amplitude
derivatives: probes in x give good paths (`Depth.run_sway`).
After differentiation divide through amplitude — for the main term,
sharp price and sign from `Stroke`; for error estimate by
holomorphic division (`peel_hol`, `sharp_echo`).

Consequences for actual yaw: positive lower bound and exact price
(`yaw`); second order twist; and an estimate on the round-flow
frequency (`rhythm`) used in sharp radius analysis.
-/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK

variable [Request] [Design] [Block]

def hub (x : K) : TS K := TS.of 0 0 3 0 (-1) 0 x

def run (x θ : K) : TS K := (hub x).rotor θ 0

variable {x : K} {p : ℝ}

theorem hub_I (x : K) : (hub x).I = bandMass x := by
  change K.sqrt (((-1) / K.cos 0) ^ 2 + x ^ 2) = _
  simp [bandMass]

theorem hub_c (x : K) : (hub x).c = pitch x := by
  change -(-1) / (hub x).I = _
  simp [hub_I, pitch]

theorem hub_u (x : K) : (hub x).u = 0 := K.sin_zero

theorem hub_v (x : K) : (hub x).v = amplitude x := by
  change K.cos 0 * x / (hub x).I = _
  simp [hub_I, amplitude, pitch, div_eq_mul_inv]

namespace Depth
variable (a : Depth p x)
include a

theorem center : (hub x).Crown :=
  ⟨show |(0 : K)|< K.pi / 2 by zprice +sign [], show (-1 : K) < 0 by norm_num,
    show ExactPrice 0 (-1 : K) by zprice [], by rw [hub_c]; exact a.sea.low⟩

theorem run_c (θ : K) : (run x θ).c = pitch x := (a.center.c_rotor ..).trans (hub_c x)

theorem run_I (θ : K) : (run x θ).I = bandMass x := (a.center.I_rotor ..).trans (hub_I x)

theorem run_u (θ : K) : (run x θ).u = profile x θ :=
  by simp only [run, (a.center.aim_rotor θ 0).u, rx, hub_u, hub_v, zero_mul, zero_add, profile]

theorem run_v (θ : K) : (run x θ).v = amplitude x * K.cos θ :=
  by simp only [run, (a.center.aim_rotor θ 0).v, ry, hub_u, hub_v, zero_mul, sub_zero]

theorem start : run x 0 = hub x := a.center.rotor_zero

theorem stop : run x turn = hub x + slide 0 (-turn) := by
  simpa only [one_mul, zero_add, a.center.rotor_zero] using! rotor_period (hub x) 0 0 IntK.one

variable [ArcTheory] [ElemTheory]

theorem sway : Sway (highTempo p) (fun i => hub (probe x i)) := by
  have h : Swing (highTempo p) 0 (fun i => hub (probe x i)) :=
    by unfold hub; swing [a.testBeat.mono a.small]
  refine ⟨⟨h.sub (.const h.front), ?_⟩, by simpa using a.center, ?_, .zero, ?_⟩
  · intro i hi; simp only [probe_zero, hub, mem_disc, TS.of]
    simp only [Prod.mk_sub_mk, sub_self]
    refine .pair .zero (.pair .zero ?_)
    apply high_pi_iff.mpr; intro j; fin_cases j
    · exact (show High W ((-1 : K) - -1) by simp)
    · exact (show High W ((0 : K) - 0) by simp)
    · exact probe_mem x hi
  · exact .const (show Price S ((3 : K) - 3) by zprice [])
  · intro u v q _ hv qS h
    simp only [probe_zero, hub_u, hub_v, mul_zero, zero_add] at *
    have e : Price (q - p) v := by zprice [a.wave.low, h, a.le, hv, qS]
    swing [e, a.amp_swing]

theorem run_sway (θ : K) : Sway (highTempo p) (fun i => run (probe x i) θ) := a.sway.rotor θ 0

theorem run_lock (θ : K) : Lock (highTempo p) p (layer (amplitude x) θ)
    (fun i => run (probe x i) θ) (fun i => profile (probe x i) θ) := by
  refine ⟨a.run_sway θ,
    by simpa using a.patch θ, a.disc_swing θ, a.small, (a.wave.layer_bounds θ).1, ?_, ?_, ?_⟩
  · rw [probe_zero, a.run_v]; zprice [a.wave.price]
  · apply Swing.zero.congr; intro i hi; dsimp only; rw [(a.still (probe_mem x hi)).run_u, sub_self]
  · exact .const (show Price _ ((3 : K) - 3) by zprice [])

theorem nearby {y : K} (h : y ∈ disc W x) (θ : K) : run y θ ∈ disc W (run x θ) := by
  have e := (a.run_sway θ).ride.moves (show (y - x) / mon W ∈ delta by zprice [h])
  simpa[probe, (mon_pos W).ne'] using e

theorem run_light : Light (Mesh.disc W univ).pad W (run x) :=
  (Light.const _).rotor ((Light.const _).sky (by price []) (fun _ _ => a.center)) Light.id
    (.const _)

theorem run_dif (θ : K) : HasDifZ (run x) θ 1 (run x θ).U := a.center.rotor_flow 0 θ
end Depth

variable [ArcTheory]

section

/-- Factoring out the amplitude. -/
theorem peel_hol {g : K → K} (a : Hol (fun y => y * g y) (disc W x))
    (b : (0 : K) ∈ disc W x → difZ (fun y => y * g y) 0 1 = g 0) : Hol g (disc W x) := by
  by_cases l : Low W x
  · obtain ⟨q, e⟩ := exists_exact (show x ≠ 0 by zprice [l])
    exact (a.div Hol.id (p := q) (fun y h => by zprice [l, e, h])).congr
      (fun y h => mul_div_cancel_left₀ _ (by zprice [h, l]))
  have t : (0 : K) ∈ disc W x := by zprice [l]
  have d := b t
  rw [← disc_eq t] at a ⊢
  apply hol_probe_iff.mpr
  have r := hol_probe_iff.mp a
  apply ((Arc.const (mon W)⁻¹).mul r.shift).congr
  intro i _
  dsimp only
  by_cases n : i = 0
  · subst i
    have e := probe_deriv a zero_mem_delta; dsimp only at e
    rw [shiftZ, slopeZ_zero, e, probe_zero, d, inv_mul_cancel_left₀ (mon_pos W).ne']
  rw [shiftZ, slopeZ_of_ne _ _ _ n, smul_eq_mul, smul_eq_mul, mul_one,
    zero_add, probe_zero, zero_mul, sub_zero]
  unfold probe; rw [zero_add, mul_assoc i, inv_mul_cancel_left₀ n,
    inv_mul_cancel_left₀ (mon_pos W).ne']

theorem peel_germ {g : K → K} (a : Hol (fun y => y * g y) (disc W x)) (b : HolAt g 0) :
    Hol g (disc W x) := peel_hol a
      (fun _ => by rw [HolAt.id.difZ_mul b, difZ_id, one_mul, zero_mul, add_zero])

end

section

omit [ArcTheory]

theorem run_foot (x θ : K) : (run x θ).foot = run x θ := by
  unfold run; rw [rotor_foot]; rfl

theorem quiet_dif {F : FieldK} {z : TS K} (u : ∀ d : TS K, d.Drift → F (z + d) = F z) :
    difZ F z (ex 0) = 0 := by
  rw [← difZ_const (F z) z (ex 0)]
  apply difZ_congr_line; filter_upwards with i
  exact u _ ⟨by simp [ex], by simp [ex], by simp [ex]⟩
end

variable [ElemTheory] [Aurora]

structure Sextant (D : Set (TS K)) (B J : FieldK) (house : Booth K) :
    Prop extends Transit D B J where
  quiet : ∀ z ∈ D, ∀ d : TS K, d.Drift → B (z + d) = B z
  readout : ∀ z ∈ D, z.foot = z → ∀ t, z.I * house.freq (t, z.c) = nu * goal J z
  register : ∀ x, HolAt house.freq x

structure Circuit (D : Set (TS K)) (p : ℝ) (x : K) : Prop extends Depth p x where
  through : ∀ θ, run x θ ∈ D

variable {D : Set (TS K)} {B J : FieldK} {house : Booth K}

omit [Aurora] in
theorem Circuit.near (a : Circuit D p x) (r : Region D) {y : K}
    (h : y ∈ disc W x) : Circuit D p y :=
  ⟨a.still h, fun θ => r.thick _ (a.through θ) (a.nearby h θ)⟩

section
variable (house)

def mapPoly (c : K) : K := 1 - spin * c / 3 + turnTerm c

def mapYaw (c : K) : K := spin / 3 - 5 / 24 * spin ^ 2 * c

def delay (t x : K) : K := house.freq (t, pitch x) / nu - mapPoly (pitch x)

def yawTail (t x : K) : K := house.yawRate (t, pitch x) / nu - mapYaw (pitch x)

def echo (t x : K) : K := pitch x ^3 * yawTail house t x

def rhythm (t x : K) : K := house.roundRate (t, pitch x) / nu
end

def rebirth (house : Booth K) (B : FieldK) (t x θ : K) : K :=
  delay house t x - difZ (fun u => B (run x u)) θ 1 / bandMass x

namespace Sextant

variable (r : Sextant D B J house) (a : Circuit D p x) (t : K)
include r a

omit [ArcTheory] [ElemTheory] in
theorem now (θ : K) : delay house t x = J (run x θ) / (run x θ).I := by
  let z := run x θ
  have c : z.c = pitch x := a.run_c θ
  have l : z.Crown := r.crown _ (a.through θ)
  have e := r.readout z (a.through θ) (run_foot _ _) t
  have n : normalQ z = 0 :=
    by unfold normalQ; rw [show radial z = 3 from rfl, show pr₁ z = 0 from rfl]; simp
  have w : z.c * z.I = -pφ z := div_mul_cancel₀ _ l.I_pos.ne'
  change delay .. = J z / z.I
  rw [delay, ← c, mapPoly, sub_eq_iff_eq_add, div_eq_iff nu_pos.ne']
  apply mul_left_cancel₀ l.I_pos.ne'
  rw [e, goal, model, n, drag, spinUp, mul_left_comm z.I _ nu]
  karith [w * (spin * nu), div_mul_cancel₀ (J z) l.I_pos.ne' * nu]

theorem rebirth_formula (θ : K) : rebirth house B t x θ =
    (residual B J (run x θ) - advection B (run x θ) + J (run x θ)) / (run x θ).I := by
  have e := a.through θ
  rw [rebirth, r.now a t θ,
    ((a.run_dif θ).comp (r.generator.hol r.toRegion e)).difZ, ← a.run_I θ, r.equation _ e,
  advection, lurch, show radial (run x θ) = 3 from rfl, show pr₁ (run x θ) = 0 from rfl]
  simp; karith

theorem crossing : Fringe (Mesh.disc W univ).pad reserve (fun θ => B (run x θ)) :=
  (r.generator.keen.fringe r.toRegion r.generator.lift).comp
    (a.run_light.map (fun θ _ => a.through θ))

theorem lifts_dif : LiftsOn (fun θ => difZ (fun u => B (run x u)) θ 1) lap.set :=
  ((r.crossing a).diff Mesh.cozy_disc_univ Price.one).lift.mono (subset_univ _)

theorem lifts_rebirth : LiftsOn (rebirth house B t x) lap.set :=
  (LiftsOn.const _).sub ((r.lifts_dif a).div (.const _) (fun _ _ => (mass_pos x).ne'))

theorem average[IntegrationTheory] : turn⁻¹ * integralZ lap
    (rebirth house B t x) = delay house t x := by
  have m : hub x ∈ D := a.start ▸ a.through 0
  have h := r.crossing a
  unfold rebirth; simp only [div_eq_mul_inv]
  rw [integralZ_sub, integralZ_const, lap_mass, smul_eq_mul, integralZ_mul_const,
    lap_ftc (h.lift.mono (subset_univ _)) (r.lifts_dif a)
      (fun _ _ => (h.holAt Mesh.cozy_disc_univ (mem_univ _)).hasDifZ _),
    a.stop, a.start, r.quiet _ m _ (slide_drift ..), sub_self, zero_mul,
      sub_zero, inv_mul_cancel_left₀ turn_pos.ne']

section
variable [Sound] [Silo.Warden.LowTheory]

theorem sharp (θ : K) :
    Swing ((highTempo p).save p) (2 * H)
    (fun i => rebirth house B t (probe x i) θ - Wake.roll (probe x i) θ) := by
  let z i := run (probe x i) θ
  have h := a.run_lock θ
  have m : z 0 ∈ D := by simpa [z] using a.through θ
  have e := advection_error r.generator r.toVista (fun _ n => quiet_dif (r.quiet _ n)) r.target
    (.inr rfl) m h.sway
  have l := h.frequency (r.yard.comp (r.along m h.sway))
  have u : 2 * H + bonus p ≤ reward - 0 := by price [(bonus_le _ a.small).2]
  apply (((e.div h.sway.I h.sway.crown.I_exact.low).mono u).save.add l).congr
  intro i hi; dsimp only
  rw [(r.rebirth_formula (a.near r.toRegion (probe_mem x hi)) t θ),
    sub_div _ (bill _), ← add_sub_assoc, sub_add_cancel]; rfl

variable [IntegrationTheory] [GenericTheory]

theorem swell :
    Swing ((highTempo p).save p) (2 * H)
      (fun i => delay house t (probe x i) - Wake.swell (probe x i)) := by
  have h := Swing.integral (fun θ _ => r.sharp a t θ)
    (fun i hi => (r.lifts_rebirth (a.near r.toRegion (probe_mem x hi)) t).sub (Wake.lifts_roll _))
      lap_price
  have l : Price 0 turn⁻¹ := by zprice [turn_exact]
  apply (((Swing.const l).mul h).mono (by price [])).congr
  intro i hi; dsimp only
  rw [integralZ_sub, mul_sub, r.average (a.near r.toRegion (probe_mem x hi)) t]; rfl

theorem swing_delay :
    Swing (highTempo p) (2 * H) (fun i => delay house t (probe x i)) := by
  have u : Swing (highTempo p) (2 * H) (fun i => Wake.swell (probe x i)) := by
    have h := Swing.integral (fun θ _ => Wake.roll_swing a.toDepth θ)
      (fun _ _ => Wake.lifts_roll _) lap_price
    unfold Wake.swell; swing [h, turn_exact]
  have l : (highTempo p).one ≤ ((highTempo p).save p).one := le_add_of_nonneg_right bonus_nonneg
  simpa only [sub_add_cancel] using ((r.swell a t).slow l le_rfl).add u

end

omit a

omit [ElemTheory] in
theorem hol_yaw (tc : K × K) : HolAt house.yawRate tc := ((r.register tc).holAt_difZ_const _).neg

theorem echo_germ : HolAt (echo house t) 0 := by
  obtain ⟨_, j⟩ := depth_exists (show Price 0 (0 : K) from .zero)
  have h : HolAt pitch 0 := (hol_probe_iff.mpr j.pitch_swing.arc).at_disc mem_disc_self
  unfold echo yawTail mapYaw; simp only [div_eq_mul_inv]
  exact (h.pow _).mul ((((r.hol_yaw _).comp ((HolAt.const t).pair h)).mul (.const _)).sub
    ((HolAt.const _).sub ((HolAt.const _).mul h)))

omit r[Aurora] in
theorem read_dif {f : K × K → K} (x : K) (h : HolAt f (t, pitch x)) :
    HasDifZ (fun y => f (t, pitch y)) x 1 (-x * pitch x ^ 3 * difZ f (t, pitch x) (0, 1)) := by
  have d := ((HasDifZ.const t).pair (pitch_dif x)).comp h
  rw [show (0, -(x * pitch x ^ 3)) =
    (-x * pitch x ^ 3) • ((0, 1) : K × K) by simp, h.difZ_dir_smul] at d
  exact d

theorem delay_dif (x : K) : difZ (delay house t) x 1 = x * echo house t x := by
  have f := pitch_dif x
  unfold delay mapPoly turnTerm
  simp only [div_eq_mul_inv]
  apply HasDifZ.difZ
  have c (a : K) := HasDifZ.const (x := x) (v := 1) a
  have u := ((read_dif t x (r.register _)).mul (c nu⁻¹)).sub (
    ((c 1).sub (((c spin).mul f).mul (c 3⁻¹))).add (
      ((c (spin ^ 2)).mul ((c 7).add ((c 15).mul (f.pow 2)))).mul (c 144⁻¹)))
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) u
  unfold echo yawTail mapYaw Booth.yawRate
  norm_num
  karith

theorem tail_dif (x : K) : difZ (yawTail house t) x 1 =
    -x * pitch x ^ 3 * (difZ house.yawRate (t, pitch x) (0, 1) / nu + 5 / 24 * spin ^ 2) := by
  unfold yawTail mapYaw; simp only [div_eq_mul_inv]
  apply HasDifZ.difZ
  refine Eq.mp (congrArg (HasDifZ _ x 1) ?_) (
    ((read_dif t x (r.hol_yaw _)).mul (.const _)).sub (
      (HasDifZ.const _).sub ((HasDifZ.const _).mul (pitch_dif x))))
  karith

include a
variable [Sound] [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory]

theorem delay_hol : Hol (delay house t) (disc W x) := hol_probe_iff.mpr (r.swing_delay a t).arc

theorem echo_hol : Hol (echo house t) (disc W x) :=
  peel_germ (((r.delay_hol a t).hol_difZ_const (.disc ..) 1).congr (fun y _ => r.delay_dif t y))
    (r.echo_germ t)

theorem swing_yawTail :
    Swing (lowTempo p) (2 * H - 2 * cost p) (fun i => yawTail house t (probe x i)) := by
  have d := probe_derivative (fun y h => r.swing_delay (a.near r.toRegion h) t)
  simp only [r.delay_dif t] at d
  have e := a.thin (r.echo_hol a t) d
  have l : Low (3 * 0) (pitch (probe x 0) ^ 3) := by rw [probe_zero]; zprice [a.sea]
  apply Swing.cancel (g := fun i => pitch (probe x i) ^ 3)
  · swing [a.pitch_swing.low]
  · exact l.mono (by price [])
  · exact (e.mono (by price [])).congr (fun _ _ => mul_comm _ _)

theorem sharp_echo : Price (2 * H - 2 * cost p + bonus p) (echo house t x - Wake.swellSlope x) := by
  have j : ∀ y ∈ disc W x,
    Price (2 * H - cost p + bonus p) (y * (echo house t y - Wake.swellSlope y)) := by
    intro y h
    have b := a.near r.toRegion h
    have d := probe_price (f := fun x => delay house t x - Wake.swell x) (r.swell b t)
    have m := Wake.swell_dif b.toDepth
    rw [((r.delay_hol a t).at_disc h).difZ_sub (m.1.at_disc mem_disc_self), r.delay_dif, m.2,
      ← mul_sub] at d
    exact d.mono (by change _ ≤ 2 * H + (S - p + bonus p) - W; unfold cost; price [])
  exact (a.peel ((r.echo_hol a t).sub (Wake.hol_swellSlope a.toDepth)) j).mono (by price [])

end Sextant

def yawPrice (p : ℝ) : ℝ := min S (2 * H - 2 * p)

def rhythmPrice (p : ℝ) : ℝ := min (2 * S) (2 * H - 2 * cost p)

omit [ArcTheory] [ElemTheory] [Aurora] in
theorem yaw_slack (p : ℝ) : yawPrice p < 2 * H - 2 * cost p + bonus p := by
  unfold yawPrice cost bonus; split <;> rename_i e <;> price [e]

omit [ArcTheory] [ElemTheory] [Aurora] in
theorem nu_value : nu = K.sqrt 3 / 9 := by
  rw [nu, show (27 : K) = 3 ^ 2 * 3 by norm_num, K.sqrt_mul (sq_nonneg _), K.sqrt_sq (by norm_num)]
  field_simp [show K.sqrt 3 ≠ 0 by zprice []]
  rw [K.sq_sqrt (by norm_num)]; norm_num

variable [Sound] [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory]

namespace Sextant
variable (r : Sextant D B J house) (a : Circuit D p x) (t : K)
include r a

omit r a [ArcTheory] [ElemTheory] [Sound] [Aurora] [Silo.Warden.LowTheory]
    [IntegrationTheory] [GenericTheory] in
theorem yaw_formula (h : Booth K) (x : K) : h.yawRate (t, pitch x) =
    nu * (mapYaw (pitch x) + yawTail h t x) := by
  rw [yawTail, add_sub_cancel _, mul_div_cancel₀ _ nu_pos.ne']

theorem yaw :
    ExactPrice (yawPrice p) (house.yawRate (t, pitch x)) ∧ 0.002 * spin ≤ house.yawRate
      (t, pitch x) := by
  let s := Wake.swellSlope x / pitch x ^ 3
  have l : ExactPrice (2 * H - 2 * p) s ∧ 0 < s := by
    unfold s; zprice +sign [Wake.swell_prop a.toDepth, a.sea, pitch_pos x]
  have e : High (yawPrice p) (yawTail house t x - s) := by
    have h : pitch x ^ 3 * (yawTail house t x - s) = echo house t x - Wake.swellSlope x := by
      rw [mul_sub, mul_div_cancel₀ _ (by zprice [a.sea])]; rfl
    zprice [h, yaw_slack p, r.sharp_echo a t, a.sea]
  let M := spin / 3 + yawTail house t x - 5 / 24 * spin ^ 2 * pitch x
  have u : mapYaw (pitch x) + yawTail house t x = M := by unfold M mapYaw; karith
  have j : M - spin / 6 = spin / 6 + s + ((yawTail house t x - s) - 5 / 24 * spin ^ 2 * pitch x) :=
    by unfold M; karith
  have b : ExactPrice (yawPrice p) (M - spin / 6) ∧ 0 < M - spin / 6 := by
    rw [j]; unfold yawPrice at *; zprice +sign [e, l, a.sea]
  rw [yaw_formula, u]
  constructor
  · rw [← sub_add_cancel M (spin / 6)]
    unfold yawPrice at *
    zprice +sign [b, nu_exact]
  · have y : 0.002 ≤ nu / 6 := by
      by_contra! g
      karith [g, g * nu_pos, nu_sq]
    karith [y * (show 0 < spin by zprice +sign []), b.2 * nu_pos]

theorem precession (h : p = 0) :
    Price (2 * S) (house.yawRate (t, pitch x) - K.sqrt 3 / 27 * spin) := by
  have e : Price (2 * S) (yawTail house t x) := by
    simpa only [probe_zero] using (r.swing_yawTail a t).front.mono
      (show 2 * S ≤ 2 * H - 2 * cost p by unfold cost; price [h])
  rw [yaw_formula, mapYaw, ← show nu * (spin / 3) = K.sqrt 3 / 27 * spin by rw [nu_value]; karith,
    ← mul_sub, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  zprice [a.sea, e, nu_exact]

theorem twist (h : p = 0) :
    Price (2 * S + s 295)
    (-difZ house.yawRate (t, pitch x) (0, 1) - nu * (5 / 24) * spin ^ 2) := by
  have j := probe_price (r.swing_yawTail a t)
  change Price (2 * H - 2 * (p + s 271) + (S - p) - W) _ at j
  rw [r.tail_dif] at j
  let d := difZ house.yawRate (t, pitch x) (0, 1)
  rw [show -d - nu * (5 / 24) * spin ^ 2 =
    -(nu * (d / nu + 5 / 24 * spin ^ 2)) by karith [mul_div_cancel₀ d nu_pos.ne']]
  unfold d; zprice [j, h, a.low, a.sea, nu_exact]

theorem swing_rhythm :
    Swing (lowTempo p) (rhythmPrice p) (fun i => rhythm house t (probe x i) - 1) := by
  have e (y : K) : rhythm house t y - 1 =
    spin ^ 2 * (7 - 15 * pitch y ^ 2) / 144 + delay house t y + pitch y * yawTail house t y := by
    unfold rhythm delay yawTail Booth.roundRate mapPoly mapYaw turnTerm; karith
  simp only [e]
  unfold rhythmPrice
  have w : 0 ≤ cost p := by unfold cost; price [a.small]
  swing [r.swing_yawTail a t, (r.swing_delay a t).low, a.pitch_swing.low, spin_exact, w]

theorem rhythm_price : Price (rhythmPrice p) (rhythm house t x - 1) ∧ ExactPrice 0
    (rhythm house t x) := by
  have i : 0 < rhythmPrice p := by unfold rhythmPrice cost; price [a.le]
  have e := (r.swing_rhythm a t).front
  rw [probe_zero] at e; zprice [i, e]

end Sextant

/-! ### Covering inclinations -/

def swellKey (c : K) : K := K.sqrt (1 - c ^ 2) / c

section

omit [ArcTheory] [ElemTheory] [Aurora] [Sound] [Silo.Warden.LowTheory]
    [IntegrationTheory] [GenericTheory]

theorem pitch_cover {c : K} (a : 0 < c) (e : c ≤ 1) : pitch (swellKey c) = c := by
  have l : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr (by simpa using sq_le_sq₀ a.le zero_le_one |>.mpr e)
  have v : 1 + (swellKey c) ^ 2 = c⁻¹ ^2 := by
    rw [swellKey, div_pow, K.sq_sqrt l]; field_simp [a.ne']; karith
  rw [pitch, bandMass, v, K.sqrt_sq (inv_nonneg.mpr a.le), inv_inv]

theorem key_depth {c : K} (a : ExactPrice 0 c) : ∃ p,
    Depth p (swellKey c) := depth_exists (by unfold swellKey; zprice [a])

theorem key_coast {c : K} (a : c ∈ Icc 0.07 0.4) : Depth 0 (swellKey c) := by
  have h : 0.5 ≤ 1 - c ^ 2 := by
    have z : 0 < c := by karith [a.1]
    karith [a.2, a.2 * z]
  have e : ExactPrice 0 (swellKey c) := by unfold swellKey; zprice +sign [h, a.1, a.2]
  exact ⟨le_rfl, by price [], e.price, fun _ => e.low⟩

theorem key_eq {z : TS K} (a : z.Crown) : swellKey z.c = K.sqrt (z.u ^ 2 + z.v ^ 2) / z.c := by
  unfold swellKey; rw [← a.circle, add_sub_cancel_right]

theorem key_near {z w : TS K} (a : z.Crown) (b : w.Crown)
    (u : High S (w.u - z.u)) (v : High S (w.v - z.v))
    (d : Depth p (swellKey z.c)) : Depth p (swellKey w.c) := by
  rw [key_eq a] at d
  rw [key_eq b]
  refine ⟨d.small, d.le, ?_, ?_⟩<;>zprice +sign [d.price, d.low, a.c_exact, b.c_exact, u, v, d.le]
end
end

/-!
## Oar: Radial dynamics

Continuing the stationary estimates from `Yaw`. At target phase
points define `dent` by

    physical radius = target radius + spin * inclination + dent.

Also `pathP` is physical radial momentum times a normalization.
`joinRP` adds the two functions; at an equatorial crossing with
`pathP` zero it equals `dent`.

* `Windlass.moves`: exact system on the photon tori. The right
  sides are approximately pathP and dent respectively — giving
  hyperbolic dynamics in the normal directions; need precise
  control of the forcing terms (including price and sign of leading
  singularity in `dip`).
* `trail` is `joinRP` along a circle `run`; it satisfies an
  equation with constant hyperbolic exponent. The orbital frequency
  factor can itself be replaced by a constant with the difference
  absorbed in forcing error (using `Yaw`).
* Invert by periodic kernel lap integration, getting approximation
  by model `Wake.strut`, using layer integration bound. Again divide
  by amplitude after differentiation to get precise sign for
  crossing slope (`falling`).
* Away from low amplitude we control more general derivatives
  tangential to the photon manifold. For this one can split off the
  orbital direction (use exact equations), leaving vectors whose
  effect on angular coordinates u,v is that of dilation (so use
  amplitude estimates; `Slice.aligned`).
-/

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK

variable [Request] [Design] [Block]

def dent (B : FieldK) (z : TS K) : K := radial (ship B z) - radial z - spin * z.c

def pathP (B : FieldK) (z : TS K) : K := 3 * pr₁ (ship B z) / z.I

def joinRP (B : FieldK) (z : TS K) : K := dent B z + pathP B z

theorem dent_eq (B : FieldK) (z : TS K) : dent B z=
    (radial (emitFrom B z) - radial z) + spin * ((emitFrom B z).c - z.c) := by
  simp [dent, ship, mast, ex]; karith

theorem ship_pr (B : FieldK) (z : TS K) : pr₁ (ship B z) = pr₁
    (emitFrom B z) := by simp [ship, mast, ex]

variable [ArcTheory] [ElemTheory] [Aurora]

def oar (B : FieldK) (z : TS K) : K := difZ nilK (emitFrom B z) (ep 1)

def dip (B : FieldK) (z : TS K) : K := 3 * (-difZ nilK (emitFrom B z) (ex 1)) / z.I

def slip (B : FieldK) (z : TS K) : K := oar B z - pathP B z

def stroke (house : Booth K) (z : TS K) : K := house.roundRate (z.1, z.c) / nu

structure Windlass (D : Set (TS K)) (B J : FieldK) (house : Booth K) :
    Prop extends Sextant D B J house where
  motor : ∀ z ∈ D, z.foot = z →
    (ham (goal J) z - stroke house z • z.U).Drift
  still : ∀ z ∈ D, ∀ d : TS K, d.Drift → ship B (z + d) = ship B z + d

variable {D : Set (TS K)} {B J : FieldK} {house : Booth K} {z : TS K}

namespace Transit
variable (a : Transit D B J) {k : Tempo} {x : K → TS K}
include a

theorem hol_ship (h : z ∈ D) : HolAt (ship B) z :=
  (hol_mast (a.crown _ (a.output.mem h))).comp (a.output.hol h)

theorem hol_dent (h : z ∈ D) : HolAt (dent B) z :=
  (((a.hol_ship h).snd.fst.apply 1).sub (HolAt.id.snd.fst.apply 1)).sub
    ((HolAt.const _).mul (a.crown _ h).holAt_c)

theorem hol_P (h : z ∈ D) : HolAt (pathP B) z :=
  ((HolAt.const _).mul ((a.hol_ship h).snd.snd.apply 1)).div
    (a.crown _ h).holAt_I (a.crown _ h).I_pos.ne'

section
variable (h : x 0 ∈ D) (kx : Sway k x)
include h kx

theorem changes_c : Swing k stepPrice (fun i => (emitFrom B (x i)).c - (x i).c) :=
  ((kx.glare fringe_c).diff (a.output.swing h kx) (by price [])).mono (by price [])

theorem changes_I : Swing k stepPrice (fun i => (emitFrom B (x i)).I - (x i).I) :=
  ((kx.glare fringe_I).diff (a.output.swing h kx) (by price [])).mono (by price [])

theorem emit_sway : Sway k (fun i => emitFrom B (x i)) :=
  kx.adjust ((a.output.swing h kx).mono (by price []))

theorem dent_swing : Swing k stepPrice (fun i => dent B (x i)) := by
  simp only [dent_eq]
  have u : Swing k stepPrice (fun i => radial (emitFrom B (x i)) - radial (x i)) :=
    (a.output.swing h kx).snd.fst.apply 1
  swing [u, a.changes_c h kx, spin_exact]

theorem P_swing : Swing k S (fun i => pathP B (x i)) := by
  simp only [pathP, ship_pr]; swing [(a.emit_sway h kx).normal, kx.I, kx.crown.I_exact]

end

theorem keen_dent : Keen D true stepPrice (dent B) := fun _ _ _ h kx => a.dent_swing h kx

theorem fringe_join : Fringe (Mesh.disc W D).pad S (joinRP B) := by
  have b : Keen D true S (joinRP B) := fun _ _ _ h kx =>
    ((a.dent_swing h kx).mono (by price [])).add (a.P_swing h kx)
  apply b.fringe a.toRegion
  unfold joinRP; simp only [dent_eq, pathP, ship_pr]
  have t := a.output.lift
  have c := fringe_c.lift.mono a.toRegion.sub
  exact (((t.snd.fst.apply 1).sub (LiftsOn.id.snd.fst.apply 1)).add
    ((LiftsOn.const _).mul ((c.comp t a.output.mem).sub c))).add (
    ((LiftsOn.const _).mul (t.snd.snd.apply 1)).div (fringe_I.lift.mono a.toRegion.sub)
      (fun _ h => (a.crown _ h).I_pos.ne'))

variable (h : x 0 ∈ D) (kx : Sway k x) (n : ∀ i ∈ delta, (x i).foot = x i)
include h kx

theorem emit_yard : MapsTo (fun i => here (emitFrom B (x i))) delta yard :=
  a.yard.comp (a.output.mem.comp (a.along h kx))

include n

theorem foot_pr : Swing k stepPrice (fun i => pr₁ (emitFrom B (x i))) := by
  apply ((a.output.swing h kx).snd.snd.apply 1).congr
  intro i hi; change _ - pr₁ (x i) = _
  rw [show pr₁ (x i) = 0 by rw [← n i hi]; rfl, sub_zero]

theorem foot_r : Swing k stepPrice (fun i => radial (emitFrom B (x i)) - 3) := by
  apply ((a.output.swing h kx).snd.fst.apply 1).congr
  intro i hi; change _ - radial (x i) = _
  rw [show radial (x i) = 3 by rw [← n i hi]; rfl]

theorem foot_P : Swing k stepPrice (fun i => pathP B (x i)) := by
  simp only [pathP, ship_pr]; swing [a.foot_pr h kx n, kx.I, kx.crown.I_exact]

theorem foot_join : Swing k stepPrice (fun i => joinRP B (x i)) :=
  (a.dent_swing h kx).add (a.foot_P h kx n)

variable [Sound] [Silo.Warden.LowTheory]

theorem slip_swing : Swing k (2 * S + s 297) (fun i => slip B (x i)) := by
  have e := a.emit_sway h kx
  have u : Swing k (2 * S + s 297)
    (fun i => pathP B (x i) * ((emitFrom B (x i)).I - (x i).I) / (emitFrom B (x i)).I) := by
    swing [e.I, e.crown.I_exact, a.foot_P h kx n, a.changes_I h kx]
  apply ((e.speed (a.emit_yard h kx) ((a.foot_pr h kx n).mono (by price []))).sub u).congr
  intro i hi
  simp only [slip, oar, pathP, ship_pr]
  field_simp [(e.throughout i hi).I_pos.ne', (kx.throughout i hi).I_pos.ne']; karith

theorem oar_swing : Swing k stepPrice (fun i => oar B (x i)) := by
  simpa only [slip, sub_add_cancel] using
    ((a.slip_swing h kx n).mono (by price [])).add (a.foot_P h kx n)

theorem dip_swing : Swing k stepPrice (fun i => dip B (x i)) := by
  have e := a.emit_sway h kx
  have m := a.output.mem h
  have l : Price 0 (ex 1) := by
    have u : Price 0 (Pi.single 1 (1 : K) : KV 3) := price_pi_iff.mpr
      (fun i => by rw [Pi.single_apply]; split; exact .one; exact .zero)
    unfold ex; zprice [u]
  have d := ((a.keen_bill true).air a.toRegion (.inr rfl) m e).dif (Swing.const l)
  have c := a.acc true (.inr rfl) m e
  have u : Swing k stepPrice (fun i => (emitFrom B (x i)).I * (radial (emitFrom B (x i)) - 3) / 3)
    := by swing [e.I, a.foot_r h kx n]
  have f : Swing k stepPrice (fun i => difZ nilK (emitFrom B (x i)) (ex 1)) := by
    simpa only [sub_add_cancel, add_sub_cancel_right] using
      ((c.mono (by price [])).add (d.mono (by price []))).sub u
  unfold dip; swing [f, kx.I, kx.crown.I_exact]

theorem dip_fix :
    Swing k (3 * S - W) (fun i => dip B (x i) - dent B (x i) +
      3 * (difZ bill (emitFrom B (x i)) (ex 1) / (emitFrom B (x i)).I)) := by
  have e := a.emit_sway h kx
  have c := a.acc true (.inr rfl) (a.output.mem h) e
  suffices Swing k (3 * S - W) (fun i => let z := emitFrom B (x i)
    (dip B (x i) * (z.I - (x i).I) - 3 * (difZ nilK z (ex 1) + z.I *
      (radial z - 3) / 3 - difZ bill z (ex 1))) / z.I - spin * (z.c - (x i).c)) by
    apply this.congr
    intro i hi
    dsimp only; rw [dent_eq, show radial (x i) = 3 by rw [← n i hi]; rfl]
    unfold dip
    field_simp [(e.throughout i hi).I_pos.ne', (kx.throughout i hi).I_pos.ne']; karith
  dsimp only; swing [e.I, e.crown.I_exact, a.changes_c h kx,
    a.changes_I h kx, spin_exact, a.dip_swing h kx n, c]

end Transit

omit [Aurora] in
theorem c_U (c : z.Crown) : difZ TS.c z z.U = 0 := by
  have i := HasDifZ.id (x := z) (v := z.U)
  have d : HasDifZ TS.I z z.U 0 := c.dI_U ▸ (c.holAt_I.hasDifZ z.U)
  simpa [c.pp_U] using! ( (i.snd.snd.apply 0).neg.div d c.I_pos.ne').difZ

omit [ArcTheory] [ElemTheory] [Aurora] in
theorem drift_scale {d : TS K} (h : d.Drift) (x : K) :
    (x • d).Drift := ⟨by simp [h.r], by simp [h.y], by simp [h.p]⟩

namespace Windlass
variable (a : Windlass D B J house)
include a
section
variable (h : z ∈ D)
include h

omit [ArcTheory] [ElemTheory] in
theorem still_dent {d : TS K} (e : d.Drift) : dent B (z + d) = dent B z :=
  by unfold dent; rw [a.still _ h _ e, e.add_r, e.add_r, e.c_add]

omit [ArcTheory] [ElemTheory] in
theorem still_join {d : TS K} (e : d.Drift) : joinRP B (z + d) = joinRP B z :=
  by unfold joinRP pathP; rw [a.still_dent h e, a.still _ h _ e, e.add_p, e.I_add]

omit [ArcTheory] [ElemTheory] in
theorem still_d_ship {d : TS K} (e : d.Drift) : difZ (ship B) z d = d := by
  have f := HasDifZ.id (x := z) (v := d)
  have t : HasDifZ (fun y => ship B z + (y - z)) z d d :=
    by simpa using! (HasDifZ.const (ship B z)).add (f.sub (.const z))
  exact (t.congr_line (by
    filter_upwards with i; rw [a.still _ h _ (drift_scale e i), add_sub_cancel_left])).difZ

variable [Sound] [Silo.Warden.LowTheory]

theorem moves (n : z.foot = z) :
    stroke house z * difZ (dent B) z z.U = oar B z ∧
    stroke house z * difZ (pathP B) z z.U = dip B z := by
  have b := a.motor _ h n
  have c := a.crown _ h
  have t := a.hol_ship h
  have e := a.still_d_ship h b
  rw [t.difZ_dir_sub, t.difZ_dir_smul] at e
  have d := t.hasDifZ z.U
  constructor
  · have i : HasDifZ TS.c z z.U 0 := c_U c ▸ c.holAt_c.hasDifZ z.U
    have j := HasDifZ.id (x := z) (v := z.U)
    have l : difZ (dent B) z z.U = radial (difZ (ship B) z z.U) := by
      simpa[c.r_U] using! (((d.snd.fst.apply 1).sub (j.snd.fst.apply 1)).sub
        ((HasDifZ.const spin).mul i)).difZ
    rw [l]
    symm; apply sub_eq_zero.mp; rw [oar, ← a.geo_r h]
    exact (congrArg (fun y : TS K => radial y) e).trans b.r
  · have i : HasDifZ TS.I z z.U 0 := c.dI_U ▸ (c.holAt_I.hasDifZ z.U)
    have j := ((HasDifZ.const 3).mul (d.snd.snd.apply 1)).div i c.I_pos.ne'
    have l : stroke house z * pr₁ (difZ (ship B) z z.U) = -difZ nilK (emitFrom B z) (ex 1) := by
      rw [← a.geo_p h]; symm; apply sub_eq_zero.mp
      exact (congrArg (fun y : TS K => pr₁ y) e).trans (congrFun b.p 1)
    unfold pathP; rw [j.difZ, dip, ← l]
    field_simp [c.I_pos.ne']; karith

end

end Windlass

omit [ArcTheory] [ElemTheory] [Aurora] in
theorem Sway.low {p : ℝ} {x : K → TS K} (a : Sway (highTempo p) x) : Sway (lowTempo p) x :=
  ⟨⟨a.ride.diff.low, a.ride.moves⟩, a.crown, a.radial_shift.low,
    a.normal.low, fun u v e l => (a.align u v e l).low⟩

variable {p : ℝ} {x : K}

theorem Transit.emit_lock (a : Transit D B J) (u : Circuit D p x) (θ : K) :
    Lock (lowTempo p) p (layer (amplitude x) θ) (fun i => emitFrom B (run (probe x i) θ))
      (fun i => profile (probe x i) θ) := by
  have b := u.run_lock θ
  have k := b.sway.low
  let pth (i : K) := run (probe x i) θ
  have h : pth 0 ∈ D := by unfold pth; rw [probe_zero]; exact u.through θ
  have e := a.output.swing h k
  refine ⟨a.emit_sway h k, b.depth, b.sine.low, b.nonneg, b.le, ?_, ?_,
    (a.foot_r h k (fun _ _ => run_foot ..)).mono (by price [] )⟩
  · have d := ((k.glare sky_daylight.v.fringe).diff e (by price [])).front
    unfold pth at d
    zprice [b.v0, d, u.le]
  · have d := (k.glare sky_daylight.u.fringe).diff e (by price [])
    exact ((d.mono (by price [])).add b.slip.low).congr (fun _ _ => sub_add_sub_cancel ..)

def trail (B : FieldK) (x θ : K) : K := joinRP B (run x θ)

def fluke (B : FieldK) (x θ : K) : K := trail B x θ - difZ (trail B x) θ 1

def radialPrice (p : ℝ) : ℝ := min (3 * S - W) (2 * H - p + bonus p)

def hubDent (B : FieldK) (x : K) : K := joinRP B (hub x)

namespace Windlass

variable (a : Windlass D B J house) (u : Circuit D p x)
include a u

theorem trail_fringe : Fringe (Mesh.disc W univ).pad S (trail B x) :=
  a.fringe_join.comp (u.run_light.map (fun θ _ => u.through θ))

theorem lifts_fluke : LiftsOn (fluke B x) lap.set :=
  let h := a.trail_fringe u
  (h.lift.sub (h.diff Mesh.cozy_disc_univ Price.one).lift).mono (subset_univ _)

theorem lap_identity [IntegrationTheory] : hubDent B x = integralZ lap
    (fun θ => fade θ * fluke B x θ) := by
  rw [hubDent, ← u.start]
  have h := a.trail_fringe u
  apply fade_stroke (h.lift.mono (subset_univ _)) (a.lifts_fluke u)
  · intro θ _
    rw [fluke, sub_sub_cancel]
    exact (h.holAt Mesh.cozy_disc_univ (mem_univ _)).hasDifZ _
  · rw [trail, u.stop, a.still_join (u.start ▸ u.through 0) (slide_drift ..), trail, u.start]

variable [Sound] [Silo.Warden.LowTheory]

theorem trail_dif (θ : K) : rhythm house 0 x * difZ (trail B x) θ 1 =
    oar B (run x θ) + dip B (run x θ) := by
  have h := u.through θ
  have b := a.moves h (run_foot ..)
  have e : stroke house (run x θ) = rhythm house 0 x := by rw [stroke, u.run_c]; rfl
  unfold trail joinRP
  have d := u.run_dif θ
  rw [((d.comp (a.hol_dent h)).add (d.comp (a.hol_P h))).difZ, ← e, mul_add, b.1, b.2]

variable [IntegrationTheory] [GenericTheory]

theorem row (θ : K) :
    Swing (lowTempo p) (radialPrice p + p - layer (amplitude x) θ)
    (fun i => fluke B (probe x i) θ - Wake.reach (probe x i) θ) := by
  let z (i : K) := run (probe x i) θ
  have k : Sway (lowTempo p) z := (u.run_sway θ).low
  have h : z 0 ∈ D := by unfold z; simpa using u.through θ
  have n : ∀ i ∈ delta, (z i).foot = z i := fun _ _ => run_foot ..
  have d : Swing (lowTempo p) stepPrice (fun i => difZ (trail B (probe x i)) θ 1) := by
    apply Swing.cancel (g := fun i => rhythm house 0 (probe x i))
    · have b : 0 ≤ rhythmPrice p := by unfold rhythmPrice cost; price [u.le]
      simpa only [sub_add_cancel] using ((a.swing_rhythm u 0).mono b).add (.const Price.one)
    · simpa using (a.rhythm_price u 0).2.low
    · apply ((a.oar_swing h k n).add (a.dip_swing h k n)).congr
      intro i hi; dsimp only [z]; rw [← a.trail_dif (u.near a.toRegion (probe_mem x hi)), mul_comm]
  have g := a.slip_swing h k n
  have f := a.dip_fix h k n
  have e := (a.emit_lock u θ).force (a.emit_yard h k) (halftone p)
  let q := radialPrice p + p - layer (amplitude x) θ
  have b := (u.wave.layer_bounds θ).1
  have s₁ : q ≤ 2 * S + s 297 := by unfold q radialPrice; price [b]
  have s₂ : q ≤ 3 * S - W := by unfold q radialPrice; price [b]
  have s₃ : q ≤ 0 + (2 * H - layer (amplitude x) θ + bonus p) := by unfold q radialPrice; price []
  have s₄ : q ≤ rhythmPrice p + stepPrice := by
    unfold q radialPrice rhythmPrice cost; price [b, u.le, (bonus_le _ u.small).2]
  apply (( ((g.neg.mono s₁).sub (f.mono s₂)).add (
    ((Swing.const (show Price 0 (3 : K) by zprice [])).mul e).mono s₃)).add (
    ((a.swing_rhythm u 0).mul d).mono s₄)).congr
  intro i hi
  have l := a.trail_dif (u.near a.toRegion (probe_mem x hi)) θ
  simp only [slip, z, fluke, Wake.reach, pulse]
  unfold trail joinRP at l⊢
  karith [l]

theorem pull :
    Swing (lowTempo p) (radialPrice p)
      (fun i => hubDent B (probe x i) - Wake.strut (probe x i)) := by
  let F (y θ : K) := fade θ * (fluke B y θ - Wake.reach y θ)
  apply Swing.congr (f := fun i => integralZ lap (F (probe x i)))
  · apply u.wave.swing_integrate
    · intro i hi
      exact lifts_fade.mul
        ((a.lifts_fluke (u.near a.toRegion (probe_mem x hi))).sub (Wake.lifts_reach _))
    · intro θ h; unfold F; swing [(fade_prop θ h).1, a.row u θ]
  · intro i hi; dsimp only
    simp only [F, mul_sub, integralZ_sub, Wake.strut,
      a.lap_identity (u.near a.toRegion (probe_mem x hi))]

theorem hub_hol : Hol (hubDent B) (disc W x) := by
  simpa only [sub_add_cancel] using
    ((hol_probe_iff (f := fun y => hubDent B y - Wake.strut y) (x := x)).mpr (a.pull u).arc).add
      (Wake.strut_dif u.toDepth).1

end Windlass

def sheer (B : FieldK) (x : K) : K := spin * pitch x + hubDent B x

omit [ArcTheory] [ElemTheory] [Aurora] in
theorem radial_slack (p : ℝ) :
    min S (2 * H - 3 * p) < radialPrice p - 2 * cost p := by
  unfold radialPrice cost bonus; split <;>rename_i e <;>price [e]

omit [ElemTheory] [Aurora] in
theorem divide_out {f : K → K}
    (a : Hol f (disc W x)) (e : (0 : K) ∈ disc W x → f 0 = 0) :
    ∃ g : K → K, Hol g (disc W x) ∧ EqOn (fun y => y * g y) f (disc W x) := by
  classical
  let g (y : K) := if y = 0 then difZ f 0 1 else f y / y
  have l : EqOn (fun y => y * g y) f (disc W x) := by
    intro y h
    simp only [g]
    split
    · subst y; rw [zero_mul, e h]
    · exact mul_div_cancel₀ _ ‹_›
  refine ⟨g, peel_hol (a.congr l.symm) ?_, l⟩
  intro h; rw [difZ_congr (l.eventuallyEq_of_mem ((WideZ.disc ..).near h))]
  simp [g]

namespace Windlass
variable [Sound] [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory]
  (a : Windlass D B J house) (u : Circuit D p x)
include a u

theorem sheer_hol : Hol (sheer B) (disc W x) :=
  ((Hol.const _).mul (hol_probe_iff.mpr u.pitch_swing.arc)).add (a.hub_hol u)

theorem falling (e : (0 : K) ∈ disc W x → difZ (sheer B) 0 1 = 0) :
    ∃ g : K → K, Hol g (disc W x) ∧ EqOn (fun y => difZ (sheer B) y 1)
      (fun y => y * g y) (disc W x) ∧
      g x ≤ -(spin * pitch x ^ 3 / 2) := by
  obtain ⟨g, h, r⟩ := divide_out ((a.sheer_hol u).hol_difZ_const (.disc ..) 1) e
  refine ⟨g, h, r.symm, ?_⟩
  let off (y : K) := g y + spin * pitch y ^ 3 + Wake.strutSlope y
  have i : Hol pitch (disc W x) := hol_probe_iff.mpr u.pitch_swing.arc
  have f : Hol off (disc W x) :=
    (h.add ((Hol.const _).mul (i.pow 3))).add (Wake.hol_strutSlope u.toDepth)
  have d : Price (radialPrice p - cost p - cost p) (off x) := by
    apply u.peel f
    intro y j
    have v := u.near a.toRegion j
    have l : difZ (fun y => hubDent B y - Wake.strut y) y 1 = y * off y := by
      have q : y * g y = difZ (sheer B) y 1 := r j
      have b := (a.hub_hol u).at_disc j
      unfold sheer at q
      rw [((HolAt.const _).mul (i.at_disc j)).difZ_add b,
        ((HasDifZ.const spin).mul (pitch_dif y)).difZ] at q
      rw [b.difZ_sub ((Wake.strut_dif u.toDepth).1.at_disc j), (Wake.strut_dif v.toDepth).2]
      unfold off; karith [q]
    rw [← l]
    exact (probe_price (a.pull v)).mono
      (by change _ ≤ radialPrice p + (S - p) - W; unfold cost; price [])
  have b : -(spin * pitch x ^ 3 / 2) - g x = spin * pitch x ^ 3 / 2 + Wake.strutSlope x - off x :=
    by unfold off; karith
  apply sub_nonneg.mp
  rw [b]; zprice +sign [u.sea, pitch_pos x, Wake.strut_prop u.toDepth, d, radial_slack p]

end Windlass

/-! ### Tangential estimates away from low amplitude -/

def stride : Tempo := ⟨W, 0, by price []⟩

def rower (z w : TS K) (i : K) : TS K := z + probe 0 i • w

variable {w : TS K}
section

omit [Aurora]

omit [ArcTheory] [ElemTheory] in
@[simp] theorem rower_zero (z w : TS K) : rower z w 0 = z := by simp [rower]

omit [ElemTheory] in
theorem rower_price {k : Tempo} {f : FieldK} (h : Swing k p (fun i => f (rower z w i))) :
    Price (p + k.one - W) (difZ f z w) := by
  rw [← difZ_line]
  exact probe_price h

structure Slice (z w : TS K) : Prop where
  crown : z.Crown
  foot : z.foot = z
  tangent : w.Tangent
  price : Price 0 w

namespace Slice
variable (a : Slice z w)
include a

omit [ElemTheory] in
theorem ride : Ride W stride (rower z w) := by
  constructor
  · rw [rower_zero]; simp only [rower, add_sub_cancel_left]
    swing [probe_swing (x := 0) (k := stride) (p := 0) Price.zero
      (by price []) (by change 0 + W ≤ W; simp), a.price]
  · intro i h; rw [rower_zero]
    exact add_mem_disc (by zprice [a.price, probe_mem 0 h])

omit [ElemTheory] in
theorem glare {f : FieldK} (h : Fringe daylight.pad 0 f) : Air 0 stride 0 (rower z w) f :=
  a.ride.fringe h cozy_daylight rfl (by rw [rower_zero]; exact a.crown)

omit [ArcTheory] [ElemTheory] in
theorem crown_row : (rower z w 0).Crown := by simpa using a.crown

omit [ArcTheory] [ElemTheory] in
theorem foot_row (i : K) : (rower z w i).foot = rower z w i := a.tangent.foot_line a.foot _

theorem sways : Sway 0 (rower z w) := by
  have t := a.foot_row 0
  exact .rest a.crown_row (by rw [← t]; exact (show Price S ((3 : K) - 3) by simp))
    (by rw [← t]; exact .zero) a.ride.arc a.ride.moves

omit a [ElemTheory] in
theorem rower_dif {f : FieldK} (h : HolAt f z) :
    d1 (fun i => f (rower z w i)) = mon W * difZ f z w := by
  have e : HasDifZ (rower z w) 0 1 (mon W • w) := by
    simpa using! (HasDifZ.const z).add ((probe_dif (x := 0) 0).smul (.const w))
  rw [d1, (e.comp (show HolAt f (rower z w 0) by simpa using h)).difZ,
    rower_zero, h.difZ_dir_smul, smul_eq_mul]

theorem aligned {r : K} (h : Price 0 r) (u : difZ TS.u z w = r * z.u)
    (v : difZ TS.v z w = r * z.v) :
    Sway stride (rower z w) := by
  refine ⟨a.ride, a.crown_row, ?_, ?_, ?_⟩
  · apply Swing.zero.congr
    intro i _; dsimp only; rw [← a.foot_row i]; exact (sub_self _).symm
  · apply Swing.zero.congr
    intro i _; dsimp only; rw [← a.foot_row i]; rfl
  intro j k q b c l e
  have s := a.sways.align b c l e
  apply Swing.first s.arc s.bound _ le_rfl
  rw [rower_zero] at e
  have f := (HolAt.const j).mul a.crown.holAt_u
  have g := (HolAt.const k).mul a.crown.holAt_v
  rw [rower_dif (f.add g), f.difZ_add g,
    (HolAt.const j).difZ_mul a.crown.holAt_u,
    (HolAt.const k).difZ_mul a.crown.holAt_v,
    difZ_const, difZ_const, u, v, zero_mul, zero_mul, zero_add, zero_add,
    mul_left_comm j, mul_left_comm k, ← mul_add]
  change Price (q + W) _
  zprice [e, h]

omit [ElemTheory] in
theorem price_dif {f : FieldK} (h : Fringe daylight.pad 0 f) :
    Price 0 (difZ f z w) :=
  (rower_price (a.glare h).self).mono (by change 0 ≤ 0 + W - W; price [])

end Slice

theorem price_U (c : z.Crown) : Price 0 z.U := by
  have b : Ride W stride (fun _ => z) := .const _
  have d : Price (0 - 0) (gradTS TS.I z) := (b.fringe fringe_I cozy_daylight rfl c).grad.front
  dsimp only [TS.U, ham]; zprice [d]

theorem slice_U (c : z.Crown) (f : z.foot = z) : Slice z z.U :=
  ⟨c, f, ⟨c.r_U, c.pr_U⟩, price_U c⟩

theorem Slice.tilt (a : Slice z w) (e : z.c ≤ 0.4) :
    ∃ b : K, Price 0 b ∧ Sway stride (rower z (w - b • z.U)) := by
  let t := z.u ^ 2 + z.v ^ 2
  have c := a.crown
  have u : Price 0 z.u := .sin _
  have l : Low 0 t := by
    have j : 0.5 ≤ t := by unfold t; karith [e, e * c.c_pos, c.circle]
    zprice +sign [j]
  let b := (z.v * difZ TS.u z w - z.u * difZ TS.v z w) / t
  let r := (z.u * difZ TS.u z w + z.v * difZ TS.v z w) / t
  obtain ⟨h, g⟩ : Price 0 b ∧ Price 0 r := by
    unfold b r; zprice [l, u, c.v_price, a.price_dif (f := TS.u) sky_daylight.u.fringe,
      a.price_dif (f := TS.v) sky_daylight.v.fringe]
  have s : Slice z (w - b • z.U) :=
    ⟨c, a.foot, ⟨by simp [a.tangent.1, c.r_U], by simp [a.tangent.2, c.pr_U]⟩,
      by zprice [a.price, h, price_U c]⟩
  have n : t ≠ 0 := by zprice [l]
  refine ⟨b, h, s.aligned g ?_ ?_⟩
  · rw [c.holAt_u.difZ_dir_sub, c.holAt_u.difZ_dir_smul, c.du_U, smul_eq_mul]
    unfold b r; field_simp; unfold t; karith
  · rw [c.holAt_v.difZ_dir_sub, c.holAt_v.difZ_dir_smul, c.dv_U, smul_eq_mul]
    unfold b r; field_simp; unfold t; karith

end

namespace Windlass
variable [Sound] [Silo.Warden.LowTheory]
  (a : Windlass D B J house) (h : z ∈ D)
include a h

theorem oar_hol : HolAt (oar B) z :=
  ((((a.keen_nilK true).hol a.toRegion (a.output.mem h)).at_disc mem_disc_self).holAt_difZ_const
    _).comp (a.output.hol h)

theorem fee (n : z.foot = z) :
    Price stepPrice (oar B z) ∧ Price stepPrice (dip B z) := by
  have g : Sway 0 (fun _ => z) := .const (a.crown _ h) (a.rad _ h) (a.normal _ h)
  exact ⟨(a.oar_swing (x := fun _ => z) h g (fun _ _ => n)).front,
    (a.dip_swing (x := fun _ => z) h g (fun _ _ => n)).front⟩

theorem tan_dent (n : z.foot = z) (e : z.c ≤ 0.4) (l : Low 0 (stroke house z))
    (g : Price 0 w) (t : w.Tangent) : Price stepPrice (difZ (dent B) z w) := by
  obtain ⟨b, bp, d⟩ := Slice.tilt ⟨a.crown _ h, n, t, g⟩ e
  have v := rower_price (a.dent_swing (by simpa using h) d)
  rw [(a.hol_dent h).difZ_dir_sub, (a.hol_dent h).difZ_dir_smul, smul_eq_mul] at v
  change Price (stepPrice + W - W) _ at v
  zprice [v, bp, l, (a.moves h n).1, (a.fee h n).1]

theorem slip_dif (n : z.foot = z) (g : Price 0 w) (t : w.Tangent) :
    Price (S + s 295) (difZ (oar B) z w - difZ (pathP B) z w) := by
  let b : Slice z w := ⟨a.crown _ h, n, t, g⟩
  have v := rower_price (a.slip_swing (by simpa using h) b.sways (fun i _ => b.foot_row i))
  rw [← (a.oar_hol h).difZ_sub (a.hol_P h)]
  exact v.mono (by change _ ≤ 2 * S + s 297 + 0 - W; price [])

section

omit a h [Sound] [Silo.Warden.LowTheory] [Aurora]

omit [ElemTheory] in
theorem orbit_dif {f : FieldK} (u : HolAt f z)
    (g : ∀ d : TS K, d.Drift → f (z + d) = f z) :
    difZ f z (house.orbit z) = nu * (stroke house z * difZ f z z.U) := by
  have e (d : TS K) (i : d.Drift) : difZ f z d = 0 := by
    rw [← difZ_const (f z) z d]; apply difZ_congr_line; filter_upwards with t using g _
      (drift_scale i t)
  have j : (Z : TS K).Drift := by
    refine ⟨rfl, rfl, ?_⟩; ext i; fin_cases i <;> rfl
  rw [Booth.orbit, u.difZ_dir_add, u.difZ_dir_add, u.difZ_dir_smul, u.difZ_dir_smul, e Z j,
    e tick ⟨rfl, rfl, rfl⟩, smul_zero, zero_add, add_zero,
    stroke, ← mul_assoc, mul_div_cancel₀ _ nu_pos.ne', smul_eq_mul]

theorem orbit_c (g : z.Crown) : difZ TS.c z (house.orbit z) = 0 := by
  rw [orbit_dif g.holAt_c (fun _ i => i.c_add z), c_U g, mul_zero, mul_zero]

theorem tangent_orbit (g : z.Crown) : (house.orbit z).Tangent := by
  simp [Tangent, Booth.orbit, tick, g.r_U, g.pr_U,
    show radial (Z : TS K) = 0 by rfl, show pr₁ (Z : TS K) = 0 by rfl]

theorem orbit_price (g : z.Crown) (r : Price 0 (stroke house z))
    (y : Price 0 (house.yawRate (z.1, z.c))) : Price 0 (house.orbit z) := by
  have c : Price 0 (Z : TS K) := (show Swing 0 0 (fun _ => (Z : TS K)) by unfold Z; swing []).front
  unfold stroke at r
  unfold Booth.orbit tick; zprice [c, r, y, nu_exact, price_U g]

end

theorem orbit_dent (n : z.foot = z) :
    difZ (dent B) z (house.orbit z) = nu * oar B z := by
  rw [orbit_dif (a.hol_dent h) (fun _ => a.still_dent h), (a.moves h n).1]

theorem orbit_oar (n : z.foot = z) (g : Price 0 (house.orbit z)) :
    Price (S + s 295) (difZ (oar B) z (house.orbit z)) := by
  have e := orbit_dif (house := house) (a.hol_P h)
    (fun d i => by unfold pathP; rw [a.still _ h d i, i.add_p, i.I_add])
  rw [(a.moves h n).2] at e
  zprice [e, a.slip_dif h n g (tangent_orbit (a.crown _ h)), nu_exact, (a.fee h n).2]

end Windlass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
