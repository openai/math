module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane

/-!
# Shifted angular division

Solve the angular equation for one harmonic of the oscillator
expansion. Conjugate, subtracting an obstruction in the resonant
case, and take a primitive. Nonresonant denominators are controlled
by the short-modulus small divisor bound. We verify angular thread
properties, in particular the twist across all integer translates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped DPrice

open ZoomCalc Det
open scoped Matrix ComplexConjugate

open Set

variable [Zoom]

abbrev turn : K := 2 * K.pi

def prim (u : K → KC) (t : K) : KC := integralZ (boxZ 0 t) u

def integrate (p : Plane) (δ : K) (u : K → KC) (t : K) : KC :=
  prim u t +
    if δ = 0 then -average p (prim u)
    else prim u turn / (KC.wave δ - 1)

theorem average_add (p : Plane) (u v : K → KC) :
    average p (fun t => u t + v t) = average p u + average p v := by
  unfold average
  simp only [mul_add]
  rw [mean_add]

theorem average_const_mul (p : Plane) (a : KC) (u : K → KC) :
    average p (fun t => a * u t) = a * average p u := by
  unfold average; rw [← mean_const_mul]
  exact congrArg mean (funext fun _ => mul_left_comm ..)

theorem prim_add (u v : K → KC) :
    prim (fun t => u t + v t) = fun t => prim u t + prim v t :=
  funext fun _ => integralZ_add ..

theorem prim_const_mul (a : KC) (u : K → KC) :
    prim (fun t => a * u t) = fun t => a * prim u t :=
  funext fun _ => int_mul ..

theorem integrate_add (p : Plane) (δ : K) (u v : K → KC) (t : K) :
    integrate p δ (fun t => u t + v t) t =
      integrate p δ u t + integrate p δ v t := by
  unfold integrate
  simp only [prim_add, average_add]
  split <;> ring

theorem integrate_const_mul (p : Plane) (δ : K) (a : KC) (u : K → KC) (t : K) :
    integrate p δ (fun t => a * u t) t = a * integrate p δ u t := by
  unfold integrate
  simp only [prim_const_mul, average_const_mul]
  split <;> ring

theorem turn_pos : 0 < turn := Plane.two_kpi_pos

theorem price_turn : Price 0 turn := by unfold turn; dprice []

section
variable [IntegrationTheory] {u : K → KC}

/-- Extend across all turns, by liftability. -/
theorem twist_all (hu : Lifts u) {δ : K}
    (step : ∀ t, u (t + turn) = KC.wave δ * u t) (t j : K) (hj : IntK j) :
    u (t + turn * j) = KC.wave (δ * j) * u t := by
  let v := fun x => KC.wave (-(δ * x)) * u (t + turn * x)
  have lv : Lifts v :=
    .mul (.wave (.neg (.mul (.const _) .id)))
      ((LiftsOn.add (.const _) (.mul (.const _) .id)).post hu)
  have e : (fun x => v (x + 1) - v x) = fun _ => 0 := by
    funext x
    unfold v
    rw [mul_add, mul_one, neg_add, KC.wave_add, mul_add, mul_one, ← add_assoc, step,
      mul_assoc, ← mul_assoc (KC.wave (-δ)), ← KC.wave_add, neg_add_cancel, KC.wave_zero,
      one_mul, sub_self]
  have h {a b : K} (ha : IntK a) (hb : IntK b) (le : a ≤ b) : v b = v a := by
    have s := gridBoxZ_telescope ha hb le (lv.mono (subset_univ _))
    rw [e, integralZ_zero] at s
    exact sub_eq_zero.mp s.symm
  have t0 : v j = v 0 := (le_total 0 j).elim (h .zero hj) (fun le => (h hj .zero le).symm)
  simp only [v, mul_zero, neg_zero, add_zero, KC.wave_zero, one_mul] at t0
  rw [← t0, ← mul_assoc, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_mul]

omit [IntegrationTheory] in
theorem price_global {δ : K} {p : ℝ}
    (tw : ∀ t j, IntK j → u (t + turn * j) = KC.wave (δ * j) * u t)
    (h : ∀ t, Price 0 t → Price p (u t)) :
    Price p u := by
  intro t
  obtain ⟨j, hj, hj₁, hj₂⟩ := IntK.exists_floor (t / turn)
  rw [le_div_iff₀ turn_pos, mul_comm] at hj₁
  rw [div_lt_iff₀ turn_pos, mul_comm, mul_add, mul_one] at hj₂
  have b := h _ (price_turn.of_le (sub_nonneg.mpr hj₁)
    (sub_le_iff_le_add'.mpr hj₂.le))
  simpa [← tw _ j hj] using (Price.wave (δ * j)).mul b

-- The argument of PlaneAnalysis, with complex values.

theorem uniform_prim {w : ℝ} (h : UniformZ w u) : UniformZ w (prim u) := by
  have lft := h.lifts
  refine ⟨liftsOn_boxZ (.const _) .id (LiftsOn.id.snd.post lft), ?_⟩
  intro s y arc inside
  have localArc : Arc (fun t => integralZ (boxZ s (y t)) u) := by
    refine arc_boxZ (.const s) arc (fun _ _ => lft.mono (subset_univ _)) ?_
    intro x hx
    rw [unitZ_set_k] at hx
    change Arc (fun t => u (s + (y t - s) * x))
    have px : Price 0 x := Price.one.of_le hx.1 hx.2
    refine h.hol s (Arc.add (.const _) ((arc.sub (.const _)).mul (.const _))) ?_
    intro t ht
    rw [mem_disc, add_sub_cancel_left]
    simpa only [add_zero] using (mem_disc.mp (inside ht)).mul_price px
  exact ((Arc.const (prim u s)).add localArc).congr
    (fun _ _ => boxZ_add_k (lft.mono (subset_univ _)))

theorem prim_turn (h : Lifts u) : prim u turn = turn * mean u := by
  unfold prim
  have c (x : K) : Cart.boxMap 0 turn x = turn * x := by
    change 0 + (turn - 0) * x = _
    simp
  rw [boxZ_eq_unitZ (h.mono (subset_univ _)), Cart.content_k, sub_zero]
  simp only [c, KC.smul_def]
  rfl

theorem prim_step (h : Lifts u) {δ : K}
    (step : ∀ t, u (t + turn) = KC.wave δ * u t) (t : K) :
    prim u (t + turn) = prim u turn + KC.wave δ * prim u t := by
  have e := boxZ_translate (a := 0) (b := t) (t := turn) (h.mono (subset_univ _))
  rw [funext step, zero_add, int_mul] at e
  unfold prim
  rw [e, boxZ_add_k (h.mono (subset_univ _))]

theorem integrate_step (p : Plane) (h : Lifts u) {δ : K}
    (step : ∀ t, u (t + turn) = KC.wave δ * u t)
    (hz : δ = 0 → mean u = 0) (hn : δ ≠ 0 → KC.wave δ - 1 ≠0) (t : K) :
    integrate p δ u (t + turn) = KC.wave δ * integrate p δ u t := by
  unfold integrate
  rw [prim_step h step]
  split
  next h' => rw [prim_turn h, hz h', mul_zero, zero_add, h', KC.wave_zero, one_mul, one_mul]
  next h' =>
    linear_combination - (mul_div_cancel₀ (prim u turn) (hn h'))

theorem integrate_dif (p : Plane) (δ : K) (h : Lifts u) (t : K) :
    HasDifZ (integrate p δ u) t 1 (u t) := by
  have d : HasDifZ (prim u) t 1 (u t) :=
    hasDifZ_primitive h (subset_univ _) .univ
  exact dv (d.add (.const _)) (add_zero _)

variable [GenericTheory]

theorem price_prim {b : ℝ} (h : Lifts u) (p : Price b u) {t : K} (pt : Price 0 t) :
    Price b (prim u t) := by
  rw [← zero_add b]
  exact price_integralZ_finite
    (by rw [boxZ_mass, Cart.content_k, sub_zero]; exact pt)
    (h.mono (subset_univ _)) (fun x _ => p x)

end

variable [Request] [Design] [Forecast] {g : Setup}

section
variable [IntegrationTheory] [PlaneTheory] [ArcTheory] {u : K → KC}

theorem price_average [GenericTheory] (g : Setup) {b : ℝ}
    (h : Reg u) (p : ∀ t, Price 0 t → Price b (u t)) :
    Price b (average g.p u) := by
  rw [← zero_add b]
  have l := g.seedClock.thread.reg.fun_mul h
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((l.pre_linear (LinearMap.mulLeft K turn)).lifts.mono (subset_univ _)) ?_
  intro x hx
  rw [unitZ_set_k] at hx
  have px : Price 0 x := Price.one.of_le hx.1 hx.2
  have t := p (turn * x) (by simpa using price_turn.mul px)
  simpa using (g.seedClock.price (turn * x)).ofK.mul t

theorem Setup.mean_clock (g : Setup) :
    mean (fun t => (g.p.clockRate t : KC)) = 1 := by
  have z : (turn : KC) ≠ 0 := by simpa using turn_pos.ne'
  apply mul_left_cancel₀ z
  have e : integralZ (boxZ 0 turn) g.p.clockRate = turn := by
    have a := g.calculus.θ_uniform
    rw [integralZ_eq_sub (a.lifts.mono (subset_univ _))
      (g.seedClock.unif.lifts.mono (subset_univ _))]
    · have h := g.calculus.θ_quasi 0 1 .one
      rw [one_mul, zero_add] at h
      rw [h, add_sub_cancel_left]
    · intro x _
      exact dv ((a.holAt x).hasDifZ 1)
        (by rw [g.calculus.θ_dif, div_div, mul_comm, Plane.clockRate])
  rw [← prim_turn g.seedClock.thread.reg.lifts, mul_one, prim, int_ofK, e]

theorem Setup.average_const (g : Setup) (c : KC) :
    average g.p (fun _ => c) = c := by
  conv => lhs; unfold average; arg 1; ext t; rw [mul_comm]
  rw [mean_const_mul, g.mean_clock, mul_one]

theorem integrate_average (g : Setup) (u : K → KC) :
    average g.p (integrate g.p 0 u) = 0 := by
  unfold integrate
  rw [ite_eq_left rfl, average_add, g.average_const, add_neg_cancel]

theorem Thread.integrate [GenericTheory] {δ : K} {d : ℕ}
    (hu : Thread g δ d u) (hz : δ = 0 → mean u = 0)
    (hn : δ ≠ 0 → Low g.w (KC.wave δ - 1)) :
    Thread g δ (d + 1) (integrate g.p δ u) := by
  have l := hu.reg.lifts
  have r : Reg (prim u) := by
    obtain ⟨_, h⟩ := hu.reg
    exact .of_uniform (uniform_prim h)
  have a : Reg (Ladder.integrate g.p δ u) := r.add (.const _)
  have step (t) : u (t + turn) = KC.wave δ * u t := by simpa using hu.twist t 1 .one
  have tw := twist_all a.lifts (integrate_step g.p l step hz (fun e => (hn e).ne_zero))
  refine ⟨a, tw, fun h => (uniform_prim (hu.unif h)).add' (.const _), fun h => price_global tw ?_⟩
  have p (t) (pt : Price 0 t) := price_prim l (hu.price h) pt
  have slack : g.fee (d + 1) ≤ g.fee d := g.fee_anti (Nat.le_succ d)
  intro t ht
  refine ((p t ht).mono slack).add ?_
  split
  · exact (price_average g r p).neg.mono slack
  next e =>
    rw [g.fee_add, g.fee_one, div_eq_mul_inv]
    exact (p turn price_turn).mul (hn e).inv

end

/-! ## Shift and small divisor -/

def Admissible (g : Setup) (ℓ : K) : Prop :=
  ∃ k, OkTag g.s k ∧ ℓ = g.s.τ * (k * g.s.fast)

theorem Admissible.zero : Admissible g 0 :=
  ⟨0, ⟨.zero, .zero⟩, by simp⟩

theorem tag_twist (s : Stage) (k : K) : (tag s k).ell = s.τ * (k * s.fast) := by
  change s.τ * _ + _ * 0 = _
  rw [mul_zero, add_zero]

theorem Admissible.tag {k : K} (hk : OkTag g.s k) : Admissible g (tag g.s k).ell :=
  ⟨k, hk, tag_twist ..⟩

def phase (p : Plane) (j : K) (m : ℤ) (t : K) : K :=
  m * p.ψ t + j * p.S t

def spinWave (p : Plane) (j : K) (m : ℤ) (t : K) : KC :=
  KC.phase (phase p j m t)

def phaseTwist (p : Plane) (j : K) (m : ℤ) : K :=
  m * p.Φ - j * p.Ω

def delta (p : Plane) (ℓ j : K) (m : ℤ) := ℓ - phaseTwist p j m

theorem Setup.low_wave (g : Setup) {k j : K} (hk : OkTag g.s k)
    (hj : IntK j) (pj : Price 0 j) {m : ℤ}
    (h : ¬(k = 0 ∧ j = 0 ∧ m = 0)) :
    Low g.w (KC.wave (delta g.p (g.s.τ * (k * g.s.fast)) j m) - 1) := by
  obtain ⟨z, hz, e⟩ := IntK.exists_nearest (delta g.p (g.s.τ * (k * g.s.fast)) j m)
  rw [← KC.wave_sub_int _ hz]
  refine Low.wave_sub_one ?_ e
  have ne : k ≠ 0 ∨ j ≠ 0 ∨ -(m : K) ≠ 0 ∨ -z ≠ 0 := by
    by_contra! e
    exact h ⟨e.1, e.2.1, by simpa using e.2.2.1⟩
  have gap := g.valid.smallDivisor_short hk.1 hj (IntK.intCast m).neg hz.neg
    (by dprice g.s.weight_pos [hk.2]) (by dprice g.s.weight_pos [pj])
    (.neg (.intCast _)) ne
  unfold delta phaseTwist
  rw [neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at gap
  rw [sub_sub_eq_add_sub]
  exact gap.mono (by eprice [g.s.weight_pos])

theorem Admissible.low_wave {ℓ j : K} (a : Admissible g ℓ)
    (hj : IntK j) (pj : Price 0 j) {m : ℤ}
    (h : ¬(ℓ = 0 ∧ j = 0 ∧ m = 0)) :
    Low g.w (KC.wave (delta g.p ℓ j m) - 1) := by
  obtain ⟨k, hk, rfl⟩ := a
  refine g.low_wave hk hj pj ?_
  rintro ⟨rfl, rfl, rfl⟩
  exact h ⟨by simp, rfl, rfl⟩

theorem Admissible.resonance {ℓ j : K} (a : Admissible g ℓ)
    (hj : IntK j) (pj : Price 0 j) {m : ℤ} :
    delta g.p ℓ j m = 0 ↔ ℓ = 0 ∧ j = 0 ∧ m = 0 := by
  constructor
  · intro e
    by_contra h
    exact (a.low_wave hj pj h).ne_zero (by simp [e])
  · rintro ⟨rfl, rfl, rfl⟩
    simp [delta, phaseTwist]

theorem Setup.tag_zero_iff (g : Setup) {k : K} (hk : OkTag g.s k) :
    (tag g.s k).ell = 0 ↔ k = 0 := by
  rw [tag_twist]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  by_contra e
  exact (g.low_wave hk .zero .zero (m := 0) (fun hh => e hh.1)).ne_zero
    (by simp [delta, phaseTwist, h])

section

theorem Thread.star {ℓ : K} {d : ℕ} {u} (hu : Thread g ℓ d u) :
    Thread g (-ℓ) d (fun t => conj (u t)) where
  reg := hu.reg.conjKC
  unif h := (hu.unif h).conjKC
  price h t := (hu.price h t).conj
  twist t j hj := by rw [hu.twist t j hj, map_mul, KC.conj_wave, neg_mul]

variable [PlaneTheory] [ArcTheory]

theorem Setup.d_phase (g : Setup) (j : K) (m : ℤ) (t : K) :
    HasDifZ (phase g.p j m) t 1 (frequency g.p j m t) := by
  have d := ((HasDifZ.const (m : K)).mul ((g.calculus.ψ_uniform.holAt t).hasDifZ 1)).add
    ((HasDifZ.const j).mul ((g.calculus.S_uniform.holAt t).hasDifZ 1))
  rw [zero_mul, zero_add, zero_mul, zero_add, g.calculus.ψ_dif, g.calculus.S_dif] at d
  exact d

variable [ElemTheory] [IntegrationTheory]

theorem Setup.spinWave (g : Setup) {j : K} (pj : Price 0 j) (m : ℤ) :
    Thread g (phaseTwist g.p j m) 0 (spinWave g.p j m) := by
  have u : UniformZ g.w (phase g.p j m) :=
    .add' (.mul' (.const _) (g.calculus.ψ_uniform.mono' g.wide))
      (.mul' (.const _) (g.calculus.S_uniform.mono' g.wide))
  have v := UniformZ.phase.comp u (by
    intro t s hs
    obtain ⟨x, _, e⟩ := Plane.mean_value u.lifts (g.d_phase j m) t s
    have p : Price 0 (frequency g.p j m x) := by
      unfold frequency spinShift
      simpa using ((Price.intCast (A := K) m).mul (g.seedRate.price x)).add
        (pj.mul (g.seedBA.price x))
    rw [mem_disc, e, mul_comm]
    simpa using ((mem_disc.mp hs).mono g.w_nonneg).mul_price p)
  refine ⟨.of_uniform v, ?_, fun _ => v, ?_⟩
  · intro t k hk
    unfold Ladder.spinWave phase
    rw [mul_comm _ k, g.calculus.ψ_quasi _ _ hk, g.calculus.S_quasi _ _ hk,
      KC.wave, ← KC.phase_add]
    congr 1
    unfold phaseTwist; ring
  · intro _ t
    rw [g.fee_zero]
    exact .phase _

end

/-! ## The angular solve -/

/-- The obstruction vanishes except in resonance. -/
def residue (p : Plane) (ℓ j : K) (m : ℤ) (u : K → KC) : KC :=
  if ℓ = 0 ∧ j = 0 ∧ m = 0 then average p u else 0

def forcing (p : Plane) (ℓ j : K) (m : ℤ) (u : K → KC) (t : K) : KC :=
  (-KC.I / 2) * conj (spinWave p j m t) *
    (p.clockRate t * (u t - residue p ℓ j m u))

def divide (p : Plane) (ℓ j : K) (m : ℤ) (u : K → KC) (t : K) : KC :=
  integrate p (delta p ℓ j m) (forcing p ℓ j m u) t * spinWave p j m t

section
omit [Request] [Design] [Forecast]
variable (p : Plane) (ℓ j : K) (m : ℤ)

theorem divide_add (u v : K → KC) (t : K) :
    divide p ℓ j m (fun t => u t + v t) t =
      divide p ℓ j m u t + divide p ℓ j m v t := by
  have e : forcing p ℓ j m (fun t => u t + v t) =
      fun t => forcing p ℓ j m u t + forcing p ℓ j m v t := by
    funext t
    unfold forcing residue
    rw [average_add]
    split <;> ring
  unfold divide
  rw [e, integrate_add, add_mul]

theorem divide_const_mul (a : KC) (u : K → KC) (t : K) :
    divide p ℓ j m (fun t => a * u t) t = a * divide p ℓ j m u t := by
  have e : forcing p ℓ j m (fun t => a * u t) =
      fun t => a * forcing p ℓ j m u t := by
    funext t
    unfold forcing residue
    rw [average_const_mul]
    split <;> ring
  unfold divide
  rw [e, integrate_const_mul, mul_assoc]

theorem spinWave_zero (t : K) : spinWave p 0 0 t = 1 := by simp [spinWave, phase]

theorem spinWave_unit (t : K) :
    conj (spinWave p j m t) * spinWave p j m t = 1 := by
  rw [spinWave, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

end

variable [PlaneTheory] [IntegrationTheory] [ArcTheory]

theorem Setup.average_divide (g : Setup) (u : K → KC) :
    average g.p (divide g.p 0 0 0 u) = 0 := by
  rw [show divide g.p 0 0 0 u = integrate g.p 0 (forcing g.p 0 0 0 u) by
    funext t; simp [divide, delta, phaseTwist, spinWave_zero]]
  exact integrate_average ..

theorem Setup.forcing_mean (g : Setup) (u : K → KC) :
    mean (forcing g.p 0 0 0 u) = 0 := by
  rw [show forcing g.p 0 0 0 u =
      fun t => (-KC.I / 2) * (g.p.clockRate t * (u t + (-average g.p u))) by
    funext t; simp [forcing, residue, spinWave_zero, sub_eq_add_neg],
    mean_const_mul]
  change _ * average g.p (fun t => u t + _) = _
  rw [average_add, g.average_const, add_neg_cancel, mul_zero]

variable [GenericTheory] {ℓ j : K} {d : ℕ} {u : K → KC}

namespace Thread

theorem residue (hu : Thread g ℓ d u) (j : K) (m : ℤ) :
    Thread g ℓ d (fun _ => residue g.p ℓ j m u) := by
  unfold Ladder.residue
  split
  next h =>
    obtain ⟨rfl, -⟩ := h
    refine ⟨.const _, by simp, fun _ => .const _, fun ht _ =>
      price_average g hu.reg (fun t _ => hu.price ht t)⟩
  · exact .zero

variable [ElemTheory]

theorem forcing (hu : Thread g ℓ d u) (pj : Price 0 j) (m : ℤ) :
    Thread g (delta g.p ℓ j m) d (forcing g.p ℓ j m u) := by
  rw [delta, sub_eq_add_neg]
  have p : Price 0 (-KC.I / 2) := by dprice []
  refine ((((hu.sub (hu.residue j m)).mul0 g.seedClock.thread).mul0 (.const₀ p)).mul
    (g.spinWave pj m).star).cong fun t => ?_
  unfold Ladder.forcing
  ring

theorem divide (hu : Thread g ℓ d u) (a : Admissible g ℓ)
    (hj : IntK j) (pj : Price 0 j) (m : ℤ) :
    Thread g ℓ (d + 1) (divide g.p ℓ j m u) := by
  have i := (hu.forcing pj m).integrate (fun e => by
      obtain ⟨rfl, rfl, rfl⟩ := (a.resonance hj pj).mp e
      exact g.forcing_mean u)
    (fun e => a.low_wave hj pj (mt (a.resonance hj pj).mpr e))
  have j := i.mul (g.spinWave pj m)
  rw [delta, sub_add_cancel] at j
  exact j

theorem divide_eqn (hu : Thread g ℓ d u) (pj : Price 0 j) (m : ℤ) (t : K) :
    Ladder.tick g.p j m (Ladder.divide g.p ℓ j m u) t +
        g.p.clockRate t * u t =
      g.p.clockRate t * Ladder.residue g.p ℓ j m u := by
  have i := integrate_dif g.p (delta g.p ℓ j m) (hu.forcing pj m).reg.lifts t
  let w := spinWave g.p j m t
  have e : HasDifZ (spinWave g.p j m) t 1 (w * KC.I * frequency g.p j m t) :=
    (g.d_phase j m t).phase
  have h : Ladder.forcing g.p ℓ j m u t * spinWave g.p j m t =
      (-KC.I / 2) * (g.p.clockRate t * (u t - Ladder.residue g.p ℓ j m u)) := by
    rw [Ladder.forcing, mul_right_comm, mul_assoc _ (conj _), spinWave_unit, mul_one]
  unfold Ladder.tick Ladder.divide
  rw [(i.mul e).difZ, h]
  unfold w
  linear_combination ((g.p.clockRate t : KC) * (u t - Ladder.residue g.p ℓ j m u) -
    2 * Ladder.integrate g.p (delta g.p ℓ j m) (Ladder.forcing g.p ℓ j m u) t *
      spinWave g.p j m t * frequency g.p j m t) * KC.I_sq

end Thread

end

/-! ## The intrinsic classical response

The obstruction constant need not be specified intrinsically
for our purposes. But the solution symbol should be the same
regardless of the packet representation, in particular when we
compare across quantum sign parameters. Use the rotation harmonics
to give a common formula.
-/

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

/-- Around the circle of a phase point; also setting the angle. -/
def rotate (p : Plane) (z : PathPoint) (t s : K) : PathPoint :=
  let w := KC.wave s * color p 1 z
  ((w.re + z.y * p.d t, t), z.y, w.im)

section
variable (p : Plane)

theorem color_rotate_one (z : PathPoint) (t s : K) :
    color p 1 (rotate p z t s) = KC.wave s * color p 1 z := by
  let w := KC.wave s * color p 1 z
  change (↑(w.re + z.y * p.d t - z.y * p.d t) : KC) + KC.I * (↑(1 : ℤ)) * w.im = w
  rw [add_sub_cancel_right, Int.cast_one, mul_one, mul_comm, KC.re_add_im]

theorem color_neg (a : ℤ) (z : PathPoint) :
    color p (-a) z = conj (color p a z) := by
  simp [color]

theorem color_rotate {a : ℤ} (ha : Step a) (z : PathPoint) (t s : K) :
    color p a (rotate p z t s) = KC.wave (a * s) * color p a z := by
  rcases ha with rfl|rfl
  · simpa using color_rotate_one p z t s
  · rw [color_neg, color_rotate_one, map_mul, KC.conj_wave, color_neg,
      Int.cast_neg, Int.cast_one, neg_one_mul]

theorem radius2_eq (z : PathPoint) : radius2 p z = (color p 1 z).normSq := by
  simp [radius2, color, KC.normSq_apply]

theorem face_rotate (z : PathPoint) (t s : K) :
    face p (rotate p z t s) = face p z := by
  unfold face
  rw [radius2_eq, color_rotate_one, KC.normSq_mul, KC.normSq_wave, one_mul, ← radius2_eq]
  rfl

theorem harmonic_rotate (m : ℤ) (z : PathPoint) (t s : K) :
    harmonic p m (rotate p z t s) = KC.wave (m * s) * harmonic p m z := by
  induction m using outward_induction with
  | zero => simp [harmonic_zero]
  | step m a ha he ih =>
    rw [harmonic_out p ha he, harmonic_out p ha he,
        color_rotate _ ha, ih, Int.cast_add, add_mul, KC.wave_add]; ring

private theorem wave_int [IntegrationTheory] (k : K) (hk : IntK k) :
    (∫ᶻ s, KC.wave (k * s) ∂unitZ) = if k = 0 then 1 else 0 := by
  split
  next h => simp [h, integralZ_const, unitZ_mass]
  next h =>
    have pe : PeriodicZ (fun s => KC.wave (k * s)) :=
      fun s j hj => by beta_reduce; rw [mul_add, KC.wave_add_int _ (hk.mul (show IntK j from hj ()))]
    have e := unitZ_translate ((1 / 2) / k) pe (.wave (.mul (.const k) .id))
    simp only [add_comm _ ((1 / 2) / k), mul_add, mul_div_cancel₀ _ h, KC.wave_add, int_mul] at e
    have w : KC.wave (1 / 2) - 1 ≠0 := by
      intro hz
      have z := KC.wave_lower (a := 1 / 2) (by norm_num)
      rw [hz, KC.abs_zero] at z
      norm_num at z
    apply (mul_eq_zero.mp _).resolve_left w
    rw [sub_mul, e, one_mul, sub_self]

/-- Rotational harmonic projection. -/
def projection (m : ℤ) (F : PathPoint → KC) (z : PathPoint) (t : K) : KC :=
  ∫ᶻ s, KC.wave (-m * s) * F (rotate p z t s) ∂unitZ

theorem projection_add (m : ℤ) (F G : PathPoint → KC) (z : PathPoint) :
    projection p m (fun z => F z + G z) z =
      fun t => projection p m F z t + projection p m G z t := by
  funext t; unfold projection; simp only [mul_add, integralZ_add]

theorem projection_atom [IntegrationTheory]
    (c : Knobs → KC) (u : K → KC) (m n : ℤ) (z : PathPoint) :
    projection p m (fun z => c (face p z) * u z.t * harmonic p n z) z =
      fun t => (if n = m then c (face p z) * harmonic p n z else 0) * u t := by
  funext t
  unfold projection
  simp only [face_rotate, harmonic_rotate]
  have e (s : K) :
      KC.wave (-m * s) * (c (face p z) * u (rotate p z t s).t * (KC.wave (n * s) * harmonic p n z)) =
      (c (face p z) * harmonic p n z * u t) * KC.wave (((n : K) - m) * s) := by
    rw [sub_eq_add_neg, add_mul, KC.wave_add, show (rotate p z t s).t = t from rfl]
    ring
  simp only [e, int_mul]
  rw [wave_int _ (.sub (.intCast _) (.intCast _))]
  simp only [sub_eq_zero, Int.cast_inj]
  split <;> simp

/-- Response on symbols having harmonics bounded by D. -/
def response (ℓ j : K) (D : ℕ) (F : PathPoint → KC) (z : PathPoint) : KC :=
  ∑ m ∈ Finset.Icc (-(D : ℤ)) D, divide p ℓ j m (projection p m F z) z.t

variable (ℓ j : K) (D : ℕ)

theorem response_add (F G : PathPoint → KC) :
    response p ℓ j D (fun z => F z + G z) =
      fun z => response p ℓ j D F z + response p ℓ j D G z := by
  funext z
  simp only [response, projection_add, divide_add, Finset.sum_add_distrib]

theorem response_zero :
    response p ℓ j D (fun _ => 0) = fun _ => 0 := by
  funext z
  have e := congrFun (response_add p ℓ j D (fun _ => 0) (fun _ => 0)) z
  simp only [add_zero] at e
  exact (add_eq_left.mp e.symm)

theorem response_atom [IntegrationTheory] (c : Knobs → KC) (u : K → KC)
    {m : ℤ} (h : m.natAbs ≤ D) :
    response p ℓ j D (fun z => c (face p z) * u z.t * harmonic p m z) =
      fun z => c (face p z) * divide p ℓ j m u z.t * harmonic p m z := by
  funext z
  simp only [response, projection_atom, divide_const_mul]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr (by omega)), ite_eq_left rfl, mul_right_comm]
  intro n _ hn; rw [ite_eq_right (Ne.symm hn), zero_mul]

end

/-! ## Joint scalar solve -/

def transport (p : Plane) (j : K) (V : PathPoint → KC) (z : PathPoint) : KC :=
  -2 * KC.I * ride p V z - 2 * spinShift p j z.t * V z

variable [Request] [Design] [Forecast] {g : Setup}

/-- Joint equation at a target spin τ, with a secular coefficient
only in the diagonal channel. -/
structure Answer (g : Setup) (ℓ τ : K) (d : ℕ) (f : Family g)
    (F : PathPoint → KC) (v : Family g) (V : PathPoint → KC)
    (b : Knobs → KC) : Prop where
  packet : Packet g ℓ (d + 1) v V
  sec : Coin g (2 * d) b
  off (h : ¬(ℓ = 0 ∧ τ = g.σ)) : b = fun _ => 0
  osc (r : Row g) (X : K4) :
    r.tock τ (v r) X + g.p.clockRate (X 3) * f r X =
      g.p.clockRate (X 3) * (b r.desk * g.p.basis r.note X)
  meter (e : ℓ = 0) (e' : τ = g.σ) (r : Row g) : g.p.coeff r.note (v r) = 0
  ray (z : PathPoint) :
    transport g.p (τ - g.σ) V z + g.p.clockRate z.t * F z =
      g.p.clockRate z.t * b (face g.p z)

variable {ℓ τ : K} {d : ℕ} {f : Family g} {F : PathPoint → KC}

namespace Answer

variable [PlaneTheory]

variable {v V b} [LightTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem equation (h : Answer g ℓ τ d f F v V b) (r : Row g) (X : K4) :
    g.p.osc (r.label ℓ) τ (fun X => r.q * v r X) X + (r.q : KC) ^ 2 * f r X =
      (r.q : KC) ^ 2 * b r.desk * g.p.basis r.note X := by
  have hz : (g.p.clockRate (X 3) : KC) ≠0 := by simpa using (g.exactClock _).ne_zero
  apply mul_left_cancel₀ hz
  rw [mul_add, ← r.tock_eq, r.tock_const_mul _ (h.packet.profile r).reg]
  linear_combination (r.q : KC) ^ 2 * h.osc r X

theorem add (h : Answer g ℓ τ d f F v V b)
    {f' F' v' V' b'} (h' : Answer g ℓ τ d f' F' v' V' b') :
    Answer g ℓ τ d (fun r X => f r X + f' r X) (fun z => F z + F' z)
      (fun r X => v r X + v' r X) (fun z => V z + V' z) (fun p => b p + b' p) where
  packet := h.packet.add h'.packet
  sec := h.sec.add h'.sec
  off e := by rw [h.off e, h'.off e]; simp
  osc r X := by
    rw [r.tock_add _ (h.packet.profile r).reg (h'.packet.profile r).reg]
    linear_combination h.osc r X + h'.osc r X
  meter e e' r := by
    rw [← add_zero (0 : KC)]
    conv => rhs; lhs; rw [← h.meter e e' r]
    conv => rhs; rhs; rw [← h'.meter e e' r]
    simp only [Plane.coeff, mul_add, smul_add, pave_add]
  ray z := by
    have a := h.ray z
    have a' := h'.ray z
    unfold transport ride at a a' ⊢
    rw [(h.packet.symbol.reg.holAt z).difZ_add (h'.packet.symbol.reg.holAt z)]
    linear_combination a + a'

end Answer

variable [PlaneTheory] [ArcTheory]

theorem transport_atom (g : Setup) (j : K) {c} (hc : Coin g d c)
    {u : K → KC} (hu : Reg u) (m : ℤ) (z : PathPoint) :
    transport g.p j (fun z => c (face g.p z) * u z.t * harmonic g.p m z) z =
      c (face g.p z) * tick g.p j m u z.t * harmonic g.p m z := by
  rw [transport, g.ride_atom z hc hu]
  unfold tick frequency
  push_cast
  linear_combination 2 * c (face g.p z) * (m : KC) * rate g.p z.t *
    u z.t * harmonic g.p m z * KC.I_sq

variable [LightTheory] [TransferTheory] [FilterTheory] [ElemTheory]
         [IntegrationTheory] [GenericTheory]

theorem Answer.atom (a : Admissible g ℓ) (hτ : UnitSign τ)
    {c u} (hc : Coin g d c) (hu : Thread g ℓ d u) {m : ℤ} (hm : m.natAbs ≤ d) :
    let w := divide g.p ℓ (τ - g.σ) m u
    Answer g ℓ τ d (fun r X => c r.desk * u (X 3) * r.wavelet m X)
      (fun z => c (face g.p z) * u z.t * harmonic g.p m z)
      (fun r X => c r.desk * w (X 3) * r.wavelet m X)
      (fun z => c (face g.p z) * w z.t * harmonic g.p m z)
      (fun p => c p * residue g.p ℓ (τ - g.σ) m u) := by
  intro w
  have pj := hτ.price.sub g.spin.price
  have wd := hu.divide a (hτ.int.sub g.spin.int) pj m
  let b := residue g.p ℓ (τ - g.σ) m u
  have eqn (t) : tick g.p (τ - g.σ) m w t =
      g.p.clockRate t * b - g.p.clockRate t * u t :=
    eq_sub_of_add_eq (hu.divide_eqn pj m t)
  have van (hm : m ≠0) : b = 0 := by simp [b, residue, hm]
  constructor
  · exact .atom (hc.mono (by omega)) wd (hm.trans (by omega))
  · rw [two_mul]
    exact hc.mul (.const fun h => (hu.residue (τ - g.σ) m).price h 0)
  · intro h
    unfold residue
    rw [ite_eq_right (fun e => h ⟨e.1, sub_eq_zero.mp e.2.1⟩)]
    simp
  · intro r X
    change _ = _ * (c r.desk * b * _)
    rw [r.tock_atom _ _ wd.reg, eqn]
    by_cases e : m = 0
    · rw [e, r.wavelet_zero]; ring
    · rw [van e]; ring
  · intro h h' r
    rw [r.basis_coeff (fun t => c r.desk * w t)]
    split
    next e =>
      unfold w
      rw [average_const_mul, h, h', sub_self, e, g.average_divide, mul_zero]
    next => rfl
  · intro z
    change _ = _ * (c _ * b)
    rw [transport_atom g _ hc wd.reg, eqn]
    by_cases e : m = 0
    · rw [e, harmonic_zero]; ring
    · rw [van e]; ring

theorem Packet.solve (hf : Packet g ℓ d f F) (a : Admissible g ℓ) (hτ : UnitSign τ)
    {D : ℕ} (hD : d ≤ D) :
    ∃ v b, Answer g ℓ τ d f F v (response g.p ℓ (τ - g.σ) D F) b := by
  induction hf with
  | atom hc hu hm =>
    rw [response_atom _ _ _ _ _ _ (hm.trans hD)]
    exact ⟨_, _, Answer.atom a hτ hc hu hm⟩
  | add _ _ ih ih' =>
    obtain ⟨_, _, h⟩ := ih
    obtain ⟨_, _, h'⟩ := ih'
    rw [response_add]
    exact ⟨_, _, h.add h'⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
