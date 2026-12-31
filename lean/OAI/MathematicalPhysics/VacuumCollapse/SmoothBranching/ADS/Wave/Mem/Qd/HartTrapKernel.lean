module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapTrapArcs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Force kernel estimates

Regularized-log proof by polar integration, Cauchy-Schwarz and weak duality.
Used for the single-angle point approximation and the trap field bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open scoped ZoomCalc.KGrow ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]

open Wt
variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}

/-! ### Moduli -/

variable {a b c d : K}

/-- Tangent at a. -/
theorem tangent (ha : 0 < a) (hb : 0 < b) :
    K.log b - K.log a ≤ (b - a) / a := by
  rw [sub_div, div_self ha.ne', ←K.log_div hb.ne' ha.ne']
  exact Polar.log_le (div_pos hb ha)

@[expose] def growth (x : K) := K.log (1 + x)

theorem growth_nonneg (ha : 0 ≤ a) : 0 ≤ growth a :=
  K.log_one ▸ K.log_le_log zero_lt_one (le_add_of_nonneg_right ha)

theorem growth_mono (ha : 0 ≤ a) (h : a ≤ b) : growth a ≤ growth b :=
  K.log_le_log (by positivity) (by gcongr)

theorem growth_upper (ha : 0 ≤ a) : growth a ≤ a :=
  (Polar.log_le (by positivity)).trans_eq (by abel)

theorem growth_lower (ha : 0 ≤ a) : a/(1 + a) ≤ growth a := by
  rw [←neg_le_neg_iff, growth, ←zero_sub (K.log _), ←neg_div,
    show -a = 1-(1 + a) by abel, ←K.log_one]
  exact tangent (by positivity) zero_lt_one

theorem growth_shrink (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    b * growth a ≤ growth (b * a) := by
  have hs : 0 < 1 + b * a := by positivity
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (tangent hs (show 0 < 1 + a by positivity)) hb)
    (mul_le_mul_of_nonneg_left (tangent hs zero_lt_one) (sub_nonneg.mpr hb'))
  rw [K.log_one] at h
  unfold growth
  linear_combination h

theorem growth_expand (ha : 0 ≤ a) (hb : 0 ≤ b) :
    growth (a * b) ≤ growth a * (1 + b) := by
  have hp : 0 < 1 + b := by positivity
  rw [←inv_mul_le_iff₀' hp]
  exact (growth_shrink (mul_nonneg ha hb) (inv_nonneg.mpr hp.le)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hb))).trans
      (growth_mono (by positivity)
        ((inv_mul_le_iff₀ hp).mpr (by rw [add_mul, mul_comm b a]; exact le_add_of_nonneg_left (by positivity))))

theorem growth_cost (ha : 0 ≤ a) (hb : 0 ≤ b) {c : K}
    (h₁ : 1 ≲ₖ c) (h : a ≲ₖ b * c) :
    growth a ≲ₖ growth b * c := by
  rcases hb.eq_or_lt with e | hb'
  · subst b
    have : a = 0 := by kgrow [h]
    simp [this, growth]
    exact .rfl
  have hg := growth_expand hb (div_nonneg ha hb)
  rw [mul_div_cancel₀ _ hb'.ne'] at hg
  refine (KBound.of_le (growth_nonneg ha) hg).trans (.mul .rfl ?_)
  exact h₁.add (by kgrow [hb', h])

theorem growth_square (ha : 0 ≤ a) :
    growth (a + a ^ 2) ≤ 2 * growth a := by
  have h := K.log_le_log (show 0 < 1 + (a + a ^ 2) by positivity)
    (show 1 + (a + a ^ 2) ≤ (1 + a) ^ 2 by linear_combination ha)
  simpa [K.log_pow, growth] using h

theorem growth_dom (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≲ₖ b + b ^ 2) : growth a ≲ₖ growth b := by
  have ha' : 0 ≤ b + b ^ 2 := by positivity
  have g := growth_cost ha ha' .rfl (by rwa [mul_one])
  rw [mul_one] at g
  exact g.trans ((KBound.of_le (growth_nonneg ha') (growth_square hb)).trans (by kgrow []))

theorem growth_log (x : K) : growth |x| ≲ₖ 1 + |K.log x| := by
  rcases le_total |x| 1 with h|h
  · exact (KBound.of_le (growth_nonneg (abs_nonneg _))
      ((growth_upper (abs_nonneg _)).trans h)).trans (by kgrow [])
  · have hx := lt_of_lt_of_le zero_lt_one h
    have ht := tangent hx (show 0 < 1+|x| by positivity)
    rw [K.log_abs, add_sub_cancel_right] at ht
    exact KBound.of_le (growth_nonneg (abs_nonneg _))
      ((sub_le_iff_le_add.mp ht).trans (add_le_add
        ((div_le_one hx).mpr h) (le_abs_self _)))

abbrev threeQ (x : K) := K.sqrt (K.sqrt (|x| ^ 3))

theorem fee_nonneg (x : K) : 0 ≤ qFee x :=
  growth_nonneg (K.sqrt_nonneg _)

theorem fee_sqrt (x : K) : qFee x ≲ₖ K.sqrt |x| := by
  refine (growth_dom (K.sqrt_nonneg _) (K.sqrt_nonneg |x|) ?_).trans
    (.of_le (growth_nonneg (K.sqrt_nonneg _)) (growth_upper (K.sqrt_nonneg _)))
  kgrow []

theorem fee_log (x : K) : qFee x ≲ₖ 1 + |K.log x| := by
  rcases le_total |x| 1 with h|h
  · exact (fee_sqrt _).trans (by kgrow [h])
  · exact (growth_dom (K.sqrt_nonneg _) (abs_nonneg _) (by kgrow [h])).trans (growth_log x)

theorem to_fee (ha : 0 ≤ a) : growth a ≲ₖ qFee a :=
  growth_dom ha (K.sqrt_nonneg _) (by kgrow [])

theorem fee_cost (h₁ : 1 ≲ₖ c) (h : threeQ a ≲ₖ threeQ b * c) :
    qFee a ≲ₖ qFee b * c :=
  growth_cost (K.sqrt_nonneg _) (K.sqrt_nonneg _) h₁ h

theorem fee_mul (x y : K) : qFee (x * y) ≲ₖ qFee x * (1 + |y|) :=
  fee_cost (by kgrow []) (by kgrow [])

/-! ### Regularized kernels with a single L² majorant

At radius r write T=(ε² + r²) ^ (1/4). Use σ = T ^ (-3/2)/(1 + T);
then r σ² has integral bounded by the variation of -2/(1 + T).
The log kernel has a fee modulus at cost (1 + σ) (both endpoints);
its gradient has a 1/8-Hölder modulus at cost (1 + σ ^ (3/2)).
-/

variable {ε : K}

@[expose] def spike (s : K) : K :=
  let T := K.sqrt s
  (T * K.sqrt T * (1 + T))⁻¹

theorem spike_nonneg (s : K) : 0 ≤ spike s := by simp only [spike]; kgrow []

theorem spike_one {s : K} (hs : 1 ≤ s) : spike s ≲ₖ 1 := by simp only [spike]; kgrow [hs]

theorem log_spike (ha : 0 < a) (hb : a ≤ b) (hd : b-a ≲ₖ d) :
    K.log b - K.log a ≲ₖ qFee d * (1 + spike a) := by
  have e : b/a = 1 + (b-a)/a := by rw [sub_div, div_self ha.ne', add_sub_cancel]
  rw [←K.log_div (ha.trans_le hb).ne' ha.ne', e]
  refine (to_fee (div_nonneg (sub_nonneg.mpr hb) ha.le)).trans
    (fee_cost (join_left zero_le_one (spike_nonneg _)) ?_)
  simp only [spike]
  kgrow [hd, ha]

theorem log_mod (ha : 0 < a) (hb : 0 < b) (hd : a - b ≲ₖ d) :
    K.log a - K.log b ≲ₖ qFee d * (1 + spike a + spike b) := by
  rcases le_total b a with h|h
  · exact (log_spike hb h hd).trans (.mul .rfl (by kgrow [spike_nonneg a, spike_nonneg b]))
  · rw [←neg_sub]
    exact ((log_spike ha h (by rw [←neg_sub]; exact hd.neg)).trans
      (.mul .rfl (by kgrow [spike_nonneg a, spike_nonneg b]))).neg

abbrev eighth (x : K) := K.sqrt (K.sqrt (K.sqrt |x|))
abbrev highSpike (s : K) := spike s * K.sqrt (spike s)

theorem highSpike_nonneg (s : K) : 0 ≤ highSpike s :=
  mul_nonneg (spike_nonneg _) (K.sqrt_nonneg _)

theorem inv_spike (ha : 0 < a) : a⁻¹ ≲ₖ 1 + highSpike a := by
  simp only [highSpike, spike]
  kgrow [ha]

theorem grad_spike (ha : 0 < a) {u : K} (h : u ≲ₖ c/a) (g : u ≲ₖ c * d/a ^ 2) :
    u ≲ₖ c * eighth d * (1 + highSpike a) := by
  simp only [highSpike, spike]
  kgrow [ha, h, g]

@[expose] def radius (ε : K) (y : Y) := knorm (ε, y)

theorem rad_sq (ε : K) (y : Y) : radius ε y ^ 2 = ε ^ 2 + knorm y ^ 2 := by
  rw [radius, knorm_sq, pairZ_prod, pairZ_k, knorm_sq, sq]

theorem rad_nn (ε : K) (y : Y) : 0 ≤ radius ε y := knorm_nonneg _

theorem rad_left (ε : K) (y : Y) : |ε| ≤ radius ε y := by
  rw [←sq_le_sq₀ (abs_nonneg _) (rad_nn ..), rad_sq, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rad_right (ε : K) (y : Y) : knorm y ≤ radius ε y := by
  rw [←sq_le_sq₀ (knorm_nonneg _) (rad_nn ..), rad_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem rad_pos (he : ε ≠ 0) (y : Y) : 0 < radius ε y :=
  (abs_pos.mpr he).trans_le (rad_left ..)

theorem log_rad (ε : K) (y : Y) : regLog ε y = K.log (radius ε y) := by
  rw [regLog, ←knorm_sq, ←rad_sq, K.log_pow]
  norm_num

theorem rad_tri (ε b : K) (x y : Y) :
    |radius ε x - radius b y| ≤ radius (ε-b) (x - y) := by
  have h (v w : K × Y) : knorm v - knorm w ≤ knorm (v-w) := by
    simpa using sub_le_iff_le_add.mpr (knorm_add_le (v-w) w)
  have g := h (b, y) (ε, x)
  rw [← neg_sub (ε, x), knorm_neg] at g
  exact abs_le.mpr ⟨neg_le.mpr (by rw [neg_sub]; exact g), h _ _⟩

theorem rad_dx (ε : K) (x y : Y) : radius ε x - radius ε y ≲ₖ knorm (x - y) := by
  have h := rad_tri ε ε x y
  rw [sub_self] at h
  kgrow [h, rad_sq 0 (x - y)]

theorem reg_mod (he : ε ≠ 0) (x y : Y) :
    regLog ε x - regLog ε y ≲ₖ
    qFee (knorm (x - y)) * (1 + spike (radius ε x) + spike (radius ε y)) := by
  rw [log_rad, log_rad]
  exact log_mod (rad_pos he _) (rad_pos he _) (rad_dx ..)

theorem spike_rad_one (x : Y) : spike (radius 1 x) ≲ₖ 1 :=
  spike_one (by simpa using rad_left 1 x)

theorem reg_one_mod (x y : Y) :
    regLog 1 x - regLog 1 y ≲ₖ 1 + knorm (x - y) := by
  refine (reg_mod one_ne_zero _ _).trans
    (((fee_sqrt _).mul ((KBound.rfl.add (spike_rad_one x)).add (spike_rad_one y))).trans ?_)
  kgrow [knorm_nonneg (x - y)]

theorem reg_ref_self (he : ε ≠ 0) (he' : ε ≲ₖ 1) (x : Y) :
    regLog ε x - regLog 1 x ≲ₖ 1 + spike (radius ε x) := by
  have h := rad_tri ε 1 x x
  rw [sub_self] at h
  have hd : radius ε x - radius 1 x ≲ₖ 1 := by
    have z := rad_sq (ε-1) 0
    rw [knorm_zero] at z
    kgrow [h, z, he']
  rw [log_rad, log_rad]
  refine (log_mod (rad_pos he _) (rad_pos one_ne_zero _) hd).trans ?_
  kgrow [fee_sqrt 1, spike_rad_one x, spike_nonneg (radius ε x)]

theorem reg_ref (he : ε ≠ 0) (he' : ε ≲ₖ 1) (x y : Y) :
    regLog ε (x - y) - regLog 1 x ≲ₖ
    (1 + knorm y) + spike (radius ε (x - y)) := by
  have h := reg_one_mod (x - y) x
  rw [sub_right_comm, sub_self, zero_sub, knorm_neg] at h
  rw [←sub_add_sub_cancel (regLog ε _) (regLog 1 (x - y))]
  kgrow [reg_ref_self he he' (x - y), h, knorm_nonneg y, spike_nonneg (radius ε (x - y))]

theorem grad_rad (ε : K) (v x : Y) :
    Polar.regGrad ε v x = pairZ v x / radius ε x ^ 2 := by
  rw [Polar.regGrad, rad_sq, knorm_sq]

theorem pair_rad (ε : K) (v x : Y) :
    pairZ v x ≲ₖ knorm v * radius ε x := by
  kgrow [abs_pairZ_le v x, knorm_nonneg x, rad_right ε x]

theorem grad_size (ε : K) (v x : Y) :
    Polar.regGrad ε v x ≲ₖ knorm v / radius ε x := by
  rw [grad_rad]
  kgrow [pair_rad ε v x]

theorem grad_hi (he : ε ≠ 0) (v x : Y) :
    Polar.regGrad ε v x ≲ₖ knorm v * (1 + highSpike (radius ε x)) := by
  refine (grad_size ..).trans ?_
  rw [div_eq_mul_inv]
  exact .mul .rfl (inv_spike (rad_pos he _))

theorem grad_step (he : ε ≠ 0) (v : Y) {x y : Y} (h : radius ε x ≤ radius ε y) :
    Polar.regGrad ε v x - Polar.regGrad ε v y ≲ₖ
    knorm v * eighth (knorm (x - y)) * (1 + highSpike (radius ε x)) := by
  have ha := rad_pos he x
  have hb := ha.trans_le h
  refine grad_spike ha ((grad_size ..).sub ((grad_size ..).trans (by kgrow [ha, h]))) ?_
  rw [grad_rad, grad_rad]
  generalize ha' : radius ε x = a
  generalize hb' : radius ε y = b
  have e : pairZ v x / a ^ 2 - pairZ v y / b ^ 2 =
      pairZ v (x - y)/a ^ 2 - pairZ v y * (a + b) * (a - b)/(a ^ 2 * b ^ 2) := by
    subst a b; rw [pairZ_sub_right]; field_simp; ring
  rw [e]; subst a b
  exact KBound.sub (by kgrow [abs_pairZ_le v (x - y)])
    (by kgrow [pair_rad ε v y, ha, h, rad_dx ε x y])

theorem grad_mod (he : ε ≠ 0) (v x y : Y) :
    Polar.regGrad ε v x - Polar.regGrad ε v y ≲ₖ
    knorm v * eighth (knorm (x - y)) * (1 + highSpike (radius ε x) + highSpike (radius ε y)) := by
  have hx := highSpike_nonneg (radius ε x)
  have hy := highSpike_nonneg (radius ε y)
  rcases le_total (radius ε x) (radius ε y) with h|h
  · exact (grad_step he v h).trans (.mul .rfl (join_left (add_nonneg zero_le_one hx) hy))
  · rw [←neg_sub, ←neg_sub y, knorm_neg]
    refine ((grad_step he v h).trans (.mul .rfl ?_)).neg
    exact KBound.of_le (add_nonneg zero_le_one hy) (by gcongr; exact le_add_of_nonneg_right hx)

/-! ### Envelope calculus

A cap for f (optionally on a region) is an integrable nonnegative majorant,
up to constant factors. We manipulate caps on functions and their squares:
in particular cap the spike on a disk, in the L² sense, by the polar bound.
-/

theorem to_standard (hx : 0 ≤ a) (hy : 0 ≤ b)
    (h : ∀ c, 0 < c → 1 ≺ₖ c → a ≤ c * b) :
    a ≲ₖ b :=
  to_budget hx hy (fun hz => le_antisymm
    ((h K.logSize (by kgrow []) (by kgrow [])).trans (by rw [hz, mul_zero])) hx) h

theorem integral_cost {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Pos]
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {f : α → A} {g : α → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (pg : ∀ x ∈ μ.set, 0 ≤ g x) (h : ∀ x ∈ μ.set, knorm (f x) ≲ₖ g x) :
    knorm (integralZ μ f) ≲ₖ integralZ μ g := by
  refine to_standard (knorm_nonneg _) (integralZ_nonneg hg pg) (fun c hc hl => ?_)
  rw [←integralZ_const_mul]
  exact Polar.knorm_integral_le hf (hg.mul_left (.const _))
    (fun x hx => to_exact (pg x hx) (h x hx) hc hl)

def Cap (S : Set Y) (f : Test K) (c : K) : Prop :=
  ∃ g : Test K, IntegrableZ g volumeZ ∧ (∀ y, 0 ≤ g y) ∧
    (∀ y ∈ S, f y ≲ₖ g y) ∧ (∫ᶻ y, g y) ≲ₖ c

variable {S : Set Y} {f g : Test K}

theorem cap_self (hf : IntegrableZ f volumeZ) (pf : ∀ y, 0 ≤ f y)
    (h : integralZ volumeZ f ≲ₖ c) : Cap S f c :=
  ⟨_, hf, pf, fun _ _ => .rfl, h⟩

theorem Cap.weaken (h : Cap S f c) (k : c ≲ₖ d) : Cap S f d :=
  let ⟨g, ig, pg, hg, cg⟩ := h
  ⟨g, ig, pg, hg, cg.trans k⟩

theorem Cap.by_dom (h : Cap S f c) (k : ∀ y, g y ≲ₖ f y) : Cap S g c :=
  let ⟨_, ij, pj, hj, cj⟩ := h
  ⟨_, ij, pj, fun y hy => (k y).trans (hj y hy), cj⟩

theorem Cap.add (h : Cap S f c) (k : Cap S g c) : Cap S (fun y => f y + g y) c :=
  let ⟨_, i, p, a, b⟩ := h
  let ⟨_, j, q, r, d⟩ := k
  ⟨_, i.add j, fun y => add_nonneg (p y) (q y),
    fun y hy => by kgrow [p y, q y, a y hy, r y hy],
    by rw [integralZ_add]; exact b.add d⟩

theorem Cap.scale (h : Cap S f c) (k : K) : Cap S (fun y => k * f y) (k * c) :=
  let ⟨_, i, p, a, b⟩ := h
  ⟨_, i.mul_left (.const |k|), fun y => mul_nonneg (abs_nonneg _) (p y),
    fun y hy => (ksame_abs _).symm.bound.mul (a y hy),
    by rw [integralZ_const_mul]; exact (ksame_abs _).bound.mul b⟩

theorem Cap.integral (h : Cap S f c) (hu : IntegrableZ u volumeZ)
    (hs : ∀ y, u y ≠ 0 → y ∈ S) (k : ∀ y, (u y).abs ≲ₖ f y) :
    (integralZ volumeZ u).abs ≲ₖ c := by
  obtain ⟨_, i, p, a, b⟩ := h
  rw [←knorm_kc]
  refine (integral_cost hu i (fun y _ => p y) (fun y _ => ?_)).trans b
  by_cases hy : u y = 0
  · rw [hy, knorm_zero]; exact .zero
  rw [knorm_kc]; exact (k y).trans (a y (hs y hy))

@[expose] def Cap2 (S : Set Y) (f : Test K) (c : K) : Prop :=
  Cap S (fun y => (f y) ^ 2) (c ^ 2)

theorem Cap2.mul (h : Cap2 S f c) (k : Cap2 S g d) : Cap S (fun y => f y * g y) (c * d) := by
  obtain ⟨u, i, p, a, b⟩ := h
  obtain ⟨v, j, q, r, e⟩ := k
  have i' := i.comp (g := K.sqrt) (by zmove) (by simp)
  have j' := j.comp (g := K.sqrt) (by zmove) (by simp)
  refine ⟨_, i'.mul j', fun y => mul_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _),
    fun y hy => by kgrow [a y hy, r y hy, p y, q y], sqB ?_⟩
  refine (KBound.of_le (sq_nonneg _) (integralZ_mul_sq_le i' j')).trans ?_
  simp only [K.sq_sqrt (p _), K.sq_sqrt (q _)]
  rw [mul_pow]
  exact b.mul e

theorem Cap2.weaken (h : Cap2 S f c) (k : c ≲ₖ d) : Cap2 S f d :=
  Cap.weaken h (k.pow _)

theorem cap_energy (hu : IntegrableZ u volumeZ) : Cap2 S (fun y => (u y).abs) (knorm2 u) :=
  cap_self (f := energy u) (energy_int hu) (fun _ => sq_nonneg _) (by rw [energy_mass hu])

theorem cap_moment (hu : SoftZ u) (n) :
    Cap2 S (fun y => (1 + knorm y) ^ n * (u y).abs) (sob n u) := by
  simpa only [abs_moment] using (cap_energy (S := S)
    (moment_int hu.integrableZ n)).weaken (momentB hu n)

theorem cap_low (hu : SoftZ u) (j) : Cap2 S (fun y => (u y).abs) (sob j u) :=
  (cap_energy hu.integrableZ).weaken (lowB hu _)

theorem cap_density (hu : SoftZ u) (hv : SoftZ v) {m j k : ℕ} (h : m ≤ max j k) :
    Cap S (fun y => (1 + knorm y) ^ m * (u y).abs * (v y).abs) (sob j u * sob k v) := by
  rcases le_max_iff.mp h with h|h
  · exact ((cap_moment hu m).weaken (monoB hu h)).mul (cap_low hv k)
  · simpa only [mul_left_comm (u _).abs, ←mul_assoc] using
      (cap_low (S := S) hu j).mul ((cap_moment hv m).weaken (monoB hv h))

/-- L² and L⁴ control as needed by the kernels. -/
structure Duo (u : Test KC) (c : K) : Prop where
  low : knorm2 u ≲ₖ c
  high {S : Set Y} : Cap2 S (fun y => (u y).abs ^ 2) (c ^ 2)

theorem duo_sob (hu : SoftZ u) : Duo u (sob 2 u) := by
  refine ⟨lowB hu _, fun {T} => ?_⟩
  have h := cap_low (S := T) hu 2
  rw [Cap2, sq (sob 2 u ^ 2)]
  refine (Cap.scale h _).by_dom ?_
  intro y; kgrow [absB (B := Budget.base) hu y]

theorem duo_mass (hu : IntegrableZ u volumeZ) (h : knorm2 u ≲ₖ c)
    (g : K.sqrt (K.sqrt (∫ᶻ y, (u y).abs ^ 4)) ≲ₖ c) : Duo u c := by
  refine ⟨h, fun {T} => ?_⟩
  unfold Cap2
  simp only [←pow_mul]
  have i := (int_abs hu).comp (g := fun x => x ^ 4) (by zmove) (by simp)
  have p y := pow_nonneg (KC.abs_nonneg (u y)) 4
  refine cap_self i p ?_
  change _ ≲ₖ c ^ 4
  kgrow [g, volumeZ_nonneg i p]

theorem Duo.product (hu : Duo u c) (hv : Duo v d) :
    Cap2 S (fun y => (u y).abs * (v y).abs) (c * d) := by
  simp only [Cap2, mul_pow]
  exact hu.high.mul hv.high

/-- L¹ and L² control as needed by the log modulus. -/
structure Couple (u : Test KC) (c : K) : Prop where
  low {S : Set Y} : Cap S (fun y => (u y).abs) c
  high {S : Set Y} : Cap2 S (fun y => (u y).abs) c

theorem couple_duo (hu : SoftZ u) (hv : SoftZ v) (h : Duo u c) (g : Duo v d) :
    Couple (u * v) (c * d) where
  low := by
    simp only [Pi.mul_apply, KC.abs_mul]
    exact ((cap_energy hu.integrableZ).weaken h.low).mul
      ((cap_energy hv.integrableZ).weaken g.low)
  high := by
    simp only [Pi.mul_apply, KC.abs_mul]
    exact h.product g

theorem Cap2.attach (h : Cap2 S f c) (k : ∀ y, g y ≲ₖ d * f y) : Cap2 S g (d * c) := by
  rw [Cap2, mul_pow]
  refine (Cap.scale h _).by_dom ?_
  simp only [←mul_pow]
  exact fun y => (k y).pow _

theorem couple_sob (hu : SoftZ u) (hv : SoftZ v) :
    Couple (u * v) (sob 2 u * knorm2 v) where
  low := by
    simp only [Pi.mul_apply, KC.abs_mul]
    exact (cap_low hu _).mul (cap_energy hv.integrableZ)
  high := by
    simp only [Pi.mul_apply, KC.abs_mul]
    exact (cap_energy hv.integrableZ).attach (fun y => (absB hu _).mul .rfl)

structure Strong (u : Test KC) (c : K) : Prop where
  low {S : Set Y} : Cap S (fun y => (u y).abs) c
  high {S : Set Y} : Cap2 S (fun y => (u y).abs ^ 2) (c ^ 2)

theorem strong (hu : SoftZ u) (hv : SoftZ v) (h : Duo v c) :
    Strong (u * v) (sob 2 u * c) where
  low := (couple_duo hu hv (duo_sob hu) h).low
  high := by
    simp only [Pi.mul_apply, KC.abs_mul, mul_pow]
    exact h.high.attach (fun y => ((absB hu _).pow _).mul .rfl)

/-! ### L² cap for the spike -/

abbrev rho (ε r : K) := K.sqrt (ε ^ 2 + r ^ 2)
abbrev tau (ε r : K) := K.sqrt (rho ε r)

theorem rho_pos (he : ε ≠ 0) (r) : 0 < rho ε r :=
  K.sqrt_pos.mpr (by positivity)

theorem tau_pos (he : ε ≠ 0) (r) : 0 < tau ε r :=
  K.sqrt_pos.mpr (rho_pos he _)

theorem tau_sq (ε r : K) : tau ε r ^ 2 = rho ε r :=
  K.sq_sqrt (K.sqrt_nonneg _)

theorem dif_tau (he : ε ≠ 0) (r) :
    HasDifZ (tau ε) r 1 (r/(2 * tau ε r ^ 3)) := by
  have h := HasDifZ.id (x := r) (v := (1:K))
  refine (((HasDifZ.const (ε ^ 2)).add (h.pow 2)).sqrt (by positivity)).sqrt
    (rho_pos he r) |>.congr_value ?_
  change (0 + _)/(2 * rho ε r)/(2 * tau ε r) = _
  rw [←tau_sq]
  ring

theorem dif_spike_mass (he : ε ≠ 0) (r) :
    HasDifZ (fun s => -2/(1 + tau ε s)) r 1 (r * spike (rho ε r) ^ 2) := by
  have ht := tau_pos he r
  refine ((HasDifZ.const (-2:K)).div ((HasDifZ.const 1).add (dif_tau he r))
    (add_pos zero_lt_one ht).ne').congr_value ?_
  change _ = r * (tau ε r * K.sqrt (tau ε r) * (1 + tau ε r))⁻¹ ^ 2
  rewrite [inv_pow, mul_pow, mul_pow, K.sq_sqrt ht.le, mul_inv]
  ring

theorem lifts_spike (he : ε ≠ 0) : Lifts (fun r => spike (rho ε r)) := by
  simp only [spike, rho]
  zmove
  intro r _
  kgrow [he]

theorem spike_area (he : ε ≠ 0) (T) :
    (∫ᶻ r in 0..T, r * spike (rho ε r) ^ 2) ≲ₖ 1 := by
  rw [integralZ_eq_sub _ _ (fun r _ => dif_spike_mass he r)]
  · kgrow []
  · unfold tau rho
    zmove
    intro _ _; kgrow []
  · zmove [lifts_spike he]
    zside

abbrev region (u : Test KC) := {y | u y ≠ 0}
abbrev edge (ε : K) (x y : Y) := spike (radius ε (x - y))

theorem cap_edge (hu : IntegrableZ u volumeZ) (he : ε ≠ 0) (x : Y) :
    Cap2 (region u) (edge ε x) 1 := by
  obtain ⟨R, hR, c⟩ := Polar.cut (Polar.i_reverse hu x)
  obtain ⟨g, i, e, h⟩ := cap_radial (lifts_spike he) (fun T _ => spike_area he T) hR
  have ii := i.comp (g := fun t => t ^ 2) (by zmove) (by norm_num)
  refine ⟨_, Polar.i_reverse ii x, fun _ => sq_nonneg _, fun y hy => ?_, ?_⟩
  · rw [e _ (c _ (by beta_reduce; rw [sub_sub_cancel]; exact hy))]
    unfold edge rho
    rw [←rad_sq, K.sqrt_sq (rad_nn ..)]
  · rw [one_pow, Polar.volume_reverse ii]
    exact h

@[expose] def FeeCap (u : Test KC) (c : K) (f : Test K) : Prop :=
  Cap (region u) (fun y => f y * (u y).abs) c

theorem one_cap (h : Cap (region u) (fun y => (u y).abs) c) :
    FeeCap u c (fun _ => 1) := by simpa [FeeCap]

theorem FeeCap.add (h : FeeCap u c f) (k : FeeCap u c g) :
    FeeCap u c (fun y => f y + g y) := by
  simp only [FeeCap, add_mul]
  exact Cap.add h k

theorem FeeCap.bound (h : FeeCap u c f) (hu : IntegrableZ u volumeZ)
    (lg : Lifts g) (k : ∀ y, g y ≲ₖ d * f y) :
    (∫ᶻ y, g y • u y).abs ≲ₖ d * c :=
  (Cap.scale h d).integral (hu.smul_left lg)
    (fun _ h' e => h' (by rw [e, smul_zero]))
    (fun y => by rw [abs_smulK, ←mul_assoc]; exact (k y).abs.mul .rfl)

theorem Couple.edge (h : Couple u c) (hu : IntegrableZ u volumeZ)
    (he : ε ≠ 0) (x : Y) : FeeCap u c (Qd.edge ε x) := by
  simpa only [FeeCap, one_mul] using (cap_edge hu he x).mul h.high

theorem Strong.edge (h : Strong u c) (hu : IntegrableZ u volumeZ)
    (he : ε ≠ 0) (x : Y) :
    FeeCap u c (fun y => highSpike (radius ε (x - y))) := by
  have k := cap_edge hu he x
  have p : Cap2 (region u) (fun y => K.sqrt (Qd.edge ε x y) * (u y).abs) c := by
    simp only [Cap2, mul_pow, Qd.edge, K.sq_sqrt (spike_nonneg _)]
    simpa only [one_mul, Qd.edge] using k.mul h.high
  simpa only [FeeCap, highSpike, mul_assoc, one_mul, Qd.edge] using k.mul p

theorem weight_cap (hu : SoftZ u) (hv : SoftZ v) :
    FeeCap (u * v) (sob 2 u * knorm2 v) (fun y => 1 + knorm y) := by
  simp only [FeeCap, Pi.mul_apply, KC.abs_mul, ←mul_assoc]
  simpa only [pow_one, zero_order hv] using
    cap_density (S := region (u * v)) hu hv (show 1 ≤ max 2 0 by decide)

/-! ### Taking off the regularization -/

theorem through_limit {z : KC} {seq : ℕ → KC}
    (h : LimZ atTop seq z) (k : ∀ n, (seq n).abs ≲ₖ c) :
    z.abs ≲ₖ c := by
  by_cases e : z = 0
  · rw [e, KC.abs_zero]; exact .zero
  obtain ⟨p, hp⟩ := exists_low e
  obtain ⟨n, hn⟩ := (h (p + 1)).exists
  kgrow [hp, hn, k n]

theorem pot_limit (hu : IntegrableZ u volumeZ) (x : Y) :
    LimZ atTop (fun n : ℕ => ∫ᶻ y, regLog (mon n) (x - y) • u y)
      (logPotential u x) := by
  simpa only [logPotential, Polar.reg_reverse hu x (mon_pos _).ne'] using
    (convs_logPair (Polar.i_reverse hu x)).limZ

theorem dif_limit (hu : SoftZ u) (x v' : Y) :
    LimZ atTop (fun n : ℕ => ∫ᶻ y, Polar.regGrad (mon n) v' (x - y) • u y)
      (difZ (logPotential u) x v') := by
  rw [Polar.grad_pot hu]
  have hw := Polar.soft_rev hu x
  have e (n:ℕ) :=
    Polar.volume_reverse (hw.integrableZ.smul_left
      (Polar.lifts_regGrad (mon_pos n).ne' v')) x
  simp only [sub_sub_cancel] at e
  simpa only [e] using (Polar.grad_convs hw v').limZ

theorem pot_modulus (hu : IntegrableZ u volumeZ) (h : Couple u c) (x y : Y) :
    (logPotential u x - logPotential u y).abs ≲ₖ qFee (knorm (x - y)) * c := by
  refine through_limit ((pot_limit hu x).sub (pot_limit hu y)) ?_
  intro n
  simp only [←integralZ_sub, ←sub_smul]
  have he := (mon_pos n).ne'
  refine (((one_cap h.low).add (h.edge hu he x)).add (h.edge hu he y)).bound hu ?_ ?_
  · zmove [Polar.lifts_regLog he]
    all_goals zside
  · intro z
    simpa only [sub_sub_sub_cancel_right, edge] using reg_mod he (x - z) (y-z)

theorem pot_ref (hu : SoftZ u) (hv : SoftZ v) (x : Y) :
    (logPotential (u * v) x - regLog 1 x • integralZ volumeZ (u * v)).abs ≲ₖ
    sob 2 u * knorm2 v := by
  have i : IntegrableZ (u * v) volumeZ := (hu.mul hv).integrableZ
  refine through_limit ((pot_limit i x).sub (Convs.const _).limZ) ?_
  intro n
  rw [←integralZ_smul, ←integralZ_sub]
  simp only [←sub_smul]
  have he := (mon_pos n).ne'
  rw [←one_mul (sob 2 u * _)]
  refine ((weight_cap hu hv).add ((couple_sob hu hv).edge i he x)).bound i ?_ ?_
  · zmove [Polar.lifts_regLog he]; zside
  · intro y
    rw [one_mul]
    exact reg_ref he (by kgrow []) x y

theorem pot_grad (hu : SoftZ u) (h : Strong u c) (x t : Y) :
    (difZ (logPotential u) x t).abs ≲ₖ knorm t * c := by
  refine through_limit (dif_limit hu x t) ?_
  intro n
  have he := (mon_pos n).ne'
  refine ((one_cap h.low).add (h.edge hu.integrableZ he x)).bound hu.integrableZ ?_
    (fun _ => grad_hi he t _)
  zmove [Polar.lifts_regGrad he t]; zside

theorem pot_grad_step (hu : SoftZ u) (h : Strong u c) (x y t : Y) :
    (difZ (logPotential u) x t - difZ (logPotential u) y t).abs ≲ₖ
    knorm t * eighth (knorm (x - y)) * c := by
  refine through_limit ((dif_limit hu x t).sub (dif_limit hu y t)) ?_
  intro n
  simp only [←integralZ_sub, ←sub_smul]
  have he := (mon_pos n).ne'
  have cap := h.edge hu.integrableZ he
  refine (((one_cap h.low).add (cap x)).add (cap y)).bound hu.integrableZ ?_ ?_
  · zmove [Polar.lifts_regGrad he t]
    all_goals zside
  · intro z
    simpa only [sub_sub_sub_cancel_right] using grad_mod he t (x - z) (y-z)

/-- Unit interval MVT with absolute budget. -/
theorem unit_bound {φ dφ : K → KC} (hl : Lifts φ)
    (hd : ∀ x, HasDifZ φ x 1 (dφ x)) (h : ∀ x ∈ Ioo 0 1, (dφ x).abs ≲ₖ c) :
    (φ 1 - φ 0).abs ≲ₖ c := by
  obtain ⟨x, hx, e⟩ := mean_valueZ zero_lt_one (by zmove [hl]; zside)
    (fun x _ => (hd x).linear (pairZLinear (φ 1 - φ 0)))
  rw [←map_sub, sub_zero, mul_one, pairZLinear_apply, pairZLinear_apply, ←knorm_sq] at e
  have le := abs_pairZ_le (φ 1 - φ 0) (dφ x)
  rw [←e, knorm_kc, knorm_kc] at le
  kgrow [le, h x hx]

theorem segment_dif (x : Y) (r : K) :
    HasDifZ (fun s => s • x) r 1 x := by
  simpa using (HasDifZ.id (x := r) (v := 1)).smul (.const x)

theorem line_bound (hl : Lifts V) (hv : ∀ x, HolAt V x)
    (y : Y) (slope : KC)
    (h : ∀ r ∈ Ioo (0:K) 1, (difZ V (r • y) y - slope).abs ≲ₖ c) :
    (V y - V 0 - slope).abs ≲ₖ c := by
  have d (r : K) : HasDifZ (fun t => t • slope) r 1 slope := by
    simpa using (HasDifZ.id (x := r) (v := 1)).smul (.const slope)
  rw [sub_right_comm]
  simpa using unit_bound (by zmove [hl]; zside)
    (fun r => ((segment_dif y r).comp (hv _)).sub (d r)) h

theorem pot_local (hu : SoftZ u) (x : Y) : HolAt (logPotential u) x :=
  let ⟨_, h⟩ := hu
  ⟨_, hol_logPotential h x⟩

theorem pot_linear (hu : SoftZ u) (h : Strong u c) (x : Y) :
    (logPotential u x - logPotential u 0 - difZ (logPotential u) 0 x).abs ≲ₖ
    qDipFee (knorm x) * c := by
  refine line_bound (lifts_logPotential hu.integrableZ) (pot_local hu) _ _ (fun r hr =>
    (pot_grad_step hu h _ _ _).trans (.mul ?_ .rfl))
  rw [sub_zero, knorm_smulK]
  unfold qDipFee
  kgrow [hr.1, hr.2]

/-! ### Cross application -/

abbrev bra (θ : K) (z : Test KC) : Test KC :=
  fun y => conj (qRot (-θ) z y)

theorem bra_soft (hz : SoftZ z) (θ) : SoftZ (bra θ z) :=
  (rsoft hz _).conj

theorem sob_bra (hz : SoftZ z) (θ j) : sob j (bra θ z) = sob j z :=
  (Wt.sob_conj (rsoft hz _) _).trans (sob_rot hz _ _)

theorem norm_bra (hz : SoftZ z) (θ) : knorm2 (bra θ z) = knorm2 z := by
  rw [←zero_order hz, ←zero_order (bra_soft hz θ), sob_bra hz]

theorem cross_pair (θ u z) :
    qCross θ u z = qRot (-θ) u * bra θ z :=
  mul_comm (bra θ z) _

theorem duo_ket (hu : SoftZ u) (θ) : Duo (qRot (-θ) u) (qSize θ u) :=
  duo_mass (rsoft hu _).integrableZ
    (by rw [knrot hu]; exact join_left (knorm2_nonneg _) (K.sqrt_nonneg _))
    (join_right (knorm2_nonneg _) (K.sqrt_nonneg _))

theorem duo_bra (hz : SoftZ z) (θ) : Duo (bra θ z) (qSize θ z) := by
  refine duo_mass (bra_soft hz _).integrableZ ?_ ?_
  · rw [norm_bra hz]; exact join_left (knorm2_nonneg _) (K.sqrt_nonneg _)
  · simp only [bra, KC.abs_conj]
    exact join_right (knorm2_nonneg _) (K.sqrt_nonneg _)

theorem couple_size (hu : SoftZ u) (hz : SoftZ z) (θ) :
    Couple (qCross θ u z) (qSize θ u * qSize θ z) := by
  rw [cross_pair]
  exact couple_duo (rsoft hu _) (bra_soft hz _) (duo_ket hu _) (duo_bra hz _)

theorem couple_cross (hu : SoftZ u) (hz : SoftZ z) (θ) :
    Couple (qCross θ u z) (sob 2 u * knorm2 z) := by
  simpa only [cross_pair, sob_rot hu, norm_bra hz] using couple_sob (rsoft hu (-θ)) (bra_soft hz θ)

theorem strong_cross (hu : SoftZ u) (hz : SoftZ z) (θ) :
    Strong (qCross θ u z) (sob 2 u * qSize θ z) := by
  simpa only [cross_pair, sob_rot hu] using
    strong (rsoft hu (-θ)) (bra_soft hz θ) (duo_bra hz _)

theorem origin (hu : SoftZ u) : logPotential u 0 = logPair u := by
  simpa only [logPotential, zero_sub] using Polar.log_reverse hu.lifts

theorem dif_origin (hu : SoftZ u) (v' : Y) : difZ (logPotential u) 0 v' = -gradPair v' u := by
  rw [(hasDifZ_logPotential hu 0 v').difZ, origin (hu.difZ v'), gradPair, neg_neg]

theorem ref_zero : regLog 1 0 = 0 := by simp [regLog]

theorem test_bound (hu : SoftZ u) (hz : SoftZ z) (θ) :
    (qTest θ u z).abs ≲ₖ sob 2 u * knorm2 z := by
  rw [qTest, ←origin (cross_s hu hz θ), cross_pair]
  simpa only [sob_rot hu, norm_bra hz, ref_zero, zero_smul, sub_zero]
    using pot_ref (rsoft hu (-θ)) (bra_soft hz θ) 0

theorem dip_bound (hu : SoftZ u) (hz : SoftZ z) (θ i) :
    (qDip θ i u z).abs ≲ₖ sob 2 u * qSize θ z := by
  have h := cross_s hu hz θ
  simpa [dif_origin h, axis_one, qDip] using pot_grad h (strong_cross hu hz _) 0 (yAxis i)

theorem density_bound (hw : SoftZ w) (hv : SoftZ v) (θ) {m j k : ℕ} (h : m ≤ max j k)
    (hl : Lifts u) (hu : ∀ y, (u y).abs ≲ₖ c * (1 + knorm y) ^ m) :
    (∫ᶻ y, qCross θ w v y * u y).abs ≲ₖ c * (sob j w * sob k v) := by
  have cap := cap_density (S := univ) (rsoft hw (-θ)) (bra_soft hv θ) h
  rw [sob_rot hw, sob_bra hv] at cap
  refine (cap.scale c).integral ((cross_s hw hv θ).integrableZ.mul_right hl)
    (fun _ _ => trivial) (fun y => ?_)
  rw [cross_pair, Pi.mul_apply]
  kgrow [hu y]

theorem moment_bound (hw : SoftZ w) (hv : SoftZ v) (θ i) :
    (qMoment θ i w v).abs ≲ₖ sob 1 w * knorm2 v := by
  have h := density_bound hw hv θ (show 1 ≤ max 1 0 by decide)
    (c := 1) (u := fun y => ((y i : K) : KC)) (by zmove)
    (fun y => by kgrow [coord_le y i, knorm_nonneg y])
  simpa only [mul_comm (qCross _ _ _ _), KC.smul_def, one_mul, zero_order hv, qMoment] using h

theorem moment_zero (hw : SoftZ w) (hv : SoftZ v) (e : QTwin w v) (θ i) :
    qMoment θ i w v = 0 := by
  have h := volumeZ_neg (softX (cross_s hw hv θ) i).integrableZ
  simp only [Wt.X, Pi.neg_apply, cross_twin hw hv e, neg_smul, integralZ_neg] at h
  exact neg_eq_self.mp h

/-! ### Error and dipole -/

theorem cmul_right {α : Type} (μ : MeasureZ α) (u : α → KC) (z : KC) :
    (∫ᶻ x, u x * z ∂μ) = integralZ μ u * z :=
  (map_integralZ μ u ((LinearMap.mul K KC).flip z)).symm

theorem cmul_left {α : Type} (μ : MeasureZ α) (z : KC) (u : α → KC) :
    (∫ᶻ x, z * u x ∂μ) = z * integralZ μ u :=
  (map_integralZ μ u (LinearMap.mul K KC z)).symm

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
    (hs : s ≠ 0) (ht : t ≠ 0)
include hw hv hu hz hs ht

theorem error_rep (θ) :
    qError [] s t θ w v u z =
      ∫ᶻ x, qCross θ w v x *
        (logPotential (qCross θ u z) ((t/s) • x) - logPotential (qCross θ u z) 0) := by
  rw [qError, logTrapβ_nil, single_swap hw hv hu hz hs ht, single_ip hu hz hw hv hs, ite_eq_left rfl,
    qTest, ←origin (cross_s hu hz θ), ←cross_mass hw hv θ,
    ←cmul_right, ←integralZ_sub]
  exact integralZ_congr' fun x _ => by rw [pot_eq hu hz hs, ←mul_sub, add_sub_add_right_eq_sub]

theorem error_nil {θ} (couple : Couple (qCross θ u z) c) {j k : ℕ} (h : 1 ≤ max j k) :
    (qError [] s t θ w v u z).abs ≲ₖ qFee (t/s) * c * (sob j w * sob k v) := by
  have i := (cross_s hu hz θ).integrableZ
  rw [error_rep hw hv hu hz hs ht]
  refine density_bound hw hv θ h ?_ (fun y => (pot_modulus i couple _ _).trans ?_)
  · zmove [lifts_logPotential i]; zside
  · rw [sub_zero, knorm_smulK, pow_one, mul_right_comm _ c]
    refine .mul ((fee_mul ..).trans ?_) .rfl
    rw [abs_of_nonneg (knorm_nonneg _), show qFee |t/s| = qFee (t/s) by rw [qFee, abs_abs, qFee]]

theorem dip_rep (θ) :
    qError [] s t θ w v u z + (t/s) • ∑ i, qDip θ i u z * qMoment θ i w v =
      ∫ᶻ x, qCross θ w v x *
        (logPotential (qCross θ u z) ((t/s) • x) - logPotential (qCross θ u z) 0 -
          difZ (logPotential (qCross θ u z)) 0 ((t/s) • x)) := by
  simp only [error_rep hw hv hu hz hs ht, qDip, qMoment, ←cmul_left, ←integralZ_sum,
    ←integralZ_smul, ←integralZ_add]
  refine integralZ_congr' fun x _ => ?_
  have h := cross_s hu hz θ
  rw [←Polar.dif_resolve (pot_local h _)]
  simp only [dif_origin h, Pi.smul_apply, smul_eq_mul, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [mul_add, Finset.mul_sum, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_smul, mul_comm (gradPair ..), mul_smul_comm]

theorem error_dip (j k : ℕ) (h : 2 ≤ max j k) (θ) :
    (qError [] s t θ w v u z + (t/s) • ∑ i, qDip θ i u z * qMoment θ i w v).abs ≲ₖ
    qDipFee (t/s) * sob j w * sob k v * sob 2 u * qSize θ z := by
  have a := cross_s hu hz θ
  let l := (pot_local a 0).difZLinear
  rw [dip_rep hw hv hu hz hs ht, show ∀ A B C D E : K, A * B * C * D * E = A * (D * E) * (B * C) by
    intros; ac_rfl]
  refine density_bound hw hv θ h ?_ (fun y =>
    (pot_linear a (strong_cross hu hz _) _).trans ?_)
  · have h' : Lifts (fun y => l ((t/s) • y)) := by zmove
    exact .sub (by zmove [lifts_logPotential a.integrableZ]; zside) h'
  rw [knorm_smulK, mul_right_comm (qDipFee (t/s))]
  refine .mul ?_ .rfl
  unfold qDipFee
  kgrow [knorm_nonneg y]

end

/-! ### Pumping width estimates -/

theorem rpump (hu : SoftZ u) (θ) :
    qRot (-θ) (pump θ u) = qDilGen (qRot (-θ) u) :=
  rneg (dgen (rsoft hu _)) _

theorem pump_sob (hu : SoftZ u) (θ j) :
    sob j (pump θ u) ≲ₖ sob (j + 2) u := by
  rw [←sob_rot (pump_s hu θ) j (-θ), rpump hu]
  simpa only [sob_rot hu] using dgenB (rsoft hu (-θ)) j

theorem pump_ip (hu : SoftZ u) (hv : SoftZ v) (θ) :
    kip2 (pump θ u) v = -kip2 u (pump θ v) := by
  rw [←iprot (pump_s hu θ) hv (-θ), ←iprot hu (pump_s hv θ) (-θ), rpump hu, rpump hv]
  exact dgen_ip (rsoft hu _) (rsoft hv _)

theorem pump_parity (hu : SoftZ u) (h : ∀ y, u (-y) = c • u y) (θ y) :
    pump θ u (-y) = c • pump θ u y := by
  have step (a) : stretch θ a u (-y) = c • stretch θ a u y := by
    refine rot_parity (dsoft (rsoft hu _) _) (fun x => ?_) θ y
    rw [qDil, qDil, smul_neg, rot_parity hu h, smul_comm]
  have g := (stretch_der hu θ).apply (-y)
  simp only [step] at g
  simpa using g.uniq ((HasDifZ.const c).smul ((stretch_der hu θ).apply y))

variable {D : List TrapD}

theorem β_t (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (f : .angle ∉ D) (θ) :
    logTrapβ (.t::D) s t θ w v u =
    logTrapβ D s t θ (pump θ w) v u + logTrapβ D s t θ w (pump θ v) u := by
  simpa only [T_one] using t_rec hw hv hu (X := (s, t, θ)) ⟨hs, ht⟩ f 1

theorem β_s (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (d θ) :
    logTrapβ (.s::d) s t θ w v u =
    (if d=[] then kip2 v w • u else 0) - logTrapβ (.t::d) s t θ w v u := by
  simpa only [T_one] using s_rec hw hv hu (X := (s, t, θ)) ⟨hs, ht⟩ 1 d

theorem error_t (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (f : .angle ∉ D) (θ z) :
    qError (.t::D) s t θ w v u z =
    qError D s t θ (pump θ w) v u z + qError D s t θ w (pump θ v) u z := by
  unfold qError
  rw [β_t hw hv hu hs ht f, kip2_add_right, pump_ip hv hw]
  rw [ite_eq_right (by simp), ite_eq_right (by simp), mul_zero, neg_mul]
  abel

theorem error_s (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (d θ z) :
    qError (.s::d) s t θ w v u z = -qError (.t::d) s t θ w v u z := by
  unfold qError
  rw [β_s hw hv hu hs ht, kip2_sub_right]
  cases d <;> simp [kip2_smul_right]

/-- A width-word bound from the empty-word bound, a recurrence to add t,
and sign symmetry to add s. Each letter costs two orders on each source.
Optionally assume a twin parity condition. -/
theorem pumping (twin : Prop) (θ : K) {F : List TrapD → Test KC → Test KC → K}
    (hw : SoftZ w) (hv : SoftZ v) (e : twin → QTwin w v) (f : .angle ∉ D) {j k : ℕ}
    (base : ∀ {w v}, SoftZ w → SoftZ v → (twin → QTwin w v) →
      F [] w v ≲ₖ c * sob j w * sob k v)
    (add : ∀ {w v}, SoftZ w → SoftZ v → ∀ {d}, .angle ∉ d → ∀ {B},
      F d (pump θ w) v ≲ₖ B → F d w (pump θ v) ≲ₖ B → F (.t::d) w v ≲ₖ B)
    (symm : ∀ {w v}, SoftZ w → SoftZ v → ∀ {d}, .angle ∉ d →
      F (.s::d) w v = F (.t::d) w v) :
    F D w v ≲ₖ c * sob (j + 2 * D.length) w * sob (k + 2 * D.length) v := by
  induction D generalizing w v with
  | nil => exact base hw hv e
  | cons i d ih =>
    rw [List.mem_cons, not_or] at f
    obtain ⟨n, g⟩ := f
    have eq : F (i::d) w v = F (.t::d) w v := by
      cases i
      · exact symm hw hv g
      · rfl
      · contradiction
    rw [eq, List.length_cons, Nat.mul_succ, ←Nat.add_assoc, ←Nat.add_assoc k]
    refine add hw hv g ?_ ?_
    · refine (ih (pump_s hw _) hv ?_ g).trans (.mul (.mul .rfl (pump_sob hw _ _))
        (monoB hv (Nat.le_add_right ..)))
      intro h
      obtain ⟨_, p, a, b⟩ := e h
      exact ⟨_, p, pump_parity hw a _, b⟩
    · refine (ih hw (pump_s hv _) ?_ g).trans (.mul (.mul .rfl
        (monoB hw (Nat.le_add_right ..))) (pump_sob hv _ _))
      intro h
      obtain ⟨_, p, a, b⟩ := e h
      exact ⟨_, p, a, pump_parity hv b _⟩

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
    (hs : s ≠ 0) (ht : t ≠ 0)
include hw hv hu hs ht

theorem pump_error (twin : Prop) (e : twin → QTwin w v) (f : .angle ∉ D)
    {j k : ℕ} {θ A B : K}
    (base : ∀ {w v}, SoftZ w → SoftZ v → (twin → QTwin w v) →
      (qError [] s t θ w v u z).abs ≲ₖ c * sob j w * sob k v * A * B) :
    (qError D s t θ w v u z).abs ≲ₖ
      c * sob (j + 2 * D.length) w * sob (k + 2 * D.length) v * A * B := by
  have ac (x y : K) : c * x * y * A * B=c * A * B * x * y := by ac_rfl
  simp only [ac] at base ⊢
  refine pumping twin θ (F := fun d w v => (qError d s t θ w v u z).abs)
    hw hv e f base ?_ ?_
  · intro w v h g d hd M r q
    rw [error_t h g hu hs ht hd]
    kgrow [r, q]
  · intro w v h g d _
    rw [error_s h g hu hs ht, KC.abs_neg]

include hz

theorem error_bound (f : .angle ∉ D) {j k : ℕ} (h : 1 ≤ max j k)
    {θ A B : K} (g : Couple (qCross θ u z) (A * B)) :
    (qError D s t θ w v u z).abs ≲ₖ
      qFee (t/s) * sob (j + 2 * D.length) w * sob (k + 2 * D.length) v * A * B := by
  refine pump_error hw hv hu hs ht False False.elim f (fun a b _ => ?_)
  convert error_nil a b hu hz hs ht g h using 1
  ac_rfl

theorem error_twin (e : QTwin w v) (f : .angle ∉ D) (j k : ℕ) (h : 2 ≤ max j k) (θ) :
    (qError D s t θ w v u z).abs ≲ₖ
      qDipFee (t/s) * sob (j + 2 * D.length) w * sob (k + 2 * D.length) v * sob 2 u * qSize θ z := by
  refine pump_error hw hv hu hs ht True (fun _ => e) f (fun a b h' => ?_)
  simpa [moment_zero a b (h' trivial)] using error_dip a b hu hz hs ht j k h θ

end

/-! ### Liftability of point charges -/

theorem Bundle.const {α R : Type} [Reps α R] (S : Set α) (hu : SoftZ u) :
    Bundle S (fun _ => u) :=
  ⟨hu.lifts.comp (.snd .id) (mapsTo_univ ..), let ⟨_, h⟩ := hu; ⟨_, fun _ _ => h⟩⟩

theorem ket_bundle (hu : SoftZ u) : Bundle univ (fun θ => qRot (-θ) u) :=
  (Bundle.const _ hu).rot (.neg .id)

theorem density_bundle (hu : SoftZ u) (hz : SoftZ z) :
    Bundle univ (fun θ => qCross θ u z) :=
  (Bundle.const _ hu).cross (Bundle.const _ hz) .id

abbrev fourth (u : Test KC) (θ : K) := sob 0 (qCross θ u u) ^ 2

theorem fourth_eq (hu : SoftZ u) (θ) :
    fourth u θ = ∫ᶻ y, (qRot (-θ) u y).abs ^ 4 := by
  have i := cross_s hu hu θ
  rw [fourth, zero_order i, ←energy_mass i.integrableZ]
  refine integralZ_congr' fun y _ => ?_
  simp [energy, qCross, ←sq, ←pow_mul]

theorem fourth_lift (hu : SoftZ u) : Lifts (fourth u) := by
  have h := density_bundle hu hu
  obtain ⟨p, b⟩ := h.band
  have l := Wt.lifts h.lifts b 0
  unfold fourth
  zmove [l]

theorem size_lift (hu : SoftZ u) : Lifts (fun θ => qSize θ u) := by
  unfold qSize
  simp only [←fourth_eq hu]
  zmove [fourth_lift hu]

namespace Bundle

variable {α R : Type} [Reps α R] {S : Set α} {u : α → Y → KC}

theorem coord (h : Bundle S u) (i) : Bundle S (fun x => Wt.X i (u x)) :=
  let ⟨_, b⟩ := h.band
  ⟨.smul (by zmove) (display h.lifts), _,
    fun x hx => (b x hx).smul_of_right (by zmove) (by intro; zmove)⟩

theorem grad (h : Bundle S u) (i) : Bundle S (fun x => diff (yAxis i) (u x)) := by
  obtain ⟨p, b⟩ := h.band
  refine ⟨?_, _, fun x hx => (b x hx).difZ _⟩
  simp_rw [show ∀ v, diff (yAxis i) v = K.sqrt 2 • kAnnih 1 i v - X i v from
    fun v => by rw [ann_plus, add_sub_cancel_left]]
  exact (((LiftsOn.const (K.sqrt 2)).smul (display (liftsOn_kAnnih 1 i h.lifts b))).sub
    (display (h.coord i).lifts))

end Bundle

theorem moment_lift (hu : SoftZ u) (hz : SoftZ z) (i) :
    Lifts (fun θ => qMoment θ i u z) := by
  refine ((ket_bundle hz).kip ((ket_bundle hu).coord i)).congr (fun θ _ => ?_)
  beta_reduce
  rw [kip2_kc, qMoment]
  exact integralZ_congr' fun y _ => by rw [X, mul_smul_comm, qCross]

theorem dip_lift (hu : SoftZ u) (hz : SoftZ z) (i) :
    Lifts (fun θ => qDip θ i u z) :=
  have h := (density_bundle hu hz).grad i
  let ⟨_, b⟩ := h.band
  (liftsOn_logPair h.lifts (fun x hx => (b x hx).support)).neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
