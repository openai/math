module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play.Resonance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Reading the moments

Completes `Pairs.Theory` (the ideal game from `Pair.Core`).

* Path: periodizing the predicted launch reading recovers a
  photon-cylinder integral; axial symmetry at opening.
* Model: regularity of prediction, so the hypothesized approximation
  passes to a Jacobian approximation.
* Ratio: determinant and ray direction of the prediction.
* Weight: true and predicted density transformations.
* Emit: reading the radial integrals.

Compare ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc Cal Polaris
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
variable [Zoom] {P : Pier} {r : Rates} {g : Layer} {V : Vega P} {t k h : ℝ}
open Two (omega normal impact den sigma length cosh velocity photon)
local notation "τ" => (2 * K.pi)

/-!
The two photon-cylinder moment formulas by exact periodization,
and their axial symmetry at the opening.
-/

section Path

lemma orth_ω (θ) : omega θ ⬝ᵥ omega θ = 1 := by
  simp [omega, dotProduct, Fin.sum_univ_two]
  linear_combination K.sin_sq_add_cos_sq θ

lemma orth_normal (θ) : normal θ ⬝ᵥ normal θ = 1 := by
  simp [normal, dotProduct, Fin.sum_univ_two]
  linear_combination K.sin_sq_add_cos_sq θ

lemma orth_axes (θ) : omega θ ⬝ᵥ normal θ = 0 := by
  simp [omega, normal, dotProduct, Fin.sum_univ_two]; ring

lemma orth_proj (z θ) : (z ⬝ᵥ omega θ) ^ 2 + impact z θ ^ 2 = z ⬝ᵥ z := by
  simp [omega, normal, impact, dotProduct, Fin.sum_univ_two]
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * K.sin_sq_add_cos_sq θ

lemma Sky.impact_le (H : Sky V r g) {z} (e : z ∈ disk P) (θ) :
    |impact z θ| ≤ 0.29 * P.p := calc
  _ ≤ 0.27 * P.p := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.p_pos.le)
    rw [sq_abs]
    exact ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (orth_proj z θ)).trans e
  _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) H.p_pos.le

lemma factor_pos₂ (x) : 0 < Two.factor x := K.sqrt_one_add_sq_pos _

lemma factor_sq₂ (x) : Two.factor x ^ 2 = 1 + x ^ 2 := K.sq_sqrt (by positivity)

lemma sigma_pos (z θ) : 0 < sigma z θ :=
  div_pos (one_pos.trans_le (den_bound z)) (factor_pos₂ _)

lemma sigma_exact {z} (p : Price 0 z) (θ) : ExactPrice 0 (sigma z θ) := by
  simp [sigma, Two.factor, impact, dotProduct, normal, Fin.sum_univ_two]
  zprice +sign [den_exact p, p.apply 0, p.apply 1]

lemma length_size (z θ) : |length z θ| ≤ K.real (Real.pi / 2) := by
  rw [map_div₀, map_ofNat]
  exact (K.abs_arctan_lt _).le

lemma exp_size {x : K} (e : x ≤ K.real (Real.pi / 2)) : Price 0 x.exp := by
  have le := K.exp_le_exp (.real _) e
  rw [K.exp_real] at le
  exact (Price.real _).of_le (K.exp_nonneg ((ExpOK.real _).of_le e)) le

lemma impact_loop (z) : Loop (impact z) where
  lifts := by
    unfold impact
    simp [normal, dotProduct, Fin.sum_univ_two]
    exact ((LiftsOn.const _).mul LiftsOn.id.sin).neg.add ((LiftsOn.const _).mul LiftsOn.id.cos)
  period x := by rw [impact, normal, (sin_period _).1, (sin_period _).2]; rfl

lemma along_loop (z) : Loop (fun θ => z ⬝ᵥ omega θ) where
  lifts := by
    simp [omega, dotProduct, Fin.sum_univ_two]
    exact ((LiftsOn.const _).mul LiftsOn.id.cos).add ((LiftsOn.const _).mul LiftsOn.id.sin)
  period x := by rw [omega, (sin_period _).1, (sin_period _).2]; rfl

lemma lift_factor (z) : Lifts (fun θ => Two.factor (impact z θ)) :=
  ((LiftsOn.const _).add ((impact_loop z).lifts.pow 2)).sqrt

lemma length_loop (z) : Loop (length z) where
  lifts := ((along_loop z).lifts.div (lift_factor z) (fun _ _ => (factor_pos₂ _).ne')).arctan
  period x := by rw [length, (impact_loop z).period, (along_loop z).period]; rfl

lemma cosh_loop (z) : Loop (fun θ => cosh (length z θ)) where
  lifts := by
    have l := (length_loop z).lifts
    exact ((l.exp (fun θ _ => (ExpOK.real _).of_le ((le_abs_self _).trans (length_size z θ)))).add
      (l.neg.exp (fun θ _ => (ExpOK.real _).of_le ((neg_le_abs _).trans (length_size z θ))))).div
      (.const _) (fun _ _ => two_ne_zero)
  period x := by rw [(length_loop z).period]

lemma photon_loop (z) : Loop (photon z) where
  lifts := by
    have s : Lifts (sigma z) := (LiftsOn.const _).div (lift_factor z) (fun _ _ => (factor_pos₂ _).ne')
    have w : Lifts (velocity z) := by
      apply LiftsOn.pi; intro i
      fin_cases i
      · exact .const 1
      · exact s.mul LiftsOn.id.cos
      · exact s.mul LiftsOn.id.sin
    exact (s.inv (fun _ _ => (sigma_pos ..).ne')).smul
      (.matrix (fun i j => (w.apply i).mul (w.apply j)))
  period x := by
    rw [photon, velocity, omega, (sin_period _).1, (sin_period _).2, sigma, (impact_loop z).period]; rfl

/-- Test matrices for the two angular integrals, with radial
moment order n=0 or 1. The second test pairs with launch moment
around rp, not around pitch. -/
def testC (n : ℕ) (z : KV 2) (θ : K) : KMat 3 3 :=
  if n = 0 then 0 else cosh (length z θ) • photon z θ

def testB (V : Vega P) (n : ℕ) (z : KV 2) (θ : K) : KMat 3 3 :=
  if n = 0 then photon z θ
  else (V.c (impact z θ)) • photon z θ - (V.c (impact z θ) - rp) • testC n z θ

lemma oracle_eq (V : Vega P) (p n z) :
    oracle V p n z = ∫ᶻ θ in 0..τ,
      p.1 (θ, impact z θ) • testB V n z θ + p.2 (θ, impact z θ) • testC n z θ := by
  unfold oracle
  by_cases e : n = 0
  · simp [e, Two.zeroMoment, testB, testC]
  rw [ite_eq_right e, Two.firstMoment, Two.zeroMoment, ← integralZ_add]
  apply integralZ_congr'; intro θ _
  simp only [testB, testC, ite_eq_right e, Pi.sub_apply, Pi.mul_apply, delta, center]
  module

lemma test_lin (V : Vega P) {n} (hn : n ≤ 1) (z T) :
    testB V n z (V.turn T) + (T - rp) • testC n z (V.turn T) =
    (V.rad z T) ^ n • photon z (V.turn T) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [testB, testC]
  simp [testB, testC, Vega.rad]
  module

/-- Predicted integrand in mixed coordinates (density after
changing radial variable). -/
def expected (V : Vega P) (p : Pair) (n : ℕ) (z : KV 2) (T : K) :=
  ((V.rad z T) ^ n * energy V p (T, impact z (V.turn T))) • ((3 : K) • photon z (V.turn T))

lemma loopC (n z) : Loop (testC n z) := by
  unfold testC
  by_cases e : n = 0
  · simp only [ite_eq_left e]
    exact ⟨.const _, fun _ => rfl⟩
  simp only [ite_eq_right e]
  exact ⟨(cosh_loop z).lifts.smul (photon_loop z).lifts, fun x => by
    rw [(cosh_loop z).period, (photon_loop z).period]⟩

lemma Sky.loopB (H : Sky V r g) (n z) : Loop (testB V n z) := by
  unfold testB
  by_cases e : n = 0
  · simp only [ite_eq_left e]; exact photon_loop z
  simp only [ite_eq_right e]
  have l := (impact_loop z).lifts.post H.sun.pitch.lifts
  exact ⟨(l.smul (photon_loop z).lifts).sub ((l.sub (.const _)).smul (loopC n z).lifts), fun x => by
    rw [(impact_loop z).period, (photon_loop z).period, (loopC n z).period]⟩

lemma Sky.oracle_expected [ElemTheory] [ArcTheory] [IntegrationTheory] (H : Sky V r g)
    {p : Pair} {n z} (hp : Thrum P.T k p) (hn : n ≤ 1) (hz : z ∈ disk P) :
    oracle V p n z = integralZ (boxZ (low P) (high P)) (expected V p n z) := by
  rw [oracle_eq, ← H.wind H.T_pos.le hp (impact_loop z) (H.loopB n z) (loopC n z) (H.impact_le hz)]
  apply integralZ_congr'
  intro T _
  rw [expected, test_lin V hn, smul_smul, smul_smul]
  congr 1; ring

lemma lift_turn (V : Vega P) : Lifts V.turn := (LiftsOn.const _).mul (LiftsOn.id.sub (.const _))

lemma Sky.lift_rad (H : Sky V r g) (z) : Lifts (V.rad z) :=
  let l := lift_turn V
  let c := (l.post (impact_loop z).lifts).post H.sun.pitch.lifts
  c.add ((LiftsOn.id.sub c).mul (l.post (cosh_loop z).lifts))

lemma Sky.lift_expected [ElemTheory] [ArcTheory] (H : Sky V r g)
    {p : Pair} (hp : Thrum P.T k p) (n z) : Lifts (expected V p n z) :=
  let l := lift_turn V
  (((H.lift_rad z).pow n).mul ((LiftsOn.id.pair
    (l.post (impact_loop z).lifts)).post (H.energy_reg H.T_pos.le hp).lifts)).smul
    ((LiftsOn.const _).smul (l.post (photon_loop z).lifts))

lemma spin_ω (t θ) : omega (θ + t) = spin t (omega θ) := by
  simp [add_comm θ t, spin, omega, K.cos_add, K.sin_add]

lemma spin_normal (t θ) : normal (θ + t) = spin t (normal θ) := by
  simp [add_comm θ t, spin, normal, K.cos_add, K.sin_add]
  constructor <;> ring

lemma spin_impact (t θ z) : impact (spin t z) (θ + t) = impact z θ := by
  rw [impact, spin_normal, spin_dot]; rfl

variable [AxK.Theory]

lemma spin_photon (t θ z) : photon (spin t z) (θ + t) = swing (turn3 t) (photon z θ) := by
  rw [photon, photon, map_smul, swing_rank]
  simp only [velocity, turn_vec, spin_ω, sigma, den, spin_dot, spin_impact, spin_smul]

lemma spin_B (V : Vega P) (n t θ z) :
    testB V n (spin t z) (θ + t) = swing (turn3 t) (testB V n z θ) := by
  have l : length (spin t z) (θ + t) = length z θ := by
    rw [length, spin_ω, spin_dot, spin_impact]; rfl
  by_cases e : n = 0 <;> simp [testB, testC, e, spin_photon, l, spin_impact]

lemma Sky.axial [IntegrationTheory] (H : Sky V r g) (h) : Axial (oracle V (opening h)) := by
  intro n _ t z
  simp only [oracle_eq, opening, zero_smul, add_zero]
  have l : Loop (fun θ => mon h • testB V n (spin t z) θ) :=
    let b := H.loopB n (spin t z)
    ⟨(LiftsOn.const _).smul b.lifts, fun θ => by rw [b.period]⟩
  rw [← l.shift t, map_integralZ]
  exact integralZ_congr' (fun θ _ => by rw [spin_B, map_smul])

end Path

/-!
Geometry of the prediction and control of the decoding chart.
-/

section Model

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {x : X}
variable {z : X → KV 2} {θ T : X → K}

lemma fair_id (p : Price 0 x) : FairZ 0 x (fun y => y) := FairZ.id le_rfl (by rwa [neg_zero])

omit [Module K X] [Cart X] in
lemma fair_mul (f : FairZ 0 x θ) (g : FairZ 0 x T) : FairZ 0 x (fun y => θ y * T y) := by
  simpa using f.mul g

omit [Module K X] [Cart X] in
lemma Sky.fair_turn (H : Sky V r g) (p : FairZ 0 x T) : FairZ 0 x (fun y => V.turn (T y)) :=
  fair_mul (.const₀ H.sun.Q_price) (p.sub (.const₀ (by unfold rp; zprice [])))

variable [ArcTheory]

lemma fair_maps {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {f : X → Y} (h : FairZ 0 x f) (ht : 0 ≤ t) : Set.MapsTo f (disc t x) (disc t (f x)) := by
  simpa using h.mapsTo (q := t) (by rwa [neg_zero])

variable [ElemTheory]

lemma fair_impact (p : FairZ 0 x z) (q : FairZ 0 x θ) : FairZ 0 x (fun y => impact (z y) (θ y)) := by
  have n : FairZ (2 * 0) x (fun y => normal (θ y)) := by
    apply FairZ.pi'; intro i; fin_cases i
    · exact q.sin.neg
    · exact q.cos
  simpa [impact] using p.dot n

lemma fair_length (p : FairZ 0 x z) (q : FairZ 0 x θ) : FairZ 0 x (fun y => length (z y) (θ y)) := by
  have w : FairZ (2 * 0) x (fun y => omega (θ y)) := by
    apply FairZ.pi'; intro i; fin_cases i
    · exact q.cos
    · exact q.sin
  have i := (fair_impact p q).pow 2
  rw [mul_zero] at i
  have d := (FairZ.one.add i).sqrt (q := 0) (by zprice +sign [])
  have v := (p.dot w).div d (q := 0) (by zprice +sign [])
  unfold length Two.factor
  simpa using v.post₀ (hol_arctan _) Price.arctan

lemma fair_exp (q : FairZ 0 x θ) (d : ∀ y, θ y ≤ K.real (Real.pi / 2)) :
    FairZ 0 x (fun y => K.exp (θ y)) where
  nonneg := le_rfl
  hol := (hol_exp ((ExpOK.real _).of_le (d x))).comp q.hol (fair_maps q le_rfl)
  bound y _ := by rw [neg_zero]; exact exp_size (d y)

lemma fair_cosh (p : FairZ 0 x z) (q : FairZ 0 x θ) :
    FairZ 0 x (fun y => cosh (length (z y) (θ y))) := by
  have l := fair_length p q
  unfold cosh; simp only [div_eq_mul_inv]
  exact fair_mul ((fair_exp l (fun _ => (le_abs_self _).trans (length_size ..))).add
    (fair_exp l.neg (fun _ => (neg_le_abs _).trans (length_size ..)))) (.const₀ (by zprice []))

lemma Sky.fair_rad (H : Sky V r g) (p : FairZ 0 x z) (t : FairZ 0 x T) :
    FairZ 0 x (fun y => V.rad (z y) (T y)) := by
  have q := H.fair_turn t
  have c := (fair_impact p q).post₀ (H.sun.pitch.hol _) H.sun.pitch.price
  rw [mul_zero] at c
  exact c.add (fair_mul (t.sub c) (fair_cosh p q))

end

/-- Radial substitution as a function on mixed coordinates. -/
def reach (V : Vega P) (y : KV 4) := V.rad (q y) (y 3)

def toChart (V : Vega P) (y : KV 4) := pt (y 0) (q y) (3 + P.s * reach V y)

def decode (V : Vega P) (b : Bool) (y : KV 4) := V.label b (V.point b y)

def slope (V : Vega P) (z : KV 2) (T : K) := difZ (V.rad z) T 1

variable {y : KV 4} {z : KV 2} {T : K}

lemma fair_q (p : Price 0 y) : FairZ 0 y q := .pi' (fun i => (fair_id p).apply i.castSucc.succ)

namespace Sky
variable (H : Sky V r g)

include H

variable [ArcTheory] [ElemTheory]

lemma hol_rad (p : Price 0 z) (t : Price 0 T) : Hol (V.rad z) (disc 0 T) :=
  (H.fair_rad (.const₀ p) (fair_id t)).hol

lemma lift_slope [TransferTheory] [FilterTheory] (p : Price 0 z)
    {U : Set K} (u : ∀ T ∈ U, Price 0 T) : LiftsOn (slope V z) U :=
  LiftsOn.difZ_family (f := fun _ => V.rad z)
    (LiftsOn.id.snd.post (H.lift_rad z)) (fun _ e => H.hol_rad p (u _ e)) .id (.const 1)

lemma fair_predict (p : Price 0 y) : FairZ 0 y V.predict := by
  have t := (fair_id p).apply 3
  have w := H.fair_turn t
  have l := fair_length (fair_q p) w
  apply FairZ.pi'; intro i; fin_cases i
  · exact fair_mul (.const₀ (by zprice [])) (((fair_id p).apply 0).sub l)
  · exact t
  · exact fair_impact (fair_q p) w
  · exact fair_mul (.const₀ (by zprice [])) l

lemma fair_reach (p : Price 0 y) : FairZ 0 y (reach V) :=
  H.fair_rad (fair_q p) ((fair_id p).apply 3)

lemma reach_price (p : Price 0 y) : Price 0 (reach V y) := by simpa using (H.fair_reach p).price

lemma fair_chart (p : Price 0 y) : FairZ 0 y (toChart V) := by
  apply FairZ.pi'; intro i; fin_cases i
  · exact (fair_id p).apply 0
  · exact (fair_id p).apply 1
  · exact (fair_id p).apply 2
  · exact (FairZ.const₀ (by zprice [])).add (fair_mul (.const₀ H.s_tiny.price) (H.fair_reach p))

lemma chart_pos (p : Price 0 y) : 0 < toChart V y 3 := H.pt_pos (H.reach_price p)

variable [Polaris.Book]

omit [ArcTheory] [ElemTheory] in
lemma R_here (b t z) {R} (e : Price 0 R) : P.R (P.here b t z R) = R := by
  rw [Pier.R, Pier.here, Book.srad_embed, pt_3, add_sub_cancel_left, mul_div_cancel_left₀ _ H.s_pos.ne']
  exact (H.pt_pos e).le

lemma R_point (b) (p : Price 0 y) : P.R (V.point b y) = reach V y := H.R_here b _ _ (H.reach_price p)

lemma hol_point (b) (p : Price 0 y) : Hol (V.point b) (disc 0 y) :=
  (Book.hol_embed b _).comp (H.fair_chart p).hol (fair_maps (H.fair_chart p) le_rfl)

lemma point_maps (b) (p : Price 0 y) :
    Set.MapsTo (V.point b) (disc r.w y) (P.box r.w (V.point b y)) := by
  intro y' e
  constructor
  · have f := H.fair_chart p
    obtain ⟨_, h, hp⟩ := fair_maps f H.w_pos.le e
    exact (Book.price_embed_sub b (by simpa using f.price.apply 3) hp).high h
  · have d := (e : High r.w _).mono H.w_pos.le
    have p' : Price 0 y' := by zprice [p, d]
    rw [H.R_point b p, H.R_point b p']
    exact fair_maps (H.fair_reach p) H.w_pos.le e

lemma hol_decode (b) (p : Price 0 y) (e : y ∈ test P) :
    Hol (decode V b) (disc r.w y) :=
  (H.sun.wide (H.sun.fits b e).1).comp ((H.hol_point b p).mono (fun _ e => (e : High _ _).mono H.w_pos.le))
    (H.point_maps b p)

end Sky

/-- Where we'll do the chart and Jacobian calculation. -/
structure Focus (P : Pier) (y : KV 4) : Prop where
  price : Price 0 y
  disk : q y ∈ Pairs.disk P
  area : disc 0 y ⊆ test P

lemma Focus.here (e : Focus P y) : y ∈ test P := e.area mem_disc_self

lemma Focus.qPrice (e : Focus P y) : Price 0 (q y) := fun _ => e.price.apply _

namespace Sky
variable (H : Sky V r g)

include H

lemma low_high : low P ≤ high P := by unfold low high; linarith only [H.ep_pos]

lemma launch_price (m : T ∈ Set.Icc (low P) (high P)) : Price 0 T := by
  obtain ⟨lo, hi⟩ := m; unfold low high rp at *
  zprice +sign [lo, hi, H.ep_exact]

lemma focus [ArcTheory] (e : z ∈ disk P) (m : T ∈ Set.Icc (low P) (high P)) : Focus P (pt 0 z T) := by
  have p : Price 0 (pt 0 z T) := by
    intro i; fin_cases i
    · exact .zero
    · exact (H.disk_cost e).apply 0
    · exact (H.disk_cost e).apply 1
    · exact H.launch_price m
  refine ⟨p, by rwa [q_pt], fun y d => ⟨?_, ?_⟩⟩
  · have f := (fair_q p).dot (fair_q p)
    rw [add_zero] at f
    have n := fair_maps f le_rfl d
    rw [q_pt] at n
    have lp : Low 0 (0.001 * P.p ^ 2) := by zprice [H.p_exact]
    have pos := H.p_pos
    have w := (abs_lt.mp (tiny n lp (by positivity))).2
    change _ ≤ (0.27 * P.p) ^ 2 at e
    change _ ≤ (0.28 * P.p) ^ 2
    linarith only [e, w, sq_nonneg P.p]
  · have n : High 0 (y 3 - T) := (d : High 0 _).apply 3
    have pos := H.ep_pos
    have lp : Low 0 (0.02 * P.ep) := by zprice [H.ep_exact]
    obtain ⟨l, r⟩ := abs_lt.mp (tiny n lp (by positivity))
    unfold low high at m
    exact abs_le.mpr (by constructor <;> linarith only [l, r, m.1, m.2])

end Sky

def axis (i : Fin 4) : KV 4 := Pi.single i 1

lemma axis_price (i) : Price 0 (axis i) := by
  intro j
  rw [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable [Cal.ZoomTheory] {f : KV 4 → KV 4}

lemma jac_entry (h : HolAt f y) (i j) : Jac f y i j = difZ f y (axis j) i :=
  ((niceV_zoom.mpr h).difZ_D j i).symm

variable [ArcTheory]

lemma jac_vec (h : HolAt f y) (x) : Jac f y *ᵥ x = difZ f y x := by
  have e : x = ∑ j, x j • axis j := by
    funext i; simp [Finset.sum_apply, axis, Pi.single_apply]
  conv_rhs =>
    rw [e, h.difZ_dir_sum]
    arg 2; ext j; rw [h.difZ_dir_smul]
  funext i; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [jac_entry h, mul_comm]; rfl

namespace Sky
variable (H : Sky V r g)

include H
variable [ElemTheory]

lemma jac_predict_price (p : Price 0 y) : Price 0 (Jac V.predict y) := by
  have f := H.fair_predict p
  intro i j; rw [jac_entry f.holAt]
  simpa using (f.price_difZ (axis_price j)).apply i

variable [Polaris.Book]

omit [Cal.ZoomTheory] in
lemma decodeAt (e : Focus P y) (b) : HolAt (decode V b) y := ⟨_, H.hol_decode b e.price e.here⟩

/-- The true decoded Jacobian tracks the prediction. -/
lemma jac_decode_close (e : Focus P y) (b) :
    Price (r.model - P.T) (Jac (decode V b) y - Jac V.predict y) := by
  have s : disc r.w y ⊆ disc 0 y := fun _ d => (d : High _ _).mono H.w_pos.le
  have f := H.fair_predict e.price
  have j := (H.hol_decode b e.price e.here).sub (f.hol.mono s)
  have atD := H.decodeAt e b
  intro i l; rw [Matrix.sub_apply, jac_entry atD, jac_entry f.holAt, ← Pi.sub_apply, ← atD.difZ_sub f.holAt]
  exact ((j.price_difZ_disc (fun _ d => H.sun.target b (e.area (s d))) mem_disc_self
    (axis_price l)).apply i).mono (by linarith only [H.wider])

end Sky

end Model

/-!
The determinant and longitudinal column of the prediction. Use
directions keeping the fourth coordinate fixed: hence fixed angle.
Along ω, impact is constant; arclength pace = along-velocity / σ.
So the velocity (with time component 1) maps to √3 times the
last axis in predicted labels.
-/

section Ratio

def forward (z : KV 2) (θ : K) := pt 1 (sigma z θ • omega θ) 0

def across (θ : K) := pt 0 (normal θ) 0

lemma top_forward (z θ) : top (forward z θ) = velocity z θ := top_pt ..

/-- Columns, with change of basis in the domain. -/
def bank (x y z w : KV 4) : KMat 4 4 := Matrix.of fun i => ![x i, y i, z i, w i]

lemma bank_mul (A : KMat 4 4) (x y z w) :
    A * bank x y z w = bank (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) (A *ᵥ w) := by
  ext i j; fin_cases j <;> rfl

lemma bank_det {x : KV 4} (h : x 1 = 0) (h' : x 2 = 0) (h'' : x 3 = 0) (y z w) :
    (bank x y z w).det = x 0 * (y 1 * z 2 * w 3 - y 1 * w 2 * z 3 - z 1 * y 2 * w 3
        + z 1 * w 2 * y 3 + w 1 * y 2 * z 3 - w 1 * z 2 * y 3) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [bank, h, h', h'']
  rw [Matrix.det_fin_three]
  exact .inl rfl

-- A basis adapted to angle and impact.

lemma det_axes (z θ) :
    (bank (axis 0) (axis 3) (across θ) (forward z θ)).det = -sigma z θ := by
  rw [bank_det (x := axis 0) (by simp [axis]) (by simp [axis]) (by simp [axis])]
  simp [axis, across, forward, pt, normal, omega]
  linear_combination -(sigma z θ) * K.sin_sq_add_cos_sq θ

lemma root_prod : K.sqrt 27 * K.sqrt 3 = 9 := by
  rw [← K.sqrt_mul (by norm_num), show (27 : K) * 3 = 9 ^ 2 by norm_num, K.sqrt_sq (by norm_num)]

-- Image basis; drift entries not needed.

lemma det_axes_out {y z : KV 4} (e : y 1 = 1) (f : z 1 = 0) (g : z 2 = 1) :
    (bank (K.sqrt 27 • axis 0) y z (K.sqrt 3 • axis 3)).det = 9 := by
  rw [bank_det] <;> simp [axis, e, f, g, root_prod]

def wheel (V : Vega P) (y : KV 4) := V.turn (y 3)

def secant (V : Vega P) (y : KV 4) := sigma (q y) (wheel V y)

variable {y v : KV 4}

section
variable (V : Vega P) (hv : v 3 = 0)

include hv

lemma dif_turn : HasDifZ (wheel V) y v 0 := by
  have d : HasDifZ (fun y : KV 4 => y 3) y v 0 := hv ▸ (HasDifZ.id (x := y) (v := v)).apply 3
  unfold wheel Vega.turn
  simpa using (HasDifZ.const V.Q).mul (d.sub (.const rp))

omit hv in
lemma dif_q : HasDifZ q y v (q v) :=
  hasDifZ_pi_iff.mpr (fun i => (HasDifZ.id (x := y) (v := v)).apply i.castSucc.succ)

variable [ElemTheory]

lemma dif_impact : HasDifZ (fun y => impact (q y) (wheel V y)) y v (impact (q v) (wheel V y)) := by
  have d := dif_turn (y := y) V hv
  have n : HasDifZ (fun y => normal (wheel V y)) y v 0 := by
    apply hasDifZ_pi_iff.mpr; intro i
    fin_cases i
    · simpa [normal] using d.sin.neg
    · simpa [normal] using d.cos
  unfold impact
  simpa only [dotProduct_zero, add_zero] using dif_q.dotZ n

lemma dif_along : HasDifZ (fun y => q y ⬝ᵥ omega (wheel V y)) y v (q v ⬝ᵥ omega (wheel V y)) := by
  have d := dif_turn (y := y) V hv
  have n : HasDifZ (fun y => omega (wheel V y)) y v 0 := by
    apply hasDifZ_pi_iff.mpr; intro i
    fin_cases i
    · simpa [omega] using d.cos
    · simpa [omega] using d.sin
  simpa only [dotProduct_zero, add_zero] using dif_q.dotZ n

omit hv [ElemTheory] in
lemma pace (z θ a) :
    (a * Two.factor (impact z θ) - (z ⬝ᵥ omega θ) * 0) / (Two.factor (impact z θ)) ^ 2 /
      (1 + ((z ⬝ᵥ omega θ) / Two.factor (impact z θ)) ^ 2) = a / sigma z θ := by
  have p := factor_pos₂ (impact z θ)
  have d : Two.factor (impact z θ) ^ 2 + (z ⬝ᵥ omega θ) ^ 2 = den z := by
    rw [factor_sq₂, den, ← orth_proj z θ]; ring
  simp only [mul_zero, sub_zero, sigma]
  field_simp
  rw [d, mul_div_cancel_right₀ _ (one_pos.trans_le (den_bound z)).ne']

variable [ArcTheory]

lemma dif_length (e : impact (q v) (wheel V y) = 0) :
    HasDifZ (fun y => length (q y) (wheel V y)) y v ((q v ⬝ᵥ omega (wheel V y)) / secant V y) := by
  have i := dif_impact (y := y) V hv
  rw [e] at i
  have f : HasDifZ (fun y => Two.factor (impact (q y) (wheel V y))) y v 0 := by
    unfold Two.factor
    simpa using ((HasDifZ.const 1).add (i.pow 2)).sqrt (by positivity)
  rw [secant, ← pace]
  exact ((dif_along V hv).div f (factor_pos₂ _).ne').arctan

lemma dif_axial (e : impact (q v) (wheel V y) = 0) {s}
    (d : (q v ⬝ᵥ omega (wheel V y)) / secant V y = s) :
    HasDifZ V.predict y v (vec4 (K.sqrt 27 * (v 0 - s)) 0 0 (K.sqrt 3 * s)) := by
  have l := dif_length V hv e
  rw [d] at l
  have h := HasDifZ.id (x := y) (v := v)
  apply hasDifZ_pi_iff.mpr; intro i
  fin_cases i
  · simpa [Vega.predict, wheel] using (HasDifZ.const (K.sqrt 27)).mul ((h.apply 0).sub l)
  · simpa [Vega.predict, hv] using h.apply 3
  · have a := dif_impact (y := y) V hv
    rw [e] at a
    exact a
  · simpa [Vega.predict, wheel] using (HasDifZ.const (K.sqrt 3)).mul l

end

def traceRay (V : Vega P) (y : KV 4) := forward (q y) (wheel V y)

lemma secant_pos (V : Vega P) (y) : 0 < secant V y := sigma_pos ..

variable [Cal.ZoomTheory] [ArcTheory]

lemma jac_dif {f : KV 4 → KV 4} (h : HolAt f y) (v) : HasDifZ f y v (Jac f y *ᵥ v) := by
  rw [jac_vec h]; exact h.hasDifZ _

namespace Sky
variable [ElemTheory] (H : Sky V r g) (p : Price 0 y)

include H p

lemma jac_ray : Jac V.predict y *ᵥ traceRay V y = K.sqrt 3 • axis 3 := by
  refine ((jac_dif (H.fair_predict p).holAt _).uniq
    (dif_axial V (v := traceRay V y) rfl ?_ (s := 1) ?_)).trans ?_
  · rw [traceRay, forward, q_pt, impact, smul_dotProduct, orth_axes, smul_zero]
  · rw [traceRay, forward, q_pt, smul_dotProduct, orth_ω, smul_eq_mul, mul_one, secant,
        div_self (sigma_pos ..).ne']
  · ext i; fin_cases i <;> simp [traceRay, forward, axis]

lemma jac_time : Jac V.predict y *ᵥ axis 0 = K.sqrt 27 • axis 0 := by
  have q0 : q (axis 0) = 0 := by ext i; fin_cases i <;> simp [q, axis]
  refine ((jac_dif (H.fair_predict p).holAt _).uniq
    (dif_axial V (v := axis 0) (by simp [axis]) ?_ (s := 0) ?_)).trans ?_
  · rw [q0, impact, zero_dotProduct]
  · rw [q0, zero_dotProduct, zero_div]
  · ext i; fin_cases i <;> simp [axis]

lemma jac_range (v) : (Jac V.predict y *ᵥ v) 1 = v 3 :=
  ((jac_dif (H.fair_predict p).holAt _).apply 1).uniq ((HasDifZ.id (x := y) (v := v)).apply 3)

lemma jac_across : (Jac V.predict y *ᵥ across (wheel V y)) 2 = 1 := by
  have a := dif_impact (y := y) (v := across (wheel V y)) V rfl
  refine (((jac_dif (H.fair_predict p).holAt _).apply 2).uniq a).trans ?_
  rw [across, q_pt, impact, orth_normal]

/-- Ratio for the model chart. -/
lemma det_predict : (Jac V.predict y).det = -(9 / secant V y) := by
  have d : (bank (axis 0) (axis 3) (across (wheel V y)) (traceRay V y)).det = -secant V y :=
    det_axes ..
  rw [← div_neg, eq_div_iff (neg_ne_zero.mpr (secant_pos ..).ne'), ← d, ← Matrix.det_mul,
    bank_mul, H.jac_time p, H.jac_ray p]
  exact det_axes_out (by rw [H.jac_range p]; simp [axis]) (H.jac_range p _) (H.jac_across p)

end Sky

end Ratio

/-!
Tangential density normalization. We write the predicted and true
effective photon weights in the same variables, as functions only
of decoding Jacobians. Then valuation-distance control transfers
directly.
-/

section Weight

/-- Photon output of a decoding Jacobian, in negative orientation. -/
def weight (A : KMat 4 4) : KMat 3 3 :=
  let w := top (A⁻¹ *ᵥ axis 3)
  (-A.det) • Matrix.vecMulVec w w

variable {A B : KMat 4 4}

lemma fair_det (p : Price 0 A) : FairZ 0 A (fun B => B.det) := by simpa using (fair_id p).det

section
variable [ArcTheory]

lemma fair_weight (p : Price 0 A) (d : Low 0 A.det) : FairZ 0 A weight := by
  have i := (fair_id p).matrix_inv d
  have w : FairZ 0 A (fun B => B⁻¹ *ᵥ axis 3) := by simpa using i.mulVec (FairZ.const₀ (axis_price 3))
  apply FairZ.matrix le_rfl; intro i j
  exact fair_mul (fair_det p).neg (fair_mul (w.apply i.castSucc) (w.apply j.castSucc))

lemma still_negative (p : Price 0 A) (d : Low 0 A.det) (n : A.det < 0) (m : B ∈ disc 0 A) : B.det < 0 := by
  have h : High 0 (B.det - A.det) := fair_maps (fair_det p) le_rfl m
  have e := h.abs_lt d
  rw [abs_of_neg n] at e
  linarith only [(abs_lt.mp e).2]

namespace Sky
variable [Cal.ZoomTheory] [ElemTheory] (H : Sky V r g) {y : KV 4} (e : Focus P y)

include H e

lemma low_predict : Low 0 (Jac V.predict y).det := by
  rw [H.det_predict e.price, secant]
  zprice [sigma_exact e.qPrice (wheel V y)]

lemma fair_weight_predict : FairZ 0 (Jac V.predict y) weight :=
  fair_weight (H.jac_predict_price e.price) (H.low_predict e)

lemma weight_predict :
    weight (Jac V.predict y) = (3 : K) • photon (q y) (wheel V y) := by
  have u := isUnit_iff_ne_zero.mpr (H.low_predict e).ne_zero
  have ray : velocity (q y) (wheel V y) = K.sqrt 3 • top ((Jac V.predict y)⁻¹ *ᵥ axis 3) := by
    rw [← top_forward]
    change top (traceRay V y) = top (K.sqrt 3 • _)
    rw [← Matrix.mulVec_smul, ← H.jac_ray e.price, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ u,
      Matrix.one_mulVec]
  simp only [photon, ray, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, weight,
    H.det_predict e.price, neg_neg, secant]
  congr 1
  rw [← sq, K.sq_sqrt (by norm_num)]
  ring

variable [Polaris.Book]

lemma jac_decode_disc (b) : Jac (decode V b) y ∈ disc 0 (Jac V.predict y) :=
  (H.jac_decode_close e b).high (sub_pos.mpr H.model_gt)

lemma decoder_sign (b) : (Jac (decode V b) y).det < 0 :=
  still_negative (H.jac_predict_price e.price) (H.low_predict e)
    (by rw [H.det_predict e.price]; exact neg_neg_of_pos (div_pos (by norm_num) (secant_pos ..)))
    (H.jac_decode_disc e b)

lemma weight_price (b) : Price 0 (weight (Jac (decode V b) y)) := by
  simpa using (H.fair_weight_predict e).bound _ (H.jac_decode_disc e b)

lemma weight_error (b) :
    Price (r.model - P.T) (weight (Jac (decode V b) y) - (3 : K) • photon (q y) (wheel V y)) := by
  rw [← H.weight_predict e]
  simpa using (H.fair_weight_predict e).price_sub (H.jac_decode_disc e b) (H.jac_decode_close e b)

end Sky

end

lemma triangular (h : ∀ v, top (A *ᵥ v) = top v) : A.det = A 3 3 := by
  have f (i : Fin 4) (l : i < 3) (j) : A i j = if i = j then 1 else 0 := by
    have s := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at s
    exact (congrFun s ⟨i, l⟩).trans (Pi.single_apply _ _ _)
  have one (i) (l : i < 3) : A i i = 1 := by rw [f _ l, ite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular, Fin.prod_univ_four, one 0 (by decide), one 1 (by decide),
    one 2 (by decide), one_mul, one_mul, one_mul]
  intro i j l
  change i < j at l
  rw [f _ (by omega), ite_eq_right l.ne]

/-- Scaling from rescaled launch labels to actual chart parameters. -/
def scaling (s : K) : KMat 4 4 := Matrix.diagonal ![1, s, 1, 1]

lemma scaling_addr (V : Vega P) (b y) : scaling P.s *ᵥ decode V b y = V.addr b (V.point b y) := by
  ext i; fin_cases i <;> simp [scaling, Matrix.mulVec_diagonal, Vega.addr, decode]

lemma scaling_axis (s) : scaling s *ᵥ axis 3 = axis 3 := by
  ext i; fin_cases i <;> simp [scaling, Matrix.mulVec_diagonal, axis]

lemma det_scaling (s) : (scaling s).det = s := by simp [scaling, Fin.prod_univ_four]

/-- The Jacobian chain comparing the two ways of going from
mixed coordinates to Cartesian. A sends to labels; scaling then F
(ray chart derivative) sends to Cartesian. J sends to spherical
chart inputs; D goes from there to Cartesian. -/
structure Chain (F D J A : KMat 4 4) (s d : K) : Prop where
  regular : F.det ≠ 0
  visible : D.det ≠ 0
  orientation : A.det < 0
  square : F * (scaling s * A) = D * J
  fixed v : top (J *ᵥ v) = top v
  slope : J 3 3 = s * d
  mono : 0 < d
  spin : 0 < s

namespace Chain
variable {F D J : KMat 4 4} {s d : K} (c : Chain F D J A s d)

include c

lemma density : d * |D.det| * |F.det|⁻¹ = -A.det := by
  rw [← div_eq_mul_inv, div_eq_iff (abs_ne_zero.mpr c.regular)]
  apply mul_left_cancel₀ c.spin.ne'
  calc
    _ = |(D * J).det| := by
      rw [Matrix.det_mul, triangular c.fixed, c.slope, abs_mul, abs_of_pos (mul_pos c.spin c.mono)]
      ring
    _ = _ := by
      rw [← c.square, Matrix.det_mul, Matrix.det_mul, det_scaling, abs_mul, abs_mul,
        abs_of_pos c.spin, abs_of_neg c.orientation]
      ring

lemma direction : top (D⁻¹ *ᵥ F.col 3) = top (A⁻¹ *ᵥ axis 3) := by
  let v := A⁻¹ *ᵥ axis 3
  have av : A *ᵥ v = axis 3 := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
    exact isUnit_iff_ne_zero.mpr c.orientation.ne
  have l : D *ᵥ J *ᵥ v = F.col 3 := by
    rw [Matrix.mulVec_mulVec, ← c.square, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, av,
      scaling_axis, axis, Matrix.mulVec_single_one]
  rw [← l, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul, Matrix.one_mulVec, c.fixed]
  exact isUnit_iff_ne_zero.mpr c.visible

lemma rule :
    d • front (|D.det| • swing D⁻¹ (|F.det|⁻¹ • Matrix.vecMulVec (F.col 3) (F.col 3)))
    = weight A := by
  rw [map_smul, map_smul, swing_rank, map_smul, front_rank, c.direction, smul_smul d, smul_smul, c.density]
  rfl

end Chain

variable [Cal.ZoomTheory] [ArcTheory]

lemma jac_comp_dif {X : Type} [Add X] [SMul K X]
    {f : KV 4 → KV 4} {g : X → KV 4} {x v : X} {a}
    (hf : HolAt f (g x)) (hg : HasDifZ g x v a) : HasDifZ (fun x => f (g x)) x v (Jac f (g x) *ᵥ a) := by
  rw [jac_vec hf]; exact hf.hasDifZ_comp hg

namespace Sky
variable [ElemTheory] (H : Sky V r g) {y : KV 4} (e : Focus P y)

include H e

lemma chart_slope :
    Jac (toChart V) y 3 3 = P.s * slope V (q y) (y 3) := by
  have d : HasDifZ (pt (y 0) (q y)) (y 3) 1 (axis 3) := by
    apply hasDifZ_pi_iff.mpr; intro i; fin_cases i <;> simp [pt, axis]
    · exact .const _
    · exact .const _
    · exact .const _
    · exact .id
  have f : HolAt (toChart V) (pt (y 0) (q y) (y 3)) := by
    rw [pt_q]; exact (H.fair_chart e.price).holAt
  have a := (jac_comp_dif f d).apply 3
  rw [pt_q, axis, Matrix.mulVec_single_one] at a
  refine a.uniq ?_
  have h : HolAt (V.rad (q y)) (y 3) := ⟨_, H.hol_rad e.qPrice (e.price.apply 3)⟩
  simpa [toChart, reach, slope] using
    (HasDifZ.const 3).add ((HasDifZ.const P.s).mul (h.hasDifZ 1))

lemma fixed_chart (v) :
    top (Jac (toChart V) y *ᵥ v) = top v := by
  funext i; unfold top
  apply ((jac_dif (H.fair_chart e.price).holAt v).apply i.castSucc).uniq
  have h := (HasDifZ.id (x := y) (v := v)).apply i.castSucc
  fin_cases i <;> exact h

variable [Polaris.Book]

lemma chain (b) :
    Chain
      (Jac (V.pos b) (V.addr b (V.point b y)))
      (Jac (embed b) (toChart V y))
      (Jac (toChart V) y)
      (Jac (decode V b) y)
      P.s (slope V (q y) (y 3)) where
  regular := (H.sun.chart (H.sun.fits b e.here)).det_ne
  visible := embed_det b (H.chart_pos e.price)
  orientation := H.decoder_sign e b
  spin := H.s_pos
  slope := H.chart_slope e
  fixed := H.fixed_chart e
  mono := H.sun.mono e.here
  square := by
    have f := niceV_zoom.mp (H.sun.chart (H.sun.fits b e.here)).nice
    have d : HolAt (embed b) (toChart V y) := ⟨_, Book.hol_embed ..⟩
    apply Matrix.ext_of_mulVec_single; intro i
    simp only [← Matrix.mulVec_mulVec]
    let v := axis i
    have a : HasDifZ (fun y => V.addr b (V.point b y)) y v
        (scaling P.s *ᵥ Jac (decode V b) y *ᵥ v) := by
      simp only [← scaling_addr V b]
      exact (jac_dif (H.decodeAt e b) v).linear (scaling P.s).toLin'
    have lhs := jac_comp_dif (g := fun y => V.addr b (V.point b y)) f a
    have rhs := jac_comp_dif d (jac_dif (H.fair_chart e.price).holAt v)
    refine (lhs.congr ?_).uniq rhs
    exact ⟨_, fun _ d => H.sun.forward (H.sun.fits b (e.area d))⟩

/-- Effective photon rule for the unit ray. -/
lemma sightline (b n R) :
    slope V (q y) (y 3) • lens b n R (toChart V y) (V.ray b (V.point b y)) =
    R ^ n • weight (Jac (decode V b) y) := by
  rw [← (H.chain e b).rule, smul_comm (R ^ n)]
  rfl

end Sky

end Weight

/-!
The moment calculation, completing the ideal game.
-/

section Emit

lemma u_embed [AxK.Theory] [Polaris.Book] (b) {y} (e : 0 < y 3) :
    (u (embed b y)) ^ 2 ≤ q y ⬝ᵥ q y := by
  have c (x) : AxK.cylrad (isom b x) = AxK.cylrad x := by cases b; rfl; exact AxK.cylrad_rev x
  rw [u, Book.srad_embed b e.le, embed, c, div_pow, AxK.cylrad_sq]
  calc
    _ = (factor (q y)) ^ 2 * (q y ⬝ᵥ q y) := by
      change ((y 3 * (factor (q y) * q y 0)) ^ 2 + (y 3 * (factor (q y) * q y 1)) ^ 2) / (y 3) ^ 2 = _
      rw [dotProduct, Fin.sum_univ_two]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
      (by rw [Book.factor_sq]; exact inv_le_one_of_one_le₀ (den_bound _))

def intended (V : Vega P) (y : KV 4) : Slot := (y 3, impact (q y) (wheel V y))

namespace Sky
variable (H : Sky V r g) {s : Score} {z : KV 2} {T : K}

include H

section
variable [ElemTheory] [ArcTheory] {y : KV 4} (e : Focus P y)

include e

lemma target_power {p : Pair} (hp : Thrum P.T k p) (b) :
    Price (k + r.model - P.T) (energy V p (labels V b (V.point b y)) - energy V p (intended V y)) := by
  have h := H.sun.target b e.here
  have m : Price r.model (labels V b (V.point b y) - intended V y) :=
    (h.apply 1).pair (h.apply 2)
  have r := H.energy_reg H.T_pos.le hp
  exact (r.hol _).price_sub_disc (fun x _ => r.price x) (m.high H.model_gt) mem_disc_self m

variable [AxK.Theory] [Polaris.Book]

lemma iris_point (b) : iris P (V.point b y) = 1 := by
  apply H.iris_one
  calc
    _ ≤ 0.27 * P.p := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.p_pos.le)
      apply (u_embed b (H.chart_pos e.price)).trans
      rw [toChart, q_pt]
      exact e.disk
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) H.p_pos.le

lemma load_point (s b) :
    load V s (V.point b y) = energy V (s b) (labels V b (V.point b y)) • V.ray b (V.point b y) := by
  have w := H.sun.fits b e.here
  rw [H.load_win w, glow_win w, H.iris_point e b, one_pow, one_mul]

variable [Cal.ZoomTheory]

lemma glance_error (hp : ∀ b, Thrum P.T k (s b)) (b n) :
    Price (k + r.model - P.T)
      (slope V (q y) (y 3) • glance b (load V s) n (reach V y) (toChart V y) -
        expected V (s b) n (q y) (y 3)) := by
  rw [lens_eq, show embed b (toChart V y) = V.point b y from rfl, H.load_point e, map_smul,
      smul_comm, H.sightline e, smul_smul, mul_comm]
  let R := (reach V y) ^ n
  have rp : Price 0 R := by simpa using (H.reach_price e.price).pow n
  let a := energy V (s b) (intended V y)
  have ap : Price k a := (H.energy_reg H.T_pos.le (hp b)).price _
  apply Price.sub_trans (b := (R * a) • weight (Jac (decode V b) y))
  · change Price _ ((R * _) • _ - _)
    rw [← sub_smul, ← mul_sub]
    exact ((rp.mul (H.target_power e (hp b) b)).smul (H.weight_price e b)).mono (by simp)
  · change Price _ (_ - (R * a) • _)
    rw [← smul_sub]
    exact ((rp.mul ap).smul (H.weight_error e b)).mono (by linarith)

end

variable [ArcTheory]

lemma radius_rad (hz : z ∈ disk P) (m : T ∈ Set.Icc (low P) (high P)) :
    |V.rad z T - T| ≤ 0.01 * P.ep := by simpa using H.sun.radius (H.focus hz m).here

lemma radial_endpoints (hz : z ∈ disk P) :
    P.lowEdge ≤ V.rad z (low P) ∧ V.rad z (low P) < rp - 0.04 * P.ep ∧
    rp + 0.04 * P.ep < V.rad z (high P) ∧ V.rad z (high P) ≤ P.highEdge := by
  obtain ⟨l, l'⟩ := abs_le.mp (H.radius_rad hz ⟨le_rfl, H.low_high⟩)
  obtain ⟨u, u'⟩ := abs_le.mp (H.radius_rad hz ⟨H.low_high, le_rfl⟩)
  unfold Pier.lowEdge Pier.highEdge low high at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [l, l', u, u', H.ep_pos]

variable [Polaris.Book]

omit [ArcTheory] in
lemma view_far (s b n z) {R} (p : Price 0 R) (e : 0.04 * P.ep < |R - rp|) :
    view P b (load V s) n z R = 0 := by
  have l : load V s (embed b (atPt P z R)) = 0 := by
    by_contra h
    obtain ⟨_, a⟩ := H.active_load h
    apply e.not_ge
    rw [← H.R_here b 0 z p]
    exact a.radial
  rw [view, H.clipped p, lens_eq, l, map_zero]

/-- Actual integrand in mixed coordinates. -/
def received (V : Vega P) (s : Score) (b : Bool) (n : ℕ) (z : KV 2) (T : K) :=
  slope V z T • view P b (load V s) n z (V.rad z T)

variable [ElemTheory] [AxK.Theory]
variable (hp : ∀ b, Thrum P.T k (s b)) (hz : z ∈ disk P)

include hp hz

lemma received_error [Cal.ZoomTheory] (b n) (m : T ∈ Set.Icc (low P) (high P)) :
    Price (k + r.model - P.T) (received V s b n z T - expected V (s b) n z T) := by
  have f := H.focus hz m
  have rr : Price 0 (V.rad z T) := by simpa [reach] using H.reach_price f.price
  rw [received, view, H.clipped rr]
  simpa [toChart, reach, atPt] using H.glance_error f hp b n

variable [TransferTheory] [FilterTheory]

lemma lift_received (b n) : LiftsOn (received V s b n z) (Set.Icc (low P) (high P)) :=
  (H.lift_slope (H.disk_cost hz) (fun _ m => H.launch_price m)).smul
    (((H.lift_rad z).post (lift_view_layer P b n z (H.load_lifts H.T_pos.le hp))).mono
      (Set.subset_univ _))

variable [IntegrationTheory]

/-- Change of radial variable; both outer edges carry no load. -/
lemma moment_received (b n) :
    P.moment b (load V s) n z = integralZ (boxZ (low P) (high P)) (received V s b n z) := by
  obtain ⟨l, l', u', u⟩ := H.radial_endpoints hz
  have le : V.rad z (low P) ≤ V.rad z (high P) :=
    l'.le.trans ((by linarith only [H.ep_pos] : rp - 0.04 * P.ep ≤ rp + 0.04 * P.ep).trans u'.le)
  have lift := lift_view_layer P b n z (H.load_lifts H.T_pos.le hp)
  rw [H.moment_clip]
  refine (cut lift l u (fun R e e' => H.view_far s b n z
    (H.window_price e (e'.trans (le.trans u))) ((by linarith only [l', e'] : 0.04 * P.ep < -(R - rp)).trans_le
      (neg_le_abs _)))
    (fun R e e' => H.view_far s b n z (H.window_price (l.trans (le.trans e)) e')
      ((by linarith only [u', e] : 0.04 * P.ep < R - rp).trans_le (le_abs_self _)))).trans ?_
  have p := H.disk_cost hz
  have on := Set.uIcc_of_le H.low_high
  symm
  refine boxZ_subst (g' := slope V z) lift ((H.lift_rad z).mono (Set.subset_univ _))
    (H.lift_slope p (fun _ m => H.launch_price (on ▸ m))) ?_
  intro T m
  have m' : T ∈ Set.uIcc (low P) (high P) := Set.Ioo_subset_Icc_self m
  have h : HolAt (V.rad z) T := ⟨_, H.hol_rad p (H.launch_price (on ▸ m'))⟩
  exact h.hasDifZ _

variable [GenericTheory] [Cal.ZoomTheory]

lemma reading (b n) (hn : n ≤ 1) :
    Price (k + r.model - P.T) (P.moment b (load V s) n z - oracle V (s b) n z) := by
  rw [H.moment_received hp hz, H.oracle_expected (hp b) hn hz, ← integralZ_sub, ← zero_add (k + _ - _)]
  refine price_integralZ_finite ?_ (((H.lift_received hp hz b n).mono (fun _ m => bounds H.low_high m)).sub
    ((H.lift_expected (hp b) n z).mono (Set.subset_univ _)))
    (fun _ m => H.received_error hp hz b n (bounds H.low_high m))
  rw [boxZ_mass_k]
  exact (H.launch_price ⟨H.low_high, le_rfl⟩).sub (H.launch_price ⟨le_rfl, H.low_high⟩)

omit hp hz

lemma forecast : Forecast V r where
  axial := H.axial
  reading hp b n hn _ hz := H.reading hp hz b n hn

end Sky

end Emit

end

section
open ZoomCalc

theorem pairsTheory [ElemTheory] [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] [EE.Theory]
    [IntegrationTheory] [GenericTheory] [Polaris.Book] [Two.Theory]
    [TransferTheory] [FilterTheory] : Pairs.Theory where
  play c v :=
    let h := Sky.mk c v
    h.play h.forecast

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Pairs.Play.pairsTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play
