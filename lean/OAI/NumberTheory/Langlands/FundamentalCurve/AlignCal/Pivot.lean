module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var Matrix

/-! # The Riccati normalization

The diagonal noise decreases (`d`) under the Fisher shift. The same d gives
the trace test: probes scaled by √(d/a), degree shifted centrally. This causes
trace sector slopes to vanish *exactly*, not just at zero noise.
-/

namespace Pivot

variable (M : ModeAlg)

def d (x : Noise) : ℝ := x.val^2 - 1/4
def height (x : Noise) : ℝ := √(d x)
def scale (x : Noise) : ℝ := height x / √M.a
def shift (x : Noise) : ℝ := x.val * M.a / d x

def u (x y : Noise) : ℝ := (y.val-x.val)/(4*Matching.det x y)
def v (x y : Noise) : ℝ := height x * height y / Matching.det x y

def price (x y : Noise) (p q : ℝ) : ℝ :=
  u x y * (p^2-q^2) + v x y * p * q

theorem noise_pos (x : Noise) : 0 < x.val := lt_of_lt_of_le (by norm_num) x.property.1

theorem d_pos (x : Noise) : 0 < d x := by
  unfold d
  nlinarith [x.property.1]

theorem det_pos (x y : Noise) : 0 < Matching.det x y := by
  unfold Matching.det
  nlinarith [x.property.1, y.property.1]

theorem scale_sq (x : Noise) : scale M x ^ 2 = d x / M.a := by
  rw [scale, div_pow, Real.sq_sqrt M.a_pos.le, height, Real.sq_sqrt (d_pos x).le]

theorem shift_mul (x : Noise) : shift M x * scale M x ^ 2 = x.val := by
  rw [scale_sq, shift]
  field_simp [(d_pos x).ne', M.a_pos.ne']

def twist (w : Ctx Noise) : w.pos → ℝ := shift M ∘ w.lab
def lift (w : Ctx Noise) (z : w.pos → ℝ) : w.pos → ℝ :=
  λ i => scale M (w.lab i) * z i

variable {w w' : Ctx Noise}

def invoice (m : Matching w) (z : w.pos → ℝ) : ℝ :=
  bill M (twist M w) (m.mean M) 1 (lift M w z)

theorem invoice_zero (m : Matching w) : invoice M m 0 = 0 := by
  simp [invoice, bill_eq, lift]

theorem invoice_unit (z) : invoice M .unit z = 0 := by
  simp [invoice, bill_eq]

theorem invoice_join (m : Matching w) (m' : Matching w') (z) :
    invoice M (.join m m') z =
      invoice M m (z ∘ .inl) + invoice M m' (z ∘ .inr) :=
  bill_fromBlocks ..

theorem invoice_reindex (m : Matching w) (e : w.Iso w') (z) :
    invoice M (m.reindex e) z = invoice M m (z ∘ e.equiv) := by
  change bill M _ ((m.mean M).submatrix e.equiv.symm e.equiv.symm) _ _ = bill M _ _ _ _
  rw [bill_submatrix]
  congr 1
  · funext i; simp [twist, e.lab]
  · funext i; simp [lift, e.lab]

private theorem diag_eq (x y : Noise) :
    scale M x^2 * (-M.a / Matching.det x y * y.val) + x.val = u x y := by
  rw [scale_sq, u]
  field_simp [(det_pos x y).ne', M.a_pos.ne']
  unfold Matching.det d
  ring

private theorem off_eq (x y : Noise) :
    scale M x * scale M y * (M.a / Matching.det x y) = v x y := by
  rw [scale, scale, v, div_mul_div_comm, ← sq, Real.sq_sqrt M.a_pos.le]
  field_simp [M.a_pos.ne']

theorem det_symm (x y : Noise) : Matching.det y x = Matching.det x y := by
  unfold Matching.det; ring

theorem u_symm (x y : Noise) : u y x = -u x y := by
  unfold u; rw [det_symm x y]; ring

theorem invoice_pair (x y : Noise) (z : Unit ⊕ Unit → ℝ) :
    invoice M (.pair x y) z = price x y (z (.inl ())) (z (.inr ())) := by
  let p := z (.inl ())
  let q := z (.inr ())
  change bill M _ (Matching.pairMean M x y) 1 _ = price x y p q
  simp [bill_eq, Matching.pairMean, Fintype.sum_sum_type, lift, twist,
        theta_one, price]

  have hy := diag_eq M y x
  rw [det_symm x y, u_symm x y] at hy
  linear_combination p^2 * diag_eq M x y + q^2 * hy + p^2 * shift_mul M x +
    q^2 * shift_mul M y + p*q * off_eq M x y

open scoped Classical

/-- Trace with shift already included. -/
def traceBill (w : Ctx Noise) (g : M.Sq w.pos) (r : ℝ) : ℝ :=
  ∑ i : w.pos, bill M (twist M w) g r (Pi.single i (scale M (w.lab i)))

def speed (w : Ctx Noise) (i : w.pos) := d (w.lab i)
def gas (w : Ctx Noise) := ∑ i, (w.lab i).val

theorem traceBill_eq (w : Ctx Noise) (g : M.Sq w.pos) (r : ℝ) :
    traceBill M w g r = M.eval g (Oracle.diag M (speed w)) / M.a + gas w * r := by
  rw [traceBill, theta_eval, gas, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bill_single, twist, Function.comp_apply, shift_mul, ← pow_two, scale_sq]
  simp [Oracle.diag, diagonal_apply, mul_ite, apply_ite M.theta, speed]
  ring

theorem lift_single (w : Ctx Noise) (i : w.pos) :
    lift M w (Pi.single i 1) = Pi.single i (scale M (w.lab i)) := by
  funext j
  by_cases h : j = i <;> simp [lift, h]

theorem invoice_trace (m : Matching w) :
    ∑ i : w.pos, invoice M m (Pi.single i 1) = 0 := by
  induction m with
  | unit => simp
  | pair x y =>
    change (∑ i : Unit ⊕ Unit, _) = _
    simp [Fintype.sum_sum_type, invoice_pair, price, Pi.single_apply]
  | @join w w' m m' h h' =>
    rw [Fintype.sum_sum_type, ← add_zero (0:ℝ)]
    congr 1
    · rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [invoice_join]
      conv_rhs => rw [← add_zero (invoice ..), ← invoice_zero M m']
      congr 2 <;> funext j <;> simp [Pi.single_apply]
      split_ifs with e h' h'
      · rfl
      · exact (h' (Sum.inl.inj e)).elim
      · exact (e (congrArg _ h')).elim
      · rfl
    · rw [← h']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [invoice_join]
      conv_rhs => rw [← zero_add (invoice ..), ← invoice_zero M m]
      congr 2 <;> funext i <;> simp [Pi.single_apply]
      split_ifs with e h' h'
      · rfl
      · exact (h' (Sum.inr.inj e)).elim
      · exact (e (congrArg _ h')).elim
      · rfl
  | reindex m e h =>
    rw [← Equiv.sum_comp e.equiv, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [invoice_reindex]
    congr 1
    funext j
    simp [Pi.single_apply]

theorem traceBill_mean (m : Matching w) : traceBill M w (m.mean M) 1 = 0 := by
  simp_rw [traceBill, ← lift_single]
  exact invoice_trace M m

section Path

open Filter Topology

def center : Noise := ⟨1, by constructor <;> norm_num⟩

lemma u_center : u center center = 0 := by simp [u]

lemma v_center : v center center = 1 := by
  rw [v, height, ← pow_two, Real.sq_sqrt (d_pos center).le]
  norm_num [d, Matching.det, center]

section Continuous

variable {α : Type*} [TopologicalSpace α] {x y : α → Noise}

theorem cont_det (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => Matching.det (x t) (y t)) :=
  (hx.subtype_val.mul hy.subtype_val).sub continuous_const

theorem cont_height (hx : Continuous x) : Continuous (fun t => height (x t)) :=
  ((hx.subtype_val.pow 2).sub continuous_const).sqrt

theorem cont_u (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => u (x t) (y t)) :=
  (hy.subtype_val.sub hx.subtype_val).div (continuous_const.mul (cont_det hx hy))
    fun _ => mul_ne_zero (by norm_num) (det_pos ..).ne'

theorem cont_v (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => v (x t) (y t)) :=
  ((cont_height hx).mul (cont_height hy)).div (cont_det hx hy)
    fun _ => (det_pos ..).ne'

end Continuous

/-- Clock with slope scale ρ. -/
structure Drive where
  ρ : ℝ
  time : ℝ → Noise

structure Drive.Valid (D : Drive) : Prop where
  pos : 0 < D.ρ
  continuous : Continuous D.time
  deriv (t : ℝ) : |t| < 1 →
    HasDerivAt (fun s => (D.time s).val) (-(D.ρ * d (D.time t))) t

def clip (x : ℝ) : Noise :=
  ⟨max (7/8) (min (9/8) x), le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

def sol (t : ℝ) : Noise :=
  clip (1/2 + (max 1 (3*Real.exp t - 1))⁻¹)

theorem sol_zero : sol 0 = center := by norm_num [sol, clip, center]

theorem continuous_sol : Continuous sol := by
  have hc : Continuous clip := by unfold clip; fun_prop
  exact hc.comp (continuous_const.add ((continuous_const.max
    ((continuous_const.mul Real.continuous_exp).sub continuous_const)).inv₀
      fun _ => ne_of_gt <| lt_of_lt_of_le zero_lt_one (le_max_left ..)))

theorem deriv_sol :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun t' => (sol t').val) (-d (sol t)) t := by
  let g (t : ℝ) := 3*Real.exp t - 1
  let f (t : ℝ) := 1/2 + (g t)⁻¹
  have dg (t) : HasDerivAt g (3*Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul 3).sub_const 1
  have df (t) (h : 1 < g t) :
      HasDerivAt f (-(f t ^ 2 - 1/4)) t := by
    have h0 : g t ≠ 0 := (zero_lt_one.trans h).ne'
    convert! ((dg t).inv h0).const_add (1/2) using 1
    dsimp only [f]
    field_simp
    dsimp only [g]
    ring

  have hg0 : 1 < g 0 := by norm_num [g]
  have hg : ∀ᶠ t in 𝓝 0, 1 < g t :=
    (dg 0).continuousAt (lt_mem_nhds hg0)
  have he : ∀ᶠ t : ℝ in 𝓝 0, (sol t).val = f t := by
    have hf : ∀ᶠ t in 𝓝 0, f t ∈ Set.Icc (7/8) (9/8) :=
      (df 0 hg0).continuousAt (Icc_mem_nhds (by norm_num [f, g]) (by norm_num [f, g]))
    filter_upwards [hg, hf] with t ht hf'
    change (clip (1/2 + (max 1 (g t))⁻¹)).val = _
    rw [max_eq_right ht.le]
    change max _ (min _ (f t)) = _
    rw [min_eq_right hf'.2, max_eq_right hf'.1]
  filter_upwards [hg, he, he.eventually_nhds] with t ht he h
  rw [d, he]
  exact (df t ht).congr_of_eventuallyEq h

theorem drive_small {p : Noise → Prop} (hp : ∀ᶠ x in 𝓝 center, p x) :
    ∃ D : Drive, D.Valid ∧ ∀ t, p (D.time t) := by
  rw [←sol_zero] at hp
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp <|
    (continuous_sol.continuousAt.eventually hp).and deriv_sol
  let g (t : ℝ) := max (-1) (min 1 t)
  have hrg (t) : r * g t ∈ Metric.closedBall (0:ℝ) r := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    apply mul_le_of_le_one_right hr.le
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

  refine ⟨⟨r, fun t => sol (r*g t)⟩, ⟨hr, ?_, ?_⟩, fun t => (h (hrg t)).1⟩
  · exact continuous_sol.comp (show Continuous (fun t => r*g t) by unfold g; fun_prop)
  · intro t ht
    have dg : HasDerivAt g 1 t := by
      apply (hasDerivAt_id t).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with u hu
      simp [g, min_eq_right hu.2, max_eq_right hu.1]
    change HasDerivAt _ (-(r * d (sol (r*g t)))) t
    convert! (h (hrg t)).2.comp t (dg.const_mul r) using 1
    ring

theorem drive_small₂ {p : Noise → Noise → Prop} (hp : ∀ᶠ a : Noise × Noise in
    𝓝 (center, center), p a.1 a.2) :
    ∃ D : Drive, D.Valid ∧ ∀ t s, p (D.time t) (D.time s) := by
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨D, hD, h'⟩ := drive_small (show ∀ᶠ x in 𝓝 center, x ∈ s ∩ t from inter_mem hs ht)
  exact ⟨D, hD, fun x y => h (a := (D.time x, D.time y)) ⟨(h' x).1,(h' y).2⟩⟩

def chance (c : ℝ) (x y : Noise) : ℝ := c * Matching.det x y ^ M.a

theorem chance_pos {c} (h : 0 < c) (x y) : 0 < chance M c x y :=
  mul_pos h (Real.rpow_pos_of_pos (det_pos ..) _)

theorem cont_chance (c : ℝ) {α : Type*} [TopologicalSpace α] {x y : α → Noise}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => chance M c (x t) (y t)) :=
  continuous_const.mul <| (cont_det hx hy).rpow_const fun _ => .inr M.a_pos.le

theorem chance_deriv (c r : ℝ) (x y : ℝ → Noise)
    (hx : HasDerivAt (fun t => (x t).val) (-(r * d (x 0))) 0)
    (hy : HasDerivAt (fun t => (y t).val) (-(r * d (y 0))) 0) :
    HasDerivAt (fun t => chance M c (x t) (y t))
      (chance M c (x 0) (y 0)*(-(r*M.a*((x 0).val + (y 0).val)))) 0 := by

  have h : HasDerivAt (fun t => Matching.det (x t) (y t))
      (Matching.det (x 0) (y 0) * (-r*((x 0).val + (y 0).val))) 0 := by
    convert! (hx.mul hy).sub_const (1/4) using 1
    unfold d Matching.det
    ring
  convert! (h.rpow_const (.inr M.one_le)).const_mul c using 1
  unfold chance
  rw [Real.rpow_sub (det_pos ..), Real.rpow_one]
  field_simp [(det_pos ..).ne']

theorem center_lt {c : ℝ} (hc : 0 < c) (h : ∀ x y, chance M c x y ≤ 1) :
    chance M c center center < 1 := by
  let z : Noise := ⟨9/8, by constructor <;> norm_num⟩
  refine lt_of_lt_of_le ?_ (h z z)
  apply mul_lt_mul_of_pos_left _ hc
  apply Real.rpow_lt_rpow (det_pos ..).le _ M.a_pos
  norm_num [Matching.det, center, z]

theorem drive (c : ℝ) (hlt : chance M c center center < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : Drive, D.Valid ∧ ∀ t s,
      chance M c (D.time t) (D.time s) < 1 ∧
      |chance M c (D.time t) (D.time s) - chance M c center center| ≤ ε ∧
      |u (D.time t) (D.time s)| ≤ ε ∧ |v (D.time t) (D.time s)-1| ≤ ε := by
  have aux (f : Noise × Noise → ℝ) (hf : Continuous f) :
      ∀ᶠ a in 𝓝 (center, center), |f a - f (center, center)| ≤ ε := by
    simp only [← Real.dist_eq]
    exact hf.continuousAt (Metric.closedBall_mem_nhds _ he)
  have cf := cont_chance M c continuous_fst continuous_snd
  apply drive_small₂ (p := fun x y => chance M c x y < 1 ∧
    |chance M c x y - chance M c center center| ≤ ε ∧ |u x y| ≤ ε ∧ |v x y-1| ≤ ε)
  refine (cf.continuousAt.eventually (gt_mem_nhds hlt)).and ((aux _ cf).and ?_)
  simpa [u_center, v_center] using (aux _ (cont_u continuous_fst continuous_snd)).and
    (aux _ (cont_v continuous_fst continuous_snd))

end Path
end Pivot
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
