module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Fields

-- end internal

/-!
# Cylinder coordinates and cutoffs

Estimates for the cylinder coordinates in `Basic`. Beyond the elementary
trial-level calculus:

* `mem_patches` etc.: which patch scales can contribute?
* `pun_sym`, `back_sym`, `atPatch_sym`: coordinate symbols.
* `Climate.ham_sym`: coefficient estimates.
* `zone_spec`, `zone_sym`: cutoff family.
* `conjugacy`, `width_out_iff`: correspondence of the Hamilton fields
  with good conditioning in normalized phase. The last part and many
  intermediate results are for internal use in the propagation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance Est Price

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

/-! ## Trial identities -/

section

variable [Trial]

public theorem T_pos : 0 < T := /-impl-/
  mul_pos (Nat.cast_pos.mpr depth_pos) (Real.log_pos one_lt_freq)

public theorem c_pos : 0 < c := /-impl-/
  div_pos T_pos (pow_pos bank_pos _)

public theorem d_pos : 0 < d := /-impl-/
  inv_pos.2 (pow_pos bank_pos _)

public theorem S_pos (t : ℝ) : 0 < S t := /-impl-/
  mul_pos (pow_pos bank_pos _) (Real.cosh_pos _)

public theorem w_pos (z : X 4) : 0 < w z := /-impl-/
  inv_pos.2 (Real.cosh_pos _)

public theorem w_le (z : X 4) : w z ≤ 1 := /-impl-/
  inv_le_one_of_one_le₀ (Real.one_le_cosh _)

public theorem q_zero : q 0 = 0 := /-impl-/ by rw [q, mul_zero, Real.sinh_zero]

public theorem q_iq (t : ℝ) : q (iq t) = t := /-impl-/ by
  rw [q, iq, mul_div_cancel₀ _ T_pos.ne', Real.sinh_arsinh]

public theorem iq_q (t : ℝ) : iq (q t) = t := /-impl-/ by
  rw [iq, q, Real.arsinh_sinh, mul_div_cancel_left₀ _ T_pos.ne']

public theorem q_strictMono : StrictMono q := /-impl-/
  fun _ _ e => Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left e T_pos)

public theorem q_deriv (t : ℝ) : HasDerivAt q (c * S t) t := /-impl-/ by
  rw [c, S, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ bank_pos.ne'), mul_comm]
  exact (Real.hasDerivAt_sinh _).comp t (hasDerivAt_const_mul T)

public theorem S_deriv (t : ℝ) : HasDerivAt S (C t * S t) t := /-impl-/ by
  have e : C t * S t = bank ^ 2 * (Real.sinh (T * t) * T) := by
    rw [C, S, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']
  rw [e]
  exact ((Real.hasDerivAt_cosh _).comp t (hasDerivAt_const_mul T)).const_mul _

public theorem pun_back (x : X 4) : pun (back x) = x := /-impl-/ by
  simp only [pun, back, y, X.tail_cons, X.cons_zero, q_iq,
    smul_inv_smul₀ (S_pos _).ne', X.cons_tail]

public theorem back_pun (z : X 4) : back (pun z) = z := /-impl-/ by
  simp only [pun, back, y, X.tail_cons, X.cons_zero, iq_q,
    inv_smul_smul₀ (S_pos _).ne', X.cons_tail]

-- begin internal

variable {n : WithTop ℕ∞}

lemma q_smooth : ContDiff ℝ n q := by unfold q; fun_prop

lemma S_smooth : ContDiff ℝ n S := by unfold S; fun_prop

lemma C_smooth : ContDiff ℝ n C := by
  unfold C
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intro; exact (Real.cosh_pos _).ne')

lemma iq_smooth : ContDiff ℝ n iq := by unfold iq; fun_prop

attribute [local fun_prop] q_smooth S_smooth C_smooth iq_smooth

lemma y_smooth : ContDiff ℝ n y := by unfold y; fun_prop

lemma pun_smooth : ContDiff ℝ n pun := by unfold pun y; fun_prop

lemma back_smooth : ContDiff ℝ n back := by
  unfold back; dsimp only
  fun_prop (disch := intro; exact (S_pos _).ne')

lemma u_cont : Continuous u :=
  (continuous_len.comp (@pun_smooth _ 1).continuous).div
    ((@S_smooth _ 1).continuous.comp (continuous_apply 0))
    (fun _ => (S_pos _).ne')

lemma Large.u_pos {z : X 4} (h : Large z) : 0 < u z :=
  lt_of_lt_of_le (inv_pos.2 (pow_pos bank_pos _)) h.safe

-- end internal

public theorem pun_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) pun := /-impl-/ pun_smooth

public theorem back_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) back := /-impl-/ back_smooth

public theorem fderiv_pun (z v : X 4) :
    fderiv ℝ pun z v = S (z 0) • X.cons (c * v 0) (v.tail + (C (z 0) * v 0) • z.tail) := /-impl-/ by
  have ht := (Moves.id z v).apply 0
  have h := (ht.deriv (q_deriv _)).cons ((ht.deriv (S_deriv _)).smul (Moves.id z v).tail)
  refine h.velocity.trans ?_
  rw [← X.cons_smul, smul_add, smul_smul]
  simp only [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

public theorem Region.large {z : X 4} (h : Region z) : Large z := /-impl-/ by
  have e : (1 : ℝ) ≤ 2.5 := by price
  exact ⟨h.time.trans e, h.space.trans e, (inv_anti₀ (pow_pos bank_pos _)
    (pow_le_pow_right₀ one_le_bank (by decide : 8 ≤ 10))).trans h.safe⟩

public theorem Large.ne {z : X 4} (h : Large z) : pun z ≠ 0 := /-impl-/
  len_pos.mp ((div_pos_iff_of_pos_right (S_pos _)).mp h.u_pos)

public theorem Large.norm_le {z : X 4} (h : Large z) : ‖z‖ ≤ 2.5 := /-impl-/ by
  rw [← X.cons_tail z, X.norm_cons]
  exact max_le h.time ((norm_le_len _).trans h.space)

-- begin internal

def block (a b : ℝ) := {z : X 4 | |z 0| ≤ a} ∩ {z : X 4 | len z.tail ≤ a} ∩ {z | b ≤ u z}

lemma compact_block (a b : ℝ) : IsCompact (block a b) := by
  refine (isCompact_closedBall 0 a).of_isClosed_subset ?_ ?_
  · exact ((isClosed_le (continuous_apply 0).abs continuous_const).inter
      (isClosed_le (continuous_len.comp X.continuous_tail) continuous_const)).inter
      (isClosed_le continuous_const u_cont)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, ← X.cons_tail z, X.norm_cons]
    exact max_le hz.1.1 ((norm_le_len _).trans hz.1.2)

-- end internal

public theorem compact_large : IsCompact {z | Large z} := /-impl-/ by
  have e : block 2.5 (bank^10)⁻¹ = {z | Large z} := Set.ext fun _ =>
    ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.3⟩⟩
  rw [← e]
  exact compact_block ..

public theorem compact_region : IsCompact {z | Region z} := /-impl-/ by
  have e : block 1 (bank^8)⁻¹ = {z | Region z} := Set.ext fun _ =>
    ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.3⟩⟩
  rw [← e]
  exact compact_block ..

public theorem patches_inj {x : X 4} {i j : ℤ} (hi : i ∈ patches x) (hj : j ∈ patches x)
    (e : i % (per : ℤ) = j % (per : ℤ)) : i = j := /-impl-/ by
  simp only [patches, Finset.mem_Icc] at hi hj
  have h : (per : ℤ) ∣ j - i := (Int.modEq_iff_dvd).mp e
  rcases lt_trichotomy i j with lt | eq | gt
  · have := Int.le_of_dvd (sub_pos.mpr lt) h
    omega
  · exact eq
  · have := Int.le_of_dvd (neg_pos.mpr (sub_neg.mpr gt)) (dvd_neg.mpr h)
    omega

-- begin internal

lemma abs_q_le (z : X 4) : |q (z 0)| ≤ len (pun z) := by
  have h := abs_apply_le_len (pun z) 0
  rwa [pun, X.cons_zero] at h

lemma len_y_le (z : X 4) : len (y z) ≤ len (pun z) := by
  have h := X.len_tail_le (pun z)
  rwa [pun, X.tail_cons] at h

lemma len_pun_le (z : X 4) : len (pun z) ≤ |q (z 0)| + len (y z) := by
  unfold pun
  apply le_of_sq_le_sq _ (by positivity)
  rw [X.len_sq_cons, add_sq, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

lemma len_y (z : X 4) : len (y z) = S (z 0) * len z.tail := by
  rw [y, len_smul, abs_of_pos (S_pos _)]

lemma bank_sq_le (t : ℝ) : bank^2 ≤ S t :=
  le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_cosh _)

lemma S_le (t : ℝ) : S t ≤ bank^2 * (1 + |q t|) := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [q, Real.abs_sinh, ← Real.cosh_abs (T * t), ← sub_le_iff_le_add,
    Real.cosh_sub_sinh, Real.exp_le_one_iff, neg_nonpos]
  exact abs_nonneg _

lemma mul_abs_q_le (t : ℝ) : bank^2 * |q t| ≤ S t := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [q, Real.abs_sinh, ← Real.cosh_abs (T * t)]
  exact (Real.sinh_lt_cosh _).le

lemma abs_le_abs_q (t : ℝ) : T * |t| ≤ |q t| := by
  rw [q, Real.abs_sinh, abs_mul, abs_of_pos T_pos]
  exact Real.self_le_sinh_iff.mpr (mul_nonneg T_pos.le (abs_nonneg _))

lemma S_le_exp {t a : ℝ} (ht : |t| ≤ a) : S t ≤ bank^2 * Real.exp (T * a) := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← Real.cosh_abs (T * t)]
  have ht' : |T * t| ≤ T * a := by price [T_pos]
  refine le_trans ?_ (Real.exp_le_exp.mpr ht')
  rw [← Real.cosh_add_sinh]
  exact le_add_of_nonneg_right (Real.sinh_nonneg_iff.mpr (abs_nonneg _))

lemma u_le (z : X 4) : u z ≤ 1 + len z.tail := by
  refine (div_le_iff₀ (S_pos _)).mpr ((len_pun_le z).trans ?_)
  rw [len_y, add_mul, one_mul, mul_comm _ (len _)]
  exact add_le_add_left ((le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ one_le_bank)).trans (mul_abs_q_le _)) _

-- end internal

end

/-! ## Run size estimates -/

section

variable [Run]

public theorem T_mag : N.Mag 0 T := /-impl-/ by unfold T; dominance [N_depth, N_log]

public theorem c_mag : N.Mag 0 c := /-impl-/ by unfold c; dominance [T_mag, N_bank]

public theorem d_mag : N.Mag 0 d := /-impl-/ by unfold d; dominance [N_bank]

-- begin internal

lemma T_large (a : ℝ) : Ev (a ≤ T) :=
  (log_freq_big fun _ => a).mono fun h =>
    h.trans (le_mul_of_one_le_left (Real.log_pos one_lt_freq).le (Nat.one_le_cast.mpr depth_pos))

lemma S_lo (t : ℋ ℝ) : N.Lo 0 (S t) := by
  dominance [N_bank, Ev.all (bank_sq_le t)]

-- end internal

public theorem S_mag {t : ℋ ℝ} (h : N.Bd 0 (q t)) : N.Mag 0 (S t) := /-impl-/ by
  refine ⟨?_, S_lo t⟩
  dominance [N_bank, Ev.all (S_pos t), Ev.all (S_le t)]

variable {z : ℋ (X 4)}

public theorem w_mag (h : N.Bd 0 (q (z 0))) : N.Mag 0 (w z) := /-impl-/ by
  have hs := S_mag h
  change N.Mag 0 (bank^2 * Real.cosh (T * z 0)) at hs
  change N.Mag 0 (Real.cosh (T * z 0))⁻¹
  dominance only [hs, N_bank]

/-- On the large region, the punctured-coordinate scale and the spatial rescaling
are comparable up to subpowers. -/
public theorem u_mag (h : Ev (Large z)) : N.Mag 0 (u z) := /-impl-/ by
  have hi : Ev (u z ≤ 3.5) := h.mono fun hz => (u_le _).trans (by price [hz.space])
  dominance [h.mono (fun hz => hz.safe), N_bank, h.mono (fun hz => hz.u_pos)]

-- begin internal

lemma large_dom (h : Ev (Large z)) : N.g.Dom z 1 := by
  dominance [h.mono (fun hz => hz.norm_le)]

lemma S_dom_len (h : Ev (Large z)) : N.g.Dom (S (z 0)) (len (pun z)) := by
  have hu := u_mag h
  change N.Mag 0 (len (pun z) / S (z 0)) at hu
  dominance

omit [Run] in
lemma unit_bounds [Trial] (hb : 100 ≤ bank) (ht : 100 ≤ T)
    {z : X 4} (h : len (pun z) ∈ Icc (1/10) 10) : Region z ∧ |z 0| ≤ 1/4 := by
  have hq := (abs_q_le z).trans h.2
  have ht' : |z 0| ≤ 1/4 := by price only [abs_le_abs_q (z 0), hq, ht]
  refine ⟨⟨ht'.trans (by price), ?_, ?_⟩, ht'⟩
  · have hy := (len_y_le z).trans h.2
    rw [len_y] at hy
    price only [hy, bank_sq_le (z 0), hb]
  · have hi : 1 + |q (z 0)| ≤ bank := by price only [hq, hb]
    have big : 10 ≤ bank := by price only [hb]
    unfold u
    price! +logs only [S_le (z 0), hi, big, h.1, S_pos (z 0), one_le_bank]

-- end internal

/-- The propagation region covers the unit spacetime annulus with room to spare. -/
public theorem region_unit :
    Ev (∀ z, len (pun z) ∈ Icc (1/10) 10 → Region z) := /-impl-/ by
  evt [bank_large 100, T_large 100] with hb ht
  exact fun _ h => (unit_bounds hb ht h).1

-- begin internal

/-! ### Patch overlap

At a Large point the absolute log-scale in punctured coordinates is at most
O(T + log bank). The period dominates this quantity.
-/

omit [Run] in
lemma Large.scale [Trial] {z : X 4} (h : Large z) (hb : 4 ≤ bank) :
    |Real.log (len (pun z))| ≤ 10 * Real.log bank + T * 2.5 := by
  have hu : u z ≤ bank := (u_le z).trans (by price only [h.space, hb])
  have safe := h.safe
  unfold u at hu safe
  price! +logs only [hu, safe, one_le_bank, bank_sq_le (z 0), S_le_exp h.time, T_pos]

lemma scale_room : Ev
    ((10 * Real.log bank + T * 2.5 + Real.log 10 + 5 * Real.log 2) ≤ period / 10) := by
  evt [log_freq_big (fun t => @depth t), bank_fun_le_log Real.log,
    log_freq_big (fun _ => Real.log 10 + 5 * Real.log 2),
    log_freq_big (fun _ => 500)] with hd hb hc hl
  rw [period_eq, T]
  change (depth : ℝ) ≤ Real.log freq at hd
  price

-- end internal

/-- At x, record a finite list covering every patch with the point in its large
region. Allow a buffer (factor 10) so we can work on a neighborhood of x. -/
public theorem mem_patches :
    Ev (∀ x y : X 4, len y ∈ Icc (len x / 10) (len x * 10) →
      ∀ i, Large (atPatch i y) → i ∈ patches x) := /-impl-/ by
  evt [scale_room, bank_large 4] with hr hb
  intro x y hxy i hi
  have e : len (pun (atPatch i y)) = 2 ^ (-i) * len y := by
    rw [atPatch, DSS.patch, pun_back, len_smul, abs_of_pos (by positivity)]
  unfold period at hr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have f : |Real.log (len x) / Real.log 2 - i| ≤ (per : ℝ) / 10 - 5 := by
    rw [div_sub' hl.ne', abs_div, abs_of_pos hl, div_le_iff₀ hl]
    price! +logs only [len_pos.mpr hi.ne, e, hxy, hi.scale hb, hr]
  rw [patches, Finset.mem_Icc]
  have k : (per : ℤ) < 10 * ((per : ℤ) / 10) + 10 := by omega
  price! only [f, k]

public theorem patches_card (x : ℋ (X 4)) :
    N.Bd 0 (fun [Cur] => ((patches x).card : ℝ)) := /-impl-/ by
  have hc : Ev ((0 : ℝ) ≤ (patches x).card ∧ ((patches x).card : ℝ) ≤ (per : ℝ) + 1) := by
    refine Ev.all ⟨Nat.cast_nonneg _, ?_⟩
    rw [patches, Int.card_Icc]
    norm_cast
    omega
  dominance [hc.mono (fun h => h.1), hc.mono (fun h => h.2), N_per]

end

/-! ## Coordinate symbols -/

open Gauge -- internal

open scoped EstAuto -- internal

section

variable [Run]

-- begin internal

/-- Cosh controls both exponential branches. -/
lemma exponential (t : ℋ ℝ) :
    N.g.Sym ⊤ (fun x => Real.exp (T*x)) t (fun _ => 1) (Real.cosh (T*t)) ∧
    N.g.Sym ⊤ (fun x => Real.exp (-(T*x))) t (fun _ => 1) (Real.cosh (T*t)) := by
  have ed : N.g.Drift ⊤ (fun x => T*x) t (fun _ => 1) 1 := by
    open scoped SymbolEst.Linear in est [T_mag]
  simp only [Real.cosh_eq]
  exact ⟨ed.exp (by dominance), ed.neg.exp (by dominance)⟩

lemma cosh_sym (t : ℋ ℝ) :
    N.g.Sym ⊤ (fun x => Real.cosh (T*x)) t (fun _ => 1) (Real.cosh (T*t)) := by
  rw [show (fun [Cur] x => Real.cosh (T*x)) = _ from
    funext fun _ => funext fun _ => Real.cosh_eq _]
  exact SymbolEst.div_fixed ((exponential t).1.add (exponential t).2) _

lemma sinh_sym (t : ℋ ℝ) :
    N.g.Sym ⊤ (fun x => Real.sinh (T*x)) t (fun _ => 1) (Real.cosh (T*t)) := by
  simp only [Real.sinh_eq]
  exact SymbolEst.div_fixed ((exponential t).1.sub (exponential t).2) _

/-- Time-only inverse cosh. -/
lemma weight_sym (t : ℋ ℝ) :
    N.g.Sym ⊤ (fun x => (Real.cosh (T*x))⁻¹) t (fun _ => 1) (Real.cosh (T*t))⁻¹ :=
  (cosh_sym t).inv Dom.self_norm (Ev.all (Real.cosh_pos _).ne')

-- end internal

public theorem S_sym (t : ℋ ℝ) : N.g.Sym ⊤ S t 1 (S t) := /-impl-/
  (Sym.const Dom.refl).mul (cosh_sym t)

public theorem q_sym (t : ℋ ℝ) : N.g.Sym ⊤ q t 1 (S t) := /-impl-/ by
  apply (sinh_sym t).mono
  change N.g.Dom _ (bank^2 * Real.cosh (T*t))
  dominance [N_bank]

public theorem C_sym (t : ℋ ℝ) : N.g.Sym ⊤ C t 1 1 := /-impl-/ by
  unfold C
  simp only [Real.tanh_eq_sinh_div_cosh]
  est [cosh_sym t, sinh_sym t, T_mag, Ev.all (Real.cosh_pos (T*t)).ne']
  assumption

public theorem w_sym (z : ℋ (X 4)) : N.g.Sym ⊤ w z 1 (w z) := /-impl-/ by
  change N.g.Sym _ _ _ (fun _ => 1) _
  refine (weight_sym (z 0)).comp (x := z) (f := fun x => x 0) ?_
  open scoped SymbolEst.Linear in est

variable {z : ℋ (X 4)}

-- begin internal

lemma y_sym (h : Ev (Large z)) :
    N.g.Sym ⊤ y z (fun _ => 1) (S (z 0)) := by
  unfold y
  est [S_sym (z 0), large_dom h]

-- end internal

/-- The map to punctured coordinates is controlled with size the spatial
rescaling. -/
public theorem pun_sym (h : Ev (Large z)) : N.g.Sym ⊤ pun z 1 (S (z 0)) := /-impl-/ by
  change N.g.Sym _ _ _ (fun _ => 1) _
  unfold pun
  est [y_sym h, q_sym (z 0), large_dom h]

public theorem u_sym (h : Ev (Large z)) : N.g.Sym ⊤ u z 1 1 := /-impl-/ by
  change N.g.Sym _ _ _ (fun _ => 1) _
  have hl := (pun_sym h).length (S_dom_len h) (h.mono fun hz => len_pos.mpr hz.ne)
  unfold u
  est [S_sym (z 0), large_dom h, S_lo (z 0)]
  · exact Ev.all (S_pos _).ne'
  · exact Dom.self_norm

-- begin internal

/-- Differential conditioned between unit and natural scales. -/
lemma pun_condition (h : Ev (Large z)) (v : ℋ (X 4)) {r : ℋ ℝ} :
    N.g.Dom (fderiv ℝ pun z v) (len (pun z) * r) ↔ N.g.Dom v r := by
  have hz := (large_dom h).tail
  have hC := (C_sym (z 0)).val
  have hc := c_mag
  have hu := u_mag h
  unfold u at hu
  let x : ℋ (X 4) := X.cons (c * v 0) (v.tail + (C (z 0) * v 0) • z.tail)
  simp only [fderiv_pun]
  change N.g.Dom (S (z 0) • x) _ ↔ _
  constructor
  · intro hd
    have hx : N.g.Dom x r := by dominance! only [hd, hu]
    have ht := hx.coord 0
    have hy := hx.tail
    simp only [x, X.cons_zero, X.tail_cons] at ht hy
    have vt : N.g.Dom (v 0) r := by dominance
    have vy : N.g.Dom v.tail r := by dominance
    simpa only [X.cons_tail] using vt.cons vy
  · intro hv
    have hx : N.g.Dom x r := Dom.cons (by dominance [hv.coord 0]) (by dominance [hv.coord 0, hv.tail])
    dominance! only [hx, hu]

omit [Run] in
lemma large_back_ne [Trial] {x : X 4} (hx : Large (back x)) : x ≠ 0 := by
  simpa only [pun_back] using hx.ne

lemma scale_sym {m : ℕ} {x : ℋ (X m)} (r : ℋ ℝ) (hx : Ev (x ≠ 0)) :
    N.g.Sym ⊤ (fun y => r • y) x (fun _ => (len x)⁻¹) (len (r • x)) := by
  simp only [len_smul]
  have : N.g.Dom x (len x) := Dom.refl.of_len
  est [hx.mono (fun h => len_ne_zero.mpr h)]

-- end internal

/-- The inverse map to cylinder coordinates is a punctured-space symbol.
This estimate and `pun_sym` apply where the cylinder point is in the large
region. -/
public theorem back_sym {x : ℋ (X 4)} (h : Ev (Large (back x))) :
    N.g.Sym ⊤ back x (fun _ => (len x)⁻¹) 1 := /-impl-/ by
  have e : Ev (len x ≠ 0) := h.mono fun hx => len_ne_zero.mpr (large_back_ne hx)
  have hd : N.g.Fits ⊤ back x (fun _ => (len x)⁻¹) (fun _ => 1) := by
    refine Fits.inverse (g := pun) ?_ ?_ (Ev.all (Eventually.of_forall pun_back)) ?_
    · have hs := S_dom_len h
      simp only [pun_back] at hs
      est [pun_sym h]
    · exact fun _ _ => Ev.all back_smooth.contDiffAt
    · intro _ v r
      rw [Box.iso (e.mono inv_ne_zero), Box.iso (Ev.all one_ne_zero)]
      simpa only [inv_inv, inv_one, one_mul, pun_back] using (pun_condition (r := r) h v).mp
  have hb := hd.drift (Ev.all one_ne_zero)
  simp only [inv_one] at hb
  exact hb.sym (large_dom h)

/-- Same at arbitrary patch scale. -/
public theorem atPatch_sym {x : ℋ (X 4)} {i : ℋ ℤ} (h : Ev (Large (atPatch i x))) :
    N.g.Sym ⊤ (atPatch i) x (fun _ => (len x)⁻¹) 1 := /-impl-/ by
  unfold atPatch DSS.patch at *
  have hx : Ev (x ≠ 0) := h.mono fun hz he => large_back_ne hz (by rw [he, smul_zero])
  refine (back_sym h).comp (x := x) (f := fun y => 2 ^ (-i) • y)
    ((scale_sym _ hx).drift.fits fun _ => ?_)
  dominance! only

end

/-! ## Hamiltonian -/

-- begin internal

/-- Universal cylinder Hamiltonian. -/
def H [Trial] (y : Mat 4 × P) : ℝ :=
  h (fun _ => y.1) y.2

def input [Trial] (g : Met) (p : P) := (g (pun p.1), p)

/-- Hamiltonian slot extraction as fixed linear map. -/
def vhL : ℝ × (P →L[ℝ] ℝ) →L[ℝ] P :=
  LinearMap.toContinuousLinearMap {
    toFun x := (X.cons x.1 (fun i => x.2 (Axes.vec (.inr i))),
      fun i => -x.2 (Axes.vec (.inl i.succ)))
    map_add' x y := Prod.ext
      (X.cons_add _ _ (fun i => x.2 (Axes.vec (.inr i))) (fun i => y.2 (Axes.vec (.inr i))))
      (funext fun _ => neg_add _ _)
    map_smul' a x := Prod.ext
      (X.cons_smul a _ (fun i => x.2 (Axes.vec (.inr i))))
      (funext fun _ => (mul_neg _ _).symm) }

lemma vh_L (t : ℝ) (f : P → ℝ) (p : P) : vh t f p = vhL (t, fderiv ℝ f p) := rfl

-- end internal

section

variable [Run] {g : ℋ Met} {p : ℋ P}

/-- Metric entries read in cylinder coordinates. -/
public theorem Climate.metric_sym (hg : Climate g) {z : ℋ (X 4)} (hz : Ev (Large z)) :
    N.g.Sym ⊤ (g ∘ pun) z 1 1 := /-impl-/ by
  refine (hg.metric _ (hz.mono (fun h => h.ne))).comp (x := z) (f := pun) ?_
  est [pun_sym hz, S_dom_len hz]

-- begin internal

lemma phase_dom (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) : N.g.Dom p 1 :=
  (large_dom hp).prodMk (by dominance)

lemma adm_of {a : ℋ (Mat 4)} (F : ℝ → ℝ) (ha : Ev (Temporal a ∧ temporalSize a ≤ F bank)) :
    N.g.Adm a :=
  ⟨ha.mono And.left, InBank.cost ⟨ha.mono And.left, F, ha.mono And.right⟩⟩

lemma Climate.adm (hg : Climate g) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) : N.g.Adm (g x) :=
  adm_of (· ^ (0.01 : ℝ)) ((hg.temporal.and hx).mono fun h => h.1 x h.2)

lemma unit_id {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {x : ℋ E} (hx : N.g.Dom x 1) : N.g.Sym ⊤ (fun y => y) x (fun _ => 1) 1 :=
  (SymbolEst.drift_id (fun _ => by dominance only)).sym hx

local instance axesMat : Axes (Mat 4) (Fin (Module.finrank ℝ (Mat 4))) :=
  Axes.ofBasis (Module.finBasis ℝ (Mat 4))

lemma H_sym {a : ℋ (Mat 4)} (ha : N.g.Adm a)
    (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ H (a, p) (fun _ => 1) 1 := by
  have id := unit_id (x := (a, p)) (ha.bd.prodMk (phase_dom hp hξ))
  have hl : N.g.Dom (1 : ℋ ℝ) ‖p.2‖ := by dominance only [hξ]
  have ray := (id.fst.twin.ham ha ha id.snd.snd.twin hl hl).left
  unfold H h
  est [C_sym (p.1 0), c_mag]

/-- Chain symbols through unit scale. -/
@[elab_without_expected_type]
lemma viaOne {E F G ι κ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ] [Fintype κ]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℋ E} {f : ℋ (E → F)} {v : ℋ (F → G)} {b : ℋ (ι → ℝ)} {s : ℋ ℝ}
    (hf : N.g.Sym ⊤ f x b 1) (hv : N.g.Sym ⊤ v (f x) (fun _ => 1) s) :
    N.g.Sym ⊤ (fun y => v (f y)) x b s :=
  hv.comp hf.drift.fits_one

lemma Climate.input_sym (hg : Climate g) (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (input g) p (fun _ => 1) 1 :=
  let id := unit_id (phase_dom hp hξ)
  (viaOne id.fst (hg.metric_sym hp)).prodMk id

lemma Climate.H_at_input (hg : Climate g) (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ H (input g p) (fun _ => 1) 1 :=
  H_sym (hg.adm (hp.mono (fun h => h.ne))) hp hξ

lemma fderiv_sym {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {x : ℋ E} {b s : ℋ ℝ}
    (hf : N.g.Sym ⊤ f x (fun _ => b) s) :
    N.g.Sym ⊤ (fderiv ℝ f) x (fun _ => b) (s * b) :=
  hf.drift.fderiv_iso le_top

lemma vh_sym {v : ℋ (P → ℝ)} {r b t : ℋ ℝ}
    (hv : N.g.Sym ⊤ v p (fun _ => b) r) (ht : N.g.Dom t (r * b)) :
    N.g.Sym ⊤ (vh t v) p (fun _ => b) (r * b) :=
  ((Sym.const ht).prodMk (fderiv_sym hv)).clm vhL

-- end internal

public theorem Climate.h_sym (hg : Climate g) (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (h g) p 1 1 := /-impl-/
  viaOne (hg.input_sym hp hξ) (hg.H_at_input hp hξ)

/-- All phase derivatives of Hamilton vector field cost subpower, in the
large region with hard frequency. -/
public theorem Climate.ham_sym (hg : Climate g) (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (ham g) p 1 1 := /-impl-/ by
  unfold ham
  simpa only [mul_one] using! vh_sym (t := 1) (b := 1) (hg.h_sym hp hξ) (by dominance only)

end

/-! ## Cutoffs -/

-- begin internal

open SmoothStep

section

variable {a b x : ℝ}

lemma i01_compl (hx : x ∈ Icc 0 1) : 1 - x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

lemma i01_mul (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

lemma cap_mem : cap a b x ∈ Icc 0 1 := i01_compl (step_mem _ _ _)

lemma cap_zero (ha : 0 ≤ a) (hb : a < b) (hx : b ≤ |x|) : cap a b x = 0 := by
  unfold cap
  rw [step_one (by price) (by price), sub_self]

lemma cap_one (hb : a < b) (hx : |x| ≤ a) : cap a b x = 1 := by
  unfold cap
  rw [step_zero (by price) (by price), sub_zero]

end

section

variable [Run] {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable {x : ℋ E} {f : ℋ (E → ℝ)} {d : ℋ (ι → ℝ)} {a b : ℋ ℝ}

lemma step_sym (hf : N.g.Sym ⊤ f x d 1) (h : N.Lo 0 (b - a)) :
    N.g.Sym ⊤ (fun y => step a b (f y)) x d 1 := by
  refine Drift.smoothTransition ?_
  simp only [div_eq_mul_inv]
  open scoped SymbolEst.Linear in est

/-- Endpoints for a cap: gap between squared endpoints is large enough. -/
def Gap (a b : ℋ ℝ) : Prop := N.Lo 0 (b^2 - a^2)

lemma Gap.const {v w : ℝ} (hv : 0 ≤ v) (hw : v < w) : Gap v w :=
  (N.const_mag (by price)).2

lemma Gap.scale (h : Gap a b) {s : ℋ ℝ} (hs : N.Mag 0 s) : Gap (a*s) (b*s) := by
  unfold Gap at *
  simp only [mul_pow, ← sub_mul]
  dominance

lemma cap_sq_sym (hf : N.g.Sym ⊤ (fun y => f y ^ 2) x d 1) (hab : Gap a b) :
    N.g.Sym ⊤ (fun y => cap a b (f y)) x d 1 :=
  (Sym.fixed 1).sub (step_sym hf hab)

lemma cap_sym (hf : N.g.Sym ⊤ f x d 1) (hab : Gap a b) :
    N.g.Sym ⊤ (fun y => cap a b (f y)) x d 1 := by
  refine cap_sq_sym ?_ hab
  est

end

/-! ### Zone -/

lemma edge_bounds (k : ℕ) : 1 ≤ edge k ∧ edge k < 2 := by
  unfold edge; price

lemma edge_strict : StrictMono edge := by
  intro i j h
  unfold edge
  price

lemma edge_pos (k : ℕ) : 0 < edge k := lt_of_lt_of_le zero_lt_one (edge_bounds _).1

section
variable [Trial]

lemma inner_pos {r : ℝ} (h : 0 < r) : 0 < inner r :=
  div_pos (inv_pos.mpr (pow_pos bank_pos _)) h

lemma inner_lt {a b : ℝ} (ha : 0 < a) (h : a < b) : inner b < inner a :=
  div_lt_div_of_pos_left (inv_pos.mpr (pow_pos bank_pos _)) ha h

lemma zone_block (k : ℕ) :
    tsupport (zone k) ⊆ block (edge (2*k+2)) (inner (edge (2*k+2))) := by
  let a := edge (2*k+1)
  let b := edge (2*k+2)
  have ab : a < b := edge_strict (by omega)
  have ha := (edge_pos (2*k+1))
  apply closure_minimal _ (compact_block _ _).isClosed
  intro z hn
  rw [Function.mem_support, zone] at hn
  obtain ⟨⟨ht, hs⟩, hu⟩ := (mul_ne_zero_iff.mp hn).imp_left mul_ne_zero_iff.mp
  refine ⟨⟨le_of_not_gt fun h => ht (cap_zero ha.le ab h.le),
    le_of_not_gt fun h => hs (cap_zero ha.le ab (h.le.trans (le_abs_self _)))⟩,
    show inner b ≤ u z from le_of_not_gt fun h => hu (sub_eq_zero.mpr ?_)⟩
  have eu : |u z| = u z := abs_of_nonneg (div_nonneg (len_nonneg _) (S_pos _).le)
  exact (cap_one (inner_lt ha ab) (eu.trans_le h.le)).symm

lemma zone_one (k : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < edge (2*k+1))
    {z : X 4} (hz : z ∈ block r (inner r)) : zone k =ᶠ[𝓝 z] 1 := by
  have ab : edge (2*k+1) < edge (2*k+2) := edge_strict (by omega)
  have et : |z 0| ≤ r := hz.1.1
  have es : len z.tail ≤ r := hz.1.2
  have eu : inner r ≤ u z := hz.2
  filter_upwards [
    (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds (et.trans_lt hr')),
    (continuous_len.comp X.continuous_tail).continuousAt.eventually (gt_mem_nhds (es.trans_lt hr')),
    u_cont.continuousAt.eventually (lt_mem_nhds ((inner_lt hr hr').trans_le eu))] with z' et' es' eu'
  rw [Pi.one_apply, zone]
  rw [cap_one ab et'.le, cap_one ab ((abs_len _).trans_le es'.le),
    cap_zero (inner_pos (edge_pos _)).le (inner_lt (edge_pos _) ab) (eu'.le.trans (le_abs_self _)),
    sub_zero, mul_one, mul_one]

end

-- end internal

section

variable [Run]

/-- Nested zones between `Region` and `Large`. -/
public theorem zone_spec (k : ℕ) :
    Ev ((∀ z, zone k z ∈ Icc 0 1) ∧
      (∀ z ∈ tsupport (zone k), Large z) ∧
      (∀ z, Region z → zone k =ᶠ[𝓝 z] 1) ∧
      (∀ j < k, ∀ z ∈ tsupport (zone j), zone k =ᶠ[𝓝 z] 1)) := /-impl-/ by
  evt [bank_large 2] with hb
  refine ⟨fun z => ?_, fun z h => ?_, fun z hz => ?_, fun j hj z hz => ?_⟩
  · rw [zone]
    exact i01_mul (i01_mul cap_mem cap_mem) (i01_compl cap_mem)
  · have hz := zone_block _ h
    have he := (edge_bounds (2*k+2)).2
    have eb : edge (2*k+2) ≤ 2.5 := he.le.trans (by price)
    refine ⟨le_trans hz.1.1 eb, le_trans hz.1.2 eb, le_trans ?_ hz.2⟩
    unfold inner
    price +logs only [he, hb, edge_pos (2*k+2), one_le_bank]
  · refine zone_one k zero_lt_one (lt_of_le_of_lt (edge_bounds 0).1 (edge_strict (by omega)))
      ⟨⟨hz.time, hz.space⟩, ?_⟩
    change inner 1 ≤ _
    unfold inner
    rw [div_one]
    exact hz.safe
  · exact zone_one k (edge_pos _) (edge_strict (by omega)) (zone_block j hz)

/-- All derivatives cost subpower. -/
public theorem zone_sym (k : ℕ) (z : ℋ (X 4)) : N.g.Sym ⊤ (zone k) z 1 1 := /-impl-/ by
  refine .of_tsupport fun h => ?_
  have hl := ((zone_spec k).and h).mono (fun h => h.1.2.1 z h.2)
  have ab : edge (2*k+1) < edge (2*k+2) := edge_strict (by omega)
  have p := Gap.const (edge_pos _).le ab
  have pi : Gap (inner (edge (2*k+2))) (inner (edge (2*k+1))) := by
    simp only [inner, div_eq_inv_mul]
    apply Gap.scale (Gap.const _ (inv_strictAnti₀ (edge_pos _) ab))
    · dominance only [N_bank]
    · exact inv_nonneg.mpr (edge_pos _).le
  have id := unit_id (large_dom hl)
  have hs := (SymbolEst.tail id).length_sq
  simp only [one_pow] at hs
  unfold zone
  dsimp only
  est [cap_sym (id.apply 0) p, cap_sq_sym hs p, cap_sym (u_sym hl) pi]

end

-- begin internal

/-! ## Conjugacy

We record the exact conjugacy with Hamilton fields in punctured coordinates.
Take physical scale factor a. A spatial covector in punctured coordinates
is multiplied by `a*S` when passed to cylinder coordinates; time
factor from cylinder time to punctured time is `c*a*S`. The main
computation:

* `h_slice`: relation of Hamiltonians, with the dilation correction.
* `slice_vh`: differentiate that in slice variables and pair
  symplectically. It's the dilation correction that pays exactly for
  varying `S` in time, when we apply this formula in `conjugacy`.
-/

section

variable [Trial] {g : Met} {p : P} {a : ℝ} {k : ℕ∞}

lemma H_reg {m : Mat 4} (ht : Temporal m) (hp : p.2 ≠ 0) : CAt ⊤ H (m, p) := by
  unfold H h
  have r := (Ray.radicand_zero_pos ht).mpr hp
  have ray : CAt ⊤ (fun v : Mat 4 × P => Ray.ham v.1 0 v.2.2) (m, p) :=
    CAt.chain (x := (m, p)) (g := fun v : Mat 4 × ℝ × X 3 => Ray.ham v.1 v.2.1 v.2.2)
      (f := fun v => (v.1, 0, v.2.2)) (Ray.ham_reg ht r) (by est)
  est [show CAt ⊤ C (p.1 0) from C_smooth.contDiffAt]

lemma h_reg (ht : Temporal (g (pun p.1))) (hg : CAt k g (pun p.1)) (hp : p.2 ≠ 0) :
    CAt k (h g) p :=
  CAt.chain (x := p) (g := H) (f := fun q => (g (pun q.1), q)) ((H_reg ht hp).lower le_top)
    (by est [show CAt k pun p.1 from pun_smooth.contDiffAt])

omit [Trial] in
lemma vh_reg {v : P → ℝ} (hv : CAt (k+1) v p) (t : ℝ) : CAt k (vh t v) p :=
  CAt.clm (contDiffAt_const.prodMk (hv.fderiv_c le_rfl)) vhL

lemma ham_reg (ht : Temporal (g (pun p.1))) (hg : CAt (k+1) g (pun p.1)) (hp : p.2 ≠ 0) :
    CAt k (ham g) p :=
  vh_reg (h_reg ht hg hp) _

lemma time_ham (g : Met) (p : P) : time (ham g p) = 1 := by simp only [time, ham, vh, X.cons_zero]

def zoom (a : ℝ) (g : Met) : Met := fun x => g (a • x)

/-- Cylinder to punctured, with scale a. -/
def out (a : ℝ) (p : P) : P :=
  (a • pun p.1, (a * S (time p))⁻¹ • p.2)

def into (a : ℝ) (r : P) : P :=
  let z := back (a⁻¹ • r.1)
  (z, (a * S (z 0)) • r.2)

lemma into_out (ha : 0 < a) (p : P) : into a (out a p) = p := by
  simp only [into, out, time, inv_smul_smul₀ ha.ne', back_pun,
    smul_inv_smul₀ (mul_pos ha (S_pos _)).ne', Prod.mk.eta]

lemma out_into (ha : 0 < a) (r : P) : out a (into a r) = r := by
  simp only [out, time, into, pun_back, smul_inv_smul₀ ha.ne',
    inv_smul_smul₀ (mul_pos ha (S_pos _)).ne', Prod.mk.eta]

lemma out_diff (ha : 0 < a) : Differentiable ℝ (out a) := by
  have hs := (@S_smooth _ 1).differentiable_one
  have hp := (@pun_smooth _ 1).differentiable_one
  unfold out time
  fun_prop (disch := intro; exact (mul_pos ha (S_pos _)).ne')

lemma into_diff (a : ℝ) : Differentiable ℝ (into a) := by
  have hs := (@S_smooth _ 1).differentiable_one
  have hp := (@back_smooth _ 1).differentiable_one
  unfold into
  fun_prop

def side (p : P) : Ray.Phase 3 := (p.1.tail, p.2)
def atT (t : ℝ) (z : Ray.Phase 3) : P := (X.cons t z.1, z.2)

omit [Trial] in
lemma atT_side (p : P) : atT (time p) (side p) = p := by
  simp only [atT, side, time, X.cons_tail, Prod.mk.eta]

def resize (b : ℝ) : Ray.Phase 3 →L[ℝ] Ray.Phase 3 :=
  (b • ContinuousLinearMap.fst ℝ _ _).prod (b⁻¹ • ContinuousLinearMap.snd ℝ _ _)

omit [Trial] in
lemma resize_eq (b : ℝ) (z : Ray.Phase 3) : resize b z = (b • z.1, b⁻¹ • z.2) := rfl

lemma out_slice (a t : ℝ) (z : Ray.Phase 3) :
    out a (atT t z) = atT (a * q t) (resize (a*S t) z) := by
  simp only [out, time, atT, pun, y, X.cons_zero, X.tail_cons,
    resize_eq, ← X.cons_smul, smul_smul]

lemma h_slice (ha : 0 < a) (g : Met) (t : ℝ) (z : Ray.Phase 3) :
    h (zoom a g) (atT t z) =
      (c * (a*S t)) * Ray.H g 0 (a * q t) (resize (a*S t) z)
      - C t * (z.1 ⬝ᵥ z.2) := by
  simp only [h, zoom, atT, pun, y, X.cons_zero, X.tail_cons, ← X.cons_smul, smul_smul,
    Ray.H, resize_eq, Ray.event, Pi.zero_apply]
  have ha' := mul_pos ha (S_pos t)
  have hd (m : Mat 4) := Ray.ham_dil m 0 ha'.le ((a*S t)⁻¹ • z.2)
  simp only [mul_zero, smul_inv_smul₀ ha'.ne'] at hd
  rw [hd, ← mul_assoc]

omit [Trial] in
lemma omega_vh (F : P → ℝ) (p : P) (w : Ray.Phase 3) :
    Ray.omega w (side (vh 1 F p)) = fderiv ℝ F p (atT 0 w) := by
  rw [fderiv_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [Ray.omega, Ray.taut, side, vh, dotProduct, atT, X.tail_cons,
    Axes.coord_inl, Axes.coord_inr, Axes.coord_pi, X.cons_zero, X.cons_succ, zero_mul, zero_add,
    smul_eq_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

omit [Trial] in
/-- Spatial Hamilton field in cylinder coordinates, adjusted by
dilation velocity, corresponds to punctured field times time factor.
Pair with test vector y at punctured scale; w is its cylinder counterpart. -/
lemma slice_vh {F : P → ℝ} {G : Ray.Phase 3 → ℝ} {A B s t : ℝ} {z : Ray.Phase 3}
    (hs : s ≠ 0)
    (hF : DifferentiableAt ℝ F (atT t z))
    (hG : DifferentiableAt ℝ G (resize s z))
    (e : ∀ z', F (atT t z') = A * G (resize s z') - B * (z'.1 ⬝ᵥ z'.2)) :
    let v := side (vh 1 F (atT t z))
    resize s (v.1 + B • z.1, v.2 - B • z.2) = A • Ray.hamil G (resize s z) := by
  intro v
  refine Ray.omega_ext fun y => ?_
  let w := resize s⁻¹ y
  have hw : resize s w = y := by
    simp only [w, resize_eq, inv_inv, smul_inv_smul₀ hs, inv_smul_smul₀ hs, Prod.mk.eta]
  have es (u) : Ray.omega y (resize s u) = Ray.omega w u := by
    simp only [Ray.omega, Ray.taut, w, resize_eq, inv_inv, dotProduct_smul, smul_dotProduct]
  have el (u) : Ray.omega y (A • u) = A * Ray.omega y u := by
    simp [Ray.omega, Ray.taut, mul_sub]
  have ec : Ray.omega w (v.1 + B • z.1, v.2 - B • z.2) =
      Ray.omega w v + B * (z.1 ⬝ᵥ w.2 + w.1 ⬝ᵥ z.2) := by
    rw [Ray.omega, Ray.omega]
    simp only [Ray.taut, dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct,
      smul_eq_mul]
    rw [dotProduct_comm w.2 z.1, dotProduct_comm z.2 w.1]
    ring
  rw [es, el, Ray.omega_hamil, ec, ← hw, ← eq_sub_iff_add_eq]
  unfold v; rw [omega_vh]
  -- Differentiate e at z along w
  have dm : Moves (atT t) z w (atT t z) (atT 0 w) := by unfold atT; est
  have eq := variation_eq (x := z) (Eventually.of_forall e) w
  simpa only [zero_mul, add_zero] using eq

omit [Trial] in
def timeL : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)

omit [Trial] in
lemma time_diff : Differentiable ℝ time := timeL.differentiable

lemma fderiv_out (ha : 0 < a) (p v : P) :
    fderiv ℝ (out a) p v =
      (a • fderiv ℝ pun p.1 v.1, (a * S (time p))⁻¹ • (v.2 - (C (time p) * time v) • p.2)) := by
  have hb := (mul_pos ha (S_pos (p.1 0))).ne'
  have hs := ((Moves.id p v).fst.apply 0).deriv (S_deriv _)
  have hp := (@pun_smooth _ 1).differentiable_one p.1
  rw [(variation (out a) p v (by unfold out time; est)).velocity]
  simp only [time, zero_smul, zero_mul, add_zero, smul_eq_mul, smul_sub, smul_smul]
  rw [mul_neg, neg_smul, ← sub_eq_add_neg]
  congr 3
  field_simp

/-- Correspondence of the full fields (with time component). -/
lemma conjugacy (ha : 0 < a)
    (ht : Temporal (g (out a p).1)) (hg : CAt 1 g (out a p).1) (hp : p.2 ≠ 0) :
    fderiv ℝ (out a) p (ham (zoom a g) p) =
      (c * (a*S (time p))) • Red.wind g (out a p).1 (out a p).2 := by
  let t := time p
  let z := side p
  let b := a * S t
  have hb : b ≠ 0 := (mul_pos ha (S_pos _)).ne'
  let Q := a * q t
  let w := resize b z
  have wn : w.2 ≠ 0 := smul_ne_zero (inv_ne_zero hb) hp
  have ez : atT t z = p := atT_side p
  have eo : out a p = atT Q w := (congrArg (out a) ez).symm.trans (out_slice a t z)
  have hf : DifferentiableAt ℝ (h (zoom a g)) (atT t z) := by
    rw [ez]
    have hg' : CAt 1 (zoom a g) (pun p.1) :=
      CAt.chain (x := pun p.1) (f := fun x => a • x) (g := g) hg (by est)
    exact (h_reg ht hg' hp).diff1
  rw [eo] at ht hg
  change Temporal (g (Ray.event Q w)) at ht
  have hr : DifferentiableAt ℝ (Ray.H g 0 Q) w :=
    (CAt.chain (x := w) (f := fun v => (Q, v))
      (Ray.H_reg ht ((Ray.radicand_zero_pos ht).mpr wn) hg (by est)) (by est)).diff1
  have e := slice_vh (z := z) hb hf hr (h_slice ha g t)
  rw [ez] at e
  have et : (ham (zoom a g) p).1 0 = 1 := time_ham ..
  rw [eo, fderiv_out ha, fderiv_pun, smul_smul]
  simp only [time, et, Red.wind, atT, X.cons_zero, X.tail_cons, Prod.mk.eta,
    Prod.smul_mk, ← X.cons_smul, mul_one]
  rw [mul_comm (a*S (p.1 0)) c]
  exact congrArg (atT (c*b)) e

lemma fderiv_into_comp (ha : 0 < a) (p v : P) :
    fderiv ℝ (into a) (out a p) (fderiv ℝ (out a) p v) = v := by
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp p (into_diff a _) (out_diff ha p),
    show into a ∘ out a = id from funext (into_out ha), fderiv_id]
  rfl

lemma conjugacy_into (ha : 0 < a) {r : P}
    (ht : Temporal (g r.1)) (hg : CAt 1 g r.1) (hr : r.2 ≠ 0) :
    (c * (a*S (time (into a r)))) • fderiv ℝ (into a) r (Red.wind g r.1 r.2)
      = ham (zoom a g) (into a r) := by
  have e := conjugacy (p := into a r) ha (by rwa [out_into ha]) (by rwa [out_into ha])
    (smul_ne_zero (mul_pos ha (S_pos _)).ne' hr)
  have e' := fderiv_into_comp ha (into a r) (ham (zoom a g) (into a r))
  rwa [e, out_into ha, map_smul] at e'

lemma freq_out (ha : 0 < a) (p : P) :
    Red.rayFreq (out a p) = u p.1 * len p.2 := by
  have h := mul_pos ha (S_pos (p.1 0))
  simp only [Red.rayFreq, out, time, u, len_smul, abs_of_pos ha, abs_of_pos (inv_pos.mpr h)]
  field_simp

lemma width_out (p v : P) :
    Red.width (out 1 p) (fderiv ℝ (out 1) p v) =
      max (len (fderiv ℝ pun p.1 v.1) / len (pun p.1))
        (len (v.2 - (C (time p) * time v) • p.2) / len p.2) := by
  rw [Red.width, fderiv_out zero_lt_one]
  simp only [out, one_mul, one_smul, len_smul, time]
  rw [mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero (S_pos _).ne'))]

end

section
variable [Run] {r : ℋ ℝ}

lemma dom_width_aux {a b : ℋ ℝ} {x : ℋ (X 4)} {y : ℋ (X 3)}
    (ha : Ev (0 < a)) (hb : N.Mag 0 b) (hb' : Ev (0 ≤ b)) :
    N.g.Dom (max (len x / a) (len y / b)) r ↔ N.g.Dom x (a*r) ∧ N.g.Dom y r := by
  constructor
  · intro h
    have xn := Ev.all (len_nonneg x)
    have yn := Ev.all (len_nonneg y)
    exact ⟨Dom.of_len (by dominance), Dom.of_len (by dominance)⟩
  · rintro ⟨hx, hy⟩
    exact Dom.max (by dominance [hx.len]) (by dominance [hy.len])

/-- The differential to punctured phase is well conditioned, in
normalized variables (subpower losses). Direct triangular algebra
on the width formula. -/
lemma width_out_iff {p : ℋ P} (hp : Ev (Large p.1)) (hξ : N.Mag 0 p.2) (v : ℋ P) :
    N.g.Dom (Red.width (out 1 p) (fderiv ℝ (out 1) p v)) r ↔ N.g.Dom v r := by
  simp only [width_out, time]
  rw [dom_width_aux (hp.mono (fun h => len_pos.mpr h.ne)) hξ.len (Ev.all (len_nonneg _)),
    pun_condition hp]
  have hc := (C_sym (p.1 0)).val
  constructor
  · rintro ⟨hx, hy⟩
    exact hx.prodMk (by dominance! [hx.coord 0])
  · exact fun hv => ⟨hv.fst, by dominance! [hv.fst.coord 0, hv.snd]⟩

end

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
