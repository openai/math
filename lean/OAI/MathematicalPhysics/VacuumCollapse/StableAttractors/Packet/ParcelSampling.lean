module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sampling, inversion and spectral tails

We use the finite lattice in Burst.Pack for discrete Fourier analysis.
Lattice period ≍ K^(3p), mesh ≍ K^(-5p), frequency range ≍ K^(5p).

* Exact inversion on grid, via orthogonality by cyclic shifts.
* `ft_decay` via one-step differences: frequencies larger than the cap
  in even one axis give dust.
* `Sample.reconstruct` and corollaries: for symbol bounds with caps
  ≲ K^(4p), supported well inside the tile, reconstruction everywhere
  on tile to arbitrary precision, even with derivatives.
* Application to sealed profiles (`Envelope`).
* Stability of tuning and heart under small shifts (used in Modes and Filter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

open Net Gauge
open scoped Real

namespace PO
open scoped Price

variable [Epoch]

/-- Grid spacing. -/
def mesh : ℋ ℝ := 2*π*rad / line.card

/-! ## Pointwise lattice -/

section

variable [Cur]

theorem rad_pos : 0 < rad := Real.rpow_pos_of_pos K.pos _

theorem m_pos : 0 < m := Int.ceil_pos.mpr (Real.rpow_pos_of_pos K.pos _)

theorem line_countZ : (line.card : ℤ) = 2*m+1 := by
  unfold line
  rw [Int.card_Icc, Int.toNat_of_nonneg]
  · ring
  · have := m_pos; omega

theorem line_count : (line.card : ℝ) = 2*m+1 := by exact_mod_cast line_countZ

theorem line_pos : 0 < (line.card : ℝ) := by
  rw [line_count]
  have : 0 < (m : ℝ) := by exact_mod_cast m_pos
  positivity

theorem keys_count : keys.card = line.card ^ 3 := by simp [keys]

theorem keys_pos : 0 < (keys.card : ℝ) := by
  rw [keys_count, Nat.cast_pow]; exact pow_pos line_pos _

theorem key_mem (k : Key) : k ∈ keys ↔ ∀ i, k i ∈ line := by simp [keys]

theorem line_mem (j : ℤ) : j ∈ line ↔ |(j : ℝ)| ≤ m := by
  rw [line, Finset.mem_Icc, abs_le]; norm_cast

theorem mesh_pos : 0 < mesh :=
  div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) rad_pos) line_pos

theorem step_eq (j : ℤ) : step j = mesh * j := by unfold step mesh; ring

theorem mesh_period : mesh * line.card = 2*π*rad :=
  div_mul_cancel₀ _ line_pos.ne'

theorem mesh_half : mesh * ((m : ℝ) + 1/2) = π * rad := by
  have h := mesh_period
  rw [line_count] at h
  linarith only [h]

theorem step_m_lower : rad < step m := by
  rw [step_eq]
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by have := m_pos; omega)
  nlinarith [mesh_half, mesh_pos, Real.two_le_pi, rad_pos]

theorem step_bound {j : ℤ} (hj : j ∈ line) : |step j| < π * rad := by
  rw [step_eq, abs_mul, abs_of_pos mesh_pos, ← mesh_half]
  exact mul_lt_mul_of_pos_left (((line_mem _).mp hj).trans_lt (by linarith)) mesh_pos

theorem loc_tile {k : Key} (hk : k ∈ keys) : loc k ∈ tile :=
  (pi_norm_le_iff_of_nonneg (mul_pos Real.pi_pos rad_pos).le).mpr
    fun i => (step_bound ((key_mem _).mp hk i)).le

theorem angle_bound {k : Key} (hk : k ∈ keys) (i : Fin 3) : |eta k i * mesh| < π := by
  rw [eta, div_mul_eq_mul_div, mul_comm _ mesh, ← step_eq,
      abs_div, abs_of_pos rad_pos, div_lt_iff₀ rad_pos]
  exact step_bound ((key_mem _).mp hk i)

theorem key_neg {k : Key} (hk : k ∈ keys) : -k ∈ keys := by
  simp only [key_mem, line_mem, Pi.neg_apply, Int.cast_neg, abs_neg] at *
  exact hk

theorem tile_convex : Convex ℝ tile := by
  simpa [tile, Metric.closedBall] using convex_closedBall (0 : X 3) (π*rad)

private theorem near_line (x : ℝ) (hx : |x| ≤ π*rad) :
    ∃ j ∈ line, |step j - x| ≤ mesh := by
  let t := x / mesh
  have ht : |t| ≤ (m : ℝ)+1/2 := by
    unfold t
    rwa [abs_div, abs_of_pos mesh_pos, div_le_iff₀ mesh_pos, mul_comm, mesh_half]
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  -- Use floor, clamped on the left.
  let j := max (-m) ⌊t⌋
  have hj : j ∈ line := by
    refine Finset.mem_Icc.mpr ⟨le_max_left .., max_le (neg_le_self m_pos.le) ?_⟩
    rw [← Int.lt_add_one_iff, Int.floor_lt, Int.cast_add, Int.cast_one]
    exact hu.trans_lt (by linarith only)
  have hjt : |(j : ℝ)-t| ≤ 1 := by
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm]
    simp only [j, Int.cast_max, Int.cast_neg]
    exact ⟨max_le (by linarith only [hl]) ((Int.floor_le _).trans (by linarith only)),
      le_max_of_le_right (Int.sub_one_lt_floor _).le⟩
  refine ⟨j, hj, ?_⟩
  have he : step j - x = mesh * ((j : ℝ)-t) := by
    rw [step_eq, mul_sub, mul_div_cancel₀ _ mesh_pos.ne']
  rw [he, abs_mul, abs_of_pos mesh_pos]
  exact mul_le_of_le_one_right mesh_pos.le hjt

theorem near_key (x : X 3) (hx : x ∈ tile) : ∃ k ∈ keys, ‖loc k - x‖ ≤ mesh := by
  choose k hk hd using fun i => near_line (x i) ((norm_le_pi_norm x i).trans hx)
  exact ⟨k, (key_mem _).mpr hk, (pi_norm_le_iff_of_nonneg mesh_pos.le).mpr hd⟩

theorem eta_add (k l : Key) : eta (k+l) = eta k + eta l := by
  ext; simp [eta, add_div]

theorem eta_neg (k : Key) : eta (-k) = -eta k := by
  ext; simp [eta, neg_div]

theorem eta_sub (k l : Key) : eta (k-l) = eta k - eta l := by
  simp [sub_eq_add_neg, eta_add, eta_neg]

theorem plane_add (k l : Key) (x : X 3) :
    plane (k+l) x = plane k x * plane l x := by
  simp [plane, eta_add, add_dotProduct, cis_add]

theorem plane_shift (k : Key) (x y : X 3) :
    plane k (x+y) = plane k x * plane k y := by
  simp [plane, dotProduct_add, cis_add]

theorem plane_flip (k : Key) (x : X 3) : plane (-k) (-x) = plane k x := by
  simp [plane, eta_neg]

theorem plane_swap (k l : Key) : plane k (loc l) = plane l (loc k) := by
  simp only [plane, dotProduct, eta, loc, step_eq]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem loc_neg (k : Key) : loc (-k) = -loc k := by ext; simp [loc, step_eq]

omit [Epoch] [Cur] in
theorem dot_axis (x : X 3) (i : Fin 3) : dotProduct x (axis (X 3) i) = x i := by
  simp [dotProduct, axis_apply]

theorem plane_axis (k : Key) (a : ℝ) (i : Fin 3) :
    plane k (a • axis (X 3) i) = cis (eta k i * a) := by
  rw [plane, dotProduct_smul, dot_axis, smul_eq_mul, mul_comm]

end

section Orthogonality

omit [Epoch]

theorem cis_period (j : ℤ) : cis (2*π*j) = 1 := by
  unfold cis
  push_cast
  rw [show Complex.I * (2 * (π : ℂ) * j) = j * (2*π*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

theorem cis_lower {x : ℝ} (hx : |x| ≤ π) : 2/π * |x| ≤ ‖cis x - 1‖ := by
  have hx' : |x/2| ≤ π/2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
  have h := Real.mul_abs_le_abs_sin hx'
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [cis, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem cis_inj {x y : ℝ} (hx : |x| < π) (hy : |y| < π) (he : cis x = cis y) :
    x = y := by
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simpa using (abs_lt.mp hx).1) (by simpa using (abs_lt.mp hx).2.le)
    (by simpa using (abs_lt.mp hy).1) (by simpa using (abs_lt.mp hy).2.le) he
  simpa using congrArg Complex.im h

end Orthogonality

section
variable [Cur]

/-- Cyclic shift by one step on axis i. -/
def rot (i : Fin 3) (k : Key) : Key :=
  fun j => if j = i then (if k j = m then -m else k j + 1) else k j

private theorem rot_keys (i : Fin 3) {k : Key} (hk : k ∈ keys) : rot i k ∈ keys := by
  simp only [key_mem, line, Finset.mem_Icc] at hk ⊢
  intro j
  specialize hk j
  unfold rot
  split_ifs <;> omega

theorem rot_sum {E : Type} [AddCommMonoid E] (i : Fin 3) (f : Key → E) :
    ∑ k ∈ keys, f (rot i k) = ∑ k ∈ keys, f k := by
  have hi : InjOn (rot i) keys := by
    intro k hk l hl he
    ext j
    have hk := Finset.mem_Icc.mp ((key_mem _).mp hk j)
    have hl := Finset.mem_Icc.mp ((key_mem _).mp hl j)
    have h := congrFun he j
    unfold rot at h
    split_ifs at h <;> omega
  have he : keys.image (rot i) = keys :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ => rot_keys i)
      (Finset.card_image_iff.mpr hi).ge
  rw [← Finset.sum_image hi, he]

theorem rot_loc (i : Fin 3) (k : Key) :
    loc (rot i k) = loc k + mesh • axis (X 3) i -
      (if k i = m then 2*π*rad else 0) • axis (X 3) i := by
  ext j
  simp only [loc, rot, step_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, axis_apply]
  by_cases h : j = i
  · subst j
    simp only [ite_true, mul_one]
    split
    · rename_i he
      rw [Int.cast_neg, he]
      linarith only [mesh_half]
    · push_cast; ring
  · simp [h]

theorem plane_per (k : Key) (i : Fin 3) (x : X 3) :
    plane k (x + (2*π*rad) • axis (X 3) i) = plane k x := by
  have h : eta k i * (2*π*rad) = 2*π*(k i) := by
    rw [eta]; field_simp [rad_pos.ne']
  rw [plane_shift, plane_axis, h, cis_period, mul_one]

theorem rot_plane (k l : Key) (i : Fin 3) :
    plane k (loc (rot i l)) = plane k (loc l) * cis (eta k i * mesh) := by
  rw [rot_loc, ← plane_axis, ← plane_shift]
  split
  · rw [← plane_per k i, sub_add_cancel]
  · rw [zero_smul, sub_zero]

theorem orthog {k l : Key} (hk : k ∈ keys) (hl : l ∈ keys) :
    ∑ j ∈ keys, plane (k-l) (loc j) = if k = l then (keys.card : ℂ) else 0 := by
  split
  · rename_i he
    have ez : eta 0 = 0 := by ext; simp [eta]
    simp [he, plane, ez, cis_zero]
  · rename_i hne
    by_contra hs
    apply hne
    ext i
    have he := rot_sum i (fun j => plane (k-l) (loc j))
    simp only [rot_plane, ← Finset.sum_mul] at he
    have hu := mul_left_cancel₀ hs (he.trans (mul_one _).symm)
    rw [eta_sub, Pi.sub_apply, sub_mul] at hu
    have hh := cis_inj (angle_bound hk i) (angle_bound hl i)
      (by rw [← sub_add_cancel (eta k i * mesh) (eta l i * mesh), cis_add, hu, one_mul])
    have hi := mul_right_cancel₀ mesh_pos.ne' hh
    rw [eta, eta] at hi
    exact_mod_cast (div_left_inj' rad_pos.ne').mp hi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem invert (v : Key → E) {k : Key} (hk : k ∈ keys)
    {χ : Key → Key → ℂ}
    (ho : ∀ l ∈ keys, ∑ j ∈ keys, χ l j = if l = k then (keys.card : ℂ) else 0) :
    (keys.card : ℝ)⁻¹ • (∑ l ∈ keys, ∑ j ∈ keys, χ l j • v l) = v k := by
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem k hk]
  · rw [ho k hk, ite_eq_left rfl]
    have h (n : ℕ) : (n : ℂ) • v k = (n : ℝ) • v k := by simp only [Nat.cast_smul_eq_nsmul]
    rw [h, inv_smul_smul₀ keys_pos.ne']
  · intro l hl hne
    rw [ho l hl, ite_eq_right hne, zero_smul]

theorem synth_ft (f : X 3 → E) {k : Key} (hk : k ∈ keys) :
    synth (ft f) (loc k) = f (loc k) := by
  have h (j l : Key) : plane j (loc k) * plane (-j) (loc l) = plane (k-l) (loc j) := by
    rw [plane_swap, plane_swap (-j), loc_neg, ← plane_flip l, neg_neg, ← plane_add,
      sub_eq_add_neg]
  unfold synth ft
  have e (z : ℂ) (a : ℝ) (s : Key → E) :
      z • a • (∑ l ∈ keys, s l) = a • ∑ l ∈ keys, z • s l := by rw [smul_comm, ← Finset.smul_sum]
  simp only [e, smul_smul, h, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  exact invert (fun l => f (loc l)) hk (fun l hl => by rw [orthog hk hl]; simp only [eq_comm])

theorem ft_synth (v : Key → E) {k : Key} (hk : k ∈ keys) :
    ft (synth v) k = v k := by
  unfold ft
  have h (l j : Key) : plane (-k) (loc j) * plane l (loc j) = plane (l-k) (loc j) := by
    rw [mul_comm, ← plane_add, sub_eq_add_neg]
  -- Distribute inner sum.
  have he (j : Key) :
      plane (-k) (loc j) • synth v (loc j) =
      ∑ l ∈ keys, plane (l-k) (loc j) • v l := by
    simp only [synth, Finset.smul_sum, smul_smul, h]
  rw [Finset.sum_congr rfl (fun j _ => he j), Finset.sum_comm]
  exact invert v hk (fun l hl => orthog hl hk)

end

/-! ## Plane calculus -/

abbrev imaginary (x : ℝ) := Complex.I * (x : ℂ)

def imagL : ℝ →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM

omit [Epoch] in
theorem pd_cis {n : ℕ} {f : X n → ℝ} {x : X n}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i (fun y => cis (f y)) x = cis (f x) * imaginary (pd i f x) := by
  rw [show (fun y => cis (f y)) = fun y => Complex.exp (imagL (f y)) from rfl]
  have h : DifferentiableAt ℝ (fun y => imagL (f y)) x := imagL.differentiableAt.comp _ hf
  rw [pd_scalar i (Complex.hasDerivAt_exp _) h, pd_clm]
  · rfl
  · exact hf

section
open scoped Est
variable [Cur]

theorem plane_diff (k : Key) : Differentiable ℝ (plane k) := by
  intro x
  have : CAt 1 (plane k) x := by unfold plane cis; est
  exact this.diff1

theorem plane_pd (k : Key) (x : X 3) (i : Fin 3) :
    pd i (plane k) x = plane k x * imaginary (eta k i) := by
  have he : pd i (dotCLM _ (eta k)) x = eta k i := by
    rw [pd, ContinuousLinearMap.fderiv]
    exact dot_axis _ _
  rw [← he]
  exact pd_cis (x := x) (dotCLM _ (eta k)).differentiableAt i

theorem synth_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : Key → E) (i : Fin 3) :
    pd i (synth v) = synth (fun k => imaginary (eta k i) • v k) := by
  ext x
  unfold synth
  rw [pd_sum i (f := fun k x => plane k x • v k) (fun k _ =>
    (plane_diff k x).smul (differentiableAt_const _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_smul i (plane_diff k x) (differentiableAt_const _), pd_const, smul_zero, add_zero,
    plane_pd, smul_smul]

end

theorem plane_sym {k : ℋ Key} {c : ℋ (X 3)} (h : ∀ i, K.g.Dom (eta k i) (c i)) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (plane k) x c 1 := by
  refine sym_cis (Drift.of_linear (dotCLM _ (eta k)) (fun i => ?_))
  simp only [one_mul]
  exact (h i).congr (Ev.all (dot_axis _ _).symm)

/-! ## Lattice estimates -/

theorem p_pos : 0 < Ep.p := Epoch.tiny_pos _
theorem rad_mag : K.Mag (3*Ep.p) rad := by unfold rad; dust []

theorem m_mag : K.Mag (8*Ep.p) (m : ℋ ℝ) := by
  unfold m
  let a : ℋ ℝ := K.val ^ (8*Ep.p)
  have hl : Ev (a ≤ (⌈a⌉ : ℝ)) := Ev.all (Int.le_ceil _)
  have hu : Ev ((⌈a⌉ : ℝ) < a+1) := Ev.all (Int.ceil_lt_add_one _)
  have hp : Ev (0 < (⌈a⌉ : ℝ)) := Ev.all (by exact_mod_cast m_pos)
  dust +zeta +defeq [p_pos, hl, hu, hp, show Ev (0 < a) from Ev.all (Real.rpow_pos_of_pos K.pos _)]

theorem count_mag : K.Mag (8*Ep.p) (line.card : ℋ ℝ) := by
  simp only [line_count]
  dust [p_pos, m_mag]

theorem mesh_mag : K.Mag (-5*Ep.p) mesh := by
  unfold mesh
  dust [rad_mag, Real.pi_pos, count_mag]

theorem keys_mag : K.Mag (24*Ep.p) (keys.card : ℋ ℝ) := by
  simp only [keys_count, Nat.cast_pow]
  dust +defeq [count_mag]

theorem keys_modt : K.Modt (keys.card : ℋ ℝ) := by dust [keys_mag]

theorem eta_bound {k : ℋ Key} (hk : Ev (k ∈ keys)) : K.Bd (5*Ep.p) (eta k) := by
  have hd : K.g.Dom (eta k) (K.val ^ (5*Ep.p)) := by
    refine Dom.pi fun i => ?_
    dust [mesh_mag, show Ev (|eta k i * mesh| < π) by evt [hk]; exact angle_bound hk i]
  dust [hd]

theorem eta_coord_bound {k : ℋ Key} (hk : Ev (k ∈ keys)) (i : Fin 3) :
    K.Bd (5*Ep.p) (eta k i) := by
  dust [eta_bound hk, show Ev (‖eta k i‖ ≤ ‖eta k‖) from Ev.all (norm_le_pi_norm _ _)]

theorem key_of_eta {k : ℋ Key} (h : ¬ K.Lo (5*Ep.p) (eta k)) : Ev (k ∈ keys) := by
  simp only [key_mem, line_mem]
  refine Ev.forall_iff.mpr (fun i => ?_)
  have hd : Ev (|(k i : ℝ)| ≤ rad * ‖eta k‖) := by
    evt []
    rw [← div_le_iff₀' rad_pos, ← abs_of_pos rad_pos, ← abs_div]
    exact norm_le_pi_norm (eta k) i
  dust [hd, h, rad_mag, m_mag, show Ev (0 < (m : ℝ)) from Ev.all (by exact_mod_cast m_pos)]

/-- Frequencies approx given target (for centering the phase). -/
theorem axial_eta (a : ℋ ℝ) :
    ∃ k : ℋ Key, K.g.Dom (eta k 0 - a) rad⁻¹ ∧ Ev (X.tail (eta k) = 0) := by
  let k : ℋ Key := Fin.cons ⌊a * rad⌋ (fun _ => 0)
  refine ⟨k, Dom.of_le ?_, ?_⟩
  · evt []
    simp only [k, eta, Fin.cons_zero, Real.norm_eq_abs]
    rw [div_sub' rad_pos.ne', mul_comm rad a, abs_div, abs_of_pos rad_pos,
      abs_of_pos (inv_pos.mpr rad_pos), div_le_iff₀ rad_pos, inv_mul_cancel₀ rad_pos.ne']
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one _).le
  · evt []
    ext
    simp [X.tail, eta, k]

section
omit [Epoch]

theorem count_line {S : ℋ (Finset ℤ)} {r : ℋ ℝ} (hr : K.Lo 0 r)
    (h : ∀ j : ℋ ℤ, Ev (j ∈ S) → K.g.Dom (j : ℋ ℝ) r) :
    K.g.Dom (S.card : ℋ ℝ) r := by
  obtain ⟨a, ha, he⟩ := Dom.uniform (p := fun j => j ∈ S)
    (x := fun j : ℤ => (j : ℝ)) (a := fun _ => r) h
  have hb : Ev ((S.card : ℝ) ≤ 2 * (a * |r|) + 1) := by
    evt [he]
    let n := ⌊a * |r|⌋
    have hn : 0 ≤ n := Int.floor_nonneg.mpr (mul_nonneg (by linarith [he.1]) (abs_nonneg _))
    have hs : S ⊆ Finset.Icc (-n) n := by
      intro j hj
      have : |j| ≤ n := Int.le_floor.mpr (by rw [Int.cast_abs]; exact he.2 j hj)
      exact Finset.mem_Icc.mpr (abs_le.mp this)
    have hc : (S.card : ℤ) ≤ n + 1 - -n := by
      have he' := Finset.card_le_card hs
      rw [Int.card_Icc] at he'
      omega
    have hc' : (S.card : ℝ) ≤ (n : ℝ) + 1 - -(n : ℝ) := by exact_mod_cast hc
    linarith only [hc', Int.floor_le (a * |r|)]
  dust [show Ev (0 ≤ (S.card : ℝ)) from Ev.all (Nat.cast_nonneg _), hb, hr, ha]

theorem count_keys {S : ℋ (Finset Key)} {r : ℋ ℝ} (hr : K.Lo 0 r)
    (h : ∀ k : ℋ Key, Ev (k ∈ S) → ∀ i, K.g.Dom (k i : ℋ ℝ) r) :
    K.g.Dom (S.card : ℋ ℝ) (r ^ 3) := by
  let T : ℋ (Fin 3 → Finset ℤ) := fun i => S.image fun k => k i
  have ht (i : Fin 3) : K.g.Dom ((T i).card : ℋ ℝ) r := by
    apply count_line hr
    intro j hj
    simp only [T, Finset.mem_image] at hj
    obtain ⟨k, hk⟩ := Ev.exists_iff.mp hj
    obtain ⟨hk, he⟩ := Ev.and_iff.mp hk
    exact (h _ hk i).congr (by evt [he]; rw [he])
  have hs : Ev ((S.card : ℝ) ≤ (T 0).card * (T 1).card * (T 2).card) := by
    evt []
    have hh : S ⊆ Fintype.piFinset T :=
      fun k hk => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hk
    have hc := Finset.card_le_card hh
    rw [Fintype.card_piFinset, Fin.prod_univ_three] at hc
    exact_mod_cast hc
  dust [show Ev (0 ≤ (S.card : ℝ)) from Ev.all (Nat.cast_nonneg _), hs, ht 0, ht 1, ht 2]

end

/-! ## Axial spectral decay

Support well inside tile along differentiated axis. No assumption
on transverse support. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

section

variable {f : ℋ (X 3 → E)} {c : ℋ (X 3)} {A : ℋ ℝ} {i : Fin 3} {k : ℋ Key}

/-- Support condition on a single axis: identically zero where that coordinate
has order at least that of the lattice period. -/
def Focus (f : ℋ (X 3 → E)) (i : Fin 3) : Prop :=
  ∀ x : ℋ (X 3), K.Lo (3*Ep.p) (x i : ℋ ℝ) → Ev (f x = 0)

def diff [Cur] (i : Fin 3) (f : X 3 → E) (x : X 3) : E :=
  f (x + mesh • axis (X 3) i) - f x

omit [NormedSpace ℂ E] in
theorem Focus.diff (h : Focus f i) : Focus (diff i f) i := by
  intro x hx
  have hs : K.Lo (3*Ep.p) (fun [_] => (x + mesh • axis (X 3) i) i) := by
    simp only [Pi.add_apply, Pi.smul_apply, axis_apply, ite_true, smul_eq_mul, mul_one]
    dust [hx, mesh_mag, p_pos]
  evt [h x hx, h _ hs] with hx hs
  rw [PO.diff, hx, hs, sub_zero]

theorem diff_sym (h : ∀ x : ℋ (X 3), K.g.Sym ⊤ f x c A) (i : Fin 3)
    (x : ℋ (X 3)) :
    K.g.Sym ⊤ (diff i f) x c (mesh * (A * c i)) :=
  step_sym i mesh (fun _ _ => ⟨(h _).uc, (h _).pd _ le_top⟩)

omit [NormedSpace ℂ E] in
theorem Focus.off (hf : Focus f i) : Ev (∀ x, rad ≤ |x i| → f x = 0) := by
  refine Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr fun hx => hf x ?_)
  dust [hx, rad_mag, show Ev (0 < rad) from Ev.all rad_pos]

theorem ft_diff (hf : Focus f i) (k : ℋ Key) :
    Ev (ft (diff i f) k = (cis (eta k i * mesh)-1) • ft f k) := by
  evt [hf.off] with hb
  have h (l : Key) : f (loc l + mesh • axis (X 3) i) = f (loc (rot i l)) := by
    by_cases hl : l i = m
    · rw [hb, hb]
      · change rad ≤ |step (rot i l i)|
        have : step (-m) = -step m := by simp [step_eq]
        rw [rot, ite_eq_left rfl, ite_eq_left hl, this, abs_neg]
        exact step_m_lower.le.trans (le_abs_self _)
      · simp only [Pi.add_apply, Pi.smul_apply, axis_apply, ite_true, smul_eq_mul, mul_one, loc, hl]
        exact (le_add_of_le_of_nonneg step_m_lower.le mesh_pos.le).trans (le_abs_self _)
    · rw [rot_loc, ite_eq_right hl, zero_smul, sub_zero]
  let g := fun x => f (x + mesh • axis (X 3) i)
  change four k (g-f) = _
  rw [map_sub, sub_smul, one_smul]
  suffices ft g k = cis (eta k i * mesh) • ft f k from congrArg₂ (· - ·) this rfl
  unfold ft
  rw [smul_comm (cis _), ← rot_sum i (fun l => _ • f (loc l)), Finset.smul_sum (r := cis _)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold g
  rw [h l, smul_smul, rot_plane, eta_neg, Pi.neg_apply, neg_mul,
    mul_left_comm, cis_cancel, mul_one]

/-- Discrete integration by parts. A one-step difference multiplies Fourier coefficients
by a factor of size mesh × frequency, but costs only mesh × cap. Iterate. -/
theorem ft_decay (h : ∀ x : ℋ (X 3), K.g.Sym ⊤ f x c A)
    (hf : Focus f i) (hk : Ev (k ∈ keys)) (he : ¬ K.g.Dom (eta k i) (c i)) :
    Dust (ft f k) A := by
  have hr : ¬ K.Lo 0 (c i / eta k i) := by dust [he]
  obtain ⟨b, hb, hbr⟩ := Scale.not_lo_iff.mp hr
  have hm : K.g.Dom (eta k i * mesh) ‖cis (eta k i * mesh) - 1‖ := by
    have hle : Ev (2/π * |eta k i * mesh| ≤ ‖cis (eta k i * mesh) - 1‖) := by
      evt [hk]; exact cis_lower (angle_bound hk i).le
    dust [hle, Real.pi_pos]
  have hn (n : ℕ) : K.g.Dom (ft f k) (A * K.val ^ ((n : ℝ)*b)) := by
    induction n generalizing f A with
    | zero =>
      exact (dom_ft (fun i _ => (h (loc i)).val) k).trans (by dust [])
    | succ n ih =>
      dust [ih (diff_sym h i) hf.diff, ft_diff hf k, he, mesh_mag, hbr, hm]
  intro a
  obtain ⟨n, hh⟩ := exists_nat_gt (a/b)
  dust [hn n, (div_lt_iff_of_neg hb).mp hh]

end

/-! ## Reconstruction -/

section

variable {n : ℕ}

omit [Epoch] [NormedSpace ℂ E] in
theorem dust_cost {c d : ℋ (X n)} {A : ℋ ℝ} (w : List (Fin n)) {z : ℋ E}
    (hc : ∀ i, K.Modt (c i : ℋ ℝ)) (hd : ∀ i, K.Lo 0 (d i : ℋ ℝ))
    (hz : Dust z (A * (w.map c).prod)) : Dust z (A * (w.map d).prod) := by
  have h (v : List (Fin n)) : K.Modt (v.map c).prod ∧ K.Lo 0 (v.map d).prod := by
    induction v with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      constructor <;> dust []
    | cons i v ih =>
      simp only [List.map_cons, List.prod_cons]
      constructor <;> dust [ih, hc i, hd i]
  dust [hz, h w]

omit [Epoch] in
theorem sharp_cost {c d : ℋ (X n)} {A B : ℋ ℝ} {f : ℋ (X n → E)} {x : ℋ (X n)}
    (hc : ∀ i, K.Modt (c i : ℋ ℝ)) (hd : ∀ i, K.Lo 0 (d i : ℋ ℝ))
    (h : K.g.Sym ⊤ f x c B) (hb : Dust B A) :
    K.g.Sym ⊤ f x d A := by
  refine ⟨h.uc, fun w _ _ => (dust_cost w hc hd ?_).dom⟩
  dust [hb, h.bound w le_top]

end

@[price_unfold] def high : ℋ ℝ := K.val ^ (4*Ep.p)

/-- Function suitable for sampling. -/
structure Sample (f : ℋ (X 3 → E)) (A : ℋ ℝ) : Prop where
  sym (x : ℋ (X 3)) : K.g.Sym ⊤ f x (fun _ => high) A
  focus (i : Fin 3) : Focus f i

section

variable {f : ℋ (X 3 → E)} {A : ℋ ℝ} {x : ℋ (X 3)}

/-- Reconstruction already has good caps (amplitude loses lattice size). -/
theorem Sample.synth (hf : Sample f A) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (synth (ft f)) x (fun _ => high) (A * K.val ^ (24*Ep.p)) := by
  unfold Net.synth
  refine (sym_sum (A := A) (f := fun k y => plane k y • ft f k) (fun k hk => ?_)).mono
    (by dust [keys_mag])
  by_cases ht : Dust (ft f k) A
  · refine sharp_cost ?_ ?_ ((plane_sym (c := fun _ => K.val ^ (5*Ep.p))
      (fun i => by dust [eta_coord_bound hk i]) x).smul (Sym.const Dom.self_norm)) ?_
    · intro; dust []
    · intro; dust [p_pos]
    · dust [ht]
  · have h := dom_ft (fun i _ => (hf.sym (loc i)).val) k
    refine ((plane_sym ?_ x).smul (Sym.const h)).mono (by dust [])
    intro i
    exact not_not.mp fun he => ht (ft_decay hf.sym (hf.focus i) hk he)

/-- A function vanishing at lattice nodes gains mesh × cap, by MVT plus renewal. -/
private theorem improve (h : ∀ y : ℋ (X 3), Ev (y ∈ tile) →
      K.g.Sym ⊤ f y (fun _ => high) A)
    (hz : ∀ k : ℋ Key, Ev (k ∈ keys) → Ev (f (loc k) = 0))
    (hx : Ev (x ∈ tile)) :
    K.g.Sym ⊤ f x (fun _ => high) (A * K.val ^ (-Ep.p)) := by
  refine (Ready.cube ?_ ?_).renew ⟨Ep.p, fun y hy => (h y hy).mono (by dust [])⟩ ?_ hx
  · exact Ev.all (mul_nonneg Real.pi_pos.le rad_pos.le)
  · intro; dust [Real.pi_pos, rad_mag, p_pos]
  · intro y hy
    obtain ⟨k, hk⟩ := Ev.exists_iff.mp (hy.mono (fun hy => near_key y hy))
    obtain ⟨hk, hd⟩ := Ev.and_iff.mp hk
    refine (step_value (x := loc k) (v := y-loc k) (fun t ht => h _ ?_) ?_).congr ?_
    · evt [hk, hy, ht]; exact tile_convex.add_smul_sub_mem (loc_tile hk) hy ht
    · intro i
      simp only [Axes.coord_pi]
      have hd' : Ev (‖(y - loc k) i‖ ≤ mesh) := by
        evt [hd]; exact (norm_le_pi_norm _ _).trans ((norm_sub_rev _ _).le.trans hd)
      dust [hd', mesh_mag]
    · evt [hz k hk] with hz
      rw [add_sub_cancel, hz, sub_zero]

/-- Sampling error is negligible to all orders: iterate the gain using exact inversion. -/
theorem Sample.reconstruct (hf : Sample f A) (hx : Ev (x ∈ tile)) (a : ℝ) :
    K.g.Sym ⊤ (fun y => Net.synth (ft f) y - f y) x (fun _ => high) (A * K.val ^ a) := by
  have h (n : ℕ) : K.g.Sym ⊤ (fun y => Net.synth (ft f) y - f y) x (fun _ => high)
      (A * K.val ^ ((24-(n : ℝ))*Ep.p)) := by
    induction n generalizing x with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      exact (hf.synth x).sub ((hf.sym x).mono (by dust [p_pos]))
    | succ n ih =>
      refine (improve (fun y hy => ih hy) (fun k hk => ?_) hx).mono (by dust [])
      evt [hk]; rw [synth_ft _ hk, sub_self]
  obtain ⟨n, hn⟩ := exists_nat_gt (24 - a/Ep.p)
  exact (h n).mono (by dust [(lt_div_iff₀ p_pos).mp (sub_lt_comm.mp hn)])

theorem Sample.rec_val (hf : Sample f A) (hx : Ev (x ∈ tile)) :
    Dust (Net.synth (ft f) x - f x) A :=
  fun a => (hf.reconstruct hx a).val

theorem diff_synth [Cur] (v : Key → E) (i : Fin 3) (j : ℕ) :
    pds (List.replicate j i) (synth v) =
      synth (fun k => imaginary (eta k i)^j • v k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, pds_cons, ih, synth_pd, smul_smul, pow_succ']

theorem Sample.ft_rep (hf : Sample f A) (i : Fin 3) (j : ℕ) {k : ℋ Key} (hk : Ev (k ∈ keys)) :
    Dust (ft (pds (List.replicate j i) f) k - imaginary (eta k i)^j • ft f k) A := by
  let w := List.replicate j i
  refine (dust_ft_sub (g := pds w (Net.synth (ft f))) (fun l hl => ?_) k).trans (Dust.of_eq ?_)
  · have hx : Ev (loc l ∈ tile) := by evt [hl]; exact loc_tile hl
    apply Dust.symm
    intro r
    refine (((hf.reconstruct hx (r - 4*Ep.p*j)).bound w le_top).trans ?_).congr ?_
    · simp only [w, List.map_replicate, List.prod_replicate]
      dust []
    · evt [(hf.synth (loc l)).uc w.length le_top, (hf.sym (loc l)).uc w.length le_top] with hg hf
      exact pds_sub w hg hf
  · evt [hk]
    rw [diff_synth]
    exact ft_synth _ hk

omit [Epoch] in
private theorem wrap {r p u : ℝ} (hr : 0 < r) (hp : 2*r ≤ p) (hu : |u| ≤ p+r) :
    ∃ b, |u+b| ≤ p ∧ (b = 0 ∨ ((b = 2*p ∨ b = -(2*p)) ∧ r ≤ |u| ∧ r ≤ |u+b|)) := by
  by_cases h : |u| ≤ p
  · exact ⟨0, by simpa, Or.inl rfl⟩
  have hu' := (show r ≤ p by linarith only [hr, hp]).trans (le_of_not_ge h)
  rw [abs_le] at hu h
  rcases not_and_or.mp h with h | h
  · refine ⟨2*p, abs_le.mpr ⟨?_, ?_⟩, Or.inr ⟨Or.inl rfl, hu', le_trans ?_ (le_abs_self _)⟩⟩
    all_goals linarith
  · refine ⟨-(2*p), abs_le.mpr ⟨?_, ?_⟩, Or.inr ⟨Or.inr rfl, hu', le_trans ?_ (neg_le_abs _)⟩⟩
    all_goals linarith

/-- Also for small shifts out of the tile, by periodicity. -/
theorem Sample.rec_step (hf : Sample f A) (hx : Ev (x ∈ tile))
    (i : Fin 3) {a : ℋ ℝ} (ha : Ev (|a| ≤ rad)) :
    Dust (Net.synth (ft f) (x + a • axis (X 3) i) - f (x + a • axis (X 3) i)) A := by
  let y : ℋ (X 3) := x + a • axis (X 3) i
  suffices Ev (∃ z ∈ tile, Net.synth (ft f) z - f z = Net.synth (ft f) y - f y) by
    obtain ⟨z, hz⟩ := Ev.exists_iff.mp this
    obtain ⟨hz, he⟩ := Ev.and_iff.mp hz
    exact (hf.rec_val hz).congr he
  evt [hx, ha, (hf.focus i).off] with hx ha off
  have tile_iff (z : X 3) : z ∈ tile ↔ ∀ j, |z j| ≤ π * rad :=
    pi_norm_le_iff_of_nonneg (mul_pos Real.pi_pos rad_pos).le
  rw [tile_iff] at hx
  have hu : |y i| ≤ π*rad + rad := by
    simpa [y, axis_apply] using (abs_add_le _ _).trans (add_le_add (hx i) ha)
  obtain ⟨b, hz, hb⟩ := wrap rad_pos (mul_le_mul_of_nonneg_right Real.two_le_pi rad_pos.le) hu
  refine ⟨y + b • axis (X 3) i, (tile_iff _).mpr ?_, ?_⟩
  · intro j
    by_cases he : j = i
    · simpa [he, axis_apply] using hz
    · simpa [y, he, axis_apply] using hx j
  · rcases hb with rfl | ⟨hb, hy, hz⟩
    · simp
    rw [off _ hy, off _ (by simpa [axis_apply] using hz)]
    refine congrArg (· - _) (Finset.sum_congr rfl fun k _ => congrArg (· • ft f k) ?_)
    rw [← mul_assoc] at hb
    rcases hb with rfl | rfl
    · exact plane_per k i y
    · rw [← plane_per k i, neg_smul, add_assoc, neg_add_cancel, add_zero]

end

theorem ft_plane [Cur] (f : X 3 → E) (j k : Key) :
    ft (fun y => plane j y • f y) k = ft f (k-j) := by
  unfold ft
  simp only [smul_smul, ← plane_add, show -(k-j) = -k + j by abel]

section

variable {I V : Type} [NormedAddCommGroup V]

omit [Epoch] in
theorem modt_card {s t : ℋ (Finset I)} (h : Ev (s ⊆ t)) (ht : K.Modt (t.card : ℋ ℝ)) :
    K.Modt (s.card : ℋ ℝ) := by
  have hd : Ev (|(s.card : ℝ)| ≤ t.card) := by
    evt [h]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Finset.card_le_card h
  dust [hd, ht]

/- Matching sum over subset, if omitted terms negligible. -/

omit [Epoch] in
theorem dust_subset {s t : ℋ (Finset I)} {A : ℋ ℝ} {v : ℋ (I → V)}
    (ht : K.Modt (t.card : ℋ ℝ)) (hst : Ev (s ⊆ t))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → ¬ Ev (i ∈ s) → Dust (v i) A) :
    Dust ((∑ i ∈ t, v i) - ∑ i ∈ s, v i) A := by
  classical
  have hd : Dust (∑ i ∈ t \ s, v i) A := by
    refine Dust.sum (modt_card (Ev.all (fun hi => Finset.sdiff_subset hi)) ht) ?_
    simp only [Finset.mem_sdiff, Ev.and_iff, Ev.not_iff]
    exact fun i hi => h i hi.1 hi.2
  exact hd.congr (by evt [hst]; exact Finset.sum_sdiff_eq_sub hst)

end

end PO

open PO

/-! ## Applied to envelopes -/

section

variable [Epoch] [Ladder] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℋ Parcel}
    {f : ℋ (X 3 → E)} {A : ℋ ℝ} {k : ℋ Key}

theorem Envelope.seal_sym (hf : Envelope p f A) (hp : Shape p) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (p.sealAt f) x (fun _ => p.tone) A :=
  hp.peel_sym (hf.seal_env hp x)

theorem Shape.focus (hp : Shape p) (f : ℋ (X 3 → E)) (i : Fin 3) :
    PO.Focus (p.sealAt f) i := by
  intro x hx
  have hn : ¬ Ev (x ∈ p.box) := by
    intro he
    dust [hx, hp.box_size he, show Ev (‖x i‖ ≤ ‖x‖) from Ev.all (norm_le_pi_norm _ _)]
  evt [hp.seal_off (f := f) hn] with h
  exact h.eq_of_nhds

theorem Envelope.sample (hf : Envelope p f A) (hp : Shape p) : Sample (p.sealAt f) A :=
  ⟨fun x => (hf.seal_sym hp x).cost (by intro i; dust [hp.tone_hi]), hp.focus _⟩

theorem Envelope.hear_freq (hf : Envelope p f A) (hp : Shape p)
    (hk : Ev (k ∈ keys)) (hn : ¬ Dust (p.hear f k) A) : K.g.Dom (eta k) p.tone :=
  Dom.pi fun i => not_not.mp fun he =>
    hn (ft_decay (hf.seal_sym hp) (hp.focus _ i) hk he)

end

section Heart

theorem PO.tolerance {a b c : ℋ ℝ} {r : ℝ}
    (h : ∀ n : ℕ, Ev (|a| ≤ (r + (n+1 : ℝ)⁻¹) * c))
    (he : Ev (0 < c))
    (hd : ¬ K.g.Dom c (b-a)) (n : ℕ) :
    Ev (|b| ≤ (r + (n+1 : ℝ)⁻¹) * c) := by
  let d : ℝ := (n+1 : ℝ)⁻¹ - (↑(n+1 : ℕ) + 1 : ℝ)⁻¹
  have hd0 : 0 < d := by
    exact sub_pos.mpr ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by simp))
  have hs : Ev (0 < d*c) := by evt [he]; positivity
  have hle : Ev (|b-a| ≤ d*c) := by dust [hd, hd0, hs]
  evt [hle, h (n+1)] with hle ha
  dsimp only [d] at hle
  linarith only [ha, hle, abs_sub_abs_le_abs_sub b a]

variable {p : ℋ Parcel}

theorem Tuned.move {a b : ℋ ℝ} (ha : Tuned p a) (hd : ¬ K.g.Dom p.tone (b-a)) :
    Tuned p b := by
  intro n
  have h : ¬ K.g.Dom (1 : ℋ ℝ) ((-b / p.tone-1) - (-a / p.tone-1)) := by
    simp only [sub_sub_sub_cancel_right, ← sub_div, neg_sub_neg]
    dust [hd, show Ev (a-b = -(b-a)) by evt []; abel]
  simpa only [mul_one] using
    tolerance (fun n => by simpa only [mul_one] using ha n) (Ev.all zero_lt_one) h n

variable [Epoch] [Ladder] {x y : ℋ (X 3)}

theorem Heart.move (hx : Heart p x) (hp : Shape p)
    (hs : ∀ n : ℕ, Ev (n * ‖y-x‖ ≤ p.width))
    (ho : Ev (‖X.tail (y-x)‖ * p.width ≤ 1))
    (hr : Ev (p.ribbon = true) →
      (¬ K.g.Dom Ep.shutter (y 0 - x 0)) ∧ K.g.Dom (X.tail (y-x)) (Ep.diffB * p.waist)) :
    Heart p y := by
  constructor
  · intro n
    evt [hx.small (2*n), hs (2*n)] with h1 h2
    have hb : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
    push_cast at h1 h2
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]
  · intro n
    evt [hx.off (n+1), ho, hp.wide_pos] with h1 ho hw
    have hb : ‖X.tail x‖ ≤ ‖X.tail y‖ + ‖X.tail (y-x)‖ := by
      simpa using norm_sub_le (X.tail y) (X.tail (y-x))
    push_cast at h1
    linarith only [h1, ho, mul_le_mul_of_nonneg_right hb hw.le]
  · intro h n
    refine tolerance (hx.shutter h) (Ev.all (Real.rpow_pos_of_pos H.pos _)) ?_ n
    simpa only [sub_sub_sub_cancel_right] using (hr h).1
  · intro h
    refine ((hr h).2.add (hx.ribbon h)).congr ?_
    evt []; rw [← X.tail_add, sub_add_sub_cancel]

theorem Heart.move_small (hx : Heart p x) (hp : Shape p)
    (hd : ¬ K.Lo 0 (p.tone * ‖y-x‖)) : Heart p y := by
  have ht : Ev (‖X.tail (y-x)‖ ≤ ‖y-x‖) := Ev.all (X.norm_tail_le _)
  apply hx.move hp
  · intro n
    dust [hd, hp.tone_lo, hp.wide_mag, hp.wide_pos]
  · dust [ht, hd, hp.tone_lo, hp.wide_mag]
  · intro h
    have hz : Ev (‖y 0 - x 0‖ ≤ ‖y-x‖) := Ev.all (norm_le_pi_norm (y-x) 0)
    constructor
    · dust [hz, hd, hp.rib h]
    · dust [ht, hd, hp.rib h]

omit [Epoch] [Ladder] in
theorem PO.axis_norm {n : ℕ} (i : Fin n) : ‖axis (X n) i‖ = 1 := by
  change ‖(Pi.single i 1 : Fin n → ℝ)‖ = 1
  rw [Pi.norm_single, norm_one]

theorem Heart.move_z (hx : Heart p x) (hp : Shape p) {a : ℋ ℝ}
    (hs : ∀ n : ℕ, Ev (n * |a| ≤ p.width)) (hd : K.Bd 0 (p.tone * a)) :
    Heart p (x + a • axis (X 3) 0) := by
  have ht : X.tail (axis (X 3) 0) = 0 := by ext; simp [X.tail, axis_apply]
  apply hx.move hp
  · intro n
    simpa only [add_sub_cancel_left, norm_smul, axis_norm, mul_one, Real.norm_eq_abs] using hs n
  · evt []; simp [ht]
  · intro h
    simp only [add_sub_cancel_left, X.tail_smul, ht, smul_zero]
    refine ⟨?_, Dom.zero⟩
    simp only [Pi.add_apply, Pi.smul_apply, axis_apply, ite_true, smul_eq_mul, mul_one,
      add_sub_cancel_left]
    dust [hd, hp.rib h]

end Heart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
