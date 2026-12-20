module

public import OAI.NumberTheory.BSD.C14.Detect.Flight
public import OAI.NumberTheory.BSD.C14.Detect.Logic
public import OAI.NumberTheory.BSD.C14.Row
public import OAI.NumberTheory.BSD.C13.Page

/-!
# Parameters for one detection step

Given sizes, for every sufficiently large output width; then given a bound on
generic fees in the interpolation slot, for all large parameters the
estimates are sufficient and each row and edge determine a transfer problem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Filter Mixed

/-- Tolerance in depth and leakage. -/
def δ : ℚ := 1e-300

/-- Slope tolerance at peel step. -/
def tol : ℝ := δ / 4

lemma cast_δ : (δ:ℝ) = 1e-300 := by unfold δ; push_cast; rfl
lemma δ_pos : 0 < δ := by rw [← Rat.cast_lt (K := ℝ), cast_δ]; push_cast; money
lemma δ_lt : δ < 1 := by rw [← Rat.cast_lt (K := ℝ), cast_δ]; push_cast; money
lemma tol_pos : 0 < tol := div_pos (by exact_mod_cast δ_pos) (by norm_num)
lemma tol_lt : tol < 1 :=
  (div_lt_self (by exact_mod_cast δ_pos) (by norm_num)).trans (by exact_mod_cast δ_lt)

def toll (u : Param) : ℝ := u.X ^ (-1/32 : ℝ)

/-- Price limit for each leaf in interpolation lemma. -/
def leafCost (u : Param) (K : ℝ) : ℝ :=
  toll u + 12/u.T + 4*K/u.T

def chip (u : Param) : ℚ := u.wid / (u.D:ℚ)^2

lemma chip_pos (u : Param) : 0 < chip u :=
  div_pos (by exact_mod_cast u.wid_pos)
    (pow_pos (by exact_mod_cast u.D_pos) _)

lemma chip_lt (u : Param) : chip u < u.wid :=
  div_lt_self (by exact_mod_cast u.wid_pos)
    (by exact_mod_cast (show (1 : ℝ) < (u.D:ℝ)^2 by money))

lemma d_chip (u : Param) : u.d * chip u ≤ 1 := by
  exact_mod_cast (show (u.d:ℝ) * (chip u : ℝ) ≤ 1 by
    unfold chip
    push_cast
    money)

lemma toll_nn (u : Param) : 0 ≤ toll u :=
  Real.rpow_nonneg u.X_pos.le _

lemma leafCost_nn (u : Param) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ leafCost u K :=
  add_nonneg
    (add_nonneg (toll_nn u) (div_nonneg (by norm_num) u.T_pos.le))
    (div_nonneg (mul_nonneg (by norm_num) hK) u.T_pos.le)

lemma tendsto_leafCost (K : ℝ) :
    Tendsto (fun u => leafCost u K) large (nhds 0) := by
  have ht : Tendsto toll large (nhds 0) := by
    unfold toll
    simpa only [neg_div] using! (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/32)).comp
      Param.tendsto_X
  simpa only [add_zero] using!
    (ht.add (tendsto_const_nhds.div_atTop (a := (12:ℝ)) Param.tendsto_T)).add
      (tendsto_const_nhds.div_atTop (a := 4*K) Param.tendsto_T)

/-- Fraction at Y. -/
def fracY (s : Sizes) (w : ℚ) : ℝ := s.h / (s.wide w:ℝ)

structure Ramp (s : Sizes) (w : ℚ) : Prop where
  pos : 0 < w
  deep : s.r + s.h + 1 ≤ δ*w

lemma Ramp.eventually (s : Sizes) : ∀ᶠ w in atTop, Ramp s w := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop ((s.r+s.h+1)/δ)] with w hw h
  exact ⟨hw, (div_le_iff₀' δ_pos).mp h⟩

variable {s : Sizes} {w : ℚ}

lemma Ramp.lt (h : Ramp s w) : s.h < s.wide w :=
  lt_of_le_of_lt (le_add_of_nonneg_left
    (add_nonneg s.spread_nonneg (mul_nonneg s.r_pos.le (sq_nonneg _))))
    (s.wide_gt h.pos.le)

lemma Ramp.frac_pos (h : Ramp s w) : 0 < fracY s w :=
  div_pos (by exact_mod_cast s.h_pos) (by exact_mod_cast s.h_pos.trans h.lt)

lemma Ramp.depth_lt (h : Ramp s w) : δ*w < w := mul_lt_of_lt_one_left h.pos δ_lt

structure Ready (s : Sizes) (w : ℚ) (u : Param) (K : ℝ) : Prop extends Ramp s w where
  nonneg : 0 ≤ K
  widths : u.d * (8*w*s.M^2) ≤ u.wid
  range : (s.l : ℝ) ≤ u.L
  peel : overhead s (fracY s w) * leafCost u K < tol * gain (fracY s w) / 4
  fee : 3 ≤ tol * gain (fracY s w) / 4 * u.T
  packet : K ≤ (tol * fracY s w) * u.T

lemma Ramp.ready (h : Ramp s w) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ u in large, Ready s w u K := by
  have hp : 0 < tol * gain (fracY s w) / 4 :=
    div_pos (mul_pos tol_pos (gain_pos h.frac_pos)) (by norm_num)
  have he := (tendsto_leafCost K).const_mul (overhead s (fracY s w))
  rw [mul_zero] at he
  filter_upwards [
    Param.tendsto_X.eventually (eventually_ge_atTop ((8*w*s.M^2:ℚ):ℝ)),
    Param.tendsto_L.eventually (eventually_ge_atTop (s.l:ℝ)),
    he.eventually (gt_mem_nhds hp),
    (Param.tendsto_T.const_mul_atTop hp).eventually (eventually_ge_atTop 3),
    (Param.tendsto_T.const_mul_atTop (mul_pos tol_pos h.frac_pos)).eventually
      (eventually_ge_atTop K)] with u hx hl he hf hk'
  refine ⟨h,hk,?_,hl,he,hf,hk'⟩
  exact_mod_cast ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg u.d)).trans
    (by money : (u.d:ℝ)*u.X ≤ u.wid))

variable {u : Param} {K : ℝ}

lemma Ready.range_test (h : Ready s w u K) {k : ℤ} (hk : k ∈ s.tests) :
    |(k:ℝ)| ≤ u.L :=
  le_trans (by exact_mod_cast (s.mem_tests.mp hk).2) h.range

variable {X : Case}

/-- Index for the interpolation slot, fresh. -/
def step (r : Row X u) : ℕ := Finset.univ.sup r.z + 1

lemma step_ne (r : Row X u) : step r ≠ 0 := Nat.succ_ne_zero _

lemma ne_step (r : Row X u) (j) : r.z j ≠ step r :=
  (lt_of_le_of_lt (Finset.le_sup (f := r.z) (Finset.mem_univ j))
    (Nat.lt_succ_self _)).ne

def flight (h : Ready s w u K) (r : Row X u) {e : Fin u.d → ℤ} (he : IsEdge e) :
    Flight (Fin u.d) where
  s := s
  A := u.wid
  chip := chip u
  w := w
  d := δ * w
  e := e
  b := r.b
  c := s.M * ∑ j, (e j : ℚ) * r.b j
  p j := slot X r.dir (r.z j)
  y := slot X r.dir (step r)
  z := slot X r.dir 0
  Zat := C13.page X r.dir r.z r.b
  Z_eq a := C13.page_eq ..
  A_pos := by exact_mod_cast u.wid_pos
  chip_pos := chip_pos u
  chip_lt := chip_lt u
  d_lt := h.toRamp.depth_lt
  large := by rw [Fintype.card_fin]; exact h.widths
  deep := by
    rw [Fintype.card_fin]
    exact (add_le_add le_rfl (d_chip u)).trans h.deep
  signs := he.1
  center := rfl
  pv _ := slot_valid ..
  yv := slot_valid ..
  zv := slot_valid ..
  apart _ _ hij := slot_apart_n (r.z.injective.ne hij)
  py j := slot_apart_n (ne_step r j)
  pz j := slot_apart_n (r.z_ne j)
  yz := slot_apart_n (step_ne r)

lemma flight_label (h : Ready s w u K) (r : Row X u)
    {e : Fin u.d → ℤ} (he : IsEdge e) :
    (flight h r he).SameLabel X :=
  fun _ => (label_slot_u ..).trans (label_slot_u ..).symm

end OAI.NumberTheory.BSD.C14.Detect
