module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Lens.Scatter

/-!
Single-factor completion, analytic continuation and Poisson.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
open Complex MeasureTheory
open scoped ComplexConjugate Real

variable {D : ℕ} [NeZero D] {z s : ℂ}

namespace Lens

def spin (j : ℤ) : ℝ := if j < 0 then -1 else 1

theorem spin_sq (j : ℤ) : spin j ^ 2 = 1 := by unfold spin; split <;> norm_num

theorem spin_pow (j : ℤ) : (spin j : ℂ)^j.natAbs = lensSign j := by
  unfold spin lensSign; split <;> simp

def body (j : ℤ) (c : Tile D → ℂ) (z : ℂ) : Beam (Row ℤ) :=
  latticeBeam c (z.re / D) (Real.sqrt z.im / Real.sqrt D) (spin j)

def root (D : ℕ) := (Real.sqrt D : ℂ)

theorem d_pos : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D

theorem root_ne : root D ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr d_pos).ne'

theorem root_sq : root D ^ 2 = D := by
  unfold root
  exact_mod_cast Real.sq_sqrt (d_pos (D := D)).le

def adjust (j : ℤ) (a : ℂ) : ℂ := if j < 0 then conj a else a

theorem adjust_xy (j : ℤ) (x y : ℝ) :
    adjust j (x + I*y) = x + I * spin j * y := by
  unfold adjust spin; split <;> simp

theorem root_point (j) (c : Tile D → ℂ) (hz : 0 < z.im) (v) :
    root D * (body j c z).point v = adjust j (reed z v) := by
  have hn : (Real.sqrt z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hs : (Real.sqrt z.im : ℂ)^2 = z.im := by exact_mod_cast Real.sq_sqrt hz.le
  have e : reed z v =
      (((z.re * v 0 + v 1) / Real.sqrt z.im:ℝ) : ℂ) + I * ((Real.sqrt z.im * v 0:ℝ):ℂ) := by
    unfold reed vz
    push_cast
    field_simp
    rw [hs]
    linear_combination -(v 0:ℂ) * re_add_im z
  rw [e, adjust_xy]
  simp only [body, latticeBeam]
  push_cast
  rw [show (Real.sqrt D : ℂ) = root D from rfl, ← root_sq]
  field_simp [root_ne]

theorem point_ne (j) (c : Tile D → ℂ) (hz : 0 < z.im) {v} (hv : v ≠ 0) :
    (body j c z).point v ≠ 0 := by
  have hr : reed z v ≠ 0 :=
    div_ne_zero (vz_ne hv hz) (ofReal_ne_zero.mpr (by positivity))
  intro e
  have h := root_point j c hz v
  rw [e, mul_zero] at h
  unfold adjust at h; split at h <;> simpa [hr] using h.symm

theorem spoke_nat (m : ℕ) (s : ℂ) {a : ℂ} (ha : a ≠ 0) :
    spoke m s a = a^m / (‖a‖:ℂ)^(s+m) := by
  have h : (‖a‖:ℂ) ≠ 0 := by simpa
  rw [spoke_eq _ _ ha, bead, zpow_natCast, div_pow, cpow_neg, cpow_add _ _ h, cpow_natCast]
  ring

theorem spoke_adjust (j : ℤ) (s a : ℂ) :
    spoke j.natAbs s (adjust j a) = spoke j s a := by
  unfold adjust
  split
  · rw [spoke_conj, show -(j.natAbs:ℤ) = j by omega]
  · rw [show (j.natAbs:ℤ) = j by omega]

theorem root_factor (s : ℂ) :
    root D ^ s * (D:ℂ)^(2-s) = D * root D ^ (2-s) := by
  rw [← root_sq, sq]
  have e : (root D * root D) ^ (2-s) = root D^(2-s) * root D^(2-s) :=
    mul_cpow_ofReal_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _
  rw [e, ← mul_assoc, ← cpow_add _ _ root_ne, add_sub_cancel, ← sq]
  norm_num

open Filter Topology Set

variable (j : ℤ) (c : Tile D → ℂ) {r : ℝ}

omit [NeZero D] in
theorem point_zero : (body j c z).point 0 = 0 := by simp [body,latticeBeam]

theorem body_weight (hz : 0 < z.im) (hr : 0 < r) (v) :
    (body j c z).weight r v = ‖root D‖ ^ r * ‖c (tile D v) * pin j r z v‖ := by
  rw [Beam.weight,pin]
  rcases eq_or_ne v 0 with rfl|hv
  · simp [point_zero, Real.zero_rpow hr.ne', reed,vz]
  have p := norm_pos_iff.mpr (root_ne (D := D))
  have e : ‖root D‖ * ‖(body j c z).point v‖ = ‖reed z v‖ := by
    rw [← norm_mul,root_point _ _ hz]
    unfold adjust; split <;> simp
  rw [norm_mul,norm_spoke _ _ (reed_ne hz hv),ofReal_re,
    Real.rpow_neg (norm_nonneg _),← e,Real.mul_rpow p.le (norm_nonneg _), mul_inv,
    mul_left_comm (‖root D‖ ^ r), mul_inv_cancel_left₀ (by positivity)]
  rfl

theorem body_decay (hz : 0 < z.im) : (body j c z).Decay where
  zero _ := not_iff_not.mp ⟨fun h e => h (e.symm ▸ point_zero ..),point_ne j c hz⟩
  summable r hr := by
    simp_rw [show (body j c z).weight r = _ from funext (body_weight j c hz (by linarith))]
    exact (((pin_normal j (T := {z}) isCompact_singleton (by simpa) (s := r) hr).mul_range
      _ c).summable rfl).norm.mul_left _

theorem light_pin (hz : 0 < z.im) (hs : 0 < s.re) (v) :
    (body j c z).light j.natAbs s v = root D ^ s * (c (tile D v) * pin j s z v) := by
  change _ = root D ^ s * ((body j c z).c v * spoke j s (reed z v))
  rw [Beam.light]
  rcases eq_or_ne v 0 with rfl|ev
  · have h : s + j.natAbs ≠ 0 := fun e =>
      (show 0 < (s+j.natAbs).re by simp; positivity).ne' (congrArg re e)
    rw [point_zero,norm_zero,ofReal_zero,zero_cpow h]
    simp [reed,vz]
  have hr : spoke j.natAbs s (root D) = (root D ^ s)⁻¹ := by
    rw [← cpow_neg]
    exact spoke_pos _ _ (Real.sqrt_pos.mpr d_pos)
  rw [← spoke_adjust, ← root_point j c hz, spoke_mul, hr,
    spoke_nat _ _ (point_ne j c hz ev), mul_left_comm,
    mul_inv_cancel_left₀ (by simp [root_ne])]
  ring

def panel (hz : 0 < z.im) : WeakFEPair ℂ :=
  Beam.pair j.natAbs (body_decay j (aurora c) hz) (body_decay j c hz)
    (show (D:ℂ) ≠ 0 by exact_mod_cast NeZero.ne D)
    (show (spin j:ℂ) ≠ 0 by unfold spin; split <;> simp)
    (fun _ ht => lattice_inversion
      (div_pos (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr d_pos))
      (spin_sq j) ht (body_decay _ _ hz) (body_decay _ _ hz))

def offset (s : ℂ) := (s + j.natAbs)/2

/-- The forward face of either orientation of a panel. -/
structure Face (z : ℂ) (P : WeakFEPair ℂ) : Prop where
  k : P.k = j.natAbs + 1
  heat : P.f = fun t => (body j c z).theta j.natAbs t 0
  center : P.f₀ = (body j c z).center j.natAbs

lemma front (hz : 0 < z.im) : Face j c z (panel j c hz).symm := ⟨rfl,rfl,rfl⟩
lemma back (hz : 0 < z.im) : Face j (aurora c) z (panel j c hz) := ⟨rfl,rfl,rfl⟩

variable {j c} {P : WeakFEPair ℂ}

lemma root_pow_ne (s : ℂ) : root D ^ s ≠ 0 := by simp [root_ne]

omit [NeZero D] in
lemma Face.center_eq (h : Face j c z P) : P.f₀ = c 0 * 0^j.natAbs := by
  simp [h.center,Beam.center,body,latticeBeam]

lemma Face.sum (h : Face j c z P) (hz : 0 < z.im) (hs : 2 + j.natAbs < s.re) :
    HasSum (fun v => lensSingle j s * (c (tile D v) * pin j s z v))
      (P.Λ (offset j s) / root D ^ s) := by
  have ht : 2 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) j.natAbs]
  have hm := P.hasMellin (s := offset j s) (by
    rw [h.k,offset,div_ofNat_re,add_re,natCast_re]; linarith)
  rw [h.heat,h.center] at hm
  have e := ((body_decay j c hz).mellin_sum j.natAbs ht).div_const (root D ^ s)
  rw [← hm.2]
  refine e.congr_fun fun v => ?_
  rw [light_pin _ _ hz (by linarith : 0 < s.re),
    mul_left_comm _ (root D ^ s), mul_div_cancel_left₀ _ (root_pow_ne s)]
  rfl

lemma Face.wrap_eq (h : Face j c z P) (hz : 0 < z.im)
    (hc : ∑ v, c v = 0) (hg : P.g₀ = 0)
    (hs : 0 < s.re) :
    lensSingle j s * wrap c s z j = P.Λ (offset j s) / root D ^ s := by
  let T := {s : ℂ | 0 < s.re}
  have op : IsOpen T := isOpen_lt continuous_const continuous_re
  have conn : IsPreconnected T := (convex_halfSpace_gt reCLM.isLinear 0).isPreconnected
  have l : DifferentiableOn ℂ (fun s => lensSingle j s * wrap c s z j) T :=
    fun s ht => ((differentiableAt_lensSingle j ht).mul
      (wrap_analytic j hc ht hz).differentiableAt).differentiableWithinAt
  have r : DifferentiableOn ℂ (fun s => P.Λ (offset j s) / root D ^ s) T := by
    intro s ht
    have hne : offset j s ≠ 0 := by
      change 0 < s.re at ht
      have : 0 < (offset j s).re := by simp [offset]; positivity
      exact fun e => this.ne' (congrArg re e)
    exact (((P.differentiableAt_Λ (.inl hne) (.inr hg)).comp s
      (by unfold offset; fun_prop)).div
      (differentiableAt_id.const_cpow (.inl root_ne)) (root_pow_ne s)).differentiableWithinAt
  have p : (0:ℝ) ≤ j.natAbs := by positivity
  let t : ℂ := 3 + j.natAbs
  have e : 2 + j.natAbs < t.re := by norm_num [t]
  refine (l.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
    (r.analyticOnNhd op) conn (show 0 < t.re from by linarith) ?_ hs
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds e)] with u hu
  exact ((wrap_hasSum j hc (by linarith : 2 < u.re) hz).mul_left _).unique (h.sum hz hu)

variable (j c)

def traceConst (D : ℕ) (j : ℤ) := ((D : ℂ) * lensSign j)⁻¹

lemma panel_eps (hz : 0 < z.im) : (panel j c hz).ε = D * lensSign j := by
  rw [← spin_pow]; rfl

def polarPart (s : ℂ) :=
  traceConst D j / ((2-s)/2) * (aurora c 0 * 0^j.natAbs)

lemma polarPart_diff (hs : s ≠ 2) :
    DifferentiableAt ℂ (polarPart j c) s := by
  unfold polarPart
  fun_prop (disch := simp [sub_eq_zero,Ne.symm hs])

end Lens
open Lens

variable (j : ℤ) (c : Tile D → ℂ)

/-- Gamma-completed kernel for the primary table c. -/
def window (s z : ℂ) : ℂ :=
  if hz : 0 < z.im then
    (panel j c hz).symm.Λ (offset j s) / root D ^ s
  else 0

lemma window_hasSum (hz : 0 < z.im) (hs : 2 + j.natAbs < s.re) :
    HasSum (fun v => lensSingle j s * (c (tile D v) * pin j s z v)) (window j c s z) := by
  rw [window,_root_.dite_eq_left hz]
  exact (front j c hz).sum hz hs

variable {c}

lemma window_eq (hz : 0 < z.im) (hc : c 0 = 0) (s : ℂ) :
    window j c s z =
      ((panel j c hz).symm.Λ₀ (offset j s) - polarPart j c s) / root D ^ s := by
  rw [window,_root_.dite_eq_left hz,WeakFEPair.Λ,(front j c hz).center_eq,hc,zero_mul,smul_zero,sub_zero,
    WeakFEPair.symm_g₀,(back j c hz).center_eq,
    WeakFEPair.symm_ε,panel_eps,(front j c hz).k,polarPart,smul_eq_mul]
  by_cases h : j.natAbs = 0
  · have : ((((j.natAbs:ℝ)+1) : ℝ) : ℂ) - offset j s = (2-s)/2 := by
      unfold offset; rw [h]; push_cast; ring
    rw [this,traceConst]
  rw [zero_pow h, mul_zero, mul_zero, mul_zero]

lemma window_diff (hz : 0 < z.im) (hc : c 0 = 0) (hs : s ≠ 2) :
    DifferentiableAt ℂ (fun s => window j c s z) s := by
  simp only [window_eq j hz hc]
  exact ((((panel j c hz).symm.differentiable_Λ₀ _).comp s
    (by unfold offset; fun_prop)).sub (polarPart_diff j c hs)).div
      (differentiableAt_id.const_cpow (.inl root_ne)) (root_pow_ne s)

lemma wrap_window (hz : 0 < z.im) (hc : ∑ v, c v = 0) (hs : 0 < s.re) :
    lensSingle j s * wrap c s z j = window j c s z := by
  rw [window,_root_.dite_eq_left hz]
  exact (front j c hz).wrap_eq hz hc
    (by rw [WeakFEPair.symm_g₀,(back j c hz).center_eq,aurora_at_zero,hc,zero_mul]) hs

lemma window_poisson (hz : 0 < z.im) (hc : c 0 = 0) (hs : 0 < s.re) :
    lensSingle j s * wrap (aurora c) s z j =
      lensSign j * (D:ℂ)^(2-s) * window j c (2-s) z := by
  have h : (panel j c hz).g₀ = 0 := by
    rw [← WeakFEPair.symm_f₀,(front j c hz).center_eq,hc,zero_mul]
  have e : offset j s = (panel j c hz).k - offset j (2-s) := by
    rw [(back j c hz).k]
    unfold offset; push_cast; ring
  rw [(back j c hz).wrap_eq hz (by rw [aurora_sum,hc,mul_zero]) h hs,
    window,_root_.dite_eq_left hz,e,WeakFEPair.functional_equation, panel_eps, smul_eq_mul,
    ← mul_div_assoc, div_eq_div_iff (root_pow_ne _) (root_pow_ne _)]
  linear_combination -(lensSign j) * (panel j c hz).symm.Λ (offset j (2-s)) * root_factor (D := D) s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
