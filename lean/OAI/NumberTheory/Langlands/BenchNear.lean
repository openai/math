module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Euler.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Module

/-!
# Displacement and local mass costs for benchmarks

A benchmark restricts on every paid ray to an upper half-plane of prices.
We use `Price.InitialAPI` to control displacement and local mass costs
across the whole tube.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Filter Topology
open Complex (I)

variable {ι : Type} {L : Lab ι} {C : TriCat} {P : L.Chart C} {d : ℕ}
  {z w : ι → ℂ} {x y : ι → ℝ} {s t : ℝ}

namespace Chart.Bench

variable (h : P.Bench d)
include h

theorem line_eval {v : ι → ℂ} {a : ℂ} (ha : z + a • v ∈ L.tube) (X) :
    (P.line z v X).eval a = (P.price (z + a • v)).Z X := by
  rw [h.charge ha, Chart.line, Euler.eval_line, neg_add, smul_neg]

theorem degree_line (z v X) : (P.line z v X).natDegree ≤ d :=
  (Euler.natDegree_line_le ..).trans (h.degree _)

theorem line_hasDerivAt {v : ι → ℂ} {a : ℂ} (ha : z + a • v ∈ L.tube) (X) :
    HasDerivAt (fun u : ℂ => (P.price (z + u • v)).Z X)
      ((P.line z v X).derivative.eval a) a := by
  refine ((P.line z v X).hasDerivAt a).congr_of_eventuallyEq ?_
  have c : Continuous (fun u : ℂ => z + u • v) := by fun_prop
  filter_upwards [c.continuousAt.eventually (L.open_tube.mem_nhds ha)]
  exact fun _ e => (h.line_eval e X).symm

theorem line_coeff {v : ι → ℂ} {a : ℂ} (ha : z + a • v ∈ L.tube) (b : ℂ) (X) :
    (P.line (z + a • v) (b • v) X).coeff 1 =
      deriv (fun u : ℂ => (P.price (z + u • v)).Z X) a * b := by
  have e := h.line_hasDerivAt (z := z + a • v) (v := b • v) (a := 0) (by simpa) X
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at e
  simp only [Nat.cast_zero, zero_add, mul_one] at e
  apply e.unique
  rw [(h.line_hasDerivAt ha X).deriv]
  have db : HasDerivAt (fun u => a + u*b) b 0 := by
    simpa using ((hasDerivAt_id' 0).mul_const b).const_add a
  simpa only [Function.comp_def, add_smul, mul_smul, ← add_assoc] using
    ((h.line_hasDerivAt ha X).comp_of_eq _ db (by simp))

omit h in
theorem slice_mem (hz : z ∈ L.ctube) (hy : L.NN y) (hzy : L.Pos (im z + y))
    {a : ℂ} (ha : 0 < a.im) : z + a • rc y ∈ L.tube := by
  rw [mem_tube, map_add, im_smul]
  simp only [re_rc, im_rc, smul_zero, zero_add]
  apply (hzy.smul (lt_min ha zero_lt_one)).mono
  rw [smul_add]
  refine Le.add ?_ (hy.le_smul (min_le_left ..))
  simpa using (mem_ctube.mp hz).le_smul (min_le_right a.im 1)

theorem slice_poly (hz : z ∈ L.ctube) (hy : L.NN y) (hzy : L.Pos (im z + y)) :
    Price.PolyOn (fun a : ℂ => P.price (z + a • rc y)) Price.uhp (P.line z (rc y)) d where
  continuousOn := h.cont.comp (by fun_prop) (fun _ => slice_mem hz hy hzy)
  eval _ ha := h.line_eval (slice_mem hz hy hzy ha)
  deg _ := h.degree_line ..

theorem slice_initial (hz : z ∈ L.ctube) (hy : L.NN y) (hzy : L.Pos (im z + y)) :
    Price.Initial (fun a : ℂ => P.price (z + a • rc y)) d := by
  intro a ha X
  have ha' := slice_mem hz hy hzy ha
  have e := h.initial ha' (hy.smul ha.le)
    (by simpa [im_smul, le_iff] using mem_ctube.mp hz) X
  rw [map_smul, ← Complex.coe_smul, h.line_coeff ha', mul_comm _ (a.im : ℂ),
    ← mul_assoc] at e
  exact e

variable [Price.InitialAPI]

theorem slice (hz : z ∈ L.ctube) (hy : L.NN y) (hzy : L.Pos (im z + y)) :
    Price.InitialLaws (fun a : ℂ => P.price (z + a • rc y)) d :=
  Price.InitialAPI.laws (h.slice_poly hz hy hzy).isPolyOn
    (h.slice_initial hz hy hzy) (Nat.cast_nonneg _)

omit h [Price.InitialAPI] in
theorem _root_.OAI.NumberTheory.Langlands.Price.InitialLaws.close_long
    {F : ℂ → Price C} {J : ℝ} (r : Price.InitialLaws F J)
    {u v : ℂ} (hu : 0 < u.im) (m : u.im ≤ v.im) (s0 : 0 ≤ s)
    (b : ‖v - u‖ ≤ s * u.im) : (F u).Close (F v) (2*J*s) := by
  obtain ⟨n, k⟩ := exists_nat_gt (2*s)
  have hn : 2*s ≤ (n:ℝ)+1 := by linarith
  clear k
  induction n generalizing s u v with
  | zero => exact r.close hu (by push_cast at hn; linarith) b
  | succ n ih =>
    have hn' : 2*(s/2) ≤ (n:ℝ)+1 := by push_cast at hn; linarith
    let a := (u+v)/2
    have ua : u.im ≤ a.im := by simp [a]; linarith
    have c : ‖(v-u)/2‖ ≤ s/2 * u.im := by rw [norm_div]; norm_num; linarith
    rw [show 2*J*s = 2*J*(s/2)+2*J*(s/2) by ring]
    refine (ih hu ua (by linarith) (by rw [show a-u=(v-u)/2 by unfold a; ring]; exact c) hn').trans
      (ih (hu.trans_le ua) (by simp [a]; linarith) (by linarith) ?_ hn')
    rw [show v-a=(v-u)/2 by unfold a; ring]
    exact c.trans (mul_le_mul_of_nonneg_left ua (by linarith))

private theorem ride (hz : z ∈ L.tube) (s0 : 0 < s)
    (hy : L.NN y) (b : L.Le y (s • im z)) (a : ℂ) (na : ‖a‖ ≤ 1)
    (sa : 0 ≤ a.im ∨ s ≤ 1/2) :
    (P.price z).Disp (P.price (z + a • rc y)) d ∧
    (P.price z).Close (P.price (z + a • rc y)) (2*d*s) := by
  let r := s⁻¹ • y
  have e : L.Le r (im z) := by
    simpa [r, smul_smul, s0.ne'] using b.smul (inv_pos.mpr s0).le
  let z' := z - I • rc r
  have f : im z' = im z - r := by simp [z', im_smul]
  have n := h.slice (z := z') (by rw [mem_ctube, f]; exact e)
    (hy.smul (inv_pos.mpr s0).le) (by rw [f]; simpa [r])
  let v := I + (s : ℂ)*a
  have b' : ‖v-I‖ ≤ s*I.im := by
    simp [v, abs_of_pos s0]
    nlinarith
  have v0 : 0 < v.im := by
    rcases sa with g | g
    · simp [v]; positivity
    have := (Complex.im_le_norm (I-v))
    rw [Complex.sub_im, norm_sub_rev] at this
    rw [Complex.I_im] at this b'
    linarith
  let p := z' + I • rc r
  have lift : p + a • rc y = z' + v • rc r := by
    rw [show v = I + a*(s:ℂ) by simp [v, mul_comm], add_smul, mul_smul, Complex.coe_smul,
      ← map_smul rc s r, show s • r = y by simp [r, smul_smul, s0.ne'], ← add_assoc]
  rw [show z = p by simp [p,z'], lift]
  refine ⟨n.disp (by simp) v0, ?_⟩
  rcases sa with g|g
  · exact n.close_long (by simp) (by simp [v]; positivity) s0.le b'
  · exact n.close (by simp) g b'

omit h [Price.InitialAPI] in
private theorem split (b : L.Fits x y) :
    ∃ p q, x = p - q ∧ y = p + q ∧ L.NN p ∧ L.NN q := by
  exact ⟨_, _, by module, by module,
    b.neg_le.nn_sub.smul (by norm_num : (0:ℝ) ≤ 1/2),
    b.le.nn_sub.smul (by norm_num : (0:ℝ) ≤ 1/2)⟩

private theorem ride_split (hz : z ∈ L.tube) (s0 : 0 < s)
    (b : L.Fits x (s • im z)) (a : ℂ) (na : ‖a‖ ≤ 1) (a0 : 0 ≤ a.im)
    (sa : a.im = 0 ∨ s ≤ 1/2) :
    (P.price z).Disp (P.price (z + a • rc x)) (2*d) ∧
    (P.price z).Close (P.price (z + a • rc x)) (4*d*s) := by
  obtain ⟨p,q,rfl,eq,p0,q0⟩ := split b
  let w := z + a • rc p
  have le : L.Le (im z) (im w) := by
    simpa [w, le_iff, im_smul] using p0.smul a0
  have r := h.ride hz s0 p0 (by rw [eq]; simpa [le_iff]) a na (.inl a0)
  have r' := h.ride (mem_tube.mpr ((mem_tube.mp hz).mono le)) s0 q0
    (.trans (by rw [eq]; simpa [le_iff]) (le.smul s0.le)) (-a) (by simpa) (by
      rcases sa with g|g
      · exact .inl (by simp [g])
      · exact .inr g)
  rw [show z + a • rc (p - q) = w + -a • rc q by simp [w, sub_eq_add_neg, add_assoc]]
  exact ⟨(r.1.trans r'.1).mono (by linarith), (r.2.trans r'.2).mono (by linarith)⟩

theorem ride_real (hz : z ∈ L.tube) (s0 : 0 < s) (b : L.Fits x (s • im z)) :
    (P.price z).Disp (P.price (z + rc x)) (2*d) ∧
    (P.price z).Close (P.price (z + rc x)) (4*d*s) := by
  simpa using h.ride_split hz s0 b 1 (by simp) (by simp) (by simp)

theorem close (hz : z ∈ L.tube) (s0 : 0 < s) (s1 : s ≤ 1/2)
    (b : L.FitsC (w - z) (s • im z)) :
    (P.price z).Close (P.price w) (8*d*s) := by
  have hu : z + rc (re (w-z)) ∈ L.tube := by simpa [mem_tube]
  have c := (h.ride_real hz s0 b.real).2.trans
    (h.ride_split hu s0 (x := im (w-z)) (by rw [map_add, im_rc, add_zero]; exact b.imag)
      I (by simp) (by simp) (.inr s1)).2
  rw [add_assoc, show I • rc _ = ic (im (w-z)) from rfl, rc_add_ic, add_sub_cancel] at c
  exact c.mono (by linarith)

private theorem via (hz : z ∈ L.tube) (hw : w ∈ L.tube)
    (hs : 0 ≤ s) (b : L.FitsC (w-z) (s • im z)) :
    (P.price z).Disp (P.price (w + ic (im z))) (3*d) ∧
    (P.price z).Close (P.price (w + ic (im z))) (6*d*(1+s)) := by
  have hs1 : 0 < 1+s := by linarith
  have f := h.ride_real hz hs1 (b.real.mono
    ((mem_tube.mp hz).nn.le_smul (by linarith)))
  let u := z + rc (re (w-z))
  have hu : u ∈ L.tube := by simpa [mem_tube, u]
  have g := h.ride hu hs1 (mem_tube.mp hw).nn
    (by simpa [u, add_smul, le_iff, sub_sub_eq_add_sub, add_comm] using b.imag.le)
    I (by simp) (by simp)
  have e : w + ic (im z) = u + I • rc (im w) := by
    change w + ic (im z) = u + ic (im w)
    unfold u
    rw [map_sub, map_sub]
    linear_combination (norm := module) (rc_add_ic z) - (rc_add_ic w)
  rw [e]
  exact ⟨(f.1.trans g.1).mono (by linarith), (f.2.trans g.2).mono (by linarith)⟩

theorem disp (hz : z ∈ L.tube) (hw : w ∈ L.tube) :
    (P.price z).Disp (P.price w) (4*d) := by
  obtain ⟨s, s0, b⟩ := (mem_tube.mp hz).exists_fitsC (w-z)
  obtain ⟨u, u0, c⟩ := (mem_tube.mp hw).exists_fits (im z)
  have r : (P.price w).Disp (P.price (w + ic (im z))) d :=
    (h.ride hw u0 (mem_tube.mp hz).nn c.le I (by simp) (by simp)).1
  exact ((h.via hz hw s0.le b).1.trans r.symm).mono (by linarith)

theorem mass_cost (hz : z ∈ L.tube) (hw : w ∈ L.tube)
    (hs : 0 ≤ s) (b : L.FitsC (w-z) (s • im z)) (X) :
    (P.price w).mass X ≤ Real.exp (6*d*(1+s)) * (P.price z).mass X :=
  (h.rise hw (mem_tube.mp hz).nn X).le.trans ((h.via hz hw hs b).2.mass X)

end Chart.Bench

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
