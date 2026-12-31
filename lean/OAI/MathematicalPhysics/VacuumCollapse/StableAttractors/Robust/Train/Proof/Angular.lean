module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Charge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Angular integration gain ([V] L3.2)

In optical coordinates (t,u,θ,ψ) the spatial principal part is
angular only, and definite up to sign. On a box, taking the zero-data
time primitive preserves the L² charge (including the wave-operator
component) up to subpowers of k.

Variant proof using a damped auxiliary primitive. The damping rate is
a small power of k. This lets us absorb the commutator when estimating
its wave operator. Use an angular elliptic estimate (proved here via
the Hessian determinant null Lagrangian) and integrate once more to
recover control for the undamped primitive. Finally, let the power
used in the damping tend to zero.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

def run (x : X 4) (t : ℝ) : X 4 := X.cons t (X.tail x)

def damp (L t : ℝ) (v : X 4 → ℝ) (x : X 4) :=
  Real.exp (-L * x 0) * ∫ s in t..x 0, Real.exp (L * s) * v (run x s)

section primitive
variable {t : ℝ} {x : X 4} {v : X 4 → ℝ}

private theorem run_der (x : X 4) (s) : HasDerivAt (run x) (Pi.single 0 1) s := by
  refine hasDerivAt_pi.mpr (Fin.cases ?_ fun i => ?_)
  · simpa [run] using hasDerivAt_id' s
  · simpa [run] using hasDerivAt_const s (x.tail i)

private theorem run_ev {p : X 4 → Prop}
    (h : ∀ s ∈ uIcc t (x 0), ∀ᶠ y in 𝓝 (run x s), p y) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc t (y 0), p (run y s) := by
  refine eventually_all_uIcc continuousAt_const (continuous_apply 0).continuousAt ?_
  exact fun s hs => (X.continuous_cons.comp (continuous_snd.prodMk
    (X.continuous_tail.comp continuous_fst))).continuousAt.eventually (h s hs)

theorem damp_zero (L : ℝ)
    (h : ∀ s ∈ uIcc t (x 0), v =ᶠ[𝓝 (run x s)] 0) :
    damp L t v =ᶠ[𝓝 x] 0 := by
  filter_upwards [run_ev (p := fun x => v x = 0) h] with y hy
  have he : EqOn (fun s => Real.exp (L*s) * v (run y s)) (fun _ => 0) (uIcc t (y 0)) :=
    fun s hs => by simp [hy s hs]
  simp only [damp, intervalIntegral.integral_congr he, intervalIntegral.integral_zero,
    mul_zero, Pi.zero_apply]

theorem damp_reg (L : ℝ)
    (h : ∀ s ∈ uIcc t (x 0), CAt 3 v (run x s)) :
    CAt 3 (damp L t v) x := by
  unfold CAt damp
  refine ContDiffAt.mul (by fun_prop)
    (contDiffAt_intervalIntegral' (c := fun a => Real.exp (L*a.2) * v (run a.1 a.2))
      contDiffAt_const (by fun_prop) fun r hr => ?_)
  refine .mul (by fun_prop) (ContDiffAt.comp _ (h _ hr) ?_)
  exact (X.contDiff_cons.comp (contDiff_snd.prodMk (X.contDiff_tail.comp contDiff_fst))).contDiffAt

theorem damp_eq (L : ℝ)
    (h : ∀ s ∈ uIcc t (x 0), CAt 3 v (run x s)) :
    pd 0 (damp L t v) x + L * damp L t v x = v x := by
  let f s := Real.exp (L*s) * v (run x s)
  have hx : run x (x 0) = x := X.cons_tail x
  have hc (s) (hs : s ∈ uIcc t (x 0)) : CAt 3 f s := by
    refine (show ContDiffAt ℝ _ (fun s => Real.exp (L*s)) s by fun_prop).mul
      (ContDiffAt.comp _ (h s hs) ?_)
    exact (X.contDiff_cons.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hi := StableAttractors.integral_hasDerivAt hc
  have hd := (damp_reg L h).diff (by decide)
  rw [← hx] at hd
  have hj := hd.hasFDerivAt.comp_hasDerivAt _ (run_der x (x 0))
  have hk := ((((hasDerivAt_id' (x 0)).const_mul (-L)).exp).mul hi)
  rw [hx] at hj
  have e := hj.unique (hk.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [Function.comp, damp, run, f]))
  change pd 0 (damp L t v) x = _ at e
  have he : Real.exp (-L * x 0) * f (x 0) = v x := by
    simp [f, hx, ← mul_assoc, ← Real.exp_add]
  rw [he] at e
  rw [e]
  change _ + L * (Real.exp _ * ∫ s in t..x 0, f s) = _
  ring

private theorem damp_ee (L : ℝ)
    (h : ∀ s ∈ uIcc t (x 0), CAt 3 v (run x s)) :
    ∀ᶠ y in 𝓝 x, pd 0 (damp L t v) y + L * damp L t v y = v y :=
  (run_ev (p := CAt 3 v) (t := t) (fun s hs => (h s hs).ev (by decide))).mono
    fun _ hv => damp_eq L hv

end primitive

/-! ## Boxes -/

structure Box where
  lo : X 4
  hi : X 4

def Box.set (b : Box) := Icc b.lo b.hi
theorem Box.compact (b : Box) : IsCompact b.set := isCompact_Icc
theorem Box.run {b : Box} {x} (hx : x ∈ b.set) {s} (hs : s ∈ uIcc (b.lo 0) (x 0)) :
    run x s ∈ b.set := by
  rw [uIcc_of_le (hx.1 0)] at hs
  exact ⟨Fin.cases hs.1 (fun i => hx.1 i.succ),
    Fin.cases (hs.2.trans (hx.2 0)) (fun i => hx.2 i.succ)⟩

section ibp
variable {b : Box} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem flux {f : X 4 → E} (hf : COn 1 f b.set) (hle : b.lo ≤ b.hi) (j : Fin 4) :
    let face := Icc (b.lo ∘ j.succAbove) (b.hi ∘ j.succAbove)
    ∫ x in b.set, pd j f x =
      (∫ x in face, f (j.insertNth (b.hi j) x)) - ∫ x in face, f (j.insertNth (b.lo j) x) := by
  let g (i : Fin 4) := if i = j then f else 0
  have hg (i) : COn 1 (g i) b.set := by
    unfold g
    split
    · exact hf
    · exact fun _ _ => contDiffAt_const
  have eq : (fun x => ∑ i, fderiv ℝ (g i) x (Pi.single i 1)) = pd j f := by
    funext x
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [show g j = f by simp [g]]; rfl
    · intro i _ hi
      simp [g, hi]
  have hd := integral_divergence_of_hasFDerivAt_off_countable' (n := 3)
    b.lo b.hi hle g (fun i => fderiv ℝ (g i)) ∅ countable_empty
    (fun i => (hg i).continuousOn)
    (fun x hx i =>
      (hg i x ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩).diff1.hasFDerivAt)
  rw [eq] at hd
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hd
  · rw [show g j = f by simp [g]] at hd
    exact hd ((hf.pd j (l := 0) le_rfl).continuousOn.integrableOn_compact b.compact)
  · intro i _ hi
    simp [g, hi]

private theorem face_zero {f : X 4 → E} {j : Fin 4} {r : ℝ}
    (hr : r ∈ Icc (b.lo j) (b.hi j))
    (h : ∀ x ∈ b.set, x j = r → f x = 0) :
    ∫ x in Icc (b.lo ∘ j.succAbove) (b.hi ∘ j.succAbove), f (j.insertNth r x) = 0 := by
  refine (setIntegral_congr_fun measurableSet_Icc ?_).trans (integral_zero ..)
  intro x hx
  refine h _ ⟨Fin.succAboveCases j ?_ (fun i => ?_), Fin.succAboveCases j ?_ (fun i => ?_)⟩ (by simp)
  · simpa using hr.1
  · simpa using hx.1 i
  · simpa using hr.2
  · simpa using hx.2 i

theorem Box.flux_zero {f : X 4 → E} (hf : COn 1 f b.set) {j : Fin 4}
    (h : ∀ x ∈ b.set, x j = b.lo j ∨ x j = b.hi j → f x = 0) :
    ∫ x in b.set, pd j f x = 0 := by
  rcases b.set.eq_empty_or_nonempty with he|⟨x, hx⟩
  · simp [he]
  have hl := hx.1.trans hx.2
  rw [flux hf hl j,
    face_zero (right_mem_Icc.mpr (hl j)) (fun x hx hj => h x hx (.inr hj)),
    face_zero (left_mem_Icc.mpr (hl j)) (fun x hx hj => h x hx (.inl hj)), sub_self]

private theorem flux_nonneg {f : X 4 → ℝ} (hf : COn 1 f b.set)
    (h : ∀ x ∈ b.set, x 0 = b.lo 0 → f x = 0) (hf' : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in b.set, pd 0 f x := by
  rcases b.set.eq_empty_or_nonempty with he|⟨x, hx⟩
  · simp [he]
  have hl := hx.1.trans hx.2
  rw [flux hf hl 0, face_zero (left_mem_Icc.mpr (hl _)) h, sub_zero]
  exact integral_nonneg fun _ => hf' _

end ibp

section energy

theorem weight_reg (w : Weight) (x) : CAt 1 w.val x := by
  unfold Weight.val CAt
  fun_prop

theorem weight_pd (w : Weight) (j : Fin 4) (x) :
    pd j w.val x = w.val x * (if j = 0 then -w.d else 0) := by
  have h := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    (x := x)).const_mul (-w.d)).add_const w.c).exp
  unfold Weight.val pd
  simp only [ContinuousLinearMap.proj_apply] at h
  rw [h.fderiv, show axis (X 4) j = Pi.single j 1 from rfl]
  by_cases hj : j = 0 <;> simp [hj, Ne.symm]

/-- Integrate a pointwise quadratic inequality with good flux. -/
private theorem integrated {b : Box} {w : Weight} {f g h : X 4 → ℝ} {A B c : ℝ}
    (hn : 0 ≤ B) (hf : ContinuousOn f b.set) (hg : ContinuousOn g b.set)
    (hh : ContinuousOn h b.set) (hi : 0 ≤ c * ∫ x in b.set, h x)
    (hp : ∀ x ∈ b.set, A^2 * (w.val x)^2 * (f x)^2 + c * h x ≤
      B^2 * (w.val x)^2 * (g x)^2) :
    A * w.N b.set f ≤ B * w.N b.set g := by
  have int (a : ℝ) {f : X 4 → ℝ} (hf : ContinuousOn f b.set) :
      IntegrableOn (fun x => a^2 * (w.val x * ‖f x‖)^2) b.set volume :=
    (((w.continuous.continuousOn.mul hf.norm).pow 2).integrableOn_compact
      b.compact).const_mul _
  have hj := (hh.integrableOn_compact b.compact (μ := volume)).const_mul c
  apply le_of_sq_le_sq _ (mul_nonneg hn (w.nonneg ..))
  refine (le_add_of_nonneg_right hi).trans ?_
  rw [mul_pow, mul_pow, w.sq, w.sq, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (int A hf) hj]
  refine setIntegral_mono_on ((int A hf).add hj) (int B hg) b.compact.measurableSet ?_
  simpa only [mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]

private theorem temporal {b : Box} {w : Weight} {L} {u g : X 4 → ℝ}
    (hc : 0 ≤ L + w.d) (hu : COn 1 u b.set)
    (hz : ∀ x ∈ b.set, x 0 = b.lo 0 → u x = 0)
    (hg : ContinuousOn g b.set)
    (he : ∀ x ∈ b.set, pd 0 u x + L * u x = g x) :
    (L + w.d) * w.N b.set u ≤ w.N b.set g := by
  let z x := w.val x * u x
  let f x := z x * z x
  have hz' : COn 1 z b.set := fun x hx => (weight_reg w x).mul (hu x hx)
  have hf : COn 1 f b.set := fun x hx => (hz' x hx).mul (hz' x hx)
  have hd := flux_nonneg hf (fun x hx he => by simp [f, z, hz x hx he])
    (fun _ => mul_self_nonneg _)
  rw [← one_mul (w.N b.set g)]
  refine integrated zero_le_one hu.continuousOn hg
    ((hf.pd 0 (l := 0) le_rfl).continuousOn) (mul_nonneg hc hd) (fun x hx => ?_)
  rw [pd_mul _ (hz' x hx).diff1 (hz' x hx).diff1]
  unfold z
  rw [pd_mul _ (weight_reg w x).diff1 (hu x hx).diff1, weight_pd, ite_eq_left rfl, ← he x hx]
  linear_combination sq_nonneg (w.val x * (pd 0 u x - w.d*u x))

theorem Weight.change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w w' : Weight} {S : Set (X 4)} (hs : IsCompact S) {c} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, w.val x ≤ c * w'.val x) {f : X 4 → E} (hf : ContinuousOn f S) :
    w.N S f ≤ c * w'.N S f := by
  refine norm2_le_mul_ae hc (w'.lp hs hf) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (w.pos _).le,
    Real.norm_of_nonneg (w'.pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

private theorem energy {b : Box} {w : Weight} {L H : ℝ} {u g : X 4 → ℝ}
    (hH : 1 ≤ H) (hb : b.hi 0 - b.lo 0 ≤ H) (hw : -H⁻¹ ≤ w.d)
    (hL : 0 ≤ L) (hu : COn 1 u b.set)
    (hz : ∀ x ∈ b.set, x 0 = b.lo 0 → u x = 0)
    (hg : ContinuousOn g b.set)
    (he : ∀ x ∈ b.set, pd 0 u x + L * u x = g x) :
    (L+H⁻¹) * w.N b.set u ≤ Real.exp 2 * w.N b.set g := by
  have hp : 0 < H := zero_lt_one.trans_le hH
  let v : Weight := ⟨w.d + 2 * H⁻¹, w.c + 2 * H⁻¹ * b.hi 0⟩
  have hl (x) (hx : x ∈ b.set) : w.val x ≤ 1 * v.val x := by
    rw [one_mul]
    refine Real.exp_le_exp.mpr ?_
    dsimp [v]
    linear_combination 2 * H⁻¹ * (hx.2 0)
  have hr (x) (hx : x ∈ b.set) : v.val x ≤ Real.exp 2 * w.val x := by
    unfold Weight.val
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp [v]
    linear_combination 2 * H⁻¹ * (hx.1 0) + 2 * H⁻¹ * hb + 2 * inv_mul_cancel₀ hp.ne'
  have hlo := Weight.change b.compact zero_le_one hl hu.continuousOn
  rw [one_mul] at hlo
  have hie : L+H⁻¹ ≤ L+v.d := by dsimp [v]; linarith only [hw]
  have hnn : 0 ≤ L+v.d := (by positivity : 0 ≤ L+H⁻¹).trans hie
  exact (mul_le_mul hie hlo (w.nonneg ..) hnn).trans
    ((temporal hnn hu hz hg he).trans (Weight.change b.compact (Real.exp_pos _).le hr hg))

end energy

private theorem diagonal {M q r s a c z h : ℝ}
    (hm : 0 < M) (hd : 1 ≤ M*(q*s-r^2)) (hs : s^2 ≤ M*(q*s-r^2))
    (he : h = q*a + 2*r*z + s*c) :
    a^2 + (2*M)*(a*c-z^2) ≤ M^2*h^2 := by
  have hd' : 0 < q*s-r^2 := pos_of_mul_pos_right (zero_lt_one.trans_le hd) hm.le
  have hsq : 0 < s^2 := sq_pos_of_ne_zero (by rintro rfl; nlinarith only [hd'])
  apply le_of_mul_le_mul_left _ hsq
  -- s²*detH = s*a*h - (r*a+s*z)² - detA*a²
  -- slack RHS − LHS = (M*s*h-a)² + (2MdetA−s²−1)*a² + 2M*(...)²
  linear_combination sq_nonneg (M*s*h-a) + a^2*hs + a^2*hd +
    2*M*sq_nonneg (r*a+s*z) - 2*M*s*a*he

def angularDet (A : Mat 4) := A 2 2 * A 3 3 - A 2 3 ^ 2
def detH (u : X 4 → ℝ) (x) := angularDet (hes4 u x)
private def screen (A H : Mat 4) :=
  A 2 2 * H 2 2 + 2 * A 2 3 * H 2 3 + A 3 3 * H 3 3

private def transverse (i : Fin 4) := i = 2 ∨ i = 3

private theorem coercive {M : ℝ} {A H : Mat 4} {i j}
    (hm : 0 < M) (hd : 1 ≤ M * angularDet A) (hq : A 2 2 ^ 2 ≤ M * angularDet A)
    (hs : A 3 3 ^ 2 ≤ M * angularDet A) (he : H 3 2 = H 2 3)
    (hi : transverse i) (hj : transverse j) :
    H i j ^ 2 + (if i = j then 2*M else 2*M+1) * angularDet H ≤ M^2 * screen A H ^ 2 := by
  unfold screen
  have h₁ := diagonal (a := H 2 2) (c := H 3 3) (z := H 2 3) hm hd hs rfl
  unfold angularDet at hd hq
  rw [mul_comm (A 2 2)] at hd hq
  have h₂ := diagonal (a := H 3 3) (c := H 2 2) (z := H 2 3) hm hd hq (h := screen A H)
    (by unfold screen; ring)
  rw [mul_comm (H 3 3)] at h₂
  have hz : H 2 3 ^ 2 + (2*M+1) * angularDet H ≤ M^2 * screen A H ^ 2 := by
    unfold angularDet
    unfold screen at *
    linear_combination (h₁ + h₂ + sq_nonneg (H 2 2 - H 3 3))/2
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact h₁
  · exact hz
  · rw [he]
    exact hz
  · exact h₂

/-- Source or primitive supported away from spatial boundary and initial face. -/
structure Admissible (b : Box) (v : X 4 → ℝ) : Prop where
  reg : COn 3 v b.set
  start : ∀ x ∈ b.set, x 0 = b.lo 0 → v =ᶠ[𝓝 x] 0
  sides : ∀ x ∈ b.set, ∀ i : Fin 3,
    x i.succ = b.lo i.succ ∨ x i.succ = b.hi i.succ → v =ᶠ[𝓝 x] 0

section
variable {b : Box} {u : X 4 → ℝ}

theorem Admissible.damped (h : Admissible b u) (L : ℝ) :
    Admissible b (damp L (b.lo 0) u) where
  reg _ hx := damp_reg _ (fun _ hs => h.reg _ (Box.run hx hs))
  start x hx he := damp_zero _ (fun s hs => h.start _ (Box.run hx hs) (by simpa [run, he] using hs))
  sides x hx i he := damp_zero _ (fun _ hs => h.sides _ (Box.run hx hs) i he)

private theorem null_det (w : Weight) (h : Admissible b u) :
    ∫ x in b.set, (w.val x)^2 * detH u x = 0 := by
  let v x := w.val x * w.val x * pd 2 u x
  let f i x := v x * pd i (pd 3 u) x
  have h₁ i : COn 1 (pd i u) b.set := h.reg.pd _ (by decide)
  have h₂ i : COn 1 (pd i (pd 3 u)) b.set := (h.reg.pd 3 le_rfl).pd _ le_rfl
  have hv : COn 1 v b.set := fun x hx =>
    ((weight_reg w x).mul (weight_reg w x)).mul (h₁ 2 x hx)
  have hf i : COn 1 (f i) b.set := fun x hx => (hv x hx).mul (h₂ i x hx)
  have hi i j := ((hf i).pd j (l := 0) le_rfl).continuousOn.integrableOn_compact
    (μ := volume) b.compact
  have hz i (j : Fin 3) : ∫ x in b.set, pd j.succ (f i) x = 0 := by
    refine Box.flux_zero (hf i) (fun x hx he => ?_)
    have e : pd 2 u x = 0 :=
      (pd_congr _ (h.sides x hx j he)).trans (pd_const ..)
    simp [f, v, e]
  have e : EqOn (fun x => w.val x ^ 2 * detH u x)
      (fun x => pd 2 (f 3) x - pd 3 (f 2) x) b.set := by
    intro x hx
    have dw := (weight_reg w x).diff1
    have dv (i) (hi : i ≠ 0) : pd i v x = w.val x ^ 2 * pd i (pd 2 u) x := by
      unfold v
      have dww : DifferentiableAt ℝ (fun x => w.val x * w.val x) x := dw.mul dw
      rw [pd_mul _ dww (h₁ 2 x hx).diff1, pd_mul _ dw dw, weight_pd, ite_eq_right hi]
      ring
    have df i j := pd_mul j (hv x hx).diff1 (h₂ i x hx).diff1
    have hu := h.reg x hx
    unfold f detH angularDet hes4
    beta_reduce
    rw [df, df, dv 2 (by decide), dv 3 (by decide), pd_comm 3 2 (hu.pd 3 le_rfl),
      pd_comm 3 2 (hu.lower (by decide))]
    ring
  rw [setIntegral_congr_fun b.compact.measurableSet e, integral_sub (hi ..) (hi ..)]
  exact sub_eq_zero.mpr ((hz 3 1).trans (hz 2 2).symm)

private theorem elliptic (w : Weight) {A : X 4 → Mat 4} (hu : Admissible b u)
    (hc : ContinuousOn (fun x => screen (A x) (hes4 u x)) b.set) {M} (hm : 0 < M)
    (hb : ∀ x ∈ b.set, 1 ≤ M * angularDet (A x) ∧ A x 2 2 ^ 2 ≤ M * angularDet (A x) ∧
      A x 3 3 ^ 2 ≤ M * angularDet (A x)) {i j} (hi : transverse i) (hj : transverse j) :
    w.N b.set (fun x => hes4 u x i j) ≤ M * w.N b.set (fun x => screen (A x) (hes4 u x)) := by
  have dh i j : ContinuousOn (fun x => hes4 u x i j) b.set :=
    ((hu.reg.pd j le_rfl).pd i (l := 1) le_rfl).continuousOn
  have dd : ContinuousOn (detH u) b.set :=
    ((dh 2 2).mul (dh 3 3)).sub ((dh 2 3).pow 2)
  let c := if i = j then 2*M else 2*M+1
  rw [← one_mul (w.N b.set _)]
  refine integrated hm.le (dh i j) hc (h := fun x => w.val x ^ 2 * detH u x)
    ((w.continuous.continuousOn.pow 2).mul dd)
    (c := c) (by rw [null_det w hu, mul_zero]) (fun x hx => ?_)
  obtain ⟨hd, hq, hs⟩ := hb x hx
  have he : hes4 u x 3 2 = hes4 u x 2 3 :=
    pd_comm _ _ ((hu.reg x hx).lower (by decide))
  rw [one_pow, one_mul, mul_left_comm c, ← mul_add,
    mul_comm (M ^ 2), mul_assoc _ (M ^ 2)]
  exact mul_le_mul_of_nonneg_left (coercive hm hd hq hs he hi hj) (sq_nonneg _)

end

/-! ## Commuting the wave operator -/

def Screen (A : Mat 4) : Prop :=
  A.Symm ∧ ∀ j, j ≠ 0 → A 1 j = 0

private def active (i j : Fin 4) :=
  i = 0 ∨ j = 0 ∨ transverse i ∧ transverse j
private instance (i j : Fin 4) : Decidable (active i j) := by
  unfold active transverse; infer_instance

/-- Write out just the active terms of the wave operator: the angular block, and
terms with at least one time derivative. No structural hypotheses off the box
are then needed for commutation. -/
private def tap (A : Mat 4) (f : X 4 → ℝ) (x : X 4) :=
  ∑ i, ∑ j, if active i j then A i j * hes4 f x i j else 0

private theorem tap_eq {A} (ha : Screen A) (f x) : tap A f x = principal A f x := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  next h =>
    unfold active transverse at h
    have hz : A i j = 0 := by
      rcases (show i = 1 ∨ j = 1 by omega) with rfl|rfl
      · exact ha.2 j (by omega)
      · rw [ha.1, ha.2 i (by omega)]
    rw [hz, zero_smul]

private theorem tap_split {A} (ha : Screen A) {f : X 4 → ℝ} {x} (hf : CAt 2 f x) :
    tap A f x = screen A (hes4 f x) +
      ∑ i, ∑ j, if i = 0 ∨ j = 0 then A i j * hes4 f x i j else 0 := by
  have hh : hes4 f x 3 2 = hes4 f x 2 3 := pd_comm _ _ hf
  unfold tap screen
  simp +decide only [Fin.sum_univ_four, ite_true, ite_false, add_zero]
  rw [ha.1 3 2, hh]
  ring

/-- A zero-data damped transport equation, with n spare derivatives. -/
private structure Step (b : Box) (n : ℕ) (L : ℝ) (u v : X 4 → ℝ) : Prop where
  reg : COn ((n : ℕ∞)+1) u b.set
  start : ∀ x ∈ b.set, x 0 = b.lo 0 → u =ᶠ[𝓝 x] 0
  eqn : ∀ x ∈ b.set, (fun y => pd 0 u y + L*u y) =ᶠ[𝓝 x] v

section
variable {b : Box} {n : ℕ} {L : ℝ} {u v : X 4 → ℝ}

private theorem Admissible.step (h : Admissible b v) (L) :
    Step b 2 L (damp L (b.lo 0) v) v :=
  ⟨(h.damped L).reg, (h.damped L).start,
    fun _ hx => damp_ee _ (fun _ hs => h.reg _ (Box.run hx hs))⟩

private theorem Step.der (h : Step b (n+1) L u v) (i) :
    Step b n L (pd i u) (pd i v) := by
  refine ⟨h.reg.pd i (by simp), ?_, ?_⟩
  · intro x hx he
    filter_upwards [eventually_eventually_nhds.mpr (h.start x hx he)] with y hy
    exact (pd_congr i hy).trans (pd_const ..)
  · intro x hx
    have hr : CAt 2 u x := (h.reg x hx).lower (by exact_mod_cast Nat.succ_le_succ (Nat.succ_pos n))
    filter_upwards [(h.eqn x hx).eventuallyEq_nhds, hr.ev (by decide)] with y he hy
    rw [← pd_congr i he, pd_comm _ _ hy, pd_add _ (hy.pd 0 le_rfl).diff1,
      pd_mul _ (differentiableAt_const _) (hy.diff (by decide)), pd_const, zero_mul, zero_add]
    exact (differentiableAt_const _).mul (hy.diff (by decide))

private theorem Step.diff {z} (h : Step b 0 0 u v) (g : Step b 0 L z v) :
    Step b 0 0 (fun x => u x - z x) (fun x => L*z x) := by
  refine ⟨fun x hx => (h.reg x hx).sub (g.reg x hx), ?_, ?_⟩
  · intro x hx he
    filter_upwards [h.start x hx he, g.start x hx he] with y hu hz
    exact sub_eq_zero.mpr (hu.trans hz.symm)
  · intro x hx
    filter_upwards [h.eqn x hx, g.eqn x hx,
      (h.reg x hx).ev (by decide), (g.reg x hx).ev (by decide)] with y hu hz hd hd'
    rw [pd_sub _ hd.diff1 hd'.diff1]
    linear_combination hu - hz

private theorem Step.sum {u f g : Fin 4 → X 4 → ℝ}
    (h : ∀ i, Step b 0 L (u i) (fun x => f i x + g i x)) :
    Step b 0 L (fun x => ∑ i, u i x) (fun x => (∑ i, f i x) + ∑ i, g i x) where
  reg _ hx := ContDiffAt.sum fun i _ => (h i).reg _ hx
  start x hx he := by
    filter_upwards [eventually_all.mpr (fun i => (h i).start x hx he)] with y hy
    exact Finset.sum_eq_zero fun i _ => hy i
  eqn x hx := by
    filter_upwards [eventually_all.mpr (fun i => (h i).eqn x hx),
      eventually_all.mpr (fun i => ((h i).reg x hx).ev (by decide))] with y hy hd
    rw [pd_sum _ (fun i _ => (hd i).diff1), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hy i

private theorem Step.tap' {A : X 4 → Mat 4} (h : Step b 2 L u v)
    (ha : COn 1 A b.set) :
    Step b 0 L (fun x => tap (A x) u x) (fun x => tap (A x) v x + tap (pd 0 A x) u x) := by
  unfold tap hes4
  refine Step.sum fun i => Step.sum fun j => ?_
  by_cases hij : active i j
  swap
  · simp only [ite_eq_right hij, add_zero]
    exact ⟨fun _ _ => contDiffAt_const, fun _ _ _ => .rfl,
      fun _ _ => .of_forall fun _ => by simp [pd_const]⟩
  simp only [ite_eq_left hij]
  have hg := (h.der j).der i
  refine ⟨fun x hx => (contDiffAt_pi.mp (contDiffAt_pi.mp (ha x hx) i) j).mul (hg.reg x hx),
    ?_, ?_⟩
  · intro x hx he
    filter_upwards [hg.start x hx he] with y hy
    simp [hy]
  · intro x hx
    filter_upwards [hg.eqn x hx, (hg.reg x hx).ev (by decide), (ha x hx).ev (by decide)]
      with y he hg ha
    have hi := contDiffAt_pi.mp ha i
    rw [pd_mul _ (CAt.diff1 (contDiffAt_pi.mp hi j)) hg.diff1,
      pd_apply _ (CAt.diff1 hi), pd_apply _ ha.diff1, ← he]
    ring

end

/-! ## Asymptotic estimates -/

variable {w : ℋ Weight} {S : ℋ (Set (X 4))} {r : ℋ ℝ}
  {u v : ℋ (X 4 → ℝ)}

theorem Budget.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} (h : Budget K w S f r) (he : Ev (EqOn f g S)) :
    Budget K w S g r := by
  refine ⟨h.compact, ?_, h.bound.congr ?_⟩
  · evt [h.cts, he] with hc he
    exact hc.congr he.symm
  · evt [h.compact, he] with hc he
    exact w.congr hc he

private theorem Budget.sub (hu : Budget K w S u r) (hv : Budget K w S v r) :
    Budget K w S (fun x => u x - v x) r := by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    hu.add ((hv.mul (-1)).trans (by dominance))

structure Patch (K : Scale) (w : ℋ Weight) (b : ℋ Box) (A : ℋ (X 4 → Mat 4)) : Prop where
  length : ∃ H : ℋ ℝ, K.g.Dom H 1 ∧ Ev (1 ≤ H ∧ b.hi 0 - b.lo 0 ≤ H ∧ -H⁻¹ ≤ w.d)
  reg : Ev (COn 1 A b.set)
  shape : Ev (∀ x ∈ b.set, Screen (A x))
  cost (x : ℋ (X 4)) : Ev (x ∈ b.set) →
    K.g.Dom (A x) 1 ∧ K.g.Dom (pd 0 A x) 1 ∧
    Ev (0 < angularDet (A x)) ∧ K.Lo 0 (angularDet (A x))

variable {b : ℋ Box} {A : ℋ (X 4 → Mat 4)} {L : ℋ ℝ} {n : ℕ}
local notation "B" => Budget K w b.set

namespace Patch
variable (p : Patch K w b A)
include p

private theorem step_rate (hl : Ev (0 ≤ L)) (hs : Ev (Step b n L u v)) (hv : B v r) :
    B u ((1+L)⁻¹*r) := by
  refine ⟨hv.compact, hs.mono fun h => h.reg.continuousOn, ?_⟩
  obtain ⟨H, hH, ht⟩ := p.length
  have h : Ev ((L+H⁻¹)*w.N b.set u ≤ Real.exp 2 * w.N b.set v) := by
    evt [hl, ht, hs, hv.cts] with hl ht hs hc
    exact energy ht.1 ht.2.1 ht.2.2 hl (hs.reg.lower (by simp))
      (fun x hx he => (hs.start x hx he).self_of_nhds) hc (fun x hx => (hs.eqn x hx).self_of_nhds)
  have hp : Ev (0 < H) := ht.mono fun h => zero_lt_one.trans_le h.1
  have hn : Ev (0 ≤ w.N b.set u) := Ev.all (w.nonneg ..)
  dominance only [h, hp, hn, hl, hv.bound, hH]

private theorem step (hs : Ev (Step b n 0 u v)) (hv : B v r) :
    B u r :=
  by simpa using p.step_rate (Ev.all le_rfl) hs hv

private theorem step_dt (hl : Ev (0 ≤ L)) (hs : Ev (Step b n L u v))
    (hv : B v r) : B (pd 0 u) r := by
  refine (hv.sub (((p.step_rate hl hs hv).mul L).trans (by dominance only [hl]))).congr ?_
  exact hs.mono fun h x hx =>
    (sub_eq_of_eq_add (Filter.Eventually.self_of_nhds (h.eqn x hx)).symm)

omit p in
private theorem taps (R : Fin 4 → Fin 4 → Prop) [DecidableRel R]
    (hc : Ev (ContinuousOn A b.set))
    (ha : ∀ x : ℋ (X 4), Ev (x ∈ b.set) → K.g.Dom (A x) 1)
    (h : ∀ i j, R i j → B (pd i (pd j u)) r) :
    B (fun x => ∑ i, ∑ j, if R i j then A x i j * hes4 u x i j else 0) r := by
  have cp := Ev.all (p := IsCompact b.set) (by intro; exact b.compact)
  refine Budget.sum cp (fun i => Budget.sum cp (fun j => ?_) _) _
  by_cases hij : R i j
  · simp only [ite_eq_left hij]
    refine (h i j hij).test ?_ (fun x hx => mul_dom (((ha x hx).coord i).coord j) .self_norm)
    evt [hc, (h i j hij).cts] with hc hd
    exact (continuousOn_pi.mp (continuousOn_pi.mp hc i) j).mul hd
  · simp only [ite_eq_right hij]
    exact Budget.zero cp

private theorem of_tap (hu : Ev (Admissible b u))
    (hv : B (fun x => tap (A x) u x) r)
    (ht : ∀ i j, i = 0 ∨ j = 0 → B (pd i (pd j u)) r)
    (i j) (hij : active i j) : B (pd i (pd j u)) r := by
  by_cases ht' : i = 0 ∨ j = 0
  · exact ht i j ht'
  have hh := taps (fun i j => i = 0 ∨ j = 0) (p.reg.mono fun h => h.continuousOn)
    (fun x hx => (p.cost x hx).1) ht
  have hs : B (fun x => screen (A x) (hes4 u x)) r := by
    refine (hv.sub hh).congr ?_
    evt [p.shape, hu] with ha hu
    exact fun x hx => sub_eq_of_eq_add (tap_split (ha x hx) ((hu.reg x hx).lower (by decide)))
  obtain ⟨hi, hj⟩ := (or_assoc.symm.mp hij).resolve_left ht'
  refine ⟨hs.compact, hu.mono (fun h => ((h.reg.pd j le_rfl).pd i (l := 1) le_rfl).continuousOn),
    Gauge.Dom.trans ?_ hs.bound⟩
  intro ε hε
  have hb : Ev (∀ x ∈ b.set, 1 ≤ K.val ^ ε * angularDet (A x) ∧
      A x 2 2 ^ 2 ≤ K.val ^ ε * angularDet (A x) ∧
      A x 3 3 ^ 2 ≤ K.val ^ ε * angularDet (A x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨ha, _, hp, hlo⟩ := p.cost x hx
    refine Ev.and ?_ (Ev.and ?_ ?_)
    · dominance only [hp, hlo, hε]
    · dominance only [hp, hlo, hε, (ha.coord 2).coord 2]
    · dominance only [hp, hlo, hε, (ha.coord 3).coord 3]
  evt [hu, hs.cts, hb] with hu hc hb
  rw [Real.norm_of_nonneg (w.nonneg _ _), abs_of_nonneg (w.nonneg _ _)]
  exact elliptic w hu hc (Real.rpow_pos_of_pos K.pos _) hb hi hj

/-- Angular gain for the auxiliary (power-damped) primitive. If we know the
bound for tap applied to that primitive, we know it for all active second
derivatives, by ellipticity and the transport. Hence a failure has to be a
failure already on tap. But commuting with tap and using the damping gives
back the tap size bounded by itself times a power saving. -/
private theorem screened {ε : ℝ} (he : 0 < ε) (hl : Ev (L = K.val ^ ε))
    (hu : Ev (Admissible b u)) (hs : Ev (Step b 2 L u v))
    (hg : ∀ j, B (pd j v) r) (hv : B (fun x => tap (A x) v x) r) :
    ∀ i j, active i j → B (pd i (pd j u)) r := by
  have hp : Ev (0 ≤ L) := hl.mono fun h => by rw [h]; exact Real.rpow_nonneg K.pos.le _
  have h₀ j : B (pd 0 (pd j u)) r :=
    p.step_dt hp (hs.mono fun h => h.der j) (hg j)
  have ht i j (hij : i = 0 ∨ j = 0) : B (pd i (pd j u)) r := by
    rcases hij with rfl|rfl
    · exact h₀ j
    · exact (h₀ i).congr (hu.mono fun h x hx => pd_comm _ _ ((h.reg x hx).lower (by decide)))
  have comm := (hs.and p.reg).mono fun h => h.1.tap' h.2
  have self := Budget.self (K := K) (w := w) hv.compact (comm.mono fun h => h.reg.continuousOn)
  refine p.of_tap hu (self.trans ?_) ht
  by_contra hbad
  have hlo := (Gauge.Dom.total _ _).resolve_left hbad
  have h₁ := p.of_tap hu self (fun i j hij => (ht i j hij).trans hlo)
  have h₂ := taps active (p.reg.mono fun h => (h.pd 0 (l := 0) le_rfl).continuousOn)
    (fun x hx => (p.cost x hx).2.1) h₁
  have h₃ := p.step_rate hp comm ((hv.trans hlo).add h₂)
  dominance only [hl, he, hp, hbad, h₃.bound]

omit p in
private theorem D2 (h : Ev (Step b 2 L u v)) (i j) :
    Ev (Step b 0 L (pd i (pd j u)) (pd i (pd j v))) :=
  h.mono fun h => (h.der j).der i

omit p in
private theorem squeeze (h : ∀ ε : ℝ, 0 < ε → B u (K.val ^ ε * r)) :
    B u r := by
  refine ⟨(h 1 zero_lt_one).compact, (h 1 zero_lt_one).cts, ?_⟩
  intro ε he
  have bound := (h (ε/2) (half_pos he)).bound _ (half_pos he)
  evt [bound]
  rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg K.pos.le _), ← mul_assoc,
    ← Real.rpow_add K.pos, add_halves] at bound

private theorem active_gain (hv : Ev (Admissible b v)) (hs : Ev (Step b 2 0 u v))
    (hg : ∀ j, B (pd j v) r) (hp : B (fun x => tap (A x) v x) r)
    (i j) (hij : active i j) :
    B (pd i (pd j u)) r := by
  refine squeeze fun ε he => ?_
  let z : ℋ (X 4 → ℝ) := damp (K.val ^ ε) (b.lo 0) v
  have hz : Ev (Step b 2 (K.val ^ ε) z v) := hv.mono fun h => h.step _
  have h₁ := p.screened he (Ev.all rfl) (hv.mono fun h => h.damped _) hz hg hp i j hij
  have h₂ := p.step ((Ev.and (D2 hs i j) (D2 hz i j)).mono fun h => h.1.diff h.2)
    (h₁.mul (K.val ^ ε))
  exact (h₂.add (h₁.trans (by dominance only [he]))).congr (Ev.all (fun _ => sub_add_cancel ..))

/-- Taking a time primitive preserves the L² charge (up to subpower). -/
theorem angular_gain (hv : Ev (Admissible b v))
    (h : B (fun x => charge K.val (A x) v x) r) :
    B (fun x => charge K.val (A x) (damp 0 (b.lo 0) v) x) r := by
  let y : ℋ (X 4 → ℝ) := damp 0 (b.lo 0) v
  have hs : Ev (Step b 2 0 y v) := hv.mono fun h => h.step _
  have hc (x : ℋ (X 4)) : Charged K (A x) v x ‖charge K.val (A x) v x‖ :=
    Charged.of_total .self_norm
  have hg i : B (pd i v) r :=
    h.test (hv.mono fun h => (h.reg.pd i (l := 2) le_rfl).continuousOn)
      (fun x _ => (hc x).pd_dom i)
  have hp : B (fun x => tap (A x) v x) r := by
    have hv' : Ev (ContinuousOn (fun x => principal (A x) v x) b.set) := by
      evt [p.reg, hv] with ha hv
      exact principal_cts ha.continuousOn (hv.reg.lower (by decide))
    exact (h.test hv' (fun x _ => (hc x).princ)).congr
      (p.shape.mono fun ha x hx => (tap_eq (ha x hx) _ _).symm)
  have hy : B y r :=
    p.step hs (h.test (hv.mono fun h => h.reg.continuousOn) (fun x _ => (hc x).val))
  have hy' : B (grad4 y) r :=
    Budget.pi h.compact fun i => p.step (hs.mono fun h => h.der i) (hg i)
  have hyp : B (fun x => principal (A x) y x) r :=
    (taps active (p.reg.mono fun h => h.continuousOn)
      (fun x hx => (p.cost x hx).1) (p.active_gain hv hs hg hp)).congr
      (p.shape.mono fun ha x hx => tap_eq (ha x hx) _ _)
  have hd i j : B (pd i (pd j v)) (K.val*r) := by
    refine (h.mul K.val).test (hv.mono fun h =>
      ((h.reg.pd j le_rfl).pd i (l := 1) le_rfl).continuousOn) (fun x _ => ?_)
    exact (((hc x).hes.coord i).coord j).trans (by dominance only)
  have hy'' : B (hes4 y) (K.val*r) :=
    Budget.pi h.compact fun i => Budget.pi h.compact fun j =>
      p.step (D2 hs i j) (hd i j)
  exact ((hy.norm.add hy'.norm).add hyp.norm).add
    ((hy''.norm.mul K.val⁻¹).trans (by dominance only))

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
