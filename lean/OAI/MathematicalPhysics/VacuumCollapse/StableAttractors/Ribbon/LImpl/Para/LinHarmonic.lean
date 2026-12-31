module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para.LinRay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct

/-!
# Harmonics of the paraxial equation

* `Mode.apply`: on a mode, with polarization transported,
  the operator is proportional to the quadratic Schrödinger operator
  on each constant-label slice.
* `Duhamel.response_apply`: apply the operator to a retarded integral of
  solutions plus initial solution; get endpoint term (moving integration limit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open Filter
open scoped Topology
open Complex (I)

/-! ## Single harmonic -/

/-- Insert waist-scale transverse coordinate. -/
def waist (s : Span) (u t : ℝ) (Y : X 2) : X 4 := ixt u (s.ℓ • Y) t

lemma waist_inv {s : Span} (h : s.ℓ ≠ 0) (x : X 4) :
    waist s (x 0) (x 3) (s.ℓ⁻¹ • xx x) = x := by
  unfold waist
  rw [smul_inv_smul₀ h, ixt_xx]

/-- A single harmonic times a scalar function on the constant-label slice. -/
structure Mode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Span) (u j : ℝ) (W : ℝ → ℂ →L[ℝ] E) (b : ST → ℂ)
    (f : X 4 × ℝ → E) (t : ℝ) (Y : X 2) (ψ : ℝ) : Prop where
  eq : ∀ t Y ψ, f (waist s u t Y, ψ) = W t (b (t, Y) * Complex.exp (I * j * ψ))
  regular : CAt 2 f (waist s u t Y, ψ)
  smooth : CAt 2 b (t, Y)

namespace Mode
open StableAttractors.Extensions Ribbon.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Span} {u j t : ℝ} {Y : X 2} {ψ : ℝ}
  {W : ℝ → ℂ →L[ℝ] E} {b : ST → ℂ} {f : X 4 × ℝ → E}

local notation "ιψ" => (Sum.inr () : Fin 4 ⊕ Unit)
local notation "e" => Complex.exp (I * j * ψ)
local notation "k" => (I * (j : ℂ))

private lemma exp_deriv (j ψ : ℝ) :
    HasDerivAt (fun p : ℝ ↦ Complex.exp (I * j * p))
      (Complex.exp (I * j * ψ) * (I * j)) ψ := by
  simpa using (((hasDerivAt_id' ψ).ofReal_comp).const_mul (I * j)).cexp

variable (m : Mode s u j W b f t Y ψ)
include m

private lemma near {r : ℝ} {v φ : ℝ → ℝ} {y : ℝ → X 2}
    (ht : Tendsto v (𝓝 r) (𝓝 t)) (hy : Tendsto y (𝓝 r) (𝓝 Y)) (hφ : Tendsto φ (𝓝 r) (𝓝 ψ)) :
    ∀ᶠ z in 𝓝 r, Mode s u j W b f (v z) (y z) (φ z) := by
  have hw : Tendsto (fun z ↦ waist s u (v z) (y z)) (𝓝 r) (𝓝 (waist s u t Y)) :=
    ((ixtCLM ℝ).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds ((hy.const_smul _).prodMk_nhds ht))
  filter_upwards [(ht.prodMk_nhds hy).eventually (m.smooth.ev (by decide)),
    (hw.prodMk_nhds hφ).eventually (m.regular.ev (by decide))] with z h g
  exact ⟨m.eq, g, h⟩

-- Transverse differentiation at fixed ψ and t, also applies iteratively (nearby
-- the Mode hypotheses still hold). One inverse ℓ from the waist coordinates.

private lemma spatial (h : s.ℓ ≠ 0)
    {g : X 4 × ℝ → E} {a : ST → ℂ} (c : ℂ)
    (hg : DifferentiableAt ℝ g (waist s u t Y, ψ)) (ha : DifferentiableAt ℝ a (t, Y))
    (he : ∀ y, Mode s u j W b f t y ψ →
      g (waist s u t y, ψ) = W t (a (t, y) * c))
    (i) :
    pd (.inl (tx i)) g (waist s u t Y, ψ) =
      W t (pd (.inr i) a (t, Y) * (c * (s.ℓ⁻¹ : ℝ))) := by
  let y := fun r : ℝ ↦ Y + r • s.ℓ⁻¹ • axis _ i
  have y0 : y 0 = Y := by simp [y]
  have dy : HasDerivAt y (s.ℓ⁻¹ • axis _ i) 0 := hasDerivAt_affine ..
  have d : HasDerivAt (fun r ↦ a (t, y r)) (s.ℓ⁻¹ • pd (.inr i) a (t, Y)) 0 := by
    unfold pd
    rw [← map_smul, axis_inr, Prod.smul_mk, smul_zero]
    exact ha.along_path ((hasDerivAt_const 0 t).prodMk dy) (by rw [y0])
  have dw : HasDerivAt (fun r ↦ waist s u t (y r)) (axis (X 4) (tx i)) 0 := by
    rw [← ixt_axis_tx]
    exact (hasDerivAt_const _ _).ixt
      ((dy.const_smul s.ℓ).congr_deriv (smul_inv_smul₀ h _)) (hasDerivAt_const _ _)
  apply (hg.along_path (dw.prodMk (hasDerivAt_const _ ψ)) (by rw [y0])).unique
  have dr := (W t).hasFDerivAt.comp_hasDerivAt 0 (d.mul_const c)
  refine (dr.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Complex.real_smul]
    congr 1
    ring
  · have ty : Tendsto y (𝓝 0) (𝓝 Y) := y0 ▸ dy.continuousAt
    exact (m.near tendsto_const_nhds ty tendsto_const_nhds).mono fun _ h ↦ he _ h

private lemma angular :
    pd ιψ f (waist s u t Y, ψ) = W t (b (t, Y) * (e * k)) := by
  rw [pd_inr _ (m.regular.diff (by decide)), pd_real]
  simp only [m.eq]
  exact ((W t).hasFDerivAt.comp_hasDerivAt ψ ((exp_deriv _ _).const_mul _)).deriv

private lemma twice :
    pd ιψ (pd ιψ f) (waist s u t Y, ψ) = W t (b (t, Y) * (e * k * k)) := by
  rw [pd_inr _ ((m.regular.pd _ (by decide)).diff1), pd_real]
  refine HasDerivAt.deriv ?_
  refine ((W t).hasFDerivAt.comp_hasDerivAt ψ
    (((exp_deriv _ _).mul_const _).const_mul _)).congr_of_eventuallyEq ?_
  exact (m.near tendsto_const_nhds tendsto_const_nhds tendsto_id).mono fun _ h ↦ h.angular

private lemma cross (h : s.ℓ ≠ 0) (i) :
    pd (.inl (tx i)) (pd ιψ f) (waist s u t Y, ψ) =
      W t (pd (.inr i) b (t, Y) * (e * k * (s.ℓ⁻¹ : ℝ))) :=
  m.spatial h _ ((m.regular.pd _ (by decide)).diff1) (m.smooth.diff (by decide))
    (fun _ w ↦ w.angular) i

private lemma second (h : s.ℓ ≠ 0) (i l) :
    pd (.inl (tx i)) (pd (.inl (tx l)) f) (waist s u t Y, ψ) =
      W t (pd (.inr i) (pd (.inr l) b) (t, Y) * (e * (s.ℓ⁻¹ : ℝ) * (s.ℓ⁻¹ : ℝ))) :=
  m.spatial h _ ((m.regular.pd _ (by decide)).diff1)
    ((m.smooth.pd _ (by decide)).diff1)
    (fun _ w ↦ w.spatial h _ (w.regular.diff (by decide)) (w.smooth.diff (by decide))
      (fun _ _ ↦ w.eq ..) l) i

private lemma time {G : E →L[ℝ] E}
    (hg : HasDerivAt W (G.comp (W t)) t) :
    pd (.inl 3) (pd ιψ f) (waist s u t Y, ψ) =
      G (W t (b (t, Y) * (e*k))) + W t (pd (.inl ()) b (t, Y) * (e*k)) := by
  have hw := (hasDerivAt_ixt_t u (s.ℓ • Y) t).prodMk (hasDerivAt_const _ ψ)
  apply (((m.regular.pd ιψ (by decide)).diff1).along_path hw rfl).unique
  refine (hg.clm_apply ((m.smooth.diff (by decide)).along_left.mul_const
    (e*k))).congr_of_eventuallyEq ?_
  exact (m.near tendsto_id tendsto_const_nhds tendsto_const_nhds).mono fun _ h ↦ h.angular

omit m in
private lemma scalar (hh : s.ℓ ≠ 0) (hb : s.B ≠ 0) (hj : j ≠ 0)
    (a r n : ℝ) (w dt d l c : ℂ) :
    (2*a/s.lam) • ((r/2) • w * (c*k) + dt * (c*k) +
      (s.ℓ • d) * (c*k * (s.ℓ⁻¹ : ℝ))) +
    (a • l) * (c * (s.ℓ⁻¹ : ℝ) * (s.ℓ⁻¹ : ℝ)) +
    (a*(s.ℓ^2*n)/s.lam^2) • w * (c*k*k) =
    (dt + d + -I/2 * ((s.B/j) • l) + ((r : ℂ)/2 + I/2 * ((s.B/j)⁻¹*n : ℝ)) * w) *
    ((2*a/s.lam : ℝ) * (c*k)) := by
  simp only [Span.lam, Complex.real_smul]
  push_cast
  have h1 : (s.ℓ : ℂ) ≠ 0 := by exact_mod_cast hh
  have h2 : (s.B : ℂ) ≠ 0 := by exact_mod_cast hb
  have h3 : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Separation of modes. Generator contribution cancels D and supplies trace
for the Schrödinger operator; remaining identity scalar after factoring W. -/
lemma apply (H : Lead E) (hh : s.ℓ ≠ 0) (hb : s.B ≠ 0) (hj : j ≠ 0)
    (hg : HasDerivAt W ((H.transGen (u, t)).comp (W t)) t) :
    H.apply s f (waist s u t Y, ψ) =
      W t ((blocks H.toQuad (s.B/j) u t).op b (t, Y) *
        ((2 * H.a (u, t) / s.lam : ℝ) * (e * k))) := by
  have key : axisKey (waist s u t Y) = (u, t) := by
    simp [axisKey, waist, ixt_zero, ixt_last]
  have xx' : xx (waist s u t Y) = s.ℓ • Y := xx_ixt ..
  have tr (x y z : E) :
      H.transGen (u, t) x + y + z + H.D (u, t) x =
      ((H.L (u, t)).tr / 2) • x + y + z := by
    simp [Lead.transGen]
    abel
  simp only [Lead.apply, key, xx', m.time hg, m.cross hh, m.second hh, m.angular, m.twice, tr]
  simp only [← map_smul (W t), ← map_add (W t), ← map_sum (W t)]
  congr 1
  simp only [Blocks.op, blocks, Pi.smul_apply, smul_eq_mul]
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  have bil (A : Mat 2) : A.bil (s.ℓ • Y) (s.ℓ • Y) = s.ℓ^2 * A.bil Y Y := by
    simp [pow_two, mul_assoc]
  simp only [Mat.mv_smul, bil, Mat.smul_bil, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]
  exact scalar hh hb hj ..

end Mode

/-! ## Duhamel principle -/

open Set MeasureTheory

namespace Duhamel

abbrev Z := X 4 × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Lead E) (s : Span)

private def time : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 3).comp (ContinuousLinearMap.fst ℝ _ _)

private lemma dt (i) :
    time (axis Z i) = if i = Sum.inl 3 then 1 else 0 := by
  cases i with
  | inl i =>
    change (Pi.single i 1 : X 4) 3 = _
    simp [Pi.single_apply, eq_comm]
  | inr _ => simp; rfl

private lemma boundary {g : Z → E} {z : Z} (hg : CAt 2 g z) :
    H.apply s (fun x ↦ (time x - time z) • g x) z =
      (2 * H.a (axisKey z.1) / s.lam) • pd (.inr ()) g z := by
  let θ := fun x ↦ time x - time z
  have c : CAt 2 θ z := time.contDiff.contDiffAt.sub contDiffAt_const
  have d (i) : pd i θ = fun _ ↦ if i = Sum.inl 3 then 1 else 0 := by
    funext x
    rw [pd_of _ (time.hasFDerivAt.sub_const _), dt]
  change H.apply s (fun x ↦ θ x • g x) z = _
  simp only [Lead.apply, pd_pd_smul _ _ c hg,
    pd_smul _ (c.diff (by decide)) (hg.diff (by decide)), d, pd_const]
  simp [show θ z = 0 from sub_self _, tx_ne_last]

private lemma ev_int {f : Z → ℝ → E} {z : Z} {a b : Z → ℝ}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (hf : ∀ t ∈ uIcc (a z) (b z), CAt 2 (Function.uncurry f) (z, t)) :
    ∀ᶠ x in 𝓝 z, IntervalIntegrable (f x) volume (a x) (b x) := by
  have hv : ∀ᶠ x in 𝓝 z, ∀ t ∈ uIcc (a x) (b x), CAt 2 (Function.uncurry f) (x, t) :=
    eventually_all_uIcc ha hb (fun t ht ↦ (hf t ht).ev (by decide))
  filter_upwards [hv] with x hx
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact ((hx t ht).continuousAt.comp (f := fun t ↦ (x, t))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

variable [CompleteSpace E]

/-- With moving upper limit. Split the integral at the base upper limit `b`,
then pull the short remainder back to [0,1], exhibiting a factor `time−b`.
Thus the only contribution comes from ∂t landing on this factor. -/
theorem duhamel {f : Z → ℝ → E} {z : Z} {a : ℝ}
    (hf : ∀ t ∈ uIcc a (z.1 3), CAt 2 (Function.uncurry f) (z, t))
    (h : ∀ t ∈ uIcc a (z.1 3), H.apply s (fun x ↦ f x t) z = 0) :
    let g := fun x : Z ↦ ∫ t in a..x.1 3, f x t
    CAt 2 g z ∧ H.apply s g z =
      (2 * H.a (axisKey z.1) / s.lam) • deriv (fun p ↦ f (z.1, p) (z.1 3)) z.2 := by
  intro g
  let b := time z
  let r := fun x ↦ ∫ t in (0 : ℝ)..1, f x (b + (time x - b) * t)
  have endpt : CAt 2 (Function.uncurry f) (z, b) := hf _ right_mem_uIcc
  have hr : CAt 2 r z := by
    apply cAt_intervalIntegral
    intro t _
    apply CAt.chain (g := Function.uncurry f)
      (f := fun p : Z × ℝ ↦ (p.1, b + (time p.1 - b) * p.2))
    · simpa [b]
    · unfold CAt; fun_prop
  have he : g =ᶠ[𝓝 z]
      fun x ↦ (∫ t in a..b, f x t) + (time x - b) • r x := by
    filter_upwards [
      ev_int (b := fun _ ↦ b) (a := fun _ ↦ a) continuousAt_const continuousAt_const hf,
      ev_int (a := fun _ ↦ b) continuousAt_const time.continuous.continuousAt
        (f := f) (z := z) (by simpa [b])
    ] with x hi hj
    unfold r
    rw [intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one,
      add_sub_cancel, intervalIntegral.integral_add_adjacent_intervals hi hj]
    rfl
  have c : CAt 2 (fun x ↦ ∫ t in a..b, f x t) z := cAt_intervalIntegral hf
  have d : CAt 2 (fun x ↦ (time x - b) • r x) z :=
    (time.contDiff.contDiffAt.sub contDiffAt_const).smul hr
  refine ⟨CAt.congr (c.add d) he, ?_⟩
  rw [H.apply_congr s he, H.apply_add s c d,
    (H.local2 s z).through_interval (b := b) hf, intervalIntegral.integral_congr (b := b) h,
    intervalIntegral.integral_zero, zero_add, boundary H s hr]
  rcases z with ⟨x, ψ⟩
  rw [pd_inr _ (hr.diff (by decide)), pd_real]
  have rr (p) : r (x, p) = f (x, p) (x 3) := by
    have tx : time (x, p) = b := rfl
    simp [r, tx, show b = x 3 from rfl]
  simp_rw [rr]

def harm (j : ℝ) (w : X 4 → Pol E) (z : Z) : E :=
  w z.1 (Complex.exp (I * j * z.2))

omit [CompleteSpace E] in
lemma harm_c {z : Z} (j : ℝ) {u : X 4 → Pol E} (hu : CAt 2 u z.1) :
    CAt 2 (harm j u) z :=
  (CAt.chain (f := Prod.fst) hu contDiffAt_fst).clm_apply
    (contDiffAt_const.mul (CAt.clm contDiffAt_snd Complex.ofRealCLM)).cexp

theorem response_apply {z : Z} {a : ℝ} (j : ℝ)
    (u : X 4 → Pol E) (v : ℝ → X 4 → Pol E)
    (hu : CAt 2 u z.1)
    (hv : ∀ t ∈ uIcc a (z.1 3), CAt 2 (Function.uncurry v) (t, z.1))
    (pu : H.apply s (harm j u) z = 0)
    (pv : ∀ t ∈ uIcc a (z.1 3), H.apply s (harm j (v t)) z = 0) :
    let g := harm j (fun x ↦ u x + ∫ t in a..x 3, v t x)
    CAt 2 g z ∧ H.apply s g z =
      (2 * H.a (axisKey z.1) / s.lam) •
        v (z.1 3) z.1 (Complex.exp (I * j * z.2) * (I * j)) := by
  intro g
  let f := fun x t ↦ harm j (v t) x
  have hu' := harm_c (z := z) j hu
  have hv' (t) (ht : t ∈ uIcc a (z.1 3)) :
      CAt 2 (fun p : Z × ℝ ↦ v p.2 p.1.1) (z, t) :=
    CAt.chain (f := fun p : Z × ℝ ↦ (p.2, p.1.1)) (g := Function.uncurry v)
      (hv t ht)
      (contDiffAt_snd.prodMk contDiffAt_fst.fst)
  have hf (t) (ht : t ∈ uIcc a (z.1 3)) : CAt 2 (Function.uncurry f) (z, t) :=
    (hv' t ht).clm_apply
      (contDiffAt_const.mul (CAt.clm contDiffAt_fst.snd Complex.ofRealCLM)).cexp
  obtain ⟨cg, dg⟩ := duhamel H s hf pv
  have he : g =ᶠ[𝓝 z] fun x ↦ harm j u x + ∫ t in a..x.1 3, f x t := by
    filter_upwards [ev_int (a := fun _ ↦ a) (b := fun x ↦ x.1 3) (z := z)
      (f := fun x t ↦ v t x.1) continuousAt_const time.continuous.continuousAt hv'] with x hx
    simp only [g, harm, add_apply]
    exact congrArg (_ + ·)
      ((ContinuousLinearMap.apply ℝ E _).intervalIntegral_comp_comm hx).symm
  refine ⟨CAt.congr (hu'.add cg) he, ?_⟩
  rw [H.apply_congr s he, H.apply_add s hu' cg, pu, zero_add, dg]
  exact congrArg (_ • ·)
    ((v (z.1 3) z.1).hasFDerivAt.comp_hasDerivAt _ (Mode.exp_deriv _ _)).deriv

end Duhamel

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para
