module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Trail
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.VF.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Analytic control of inverse arrows

In a trail we have estimates for nominal prefix maps, but would like to pull
a small defect back through them. See `inverse_step`.

To move through the inverse we flow using a **right inverse derivative**.
This has particularly simple estimates: on reduced tangents it is the
symplectic adjoint. The flow evaluates the given inverse exactly (since our
arrow is literally a permutation on each fiber). This argument lets us
retain analyticity bounds for moving inputs at the full scale of control
of the forward map, even if the defect must be much smaller.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Two Final Symp
open Filter Asymptotics ContinuousLinearMap
open scoped FastNormed FastCore

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {y : ι → E} {r s w : ι → ℝ}

section Inverse

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def chart (x : E → F) (c : ℝ) (z : E × F) : F :=
  x z.1 + c • z.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] private theorem chart_zero (x : E → F) (c : ℝ) (v : E) :
    chart x c (v, 0) = x v := by simp only [chart, smul_zero, add_zero]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Recover a derivative estimate from readout in the moving chart. -/
private theorem partial_eq
    {x : E → F} {c : ℝ} (hc : c ≠ 0) {f : F → G} {z : E × F}
    (h : DifferentiableAt ℝ f (chart x c z))
    (h' : DifferentiableAt ℝ (f ∘ chart x c) z) :
    fderiv ℝ f (chart x c z) = c⁻¹ •
      (fderiv ℝ (f ∘ chart x c) z).comp (inr ℝ E F) := by
  have h₁ := h'.hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
  have h₂ := h.hasFDerivAt.comp z.2 (((hasFDerivAt_id (𝕜 := ℝ) z.2).const_smul c).const_add
    (x z.1))
  rw [eq_inv_smul_iff₀ hc]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply, ← map_smul]
  exact (DFunLike.congr_fun (h₂.unique h₁) v :)

private theorem d_est
    {b : ι → ℝ}
    {x : ι → E → F}
    {f : ι → F → G}
    (hr : ∀ᶠ i in l, 0 < r i)
    (he : AMov l (fun i => (y i, 0)) s
      (fun i => f i ∘ chart (x i) (r i / s i)) b)
    (hf : ∀ᶠ z in near l (fun i => (y i, 0)) s,
      DifferentiableAt ℝ (f z.1) (chart (x z.1) (r z.1 / s z.1) z.2)) :
    AEst l (fun i => (y i, 0)) s
      (fun i => fderiv ℝ (f i) ∘ chart (x i) (r i / s i)) (fun i => b i / r i) := by
  let c := fun i => (r i / s i)⁻¹
  let block := (compL ℝ F (E × F) G).flip (inr ℝ E F)
  have hd := (AEst.const he.pos (isBigO_refl c l)).smul (he.fderiv.clm block)
  refine (hd.mono (EventuallyEq.isBigO ?_)).congr ?_
  · filter_upwards [he.pos] with i hs
    dsimp [c]
    rw [inv_div, div_mul_div_comm, mul_comm (s i), mul_div_mul_right _ _ hs.ne']
  · filter_upwards [tendsto_fst_near.eventually hr, near_pos, hf, he.est.analyticAt]
      with z hr hs h h'
    apply partial_eq (div_ne_zero hr.ne' hs.ne') h
    simpa only [sub_add_cancel] using h'.differentiableAt.add_const
      ((f z.1 ∘ chart (x z.1) (r z.1 / s z.1)) (y z.1, 0))

variable [CompleteSpace E] [CompleteSpace F]

/-- Straight path in the target with frozen parameter. -/
private theorem eval_lift (X : VF (E × F)) (x : E → F) (c : ℝ) (f : F → F) (d : E → F)
    (h : ∀ z ∈ X.dom, (X.vec z).1 = 0 ∧ DifferentiableAt ℝ f (chart x c z) ∧
      fderiv ℝ f (chart x c z) (c • (X.vec z).2) = d z.1)
    (z : E × F) (ht : 1 ∈ X.times z) :
    (X.flow 1 z).1 = z.1 ∧
      f (chart x c (X.flow 1 z)) - d z.1 = f (chart x c z) := by
  have hf (t) : (X.flow t z).1 = z.1 :=
    X.eq_of_first_integral (f := Prod.fst) (fun _ _ => differentiableAt_fst)
      (fun _ hm => by rw [fderiv_fst]; exact (h _ hm).1) t z
  refine ⟨hf 1, ?_⟩
  have hd (t) (hm : t ∈ X.times z) :
      HasDerivWithinAt (fun t => f (chart x c (X.flow t z)) - t • d z.1) 0 (X.times z) t := by
    obtain ⟨hfd, he⟩ := (h _ (X.flow_mem hm)).2
    have hz : HasDerivAt (fun t => chart x c (X.flow t z)) (c • (X.vec (X.flow t z)).2) t := by
      simp only [chart, hf]
      have h2 := hasFDerivAt_snd.comp_hasDerivAt t (X.hasDerivAt_flow hm)
      exact ((h2.const_smul c).const_add (x z.1) :)
    have hfd' := hfd.hasFDerivAt.comp_hasDerivAt t hz
    rw [he, hf] at hfd'
    have hl := (hasDerivAt_id t).smul_const (d z.1)
    rw [one_smul] at hl
    rw [← sub_self (d z.1)]
    exact (hfd'.sub hl).hasDerivWithinAt
  have hc := (X.ordConnected_times z).convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) hd (fun _ _ => (norm_zero : ‖(0 : F)‖ = _).le)
    (X.zero_mem_times.mpr (X.mem_dom ht)) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, one_smul, X.flow_zero, zero_smul, sub_zero] at hc

/-- The analytic argument, independent of arrows. Work in the moving chart;
the induced vector field only uses derivatives in the vertical direction.
Also estimate variation of any output `k` controlled in the chart. -/
private theorem step
    {b d : ι → ℝ}
    {f g : ι → F → F} (hg : ∀ i, Function.LeftInverse (g i) (f i))
    {p : ι → F → Prop}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hd : d =o[l] r)
    {x a : ι → E → F}
    {k : ι → F → G}
    (hp : ∀ᶠ z in near l (fun i => (y i, 0)) s, p z.1 (chart (x z.1) (r z.1 / s z.1) z.2))
    (hk : AMov l (fun i => (y i, 0)) s
      (fun i => k i ∘ chart (x i) (r i / s i)) b)
    {V : ι → E × F → F}
    (he : AEst l (fun i => (y i, 0)) s V d)
    (hV : ∀ i (z : E × F),
      let q := chart (x i) (r i / s i) z
      p i q → DifferentiableAt ℝ (f i) q ∧
        fderiv ℝ (f i) q (V i z) = a i z.1 - f i (x i z.1)) :
    AEst l y s (fun i u => g i (a i u) - x i u) d ∧
      AEst l y s (fun i u => k i (g i (a i u)) - k i (x i u)) (fun i => b i * d i / r i) ∧
      ∀ᶠ z in near l y s, p z.1 (g z.1 (a z.1 z.2)) := by
  let o := fun i => (y i, (0 : F))
  let c := fun i => r i / s i
  let m := fun i => (c i)⁻¹ * d i
  have hs := he.pos
  have hc : ∀ᶠ i in l, c i ≠ 0 := by
    filter_upwards [hr, hs] with i hr hs
    exact div_ne_zero hr.ne' hs.ne'
  have hm : m =o[l] s := by
    refine ((isBigO_refl _ _).mul_isLittleO hd).congr' .rfl ?_
    filter_upwards [hr] with i hr
    dsimp [c]
    rw [inv_div, div_mul_cancel₀ _ hr.ne']
  let X := fun i => VF.ofVec {z | p i (chart (x i) (c i) z)} fun z =>
      ((0 : E), (c i)⁻¹ • V i z)
  have hX : AEst l o s (fun i => (X i).vec) m :=
    (AEst.zero hs).prodMk ((AEst.const hs (isBigO_refl _ _)).smul he)
  have hmem : ∀ᶠ z in near l o s, z.2 ∈ (X z.1).dom := by
    filter_upwards [eventually_near_nhds hp, hX.analyticAt] with z hp hz
    exact VF.ofVec_mem hp hz.contDiffAt
  have hstep :
      (∀ᶠ z in near l o s, 1 ∈ (X z.1).times z.2) ∧
      AEst l o s (fun i z => (X i).flow 1 z - z) m := by
    simpa only [one_mul] using VF.aEst_flow_const X (t := fun _ => 1) hmem hX
      (by simpa only [one_mul] using hm)
  have inside {i : ι} {z} (hz : z ∈ (X i).dom) : p i (chart (x i) (c i) z) :=
    (interior_subset hz.1 :)
  let launch := fun (_ : ι) (u : E) => (u, (0 : F))
  have hl : AMov l y s launch s := (AMov.id hs).prodMk (AMov.zero hs)
  have hit : ∀ᶠ z in near l y s, 1 ∈ (X z.1).times (launch z.1 z.2) :=
    (hl.tendsto hs).eventually hstep.1
  let final := fun i u => (X i).flow 1 (launch i u)
  have eq : ∀ᶠ z in near l y s,
      g z.1 (a z.1 z.2) = chart (x z.1) (c z.1) (final z.1 z.2) ∧ (final z.1 z.2).1 = z.2 := by
    filter_upwards [hit, tendsto_fst_near.eventually hc]
    rintro ⟨i, u⟩ h hc
    obtain ⟨hf, hv⟩ := eval_lift (X i) (x i) (c i) (f i) (fun u => a i u - f i (x i u))
      (fun z hz => by
        refine ⟨rfl, (hV i z (inside hz)).1, ?_⟩
        have h' : c i • ((X i).vec z).2 = V i z := smul_inv_smul₀ hc _
        rw [h']
        exact (hV i z (inside hz)).2)
      (u, 0) h
    rw [chart_zero, ← sub_add, add_eq_right, sub_eq_zero] at hv
    exact ⟨hv ▸ hg i _, hf⟩
  have he' : AEst l y s (fun i u => final i u - launch i u) m :=
    hstep.2.comp_mov (f := launch) hl
  refine ⟨?_, ?_, ?_⟩
  · have eb : (fun i => c i * m i) =ᶠ[l] d := hc.mono fun _ h => mul_inv_cancel_left₀ h _
    refine (((AEst.const hs (isBigO_refl c l)).smul he'.snd).mono eb.isBigO).congr ?_
    filter_upwards [eq] with z e
    rw [e.1, chart, e.2, add_sub_cancel_left, Prod.snd_sub, show (launch z.1 z.2).2 = 0 from rfl,
      sub_zero]
  · have eb : (fun i => b i * m i / s i) =ᶠ[l] (fun i => b i * d i / r i) := by
      filter_upwards [hs] with i h
      dsimp [m, c]
      rw [inv_div, mul_comm (_ / _), ← mul_assoc, ← mul_div_assoc, div_right_comm,
        mul_div_cancel_right₀ _ h.ne']
    refine ((hk.comp_sub (b := launch) hl he' hm).mono eb.isBigO).congr ?_
    filter_upwards [eq] with z e
    rw [e.1]
    simp only [Function.comp_apply, launch, chart_zero, c]
  · filter_upwards [eq, hit] with z e h
    exact e.1.symm ▸ inside ((X _).flow_mem h)

end Inverse

variable {d : ℕ}

/-- Adjoint of the reduced block of the derivative. -/
private def back (d : ℕ) :
    (Loc d →L[ℝ] PC d) →L[ℝ] PC d →L[ℝ] PC d :=
  (spAdjL (std d) (std d)).comp
    ((compL ℝ (PC d) (Loc d) (PC d)).flip (inr ℝ Param _))

private def tangent (A : Loc d →L[ℝ] PC d) (v : Loc d) : Loc d :=
  (v.1, back d A (v.2 - A (v.1, 0)))

private theorem back_eq {g : Prim d} {a : Arr d} {x : Loc d} (ha : a.Reg g g x) :
    back d (fderiv ℝ a.f x) = (fderiv ℝ (a.red x.1) x.2).inverse := by
  have h := (preserves_smul_iff ha.source.1.ne').mp ha.symp
  have hs : IsSymp (std d) := (isSymp_canon _).pull (pcIso d).bijective
  rw [← h.spAdj_eq hs ha.invertible_red]
  have he : fderiv ℝ (a.red x.1) x.2 = (fderiv ℝ a.f x).comp (inr ..) :=
    ContinuousLinearMap.ext ha.fderiv_red
  rw [he]
  rfl

private theorem tangent_eq {g : Prim d} {a : Arr d} {x : Loc d} (ha : a.Reg g g x)
    (v : Loc d) :
    fderiv ℝ a.eval x (tangent (fderiv ℝ a.f x) v) = v := by
  let A := fderiv ℝ a.f x
  let z := back d A (v.2 - A (v.1, 0))
  have hz : fderiv ℝ (a.red x.1) x.2 z = v.2 - A (v.1, 0) := by
    unfold z A
    rw [back_eq ha, ha.invertible_red.self_apply_inverse]
  rw [ha.fderiv_red] at hz
  rw [ha.fderiv_eval]
  refine Prod.ext rfl ?_
  change A (v.1, z) = v.2
  change A (0, z) = _ at hz
  rw [show ((v.1, z) : Loc d) = (v.1, 0) + (0, z) from Prod.ext (add_zero _).symm
    (zero_add _).symm, map_add, hz, add_sub_cancel]

variable {b : ι → ℝ} {g : ι → Prim d} {a : ι → Arr d}

private theorem tangent_est
    (hb : r =O[l] b)
    (hr : ∀ᶠ i in l, 0 < r i)
    {A : ι → E → Loc d →L[ℝ] PC d} {v : ι → E → Loc d}
    (hA : AEst l y s A (fun i => b i / r i))
    (hu : AEst l y s v w) :
    AEst l y s (fun i z => tangent (A i z) (v i z))
      (fun i => (b i / r i) ^ 2 * w i) := by
  have aux (u : ι → ℝ) : u =O[l] (fun i => b i / r i * u i) := by
    have hbg : (fun _ => (1 : ℝ)) =O[l] (fun i => b i / r i) :=
      (hb.mul (isBigO_refl (fun i => (r i)⁻¹) l)).congr'
        (hr.mono fun _ h => mul_inv_cancel₀ h.ne')
        (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)
    exact (hbg.mul (isBigO_refl u _)).congr' (Eventually.of_forall fun _ => one_mul _) .rfl
  have hz := (hu.snd.mono (aux w)).sub (hA.clm_apply (hu.fst.prodMk (AEst.zero hu.pos)))
  have ht := (hA.clm (back d)).clm_apply hz
  have hp := ((hu.fst.mono (aux _)).mono (aux _)).prodMk ht
  exact hp.mono (EventuallyEq.isBigO (Eventually.of_forall fun _ => by simp only [sq, mul_assoc]))

/-- Pull a defect of size w through a nominal arrow with controlled readout
(bound b in a moving chart). The cost on locations is a factor (b/r)²; yaw and K
cost an additional b/r. Everything is an analytic estimate with full
parameters; one need not restrict the defect to a fixed reduced fiber.

Here the input scale is s. Control of the forward readout is required in
the joint inputs and shifts on scale r; the moving center need not itself
move on such a small scale. -/
public theorem inverse_step_chart [CompleteSpace E]
    (hrb : r =O[l] b)
    (hr : ∀ᶠ i in l, 0 < r i)
    (hs : (fun i => (b i / r i) ^ 2 * w i) =o[l] r)
    {x t : ι → E → Loc d}
    (hp : ∀ᶠ z in near l (fun i => (y i, (0 : Loc d))) s,
      (a z.1).Reg (g z.1) (g z.1) (x z.1 z.2.1 + (r z.1 / s z.1) • z.2.2))
    (he : AMov l (fun i => (y i, (0 : Loc d))) s
      (fun i z => readout (g i) (a i) (x i z.1 + (r i / s i) • z.2)) b)
    (hd : AEst l y s (fun i u => t i u - (a i).eval (x i u)) w) :
    let x' := fun i u => (a i)⁻¹.eval (t i u)
    let u := fun i => (b i / r i) ^ 2 * w i
    let v := fun i => b i * u i / r i
    AEst l y s (fun i z => x' i z - x i z) u ∧
    AEst l y s (fun i z => (a i)⁻¹.K (t i z) + (a i).K (x i z)) v ∧
    AEst l y s (fun i z => (a i)⁻¹.yaw (g i) (t i z) + (a i).yaw (g i) (x i z)) v ∧
    ∀ᶠ z in near l y s, (a z.1).Reg (g z.1) (g z.1) (x' z.1 z.2) := by
  have hA := d_est (x := x) (f := fun i => (a i).f) hr he.fst
    (hp.mono fun _ h => h.analytic_f.differentiableAt)
  have hv := tangent_est hrb hr hA (hd.comp_mov (f := fun _ => Prod.fst) (AMov.id hd.pos).fst)
  obtain ⟨hx', hk, hp'⟩ := step (f := fun i => (a i).eval) (g := fun i => (a i)⁻¹.eval)
    (p := fun i => (a i).Reg (g i) (g i)) (x := x) (k := fun i => readout (g i) (a i)) (a := t)
    (fun i => (a i).eval_inv_eval) hr hs hp he hv
    (fun _ _ hp => ⟨hp.analytic_eval.differentiableAt, tangent_eq hp _⟩)
  intro x' u v
  have hr := hk.neg.snd
  have aux (a b : ℝ) : -a + b = -(a - b) := by rw [neg_sub', sub_neg_eq_add]
  refine ⟨hx', hr.fst.congr ?_, hr.snd.congr ?_, hp'⟩
  · refine Eventually.of_forall fun z => ?_
    rw [Arr.K_inv]; exact aux _ _
  · filter_upwards [hp'] with z hz
    have hy := hz.yaw_inv
    rw [Arr.eval_eval_inv] at hy
    rw [hy]
    exact aux _ _

/-- Special case of `inverse_step_chart`: a single scale r of control,
and inputs moving at that scale. -/
public theorem inverse_step [CompleteSpace E]
    (hrb : r =O[l] b)
    (hs : (fun i => (b i / r i) ^ 2 * w i) =o[l] r)
    {x t : ι → E → Loc d}
    (hp : ∀ᶠ z in near l (fun i => x i (y i)) r,
      (a z.1).Reg (g z.1) (g z.1) z.2)
    (he : AMov l (fun i => x i (y i)) r (fun i => readout (g i) (a i)) b)
    (hx : AMov l y s x r)
    (hd : AEst l y s (fun i u => t i u - (a i).eval (x i u)) w) :
    let x' := fun i u => (a i)⁻¹.eval (t i u)
    let u := fun i => (b i / r i) ^ 2 * w i
    let v := fun i => b i * u i / r i
    AEst l y s (fun i z => x' i z - x i z) u ∧
    AEst l y s (fun i z => (a i)⁻¹.K (t i z) + (a i).K (x i z)) v ∧
    AEst l y s (fun i z => (a i)⁻¹.yaw (g i) (t i z) + (a i).yaw (g i) (x i z)) v ∧
    ∀ᶠ z in near l y s, (a z.1).Reg (g z.1) (g z.1) (x' z.1 z.2) := by
  let o := fun i => (y i, (0 : Loc d))
  let q := fun i => chart (x i) (r i / s i)
  have ho := AMov.id (x := o) hx.pos
  have hq : AMov l o s q r := by
    have hv : AEst l o s (fun i z => (r i / s i) • z.2) r := by
      have h2 := ho.snd.toEst (isBigO_zero _ _)
      refine ((AEst.const hx.pos (isBigO_refl _ _)).smul h2).mono ?_
      exact EventuallyEq.isBigO (hx.pos.mono fun _ h => div_mul_cancel₀ _ h.ne')
    exact (hx.comp (f := fun _ => Prod.fst) ho.fst).add hv.mov
  have eq : (fun i => x i (y i)) = fun i => q i (o i) := by simp only [q, o, chart_zero]
  rw [eq] at hp he
  exact inverse_step_chart (a := a) (g := g) (x := x) hrb he.pos hs
    (((hq.tendsto he.pos).eventually hp) :) (he.comp hq) hd

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
