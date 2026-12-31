module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Reset
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Y.Split
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus

/-!
# Similarity factor in seat density (§J.2)

This factor is analytic, strictly positive, independent of dither. We
also give the chain-rule calculation showing it is the ratio to density
at the representative, in the regime of the section charts.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter MeasureTheory
open scoped Topology FastNormed FastBox FastVolume FastBoxCLM

attribute [local irreducible] Spinor.mul Spinor.cayley Enc.base

/-! ### Calculus helpers -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma shift {f : E → E} {x y : E}
    (h : ∀ z, f (x + z) - f x = f (y + z) - f y) : fderiv ℝ f x = fderiv ℝ f y := by
  have e := congrArg (fderiv ℝ · 0) (funext h)
  rwa [fderiv_sub_const, fderiv_sub_const, fderiv_comp_add_left, fderiv_comp_add_left,
    add_zero, add_zero] at e

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma jac_of_left {A B : E →L[ℝ] E} (h : B.comp A = ContinuousLinearMap.id ℝ E) :
    0 < jac A := by
  refine (jac_nonneg A).lt_of_ne ?_
  intro he
  have hh := congrArg jac h
  rw [jac_id, jac_comp rfl, ← he, mul_zero] at hh
  exact zero_ne_one hh

lemma jac_of_local_left {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (h : g ∘ f =ᶠ[𝓝 x] id) :
    0 < jac (fderiv ℝ f x) :=
  jac_of_left (by rw [← fderiv_comp x hg hf, h.fderiv_eq, fderiv_id])

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
  [Measure.IsAddHaarMeasure (volume : Measure F)]

lemma intertwine {R : E → E} {f : E → F} {A : F →L[ℝ] F} {x : E}
    (hR : DifferentiableAt ℝ R x) (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f (R x)) (h : f ∘ R =ᶠ[𝓝 x] A ∘ f) :
    jac (fderiv ℝ f (R x)) * jac (fderiv ℝ R x) = jac A * jac (fderiv ℝ f x) := by
  rw [← jac_comp rfl, ← jac_comp' rfl, ← fderiv_comp x hf' hR,
    h.fderiv_eq, fderiv_comp x A.differentiableAt hf, A.fderiv]

end

namespace Gr
variable {p d : ℕ} (hd : d = 2 ∨ d = 3) {g h : Gr d}

/-- Inverse similarity. -/
def undo (g : Gr d) : Gr d := (-g.rot, g.sigma⁻¹, 1)

lemma undo_R (g : Gr d) : g.undo.R = g.Q := by
  rw [R_eq]
  exact congrArg _ (neg_neg _)

include hd

lemma undo_ready (hg : 0 < g.sigma) (ζ : ℝ) : g.undo.Ready (atZeta d ζ) := by
  refine ⟨inv_pos.mpr hg, zero_lt_one, ?_, ?_⟩
  · rw [undo_R, show (atZeta d ζ).Q = 1 from cayleyRot_zero, mul_one]
    exact (cayleyDen_cayleyRot_pos _).ne'
  · rw [Spinor.dot_comm, show (atZeta d ζ).rot = 0 from rfl, Spinor.cayley_zero]
    exact Spinor.re_cayley_pos hd _

lemma undo_mul (g : Gr d) : g.undo.R * g.R = 1 := by
  rw [undo_R]
  exact (g.isRot_Q hd).isOrth.mul_vadj

lemma undo_reset (r : g.Ready h) : g.undo.reset (g.reset h) = h := by
  refine Prod.ext ?_ (Prod.ext ?_ ((reset_zeta _ _).trans (reset_zeta _ _)))
  · change cayleyInv (_ * (g.reset h).Q) = _
    rw [r.reset_Q hd, ← mul_assoc, undo_mul hd, one_mul]
    exact cayleyInv_cayleyRot _
  · change g.sigma⁻¹⁻¹ * (g.sigma⁻¹ * h.sigma) = _
    rw [inv_mul_cancel_left₀ (inv_ne_zero r.pos.ne')]

lemma undo_ang (hg : 0 < g.sigma) (a : Biv d) :
    g.undo.resetAng (g.resetAng a) = a := by
  change g.sigma⁻¹ • wedgeMap _ (g.sigma • wedgeMap _ a) = _
  rw [map_smul, inv_smul_smul₀ hg.ne', ← mul_apply_eq_comp, ← wedgeMap_mul,
    undo_mul hd, wedgeMap_one]
  rfl

variable {x : Biv d × Seat p d}

lemma eventually_ready (r : g.Ready x.2.gr) : ∀ᶠ y in 𝓝 x, g.Ready y.2.gr :=
  (continuousAt_const.prodMk continuousAt_snd.fst.fst).eventually
    ((isOpen_ready hd).mem_nhds r)

omit hd in
lemma diff_full (r : g.Ready x.2.gr) : DifferentiableAt ℝ g.resetFull x := by
  have t := (analyticAt_resetFull (x := (g, x)) r).fun_comp_of_eq
    ((analyticAt_const (v := g)).prod analyticAt_id) rfl
  exact t.differentiableAt

lemma jac_full (hg : 0 < g.sigma) (hx : x.2.gr = g) :
    0 < jac (fderiv ℝ g.resetFull x) := by
  have r : g.Ready x.2.gr := hx.symm ▸ Ready.refl hd hg
  refine jac_of_local_left (g := g.undo.resetFull) (diff_full r) (diff_full ?_) ?_
  · change g.undo.Ready (g.reset x.2.gr)
    rw [hx, reset_self hd hg]
    exact undo_ready hd hg _
  · exact (eventually_ready hd r).mono fun y hy => Prod.ext (undo_ang hd hg _)
      (Prod.ext (Prod.ext (undo_reset hd hy) rfl) rfl)

lemma undo_y (hg : 0 < g.sigma) (y : Y (Fin p) d) :
    g.undo.resetY (g.resetY y) = y := by
  simp only [resetY, ContinuousLinearMap.comp_apply]
  change Y.act _ (Y.scale (g.sigma⁻¹ ^ 2) (g.sigma⁻¹⁻¹)
    (Y.act _ (Y.scale _ _ y))) = _
  have e : g.undo.R.comp g.R = 1 := undo_mul hd g
  rw [← Y.act_scale g.R, Y.act_act, e, Y.act_one, Y.scale_scale,
    ← mul_pow, inv_mul_cancel₀ hg.ne', one_pow,
    inv_mul_cancel₀ (inv_ne_zero hg.ne'), Y.scale_same, one_smul]

lemma undo_spin (hg : 0 < g.sigma) (v : Spinor d) :
    g.undo.resetSpinor (g.resetSpinor v) = v := by
  simp only [resetSpinor, smul_apply]
  change Real.sqrt (g.sigma⁻¹) • Spinor.mul (Spinor.cayley (-g.undo.rot))
    (Real.sqrt g.sigma • Spinor.mul (Spinor.cayley g.undo.rot) v) = _
  rw [Real.sqrt_inv, map_smul, inv_smul_smul₀ (Real.sqrt_pos_of_pos hg).ne']
  exact unlift hd g.undo v

lemma jac_base (hg : 0 < g.sigma) (p : ℕ) :
    0 < jac (g.resetBase (p := p)) :=
  jac_of_left (B := g.undo.resetBase)
    (ContinuousLinearMap.ext fun _ => Prod.ext (undo_y hd hg _) (undo_spin hd hg _))

public lemma weight_pos (hg : 0 < g.sigma) (p : ℕ) : 0 < g.weight p :=
  div_pos (jac_full hd hg rfl) (mul_pos (pow_pos hg _) (jac_base hd hg p))

/-! ### Analyticity -/

omit hd

lemma analyticCLM {X E : Type} [FastBox X] [FastBox E]
    {A : X → E →L[ℝ] E} {x : X}
    (h : ContDiffAt ℝ ⊤ (fun p : X × E => A p.1 p.2) (x, 0)) :
    AnalyticAt ℝ A x := by
  simpa only [ContinuousLinearMap.fderiv] using
    (h.fderiv (f := fun x => A x) (g := fun _ => 0) contDiffAt_const le_top).analyticAt

lemma aSig (g : Gr d) : AnalyticAt ℝ sigma g := AnalyticAt.ngFst analyticAt_snd

include hd

public lemma analyticAt_resetSpinor (hg : 0 < g.sigma) :
    AnalyticAt ℝ resetSpinor g := by
  have h : AnalyticAt ℝ (fun h => Spinor.cayley (-h.rot)) g :=
    (Spinor.analyticAt_cayley hd _).fun_comp analyticAt_fst.fun_neg
  have t := (AnalyticAt.ngSqrt (aSig g) hg.ne').fun_smul (AnalyticAt.ngClm h Spinor.mul)
  exact t

lemma analytic_base (hg : 0 < g.sigma) (p : ℕ) :
    AnalyticAt ℝ (resetBase (p := p)) g := by
  refine analyticCLM ?_
  have h : ContDiffAt ℝ ⊤ Prod.fst (g, (0 : Desk p d)) := contDiffAt_fst
  have b := h.snd.fst
  have y := Y.cd_act ((analyticAt_R g).contDiffAt.comp _ h) (Y.cd_scale
    (b.pow 2) (b.inv hg.ne') contDiffAt_snd.fst)
  have w := ((analyticAt_resetSpinor hd hg).contDiffAt.comp _ h).clm_apply contDiffAt_snd.snd
  exact y.prodMk w

lemma analytic_full (hg : 0 < g.sigma) (p : ℕ) :
    AnalyticAt ℝ (fun h => fderiv ℝ h.resetFull (0, Seat.center p h)) g := by
  let c (h : Gr d) := ((0 : Biv d), Seat.center p h)
  have a : AnalyticAt ℝ (Function.uncurry resetFull) (g, c g) :=
    analyticAt_resetFull (Ready.refl hd hg)
  have b : AnalyticAt ℝ c g :=
    analyticAt_const.prod ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
  have t := ((a.contDiffAt (n := ⊤)).fderiv
    (b.contDiffAt (n := ⊤)) le_top).analyticAt
  exact t

public lemma analyticAt_weight (hg : 0 < g.sigma) (p : ℕ) :
    AnalyticAt ℝ (weight p) g := by
  have a := (analyticAt_jac (jac_full hd hg (x := (0, Seat.center p g)) rfl)).fun_comp_of_eq
    (analytic_full hd hg p) rfl
  have b := (analyticAt_jac (jac_base hd hg p)).fun_comp_of_eq (analytic_base hd hg p) rfl
  have t := a.fun_div (((aSig g).fun_pow d).fun_mul b)
    (mul_pos (pow_pos hg _) (jac_base hd hg p)).ne'
  exact t

/-! ### Simplifications -/

omit hd

lemma incr_same {E : Type*} [AddCommGroup E] (x y z : E) :
    x + z - x = y + z - y := by rw [add_sub_cancel_left, add_sub_cancel_left]

lemma map_incr {E : Type*} [AddCommGroup E] {F} [FunLike F E E]
    [AddMonoidHomClass F E E] (f : F) (x y z : E) :
    f (x + z) - f x = f (y + z) - f y := by
  rw [map_add, map_add]
  exact incr_same ..

lemma incr_rot (g : Gr d) {x y : Gr d} (hr : x.rot = y.rot)
    (z : Gr d) :
    g.reset (x + z) - g.reset x = g.reset (y + z) - g.reset y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg (fun r => cayleyInv (g.R * cayleyRot (r + z.rot)) -
      cayleyInv (g.R * cayleyRot r)) hr
  · change _ * (x.sigma + z.sigma) - _ = _ * (y.sigma + z.sigma) - _
    rw [mul_add, mul_add]
    exact incr_same ..
  · change 1 * (x.zeta + z.zeta) - _ = 1 * (y.zeta + z.zeta) - _
    rw [mul_add, mul_add]
    exact incr_same ..

lemma jac_rot (g : Gr d) {x y : Biv d × Seat p d} (hr : x.2.gr.rot = y.2.gr.rot) :
    jac (fderiv ℝ g.resetFull x) = jac (fderiv ℝ g.resetFull y) :=
  congrArg jac (shift fun z =>
    Prod.ext (map_incr g.resetAng x.1 y.1 z.1) (Prod.ext
      (Prod.ext (incr_rot g hr z.2.gr) (incr_same x.2.xi y.2.xi z.2.xi))
      (incr_same x.2.beta y.2.beta z.2.beta)))

/-- Weight is independent of ζ. -/
public lemma weight_angle (hr : g.rot = h.rot) (hs : g.sigma = h.sigma) (p : ℕ) :
    g.weight p = h.weight p := by
  rw [weight, jac_rot g (y := (0, Seat.center p h)) hr]
  rcases g with ⟨r, s, z⟩
  rcases h with ⟨r', s', z'⟩
  change r = r' at hr
  change s = s' at hs
  subst r' s'
  rfl

end Gr

namespace Enc

lemma ratio {j j' jr jb S σ : ℝ} (d : ℕ) (hr : 0 < jr) (h : j' * jr = jb * j) :
    j * S ^ d / (jr / (σ ^ d * jb)) = j' * (σ * S) ^ d := by
  rw [mul_pow, div_div_eq_mul_div]
  apply (div_eq_iff hr.ne').2
  rw [mul_right_comm j', h]
  ac_rfl

open Three (Dim)

variable {D : Dim} (r : Enc D) (e : ℝ) (a : Biv D.d) (c : Seat D.p D.d)

/-- The representative formula, given action-unit covariance. -/
public lemma rho_rep (hg : 0 < c.gr.sigma)
    (hf : DifferentiableAt ℝ (Function.uncurry r.base) (a, c))
    (hf' : DifferentiableAt ℝ (Function.uncurry r.base) (c.gr.resetAng a, c.rep))
    (hs : r.S (c.gr.resetEnergy e) (c.gr.resetBase (r.base a c)) =
      c.gr.sigma * r.S e (r.base a c)) :
    r.rho e a c / c.gr.weight D.p = r.rho (c.gr.resetEnergy e) (c.gr.resetAng a) c.rep := by
  rw [← Gr.resetSeat_rep D.hd _ hg] at hf' ⊢
  have ready := Gr.Ready.refl D.hd hg
  rw [rho, Gr.weight, Gr.jac_rot _ (x := (0, Seat.center D.p c.gr)) (y := (a, c)) rfl,
    rho, r.reset_base (c := c) ready, hs]
  refine ratio _ (Gr.jac_full D.hd hg rfl) ?_
  have t := intertwine (x := (a, c)) (R := c.gr.resetFull) (A := c.gr.resetBase)
    (Gr.diff_full ready) hf hf'
    ((Gr.eventually_ready D.hd ready).mono fun _ hy => r.reset_base hy _)
  exact t

end Enc

end OAI.MathematicalPhysics.NewtonianGravity.One
