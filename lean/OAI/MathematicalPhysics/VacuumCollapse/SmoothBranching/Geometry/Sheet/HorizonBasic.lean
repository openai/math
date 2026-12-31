module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sheet calculus

Assuming the ray flow API. `Raw` collects all but conormality from `Valid`: in persistence
we first obtain a raw sheet, then rates, then conormality. Most calculus works already
for raw sheets; use `hv.raw` from `hv : h.Valid g`.

Includes step and derivative cocycles, submultiplicativity and continuity of the
basic scores, periodic bounds, and behavior under shifts.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open Bichar
open Filter Set
open scoped ContDiff Topology FastInstances

/-- Interface with ray flow theory (subset used in Basic and subsequent window calculus). -/
class RayAPI : Prop where
  local_lives {g : Met} {s t : ℝ} {e : Phase} : Lives g s e t →
    ∀ᶠ v in 𝓝 (s,e,t), Lives g v.1 v.2.1 v.2.2
  end_ne {g : Met} {s t : ℝ} {e : Phase} : Lives g s e t → (ray g s e t).2 ≠ 0
  self {g : Met} {s : ℝ} {e : Phase} : Lives g s e s → rad e.2 = 1 →
    pRay g s e s = e ∧ mult g s e s = 1
  comp {g : Met} {s u t : ℝ} {e : Phase} :
    Lives g s e u → Lives g s e t →
    pRay g u (pRay g s e u) t = pRay g s e t ∧
    mult g s e t = mult g s e u * mult g u (pRay g s e u) t
  cd {g : Met} {s t : ℝ} {e : Phase} : Lives g s e t →
    ContDiffAt ℝ 1 (inputs (pRay g)) (s,e,t) ∧ ContinuousAt (inputs (mult g)) (s,e,t)
  translation {g : Met} {s t a : ℝ} {e : Phase} :
    Lives g (s+a) e (t+a) →
    Lives (Bichar.shift a g) s e t ∧
    pRay (Bichar.shift a g) s e t = pRay g (s+a) e (t+a) ∧
    mult (Bichar.shift a g) s e t = mult g (s+a) e (t+a)
  base_pc {g : Met} {s t : ℝ} {e : Phase} {c : Corr} :
    Lives g s e t → c.Fiber (tx s e.1) →
    (pcRay g c s (normed (c.dress s e)) t).1 = (pRay g s e t).1

structure Raw (h : Sheet) (g : Met) : Prop where
  canonical : h.Canonical
  pos (s x) : 0 < h.r s x
  unit (s x) : rad (h.p s x) = 1
  facing_ne (s x) : h.facing s x ≠ 0
  reg : h.Reg 2
  lives (s x t) : Lives g s (h.phase s x) t
  invariant (s x t) : pRay g s (h.phase s x) t = h.phase t (h.step g s x t)

variable {g : Met} {h : Sheet}

lemma Valid.raw (hv : h.Valid g) : h.Raw g :=
  ⟨hv.canonical, hv.pos, hv.unit, hv.facing_ne, hv.reg, hv.lives, hv.invariant⟩

lemma Canonical.step (hc : h.Canonical) (g : Met) (s : ℝ) (x : V 3) (t : ℝ) :
    h.step g s (angle x) t = h.step g s x t := by
  simp only [Sheet.step, hc.phase]

namespace Raw
variable (hv : h.Raw g)
include hv

lemma angle_phase (s : ℝ) (x : V 3) : angle (h.phase s x).1 = angle x := by
  rw [phase_fst, angle_smul (hv.pos ..), angle_angle]

lemma state_phase (s : ℝ) (x : V 3) : toState (h.phase s x) = h.state (s, x) :=
  toState_toPhase x (hv.pos s x).le

lemma phase_ne (s : ℝ) (x : V 3) : (h.phase s x).1 ≠ 0 :=
  rad_pos_iff.mp (by
    rw [phase_fst, rad_smul, abs_of_pos (hv.pos ..), rad_angle, mul_one]
    exact hv.pos ..)

lemma defect_phase (s : ℝ) (x : V 3) : h.defect s (h.phase s x) = 0 := by
  rw [defect, hv.angle_phase, hv.state_phase, hv.canonical, sub_self]

lemma reg_one : h.Reg 1 := hv.reg.of_le (by decide)

variable [RayAPI]

lemma step_self (s : ℝ) (x : V 3) : h.step g s x s = angle x := by
  unfold step
  rw [(RayAPI.self (hv.lives s x s) (hv.unit ..)).1, hv.angle_phase]

lemma step_comp (s : ℝ) (x : V 3) (u t : ℝ) :
    h.step g u (h.step g s x u) t = h.step g s x t := by
  have hc := (RayAPI.comp (hv.lives s x u) (hv.lives s x t)).1
  rw [hv.invariant s x u] at hc
  exact congrArg (fun e => angle e.1) hc

lemma step_inv (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    h.step g t (h.step g s x t) s = x := by rw [hv.step_comp, hv.step_self, angle_eq hx]

lemma step_bijOn (s t : ℝ) : BijOn (fun x => h.step g s x t)
    {x | rad x = 1} {x | rad x = 1} := by
  refine ⟨fun _ _ => h.rad_step .., ?_, ?_⟩
  · intro x hx y hy he
    change h.step g s x t = h.step g s y t at he
    rw [← hv.step_inv s hx t, he, hv.step_inv s hy]
  · exact fun x hx => ⟨_, h.rad_step .., hv.step_inv t hx s⟩

lemma m_self (s : ℝ) (x : V 3) : h.m g s x s = 1 :=
  (RayAPI.self (hv.lives s x s) (hv.unit ..)).2

lemma m_pos (s : ℝ) (x : V 3) (t : ℝ) : 0 < h.m g s x t :=
  div_pos (by rw [phase_snd, hv.unit]; exact zero_lt_one)
    (rad_pos_iff.mpr (RayAPI.end_ne (hv.lives s x t)))

lemma m_comp (s : ℝ) (x : V 3) (u t : ℝ) :
    h.m g s x t = h.m g s x u * h.m g u (h.step g s x u) t := by
  have hc := (RayAPI.comp (hv.lives s x u) (hv.lives s x t)).2
  rw [hv.invariant s x u] at hc
  exact hc

lemma factor_m : h.Factor g (h.m g) where
  nonneg s x t _ := (hv.m_pos s x t).le
  submul s x t _ u := (hv.m_comp s x u t).le

end Raw

abbrev StepArg := ℝ × V 3 × ℝ

def tri {E : Sort*} (f : ℝ → V 3 → ℝ → E) (v : StepArg) := f v.1 v.2.1 v.2.2

namespace Raw
variable (hv : h.Raw g)
include hv

lemma cd_phase_input (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContDiffAt ℝ 1 (fun v : StepArg => (v.1, h.phase v.1 v.2.1, v.2.2)) (s,x,t) := by
  have hc := (hv.reg_one.phase s hx).comp (s,x,t)
    (f := fun v : StepArg => (v.1, v.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact contDiffAt_fst.prodMk (hc.prodMk contDiffAt_snd.snd)

variable [RayAPI]

lemma continuousAt_m (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContinuousAt (tri (h.m g)) (s,x,t) :=
  ContinuousAt.comp (g := inputs (mult g)) (f := fun v : StepArg => (v.1, h.phase v.1 v.2.1, v.2.2))
    (RayAPI.cd (hv.lives s x t)).2 (hv.cd_phase_input s hx t).continuousAt

lemma cd_step (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContDiffAt ℝ 1 (tri (h.step g)) (s,x,t) := by
  have hc := ((RayAPI.cd (hv.lives s x t)).1.comp (s,x,t)
    (f := fun v : StepArg => (v.1, h.phase v.1 v.2.1, v.2.2))
    (hv.cd_phase_input s hx t)).fst
  apply ContDiffAt.comp _ (g := angle) _ hc
  apply contDiffAt_angle
  change (pRay g s _ t).1 ≠ 0
  rw [hv.invariant]
  exact hv.phase_ne _ _

lemma diff_step (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    DifferentiableAt ℝ (fun y => h.step g s y t) x :=
  ((hv.cd_step s hx t).differentiableAt one_ne_zero).comp x
    (f := fun y => (s,y,t))
    ((differentiableAt_const s).prodMk (differentiableAt_id.prodMk (differentiableAt_const t)))

lemma continuousAt_jac (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContinuousAt (tri (h.jac g)) (s,x,t) := by
  let f := fun v : StepArg => fun y => h.step g v.1 y v.2.2
  have hf : ContDiffAt ℝ 1 (Function.uncurry f) ((s,x,t),x) :=
    (hv.cd_step s hx t).comp ((s,x,t),x)
      (f := fun w : StepArg × V 3 => (w.1.1, w.2, w.1.2.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd))
  exact (ContDiffAt.fderiv (f := f) (g := fun v => v.2.1) (x₀ := (s,x,t)) (m := 0)
    hf contDiffAt_snd.fst (zero_add _).le).continuousAt

lemma continuousAt_b (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContinuousAt (tri (h.b g)) (s,x,t) :=
  (hv.continuousAt_jac s hx t).norm

lemma continuousAt_a (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContinuousAt (tri (h.a g)) (s,x,t) :=
  ContinuousAt.comp (x := (s,x,t)) (g := tri (h.b g))
    (f := fun v : StepArg => (v.2.2, tri (h.step g) v, v.1))
    (hv.continuousAt_b t (h.rad_step ..) s)
    (continuousAt_snd.snd.prodMk ((hv.cd_step s hx t).continuousAt.prodMk continuousAt_fst))

lemma jac_self (s : ℝ) (x : V 3) :
    h.jac g s x s = fderiv ℝ angle x := by
  unfold jac
  rw [show (fun y => h.step g s y s) = angle from funext (hv.step_self s)]

lemma jac_comp (s : ℝ) {x : V 3} (hx : rad x = 1) (u t : ℝ) :
    h.jac g s x t = (h.jac g u (h.step g s x u) t).comp (h.jac g s x u) := by
  let f := fun y => h.step g s y u
  let k := fun y => h.step g u y t
  unfold jac
  rw [show (fun y => h.step g s y t) = k ∘ f from funext fun y => (hv.step_comp ..).symm]
  exact fderiv_comp x (f := f) (g := k) (hv.diff_step u (h.rad_step ..) t)
    (hv.diff_step s hx u)

lemma factor_b : h.Factor g (h.b g) where
  nonneg s x t _ := h.b_nonneg ..
  submul s x t hx u := by
    unfold b
    rw [hv.jac_comp s hx u t, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le ..

lemma factor_a : h.Factor g (h.a g) where
  nonneg s x t _ := h.a_nonneg ..
  submul s x t _ u := by
    unfold a
    rw [mul_comm, hv.step_comp]
    simpa only [hv.step_comp] using hv.factor_b.submul t (h.step g s x t) s (h.rad_step ..) u

end Raw

lemma tangent_exists (x : V 3) : ∃ v : V 3, v ≠ 0 ∧ x ⬝ᵥ v = 0 := by
  let f : V 3 →ₗ[ℝ] ℝ :=
    { toFun := fun v => x ⬝ᵥ v
      map_add' := dotProduct_add x
      map_smul' := fun _ _ => dotProduct_smul .. }
  have hn : ¬ Function.Injective f := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_self, Fintype.card_fin] at h
    contradiction
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u, v, he, hn⟩ := hn
  refine ⟨u-v, sub_ne_zero.mpr hn, ?_⟩
  change f _ = 0
  rw [map_sub, he, sub_self]

lemma one_le_angle {x : V 3} (hx : rad x = 1) : 1 ≤ ‖fderiv ℝ angle x‖ := by
  obtain ⟨v, hn, hv⟩ := tangent_exists x
  have hx0 : x ≠ 0 := rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  simpa [fderiv_angle hx0, angle_eq hx, hx, hv] using (fderiv ℝ angle x).le_opNorm v

namespace Raw
variable [RayAPI] (hv : h.Raw g)
include hv

lemma one_le_self (s : ℝ) {x : V 3} (hx : rad x = 1) : 1 ≤ h.b g s x s := by
  rw [b, hv.jac_self]
  exact one_le_angle hx

lemma one_le_ba (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    1 ≤ h.b g s x t * h.a g s x t :=
  (hv.one_le_self s hx).trans (hv.factor_b.submul _ _ _ hx t)

lemma b_pos (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) : 0 < h.b g s x t :=
  pos_of_mul_pos_left (zero_lt_one.trans_le (hv.one_le_ba s hx t)) (h.a_nonneg ..)

lemma a_pos (s : ℝ) (x : V 3) (t : ℝ) : 0 < h.a g s x t :=
  hv.b_pos t (h.rad_step ..) s

lemma orbit_step (s : ℝ) (x : V 3) : h.Orbit g (h.step g s x) where
  rad _ := h.rad_step ..
  step _ _ := hv.step_comp ..

lemma factor_wRatio {q : ℝ → V 3} (hq : h.Orbit g q) :
    h.Factor g (h.wRatio g q) where
  nonneg _ _ _ _ := div_nonneg dist_nonneg dist_nonneg
  submul s x t hx u := by
    simp only [wRatio, hv.step_comp]
    by_cases he : x = q s
    · subst x
      simp only [dist_self, zero_div, zero_mul, le_refl]
    have hn : h.step g s x u ≠ q u := by
      intro h
      apply he
      rw [← hv.step_inv s hx u, h, hq.step]
    rw [div_mul_div_cancel₀ (dist_ne_zero.mpr hn)]

end Raw

/-! ## Normal cocycle -/

section
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiating a map zero on a graph. -/
lemma derivative_of_graph {G : X → Y} {F : X × Y → Z} {x : X}
    (hg : DifferentiableAt ℝ G x) (hf : DifferentiableAt ℝ F (x, G x))
    (he : ∀ᶠ y in 𝓝 x, F (y,G y) = 0) (u : X) (v : Y) :
    fderiv ℝ F (x, G x) (u,v) =
      fderiv ℝ (fun y => F (x,y)) (G x) (v - fderiv ℝ G x u) := by
  have hz := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hg.hasFDerivAt)
  have hz' : fderiv ℝ F (x, G x) (u, fderiv ℝ G x u) = 0 := by
    have hz0 := hz.unique ((hasFDerivAt_const (0 : Z) x).congr_of_eventuallyEq he)
    exact DFunLike.congr_fun hz0 u
  have hv := hf.hasFDerivAt.comp (G x)
    ((hasFDerivAt_const x (G x)).prodMk (hasFDerivAt_id _))
  have he' : fderiv ℝ F (x,G x) (0, v - fderiv ℝ G x u) =
      fderiv ℝ (fun y => F (x,y)) (G x) (v - fderiv ℝ G x u) :=
    DFunLike.congr_fun hv.fderiv.symm _
  rw [← he', ← sub_zero (fderiv ℝ F _ (u,v)), ← hz', ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self]

lemma chain_of_graph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : X → Y} {F : X × Y → Z} {x : X}
    (hg : DifferentiableAt ℝ G x) (hf : DifferentiableAt ℝ F (x, G x))
    (he : ∀ᶠ y in 𝓝 x, F (y,G y) = 0)
    {w : W} {u : W → X} {v : W → Y}
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w)
    (hu' : u w = x) (hv' : v w = G x) :
    fderiv ℝ (fun t => F (u t, v t)) w =
      (fderiv ℝ (fun y => F (x,y)) (G x)).comp
        (fderiv ℝ (fun t => v t - G (u t)) w) := by
  subst x
  have hh : HasFDerivAt F (fderiv ℝ F (u w, G (u w))) (u w,v w) := by
    rw [hv']
    exact hf.hasFDerivAt
  change fderiv ℝ (F ∘ fun t => (u t,v t)) w = ContinuousLinearMap.comp _ (fderiv ℝ (v - G ∘ u) w)
  rw [(hh.comp w (hu.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv,
    (hv.hasFDerivAt.sub (hg.hasFDerivAt.comp w hu.hasFDerivAt)).fderiv]
  apply ContinuousLinearMap.ext
  intro dw
  exact derivative_of_graph hg hf he (fderiv ℝ u w dw) (fderiv ℝ v w dw)
end

variable {k : ℕ∞ω}

lemma cd_toPhase {x : V 3} (hx : rad x = 1) (z : ℝ × V 3) :
    ContDiffAt ℝ k (Function.uncurry toPhase) (x,z) := by
  have hx0 : x ≠ 0 := rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)
  have ha : ContDiffAt ℝ k (fun v => angle v.1) (x,z) :=
    (contDiffAt_angle hx0).comp (x,z) (g := angle) (f := Prod.fst) contDiffAt_fst
  exact (contDiffAt_snd.fst.smul ha).prodMk contDiffAt_snd.snd

lemma cd_toState {e : Phase} (he : e.1 ≠ 0) : ContDiffAt ℝ k toState e :=
  ((contDiffAt_rad he).comp e contDiffAt_fst).prodMk contDiffAt_snd

lemma recoverPhase (e : Phase) : toPhase (angle e.1) (toState e) = e := by
  simp only [toPhase, toState, angle_angle, rad_smul_angle, Prod.mk.eta]

lemma Reg.cd_defect (hr : h.Reg k) (s : ℝ) {e : Phase} (he : e.1 ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry h.defect) (s,e) := by
  have ha : ContDiffAt ℝ k (fun v => angle v.2.1) (s,e) :=
    (contDiffAt_angle he).comp (s,e) (g := angle) (f := fun v : ℝ × Phase => v.2.1) contDiffAt_snd.fst
  have hu := (hr s (rad_angle e.1)).comp (s,e) (contDiffAt_fst.prodMk ha)
  exact ((cd_toState he).comp (s,e) contDiffAt_snd).sub hu

/-- Output defect at (x,z); zero on the graph. -/
def trail (h : Sheet) (g : Met) (s : ℝ) (x : V 3) (t : ℝ) (z : ℝ × V 3) : ℝ × V 3 :=
  h.defect t (pRay g s (toPhase x z) t)

namespace Raw
variable (hv : h.Raw g)
include hv

lemma trail_state (s : ℝ) (x : V 3) (t : ℝ) : h.trail g s x t (h.state (s,x)) = 0 := by
  change h.defect t (pRay g s (h.phase s x) t) = 0
  rw [hv.invariant, hv.defect_phase]

variable [RayAPI]

lemma cd_trail (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (tri (h.trail g))) ((s,x,t),h.state (s,x)) := by
  let z := ((s,x,t),h.state (s,x))
  have hp : ContDiffAt ℝ 1 (fun w => toPhase w.1.2.1 w.2) z :=
    (cd_toPhase hx _).comp z (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)
  have hc := (RayAPI.cd (hv.lives s x t)).1.comp z
    (contDiffAt_fst.fst.prodMk (hp.prodMk contDiffAt_fst.snd.snd))
  have he : (pRay g s (h.phase s x) t).1 ≠ 0 := by
    rw [hv.invariant]
    exact hv.phase_ne _ _
  exact (hv.reg_one.cd_defect t he).comp z (contDiffAt_fst.snd.snd.prodMk hc)

lemma continuousAt_normal (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContinuousAt (tri (h.normal g)) (s,x,t) := by
  have hi := (hv.reg_one s hx).comp (s,x,t) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (ContDiffAt.fderiv (f := tri (h.trail g)) (g := fun v => h.state (v.1,v.2.1))
    (x₀ := (s,x,t)) (m := 0) (hv.cd_trail s hx t)
    (hi.of_le (by decide)) (zero_add _).le).continuousAt

/-- Normal quotient, for arbitrary variation of initial phase. -/
lemma normal_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ)
    {e : E → Phase} {w : E} (he : DifferentiableAt ℝ e w) (he' : e w = h.phase s x) :
    fderiv ℝ (fun v => h.defect t (pRay g s (e v) t)) w =
      (h.normal g s x t).comp (fderiv ℝ (h.defect s ∘ e) w) := by
  let G := fun y => h.state (s,y)
  let F := fun p : V 3 × (ℝ × V 3) => h.trail g s p.1 t p.2
  have hg : ContDiffAt ℝ 1 G x :=
    (hv.reg_one s hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiffAt ℝ 1 F (x,G x) :=
    (hv.cd_trail s hx t).comp (x,G x)
      (f := fun p => ((s,p.1,t),p.2))
      ((contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_const)).prodMk contDiffAt_snd)
  let u := fun v => angle (e v).1
  let r := fun v => toState (e v)
  have hn : (e w).1 ≠ 0 := by rw [he']; exact hv.phase_ne _ _
  have hu : DifferentiableAt ℝ u w :=
    ((contDiffAt_angle (k := 1) hn).differentiableAt one_ne_zero).comp w (g := angle) he.fst
  have hr : DifferentiableAt ℝ r w :=
    ((cd_toState (k := 1) hn).differentiableAt one_ne_zero).comp w he
  have hu' : u w = x := by dsimp [u]; rw [he', hv.angle_phase, angle_eq hx]
  have hr' : r w = G x := by dsimp [r, G]; rw [he', hv.state_phase]
  have heq : (fun v => h.defect t (pRay g s (e v) t)) = fun v => F (u v,r v) := by
    simp only [F, u, r, trail, recoverPhase]
  rw [heq]
  exact chain_of_graph (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)
    (Eventually.of_forall fun _ => hv.trail_state ..) hu hr hu' hr'

lemma normal_comp (s : ℝ) {x : V 3} (hx : rad x = 1) (u t : ℝ) :
    h.normal g s x t =
      (h.normal g u (h.step g s x u) t).comp (h.normal g s x u) := by
  let z := h.state (s,x)
  let e := fun v => pRay g s (toPhase x v) u
  have hp : ContDiffAt ℝ 1 (toPhase x) z :=
    (cd_toPhase hx z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hi (t : ℝ) : ContDiffAt ℝ 1 (fun v => (s,toPhase x v,t)) z :=
    contDiffAt_const.prodMk (hp.prodMk contDiffAt_const)
  have he : ContDiffAt ℝ 1 e z :=
    (RayAPI.cd (hv.lives s x u)).1.comp z (f := fun v => (s,toPhase x v,u)) (hi u)
  have heq : h.trail g s x t =ᶠ[𝓝 z] fun v => h.defect t (pRay g u (e v) t) := by
    have hl (t : ℝ) : ∀ᶠ v in 𝓝 z, Lives g s (toPhase x v) t :=
      (hi t).continuousAt.eventually (RayAPI.local_lives (hv.lives s x t))
    filter_upwards [hl u, hl t] with v hu ht
    exact congrArg (h.defect t) (RayAPI.comp hu ht).1.symm
  change fderiv ℝ (h.trail g s x t) z = _
  rw [heq.fderiv_eq]
  exact hv.normal_chain u (h.rad_step ..) t (he.differentiableAt one_ne_zero) (hv.invariant ..)

lemma factor_normal : h.Factor g (fun s x t => ‖h.normal g s x t‖) where
  nonneg _ _ _ _ := norm_nonneg _
  submul s x t hx u := by
    rw [hv.normal_comp s hx u t, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le ..

end Raw

/-! ## Shift -/

lemma tx_translate (s : ℝ) (x : V 3) (a : ℝ) :
    tx s x + tx a 0 = tx (s+a) x := by
  change txCLE 3 (s,x) + txCLE 3 (a,0) = _
  rw [← map_add, Prod.mk_add_mk, add_zero]
  rfl

section
variable (h g)

lemma shift_add (a b : ℝ) : h.shift (a+b) = (h.shift a).shift b := by
  apply Sheet.ext
  funext v
  change h.state (v.1+(a+b),v.2) = h.state (v.1+b+a,v.2)
  rw [add_comm a b, add_assoc]

lemma shift_zero : h.shift 0 = h := by
  apply Sheet.ext
  funext ⟨s,x⟩
  change h.state (s+0,x) = _
  rw [add_zero]

lemma shift_state (a s : ℝ) (x : V 3) :
    (h.shift a).state (s,x) = h.state (s+a,x) := rfl

lemma shift_phase (a s : ℝ) (x : V 3) :
    (h.shift a).phase s x = h.phase (s+a) x := rfl

lemma shift_pt (a s : ℝ) (x : V 3) :
    (h.shift a).pt s x + tx a 0 = h.pt (s+a) x :=
  tx_translate ..

lemma shift_cov (a s : ℝ) (x : V 3) :
    (h.shift a).cov (Bichar.shift a g) s x = h.cov g (s+a) x := by
  simp only [cov, Bichar.cov, Bichar.shift, shift_phase, tx_translate]

lemma shift_gap (a : ℝ) :
    (h.shift a).gap = fun v => h.gap (v + tx a 0) := by
  funext v
  obtain ⟨⟨s,x⟩, rfl⟩ := (txCLE 3).surjective v
  change (h.shift a).radGraph.gap (tx s x) = h.radGraph.gap (tx s x + tx a 0)
  rw [tx_translate, RadGraph.gap_tx, RadGraph.gap_tx]
  rfl

end

lemma Canonical.shift (hc : h.Canonical) (a : ℝ) : (h.shift a).Canonical :=
  fun _ _ => hc _ _

lemma Reg.shift (hr : h.Reg k) (a : ℝ) : (h.shift a).Reg k :=
  fun s x hx => (hr (s+a) hx).comp (s,x) (f := fun v => (v.1+a,v.2))
    ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)

section
variable [RayAPI]

namespace Raw
variable (hv : h.Raw g)
include hv

lemma shift_step (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).step (Bichar.shift a g) s x t = h.step g (s+a) x (t+a) :=
  congrArg (fun e : Phase => angle e.1)
    (RayAPI.translation (hv.lives (s+a) x (t+a))).2.1

lemma shift_m (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).m (Bichar.shift a g) s x t = h.m g (s+a) x (t+a) :=
  (RayAPI.translation (hv.lives (s+a) x (t+a))).2.2

lemma shift_jac (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).jac (Bichar.shift a g) s x t = h.jac g (s+a) x (t+a) := by
  simp only [jac, hv.shift_step]

lemma shift_b (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).b (Bichar.shift a g) s x t = h.b g (s+a) x (t+a) :=
  congrArg norm (hv.shift_jac ..)

lemma shift_a (b s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift b).a (Bichar.shift b g) s x t = h.a g (s+b) x (t+b) := by
  simp only [a, hv.shift_step, hv.shift_b]

lemma shift_normal (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).normal (Bichar.shift a g) s x t = h.normal g (s+a) x (t+a) := by
  unfold normal
  rw [shift_state]
  apply EventuallyEq.fderiv_eq
  have hc : ContinuousAt (fun z => (s+a,toPhase x z,t+a)) (h.state (s+a,x)) :=
    continuousAt_const.prodMk (((continuousAt_fst.smul continuousAt_const).prodMk
      continuousAt_snd).prodMk continuousAt_const)
  filter_upwards [hc.eventually (RayAPI.local_lives (hv.lives (s+a) x (t+a)))] with z hz
  rw [(RayAPI.translation hz).2.1]
  rfl

lemma shift (a : ℝ) : (h.shift a).Raw (Bichar.shift a g) where
  canonical := hv.canonical.shift a
  pos _ _ := hv.pos _ _
  unit _ _ := hv.unit _ _
  facing_ne _ _ := hv.facing_ne _ _
  reg := hv.reg.shift _
  lives s x t := (RayAPI.translation (hv.lives (s+a) x (t+a))).1
  invariant s x t := by
    rw [hv.shift_step, shift_phase, shift_phase,
      (RayAPI.translation (hv.lives (s+a) x (t+a))).2.1, hv.invariant]

omit [RayAPI] in
lemma valid (hn : ∀ s x v, h.cov g s x ⬝ᵥ v = h.facing s x * fderiv ℝ h.gap (h.pt s x) v) :
    h.Valid g :=
  { hv with conormal := hn }

end Raw

lemma Valid.shift (hv : h.Valid g) (a : ℝ) : (h.shift a).Valid (Bichar.shift a g) := by
  apply (hv.raw.shift a).valid
  intro s x v
  rw [shift_cov, shift_gap, fderiv_comp_add_right, shift_pt]
  exact hv.conormal ..

end

variable {σ P : ℝ} {q : ℝ → V 3} {j : ℕ}

lemma Decay.shift {f f' : Score} (hd : Decay σ f) (a : ℝ)
    (he : ∀ s x t, f' s x t = f (s+a) x (t+a)) :
    Decay σ f' := by
  intro ε hε
  obtain ⟨T, h⟩ := hd ε hε
  refine ⟨T, fun s x t hx ht => ?_⟩
  rw [he]
  exact h _ _ _ hx (by rwa [add_sub_add_right_eq_sub])

lemma DecayAt.shift {f f' : Score} (hd : DecayAt σ f q) (a : ℝ)
    (he : ∀ s x t, f' s x t = f (s+a) x (t+a)) :
    DecayAt σ f' (fun s => q (s+a)) := by
  intro ε hε
  obtain ⟨T, h⟩ := hd ε hε
  refine ⟨T, fun s t ht => ?_⟩
  rw [he]
  exact h _ _ (by rwa [add_sub_add_right_eq_sub])

section
variable [RayAPI]

lemma Strict.shift (hs : h.Strict g σ j) (hv : h.Raw g) (a : ℝ) :
    (h.shift a).Strict (Bichar.shift a g) σ j := by
  intro i hi
  exact (hs i hi).shift a fun s x t =>
    congrArg₂ (fun b c => b * c^i) (hv.shift_m a s x t) (hv.shift_a a s x t)

lemma Orbit.shift (hq : h.Orbit g q) (hv : h.Raw g) (a : ℝ) :
    (h.shift a).Orbit (Bichar.shift a g) (fun s => q (s+a)) where
  rad _ := hq.rad _
  step _ _ := (hv.shift_step ..).trans (hq.step ..)

lemma Raw.shift_wRatio (hv : h.Raw g) (q : ℝ → V 3) (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).wRatio (Bichar.shift a g) (fun s => q (s+a)) s x t =
      h.wRatio g q (s+a) x (t+a) := by
  simp only [wRatio, hv.shift_step]

lemma PinRates.shift (hp : h.PinRates g σ j q) (hv : h.Raw g) (a : ℝ) :
    (h.shift a).PinRates (Bichar.shift a g) σ j (fun s => q (s+a)) where
  orbit := hp.orbit.shift hv a
  positive i hi hi' := (hp.positive i hi hi').shift a fun s x t =>
    congrArg₂ (fun b c => b * c^i) (hv.shift_m a s x t) (hv.shift_a a s x t)
  weight := hp.weight.shift a fun s x t =>
    congrArg₂ (· * ·) (hv.shift_m a s x t) (hv.shift_wRatio q a s x t)
  weightInv := hp.weightInv.shift a fun s x t =>
    congrArg₂ (· * ·) (congrArg₂ (· * ·) (hv.shift_m a s x t) (hv.shift_a a s x t))
      (hv.shift_wRatio q a s x t)

lemma Attractor.shift (hq : h.Attractor g σ q) (hv : h.Raw g) (a : ℝ) :
    (h.shift a).Attractor (Bichar.shift a g) σ (fun s => q (s+a)) :=
  ⟨hq.orbit.shift hv a, hq.decays.shift a (hv.shift_b a)⟩

lemma Basin.shift (hv : h.Raw g) (a : ℝ) {s : ℝ} {x : V 3}
    (hb : h.Basin g σ q (s+a) x) :
    (h.shift a).Basin (Bichar.shift a g) σ (fun s => q (s+a)) s x := by
  intro ε hε
  obtain ⟨T, h⟩ := hb ε hε
  refine ⟨T, fun t ht => ?_⟩
  rw [hv.shift_step]
  exact h _ (by rwa [add_sub_add_right_eq_sub])

lemma NS.shift {src sink : ℝ → V 3} (hn : h.NS g σ src sink) (hv : h.Raw g) (a : ℝ) :
    (h.shift a).NS (Bichar.shift a g) σ (fun s => src (s+a)) (fun s => sink (s+a)) where
  sourcePole := hn.sourcePole.shift hv a
  sinkPole := hn.sinkPole.shift hv a
  ne _ := hn.ne _
  backward _ _ hx h := (hn.backward hx h).shift hv a
  forward _ _ hx h := (hn.forward hx h).shift hv a

end

/-! ## Periodicity -/

lemma regionShift_add {E : Sort*} (f : V 4 → E) (a b : ℝ) :
    Bichar.shift (a+b) f = Bichar.shift b (Bichar.shift a f) := by
  funext z
  unfold Bichar.shift
  rw [add_assoc, tx_translate, add_comm a b]

lemma regionShift_zero {E : Sort*} (f : V 4 → E) : Bichar.shift 0 f = f := by
  have hz : tx (n := 3) 0 0 = 0 := (txCLE 3).map_zero
  funext z
  rw [Bichar.shift, hz, add_zero]

lemma regionShift_periodic {E : Type*} {f : V 4 → E} (hf : Bichar.shift P f = f) :
    Function.Periodic (fun a => Bichar.shift a f) P := by
  intro a
  dsimp only
  rw [add_comm, regionShift_add, hf]

lemma regionShift_zsmul {E : Type*} {f : V 4 → E} (hf : Bichar.shift P f = f) (n : ℤ) :
    Bichar.shift (n•P) f = f := by
  simpa only [zero_add, regionShift_zero] using (regionShift_periodic hf).zsmul n 0

lemma shift_periodic (hh : h.shift P = h) : Function.Periodic h.shift P := by
  intro a
  rw [add_comm, shift_add, hh]

lemma shift_zsmul (hh : h.shift P = h) (n : ℤ) : h.shift (n•P) = h := by
  simpa only [zero_add, shift_zero] using (shift_periodic hh).zsmul n 0

namespace Periodic
variable (hp : h.Periodic g P)
include hp

lemma shift (a : ℝ) : (h.shift a).Periodic (Bichar.shift a g) P where
  pos := hp.pos
  metric := by rw [← regionShift_add]; exact regionShift_periodic hp.metric a
  sheet := by rw [← shift_add]; exact shift_periodic hp.sheet a

lemma nsmul {n : ℕ} (hn : 0 < n) : h.Periodic g (n•P) where
  pos := nsmul_pos hp.pos hn.ne'
  metric := by simpa only [natCast_zsmul] using regionShift_zsmul hp.metric n
  sheet := by simpa only [natCast_zsmul] using shift_zsmul hp.sheet n

lemma state_period (s : ℝ) (x : V 3) : h.state (s+P,x) = h.state (s,x) := by
  rw [← shift_state, hp.sheet]

lemma phase_period (s : ℝ) (x : V 3) : h.phase (s+P) x = h.phase s x := by
  rw [← shift_phase, hp.sheet]

end Periodic

namespace Raw
variable [RayAPI] (hv : h.Raw g) (hp : h.Periodic g P)
include hv hp

lemma step_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.step g (s+P) x (t+P) = h.step g s x t := by
  rw [← hv.shift_step, hp.sheet, hp.metric]

lemma m_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.m g (s+P) x (t+P) = h.m g s x t := by
  rw [← hv.shift_m, hp.sheet, hp.metric]

lemma jac_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.jac g (s+P) x (t+P) = h.jac g s x t := by
  rw [← hv.shift_jac, hp.sheet, hp.metric]

lemma a_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.a g (s+P) x (t+P) = h.a g s x t := by
  rw [← hv.shift_a, hp.sheet, hp.metric]

lemma b_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.b g (s+P) x (t+P) = h.b g s x t := by
  rw [← hv.shift_b, hp.sheet, hp.metric]

lemma normal_period (s : ℝ) (x : V 3) (t : ℝ) :
    h.normal g (s+P) x (t+P) = h.normal g s x t := by
  rw [← hv.shift_normal, hp.sheet, hp.metric]

lemma steady_m : Steady P (h.m g) := by
  refine ⟨hv.m_period hp,
    matches_zero_of_cont (fun s _ t hx => hv.continuousAt_m s hx t)⟩

lemma tame_m : h.Tame g (h.m g) :=
  ⟨hv.factor_m, (hv.steady_m hp).short hp.pos⟩

lemma steady_a : Steady P (h.a g) := by
  refine ⟨hv.a_period hp,
    matches_zero_of_cont (fun s _ t hx => hv.continuousAt_a s hx t)⟩

lemma tame_a : h.Tame g (h.a g) :=
  ⟨hv.factor_a, (hv.steady_a hp).short hp.pos⟩

lemma steady_b : Steady P (h.b g) := by
  refine ⟨hv.b_period hp,
    matches_zero_of_cont (fun s _ t hx => hv.continuousAt_b s hx t)⟩

lemma tame_b : h.Tame g (h.b g) :=
  ⟨hv.factor_b, (hv.steady_b hp).short hp.pos⟩

lemma steady_normal : Steady P (fun s x t => ‖h.normal g s x t‖) := by
  refine ⟨fun s x t => congrArg norm (hv.normal_period hp s x t),
    matches_zero_of_cont (fun s _ t hx => (hv.continuousAt_normal s hx t).norm)⟩

lemma tame_normal : h.Tame g (fun s x t => ‖h.normal g s x t‖) :=
  ⟨hv.factor_normal, (hv.steady_normal hp).short hp.pos⟩

end Raw

/-! ## Orbit and contact multiplier -/

section
variable [RayAPI]

lemma Orbit.cd (hq : h.Orbit g q) (hv : h.Raw g) : ContDiff ℝ 1 q := by
  have he : q = h.step g 0 (q 0) := funext fun t => (hq.step 0 t).symm
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (hv.cd_step 0 (hq.rad 0) t).comp t (f := fun u => (0,q 0,u))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

namespace Raw
open scoped RealArith
variable (hv : h.Raw g)
include hv

lemma m_inv (s : ℝ) (x : V 3) (t : ℝ) :
    (h.m g s x t)⁻¹ = h.m g t (h.step g s x t) s :=
  inv_eq_of_mul_eq_one_right ((hv.m_comp s x t s).symm.trans (hv.m_self s x))

lemma factor_inv_m : h.Factor g (h.m g)⁻¹ where
  nonneg s x t _ := inv_nonneg.mpr (hv.m_pos s x t).le
  submul s x t _ u := by
    change (h.m g s x t)⁻¹ ≤ _
    rw [hv.m_comp s x u t, mul_inv]
    exact le_rfl

lemma steady_inv_m (hp : h.Periodic g P) : Steady P (h.m g)⁻¹ :=
  ⟨fun s x t => congrArg Inv.inv (hv.m_period hp s x t),
    matches_zero_of_cont fun s x t hx =>
      (hv.continuousAt_m s hx t).inv₀ (hv.m_pos s x t).ne'⟩

lemma tame_inv_m (hp : h.Periodic g P) : h.Tame g (h.m g)⁻¹ :=
  ⟨hv.factor_inv_m, (hv.steady_inv_m hp).short hp.pos⟩

lemma orbit_m_comp (hq : h.Orbit g q) (s u t : ℝ) :
    h.m g s (q s) t = h.m g s (q s) u * h.m g u (q u) t := by
  rw [hv.m_comp s (q s) u t, hq.step]

lemma orbit_m_period (hp : h.Periodic g P) (hq : h.Orbit g q)
    (hqp : Function.Periodic q P) (s : ℝ) :
    h.m g s (q s) (s+P) = h.m g 0 (q 0) P := by
  apply mul_left_cancel₀ (hv.m_pos 0 (q 0) s).ne'
  rw [← hv.orbit_m_comp hq, hv.orbit_m_comp hq 0 (0+P) (s+P),
    hqp 0, hv.m_period hp, zero_add, mul_comm]

lemma orbit_m_zsmul (hp : h.Periodic g P) (hq : h.Orbit g q)
    (hqp : Function.Periodic q P) (s : ℝ) (n : ℤ) :
    h.m g s (q s) (s+n•P) = h.m g 0 (q 0) P ^ n := by
  let A := h.m g 0 (q 0) P
  have hn : A ≠ 0 := (hv.m_pos ..).ne'
  let f := fun m : ℤ => h.m g s (q s) (s+m•P)
  have step (m : ℤ) : f (m+1) = f m * A := by
    dsimp only [f]
    rw [add_smul, one_smul, ← add_assoc, hv.orbit_m_comp hq s (s+m•P) (s+m•P+P),
      hv.orbit_m_period hp hq hqp]
  change f n = A^n
  induction n using Int.induction_on with
  | zero => simp only [f, zero_smul, add_zero, hv.m_self, zpow_zero]
  | succ n ih => rw [step, ih, zpow_add_one₀ hn]
  | pred n ih =>
    apply mul_right_cancel₀ hn
    rw [← step, ← zpow_add_one₀ hn, sub_add_cancel, ih]

lemma orbit_m_directed (hp : h.Periodic g P) (hq : h.Orbit g q)
    (hqp : Function.Periodic q P) (hσ : |σ| = 1) (s : ℝ) (n : ℕ) :
    h.m g s (q s) (s + σ*(n*P)) = h.m g 0 (q 0) (σ*P) ^ n := by
  obtain ⟨i, hi⟩ : ∃ i : ℤ, (i:ℝ) = σ := by
    rcases (abs_eq zero_le_one).mp hσ with h | h
    · exact ⟨1, by rw [h, Int.cast_one]⟩
    · exact ⟨-1, by rw [h, Int.cast_neg, Int.cast_one]⟩
  have he := hv.orbit_m_zsmul hp hq hqp 0 i
  rw [zero_add, zsmul_eq_mul, hi] at he
  rw [he]
  have hn := hv.orbit_m_zsmul hp hq hqp s (i*n)
  simpa only [zpow_mul, zpow_natCast, zsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hi, mul_assoc] using hn

lemma decayAt_m_iff (hp : h.Periodic g P) (hq : h.Orbit g q)
    (hqp : Function.Periodic q P) (hσ : |σ| = 1) :
    DecayAt σ (h.m g) q ↔ h.m g 0 (q 0) (σ*P) < 1 := by
  refine ⟨fun hd => ?_, decayAt_of_period hσ hp.pos hv.factor_m (hv.steady_m hp) hq hqp⟩
  obtain ⟨T, hT⟩ := hd (1/2) (by rarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (T/P)
  rw [div_lt_iff₀ hp.pos] at hn
  have hb := hT 0 (0 + σ*(n*P)) (by rw [span_mv hσ]; exact hn.le)
  rw [hv.orbit_m_directed hp hq hqp hσ] at hb
  by_contra! h
  exact (by rarith : ¬(1:ℝ) ≤ 1/2) ((one_le_pow₀ h).trans hb)

end Raw
end

lemma Strict.of_le (hs : h.Strict g σ j) {k : ℕ} (hk : k ≤ j) : h.Strict g σ k :=
  fun _ hi => hs _ (hi.trans hk)

lemma Strict.decay_m (hs : h.Strict g σ j) : Decay σ (h.m g) := by
  simpa only [pow_zero, mul_one] using hs 0 (Nat.zero_le _)

lemma PinRates.of_le (hp : h.PinRates g σ j q) {k : ℕ} (hk : k ≤ j) :
    h.PinRates g σ k q :=
  { hp with positive := fun _ hi hi' => hp.positive _ hi (hi'.trans hk) }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
