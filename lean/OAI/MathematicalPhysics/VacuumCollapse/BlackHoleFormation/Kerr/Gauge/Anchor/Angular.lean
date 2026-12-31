module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.API
import Mathlib.Analysis.Calculus.VectorField
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Angular compatibility and descent

Towards finite-jet recovery of Kerr parameters and the gauge primitive.
Only angular derivatives are used for compatibility, so one can exploit
infinitesimal rotation equivariance to get the compatibility conditions in
terms of *undifferentiated* coefficients at a single point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor

open SmoothBranching

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

variable {S X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Flat (n : ℕ) (f : X → E) (x : X) : Prop where
  reg : ContDiffAt ℝ n f x
  zero : jnorm n f x = 0

namespace Flat

variable {n : ℕ} {x : X} {f g : X → E}

lemma val (h : Flat n f x) : f x = 0 :=
  norm_le_zero_iff.mp ((norm_le_jnorm n f x).trans_eq h.zero)

lemma mono {m : ℕ} (h : Flat n f x) (hm : m ≤ n) : Flat m f x :=
  ⟨h.reg.of_le (by exact_mod_cast hm),
    le_antisymm ((jnorm_mono hm).trans_eq h.zero) (jnorm_nonneg ..)⟩

lemma df (h : Flat (n+1) f x) : Flat n (fderiv ℝ f) x :=
  ⟨h.reg.fderiv_right (by simp), le_antisymm (jnorm_fderiv_le.trans_eq h.zero) (jnorm_nonneg ..)⟩

lemma congr (h : Flat n f x) (e : g =ᶠ[𝓝 x] f) : Flat n g x :=
  ⟨h.reg.congr_of_eventuallyEq e, (jnorm_congr e).trans h.zero⟩

lemma add (h : Flat n f x) (k : Flat n g x) : Flat n (fun x => f x + g x) x :=
  ⟨h.reg.add k.reg, le_antisymm
    ((jnorm_add h.reg k.reg).trans_eq (by rw [h.zero, k.zero, add_zero])) (jnorm_nonneg ..)⟩

lemma sub (h : Flat n f x) (k : Flat n g x) : Flat n (fun x => f x - g x) x :=
  ⟨h.reg.sub k.reg, le_antisymm
    ((jnorm_sub h.reg k.reg).trans_eq (by rw [h.zero, k.zero, add_zero])) (jnorm_nonneg ..)⟩

lemma app {c : X → E →L[ℝ] F} (h : Flat n c x) (k : ContDiffAt ℝ n f x) :
    Flat n (fun x => c x (f x)) x :=
  ⟨h.reg.clm_apply k, le_antisymm
    ((jnorm_clm_apply h.reg k).trans_eq (by rw [h.zero, mul_zero, zero_mul])) (jnorm_nonneg ..)⟩

lemma map (h : Flat n f x) (L : E →L[ℝ] F) : Flat n (fun x => L (f x)) x :=
  ⟨L.contDiff.comp_contDiffAt x h.reg, le_antisymm
    ((jnorm_clm_comp L h.reg).trans_eq (by rw [h.zero, mul_zero])) (jnorm_nonneg ..)⟩

end Flat

structure Angular (S X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  br : S → S → S
  /-- Rotations of space. -/
  rot : S → X →L[ℝ] X
  /-- Representation on the fiber. -/
  act : S → E →L[ℝ] E
  rot_br (s t x) : rot (br s t) x = rot s (rot t x) - rot t (rot s x)
  act_br (s t e) : act (br s t) e = act s (act t e) - act t (act s e)
  C : S → X → E →L[ℝ] E

namespace Angular

variable (A : Angular S X E)

def P (s : S) (f : X → E) (x : X) : E :=
  fderiv ℝ f x (A.rot s x) - A.act s (f x)

def Q (s : S) (f : X → E) (x : X) : E :=
  A.P s f x + A.C s x (f x)

def R (s t : S) (x : X) (e : E) : E :=
  A.C s x (A.C t x e) - A.C t x (A.C s x e) - A.C (A.br s t) x e

structure GoodAt (x : X) : Prop where
  reg (t : S) : ContDiffAt ℝ 2 (A.C t) x
  anti (s t : S) (e : E) : A.C (A.br t s) x e = -A.C (A.br s t) x e
  equiv (s t : S) (e : E) : fderiv ℝ (fun x => A.C t x e) x (A.rot s x) =
    A.act s (A.C t x e) - A.C t x (A.act s e) - A.C (A.br s t) x e

variable {x : X} {f g : X → E}

lemma flat_P (s : S) {n : ℕ} (h : Flat (n+1) f x) : Flat n (A.P s f) x :=
  (h.df.app (A.rot s).contDiff.contDiffAt).sub ((h.mono (Nat.le_succ _)).map _)

open VectorField

private lemma d_ang (t : S) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun x => fderiv ℝ f x (A.rot t x)) x :=
  ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply
    (A.rot t).differentiableAt

private lemma d_P (s : S) (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (A.P s f) x :=
  (A.d_ang s hf).sub ((A.act s).differentiableAt.comp x (hf.differentiableAt two_ne_zero))

private lemma PP (s t : S) (hf : ContDiffAt ℝ 2 f x) :
    A.P s (A.P t f) x =
      fderiv ℝ (fun x => fderiv ℝ f x (A.rot t x)) x (A.rot s x)
        - A.act t (fderiv ℝ f x (A.rot s x))
        - A.act s (fderiv ℝ f x (A.rot t x) - A.act t (f x)) := by
  unfold P
  erw [((A.d_ang t hf).hasFDerivAt.sub ((A.act t).hasFDerivAt.comp x
    (hf.differentiableAt two_ne_zero).hasFDerivAt)).fderiv]
  rfl

lemma comm_P (s t : S) (hf : ContDiffAt ℝ 2 f x) :
    A.P s (A.P t f) x = A.P t (A.P s f) x - A.P (A.br s t) f x := by
  rw [A.PP s t hf, A.PP t s hf, P, A.act_br, map_sub, map_sub]
  have hr : lieBracket ℝ (A.rot s) (A.rot t) x = -(A.rot (A.br s t) x) := by
    rw [lieBracket, (A.rot s).fderiv, (A.rot t).fderiv, A.rot_br, neg_sub]
  rw [← neg_eq_iff_eq_neg.mpr hr, map_neg, fderiv_apply_lieBracket hf (by simp)
    (A.rot t).differentiableAt (A.rot s).differentiableAt]
  abel

private lemma P_add (s : S) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    A.P s (f+g) x = A.P s f x + A.P s g x := by
  rw [P, P, P, fderiv_add hf hg, add_apply, Pi.add_apply, map_add]
  abel

lemma comm_C (s t : S) (h : A.GoodAt x) (hf : DifferentiableAt ℝ f x) :
    A.P s (fun x => A.C t x (f x)) x = A.C t x (A.P s f x) - A.C (A.br s t) x (f x) := by
  have d := (h.reg t).differentiableAt two_ne_zero
  have e := h.equiv s t (f x)
  rw [P, fderiv_clm_apply d hf, P, map_sub]
  rw [fderiv_clm_apply d (differentiableAt_const (f x))] at e
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply] at e ⊢
  rw [e]
  abel

private lemma expand (s t : S) (h : A.GoodAt x) (hf : ContDiffAt ℝ 2 f x) :
    A.P s (A.Q t f) x =
      A.P s (A.P t f) x + (A.C t x (A.P s f x) - A.C (A.br s t) x (f x)) := by
  rw [← A.comm_C s t h (hf.differentiableAt two_ne_zero)]
  exact A.P_add s (A.d_P t hf) (((h.reg t).clm_apply hf).differentiableAt two_ne_zero)

lemma comm_Q (s t : S) (h : A.GoodAt x) (hf : ContDiffAt ℝ 2 f x) :
    A.Q t (A.P s f) x = A.P s (A.Q t f) x + A.Q (A.br s t) f x := by
  rw [A.expand s t h hf, A.comm_P s t hf, Q, Q]
  abel

/-- First compatibility, involving only one derivative of the source. -/
lemma compat (s t : S) (h : A.GoodAt x) (hf : ContDiffAt ℝ 2 f x)
    (hz : ∀ k, Flat 1 (A.Q k f) x) : A.R s t x (f x) = 0 := by
  calc
    _ = A.P s (A.Q t f) x + A.C s x (A.Q t f x)
        - (A.P t (A.Q s f) x + A.C t x (A.Q s f x)) + A.Q (A.br s t) f x := by
      rw [A.expand s t h hf, A.expand t s h hf, A.comm_P s t hf,
        h.anti s t, Q, Q, Q, map_add, map_add, R]
      abel
    _ = 0 := by simp [(A.flat_P _ (hz _)).val, (hz _).val]

/-- Compatibility differentiated once in a third angular direction. -/
lemma compat_C (s t k : S) (h : ∀ᶠ x in 𝓝 x, A.GoodAt x) (hf : ContDiffAt ℝ 2 f x)
    (hz : ∀ j, Flat 2 (A.Q j f) x) : A.R s t x (A.C k x (f x)) = 0 := by
  have hx := h.self_of_nhds
  have hr : ContDiffAt ℝ 2 (A.P k f) x := by
    have hq : ContDiffAt ℝ 2 (A.Q k f) x := by exact_mod_cast (hz k).reg
    apply (hq.sub ((hx.reg k).clm_apply hf)).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (add_sub_cancel_right _ _).symm
  have z (j : S) : Flat 1 (A.Q j (A.P k f)) x :=
    ((A.flat_P k (n := 1) (hz j)).add ((hz (A.br k j)).mono (by decide))).congr (by
      filter_upwards [h, hf.eventually (by simp)] with y hy hfy
      exact A.comm_Q k j hy hfy)
  have e : A.C k x (f x) = -A.P k f x := eq_neg_of_add_eq_zero_right (hz k).val
  calc
    _ = -A.R s t x (A.P k f x) := by rw [e, R, R]; simp only [map_neg]; abel
    _ = 0 := by rw [A.compat s t hx hr z, neg_zero]

end Angular

end
end -- public

/-!
## Descent from finite-jet rigidity

All that is needed to construct the measurement is to solve the
homogeneous problem: a mode with output jet zero has zero Kerr parameter
and its primitive value matches a global Killing field.

-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE

variable {X E Z M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup M] [Module ℝ M]

lemma linear_jet (n : ℕ) (x : X) :
    ∃ j : (X → E) →ₗ[ℝ] (∀ i : Fin (n+1), X [×i.val]→L[ℝ] E),
      ∀ f, ContDiffAt ℝ n f x → ‖j f‖ = jnorm n f x := by
  let S : Submodule ℝ (X → E) :=
    { carrier := {f | ContDiffAt ℝ n f x}
      zero_mem' := show ContDiffAt ℝ n (fun _ => (0 : E)) x from contDiffAt_const
      add_mem' := fun {f g} hf hg =>
        (show ContDiffAt ℝ n f x from hf).add (show ContDiffAt ℝ n g x from hg)
      smul_mem' := fun a f hf =>
        (contDiffAt_const (c := a)).smul (show ContDiffAt ℝ n f x from hf) }
  have reg (f : S) (i : Fin (n+1)) : ContDiffAt ℝ i.val f.val x :=
    (show ContDiffAt ℝ n f.val x from f.property).of_le
      (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)
  let p : S →ₗ[ℝ] (∀ i : Fin (n+1), X [×i.val]→L[ℝ] E) :=
    { toFun := fun f i => iteratedFDeriv ℝ i f.val x
      map_add' := fun f g => funext fun i => iteratedFDeriv_add_apply (reg f i) (reg g i)
      map_smul' := fun _ f => funext fun i => iteratedFDeriv_const_smul_apply (reg f i) }
  obtain ⟨j, hj⟩ := p.exists_extend
  refine ⟨j, fun f h => ?_⟩
  rw [show j f = p ⟨f, h⟩ from DFunLike.congr_fun hj ⟨f, h⟩]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
      iteratedFDeriv_le_jnorm (Nat.lt_succ_iff.mp i.isLt))
    (jnorm_le_iff.mpr fun i hi =>
      norm_le_pi_norm (p ⟨f, h⟩) ⟨i, Nat.lt_succ_iff.mpr hi⟩)

lemma read_jet [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (n : ℕ) (x : X) (a : M →ₗ[ℝ] (X → E)) (apt : M →ₗ[ℝ] Z)
    (h : ∀ m, ContDiffAt ℝ n (a m) x) :
    ∃ (L : (X → E) →ₗ[ℝ] Z) (C : ℝ),
      (∀ f, ContDiffAt ℝ n f x → ‖L f‖ ≤ C * jnorm n f x) ∧
      ∀ m, ∃ k, jnorm n (a k) x = 0 ∧ L (a m) = apt m - apt k := by
  obtain ⟨j, hj⟩ := linear_jet (E := E) n x
  let b := j.comp a
  obtain ⟨g, hg⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨G, hG⟩ := g.exists_extend
  have (i : ℕ) : FiniteDimensional ℝ (X [×i]→L[ℝ] E) := by
    induction i with
    | zero => exact (continuousMultilinearCurryFin0 ℝ X E).symm.toLinearEquiv.finiteDimensional
    | succ i ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => X) E).symm.toLinearEquiv
        |>.finiteDimensional
  let T := (apt.comp G).toContinuousLinearMap
  refine ⟨(apt.comp G).comp j, ‖T‖, ?_, ?_⟩
  · intro f hf
    rw [← hj f hf]
    exact T.le_opNorm _
  · intro m
    refine ⟨m - G (b m), ?_, by rw [map_sub, sub_sub_cancel]; rfl⟩
    rw [← hj _ (h _), norm_eq_zero]
    change b (m - G (b m)) = 0
    rw [map_sub, sub_eq_zero, show G (b m) = g (b.rangeRestrict m) from
      DFunLike.congr_fun hG (b.rangeRestrict m)]
    exact congrArg Subtype.val (DFunLike.congr_fun hg (b.rangeRestrict m)).symm

abbrev Snap := V 3 → Fin 3 → TAlg

lemma act_linear (y : V 3) : IsLinearMap ℝ (fun w : TAlg => w.act (Model.I (tx 0 y))) := by
  poly_fam

lemma mode_zero : Mode 0 0 0 := by
  refine ⟨contDiffAt_const, contDiffAt_const, Eventually.of_forall fun y => (act_linear y).map_zero,
    Eventually.of_forall fun y i => ?_⟩
  simp only [Pi.zero_apply, pd_zero, map_zero, add_zero]

lemma mode_add {α β p q z w} (h : Mode α p z) (g : Mode β q w) :
    Mode (α+β) (p+q) (z+w) := by
  refine ⟨h.cd.add g.cd, h.cd_z.add g.cd_z, ?_, ?_⟩
  · filter_upwards [h.stab, g.stab] with y hy gy
    rw [Pi.add_apply, (act_linear y).map_add, hy, gy, add_zero]
  · filter_upwards [h.eqn, g.eqn, h.cd_z.eventually (by simp), g.cd_z.eventually (by simp)]
      with y hy gy hz hw
    intro i
    rw [pd_add (hz.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)]
    simp only [Pi.add_apply, map_add, hy, gy]
    abel

lemma mode_smul (a : ℝ) {α p z} (h : Mode α p z) : Mode (a • α) (a • p) (a • z) := by
  refine ⟨h.cd.const_smul a, h.cd_z.const_smul a, ?_, ?_⟩
  · filter_upwards [h.stab] with y hy
    rw [Pi.smul_apply, (act_linear y).map_smul, hy, smul_zero]
  · filter_upwards [h.eqn] with y hy
    intro i
    simp only [Pi.smul_apply, map_smul, hy, pd_const_smul, smul_add]

-- Explicit noncomputable to prevent an LCNF compiler issue.

noncomputable def modes : Submodule ℝ (Snap × V 4 × (V 3 → TAlg)) where
  carrier := {m | Mode m.1 m.2.1 m.2.2}
  zero_mem' := mode_zero
  add_mem' := fun {_ _} => mode_add
  smul_mem' := fun a _ => mode_smul a

public theorem descend
    (rigid : ∀ α p z, Mode α p z → jnorm 2 α y0 = 0 →
      p = 0 ∧ ∃ k, Killing k ∧ z y0 = k (tx 0 y0)) : Nonempty API := by
  let a : modes →ₗ[ℝ] Snap := (LinearMap.fst ..).comp modes.subtype
  let apt : modes →ₗ[ℝ] V 4 × TAlg :=
    { toFun := fun m => (m.val.2.1, m.val.2.2 y0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨L, C, bound, read⟩ := read_jet 2 y0 a apt (by
    intro m; norm_num; exact (show Mode (a m) _ _ from m.property).cd)
  norm_num at bound
  refine ⟨⟨L, ⟨C, bound⟩, ?_, ?_⟩⟩
  · intro α β h
    have e : α-β =ᶠ[𝓝 y0] 0 := h.mono fun y hy => sub_eq_zero.mpr hy
    have b := bound (α-β)
      ((show ContDiffAt ℝ 2 (0 : Snap) y0 from contDiffAt_const).congr_of_eventuallyEq e)
    rw [jnorm_congr e, jnorm_zero_fun, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at b
    exact b
  · intro α p z h
    obtain ⟨m, zero, eq⟩ := read ⟨(α, p, z), h⟩
    obtain ⟨hp, k, hk, hz⟩ := rigid m.val.1 m.val.2.1 m.val.2.2 m.property zero
    refine ⟨k, hk, eq.trans ?_⟩
    change (p - m.val.2.1, z y0 - m.val.2.2 y0) = _
    rw [hp, hz, sub_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor
