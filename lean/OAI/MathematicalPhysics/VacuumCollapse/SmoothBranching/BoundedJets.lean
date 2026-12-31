module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Maps with bounded jets

`BoundedJets k E F` is the normed space of maps from E to F whose jets
through order k (including values) are bounded, with supremum norm.
Used e.g. as a space of chamber metric variations in the Cd–Cf probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

variable (k : ℕ) (E F : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {k E F} {f g : E → F} {r s : ℝ}

private def Good (k : ℕ) (f : E → F) (r : ℝ) :=
  ContDiff ℝ k f ∧ ∀ x, jnorm k f x ≤ r

private lemma Good.add (hf : Good k f r) (hg : Good k g s) :
    Good k (f + g) (r + s) := by
  refine ⟨hf.1.add hg.1, fun x => jnorm_le_iff.mpr fun i hi => ?_⟩
  have h : (i : ℕ∞ω) ≤ k := Nat.cast_le.mpr hi
  rw [iteratedFDeriv_add_apply (hf.1.of_le h).contDiffAt (hg.1.of_le h).contDiffAt]
  exact (norm_add_le ..).trans (add_le_add
    (jnorm_le_iff.mp (hf.2 x) i hi) (jnorm_le_iff.mp (hg.2 x) i hi))

private lemma Good.smul (hf : Good k f r) (c : ℝ) :
    Good k (c • f) (‖c‖ * r) := by
  refine ⟨hf.1.const_smul c, fun x => jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.1.of_le (Nat.cast_le.mpr hi)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (jnorm_le_iff.mp (hf.2 x) i hi) (norm_nonneg _)

end

private def raw : Submodule ℝ (E → F) where
  carrier := {f | ∃ r, Good k f r}
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, q⟩; exact ⟨_, h.add q⟩
  zero_mem' := ⟨0, contDiff_const, fun x => jnorm_le_iff.mpr (by simp)⟩
  smul_mem' := by rintro c _ ⟨_, h⟩; exact ⟨_, h.smul c⟩

section
variable {k E F}

private def size (f : raw k E F) := ⨆ x, jnorm k f.1 x

private lemma small (f : raw k E F) : Good k f.1 (size f) := by
  rcases f.2 with ⟨r, h, q⟩
  exact ⟨h, le_ciSup ⟨r, by rintro _ ⟨x, rfl⟩; exact q x⟩⟩

private lemma smul_small (f : raw k E F) (c : ℝ) :
    size (c • f) ≤ ‖c‖ * size f :=
  ciSup_le ((small f).smul c).2

private lemma neg_small (f : raw k E F) : size (-f) ≤ size f := by
  have h := smul_small f (-1)
  have q : (-1:ℝ) • f = -f := neg_one_smul ℝ f
  rw [q] at h
  simpa using h

end

private def rawNorm : AddGroupNorm (raw k E F) where
  toFun := size
  map_zero' := by
    exact le_antisymm (by simpa using smul_small (0 : raw k E F) 0)
      ((jnorm_nonneg _ _ _).trans ((small (0 : raw k E F)).2 0))
  add_le' f g := ciSup_le ((small f).add (small g)).2
  neg' f := (neg_small f).antisymm (by simpa using neg_small (-f))
  eq_zero_of_map_eq_zero' := by
    intro f h
    ext x
    exact norm_le_zero_iff.mp ((norm_le_jnorm _ _ _).trans (((small f).2 x).trans_eq h))

public section

/-- Complete (if F is) normed space of C^k maps with bounded jets. -/
def BoundedJets : Type := raw k E F

namespace BoundedJets

@[instance_reducible]
def group : NormedAddCommGroup (BoundedJets k E F) :=
  (rawNorm k E F).toNormedAddCommGroup

instance : NormedAddCommGroup (BoundedJets k E F) := group k E F

@[instance_reducible]
def space : NormedSpace ℝ (BoundedJets k E F) where
  toModule := inferInstanceAs (Module ℝ (raw k E F))
  norm_smul_le c f := smul_small f c

instance : NormedSpace ℝ (BoundedJets k E F) := space k E F

variable {k E F}

/-- Function of a bounded jet. -/
def val (f : BoundedJets k E F) : E → F := (show raw k E F from f).1

@[ext] lemma ext {f g : BoundedJets k E F} (h : f.val = g.val) : f = g :=
  Subtype.ext h

lemma cd (f : BoundedJets k E F) : ContDiff ℝ k f.val := (small f).1

lemma bound (f : BoundedJets k E F) (x : E) : jnorm k f.val x ≤ ‖f‖ := (small f).2 x

lemma norm_le {f : BoundedJets k E F} {r : ℝ} :
    ‖f‖ ≤ r ↔ ∀ x, jnorm k f.val x ≤ r :=
  ⟨fun h x => (bound f x).trans h, fun h => ciSup_le h⟩

@[simp] lemma zero_val : (0 : BoundedJets k E F).val = 0 := Eq.refl _

@[simp] lemma add_val (f g : BoundedJets k E F) : (f + g).val = f.val + g.val := Eq.refl _

@[simp] lemma smul_val (c : ℝ) (f : BoundedJets k E F) : (c • f).val = c • f.val := Eq.refl _

@[simp] lemma neg_val (f : BoundedJets k E F) : (-f).val = -f.val := Eq.refl _

@[simp] lemma sub_val (f g : BoundedJets k E F) : (f - g).val = f.val - g.val := Eq.refl _

def valₗ : BoundedJets k E F →ₗ[ℝ] (E → F) :=
  ⟨⟨val, add_val⟩, smul_val⟩

@[simp] lemma valₗ_apply (f : BoundedJets k E F) : valₗ f = f.val := Eq.refl _

private lemma retraction :
    ∃ p : (E → F) →ₗ[ℝ] BoundedJets k E F, p.comp valₗ = .id :=
  (valₗ (k := k) (E := E) (F := F)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (fun _ _ h => ext h))

/-- Pack a function when possible. A junk value otherwise, but linear. -/
def pack (k : ℕ) : (E → F) →ₗ[ℝ] BoundedJets k E F := retraction.choose

@[simp] lemma pack_val (f : BoundedJets k E F) : pack k f.val = f :=
  DFunLike.congr_fun retraction.choose_spec f

lemma val_pack {f : E → F} (hf : ContDiff ℝ k f) {r : ℝ}
    (h : ∀ x, jnorm k f x ≤ r) : (pack k f).val = f :=
  let b : raw k E F := ⟨f, r, hf, h⟩
  congrArg val (pack_val b)

lemma val_le (f : BoundedJets k E F) (x : E) : ‖f.val x‖ ≤ ‖f‖ :=
  (norm_le_jnorm k _ _).trans (bound f x)

/-- Evaluation. -/
def eval (x : E) : BoundedJets k E F →L[ℝ] F :=
  let a : BoundedJets k E F →ₗ[ℝ] F := (LinearMap.proj x).comp valₗ
  a.mkContinuous 1 fun f => by rw [one_mul]; exact val_le f x

@[simp] lemma eval_apply (x : E) (f : BoundedJets k E F) :
    eval x f = f.val x := Eq.refl _

lemma eval_le (x : E) : ‖eval (k := k) (F := F) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [eval_apply, one_mul]; exact val_le f x

private lemma sum_exists [CompleteSpace F] (u : ℕ → BoundedJets k E F)
    (hu : Summable fun i => ‖u i‖) :
    ∃ f : BoundedJets k E F, (∀ x, f.val x = ∑' i, (u i).val x) ∧ ‖f‖ ≤ ∑' i, ‖u i‖ := by
  let f (x : E) := ∑' i, (u i).val x
  have hc (i) : ContDiff ℝ (↑k : ℕ∞) (u i).val := (u i).cd
  have hs : ∀ j : ℕ, j ≤ (k : ℕ∞) → Summable fun i => ‖u i‖ := fun _ _ => hu
  have h (j i : ℕ) (x : E) (hj : j ≤ (k : ℕ∞)) :
      ‖iteratedFDeriv ℝ j (u i).val x‖ ≤ ‖u i‖ :=
    jnorm_le_iff.mp ((u i).bound x) j (Nat.cast_le.mp hj)
  have hf : ContDiff ℝ k f := contDiff_tsum hc hs h
  have hb (x) : jnorm k f x ≤ ∑' i, ‖u i‖ := by
    refine jnorm_le_iff.mpr fun j hj => ?_
    have jle : j ≤ (k : ℕ∞) := Nat.cast_le.mpr hj
    unfold f
    rw [iteratedFDeriv_tsum hc hs h jle]
    exact tsum_of_norm_bounded hu.hasSum (fun i => h j i x jle)
  exact ⟨pack k f, congrFun (val_pack hf hb), norm_le.mpr (by rwa [val_pack hf hb])⟩

instance [CompleteSpace F] : CompleteSpace (BoundedJets k E F) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  obtain ⟨f, hf, -⟩ := sum_exists u hu
  refine ⟨f, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_sum_nat_add (fun i => ‖u i‖)))⟩
  intro n
  obtain ⟨g, hg, h⟩ := sum_exists (fun i => u (i + n)) ((summable_nat_add_iff (f := fun i => ‖u i‖) n).mpr hu)
  have e : ∑ i ∈ Finset.range n, u i + g = f := by
    ext x
    rw [add_val, Pi.add_apply, ← eval_apply, map_sum, hg, hf]
    exact (hu.of_norm_bounded (fun i => (u i).val_le x)).sum_add_tsum_nat_add n
  rwa [norm_sub_rev, ← e, add_sub_cancel_left]

lemma lower_eq (f : BoundedJets k E F) {m : ℕ} (hm : m ≤ k) :
    (pack m f.val).val = f.val :=
  val_pack (f.cd.of_le (Nat.cast_le.mpr hm))
    (fun x => (jnorm_mono hm).trans (f.bound x))

/-- Forget some orders. -/
def lower {m : ℕ} (hm : m ≤ k) : BoundedJets k E F →L[ℝ] BoundedJets m E F :=
  ((pack m).comp valₗ).mkContinuous 1 fun f => by
    rw [one_mul]
    change ‖pack m f.val‖ ≤ _
    exact norm_le.mpr fun x => by
      rw [lower_eq f hm]; exact (jnorm_mono hm).trans (f.bound x)

@[simp] lemma lower_val (f : BoundedJets k E F) {m : ℕ} (hm : m ≤ k) :
    (lower hm f).val = f.val :=
  lower_eq f hm

section

variable (f g : BoundedJets (k + 1) E F)

lemma diff : Differentiable ℝ f.val := f.cd.differentiable (by simp)

private lemma fdpack :
    (pack k (fderiv ℝ f.val)).val = fderiv ℝ f.val :=
  val_pack (f.cd.fderiv_right (by simp))
    (fun x => jnorm_fderiv_le.trans (f.bound x))

private def dlin :
    BoundedJets (k + 1) E F →ₗ[ℝ] BoundedJets k E (E →L[ℝ] F) where
  toFun f := pack k (fderiv ℝ f.val)
  map_add' f g := by
    rw [add_val, ← map_add]
    exact congrArg (pack k) (funext fun x => fderiv_add (f.diff x) (g.diff x))
  map_smul' c f := by
    rw [smul_val, RingHom.id_apply, ← map_smul]
    exact congrArg (pack k) (funext fun x => fderiv_const_smul (f.diff x) c)

private lemma dlin_le : ‖dlin f‖ ≤ ‖f‖ :=
  norm_le.mpr fun x => by
    change jnorm _ (pack k _).val _ ≤ ‖f‖
    rw [fdpack]
    exact jnorm_fderiv_le.trans (f.bound x)

/-- Differentiation. -/
def D : BoundedJets (k + 1) E F →L[ℝ] BoundedJets k E (E →L[ℝ] F) :=
  dlin.mkContinuous 1 fun f => by rw [one_mul]; exact dlin_le f

@[simp] lemma D_val : (D f).val = fderiv ℝ f.val := fdpack f

lemma D_le : ‖D f‖ ≤ ‖f‖ := dlin_le f

lemma norm_sub_le (x y : E) : ‖f.val x - f.val y‖ ≤ ‖f‖ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => f.diff z) (fun z _ => by
    rw [← D_val]; exact ((D f).val_le z).trans f.D_le) (Set.mem_univ _) (Set.mem_univ _)

lemma eval_sub_le (x y : E) :
    ‖eval (k := k + 1) (F := F) x - eval y‖ ≤ ‖x - y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => by
    rw [mul_comm]
    exact f.norm_sub_le x y

end

lemma eval_deriv (x : E) :
    HasFDerivAt (eval (k := k + 2) (F := F)) ((eval x).comp D |>.flip) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _)) fun f => ?_
  change ‖f.val y - f.val x - (D f).val x (y - x)‖ ≤ ε * ‖y - x‖ * ‖f‖
  rw [mul_comm _ ‖f‖, ← mul_assoc]
  refine (convex_ball x ε).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => f.diff z) (fun z hz => ?_) (Metric.mem_ball_self hε) hy
  rw [← D_val]
  refine ((D f).norm_sub_le z x).trans (mul_le_mul f.D_le ?_ (norm_nonneg _) (norm_nonneg _))
  rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le

lemma eval_cd :
    ContDiff ℝ k (eval (k := k + 1) (E := E) (F := F)) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact eval_sub_le x y
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ?_, eval_deriv⟩
    have h : ContDiff ℝ k (fun x : E =>
        (eval (F := E →L[ℝ] F) (k := k + 1) x).comp D) :=
      (ih (F := E →L[ℝ] F)).clm_comp contDiff_const
    exact (LinearIsometryEquiv.contDiff (F := E →L[ℝ] BoundedJets (k + 2) E F →L[ℝ] F)
      (ContinuousLinearMap.flipₗᵢ ℝ (BoundedJets (k + 2) E F) E F)).comp h

lemma continuous_val : Continuous (fun z : BoundedJets k E F × E => z.1.val z.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨f, x⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let l := 𝓝 (f, x)
  have h : Tendsto (fun z : BoundedJets k E F × E => ‖z.1 - f‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuous_fst.continuousAt
  have h' : Tendsto (fun z : BoundedJets k E F × E => ‖f.val z.2 - f.val x‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (f.cd.continuous.comp continuous_snd).continuousAt
  have h'' := h.add h'
  rw [add_zero] at h''
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h''
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f.val z.2) _).trans
    (add_le_add_left ((z.1 - f).val_le z.2) _)

lemma cd_val : ContDiff ℝ k (fun z : BoundedJets k E F × E => z.1.val z.2) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_val
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    let f₁ (_ : BoundedJets (k + 1) E F) := eval (k := k + 1) (E := E) (F := F)
    let f₂ (f : BoundedJets (k + 1) E F) := (D f).val
    have h₁ : ContDiff ℝ k ↿f₁ := eval_cd.comp contDiff_snd
    have h₂ : ContDiff ℝ k ↿f₂ :=
      (ih (F := E →L[ℝ] F)).comp ((D.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    refine ⟨fun z => (↿f₁ z).coprod (↿f₂ z), ?_, fun z => ?_⟩
    · let a := ContinuousLinearMap.fst ℝ (BoundedJets (k + 1) E F) E
      let b := ContinuousLinearMap.snd ℝ (BoundedJets (k + 1) E F) E
      change ContDiff ℝ k (fun z => ((↿f₁ z).comp a) + ((↿f₂ z).comp b))
      exact (h₁.clm_comp contDiff_const).add (h₂.clm_comp contDiff_const)
    refine (hasStrictFDerivAt_uncurry_coprod (f := val) (f₁ := f₁) (f₂ := f₂)
      (.of_forall fun _ => (eval _).hasFDerivAt) (.of_forall fun y => ?_)
      h₁.continuous.continuousAt h₂.continuous.continuousAt).hasFDerivAt
    change HasFDerivAt _ ((D y.1).val y.2) _
    rw [D_val]
    exact (y.1.diff y.2).hasFDerivAt

end BoundedJets

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
