module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Pointwise quantitative jet bounds

Small wrappers around SB's `jnorm`, pairing regularity and the bound for dot notation.
We also give a sharp composition estimate near a translation (factor 1 + O(error)),
for small-step transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching

open Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

structure JBound (k : ℕ) (f : E → F) (x : E) (A : ℝ) : Prop where
  cd : ContDiffAt ℝ k f x
  bound : jnorm k f x ≤ A

namespace JBound
open SmoothBranching.Extensions

variable {k : ℕ} {x : E} {A B : ℝ} {f g : E → F}

lemma mono (h : JBound k f x A) (hab : A ≤ B) : JBound k f x B :=
  ⟨h.cd, h.bound.trans hab⟩

lemma of_le {l : ℕ} (h : JBound k f x A) (hl : l ≤ k) : JBound l f x A :=
  ⟨h.cd.of_le (Nat.cast_le.mpr hl), (jnorm_mono hl).trans h.bound⟩

lemma congr (h : JBound k f x A) (he : g =ᶠ[𝓝 x] f) : JBound k g x A :=
  ⟨h.cd.congr_of_eventuallyEq he, (jnorm_congr he).le.trans h.bound⟩

lemma val (h : JBound k f x A) : ‖f x‖ ≤ A :=
  (norm_le_jnorm ..).trans h.bound

lemma nonneg (h : JBound k f x A) : 0 ≤ A := (norm_nonneg _).trans h.val

lemma own (h : ContDiffAt ℝ k f x) : JBound k f x (jnorm k f x) := ⟨h, le_rfl⟩

lemma const (c : F) : JBound k (fun _ => c) x ‖c‖ :=
  ⟨contDiffAt_const, (jnorm_const ..).le⟩

lemma fst {f : E → F × G} (h : JBound k f x A) : JBound k (fun y => (f y).1) x A :=
  ⟨h.cd.fst, (max_le_iff.mp ((jnorm_prod h.cd).ge.trans h.bound)).1⟩

lemma snd {f : E → F × G} (h : JBound k f x A) : JBound k (fun y => (f y).2) x A :=
  ⟨h.cd.snd, (max_le_iff.mp ((jnorm_prod h.cd).ge.trans h.bound)).2⟩

lemma prodMk {g : E → G} (h : JBound k f x A) (hg : JBound k g x A) :
    JBound k (fun y => (f y, g y)) x A :=
  ⟨h.cd.prodMk hg.cd, (jnorm_prodMk h.cd hg.cd).le.trans (max_le h.bound hg.bound)⟩

lemma add (h : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun y => f y + g y) x (A+B) :=
  ⟨h.cd.add hg.cd, (jnorm_add h.cd hg.cd).trans (add_le_add h.bound hg.bound)⟩

lemma neg (h : JBound k f x A) : JBound k (fun y => -f y) x A :=
  ⟨h.cd.neg, jnorm_neg.le.trans h.bound⟩

lemma sub (h : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun y => f y - g y) x (A+B) :=
  ⟨h.cd.sub hg.cd, (jnorm_sub h.cd hg.cd).trans (add_le_add h.bound hg.bound)⟩

lemma scale (h : JBound k f x A) {c : ℝ} (hc : 0 ≤ c) :
    JBound k (fun y => c • f y) x (c*A) :=
  ⟨h.cd.const_smul c, (jnorm_const_smul c h.cd).le.trans (by
    rw [Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.bound hc)⟩

lemma clm (h : JBound k f x A) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) :
    JBound k (fun y => L (f y)) x A :=
  ⟨L.contDiff.contDiffAt.comp x h.cd, (jnorm_clm_comp_of_le_one L h.cd hL).trans h.bound⟩

lemma bilinear {g : E → G} (h : JBound k f x A) (hg : JBound k g x B)
    (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1) :
    JBound k (fun y => L (f y) (g y)) x (2^k * A * B) :=
  ⟨(h.clm L hL).cd.clm_apply hg.cd, (jnorm_bilinear_of_le_one L hL h.cd hg.cd).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h.bound (by positivity)) hg.bound
      (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg))⟩

lemma clm_apply {f : E → G →L[ℝ] F} {g : E → G} (h : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun y => f y (g y)) x (2^k * A * B) :=
  h.bilinear hg (ContinuousLinearMap.id ..) (ContinuousLinearMap.norm_id_le ..)

lemma clm_comp {f : E → G →L[ℝ] F} {g : E → H →L[ℝ] G} (h : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun y => (f y).comp (g y)) x (2^k * A * B) :=
  h.bilinear hg (ContinuousLinearMap.compL ..) (ContinuousLinearMap.norm_compL_le ..)

lemma der (h : JBound (k+1) f x A) : JBound k (fderiv ℝ f) x A :=
  ⟨h.cd.fderiv_right (by rw [Nat.cast_add_one]), jnorm_fderiv_le.trans h.bound⟩

lemma comp {g : F → G} (hg : JBound k g (f x) A) (h : JBound k f x B) :
    JBound k (fun y => g (f y)) x (jetFactor k B * A) :=
  ⟨hg.cd.comp x h.cd, (jnorm_comp_bound hg.cd h.cd h.bound).trans
    (mul_le_mul_of_nonneg_left hg.bound (jetFactor_pos ..).le)⟩

lemma comp_center {g : F → G} (hg : JBound k g (f x) A)
    (a : F) (h : JBound k (fun y => f y - a) x B) :
    JBound k (fun y => g (f y)) x (jetFactor k B * A) := by
  have hd : ContDiffAt ℝ k f x := by
    simpa only [sub_add_cancel] using h.cd.add (contDiffAt_const (c := a))
  exact ⟨hg.cd.comp x hd, (jnorm_comp_center hg.cd hd h.bound).trans
    (mul_le_mul_of_nonneg_left hg.bound (jetFactor_pos ..).le)⟩

lemma subtract : JBound k (fun y => y - x) x 1 := by
  refine ⟨contDiffAt_id.sub contDiffAt_const, ?_⟩
  have hz : ‖x-x‖ ≤ 1 := by simp
  cases k with
  | zero => exact jnorm_zero.le.trans hz
  | succ k =>
    rw [jnorm_succ']
    refine max_le hz ?_
    have : fderiv ℝ (fun y => y - x) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun y => (fderiv_sub_const (f := id) x).trans (fderiv_id (x := y))
    rw [this, jnorm_const]
    exact ContinuousLinearMap.norm_id_le ..

lemma comp_graph {g : E × F → G} (hg : JBound k g (x, f x) A) (h : JBound k f x 1) :
    JBound k (fun y => g (y, f y)) x (jetFactor k 1 * A) := by
  refine comp_center (f := fun y => (y, f y)) hg (x, 0) ?_
  exact (subtract.prodMk h).congr (.of_forall fun y => Prod.ext rfl (sub_zero _))

lemma exists_bound {s : Set E} (hc : IsCompact s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, JBound k f x C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (fun x hx => (hf x hx).continuousAt_jnorm.continuousWithinAt)
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun x hx =>
    ⟨hf x hx, (le_abs_self _).trans ((hC x hx).trans (le_max_left ..))⟩⟩

universe u

/-- Sharp loss near translations. -/
lemma comp_shift_estimate (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {g : E → E} {x : E} (a : E) {A ε : ℝ},
      JBound k g x ε → ε ≤ 1 → JBound k f (x + g x + a) A →
      JBound k (fun y => f (y + g y + a)) x (A + C * ε * A) := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro F _ _ f g x a A ε hg _ hf
    refine ⟨hf.cd.comp x ((contDiffAt_id.add hg.cd).add contDiffAt_const), ?_⟩
    rw [jnorm_zero]
    exact hf.val.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg zero_le_one hg.nonneg) hf.nonneg))
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨C + 2^k * (1+C), by positivity, ?_⟩
    intro F _ _ f g x a A ε hg hε hf
    let G y := y + g y + a
    have hg' : ContDiffAt ℝ ↑(k+1 : ℕ) G x :=
      (contDiffAt_id.add hg.cd).add contDiffAt_const

    have e : fderiv ℝ (f ∘ G) =ᶠ[𝓝 x] fun y =>
        fderiv ℝ f (G y) + (fderiv ℝ f (G y)).comp (fderiv ℝ g y) := by
      have hn : (↑(k+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
      filter_upwards [hg'.continuousAt.eventually (hf.cd.eventually (by simp)),
        hg.cd.eventually (by simp)] with y hy hy'
      have hGy : HasFDerivAt G (ContinuousLinearMap.id ℝ E + fderiv ℝ g y) y :=
        ((hasFDerivAt_id y).add (hy'.differentiableAt hn).hasFDerivAt).add_const a
      have := ((hy.differentiableAt hn).hasFDerivAt.comp y hGy).fderiv
      rwa [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id] at this
    have h := ih a (hg.of_le k.le_succ) hε hf.der
    refine ⟨hf.cd.comp x hg', ?_⟩
    rw [jnorm_succ']
    have hA := hf.nonneg
    have h0 := hg.nonneg
    refine max_le (hf.val.trans (le_add_of_nonneg_right (by positivity))) ?_
    refine ((h.add (h.clm_comp hg.der)).congr e).bound.trans ?_
    calc
      _ ≤ A + C * ε * A + 2^k * (A + C * 1 * A) * ε :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hC.le)
            hA)) (by positivity)) h0)
      _ = _ := by ring

end JBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
