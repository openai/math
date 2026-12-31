module

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Calculus with variable ambient space

Jet bounds, standardness, and proximity to standard shadows for variable
normed spaces (e.g. the finite-dimensional spaces of field slots on an
internal ticket). The ambient types go under `Family` as in the notation
`x : Family E` where `E : Hy Type`.

The elementary calculus lemmas largely parallel those for `JetAt`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped FastInstances FastInstances.Normed

section

variable {E F G H : Hy Type}
variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
variable [∀ [UIdx], NormedAddCommGroup G] [∀ [UIdx], NormedSpace ℝ G]
variable [∀ [UIdx], NormedAddCommGroup H] [∀ [UIdx], NormedSpace ℝ H]

structure VJet (b : Budget) (k : Hy ℕ) (A : Hy ℝ) (f : Family (E → F)) (x : Family E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  bound : jnorm k f x ≲[b] A

variable {b : Budget} {j k : Hy ℕ} {A B : Hy ℝ} {f g : Family (E → F)} {x : Family E}

namespace VJet

theorem mono (h : VJet b k A f x) (hA : A ≲[b] B) : VJet b k B f x :=
  ⟨h.cd, h.bound.trans hA⟩

theorem mono_budget {c : Budget} (h : VJet b k A f x) (hb : b ≤ c) : VJet c k A f x :=
  ⟨h.cd, h.bound.mono hb⟩

theorem of_bound (hB : B ≲[b] A)
    (h : Ev (ContDiffAt ℝ k f x ∧ jnorm k f x ≤ B)) : VJet b k A f x :=
  ⟨h.left, (.trans (.of_le (.of_forall (jnorm_nonneg ..)) h.right) hB)⟩

theorem of_le (h : VJet b k A f x) (hj : Ev (j ≤ k)) : VJet b j A f x := by
  apply of_bound h.bound
  filter_upwards [h.cd, hj] with i hi hj
  exact ⟨hi.of_le (by exact_mod_cast hj), jnorm_mono hj⟩

theorem val (h : VJet b k A f x) : ‖f x‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_jnorm ..))) h.bound

theorem iter (h : VJet b k A f x) (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (hj.mono iteratedFDeriv_le_jnorm)) h.bound

theorem congr (h : VJet b k A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : VJet b k A g x := by
  apply of_bound h.bound
  filter_upwards [h.cd, he] with i hi he
  exact ⟨hi.congr_of_eventuallyEq he, (jnorm_congr he).le⟩

theorem congr_point {y : Family E} (h : VJet b k A f x) (he : Ev (x = y)) :
    VJet b k A f y := by
  apply of_bound h.bound
  filter_upwards [h.cd, he] with i hi he
  rw [← he]
  exact ⟨hi, le_rfl⟩

theorem of_iter (h : Ev (ContDiffAt ℝ k f x))
    (hh : ∀ i : Hy ℕ, Ev (i ≤ k) → ‖iteratedFDeriv ℝ i f x‖ ≲[b] A) :
    VJet b k A f x := by
  obtain ⟨C, hb, hp, hC⟩ := b.uniform (· ≤ k) (fun i => ‖iteratedFDeriv ℝ i f x‖)
    (fun _ => A) hh
  refine ⟨h, C, hb, hp, ?_⟩
  filter_upwards [hC] with i hi
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_le_iff.mpr fun j hj => (le_abs_self _).trans (hi _ hj)

theorem of_order_zero (h : Ev (ContDiffAt ℝ 0 f x)) (hv : ‖f x‖ ≲[b] A) :
    VJet b 0 A f x := by
  refine ⟨by simpa only [Nat.cast_zero] using h, ?_⟩
  simpa only [jnorm_zero] using hv

theorem of_hasFDerivAt {g : Family (E → E →L[ℝ] F)} (hg : VJet b k A g x)
    (hv : ‖f x‖ ≲[b] A) (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y)) :
    VJet b (k + 1) A f x := by
  apply of_bound (hv.max hg.bound)
  filter_upwards [hd, hg.cd] with i hd hg
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨g, hd.exists_mem, hg⟩
  · rw [jnorm_succ', jnorm_congr (hd.mono fun _ h => h.fderiv)]

protected theorem fderiv (h : VJet b (k + 1) A f x) : VJet b k A (fderiv ℝ f) x := by
  apply of_bound h.bound
  filter_upwards [h.cd] with i hi
  exact ⟨hi.fderiv_right (Nat.cast_succ k).ge, jnorm_fderiv_le⟩

/-! ## Elementary operations -/

theorem const {c : Family F} (hc : ‖c‖ ≲[b] A) : VJet b k A (fun _ => c) x :=
  of_bound hc (.of_forall ⟨contDiffAt_const, (jnorm_const ..).le⟩)

theorem zero : VJet b k A (fun _ => (0 : F)) x := by
  refine const ?_
  simp only [norm_zero]
  exact .zero

theorem add (hf : VJet b k A f x) (hg : VJet b k A g x) :
    VJet b k A (fun y => f y + g y) x := by
  apply of_bound (hf.bound.add hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.add hg, jnorm_add hf hg⟩

theorem neg (hf : VJet b k A f x) : VJet b k A (fun y => -f y) x := by
  apply of_bound hf.bound
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.neg, jnorm_neg.le⟩

theorem sub (hf : VJet b k A f x) (hg : VJet b k A g x) :
    VJet b k A (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem comp_add_left (a : Family E) (hf : VJet b k A f (a + x)) :
    VJet b k A (fun y => f (a + y)) x := by
  apply of_bound hf.bound
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.comp x (contDiffAt_const.add contDiffAt_id), (jnorm_comp_add_left ..).le⟩

theorem prodMk {g : Family (E → G)} (hf : VJet b k A f x) (hg : VJet b k A g x) :
    VJet b k A (fun y => (f y, g y)) x := by
  apply of_bound (hf.bound.max hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.prodMk hg, (jnorm_prodMk hf hg).le⟩

theorem clm_comp {L : Family (F →L[ℝ] G)} (hf : VJet b k A f x) (hL : ‖L‖ ≲[b] B) :
    VJet b k (B * A) (fun y => L (f y)) x := by
  apply of_bound (hL.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨L.contDiff.comp_contDiffAt x hf, jnorm_clm_comp L hf⟩

open ContinuousLinearMap

theorem clm_apply_const {f : Family (E → F →L[ℝ] G)} {c : Family F}
    (hf : VJet b k A f x) (hc : ‖c‖ ≲[b] B) :
    VJet b k (B * A) (fun y => f y c) x := by
  apply of_bound (hc.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.clm_apply contDiffAt_const, jnorm_clm_apply_const hf c⟩

theorem of_clm {L : Family (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] A) (hv : ‖L x‖ ≲[b] A) :
    VJet b k A (fun y => L y) x := by
  refine (of_hasFDerivAt (k := k) (const hL) hv ?_).of_le (.of_forall (Nat.le_succ _))
  exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt)

protected theorem id (hx : ‖x‖ ≲[b] 1) : VJet b k 1 (fun y => y) x :=
  of_clm (L := ContinuousLinearMap.id ℝ E) (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ContinuousLinearMap.norm_id_le)) hx

theorem const_smul {c : Hy ℝ} (hf : VJet b k A f x) (hc : c ≲[b] B) :
    VJet b k (B * A) (fun y => c • f y) x := by
  apply of_bound (hc.abs.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨contDiffAt_const.smul hf, (jnorm_const_smul c hf).le⟩

theorem comp_left {g : Family (F → G)} (hf : VJet b k 1 f x) (hg : VJet b k A g (f x))
    (hk : b.PowClosed k) : VJet b k A (fun y => g (f y)) x := by
  apply of_bound ((hk.factorial.mul_left hg.bound).mul_right (hk (.max .rfl hf.bound)))
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hg.comp x hf, jnorm_comp hg hf⟩

/-- Like `comp_left`, but we don't need an order-0 bound on `f`. -/
theorem comp_centered {g : Family (F → G)} (hg : VJet b k A g (f x))
    (hf : VJet b k 1 (fun y => f y - f x) x) (hk : b.PowClosed k) :
    VJet b k A (fun y => g (f y)) x := by
  have h : VJet b k A (fun z => g (f x + z)) (f x - f x) :=
    comp_add_left _ (hg.congr_point (.of_forall (by intro; rw [sub_self, add_zero])))
  simpa only [add_sub_cancel] using hf.comp_left h hk

theorem clm_apply {f : Family (E → F →L[ℝ] G)} (hf : VJet b k A f x) (hg : VJet b k B g x)
    (hk : b.PowClosed k) : VJet b k (A * B) (fun y => f y (g y)) x := by
  apply of_bound ((hk.two_pow.mul_left hf.bound).mul hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.clm_apply hg, jnorm_clm_apply hf hg⟩

theorem map (L : Family (F →L[ℝ] G)) (hf : VJet b k A f x) (hL : ‖L‖ ≲[b] 1) :
    VJet b k A (fun y => L (f y)) x := by
  simpa only [one_mul] using hf.clm_comp hL

theorem fst {f : Family (E → F × G)} (hf : VJet b k A f x) :
    VJet b k A (fun y => (f y).1) x :=
  hf.map (.fst ℝ F G) (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (opNorm_le_bound _ zero_le_one fun p => (norm_fst_le p).trans (one_mul _).ge)))

theorem snd {f : Family (E → F × G)} (hf : VJet b k A f x) :
    VJet b k A (fun y => (f y).2) x :=
  hf.map (.snd ℝ F G) (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (opNorm_le_bound _ zero_le_one fun p => (norm_snd_le p).trans (one_mul _).ge)))

theorem smul {f : Family (E → ℝ)} (hf : VJet b k A f x) (hg : VJet b k B g x)
    (hk : b.PowClosed k) : VJet b k (A * B) (fun y => f y • g y) x :=
  without_expected_type
    (hf.map (lsmul ℝ ℝ (E := F)) (.of_le (.of_forall (norm_nonneg _))
      (.of_forall opNorm_lsmul_le))).clm_apply hg hk

theorem comp {g : Family (F → G)} (hg : VJet b k A g (f x)) (hf : VJet b k 1 f x)
    (hk : b.PowClosed k) : VJet b k A (fun y => g (f y)) x :=
  hf.comp_left hg hk

end VJet
end

section Fixed

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {k : Hy ℕ} {A : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

lemma JetAt.vJet (h : JetAt b k A f x) : VJet b k A f x :=
  ⟨h.cd, h.bound⟩

lemma VJet.jetAt (h : VJet b k A f x) : JetAt b k A f x :=
  ⟨h.cd, h.bound⟩

end Fixed

/-! ## Level-standard families -/

noncomputable section
open scoped FilterAll

structure VShape where
  ty : Type
  [add : NormedAddCommGroup ty]
  [smul : NormedSpace ℝ ty]

attribute [instance] VShape.add VShape.smul

abbrev vShape (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := VShape.mk E

abbrev vTag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Σ e : VShape, e.ty :=
  ⟨vShape E, x⟩

abbrev vFTag {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    Σ b : VShape × VShape, b.1.ty → b.2.ty :=
  ⟨(vShape E, vShape F), f⟩

variable {k : ℕ} {E F : Hy Type}
variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
variable {x y : Family E} {f : Family (E → F)}

/-- A level-standard vector in a level-standard space. -/
def VStd (k : ℕ) (x : Family E) : Prop := Std k (vTag x)

/-- A level-standard function between level-standard spaces. -/
def VStdFun (k : ℕ) (f : Family (E → F)) : Prop := Std k (vFTag f)

theorem VStd.tag (h : VStd k x) : Std k (vTag x) := h
theorem VStdFun.tag (h : VStdFun k f) : Std k (vFTag f) := h

section FromBase
variable {Θ : Type*} {θ : Hy Θ} {I J : Θ → Type}
variable [∀ i, NormedAddCommGroup (I i)] [∀ i, NormedSpace ℝ (I i)]
variable [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]

lemma Std.vMap (h : Std k θ) (x : (i : Θ) → I i) : VStd k (x θ) :=
  h.map (fun i => vTag (x i))

lemma Std.vMap_fun (h : Std k θ) (f : (i : Θ) → I i → J i) : VStdFun k (f θ) :=
  h.map (fun i => vFTag (f i))

end FromBase

section Fixed

variable {I J : Type}
variable [NormedAddCommGroup I] [NormedSpace ℝ I]
variable [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {x : Hy I} {f : Hy (I → J)}

lemma Std.vStd (h : Std k x) : VStd k x := h.map vTag

lemma Std.vStdFun (h : Std k f) : VStdFun k f := h.map vFTag

end Fixed

lemma Std.of_map_injective {A B : Type*} [Nonempty A] (f : A → B)
    (hi : Function.Injective f) {x : Hy A} (h : Std k (f x)) : Std k x :=
  (h.map (Function.invFun f)).congr (filter_all _ => Function.leftInverse_invFun hi x)

section Fixed

variable {I J : Type}
variable [NormedAddCommGroup I] [NormedSpace ℝ I]
variable [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {x : Hy I} {f : Hy (I → J)}

lemma VStd.std (h : VStd k x) : Std k x :=
  .of_map_injective vTag (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) h

lemma VStdFun.std (h : VStdFun k f) : Std k f :=
  .of_map_injective vFTag (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) h

end Fixed

lemma Std.sigma_pair {ι : Type*} {A B : ι → Type*}
    {i : Hy ι} {x : Family (A i)} {y : Family (B i)}
    (hx : Std k (Sigma.mk i x)) (hy : Std k (Sigma.mk i y)) :
    Std k (Sigma.mk (β := fun j => A j × B j) i (x,y)) := by
  let z : Hy (Σ i, A i × B i) := ⟨i, x, y⟩
  have : Nonempty (Σ i, A i × B i) := ⟨@z ⟨0⟩⟩
  refine Std.of_map_injective (fun p => (Sigma.mk p.1 p.2.1, Sigma.mk p.1 p.2.2))
    ?_ (hx.map₂ hy Prod.mk)
  rintro ⟨i,x,y⟩ ⟨j,s,t⟩ e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  cases e₁
  cases e₂
  rfl

lemma VStd.shape (hx : VStd k x) : Std k (vShape E) :=
  hx.tag.map Sigma.fst

lemma VStd.norm (hx : VStd k x) : Std k ‖x‖ :=
  hx.tag.map (fun p => ‖p.snd‖)

lemma VStd.prodMk (hx : VStd k x) {y : Family F} (hy : VStd k y) : VStd k (x,y) :=
  hx.tag.map₂ hy.tag fun p q => vTag (p.snd, q.snd)

lemma VStd.norm_sub (hx : VStd k x) (hy : VStd k y) : Std k ‖x - y‖ :=
  (Std.sigma_pair hx.tag hy.tag).map fun p => ‖p.snd.1 - p.snd.2‖

lemma VStdFun.on {α : Type*} (hf : VStdFun k f) (hx : VStd k x)
    (op : ∀ i j : VShape, (i.ty → j.ty) → i.ty → α) :
    Std k (op (vShape E) (vShape F) f x) := by
  have ys : Std k (Sigma.mk (β := fun b : VShape × VShape => b.1.ty) (vShape E, vShape F) x) :=
    hx.tag.map₂ hf.tag fun p q => Sigma.mk (β := fun b : VShape × VShape => b.1.ty) (p.1, q.1.2) p.2
  exact (Std.sigma_pair hf.tag ys).map fun p => op _ _ p.2.1 p.2.2

lemma VStdFun.app (hf : VStdFun k f) (hx : VStd k x) : VStd k (f x) :=
  hf.on hx fun _ _ f x => vTag (f x)

abbrev vPTag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E → Prop) :
    Σ e : VShape, e.ty → Prop :=
  ⟨vShape E, P⟩

/-- A level-standard condition on vectors in a level-standard space. -/
def VStdPred (k : ℕ) (P : Family (E → Prop)) : Prop := Std k (vPTag P)

lemma Std.vMap_pred {Θ : Type*} {θ : Hy Θ} {I : Θ → Type}
    [∀ i, NormedAddCommGroup (I i)] [∀ i, NormedSpace ℝ (I i)]
    (h : Std k θ) (P : (i : Θ) → I i → Prop) :
    VStdPred k (P θ) :=
  h.map fun i => vPTag (P i)

/-! ## Near-standard vectors -/

open Budget

/-- Infinitesimally close to a level-standard vector satisfying the condition. -/
def VWarm (k : ℕ) (P : Family (E → Prop)) (x : Family E) : Prop :=
  ∃ y : Family E, VStd k y ∧ Ev (P y) ∧ ‖x - y‖ ≺[level k] 1

variable {P : Family (E → Prop)}

lemma VStd.test (s : VStd k y) (h : ‖x - y‖ ≺[level k] 1)
    (hp : VStdPred k P) (he : Ev (∀ᶠ z in 𝓝 y, P z)) :
    Ev (P x) := by
  simp only [Metric.eventually_nhds_iff] at he
  rw [Std.ev_exists] at he
  · obtain ⟨ε, sε, hε⟩ := he
    have d := infinitesimal_level_iff.mp h ε sε hε.left
    exact filter_all _ => (¡hε).2 (by simpa [dist_eq_norm] using ¡d)
  · exact (Std.sigma_pair s.tag hp).map fun p ε => 0 < ε ∧ ∀ ⦃z⦄, dist z p.2.1 < ε → p.2.2 z

lemma VStdFun.close (s : VStdFun k f) (sy : VStd k y) (h : ‖x - y‖ ≺[level k] 1)
    (hc : Ev (ContinuousAt f y)) :
    ‖f x - f y‖ ≺[level k] 1 := by
  rw [infinitesimal_level_iff]
  intro ε sε hp
  have hz : Ev (dist (f x) (f y) < ε) := by
    apply sy.test (P := fun z => dist (f z) (f y) < ε) h
    · exact (s.on sy (fun _ _ f y ε => vPTag fun z => dist (f z) (f y) < ε)).app sε
    · exact filter_all _ => (¡hc).eventually (Metric.ball_mem_nhds _ ¡hp)
  simpa only [dist_eq_norm, abs_norm] using hz

namespace VWarm
open SmoothBranching.Extensions

lemma mono {Q : Family (E → Prop)} (h : VWarm k P x) (e : Ev (∀ z, P z → Q z)) :
    VWarm k Q x := by
  obtain ⟨y, s, p, d⟩ := h
  exact ⟨y, s, filter_all _ => (¡e) y ¡p, d⟩

lemma lim (h : VWarm k P x) : ‖x‖ ≲[level k] 1 := by
  obtain ⟨y, s, _, d⟩ := h
  simpa only [sub_add_cancel] using d.bound.norm_add s.norm.level_bound

lemma perturb (h : VWarm k P x) (d : ‖y - x‖ ≺[level k] 1) : VWarm k P y := by
  obtain ⟨z, s, p, r⟩ := h
  exact ⟨z, s, p, d.norm_gap_trans r⟩

lemma prodMk {Q : Family (F → Prop)} {y : Family F} (h : VWarm k P x) (h' : VWarm k Q y) :
    VWarm k (fun z => P z.1 ∧ Q z.2) (x,y) := by
  obtain ⟨u, su, p, d⟩ := h
  obtain ⟨v, sv, q, r⟩ := h'
  exact ⟨(u,v), su.prodMk sv, p.and q, Budget.Bound.trans_strict
    (.norm_of_le (.of_forall (by
      intro
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))) .rfl) (d.add r)⟩

lemma ev {Q : Family (E → Prop)} (h : VWarm k P x) (s : VStdPred k Q)
    (e : Ev (∀ z, P z → ∀ᶠ w in 𝓝 z, Q w)) : Ev (Q x) := by
  obtain ⟨y, sy, p, d⟩ := h
  exact sy.test d s (filter_all _ => (¡e) y ¡p)

lemma image {Q : Family (F → Prop)} (h : VWarm k P x) (s : VStdFun k f)
    (e : Ev (∀ z, P z → Q (f z) ∧ ContinuousAt f z)) : VWarm k Q (f x) := by
  obtain ⟨y, sy, p, d⟩ := h
  exact ⟨f y, s.app sy, filter_all _ => ((¡e) y ¡p).1,
    s.close sy d (filter_all _ => ((¡e) y ¡p).2)⟩

lemma limited (h : VWarm k P x) (s : VStdFun k f)
    (e : Ev (∀ z, P z → ContinuousAt f z)) : ‖f x‖ ≲[level k] 1 :=
  (h.image (Q := fun _ => True) s
    (filter_all _ => fun _ p => ⟨trivial, (¡e) _ p⟩)).lim

lemma vJet {n : Hy ℕ} (h : VWarm k P x) (s : VStdFun k f) (a : Std k n)
    (e : Ev (∀ z, P z → ContDiffAt ℝ n f z)) :
    VJet (level k) n 1 f x := by
  constructor
  · exact h.ev (Q := ContDiffAt ℝ n f)
      (s.tag.map₂ a fun p i => vPTag (ContDiffAt ℝ i p.2))
      (filter_all _ => fun _ p => ((¡e) _ p).eventually (by simp))
  · have b := h.limited (f := jnorm n f)
      (s.tag.map₂ a fun p i => vFTag (jnorm i p.2))
      (filter_all _ => fun _ p => ((¡e) _ p).continuousAt_jnorm)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)] using b

lemma of_compact (s : VStdPred k P) (hc : Ev (IsCompact {x | P x}))
    (hx : Ev (P x)) : VWarm k P x := by
  obtain ⟨a, sa, ha, h⟩ := nearAt_of_isCompact (s := vTag '' {x | P x}) (x := vTag x)
    (Std.map s (fun p => vTag '' {x | p.2 x}))
    (filter_all _ => (¡hc).image (continuous_sigmaMk (σ := VShape.ty) (i := vShape E)))
    (filter_all _ => Set.mem_image_of_mem _ ¡hx)
  have ex : Ev (∃ y, P y ∧ vTag y = a) := ha
  obtain ⟨y, hy⟩ := ev_exists'.mp ex
  have sy : VStd k y := sa.congr (filter_all _ => (¡hy).2.symm)
  refine ⟨y, sy, hy.left, ?_⟩
  rw [infinitesimal_level_iff]
  intro ε sε hp
  have d := h (vTag '' Metric.ball y ε)
    (sy.tag.map₂ sε fun p ε => vTag '' Metric.ball p.2 ε)
    (filter_all _ => by
      dsimp only
      rw [← (¡hy).2]
      have m : IsOpenMap (vTag (E := E)) :=
        (IsOpenEmbedding.sigmaMk (σ := VShape.ty) (i := vShape E)).isOpenMap
      exact (m _ Metric.isOpen_ball).mem_nhds
        (Set.mem_image_of_mem _ (Metric.mem_ball_self ¡hp)))
  exact filter_all _ => by
    obtain ⟨z,hz,e⟩ := ¡d
    rw [eq_of_heq (Sigma.mk.inj e).2] at hz
    simpa only [Metric.mem_ball, dist_eq_norm, abs_norm] using hz

open scoped NNReal

lemma lip (h : VWarm k P x) (s : VStdFun k f)
    (e : Ev (∀ z, P z → ContDiffAt ℝ 1 f z)) (r : ‖x - y‖ ≺[level k] 1) :
    ‖f x - f y‖ ≲[level k] ‖x - y‖ := by
  obtain ⟨z, sz, p, d⟩ := h
  let C : Hy ℝ≥0 := ‖fderiv ℝ f z‖₊ + 1
  have sc : Std k (NNReal.toReal C) := s.on sz fun _ _ f z => ((‖fderiv ℝ f z‖₊ + 1 : ℝ≥0) : ℝ)
  apply Budget.Bound.norm_of_le _ (sc.level_bound.mul_left .rfl)
  apply (sz.prodMk sz).test (x := (x,y)) (P :=
    fun a => ‖f a.1 - f a.2‖ ≤ C * ‖a.1 - a.2‖)
  · exact Budget.Bound.trans_strict (.norm_of_le (.of_forall (by
      intro
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))) .rfl) (d.add (r.norm_gap_symm.norm_gap_trans d))
  · exact s.tag.map₂ sc fun p c => vPTag fun a : _ × _ =>
       ‖p.2 a.1 - p.2 a.2‖ ≤ c * ‖a.1 - a.2‖
  · exact filter_all _ => by
      obtain ⟨t,ht,b⟩ := ((¡e) z ¡p).exists_lipschitzOnWith_of_nnnorm_lt C (lt_add_one _)
      filter_upwards [prod_mem_nhds ht ht] with a ha using b.norm_sub_le ha.1 ha.2

end VWarm
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
