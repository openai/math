module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A mixed Hamiltonian action identity

Cd4. Take a Hamilton trajectory Y = (X,P) in a family, with H 1-homogeneous in
momentum. Primes denote trajectory time, a,b denote family variations. Then
`(P · X_a)' = H_a`, differentiating H at fixed position and momentum. At
mixed order we have for E := (P · X_a)_b
```
E' = H_ab + D H_a [Y_b]
(E + P_a · X_b)' = Hess H [(a,0,P_a), (b,0,P_b)] - H_XX [X_a,X_b].
```
The second identity avoids spatial derivatives of variations of H. We'll
use it to obtain a symmetric expression in the leading wave amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open Bichar _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def δ (a : E) (f : E → F) (x : E) : F := fderiv ℝ f x a

def Hess (f : E → F) (x : E) := fderiv ℝ (fderiv ℝ f) x

variable {f : E → F} {x : E}

lemma δ_congr {g : E → F} (h : f =ᶠ[𝓝 x] g) (a : E) :
    δ a f x = δ a g x := by rw [δ, δ, h.fderiv_eq]

lemma δ_cd {k : ℕ∞ω} (h : ContDiffAt ℝ (k+1) f x) (a : E) :
    ContDiffAt ℝ k (δ a f) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma δδ (h : ContDiffAt ℝ 2 f x) (a b : E) :
    δ a (δ b f) x = Hess f x a b := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 from le_rfl)).differentiableAt one_ne_zero
  have := DFunLike.congr_fun (h₁.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv a
  simpa using! this

lemma Hess_symm (h : ContDiffAt ℝ 2 f x) (a b : E) :
    Hess f x a b = Hess f x b a :=
  h.isSymmSndFDerivAt (by simp) a b

lemma δ_comm (h : ContDiffAt ℝ 2 f x) (a b : E) :
    δ a (δ b f) x = δ b (δ a f) x := by rw [δδ h, Hess_symm h, δδ h]

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {Y Z : E → Phase}

lemma δ_taut (hy : DifferentiableAt ℝ Y x) (hz : DifferentiableAt ℝ Z x) (a : E) :
    δ a (fun x => tautB (Y x) (Z x)) x =
      tautB (Y x) (δ a Z x) + tautB (δ a Y x) (Z x) :=
  DFunLike.congr_fun ((tautB.hasFDerivAt.comp x hy.hasFDerivAt).clm_apply hz.hasFDerivAt).fderiv a

def act (Y : E → Phase) (a : E) (x : E) := tautB (Y x) (δ a Y x)

lemma act_cd {k : ℕ∞ω} (hy : ContDiffAt ℝ (k+1) Y x) (a) :
    ContDiffAt ℝ k (act Y a) x :=
  (tautB.contDiff.comp_contDiffAt x (hy.of_le le_self_add)).clm_apply (δ_cd hy a)

lemma δ_act (hy : ContDiffAt ℝ 2 Y x) (a b) :
    δ b (act Y a) x = tautB (Y x) (δ b (δ a Y) x) + tautB (δ b Y x) (δ a Y x) :=
  δ_taut (hy.differentiableAt (by simp)) ((δ_cd hy a).differentiableAt one_ne_zero) b

lemma δ_act_skew (hy : ContDiffAt ℝ 2 Y x) (a b) :
    δ b (act Y a) x = δ a (act Y b) x + dtautB (δ b Y x) (δ a Y x) := by
  rw [δ_act hy, δ_act hy, δ_comm hy, ← dtaut_eq, dtaut, taut_eq, taut_eq]
  abel

lemma δ_path {f : E × Phase → ℝ}
    (hy : DifferentiableAt ℝ Y x) (hf : DifferentiableAt ℝ f (x,Y x)) (a : E) :
    δ a (fun x => f (x, Y x)) x = δ (a, δ a Y x) f (x,Y x) :=
  DFunLike.congr_fun ((hf.hasFDerivAt.comp (f := fun x => (x,Y x)) x
    ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)).fderiv) a

structure Plays (Y : E → Phase) (H : E × Phase → ℝ) (τ x : E) : Prop where
  trajectory : ContDiffAt ℝ 3 Y x
  ham : ContDiffAt ℝ 2 H (x, Y x)
  solves : ∀ᶠ y in 𝓝 x, act Y τ y = H (y, Y y) ∧
    ∀ v, δ (0,v) H (y, Y y) = dtautB v (δ τ Y y)

namespace Plays

variable {H : E × Phase → ℝ} {τ : E} (h : Plays Y H τ x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, Plays Y H τ y := by
  filter_upwards [h.trajectory.eventually (by simp), h.solves.eventually_nhds,
    (continuousAt_id.prodMk h.trajectory.continuousAt).eventually (h.ham.eventually (by simp))]
    with y h₁ h₂ h₃
  exact ⟨h₁,h₃,h₂⟩

lemma first (a) : δ τ (act Y a) x = δ (a,0) H (x,Y x) := by
  have he : act Y τ =ᶠ[𝓝 x] fun x => H (x,Y x) := h.solves.mono fun _ => And.left
  rw [δ_act_skew (h.trajectory.of_le (by decide)), δ_congr he,
    δ_path (h.trajectory.differentiableAt (by decide)) (h.ham.differentiableAt (by decide))]
  rw [← dtaut_eq, dtaut_skew, dtaut_eq, ← h.solves.self_of_nhds.2]
  simp only [δ, ← sub_eq_add_neg, ← map_sub]
  simp

lemma second (a b) :
    δ τ (δ b (act Y a)) x = Hess H (x,Y x) (b,δ b Y x) (a,0) := by
  have e : δ τ (act Y a) =ᶠ[𝓝 x] fun x => δ (a,0) H (x,Y x) :=
    h.eventually.mono fun _ h => h.first a
  rw [δ_comm (act_cd h.trajectory _), δ_congr e,
    δ_path (h.trajectory.differentiableAt (by decide))
      ((δ_cd h.ham _).differentiableAt one_ne_zero), δδ h.ham]

lemma linearized (a v) :
    dtautB v (δ τ (δ a Y) x) = Hess H (x,Y x) (a,δ a Y x) (0,v) := by
  have e : dtautB v ∘ δ τ Y =ᶠ[𝓝 x] fun x => δ (0,v) H (x,Y x) :=
    h.solves.mono fun _ h => (h.2 v).symm
  have hd := δ_congr e a
  rw [δ_path (h.trajectory.differentiableAt (by decide))
      ((δ_cd h.ham _).differentiableAt one_ne_zero), δδ h.ham] at hd
  have hy₂ : ContDiffAt ℝ 2 Y x := h.trajectory.of_le (by decide)
  rw [δ_comm hy₂, ← hd]
  exact (DFunLike.congr_fun ((dtautB v).hasFDerivAt.comp x
    ((δ_cd hy₂ τ).differentiableAt one_ne_zero).hasFDerivAt).fderiv a).symm

lemma symmetric (a b) :
    δ τ (δ b (act Y a)) x + δ τ (fun x => tautB (δ a Y x) (δ b Y x)) x =
    Hess H (x,Y x) (a, 0, (δ a Y x).2) (b, 0, (δ b Y x).2) -
      Hess H (x,Y x) (0, (δ a Y x).1, 0) (0, (δ b Y x).1, 0) := by
  have hy₂ : ContDiffAt ℝ 2 Y x := h.trajectory.of_le (by decide)
  have hd (d) := (δ_cd hy₂ d).differentiableAt one_ne_zero
  have hd₁ (v w : Phase) : tautB v w = dtautB (0,v.2) w := by
    simp [← dtaut_eq, ← taut_eq, dtaut, taut]
  have hd₂ (v w : Phase) : tautB v w = -dtautB (w.1,0) v := by
    simp [← dtaut_eq, ← taut_eq, dtaut, taut]
  rw [h.second, δ_taut (hd a) (hd b), hd₁, hd₂, h.linearized, h.linearized,
    ← add_assoc, ← map_add]
  simp

  have e (d : E) (v : Phase) :
      (d,v) = (d,0,v.2) + ((0,v.1,0) : E × Phase) := by simp
  rw [Hess_symm h.ham, e b (δ b Y x), e a (δ a Y x), map_add, map_add, add_apply]
  abel

end Plays
end

/-! ## Recovering trajectory variations by action -/

open ContinuousLinearMap

abbrev DualP := Phase →L[ℝ] ℝ

def untaut : DualP →L[ℝ] Phase :=
  have e (v : Phase) : DualP →L[ℝ] ℝ := apply ℝ ℝ v
  (ContinuousLinearMap.pi fun i => e (0, Pi.single i 1)).prod
    (ContinuousLinearMap.pi fun i => -e (Pi.single i 1, 0))

lemma untaut_dtaut {A : DualP} {w : Phase} (h : ∀ v, A v = dtaut v w) :
    untaut A = w := by
  ext i
  · change A (0, Pi.single i 1) = _
    rw [h]
    simp [dtaut, taut]
  · change -A (Pi.single i 1,0) = _
    rw [h]
    simp [dtaut, taut]

/-- Recover variation given derivative covector of the action. -/
def recover (D : Phase →L[ℝ] Phase) : DualP →L[ℝ] Phase := D.comp untaut

lemma recover_apply {g : Met} {s t : ℝ} {z : Phase} (h : Lives g s z t)
    {A : DualP} {w : Phase} (e : ∀ v, A v = dtaut (phaseD (ray g) s z t v) w) :
    recover (phaseD (ray g) s z t) A = w := by
  have id := h.rev.comp_phaseD (lives_refl h.finish)
  rw [h.comp (lives_refl h.start), ray_self, phaseD_self] at id
  obtain ⟨p,rfl⟩ : ∃ p, phaseD (ray g) s z t p = w :=
    ⟨_, DFunLike.congr_fun id w⟩
  rw [recover, comp_apply, untaut_dtaut (fun v => (e v).trans (h.symplectic v p))]

abbrev Inputs (A : Type*) := A × Phase × ℝ

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable (G : A → Met) (s : ℝ)

def orbit (x : Inputs A) : Phase := ray (G x.1) s x.2.1 x.2.2

def stage (x : Inputs A × Phase) : ℝ :=
  ham (G x.1.1 (tx x.1.2.2 x.2.1)) x.2.2

structure Valid (a : A) (z : Phase) (t : ℝ) : Prop where
  lives : Lives (G a) s z t
  along : Along (G a) s z t (fun w => FamilyAt 4 G (a,w))

namespace Valid
variable {G s} {t : ℝ} {a : A} {z : Phase}

lemma sub (h : Valid G s a z t) {u} (hu : u ∈ uIcc s t) : Valid G s a z u :=
  ⟨h.lives.sub hu, h.along.sub hu⟩

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
variable [CompleteSpace A]

lemma cd (h : Valid G s a z t) : ContDiffAt ℝ 3 (orbit G s) (a,z,t) :=
  (h.lives.cd_param (by decide) (by decide) h.along).comp (a,z,t)
    (f := fun x => (x.1,s,x.2.1,x.2.2)) (contDiffAt_fst.prodMk
      (contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)))

lemma eventually_lives (h : Valid G s a z t) :
    ∀ᶠ x in 𝓝 (a,z,t), Lives (G x.1) s x.2.1 x.2.2 := by
  have hg := h.lives.eventually_param fun u hu =>
    ⟨(h.along u hu).cd.of_le (by decide), (h.along u hu).sliced_near⟩
  have ht : Continuous (fun x : Inputs A => (x.1,s,x.2.1,x.2.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))
  exact (ht.tendsto (a,z,t)).eventually hg

lemma eventually (h : Valid G s a z t) :
    ∀ᶠ x in 𝓝 (a,z,t), Valid G s x.1 x.2.1 x.2.2 := by
  have ha : ∀ᶠ x in 𝓝 (a,z,t),
      Along (G x.1) s x.2.1 x.2.2 (fun w => FamilyAt 4 G (x.1,w)) := by
    refine Evolution.eventually_uIcc tendsto_const_nhds
      (continuous_snd.snd.tendsto (a,z,t)) fun u hu => ?_
    have ha := (continuous_fst.tendsto (a,z,t)).comp (tendsto_fst (g := 𝓝 u))
    have hz := (continuous_snd.fst.tendsto (a,z,t)).comp (tendsto_fst (g := 𝓝 u))
    have hy := ((h.sub hu).cd.continuousAt.tendsto.comp
      (ha.prodMk_nhds (hz.prodMk_nhds tendsto_snd))).fst_nhds
    have he := ((txCLE 3).continuous.tendsto _).comp (tendsto_snd.prodMk_nhds hy)
    have hc := h.along u hu
    exact (ha.prodMk_nhds he).eventually <| (hc.cd.eventually (by decide)).mp <|
      hc.sliced_near.eventually_nhds.mono fun _ hs hd => ⟨hd, hs⟩
  exact (h.eventually_lives.and ha).mono fun _ e => ⟨e.1,e.2⟩

lemma differentiable (h : Valid G s a z t) : DifferentiableAt ℝ (orbit G s) (a,z,t) :=
  h.cd.differentiableAt (by decide)

lemma orbital (h : Valid G s a z t) (v) :
    δ (0,v,0) (orbit G s) (a,z,t) = phaseD (ray (G a)) s z t v := by
  have e := (phaseD_deriv h.lives.cd1).unique
    (h.differentiable.hasFDerivAt.comp (f := fun z => (a,z,t)) z
      ((hasFDerivAt_const a z).prodMk ((hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))))
  exact DFunLike.congr_fun e.symm v

lemma contact (h : Valid G s a z t) (v) :
    act (orbit G s) (0,v,0) (a,z,t) = taut z v := by
  rw [act, h.orbital]
  exact h.lives.taut_ray v

lemma recover_act (h : Valid G s a z t) (b) :
    recover (phaseD (ray (G a)) s z t)
      (fderiv ℝ (fun y => act (orbit G s) (b,0,0) (a,y,t)) z)
      = δ (b,0,0) (orbit G s) (a,z,t) := by
  have hd (v) := ((act_cd (k := 2) h.cd v).differentiableAt (by decide)).hasFDerivAt
  refine recover_apply h.lives fun v => ?_
  refine Eq.trans (DFunLike.congr_fun (((hd (b,0,0)).comp (f := fun y => (a,y,t)) z
    ((hasFDerivAt_const a z).prodMk ((hasFDerivAt_id z).prodMk
      (hasFDerivAt_const t z)))).fderiv) v) ?_
  have he : ∀ᶠ c in 𝓝 a, Valid G s c z t :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.eventually
  have hz : δ (b,0,0) (act (orbit G s) (0,v,0)) (a,z,t) = 0 :=
    DFunLike.congr_fun (((hd (0,v,0)).comp (f := fun c => (c,z,t)) a
      ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (z,t) a))).unique
        ((hasFDerivAt_const (taut z v) a).congr_of_eventuallyEq
          (he.mono fun _ hc => hc.contact v))) b
  change δ (0,v,0) (act (orbit G s) (b,0,0)) (a,z,t) = _
  rw [δ_act_skew (h.cd.of_le (by decide)), hz, zero_add, h.orbital, dtaut_eq]

lemma time (h : Valid G s a z t) :
    δ (0,0,1) (orbit G s) (a,z,t) = field (G a) (t, orbit G s (a,z,t)) :=
  (h.differentiable.hasFDerivAt.comp_hasDerivAt (f := fun r => (a,z,r)) t
    ((hasDerivAt_const t a).prodMk ((hasDerivAt_const t z).prodMk
      (hasDerivAt_id t)))).unique h.lives.deriv

omit [CompleteSpace A] in
lemma stage_cd (h : Valid G s a z t) :
    ContDiffAt ℝ 2 (stage G) ((a,z,t),orbit G s (a,z,t)) := by
  have hg := h.along.finish.cd.of_le (by decide : (2:ℕ∞ω) ≤ 4)
  exact (cd_ham h.lives.finish.1.sliced h.lives.finish.2).comp ((a,z,t),orbit G s (a,z,t))
    (f := fun x => (G x.1.1 (tx x.1.2.2 x.2.1),x.2.2))
    ((hg.comp ((a,z,t),orbit G s (a,z,t)) (f := fun x => (x.1.1,tx x.1.2.2 x.2.1))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.snd.tx contDiffAt_snd.fst))).prodMk
        contDiffAt_snd.snd)

private lemma field_ham {g : Met} {w : Phase}
    (hg : Regular g (tx t w.1)) (hp : w.2 ≠ 0) (v) :
    fderiv ℝ (fun y => ham (g (tx t y.1)) y.2) w v = dtautB v (field g (t,w)) := by
  have hx := (txCLE 3).hasFDerivAt.comp w (f := fun y : Phase => (t,y.1))
    ((hasFDerivAt_const t w).prodMk hasFDerivAt_fst)
  have h := (hg.cd.differentiableAt (by decide)).hasFDerivAt.comp w hx
  have hs := hx.continuousAt.eventually hg.eventually
  refine (fderiv_ham_apply h.differentiableAt differentiableAt_snd
    (hs.mono fun _ hk => hk.sliced) hp v).trans ?_
  erw [h.fderiv, fderiv_snd, ← dtaut_eq]
  change _ = _ - force g (tx t w.1) w.2 ⬝ᵥ v.1
  rw [hg.force hp, sub_neg_eq_add, add_comm]
  rfl

lemma plays (h : Valid G s a z t) :
    Plays (orbit G s) (stage G) (0,0,1) (a,z,t) := by
  refine ⟨h.cd, h.stage_cd, h.eventually.mono ?_⟩
  rintro ⟨c,v,r⟩ hc
  constructor
  · rw [act, hc.time]
    exact dot_vel hc.lives.finish.1.sliced hc.lives.finish.2
  · intro w
    rw [hc.time, δ, prod_right (hc.stage_cd.differentiableAt (by decide))]
    exact field_ham hc.lives.finish.1 hc.lives.finish.2 w

lemma start_var (h : Valid G s a z s) (b) :
    δ (b,0,0) (orbit G s) (a,z,s) = 0 :=
  DFunLike.congr_fun ((h.differentiable.hasFDerivAt.comp (f := fun c => (c,z,s)) a
    ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (z,s) a))).unique
      ((hasFDerivAt_const z a).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => ray_self ..))) b

lemma start (h : Valid G s a z s) (b) : act (orbit G s) (b,0,0) (a,z,s) = 0 := by
  rw [act, h.start_var, map_zero]

lemma start_mix (h : Valid G s a z s) (b c) :
    δ (b,0,0) (act (orbit G s) (c,0,0)) (a,z,s) = 0 := by
  have he : ∀ᶠ a' in 𝓝 a, Valid G s a' z s :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.eventually
  have hd := ((act_cd (k := 2) h.cd (c,0,0)).differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun ((hd.comp (f := fun c => (c,z,s)) a
    ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (z,s) a))).unique
      ((hasFDerivAt_const 0 a).congr_of_eventuallyEq
        (he.mono fun _ hc => hc.start _))) b

end Valid
end

/-! ## Integrated form on a window -/

structure Inset (s t c d : ℝ) (χ : ℝ → ℝ) : Prop where
  left : c ∈ uIcc s t
  right : d ∈ uIcc s t
  cd : ContDiff ℝ ∞ χ
  early {u} : u ∈ uIcc s c → χ =ᶠ[𝓝 u] 0
  late {u} : u ∈ uIcc d t → χ =ᶠ[𝓝 u] 0

namespace Inset
variable {s t c d : ℝ} {χ : ℝ → ℝ} (h : Inset s t c d χ)
include h

lemma sub : uIcc c d ⊆ uIcc s t := uIcc_subset_uIcc h.left h.right

lemma fund (J : ℝ → ℝ) (hJ : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 J u)
    (hstart : J s = 0)
    (hz : ∀ u ∈ uIcc s t, χ =ᶠ[𝓝 u] 0 → deriv J u = 0)
    (L : ℝ → ℝ) (hL : ∀ u ∈ uIcc c d, deriv J u = L u) :
    (∀ u ∈ uIcc c d, J u = ∫ v in c..u, L v) ∧
      J t = ∫ v in c..d, L v := by
  have hf {a b} (hs : uIcc a b ⊆ uIcc s t) :
      J b - J a = ∫ v in a..b, deriv J v :=
    (intervalIntegral.integral_deriv_eq_sub' J rfl
      (fun x hx => (hJ x (hs hx)).differentiableAt one_ne_zero)
      (fun x hx => (δ_cd (k := 0) (hJ x (hs hx)) 1).continuousAt.continuousWithinAt)).symm
  have he {a b} (hs : uIcc a b ⊆ uIcc s t)
      (hc : ∀ u ∈ uIcc a b, χ =ᶠ[𝓝 u] 0) : J b = J a :=
    sub_eq_zero.mp <| (hf hs).trans <|
      (intervalIntegral.integral_congr (g := fun _ => 0)
        (fun x hx => hz x (hs hx) (hc x hx))).trans (by simp)
  have main (u) (hu : u ∈ uIcc c d) : J u = ∫ v in c..u, L v := by
    have hs := uIcc_subset_uIcc_left hu
    have hc := he (uIcc_subset_uIcc_left h.left) (fun _ => h.early)
    rw [← sub_zero (J u), ← hstart, ← hc, hf (hs.trans h.sub)]
    exact intervalIntegral.integral_congr fun x hx => hL x (hs hx)
  exact ⟨main, (he (uIcc_subset_uIcc_right h.right) (fun _ => h.late)).trans
    (main d right_mem_uIcc)⟩

end Inset

/-- The symmetric integrand. -/
def sym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → Phase) (H : E × Phase → ℝ) (a b x : E) :=
  Hess H (x,Y x) (a,0,(δ a Y x).2) (b,0,(δ b Y x).2) -
  Hess H (x,Y x) (0,(δ a Y x).1,0) (0,(δ b Y x).1,0)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {s t c d : ℝ} {χ : ℝ → ℝ} {G : A → Met} {p : A} {z : Phase}

def axis (a : A) : Inputs A := (a,0,0)

/-- Activation of a parameter variation only deep in the window. -/
def Windowed (G : A → Met) (s : ℝ) (p : A) (z : Phase) (t : ℝ)
    (χ : ℝ → ℝ) (a : A) :=
  ∀ u ∈ uIcc s t, χ u ≠ 1 →
    δ (axis a,0) (stage G) =ᶠ[𝓝 ((p,z,u),orbit G s (p,z,u))] 0

def single (G : A → Met) (s : ℝ) (a : A) := act (orbit G s) (axis a)
def first (G : A → Met) (s : ℝ) (a : A) := δ (axis a) (orbit G s)
def second (G : A → Met) (s : ℝ) (a b : A) := δ (axis b) (first G s a)

private lemma cd1 {f : Inputs A → ℝ} {u} (h : ContDiffAt ℝ 1 f (p,z,u)) :
    ContDiffAt ℝ 1 (fun r => f (p,z,r)) u :=
  h.comp u (f := fun r => (p,z,r)) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

private lemma time1 {f : Inputs A → ℝ} {u} (h : ContDiffAt ℝ 1 f (p,z,u)) :
    HasDerivAt (fun r => f (p,z,r)) (δ (0,0,1) f (p,z,u)) u :=
  (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u (f := fun r => (p,z,r))
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))

namespace Valid
variable [CompleteSpace A] (h : Valid G s p z t) {a : A}
include h

lemma single_formula (hi : Inset s t c d χ) (hw : Windowed G s p z t χ a)
    (L : ℝ → ℝ)
    (hm : ∀ u ∈ uIcc c d, δ (axis a,0) (stage G) ((p,z,u),orbit G s (p,z,u)) = L u) :
    (∀ u ∈ uIcc c d, single G s a (p,z,u) = ∫ v in c..u, L v) ∧
      single G s a (p,z,t) = ∫ v in c..d, L v := by
  have hc {u} (hu : u ∈ uIcc s t) : ContDiffAt ℝ 1 (act (orbit G s) (axis a)) (p,z,u) :=
    act_cd ((h.sub hu).cd.of_le (by decide)) _
  refine hi.fund _ (fun _ hu => cd1 (hc hu)) ((h.sub left_mem_uIcc).start a) ?_ L ?_
  · intro u hu hz
    rw [(time1 (hc hu)).deriv, (h.sub hu).plays.first]
    exact (hw u hu (hz.self_of_nhds.trans_ne zero_ne_one)).self_of_nhds
  · intro u hu
    rw [(time1 (hc (hi.sub hu))).deriv, (h.sub (hi.sub hu)).plays.first, hm u hu]

lemma mixed_formula (hi : Inset s t c d χ) (hw : Windowed G s p z t χ a)
    (b) (L : ℝ → ℝ)
    (hm : ∀ u ∈ uIcc c d,
      χ u * sym (orbit G s) (stage G) (axis a) (axis b) (p,z,u) +
        deriv χ u * tautB (first G s a (p,z,u)) (first G s b (p,z,u)) = L u) :
    tautB (orbit G s (p,z,t)) (second G s a b (p,z,t)) +
      tautB (first G s b (p,z,t)) (first G s a (p,z,t)) = ∫ v in c..d, L v := by
  let E := δ (axis b) (act (orbit G s) (axis a))
  let F x := tautB (δ (axis a) (orbit G s) x) (δ (axis b) (orbit G s) x)
  let J (u : ℝ) := E (p,z,u) + χ u * F (p,z,u)
  have he {u} (hu : u ∈ uIcc s t) : ContDiffAt ℝ 1 E (p,z,u) :=
    δ_cd (act_cd (h.sub hu).cd _) _
  have hf {u} (hu : u ∈ uIcc s t) : ContDiffAt ℝ 1 F (p,z,u) := by
    have hd : ContDiffAt ℝ 2 (orbit G s) (p,z,u) := (h.sub hu).cd.of_le (by decide)
    exact (tautB.contDiff.comp_contDiffAt _ (δ_cd hd _)).clm_apply (δ_cd hd _)
  have hj {u} (hu : u ∈ uIcc s t) : ContDiffAt ℝ 1 J u :=
    (cd1 (he hu)).add ((hi.cd.contDiffAt.of_le (by simp)).mul (cd1 (hf hu)))
  have hd {u} (hu : u ∈ uIcc s t) :
      deriv J u = χ u * sym (orbit G s) (stage G) (axis a) (axis b) (p,z,u) +
        deriv χ u * F (p,z,u) := by
    refine ((time1 (he hu)).add (((hi.cd.differentiable (by simp)) u).hasDerivAt.mul
      (time1 (hf hu)))).deriv.trans ?_
    have hs : δ (0,0,1) E (p,z,u) + δ (0,0,1) F (p,z,u) =
        sym (orbit G s) (stage G) (axis a) (axis b) (p,z,u) :=
      (h.sub hu).plays.symmetric _ _
    rw [← hs]
    by_cases hz : χ u = 1
    · rw [hz, one_mul, one_mul]
      abel
    have h0 : δ (0,0,1) E (p,z,u) = 0 := by
      unfold E
      rw [(h.sub hu).plays.second,
        ← δδ (h.sub hu).stage_cd, δ_congr (hw u hu hz)]
      simp [δ]
    rw [h0, zero_add, zero_add, add_comm]
  have hs : J s = 0 := by
    have h0 : E (p,z,s) = 0 := (h.sub left_mem_uIcc).start_mix _ _
    have hz : χ s = 0 := (hi.early left_mem_uIcc).self_of_nhds
    simp [J,h0,hz]
  have ht : J t = E (p,z,t) := by
    have hz : χ t = 0 := (hi.late right_mem_uIcc).self_of_nhds
    simp [J,hz]
  refine (δ_act (h.cd.of_le (by decide)) (axis a) (axis b)).symm.trans <| ht.symm.trans <|
    (hi.fund J (fun _ => hj) hs ?_ L (fun u hu => (hd (hi.sub hu)).trans (hm u hu))).2
  intro u hu hz
  rw [hd hu, hz.deriv_eq, hz.self_of_nhds]
  simp

end Valid

/-! ## Comparing through one parameter derivative -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

lemma Valid.single_eq_action [CompleteSpace A] (h : Valid G s p z t) (a) :
    single G s a (p,z,t) = action (G p) (varMet G p a) s z t := by
  obtain ⟨c,rfl,hc⟩ := exists_curve p a
  have hf := (h.differentiable.hasFDerivAt.comp_hasDerivAt (f := fun r => (c r,z,t)) 0
    (hc.prodMk (hasDerivAt_const 0 (z,t))))
  have hi := Lives.variation_curve
    (G := G) (a := c) (s := fun _ => s) (e := fun _ => z) (t := fun _ => t) (x := 0)
    h.lives
    (fun u hu => ⟨(h.along u hu).cd.of_le (by decide), (h.along u hu).sliced_near⟩)
    hc (hasDerivAt_const 0 s) (hasDerivAt_const 0 z) (hasDerivAt_const 0 t)
    ((hasDerivAt_const 0 t).tx hf.fst)
  simp only [Prod.fst_zero, tx_zero_zero, dotProduct_zero, zero_add,
    dot_tx_zero, cov, sp_wav] at hi
  exact hi

def endpoint (G : A → Met) (s t : ℝ) (y : A × Phase) : Phase :=
  ray (G y.1) s y.2 t

lemma Valid.endpoint_cd [CompleteSpace A] (h : Valid G s p z t) :
    ContDiffAt ℝ 3 (endpoint G s t) (p,z) :=
  h.cd.comp (p,z) (f := fun y => (y.1,y.2,t))
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma Valid.endpoint_δ [CompleteSpace A] (h : Valid G s p z t) (a) :
    fderiv ℝ (endpoint G s t) (p,z) (a,0) =
      recover (phaseD (ray (G p)) s z t)
        (fderiv ℝ (fun y => action (G p) (varMet G p a) s y t) z) := by
  have hv : ∀ᶠ y in 𝓝 z, Valid G s p y t :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      h.eventually
  have e : (fun y => action (G p) (varMet G p a) s y t) =ᶠ[𝓝 z]
      fun y => act (orbit G s) (a,0,0) (p,y,t) :=
    hv.mono fun _ h => (h.single_eq_action a).symm
  rw [e.fderiv_eq, h.recover_act]
  exact DFunLike.congr_fun ((h.differentiable.hasFDerivAt.comp (f := fun y => (y.1,y.2,t))
    (p,z) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
      (hasFDerivAt_const t (p,z))))).fderiv) _

section
variable {F J : ℝ → Met}

structure Tangent (F J : ℝ → Met) (x : V 4) : Prop where
  reg : FamilyAt 5 F (0,x)
  eq : ∀ᶠ y in 𝓝 x, ∀ r, J r y = F 0 y + r • varMet F 0 1 y

variable {x : V 4}

lemma Tangent.eventually (h : Tangent F J x) :
    ∀ᶠ y in 𝓝 x, Tangent F J y := by
  have ht : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (h.reg.cd.eventually (by decide)),
    ht.eventually h.reg.sliced_near.eventually_nhds, h.eq.eventually_nhds]
    with _ hc hs he
  exact ⟨⟨hc,hs⟩,he⟩

lemma Tangent.zero (h : Tangent F J x) : J 0 x = F 0 x := by
  simp [h.eq.self_of_nhds]

lemma Tangent.var (h : Tangent F J x) : varMet J 0 1 x = varMet F 0 1 x := by
  have he : (fun r => J r x) = fun r => F 0 x + r • varMet F 0 1 x :=
    funext h.eq.self_of_nhds
  unfold varMet
  rw [he]
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (varMet F 0 1 x)).const_add (F 0 x)).deriv
  exact hd.trans (one_smul ℝ _)

lemma family_sym (h : FamilyAt 5 F (0,x)) : (varMet F 0 1 x).IsSymm := by
  let t := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toContinuousLinearEquiv
  have hd : DifferentiableAt ℝ (fun r => F r x) 0 :=
    (h.cd.differentiableAt (by decide)).comp (f := fun r => (r,x)) 0
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have he : (fun r => t (F r x)) =ᶠ[𝓝 0] fun r => F r x := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.sliced_near] with r hr
    exact hr.isSymm
  exact DFunLike.congr_fun
    (((t.hasFDerivAt.comp _ hd.hasFDerivAt).congr_of_eventuallyEq he.symm).fderiv.symm) 1

lemma Tangent.family (h : Tangent F J x) : FamilyAt 4 J (0,x) := by
  have hv : ContDiffAt ℝ 4 (varMet F 0 1) x := cd_varMet h.reg.cd _
  have hp : ContDiffAt ℝ 4 (fun y => ((0:ℝ),y.2)) ((0:ℝ),x) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hc : ContDiffAt ℝ 4 (fun y => J y.1 y.2) (0,x) :=
    (((h.reg.cd.of_le (by decide : (4:ℕ∞ω) ≤ 5)).comp ((0:ℝ),x) hp).add
        (contDiffAt_fst.smul (hv.comp _ contDiffAt_snd))).congr_of_eventuallyEq
      ((continuousAt_snd.eventually h.eq).mono fun _ he => he _)
  have hs : Sliced (J 0 x) := h.zero.symm ▸ h.reg.sliced_near.self_of_nhds
  refine ⟨hc, ?_⟩
  filter_upwards [hc.continuousAt.eventually hs.eventually_symm,
    continuousAt_snd.eventually h.eventually] with y hy ht
  apply hy
  rw [ht.eq.self_of_nhds]
  exact ht.reg.sliced_near.self_of_nhds.isSymm.add ((family_sym ht.reg).smul _)

lemma tangent_path (h : Lives (F 0) s z t)
    (ht : Along (F 0) s z t (Tangent F J)) :
    ∀ᶠ y in 𝓝 z, endpoint F s t (0,y) = endpoint J s t (0,y) ∧
      fderiv ℝ (endpoint F s t) (0,y) (1,0) = fderiv ℝ (endpoint J s t) (0,y) (1,0) := by
  let U := {x | Tangent F J x}
  have he : ∀ x ∈ U, J 0 =ᶠ[𝓝 x] F 0 :=
    fun _ hx => hx.eventually.mono fun _ hy => hy.zero
  have hh : Through (F 0) U s z t := ⟨h,ht⟩
  have hs : ∀ᶠ y in 𝓝 z,
      Valid F s 0 y t ∧ Valid J s 0 y t ∧
      ray (J 0) s y t = ray (F 0) s y t ∧
      action (J 0) (varMet J 0 1) s y t = action (F 0) (varMet F 0 1) s y t := by
    have hnear : ∀ᶠ y in 𝓝 z, Through (F 0) U s y t :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
        (hh.eventually (isOpen_iff_mem_nhds.mpr fun _ hx => hx.eventually))
    filter_upwards [hnear] with y hy
    obtain ⟨hz, hr⟩ := hy.congr he
    refine ⟨⟨hy.lives,fun u hu => ?_⟩, ⟨hz.lives,fun u hu => (hz.mem u hu).family⟩, hr, ?_⟩
    · exact ⟨(hy.mem u hu).reg.cd.of_le (by decide), (hy.mem u hu).reg.sliced_near⟩
    · refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : Tangent F J (tx u (ray (F 0) s y u).1) := hy.mem u hu
      rw [((hy.sub hu).congr he).2]
      unfold actionRate
      rw [hu'.zero, hu'.var]
  filter_upwards [hs, hs.eventually_nhds] with y hy hy'
  refine ⟨hy.2.2.1.symm, ?_⟩
  have hd : phaseD (ray (J 0)) s y t = phaseD (ray (F 0)) s y t :=
    EventuallyEq.fderiv_eq (hy'.mono fun _ h => h.2.2.1)
  rw [hy.1.endpoint_δ, hy.2.1.endpoint_δ, hd]
  exact congrArg _ (EventuallyEq.fderiv_eq (hy'.mono fun _ h => h.2.2.2.symm))

end

/-! ## Restricting a Hessian -/

section
variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

lemma δ_compare {x : E} {y : F} {f : E → G'} {g : F → G'}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    {a : E} {b : F}
    (h : ∀ᶠ r : ℝ in 𝓝 0, f (x + r • a) = g (y + r • b)) :
    δ a f x = δ b g y := by
  have da := ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have db := ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add y
  rw [one_smul] at da db
  have da' := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 da (by simp)
  have db' := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 db (by simp)
  exact da'.unique (db'.congr_of_eventuallyEq h)

lemma Hess_compare {x : E} {y : F} {f : E → G'} {g : F → G'}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y)
    {a b : E} {a' b' c : F}
    (h : ∀ᶠ r : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0,
      f (x + r • a + s • b) = g (y + r • a' + s • (b' + r • c))) :
    Hess f x a b = δ c g y + Hess g y a' b' := by
  have da := ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have da' := ((hasDerivAt_id' (0:ℝ)).smul_const a').const_add y
  have dc := ((hasDerivAt_id' (0:ℝ)).smul_const c).const_add b'
  rw [one_smul] at da da' dc
  have he : (fun r : ℝ => δ b f (x + r • a)) =ᶠ[𝓝 0]
      fun r => δ (b' + r • c) g (y + r • a') := by
    have ta := da.continuousAt.tendsto
    have ta' := da'.continuousAt.tendsto
    simp only [zero_smul, add_zero] at ta ta'
    filter_upwards [h, ta.eventually (hf.eventually (by decide)),
      ta'.eventually (hg.eventually (by decide))] with r h hf hg
    exact δ_compare (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)) h
  have ha := ((δ_cd hf b).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 da (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hb := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 da' (by simp)).clm_apply dc
  simp only [Function.comp_apply, zero_smul, add_zero] at hb
  rw [← δδ hf, add_comm (δ c g y)]
  exact ha.unique (hb.congr_of_eventuallyEq he)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act
