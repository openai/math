module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High.RigNHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.RigMPotentialDesignAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Two-kick control of a boosted phase

Proof of `PairAPI` (Nn).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar _root_.Set _root_.Filter Taylor
open Function hiding comp_apply
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 3
local notation "End" => X →L[ℝ] X

/-! ## Hessians and quadratic forms -/

open ContinuousLinearMap

@[expose] public section

variable {n : ℕ}

lemma ext_dot {v w : V n} (h : ∀ u, v ⬝ᵥ u = w ⬝ᵥ u) : v = w :=
  funext fun i => by simpa only [dotProduct_single_one] using h (Pi.single i 1)

lemma d_dot {m} {f g : V n → V m} {x} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (u : V n) :
    fderiv ℝ (fun y => f y ⬝ᵥ g y) x u =
      f x ⬝ᵥ fderiv ℝ g x u + fderiv ℝ f x u ⬝ᵥ g x :=
  DFunLike.congr_fun (dotProductB.fderiv_of_bilinear hf hg) u

def Symmetric (H : V n →L[ℝ] V n) : Prop := ∀ u v, H u ⬝ᵥ v = H v ⬝ᵥ u

variable {F : V n → ℝ} {x : V n}

lemma grad2 (h : ContDiffAt ℝ 2 F x) (u v) :
    fderiv ℝ (grad F) x u ⬝ᵥ v = fderiv ℝ (fderiv ℝ F) x u v :=
  let h₁ := (h.grad (k := 1) le_rfl).differentiableAt (by simp)
  let h₂ := (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  DFunLike.congr_fun (((dotProductB.flip v).hasFDerivAt.comp x h₁.hasFDerivAt).unique
    (((apply ℝ ℝ v).hasFDerivAt.comp x h₂.hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun y => grad_dot F y v))) u

lemma symmetric_grad (h : ContDiffAt ℝ 2 F x) : Symmetric (fderiv ℝ (grad F) x) := by
  intro u v
  rw [grad2 h, grad2 h]
  exact h.isSymmSndFDerivAt (by simp) _ _

def hor : X →L[ℝ] V 4 := (txCLE 3).toContinuousLinearMap.comp (inr ℝ _ _)

lemma hor_dot (v : V 4) (w) : v ⬝ᵥ hor w = sp v ⬝ᵥ w := by
  rw [dotProduct, Fin.sum_univ_succ]
  rw [show hor w = tx 0 w from rfl]
  simp [dotProduct, sp]

lemma symmetric_load {U : V 4 → ℝ} {y} (h : ContDiffAt ℝ 2 U y) :
    Symmetric (fderiv ℝ (load U y) 0) := by
  have e : y + hor 0 = y := by rw [map_zero, add_zero]
  have d := (h.grad (k := 1) le_rfl).differentiableAt (by simp)
  have e' : HasFDerivAt (grad U) (fderiv ℝ (grad U) y) (y + hor 0) :=
    by rw [e]; exact d.hasFDerivAt
  have d' : HasFDerivAt (load U y)
      ((spCLM 3).comp ((fderiv ℝ (grad U) y).comp hor)) 0 :=
    (spCLM 3).hasFDerivAt.comp _ (HasFDerivAt.comp 0 (f := fun x => y + hor x) e'
      (hor.hasFDerivAt.const_add y))
  rw [d'.fderiv]
  intro u v
  simpa only [comp_apply, spCLM_apply, hor_dot] using symmetric_grad h (hor u) (hor v)

variable {H : V n →L[ℝ] V n}

def quad (H : V n →L[ℝ] V n) (x : V n) : ℝ := (2 : ℝ)⁻¹ • (H x ⬝ᵥ x)

lemma cd_quad : ContDiff ℝ ∞ (quad H) := contDiff_const.fun_smul (H.contDiff.dotProduct contDiff_id)

lemma grad_quad (h : Symmetric H) : grad (quad H) = H := by
  funext x
  apply ext_dot
  intro u
  unfold quad
  rw [grad_dot, fderiv_fun_const_smul, smul_apply, d_dot (g := fun x => x) H.differentiableAt
    differentiableAt_id, fderiv_fun_id, H.fderiv, id_apply, h u x, smul_eq_mul]
  · ring
  · exact H.differentiableAt.dotProduct differentiableAt_id

end

/-! ## Centered jet agreement -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ}

structure Match (n : ℕ) (f g : X → E) : Prop where
  cd : ContDiff ℝ ∞ f
  zero : f 0 = 0
  target : ContDiffAt ℝ ∞ g 0
  eq : cut n f = cut n g

lemma weaken {f : X → E} (h : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ n f 0 :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

namespace Match

variable {f g f' g' : X → E}

lemma self (h : ContDiff ℝ ∞ f) (h₀ : f 0 = 0) : Match n f f :=
  ⟨h, h₀, h.contDiffAt, rfl⟩

lemma linear (L : X →L[ℝ] E) : Match n L L := self L.contDiff (map_zero _)

lemma zero' (h : Match n f g) : g 0 = 0 := by
  rw [← cut_at_zero (n := n) (f := g), ← h.eq, cut_at_zero, h.zero]

lemma congr (h : Match n f g) (h' : g =ᶠ[𝓝 0] g') : Match n f g' :=
  ⟨h.cd, h.zero, h.target.congr_of_eventuallyEq h'.symm, h.eq.trans (cut_congr h')⟩

lemma lin (h : Match n f g) (L : E →L[ℝ] F) :
    Match n (fun x => L (f x)) (fun x => L (g x)) :=
  ⟨L.contDiff.comp h.cd, by rw [h.zero, map_zero], L.contDiff.comp_contDiffAt _ h.target,
    by rw [cut_clm L (weaken h.cd.contDiffAt), cut_clm L (weaken h.target), h.eq]⟩

lemma add (h : Match n f g) (k : Match n f' g') :
    Match n (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.cd.add k.cd, by rw [h.zero, k.zero, add_zero], h.target.add k.target,
    by rw [cut_add (weaken h.cd.contDiffAt) (weaken k.cd.contDiffAt),
      cut_add (weaken h.target) (weaken k.target), h.eq, k.eq]⟩

lemma comp {a b : X → X} (h : Match n f g) (k : Match n a b) :
    Match n (fun x => f (a x)) (fun x => g (b x)) :=
  ⟨h.cd.comp k.cd, by rw [k.zero, h.zero],
    ContDiffAt.comp _ (by rw [k.zero']; exact h.target) k.target, by
      rw [cut_comp (weaken h.cd.contDiffAt) (weaken k.cd.contDiffAt) k.zero,
        cut_comp (weaken h.target) (weaken k.target) k.zero', k.eq, h.eq]⟩

lemma pd_eq (h : Match (n+1) f g) (i) : cut n (pd i f) = cut n (pd i g) := by
  rw [← pd_cut, ← pd_cut, h.eq]
  · simpa using weaken (n := n+1) h.target
  · simpa using weaken (n := n+1) h.cd.contDiffAt

lemma d_eq (h : Match n f g) (hn : 1 ≤ n) : fderiv ℝ f 0 = fderiv ℝ g 0 := by
  obtain _ | n := n; · omega
  have e i := congrFun (h.pd_eq i) 0
  simp only [cut_at_zero] at e
  ext
  simp only [fderiv_apply_eq_sum_pd, e]

lemma gradient {a b : X → ℝ} (h : Match n a b) (hn : 1 ≤ n) (hb : grad b 0 = 0) :
    Match (n-1) (grad a) (grad b) := by
  obtain _ | n := n; · omega
  have fa : ContDiff ℝ ∞ (grad a) :=
    contDiff_iff_contDiffAt.mpr fun _ => h.cd.contDiffAt.grad (by simp)
  have fb : ContDiffAt ℝ ∞ (grad b) 0 := h.target.grad (by simp)
  have eq : cut n (grad a) = cut n (grad b) := by
    funext x i
    let P : X →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change P (cut n (grad a) x) = P (cut n (grad b) x)
    rw [← congrFun (cut_clm P (weaken fa.contDiffAt)) x, ← congrFun (cut_clm P (weaken fb)) x]
    exact congrFun (h.pd_eq i) x
  exact ⟨fa, by simpa [hb] using congrFun eq 0, fb, eq⟩

end Match

/-! ## Realizing potential jumps -/

lemma d2_pull (L : End) {f : X → ℝ}
    (h : ContDiffAt ℝ 2 f 0) (c : ℝ) (x y : X) :
    fderiv ℝ (fderiv ℝ (fun z => c • f (L z))) 0 x y =
      c * fderiv ℝ (fderiv ℝ f) 0 (L x) (L y) := by
  let P := c • (compL ℝ X X ℝ).flip L
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have he : fderiv ℝ (fun z => c • f (L z)) =ᶠ[𝓝 0] fun z => P (fderiv ℝ f (L z)) := by
    filter_upwards [ht.eventually (h.eventually (by decide))] with z hz
    have d := hz.differentiableAt (by simp)
    exact ((d.hasFDerivAt.comp z L.hasFDerivAt).const_smul c).fderiv
  have d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) (L 0) := by
    rw [map_zero]
    exact ((h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have d' := P.hasFDerivAt.comp _ (d.comp 0 L.hasFDerivAt)
  rw [(d'.congr_of_eventuallyEq he).fderiv]
  rfl

variable {g : Met} {U : V 4 → ℝ} {x : V 4} {σ : Half} {J : ℕ}

/-- The sign of a jump of curvature in the momentum-annihilating plane. -/
def Focus (σ : Half) (k : X) (H : End) : Prop :=
  ∀ u : X, u ≠ 0 → k ⬝ᵥ u = 0 → 0 < σ.sign * (H u ⬝ᵥ u)

structure Germ (F : E → X → ℝ) (h : E) : Prop where
  cd : ContDiffAt ℝ ∞ (uncurry F) (h, 0)
  zero : F h 0 = 0
  center : grad (F h) 0 = 0

lemma Germ.slice {F : E → X → ℝ} {h} (hf : Germ F h) : ContDiffAt ℝ ∞ (F h) 0 :=
  hf.cd.comp (f := fun x => (h, x)) 0 (contDiffAt_const.prodMk contDiffAt_id)

structure Jump (σ : Half) (k : X) (F : E → X → ℝ) : Prop where
  germ : ∀ᶠ h in 𝓝 0, Germ F h
  Hess : Focus σ k (fderiv ℝ (grad (F 0)) 0)

lemma sign_ne (σ : Half) : σ.sign ≠ 0 := by cases σ <;> simp

/-- Make one kick give the prescribed potential difference in jets. -/
lemma Jump.realize [Profile.ImpulseDesign] [Profile.PotentialTheory]
    {k F} (h : Jump (E := E) σ k F) (hJ : 2 ≤ J)
    {v μ} (hv : Seat g v) (hμ : 0 < μ) (hk : k = μ • sp (v.k axis)) {A} (hA : Beam A) :
    ∃ f : E → Profile, ∃ T ∈ 𝓝 (0 : E), Profile.Family f T ∧
      ∀ a ∈ T, (f a).Support A ∧
        Match (J-1) (impulse v (f a).phi σ μ axis (some 0)) (grad (F a)) := by
  let L : End := v.axialMat.mulVecLin.toContinuousLinearMap
  let B : End := v.axialMat⁻¹.mulVecLin.toContinuousLinearMap
  have e x : L (B x) = x := mulVec_inv_mulVec₀ hv.axialMat_det_ne x
  have e' x : B (L x) = x := inv_mulVec_mulVec₀ hv.axialMat_det_ne x
  let c := -σ.sign * μ * v.L
  have hc := hv.pos
  let Φ a y := c⁻¹ • F a (B y)
  let S := {a | Germ F a}
  have hS : S ∈ 𝓝 (0 : E) := h.germ
  have h0 := h.germ.self_of_nhds
  have hd a (ha : Germ F a) : ContDiffAt ℝ ∞ (Φ a) 0 :=
    contDiffAt_const.fun_smul (ContDiffAt.comp _ (by rw [map_zero]; exact ha.slice)
      B.contDiff.contDiffAt)
  have ht : ∀ a ∈ S, TendsCAt J (𝓝[S] a) Φ (Φ a) 0 := by
    intro a (ha : Germ F a)
    have d : ContDiffAt ℝ J (fun x => c⁻¹ • F x.1 x.2) (a, B 0) := by
      rw [map_zero]
      exact contDiffAt_const.fun_smul (ha.cd.of_le (WithTop.coe_le_coe.mpr le_top))
    exact ((tendsCAt_const (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).prodMk
      B.contDiff.contDiffAt.tendsCAt).post d
  have hz a (ha : Germ F a) : Φ a 0 = 0 := by simp [Φ, ha.zero]
  have hn x (hx : x ≠ (0 : X)) (hx' : x 0 = 0) : Profile.d2 (Φ 0) 0 x x < 0 := by
    have ne : B x ≠ 0 := fun he => hx (by rw [← e x, he, map_zero])
    have eq : k ⬝ᵥ B x = 0 := by
      have hL := v.axialMat_first (B x)
      change L (B x) 0 = _ at hL
      rw [e, hx'] at hL
      rw [hk, smul_dotProduct, (mul_eq_zero.mp hL.symm).resolve_left
        (inv_ne_zero hc.ne'), smul_zero]
    have d : ContDiffAt ℝ 2 (F 0) 0 := h0.slice.of_le (by decide)
    rw [Profile.d2, d2_pull B d, ← grad2 d]
    have : c⁻¹ = -((μ * v.L)⁻¹ * σ.sign) := by cases σ <;> simp [c]
    rw [this, neg_mul, mul_assoc]
    exact neg_neg_of_pos (mul_pos (by positivity) (h.Hess _ ne eq))
  obtain ⟨w, hw, hw'⟩ := hA
  obtain ⟨f, T, hT, hf, he⟩ := Profile.impulse_cut hJ hw hw' ht hz h0
    (Finset.sum_neg (fun i _ => hn _ (by rw [tx_single_succ]; simp) (tx_zero ..))
      Finset.univ_nonempty)
  rw [nhdsWithin_eq_nhds.mpr hS] at hT
  refine ⟨f, T ∩ S, inter_mem hT hS, hf.mono inter_subset_left, fun a ha => ?_⟩
  obtain ⟨hs, he⟩ := he a ha.1
  have good := hf.good a ha.1
  have hg : Germ F a := ha.2
  have m : Match J (f a).slice (Φ a) := ⟨good.cd_slice, good.slice_zero, hd a hg, he⟩
  have ep : onSeam v (f a).phi axis = fun y => (f a).slice (L y) := by
    funext y
    rw [onSeam, good.phi_axis]
    exact congrArg (f a).slice (v.axialMat_mulVec y).symm
  have jump : Match J (fun y => c • onSeam v (f a).phi axis y) (F a) := by
    rw [ep]
    refine ((m.comp (.linear L)).lin (c • ContinuousLinearMap.id ℝ ℝ)).congr
      (.of_forall fun y => ?_)
    change c • (c⁻¹ • F a _) = F a y
    rw [e', smul_inv_smul₀]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sign_ne _)) hμ.ne') hc.ne'
  exact ⟨hs, by
    convert jump.gradient (by omega) hg.center using 1
    funext y
    rw [impulse, zero_add, grad_const_smul]⟩

/-! ## Symplectic transport of a potential -/

lemma inverse [CompleteSpace E] [CompleteSpace F] {f : E × F → F}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ a, f (a, 0) = 0)
    (h : (fderiv ℝ (fun y => f (0, y)) 0).IsInvertible) :
    ∃ u : E → F → F, ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ (uncurry u) (a, 0) ∧ u a 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, f (a, u a x) = x := by
  let g (z : E × F) := (z.1, f z)
  have e a : g (a, 0) = (a, 0) := Prod.ext rfl (h0 a)
  have hg := contDiff_fst.prodMk hf
  have I : (fderiv ℝ g (0, 0)).IsInvertible := by
    have d := hf.differentiable (by simp) (0, 0)
    rw [((hasFDerivAt_fst).prodMk d.hasFDerivAt).fderiv]
    exact invertible_triangular (by rwa [← fderiv_slice2 d])
  obtain ⟨G, s, r⟩ : ∃ G : OpenPartialHomeomorph (E × F) (E × F),
      (0, 0) ∈ G.source ∧ ⇑G = g := by
    obtain ⟨L, hL⟩ := I
    have hd : HasFDerivAt g L.toContinuousLinearMap (0, 0) := by
      rw [hL]; exact (hg.differentiable (by simp) _).hasFDerivAt
    exact ⟨_, hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), rfl⟩
  refine ⟨fun a x => (G.symm (a, x)).2, ?_⟩
  have t := tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (0 : F))) (x := (0 : E))
  have t' := ((hg.continuous_fderiv (by simp)).tendsto _).comp t
  filter_upwards [t (G.open_source.mem_nhds s),
    t'.eventually (ContinuousLinearEquiv.isOpen.mem_nhds I)] with a (ha : (a, 0) ∈ G.source) hi
  have eg : G (a, 0) = (a, 0) := by rw [r, e]
  have hT := G.map_source ha
  have eq := G.left_inv ha
  rw [eg] at hT eq
  obtain ⟨L, hL⟩ := hi
  have d : HasFDerivAt G L.toContinuousLinearMap (G.symm (a, 0)) := by
    rw [r, eq, hL]
    exact (hg.differentiable (by simp) _).hasFDerivAt
  refine ⟨(G.contDiffAt_symm hT d (by rw [r]; exact hg.contDiffAt)).snd,
    congrArg Prod.snd eq, ?_⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id) (G.open_target.mem_nhds hT)] with x hx
  have he := G.right_inv hx
  rw [r] at he
  have h₁ := congrArg Prod.fst he.symm
  exact (congrArg f (show (a, (G.symm (a, x)).2) = G.symm (a, x) from
    Prod.ext h₁ rfl)).trans (congrArg Prod.snd he)

local notation "Arrow" => Phase →L[ℝ] Phase
local notation "π" => ContinuousLinearMap.fst ℝ X X
local notation "ρ" => ContinuousLinearMap.snd ℝ X X

def plane (H : End) := (ContinuousLinearMap.id ℝ X).prod H

def pos (A : Arrow) (H : End) := (π).comp (A.comp (plane H))

def mom (A : Arrow) (H : End) := (ρ).comp (A.comp (plane H))

/-- Transported Hessian at a regular projection. -/
def atEnd (A : Arrow) (H : End) := (mom A H).comp (pos A H).inverse

def Symplectic (A : Arrow) : Prop := ∀ u v, dtaut (A u) (A v) = dtaut u v

variable {A : Arrow} {H : End}

lemma arrival (hr : (pos A H).IsInvertible) (y) :
    atEnd A H (pos A H y) = (A (y, H y)).2 := by
  rw [atEnd, comp_apply, hr.inverse_apply_self]; rfl

lemma Symplectic.symm (h : Symplectic A) (hh : Symmetric H) (hr : (pos A H).IsInvertible) :
    Symmetric (atEnd A H) := by
  intro x y
  obtain ⟨x, rfl⟩ := hr.bijective.2 x
  obtain ⟨y, rfl⟩ := hr.bijective.2 y
  rw [arrival hr, arrival hr, ← sub_eq_zero]
  exact (h (x, H x) (y, H y)).trans (sub_eq_zero.mpr (hh x y))

/-- The symplectic potential identity, at a point of a graphical patch. -/
lemma Symplectic.action (h : Symplectic A)
    {q : X → ℝ} {Y K P : X → X} {z : X}
    (hq : DifferentiableAt ℝ q (Y z)) (he : K z = grad q (Y z))
    (hy : DifferentiableAt ℝ Y z) (hk : DifferentiableAt ℝ K z) (hp : DifferentiableAt ℝ P z)
    (hA : (fun x => A (Y x, K x)) =ᶠ[𝓝 z] (fun x => (x, P x))) :
    grad (fun x => q (Y x) + (2 : ℝ)⁻¹ • (P x ⬝ᵥ x - K x ⬝ᵥ Y x)) z = P z := by
  apply ext_dot
  intro u
  have d := (hp.dotProduct (show DifferentiableAt ℝ (fun x => x) z from
    differentiableAt_id))
  have d' := hk.dotProduct hy
  rw [grad_dot, fderiv_fun_add,
    add_apply, fderiv_fun_comp _ hq hy, comp_apply, ← grad_dot, ← he,
    fderiv_fun_const_smul, fderiv_fun_sub d d',
    smul_apply, sub_apply, d_dot (g := fun x => x) hp differentiableAt_id,
    fderiv_fun_id, id_apply, d_dot hk hy, smul_eq_mul]
  case h => exact d.sub d'
  case hf => exact hq.comp z hy
  case hg => exact (d.sub d').const_smul (2 : ℝ)⁻¹
  have de := A.hasFDerivAt.comp z (hy.hasFDerivAt.prodMk hk.hasFDerivAt)
  have eq := ((de.congr_of_eventuallyEq hA.symm).unique
    ((hasFDerivAt_id z).prodMk hp.hasFDerivAt))
  have e : A (fderiv ℝ Y z u, fderiv ℝ K z u) = (u, fderiv ℝ P z u) := DFunLike.congr_fun eq u
  have hh := h (Y z, K z) (fderiv ℝ Y z u, fderiv ℝ K z u)
  rw [show A (Y z, K z) = _ from hA.self_of_nhds, e] at hh
  dsimp only [dtaut, taut] at hh
  linear_combination -hh/2

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {Q : D → X → ℝ}

lemma Goal.slice (h : Goal Q) (a) : ContDiff ℝ ∞ (Q a) :=
  h.cd.comp (contDiff_const.prodMk contDiff_id)

lemma Goal.grad_cd (h : Goal Q) : ContDiff ℝ ∞ (fun z : D × X => grad (Q z.1) z.2) :=
  have d : ContDiff ℝ ∞ (uncurry fun z : D × X => Q z.1) :=
    h.cd.comp (contDiff_fst.fst.prodMk contDiff_snd)
  contDiff_pi.mpr fun _ => (d.fderiv contDiff_snd (by simp)).clm_apply contDiff_const

lemma Goal.grad_slice (h : Goal Q) (a) : ContDiff ℝ ∞ (grad (Q a)) :=
  h.grad_cd.comp (contDiff_const.prodMk contDiff_id)

structure Carried (A : Arrow) (Q G : D → X → ℝ) (a : D) : Prop where
  germ : Germ G a
  graph : ∃ Y : X → X, ContDiffAt ℝ ∞ Y 0 ∧ Y 0 = 0 ∧
    ∀ᶠ x in 𝓝 0, A (Y x, grad (Q a) (Y x)) = (x, grad (G a) x)

lemma transport [CompleteSpace D] (h : Goal Q) (hs : Symplectic A)
    (hr : (pos A (fderiv ℝ (grad (Q 0)) 0)).IsInvertible) :
    ∃ G, ∀ᶠ a in 𝓝 0, Carried A Q G a := by
  let f (z : D × X) := π (A (z.2, grad (Q z.1) z.2))
  have d : ContDiff ℝ ∞ f :=
    ((π).comp A).contDiff.comp (contDiff_snd.prodMk h.grad_cd)
  have z a : f (a, 0) = 0 := by
    change π (A (0, grad (Q a) 0)) = 0
    rw [h.grad_zero, Prod.mk_zero_zero, map_zero, map_zero]
  have d' : HasFDerivAt (fun y => f (0, y)) (pos A (fderiv ℝ (grad (Q 0)) 0)) 0 :=
    (π).hasFDerivAt.comp _ (A.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk
      ((h.grad_slice 0).differentiable (by simp) _).hasFDerivAt))
  obtain ⟨Y, hY⟩ := inverse d z (by rwa [d'.fderiv])
  let K a x := grad (Q a) (Y a x)
  let P a x := (A (Y a x, K a x)).2
  let G a x := Q a (Y a x) + (2 : ℝ)⁻¹ • (P a x ⬝ᵥ x - K a x ⬝ᵥ Y a x)
  refine ⟨G, ?_⟩
  filter_upwards [hY] with a ha
  obtain ⟨dy, y0, ye⟩ := ha
  have dk : ContDiffAt ℝ ∞ (uncurry K) (a, 0) :=
    h.grad_cd.comp_contDiffAt _ (contDiffAt_fst.prodMk dy)
  have dp : ContDiffAt ℝ ∞ (uncurry P) (a, 0) :=
    (A.contDiff.comp_contDiffAt _ (dy.prodMk dk)).snd
  have dg : ContDiffAt ℝ ∞ (uncurry G) (a, 0) :=
    (h.cd.comp_contDiffAt _ (contDiffAt_fst.prodMk dy)).add
      (contDiffAt_const.fun_smul ((dp.dotProduct contDiffAt_snd).sub (dk.dotProduct dy)))
  have dya : ContDiffAt ℝ ∞ (Y a) 0 :=
    dy.comp (f := fun x => (a, x)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have ge : ∀ᶠ x in 𝓝 0, grad (G a) x = P a x := by
    filter_upwards [ye.eventually_nhds, (dya.of_le (show 1 ≤ _ by simp)).eventually (by simp)]
      with x hx dd
    have dY := dd.differentiableAt (by simp)
    have dK : DifferentiableAt ℝ (K a) x :=
      ((h.grad_slice a).differentiable (by simp) _).comp x dY
    exact hs.action ((h.slice a).differentiable (by simp) _) rfl dY dK
      (A.differentiableAt.comp _ (dY.prodMk dK)).snd
      (hx.mono fun _ hx => Prod.ext hx rfl)
  refine ⟨⟨dg, by simp [G, y0, h.zero], ?_⟩, Y a, dya, y0, ?_⟩
  · rw [ge.self_of_nhds]
    simp [P, K, y0, h.grad_zero, Prod.mk_zero_zero]
  · filter_upwards [ye, ge] with x hx he
    rw [he]; exact Prod.ext hx rfl

lemma Carried.chart {G a} (hc : Carried A Q G a) (h : Goal Q) :
    (∃ Y : X → X, ContDiffAt ℝ ∞ Y 0 ∧ Y 0 = 0 ∧ Bijective (fderiv ℝ Y 0) ∧
      ∀ᶠ x in 𝓝 0, A (Y x, grad (Q a) (Y x)) = (x, grad (G a) x)) ∧
    ∀ _ : (pos A (fderiv ℝ (grad (Q a)) 0)).IsInvertible,
      fderiv ℝ (grad (G a)) 0 = atEnd A (fderiv ℝ (grad (Q a)) 0) := by
  obtain ⟨Y, dy, y0, he⟩ := hc.graph
  let H := fderiv ℝ (grad (Q a)) 0
  let L := fderiv ℝ Y 0
  have d : HasFDerivAt (fun y => (y, grad (Q a) y)) (plane H) (Y 0) := by
    rw [y0]
    exact (hasFDerivAt_id _).prodMk ((h.grad_slice a).differentiable (by simp) _).hasFDerivAt
  have d' := (A.hasFDerivAt.comp _ (d.comp _ (dy.differentiableAt (by simp)).hasFDerivAt)).unique
    (((hasFDerivAt_id _).prodMk (((hc.germ.slice.grad (k := 1) (by decide)).differentiableAt
      (by simp)).hasFDerivAt)).congr_of_eventuallyEq he)
  have E u : A (L u, H (L u)) = (u, fderiv ℝ (grad (G a)) 0 u) := DFunLike.congr_fun d' u
  have left : LeftInverse (pos A H) L := fun u => by exact (congrArg Prod.fst (E u) :)
  refine ⟨⟨Y, dy, y0, ⟨left.injective, (inj_iff_surj L rfl).mp left.injective⟩, he⟩, fun hr => ?_⟩
  apply DFunLike.ext; intro u
  have e := arrival hr (L u)
  change atEnd A H (pos A H (L u)) = (A (L u, H (L u))).2 at e
  rw [E, left u] at e
  exact e.symm

/-! ## The close pair and curvature jumps -/

lemma invertible (L : End) (hi : Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, (inj_iff_surj L rfl).mp hi⟩).toContinuousLinearEquiv, rfl⟩

lemma stable {k : X} {M N : End}
    (h : ∀ u : X, u ≠ 0 → k ⬝ᵥ u = 0 → 0 < M u ⬝ᵥ N u) :
    ∀ᶠ p in 𝓝 (M, N), ∀ u : X, u ≠ 0 → k ⬝ᵥ u = 0 → 0 < p.1 u ⬝ᵥ p.2 u := by
  have hc := (isCompact_sphere (0 : X) 1).inter_right
    (isClosed_eq (continuous_const.dotProduct continuous_id') continuous_const
      (f := fun u => k ⬝ᵥ u) (g := fun _ => 0))
  have he := hc.eventually_forall_of_forall_eventually (x₀ := (M, N))
    (P := fun p u => 0 < p.1 u ⬝ᵥ p.2 u) fun u hu =>
      continuousAt_const.eventually_lt ((continuousAt_fst.fst.clm_apply continuousAt_snd).dotProduct
        (continuousAt_fst.snd.clm_apply continuousAt_snd))
        (h u (by rintro rfl; simpa using hu.1) hu.2)
  filter_upwards [he] with p hp u hu hk
  have hp' := hp (‖u‖⁻¹ • u)
    ⟨by simp [norm_smul, hu], by show k ⬝ᵥ _ = 0; rw [dotProduct_smul, hk, smul_zero]⟩
  simpa [smul_dotProduct, dotProduct_smul, mul_pos_iff_of_pos_left
    (inv_pos.mpr (norm_pos_iff.mpr hu))] using hp'

variable {a b t : ℝ} {e : Phase}

/-- Second jump test in terms of transported position and momentum.
Strictness will also rule out a caustic. -/
def Test (σ : Half) (k : X) (A : Arrow) (M T : End) : Prop :=
  ∀ u : X, u ≠ 0 → k ⬝ᵥ u = 0 →
    0 < σ.sign * ((T (pos A M u) - mom A M u) ⬝ᵥ pos A M u)

lemma test_pass {M T : End} (hl : Lives g a e b)
    (h : Test σ e.2 (phaseD (ray g) a e b) M T) :
    let B := phaseD (ray g) a e b
    (pos B M).IsInvertible ∧ Focus σ (ray g a e b).2 (T - atEnd B M) := by
  intro B
  have eq u : e.2 ⬝ᵥ u = (ray g a e b).2 ⬝ᵥ pos B M u := (hl.taut_ray (u, M u)).symm
  have r : (pos B M).IsInvertible := by
    refine invertible _ (injective_iff_map_eq_zero _ |>.mpr ?_)
    intro u hu
    by_contra hne
    have := h u hne (by rw [eq, hu, dotProduct_zero])
    rw [hu, dotProduct_zero, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨r, fun x hx hk => ?_⟩
  obtain ⟨u, rfl⟩ := r.bijective.2 x
  rw [sub_apply, arrival r]
  exact h u (by rintro rfl; exact hx (map_zero _)) ((eq u).trans hk)

/-- Arrange both signs. For sufficiently close second time `b`,
boost at the first by a Hessian jump `σ/(b-a)^2` times identity.
This makes the normalized post-kick graph `Z` approach vertical to
second order; the first-order endpoint motion is then given exactly
by the vertical twist. -/
lemma close (σ : Half) (hl : Lives g a e a) (hh : Symmetric H)
    {T : ℝ → (End)} (ht : ContinuousAt T a) :
    ∀ᶠ b in 𝓝[≠] a, σ.sign * a < σ.sign * b →
      ∃ M, Symmetric M ∧ Focus σ e.2 (M - H) ∧
        Test σ e.2 (phaseD (ray g) a e b) M (T b) := by
  let c b := σ.sign * (b-a)^2
  let V := inr ℝ X X
  let Z b := c b • plane H + V
  have za : Z a = V := by simp [Z, c]
  have dz : HasDerivAt Z 0 a := by
    simpa [Z, c] using (((((hasDerivAt_id' a).sub_const a).pow 2).const_mul σ.sign).smul_const
      (plane H)).add_const V
  let B := phaseD (ray g) a e
  let R b := (footD g a e b).comp (Z b)
  let W b := (T b).comp (R b) - (ρ).comp ((B b).comp (Z b))
  let L := (deriv (footD g a e) a).comp V
  have ra : R a = 0 := by
    unfold R; rw [za, footD_self]; rfl
  have dr : HasDerivAt R L a := by
    have d := hl.footD_deriv.differentiableAt.hasDerivAt.clm_comp dz
    rwa [za, comp_zero, add_zero] at d
  have cw : ContinuousAt W a := (ht.clm_comp dr.continuousAt).sub
    (continuousAt_const.clm_comp (hl.deriv_phaseD_ray.continuousAt.clm_comp dz.continuousAt))
  have pos0 : ∀ u : X, u ≠ 0 → e.2 ⬝ᵥ u = 0 → 0 < W a u ⬝ᵥ L u := by
    intro u hu he
    have hv : footD g a e a (V u) = 0 := by rw [footD_self]; rfl
    have hn (r : ℝ) (hr : V u = r • radial e) : False := by
      have e' : u = r • e.2 := (congrArg Prod.snd hr :)
      rw [e'] at he
      exact hu (e'.trans (smul_eq_zero_of_dot he))
    simp only [W, ra, za, comp_zero, zero_sub, neg_apply, neg_dotProduct, neg_pos]
    exact hl.footD_cross hv hn
  have ready := (cw.continuousWithinAt.tendsto.prodMk_nhds dr.tendsto_slope).eventually
    (stable pos0)
  filter_upwards [ready, self_mem_nhdsWithin] with b hb (hne : b ≠ a) hσ
  let M := H + (c b)⁻¹ • ContinuousLinearMap.id ℝ X
  refine ⟨M, ?_, ?_, ?_⟩
  · intro u v
    simp only [M, add_apply, smul_apply, id_apply, add_dotProduct, smul_dotProduct]
    rw [hh u v, dotProduct_comm u]
  · intro u hu _
    have hu' : 0 < u ⬝ᵥ u := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
    unfold M
    rw [add_sub_cancel_left, smul_apply, id_apply, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    apply mul_pos _ hu'
    unfold c
    rw [ mul_inv, ← mul_assoc, mul_inv_cancel₀ (sign_ne σ), one_mul]
    exact inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  · intro u hu he
    let v := (c b)⁻¹ • u
    have hc := sub_ne_zero.mpr hne
    have cb : c b ≠ 0 := mul_ne_zero (sign_ne σ) (pow_ne_zero _ hc)
    have zv : Z b v = (u, M u) := by
      simp [Z, v, inv_smul_smul₀ cb, V, plane, M]
    have p : 0 < W b v ⬝ᵥ slope R a b v :=
      hb v (smul_ne_zero (inv_ne_zero cb) hu) (by simp [v, dotProduct_smul, he])
    replace p := mul_pos (show 0 < σ.sign * (b-a) by rwa [mul_sub, sub_pos]) p
    rw [slope_def_module, ra, sub_zero, smul_apply, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel_right₀ hc] at p
    unfold W R at p
    rw [sub_apply, comp_apply, comp_apply, zv, comp_apply, comp_apply, zv] at p
    exact p

structure Plan (σ : Half) (k l : X) (A B C : Arrow) (H T M : End) : Prop where
  reg1 : (pos A H).IsInvertible
  reg2 : (pos B M).IsInvertible
  regT : (pos C T).IsInvertible
  symmetric : Symmetric M
  jump1 : Focus σ k (M - atEnd A H)
  jump2 : Focus σ l (atEnd C T - atEnd B M)

variable {S : Set ℝ}

lemma step (σ : Half) (ha : a ∈ interior (closure S)) {P : ℝ → Prop}
    (h : ∀ᶠ b in 𝓝[≠] a, P b) :
    ∃ b ∈ S, b ∈ interior (closure S) ∧ σ.sign * a < σ.sign * b ∧ P b := by
  let I := {b | σ.sign * a < σ.sign * b}
  have oi : IsOpen I := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have ci : a ∈ closure I := by
    unfold I
    cases σ <;> simp
    · show a ∈ closure (Iio a); simp
    · show a ∈ closure (Ioi a); simp
  obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.mp
    (inter_mem (eventually_nhdsWithin_iff.mp h) (isOpen_interior.mem_nhds ha))
  obtain ⟨x, mx, ix⟩ := mem_closure_iff.mp ci U o m
  obtain ⟨b, ⟨mb, ib⟩, bs⟩ := mem_closure_iff.mp (interior_subset (hU mx).2) _ (o.inter oi) ⟨mx, ix⟩
  exact ⟨b, bs, (hU mb).2, ib,
    (hU mb).1 (show b ≠ a by rintro rfl; exact lt_irrefl (σ.sign * b) ib)⟩

lemma Symmetric.isolated (h : Symmetric H) (hl : Lives g t e a) :
    ∀ᶠ b in 𝓝[≠] a, (pos (phaseD (ray g) t e b) H).IsInvertible := by
  have hp : Pencil e (plane H) := by
    refine ⟨fun u v => sub_eq_zero.mpr (h u v), fun v c hv => ?_⟩
    have := congrArg Prod.fst hv
    exact this.trans (smul_zero _)
  filter_upwards [hp.isolated hl] with b hb
  exact invertible _ hb.inj

def Planned (g : Met) (t : ℝ) (e : Phase) (σ : Half) (a b : ℝ) (H T M : End) : Prop :=
  Plan σ (ray g t e a).2 (ray g t e b).2 (phaseD (ray g) t e a)
    (phaseD (ray g) a (ray g t e a) b) (phaseD (ray g) t e b) H T M

variable {T : End}

lemma plan_times (hb : Bay g t e S σ) (hh : Symmetric H) (ht : Symmetric T) :
    ∃ a ∈ S, ∃ b ∈ S, σ.sign * a < σ.sign * b ∧ ∃ M, Planned g t e σ a b H T M := by
  obtain ⟨x, hx⟩ := hb.room
  obtain ⟨y, hy, yS⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have yL := hb.lives _ yS
  obtain ⟨a, aS, ha, _, r, r'⟩ := step σ hy ((hh.isolated yL).and (ht.isolated yL))
  have al := hb.lives _ aS
  let A := phaseD (ray g) t e
  have ca := al.deriv_phaseD_ray.continuousAt
  have c₁ : ContinuousAt (fun b => (A b).comp (plane T)) a :=
    ca.clm_comp continuousAt_const
  have cx : ContinuousAt (fun b => pos (A b) T) a := continuousAt_const.clm_comp c₁
  have cp : ContinuousAt (fun b => mom (A b) T) a := continuousAt_const.clm_comp c₁
  have ct : ContinuousAt (fun b => atEnd (A b) T) a :=
    cp.clm_comp ((r'.contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (f := fun b => pos (A b) T) cx)
  have mh := Symplectic.symm al.symplectic hh r
  obtain ⟨b, bS, _, ab, rt, m⟩ := step σ ha ((ht.isolated al).and
    (close σ (al.changeStart al) mh ct))
  obtain ⟨M, hs, f, pt⟩ := m ab
  have bl := hb.lives _ bS
  obtain ⟨rb, f'⟩ := test_pass (al.changeStart bl) pt
  rw [al.comp bl] at f'
  exact ⟨a, aS, b, bS, ab, M, r, rb, rt, hs, f, f'⟩

lemma plan (hb : Bay g t e S σ) (hh : Symmetric H) (ht : Symmetric T) :
    ∃ p : Pair, p.Located g t e S σ ∧ ∃ M, Planned g t e σ (p.time 0) (p.time 1) H T M := by
  obtain ⟨a, aS, b, bS, ab, M, h⟩ := plan_times hb hh ht
  let τ := ![a, b]
  have τS i : τ i ∈ S := by fin_cases i; exact aS; exact bS
  have seats i : ∃ v, ∃ μ : ℝ, Seat g v ∧ 0 < μ ∧ v.x 0 = τ i ∧
      (ray g t e (τ i)).1 = sp v.x ∧ (ray g t e (τ i)).2 = μ • sp (v.k axis) := by
    obtain ⟨d, ne⟩ := (hb.lives _ (τS i)).finish
    obtain ⟨v, s, loc, _, view⟩ := exists_seat_view d.sliced zero_lt_one ne rad_axis
    obtain ⟨μ, pos, eq⟩ := (s.view_eq_iff rad_axis).mp view
    exact ⟨v, μ, s, pos, by rw [loc, tx_zero], by rw [loc, sp_tx], eq⟩
  choose v μ hv hp e₁ e₂ e₃ using seats
  let p : Pair := ⟨v, μ⟩
  have eq : p.time = τ := funext e₁
  refine ⟨p, ⟨hv, hp, ?_, ?_, ?_, ?_⟩, M, ?_⟩ <;> rw [eq]
  all_goals assumption

/-! ## Assembly -/

variable {p : Pair} {i : Fin 2}

/-- A kick mapping the arrived linear graph to the graph of `Z`. -/
def Shoots (n : ℕ) (p : Pair) (σ : Half) (i : Fin 2) (f : Profile)
    (A : Arrow) (H : End) (Z : X → X) : Prop :=
  Match n (p.impulse σ i f) (fun y => Z y - atEnd A H y)

lemma shoot [Profile.ImpulseDesign] [Profile.PotentialTheory]
    (hl : p.Located g t e S σ) (hJ : 2 ≤ J)
    (hs : Symmetric (atEnd A H))
    {G : D → X → ℝ} (hg : ∀ᶠ a in 𝓝 0, Germ G a)
    (hf : Focus σ (ray g t e (p.time i)).2 (fderiv ℝ (grad (G 0)) 0 - atEnd A H))
    {B} (hb : Beam B) :
    ∃ f : D → Profile, ∃ T ∈ 𝓝 (0 : D), Profile.Family f T ∧ ∀ a ∈ T,
      (f a).Support B ∧ Shoots (J-1) p σ i (f a) A H (grad (G a)) := by
  let L := atEnd A H
  let F a y := G a y - quad L y
  have eq {a} (h : Germ G a) :
      grad (F a) =ᶠ[𝓝 0] fun y => grad (G a) y - L y := by
    filter_upwards [(h.slice.of_le (show 1 ≤ _ by simp)).eventually (by simp)] with y hy
    apply ext_dot
    intro u
    rw [grad_dot, fderiv_fun_sub (hy.differentiableAt (by simp)) (cd_quad.differentiable
      (by simp) _)]
    rw [sub_apply, ← grad_dot, ← grad_dot, grad_quad hs, sub_dotProduct]
  have hj : Jump σ (ray g t e (p.time i)).2 F := by
    constructor
    · filter_upwards [hg] with a h
      exact ⟨h.cd.sub (cd_quad.comp_contDiffAt _ contDiffAt_snd),
        by simp [F, h.zero, quad],
        (eq h).self_of_nhds.trans (by simp only [h.center, map_zero, sub_zero])⟩
    · have h := hg.self_of_nhds
      rw [(eq h).fderiv_eq, fderiv_fun_sub
        ((h.slice.grad (k := 1) (by decide)).differentiableAt (by simp))
        L.differentiableAt, L.fderiv]
      exact hf
  obtain ⟨f, T, hT, hf, m⟩ := hj.realize hJ (hl.seat i) (hl.pos i) (hl.freq i) hb
  refine ⟨f, T ∩ {a | Germ G a}, inter_mem hT hg, hf.mono inter_subset_left, fun a ha => ?_⟩
  obtain ⟨s, h⟩ := m a ha.1
  exact ⟨s, h.congr (eq ha.2)⟩

lemma follow {f Z} (hs : Shoots n p σ i f A H Z)
    (hr : (pos A H).IsInvertible) {w} {u : X → X}
    (hm : Match n w (fun x => (u x, H (u x)))) :
    Match n (fun x => p.kick σ i f (A (w x))) (fun x =>
      (pos A H (u x), Z (pos A H (u x)))) := by
  unfold Shoots at hs
  have m := hm.lin A
  convert ((m.add ((hs.comp (m.lin π)).lin (inr ℝ X X))).congr
    (g' := fun x => (pos A H (u x), Z (pos A H (u x)))) ?_) using 1
  · funext x; exact Prod.ext (add_zero _).symm rfl
  · refine .of_forall fun x => Prod.ext (add_zero _) ?_
    show (A (u x, H (u x))).2 + (Z (pos A H (u x)) - atEnd A H (pos A H (u x))) = _
    rw [arrival hr, add_sub_cancel]

section

variable (g U x p)

abbrev H₀ := fderiv ℝ (load U x) 0

abbrev wing (i : Fin 2) := phaseD (ray g) (x 0) (point U x) (p.time i)

abbrev middle := phaseD (ray g) (p.time 0) (ray g (x 0) (point U x) (p.time 0)) (p.time 1)

end

lemma law {G a} {f : Fin 2 → Profile} {M : End}
    (hJ : 2 ≤ J) (h : Goal Q) (hc : Carried (wing g U x p 1) Q G a)
    (hp : Planned g (x 0) (point U x) σ (p.time 0) (p.time 1) (H₀ U x) T M)
    (hl : Lives g (x 0) (point U x) (p.time 1))
    (s₁ : Shoots (J-1) p σ 0 (f 0) (wing g U x p 0) (H₀ U x) M)
    (s₂ : Shoots (J-1) p σ 1 (f 1) (middle g U x p) M (grad (G a))) :
    p.Law g U x σ f J (Q a) := by
  let A := wing g U x p 0
  let B := middle g U x p
  let C := phaseD (ray g) (p.time 1) (ray g (x 0) (point U x) (p.time 1)) (x 0)
  let L := (pos B M).comp (pos A (H₀ U x))
  have m := follow s₁ hp.reg1 (u := fun x => x) (.linear (plane (H₀ U x)))
  have m' := follow s₂ hp.reg2 m
  obtain ⟨Y, dy, y0, yb, ye⟩ := (hc.chart h).1
  have mg : Match (J-1) (p.graph g U x σ f)
      (fun v => (Y (L v), grad (Q a) (Y (L v)))) := by
    refine (m'.lin C).congr ?_
    have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [t.eventually ye] with v ev
    exact (congrArg C ev.symm).trans (hl.back_phaseD _)
  have mp : Match (J-1) (fun v => (p.graph g U x σ f v).1) (fun v => Y (L v)) := mg.lin π
  unfold Shoots at s₁ s₂
  refine ⟨fun i => ?_, fun i => ?_, mg.zero, mg.cd, ?_, ?_⟩
  · fin_cases i; exact s₁.zero; exact s₂.zero
  · fin_cases i; exact s₁.cd; exact s₂.cd
  · rw [mp.d_eq (by omega), fderiv_fun_comp 0
      (by rw [map_zero]; exact dy.differentiableAt (by simp)) L.differentiableAt,
      map_zero, L.fderiv]
    exact yb.comp (hp.reg2.bijective.comp hp.reg1.bijective)
  · have mq := (Match.self (h.grad_slice a) (h.grad_zero a)).comp mp
    exact (mg.lin ρ).eq.trans mq.eq.symm

public theorem makePairAPI [Profile.ImpulseDesign] [Profile.PotentialTheory] :
    PairAPI where
  pair {D _ _ _ Q} h {J} hJ {g U x S σ} hu hb := by
    have hh := symmetric_load hu
    have ht := symmetric_grad ((h.slice 0).contDiffAt.of_le (by decide)) (x := 0)
    obtain ⟨p, hl, M, hp⟩ := plan hb hh ht
    refine ⟨p, hl, fun B hB => ?_⟩
    have l i := hb.lives _ (hl.mem i)
    have hs i : Symplectic (wing g U x p i) := (l i).symplectic
    have hs' : Symplectic (middle g U x p) := ((l 0).changeStart (l 1)).symplectic
    obtain ⟨G, hG⟩ := transport h (hs 1) hp.regT
    have hess := (hG.self_of_nhds.chart h).2 hp.regT
    obtain ⟨f₂, T₂, t₂, fam₂, s₂⟩ := shoot hl hJ (hs'.symm hp.symmetric hp.reg2)
      (hG.mono fun _ h => h.germ) (by rw [hess]; exact hp.jump2) (hB 1)
    have e := grad_quad hp.symmetric
    have germ (a : D) : Germ (fun _ => quad M) a :=
      ⟨cd_quad.comp_contDiffAt _ contDiffAt_snd, by simp [quad], by rw [e, map_zero]⟩
    obtain ⟨f₁, T₁, t₁, fam₁, s₁⟩ := shoot hl hJ ((hs 0).symm hh hp.reg1)
      (.of_forall germ) (by rw [e, M.fderiv]; exact hp.jump1) (hB 0)
    rw [e] at s₁
    let T := (T₁ ∩ T₂) ∩ {a | Carried (wing g U x p 1) Q G a}
    refine ⟨T, inter_mem (inter_mem t₁ t₂) hG, ![f₁, f₂], fun i => ?_,
      fun i a ha => ?_, fun a ha => law hJ h ha.2 hp (l 1) (s₁ a ha.1.1).2 (s₂ a ha.1.2).2⟩
    · fin_cases i
      · exact fam₁.mono (fun _ h => h.1.1)
      · exact fam₂.mono (fun _ h => h.1.2)
    · fin_cases i
      · exact (s₁ a ha.1.1).1
      · exact (s₂ a ha.1.2).1

/-! ## Another projection lemma

Again by symplecticity we can arrange a regular projection through a
further leg from the output, by assigning target curvature appropriately:
varying by a definite direction avoids all but finitely many parameters.
This is for the special conformal knob in the joint high design.
-/

lemma linearIndep {ι : Type} (v : ι → X) (hne : ∀ i, v i ≠ 0)
    (h : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) : LinearIndependent ℝ v := by
  refine linearIndependent_iff'.mpr fun s c he i hi => ?_
  have hz := congrArg (dotProduct (v i)) he
  rw [dotProduct_zero, dotProduct_sum, Finset.sum_eq_single_of_mem i hi, dotProduct_smul] at hz
  · exact (smul_eq_zero.mp hz).resolve_right (mt dotProduct_self_eq_zero.mp (hne i))
  · intro j _ ne
    rw [dotProduct_smul, h i j (Ne.symm ne), smul_zero]

lemma Symplectic.definite (h : Symplectic A)
    {J : ℝ → (End)} {L : End} (hL : Injective L)
    (shift : ∀ a b : ℝ, a ≠ b → ∀ u v, J a u ⬝ᵥ v = J b v ⬝ᵥ u → L u ⬝ᵥ L v = 0) :
    ∀ᶠ a in cofinite, Bijective (pos A (J a)) := by
  let bad := {a | ¬Bijective (pos A (J a))}
  have k (a : bad) : ∃ u ≠ 0, pos A (J a) u = 0 := by
    by_contra! hh
    exact a.2 (invertible _ ((injective_iff_map_eq_zero _).mpr
      (fun x hx => by_contra fun ne => hh x ne hx))).bijective
  choose u hu he using k
  have vec (a : bad) : (A (u a, J a (u a))).1 = 0 := he a
  suffices LinearIndependent ℝ (fun a => L (u a)) from finite_coe_iff.mp this.finite
  refine linearIndep _ (fun a hz => hu a (hL (hz.trans (map_zero L).symm))) fun a b ne =>
    shift a b (mt Subtype.ext ne) _ _ (sub_eq_zero.mp ?_)
  change dtaut (u a, J a (u a)) (u b, J b (u b)) = 0
  rw [← h]
  simp only [dtaut, taut, vec, dotProduct_zero, sub_self]

lemma grad2_add {F G : X → ℝ} (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G) :
    fderiv ℝ (grad (fun x => F x + G x)) 0 =
      fderiv ℝ (grad F) 0 + fderiv ℝ (grad G) 0 := by
  rw [show grad (fun x => F x + G x) = _ from funext fun x =>
    grad_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  exact fderiv_fun_add ((hf.contDiffAt.grad (k := 1) le_rfl).differentiableAt (by simp))
    ((hg.contDiffAt.grad (k := 1) le_rfl).differentiableAt (by simp))

public lemma project (hl : Lives g a e b)
    {L : End} (hL : Injective L) {c : ℝ} (hc : c ≠ 0)
    {Q : ℝ → X → ℝ} (h : ContDiff ℝ 2 (Q 0))
    (hq : ∀ r x, Q r x = Q 0 x + r*c*(L x ⬝ᵥ L x)) :
    ∀ᶠ r in cofinite, Bijective fun y =>
      (phaseD (ray g) a e b (y, fderiv ℝ (grad (Q r)) 0 y)).1 := by
  let I := ContinuousLinearMap.id ℝ X
  let J r := fderiv ℝ (grad (Q r)) 0
  have hs : Symmetric (J 0) := symmetric_grad h.contDiffAt
  have p : ContDiff ℝ 2 (quad I) := cd_quad.of_le (by decide)
  have eq r u v : J r u ⬝ᵥ v = J 0 u ⬝ᵥ v + 2*r*c*(L u ⬝ᵥ L v) := by
    have d : ContDiff ℝ 2 (fun x => (2*r*c) • quad I (L x)) :=
      contDiff_const.fun_smul (p.comp L.contDiff)
    have w : Q r = fun x => Q 0 x + (2*r*c) • quad I (L x) := by
      funext x; rw [hq]
      simp only [quad, I, id_apply, smul_eq_mul]; ring
    unfold J
    rw [w, grad2_add h d, add_apply, add_dotProduct, grad2 d.contDiffAt,
      d2_pull _ p.contDiffAt, ← grad2 p.contDiffAt, grad_quad (show Symmetric I from
        fun x y => dotProduct_comm x y), I.fderiv]
    rfl
  refine Symplectic.definite hl.symplectic (J := J) hL (fun r s ne u v he => ?_)
  rw [eq, eq s, hs, dotProduct_comm (L v)] at he
  by_contra hz
  exact ne (mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ hc
    (mul_right_cancel₀ hz (add_left_cancel he))))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Weak.High.makePairAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High
