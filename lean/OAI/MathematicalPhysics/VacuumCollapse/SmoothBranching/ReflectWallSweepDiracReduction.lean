module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# PEC residuals and the exterior system

Here α=1. In the normalization c=1, the Dirac equation asserts

    Ĝ = torsion(F̂.e, R) - flip3 z,

where ^ denotes coframe components, R the diagonal curvature,
z the covariant derivative of ψ in coframe components. In particular,
on torsion-free configurations with ψ=0 it's exactly the exterior
equation G=0.

We use these relations:
* to express PEC residuals for estimates with approximate solutions;
* in both directions of the relation with CEFE (solving PEC, with
  constraint propagation, to get exact solutions; reading off PEC
  solutions from known solutions), so also for formal jets.

Contents
* `Reduction.G`, `EF_response`: differential formulas.
  Notation: `R` exterior residual, `response` Dirac system LHS,
  `aux` auxiliary ψ, `z` covariant derivative.
* Providers for `DecodeAPI` and `WallDecode`.
* `wall_z`: Neumann-like condition.

References: SB ADf, ADS xlocal. As noted at Basic, we make a variation
of the Maxwell reduction to work with Dirac on unconstrained spin
arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace ADS.Sweep
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Curvature calculation in frame -/

namespace Reduction
open SmoothBranching.Extensions
open scoped PolyFamily VRing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : V 4}

open TwoForm

lemma line {f : E → F} {x v : E} (hf : DifferentiableAt ℝ f x)
    {g : ℝ → F} (hg : DifferentiableAt ℝ g 0)
    (he : ∀ t : ℝ, f (x + t • v) = f x + t • g t) :
    fderiv ℝ f x v = g 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  refine (hf'.comp_hasDerivAt (0:ℝ) hl).unique ?_
  simp only [Function.comp_def, he]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul hg.hasDerivAt).const_add (f x))

/-- Action of varying coframe on a curvature tensor. -/
def bend (m : Mat 4 4) (r : Two LorAlg) : Two LorAlg :=
  let b := fun i j => sum4 fun a => m a i • r.get a j
  two fun i j => b i j - b j i

lemma pull_line (m : Mat 4 4) (r : Two LorAlg) (t : ℝ) :
    pull₂ (1+t • m) r = r + t • (bend m r + t • pull₂ m r) := by
  vring_mod [r, t]

def diagR (s : Spin) := diagonal (tail s)

def bendLine (s : Spin) (m : Mat 4 4) (s' : Spin) (t : ℝ) :=
  bend m (diagR s) + t • pull₂ m (diagR s) + curvature (1+t • m) s'

poly_compile [bend, diagR]

lemma d_curvature (s : Spin) (m : Mat 4 4) (s' : Spin) :
    fderiv ℝ (fun x : Mat 4 4 × Spin => curvature x.1 x.2) (1, s) (m, s') =
      bend m (diagR s) + diagR s' := by
  have h : DifferentiableAt ℝ (bendLine s m s') 0 := by poly_fam
  rw [line (by poly_fam) h]
  · simp only [bendLine, curvature, zero_smul, add_zero, pull₂_one]; rfl
  intro t
  have he : diagR (s+t • s') = diagR s + t • diagR s' := by vring
  change pull₂ (1+t • m) (diagR (s+t • s')) = pull₂ 1 (diagR s) + _
  rw [he, pull₂_one, pull₂_add, pull₂_smul, pull_line, bendLine,
    smul_add t (_ + _) (curvature _ _), ← add_assoc]
  rfl

lemma pd_curvature {s : V 4 → Spin} {m : V 4 → Mat 4 4}
    (hm : DifferentiableAt ℝ m p) (hs : DifferentiableAt ℝ s p)
    (h : m p = 1) (i : Fin 4) :
    pd i (fun q => curvature (m q) (s q)) p =
      bend (pd i m p) (diagR (s p)) + diagR (pd i s p) := by
  let f := fun x : Mat 4 4 × Spin => curvature x.1 x.2
  have hf : DifferentiableAt ℝ f (m p, s p) := by unfold f; poly_fam
  change pd i (f ∘ fun q => (m q, s q)) p = _
  rw [pd_comp hf (hm.prodMk hs), pd_prodMk hm hs, h]
  exact d_curvature ..

/-- Torsion insertion, in the coframe. -/
def torsion (s : Spin) (F : Two TAlg) : Tri LorAlg :=
  torsionOp (map₂ TAlg.e F) (diagR s)

/-- Covariant one-form ∇ψ in a coframe, given connection and
spin partials expressed there. -/
def zed (A : Frm TAlg) (s : Spin) (ds : Frm Spin) : Spin :=
  fun i => ds i 0 + (A i).op (s 0)

poly_compile [torsion, zed]

/-- Substituting d(curvature) in G. In the cyclic sum,
the variation via the coframe combines to torsion insertion
of dA; the lower spin row uses the quadratic correction,
so the formula is in terms of the torsion F.e. -/
lemma bent_G (I : Tcr) (A : Frm TAlg) (dA : Frm (Frm TAlg))
    (s : Spin) (ds : Frm Spin) (c : ℝ) :
    resG I A (c • diagR s)
      (d₂ (fun i => c •
        (bend (legsMat (legs (dA i))) (diagR s) + diagR (ds i)))) 0 =
    c • (torsion s (resF I A (c • diagR s) (d₁ dA)) +
      flip3 (Sweep.dirac ds + lowerSpin A s - zed A s ds)) := by
  vring_mod [A, s, c]

lemma framed_G {s : V 4 → Spin} {u : V 4 → Raw} {c : ℝ}
    (hs : DifferentiableAt ℝ s p) (hu : DifferentiableAt ℝ u p)
    (hm : (u p).cof = 1)
    (h : ∀ q, (u q).r = c • curvature (u q).cof (s q)) :
    (unsplitAt u p 0).G =
    c • (torsion (s p) (unsplitAt u p 0).F +
      flip3 (Sweep.dirac (parts s p) + lowerSpin (u p).A (s p) -
        zed (u p).A (s p) (parts s p))) := by
  let A := fun q => (u q).A
  have ha : DifferentiableAt ℝ A p := hu.snd.fst
  let L : Frm TAlg →L[ℝ] Mat 4 4 :=
    (IsLinearMap.mk' (fun a => legsMat (legs a)) (by poly_fam)).toContinuousLinearMap
  have hp : parts (fun q => (u q).r) p =
      (fun i => c • (bend (legsMat (legs (parts A p i))) (diagR (s p)) +
        diagR (parts s p i))) := by
    rw [funext h]
    funext i
    change pd i (fun q => c • curvature (L (A q)) (s q)) p = _
    have hma : DifferentiableAt ℝ (fun q => L (A q)) p := L.differentiableAt.comp p ha
    rw [pd_fun_const_smul, pd_curvature hma hs hm i,
      pd_clm_comp L ha]
    rfl
  change resG (u p).I (u p).A (u p).r (d₂ (parts _ p)) 0 =
    c • (torsion _ (resF _ _ (u p).r _) + _)
  rw [h p, hm, curvature, pull₂_one, hp]
  exact bent_G ..

lemma parts_pull {y : V 4 → V 4} {s : V 4 → E}
    (hs : DifferentiableAt ℝ s (y p)) (hy : DifferentiableAt ℝ y p) :
    parts (s ∘ y) p = pull₁ (jacmat y p) (parts s (y p)) := by
  funext i
  rw [parts, pd_comp hs hy, fderiv_apply_eq_sum_pd, pull₁, push, sum4_eq]
  rfl

lemma affine (m : Mat 4 4) (p : V 4) :
    ∃ y : V 4 → V 4, y 0 = p ∧ jacmat y 0 = m ∧ ContDiff ℝ ∞ y := by
  refine ⟨fun q => matCL 4 4 m q + p, by simp, (matCL 4 4).injective ?_,
    (matCL _ _ m).contDiff.add contDiff_const⟩
  rw [matCL_jacmat, fderiv_add_const, ContinuousLinearMap.fderiv]

lemma unsplit_pull [TransformAPI] {u : V 4 → Raw} {y : V 4 → V 4}
    (hu : DifferentiableAt ℝ u (y p)) (hy : ContDiffAt ℝ 2 y p) :
    unsplitAt (pullRaw u y) p 0 =
      pullRes (jacmat y p) (unsplitAt u (y p) 0) := by
  rw [← unsplit_pullRaw hu hy, pull₃_zero_current]

lemma exterior_G [TransformAPI] {s : V 4 → Spin} {u : V 4 → Raw} {c : ℝ}
    (hs : DifferentiableAt ℝ s p) (hu : ContDiffAt ℝ 1 u p)
    (hm : (u p).cof.det ≠ 0)
    (h : ∀ q, (u q).r = c • curvature (u q).cof (s q)) :
    let m := (u p).cof
    let R := unsplitAt u p 0
    let ds := pull₁ m⁻¹ (parts s p)
    let A := pull₁ m⁻¹ (u p).A
    pull₃ m⁻¹ R.G =
    c • (torsion (s p) (pull₂ m⁻¹ R.F) +
      flip3 (Sweep.dirac ds + lowerSpin A (s p) - zed A (s p) ds)) := by
  obtain ⟨y, h0, hj, hy⟩ := affine (u p).cof⁻¹ p
  let v := pullRaw u y
  have hy₂ : ContDiffAt ℝ 2 y 0 := hy.contDiffAt.of_le (by decide)
  have hy₁ := hy₂.differentiableAt (by decide)
  rw [← h0] at hs hu
  have hv : DifferentiableAt ℝ v 0 :=
    (cd_pullRaw hu hy₂).differentiableAt one_ne_zero
  have he (q) : (v q).r = c • curvature (v q).cof ((s ∘ y) q) := by
    rw [pullRaw_r, h, pull₂_smul, curvature, pullRaw_cof, curvature, pull₂_mul]
    rfl
  have h1 : (v 0).cof = 1 := by
    rw [pullRaw_cof, hj, h0]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)
  have r := framed_G (hs.comp _ hy₁) hv h1 he
  dsimp only [v] at r
  rw [unsplit_pull (hu.differentiableAt one_ne_zero) hy₂, parts_pull hs hy₁,
    Function.comp_apply, pullRaw_A, hj, h0] at r
  exact r

def cov (A : Frm TAlg) (ψ : LorAlg) (dψ : Spin) : Spin :=
  fun i => dψ i + (A i).op ψ

poly_compile [cov]

lemma zed_cov (A : Frm TAlg) (s : Spin) (ds : Frm Spin) :
    zed A s ds = cov A (s 0) (fun i => ds i 0) := rfl

lemma cov_pull (m : Mat 4 4) (A : Frm TAlg) (ψ : LorAlg) (dψ : Spin) :
    cov (pull₁ m A) ψ (pull₁ m dψ) = pull₁ m (cov A ψ dψ) := by
  vring_mod [ψ]

lemma cov_zero (A : Frm TAlg) : cov A 0 0 = 0 := by vring

/-! ## Relation with PEC -/

variable {P : Problem} {w : V 4 → State}

/-- Constraint residual fields. -/
def R (P : Problem) (w : V 4 → State) (p : V 4) : Res :=
  unsplitAt (P.raw w) p 0

def spin (w : V 4 → State) (p : V 4) := (w p).spin
def aux (w : V 4 → State) (p : V 4) := (w p).ψ

/-- Response, also the forcing that realizes w. Independent of the prescribed forcing. -/
def response (P : Problem) (w : V 4 → State) (p : V 4) :=
  P.resid w p + P.source w p

def nabla (P : Problem) (w : V 4 → State) (p : V 4) :=
  cov (P.raw w p).A (aux w p) (parts (aux w) p)

/-- Covariant derivative of ψ in coframe. -/
def z (P : Problem) (w : V 4 → State) (p : V 4) :=
  pull₁ (P.cof w p)⁻¹ (nabla P w p)

lemma z_eq (P : Problem) (hw : DifferentiableAt ℝ w p) :
    z P w p =
      zed (pull₁ (P.cof w p)⁻¹ (P.raw w p).A)
        (spin w p) (pull₁ (P.cof w p)⁻¹ (parts (spin w) p)) := by
  rw [z, nabla, zed_cov, ← cov_pull]
  have h : parts (aux w) p = (fun i => parts (spin w) p i 0) :=
    funext fun _ => pd_apply (show DifferentiableAt ℝ (spin w) p from hw.snd) 0
  rw [h]
  rfl

lemma slow_one : slow 1 = fun _ => 1 := by
  funext i; fin_cases i <;> rfl

lemma slowParts_one (f : V 4 → E) : slowParts 1 f p = parts f p := by
  funext i
  simp [slowParts, slow_one]

lemma response_eq (hα : P.α = 1) (w : V 4 → State) (p : V 4) :
    response P w p = principal (P.cof w p) (parts w p) +
      lower P.c (P.a p) (parts P.a p) (w p) := by
  rw [response, Problem.resid, sub_add_cancel, hα, slowParts_one, slowParts_one]

lemma G [TransformAPI] (hα : P.α = 1)
    (hw : ContDiffAt ℝ 1 w p) (ha : ContDiffAt ℝ 1 P.a p)
    (hm : (P.cof w p).det ≠ 0) :
    pull₃ (P.cof w p)⁻¹ (R P w p).G =
      P.c • (torsion (spin w p) (pull₂ (P.cof w p)⁻¹ (R P w p).F) +
        flip3 ((response P w p).spin - z P w p)) := by
  rw [z_eq P (hw.differentiableAt one_ne_zero)]
  have hs : DifferentiableAt ℝ (spin w) p := (hw.differentiableAt one_ne_zero).snd
  have e : (response P w p).spin =
      Sweep.dirac (pull₁ (P.cof w p)⁻¹ (parts (spin w) p)) +
        lowerSpin (pull₁ (P.cof w p)⁻¹ (P.raw w p).A) (spin w p) := by
    have he : parts (spin w) p = (fun i => (parts w p i).spin) :=
      funext fun _ => pd_snd (hw.differentiableAt one_ne_zero)
    rw [response_eq hα, he, show (P.raw w p).A = (w p).A (P.a p) from rfl]
    unfold Problem.cof spin
    rfl
  rw [e, show P.cof w p = (P.raw w p).cof from rfl]
  unfold R
  exact exterior_G hs (Problem.cd_raw (P := P) hw ha) hm (c := P.c) (fun _ => rfl)

/-- Tractor field and connection mixed components. -/
def EF (r : Res) : Tr := (r.E 0, r.F.1)

poly_compile [EF]

lemma EF_response (hα : P.α = 1)
    (hw : DifferentiableAt ℝ w p) (ha : DifferentiableAt ℝ P.a p) :
    EF (R P w p) = (response P w p).tr := by
  let I : State →L[ℝ] Tcr := (ContinuousLinearMap.fst ℝ ..).comp Symbol.projTr
  let A : (State × TAlg) →L[ℝ] Frm TAlg :=
    (IsLinearMap.mk' (fun x : State × TAlg => x.1.A x.2) (by poly_fam)).toContinuousLinearMap
  have hi : parts (fun q => (P.raw w q).I) p = (fun i => (parts w p i).I) :=
    funext fun _ => pd_clm_comp I hw
  have he : parts (fun q => (P.raw w q).A) p =
      (fun i => (parts w p i).A (parts P.a p i)) := by
    funext i
    change pd i (fun q => A (w q, P.a q)) p = _
    rw [pd_clm_comp A (hw.prodMk ha), pd_prodMk hw ha]
    rfl
  rw [response_eq hα, R, unsplitAt, hi, he]
  apply Prod.ext
  · rfl
  funext i
  let v := (parts w p 0).tr.2 i
  let d := tail (parts P.a p) i
  let b := (P.a p).br ((w p).tr.2 i)
  let m := insertJ (w p).I ((P.raw w p).r.1 i)
  have h : v - d + b - m = v + (-d + b - m) := by abel
  fin_cases i <;> exact h

lemma z_zero {P : Problem} {w : V 4 → State}
    (h : aux w = fun _ => 0) : z P w p = 0 := by
  have he : parts (aux w) p = 0 := by
    rw [h]; exact funext fun _ => pd_const 0
  rw [z, nabla, he, h, cov_zero]
  exact map_zero (pull₁L _)

/-! ## Reading the PEC residual in terms of R -/

def drop (m : Mat 4 4) (s : Spin) (r : Res) : State :=
  (EF r, flip3 (pull₃ m⁻¹ r.G - torsion s (pull₂ m⁻¹ r.F)))

lemma drop_zero (m : Mat 4 4) (s : Spin) : drop m s 0 = 0 := by
  have hl : IsLinearMap ℝ (drop m s) := by poly_fam
  exact hl.map_zero

lemma flip_flip (x : Spin) : flip3 (flip3 x) = x := by vring

lemma read_response [TransformAPI] (hα : P.α = 1) (hc : P.c = 1)
    (hw : ContDiffAt ℝ 1 w p) (ha : ContDiffAt ℝ 1 P.a p)
    (hm : (P.cof w p).det ≠ 0) (hz : z P w p = 0) :
    drop (P.cof w p) (spin w p) (R P w p) = response P w p := by
  rw [drop, EF_response hα (hw.differentiableAt one_ne_zero) (ha.differentiableAt one_ne_zero),
    G hα hw ha hm, hc, one_smul, add_sub_cancel_left, hz, sub_zero, flip_flip]
  rfl

/-! ## Encoding from spatial fields

To express the PEC residual in terms of unsplit CEFE on the input u
(prior to encoding/recovery), we need a one-jet error map.
-/

def onJet (f : Raw × Res → Raw) (x : (Raw × Frm Raw) × (Res × Frm Res)) : Raw × Frm Raw :=
  let y := (x.1.1, x.2.1)
  (f y, fun i => fderiv ℝ f y (x.1.2 i, x.2.2 i))

variable {f : Raw × Res → Raw} {k : ℕ∞ω}

lemma cd_onJet {x : (Raw × Frm Raw) × (Res × Frm Res)}
    (h : ContDiffAt ℝ (k+1) f (x.1.1, x.2.1)) :
    ContDiffAt ℝ k (onJet f) x := by
  refine (ContDiffAt.prodMk ?_ (contDiffAt_pi.mpr fun i => ?_))
  · exact (h.of_le (by simp)).comp x (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd.fst)
  · refine ((h.fderiv_right le_rfl).comp x (contDiffAt_id.fst.fst.prodMk
      contDiffAt_id.snd.fst)).clm_apply ?_
    poly_fam

lemma onJet_zero (h : ∀ x, f (x, 0) = x) {x : Raw × Frm Raw}
    (hf : DifferentiableAt ℝ f (x.1, 0)) :
    onJet f (x, 0) = x := by
  let L : Raw →L[ℝ] Raw × Res := (ContinuousLinearMap.id ℝ _).prod 0
  have he : f ∘ L = id := funext h
  have hd := hf.hasFDerivAt.comp x.1 L.hasFDerivAt
  rw [he] at hd
  exact Prod.ext (h _) (funext fun i =>
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id x.1)) (x.2 i))

lemma onJet_comp {u : V 4 → Raw} {r : V 4 → Res}
    (hu : DifferentiableAt ℝ u p) (hr : DifferentiableAt ℝ r p)
    (hf : DifferentiableAt ℝ f (u p, r p)) :
    onJet f ((u p, parts u p), (r p, parts r p)) =
      (f (u p, r p), parts (fun q => f (u q, r q)) p) := by
  refine Prod.ext rfl (funext fun i => ?_)
  symm
  change pd i (fun q => f (u q, r q)) p = _
  rw [pd_fun_comp (f := fun q => (u q, r q)) hf (hu.prodMk hr), pd_prodMk hu hr]
  rfl

def jetErr (f : Raw × Res → Raw) (x : (Raw × Frm Raw) × (Res × Frm Res)) : Res :=
  let D := fun y : Raw × Frm Raw => unsplitRaw y.1 y.2 0
  x.2.1 + (D (onJet f x) - D x.1)

lemma cd_jetErr {x : (Raw × Frm Raw) × (Res × Frm Res)}
    (h : ContDiffAt ℝ (k+1) f (x.1.1, x.2.1)) :
    ContDiffAt ℝ k (jetErr f) x := by
  poly_fam [onJet]
  exact cd_onJet h

lemma jetErr_zero (h : ∀ x, f (x, 0) = x) {x : Raw × Frm Raw}
    (hf : DifferentiableAt ℝ f (x.1, 0)) :
    jetErr f (x, 0) = 0 := by
  unfold jetErr
  rw [onJet_zero h hf]
  dsimp only
  rw [sub_self, add_zero]; rfl

def defects (u : V 4 → Raw) (p : V 4) := unsplitAt u p 0

lemma defects_H (u : V 4 → Raw) (p : V 4) :
    (defects u p).H = hWedge (legs (u p).A) (u p).r := by
  have h : hTarget (u p).I.Ω 0 = 0 :=
    funext fun _ => Prod.ext rfl (smul_zero _)
  change resH _ _ _ 0 = _
  rw [resH, h, sub_zero]

lemma cd_defects {u : V 4 → Raw}
    (hu : ContDiffAt ℝ (k+1) u p) : ContDiffAt ℝ k (defects u) p :=
  Problem.cd_unsplit hu contDiffAt_const

lemma jetErr_eq {u g : V 4 → Raw}
    (hu : ContDiffAt ℝ 2 u p) (hf : DifferentiableAt ℝ f (u p, defects u p))
    (he : g =ᶠ[𝓝 p] fun q => f (u q, defects u q)) :
    jetErr f ((u p, parts u p), (defects u p, parts (defects u) p)) = defects g p := by
  have hud := hu.differentiableAt (by decide)
  have hr := (cd_defects (k := 1) hu).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ g p :=
    (hf.comp p (f := fun q => (u q, defects u q)) (hud.prodMk hr)).congr_of_eventuallyEq he
  have hp : parts (fun q => f (u q, defects u q)) p = parts g p := funext fun _ => he.symm.pd_eq
  dsimp only [jetErr]
  rw [onJet_comp hud hr hf, hp, ← he.eq_of_nhds]
  dsimp only [defects]
  rw [unsplitAt_eq hud, unsplitAt_eq hg, add_sub_cancel]

def readState (x : Raw) := stateOf x.spatial

lemma cd_readState [StateAPI] {x : Raw} (hx : TimeFrame x.cof) :
    ContDiffAt ℝ k readState x := by
  have h : TimeFrame ((stateOf x.spatial).cof (x.A 0)) := by rwa [stateOf_spatial_cof]
  exact (cd_stateOf k h).comp _ (show ContDiffAt ℝ k Raw.spatial x by poly_fam)

lemma frame_near {x : Raw} (hx : TimeFrame x.cof) : ∀ᶠ y in 𝓝 x, TimeFrame y.cof :=
  (show ContinuousAt Raw.cof x by poly_fam).eventually hx.eventually

/-- Standard gauge for encoding a given raw field. -/
def canon (u : V 4 → Raw) : Problem := { a := fun q => (u q).A 0 }

lemma raw_canon (u : V 4 → Raw) :
    (canon u).raw (readState ∘ u) = recode ∘ u := rfl

lemma cof_canon (u : V 4 → Raw) :
    (canon u).cof (readState ∘ u) p = (u p).cof :=
  stateOf_spatial_cof _

lemma canon_response [TransformAPI] [StateAPI] {u : V 4 → Raw}
    (hu : ContDiffAt ℝ 1 u p) (ht : TimeFrame (u p).cof) :
    (canon u).resid (readState ∘ u) p =
      drop (u p).cof (readState (u p)).spin (defects (recode ∘ u) p) := by
  have ha : ContDiffAt ℝ 1 (canon u).a p := by
    poly_fam; exact hu
  have hw := (cd_readState ht).comp _ hu
  have hm := ht.det
  rw [← cof_canon (p := p)] at hm ⊢
  have h := read_response (P := canon u) rfl rfl hw ha hm (z_zero rfl)
  rw [response, show (canon u).source _ p = 0 from rfl, add_zero,
    R, raw_canon] at h
  exact h.symm

lemma fill [StateAPI] :
    ∃ f : Raw × Res → Raw, (∀ x, f (x, 0) = x) ∧
      (∀ x, TimeFrame x.cof → ∀ k b, ContDiffAt ℝ k f (x, b)) ∧
      ∀ (u : V 4 → Raw) p, TimeFrame (u p).cof →
        recode (u p) = f (u p, defects u p) := by
  obtain ⟨e, h⟩ := recode_error
  refine ⟨fun x => x.1 + (e (x.1, x.2.H) - e (x.1, 0)), ?_, ?_, ?_⟩
  · exact fun x => add_eq_left.mpr (sub_self (e (x, 0)))
  · intro x hx k b
    exact contDiffAt_id.fst.add (((h x hx).1 k b.H |>.comp (x, b) (f := fun y => (y.1, y.2.H))
      (show ContDiffAt ℝ k (fun y : Raw × Res => (y.1, y.2.H)) (x, b) by poly_fam)).sub
      (((h x hx).1 k 0).comp (x, b) (f := fun y => (y.1, 0))
        (contDiffAt_id.fst.prodMk contDiffAt_const)))
  · intro u p ht
    dsimp only
    rw [defects_H, (h _ ht).2.1, sub_zero, ← (h _ ht).2.2, add_sub_cancel]

poly_compile [drop]

theorem makeDecode [TransformAPI] [StateAPI] : DecodeAPI where
  decoded_residual := by
    obtain ⟨f, hz, hs, hf⟩ := fill
    refine ⟨fun x => drop x.1.1.cof (readState x.1.1).spin (jetErr f x), ?_, ?_⟩
    · intro s ht
      constructor
      · intro k b
        poly_fam [readState, jetErr]
        · exact (cd_readState ht).comp (s, b) (f := fun x => x.1.1) contDiffAt_id.fst.fst
        · exact cd_jetErr (hs _ ht _ _)
        · exact ht.det
      · dsimp only
        rw [jetErr_zero hz ((hs _ ht 1 _).differentiableAt one_ne_zero), drop_zero]
    · intro u p hu ht
      change (canon u).resid _ p =
        drop (u p).cof (readState (u p)).spin
          (jetErr f ((u p, parts u p), (defects u p, parts (defects u) p)))
      exact (canon_response (hu.of_le (by decide)) ht).trans (congrArg _ (jetErr_eq hu
        ((hs _ ht 1 _).differentiableAt one_ne_zero)
        ((hu.continuousAt.eventually (frame_near ht)).mono fun q hq => hf u q hq)).symm)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Reduction.makeDecode

/-! ## Along the wall -/

open Drum Parity

variable {u : V 4 → Raw} {d : Drum}

/-- Tractor and tangential connection track the shadow. -/
def AtShadow (P : Problem) (d : Drum) (u : V 4 → Raw) (p : V 4) : Prop :=
  (u p).I = (P.shadow p).I ∧
    pull₁ (d.tang p) (u p).A = pull₁ (d.tang p) (P.shadow p).A

lemma tangent_jac {y : V 4 → V 4} (hy : DifferentiableAt ℝ y p)
    (h : ∀ᶠ q in 𝓝 p, y q ∈ d.wall) :
    d.tang (y p) * jacmat y p = jacmat y p := by
  have he : d.retract ∘ y =ᶠ[𝓝 p] y := h.mono (fun _ hq => retract_eq hq)
  rw [← jacmat_retract h.self_of_nhds, ← jacmat_comp (differentiableAt_retract h.self_of_nhds) hy,
    he.jacmat_eq]

lemma congr_defects {v : V 4 → Raw} (he : u =ᶠ[𝓝 p] v) :
    defects u p = defects v p := by
  unfold defects unsplitAt
  rw [he.eq_of_nhds]
  congr 1
  · exact funext fun _ => (he.fun_comp Raw.I).pd_eq
  · exact congrArg d₁ (funext fun _ => (he.fun_comp Raw.A).pd_eq)
  · exact congrArg d₂ (funext fun _ => (he.fun_comp Raw.r).pd_eq)

lemma defects_tang [TransformAPI] (hp : p ∈ d.wall)
    (hu : DifferentiableAt ℝ u p) :
    defects (pullRaw u d.retract) p = pullRes (d.tang p) (defects u p) := by
  unfold defects
  rw [unsplit_pull (y := d.retract) (by rwa [retract_eq hp])
    (contDiffAt_retract hp), jacmat_retract hp, retract_eq hp]

lemma wallEF [TransformAPI] (hα : P.α = 1)
    (hp : p ∈ d.wall) (hv : P.Valid d p) (hu : DifferentiableAt ℝ u p)
    (h : ∀ᶠ q in 𝓝[d.wall] p, AtShadow P d u q) :
    pull₁ (d.tang p) (defects u p).E = 0 ∧
    pull₂ (d.tang p) (defects u p).F = -wallTest (d.conormal p) (u p).I (u p).r := by
  -- After pullback along the retraction, u is unchanged if we
  -- replace its tractor and connection by those of the shadow.
  let v : V 4 → Raw := fun q => ((P.shadow q).I, (P.shadow q).A, (u q).r)
  have hz := (hv.cd_shadow hp).differentiableAt one_ne_zero
  have hv' : DifferentiableAt ℝ v p := hz.fst.prodMk (hz.snd.prodMk hu.snd.snd)
  have he : pullRaw u d.retract =ᶠ[𝓝 p] pullRaw v d.retract := by
    have hw : ∀ᶠ q in 𝓝 p, d.retract q ∈ d.wall :=
      (tendsto_retract hp).eventually self_mem_nhdsWithin
    filter_upwards [(tendsto_retract hp).eventually h, eventually_depth_wall hp,
      eventually_eventually_nhds.mpr hw] with q hq dq hwq
    have hy := (contDiffAt_retract' dq (k := 1)).differentiableAt one_ne_zero
    refine Prod.ext hq.1 (Prod.ext ?_ rfl)
    change (pullRaw _ _ _).A = (pullRaw _ _ _).A
    rw [pullRaw_A, pullRaw_A, ← tangent_jac hy hwq, pull₁_mul, pull₁_mul, hq.2]
    rfl
  have hpull := congr_defects he
  rw [defects_tang hp hu, defects_tang hp hv'] at hpull
  have law := (hv.wallLaw hp).law
  constructor
  · refine (congrArg Res.E hpull).trans ?_
    have he := law.par_eq
    rw [hα, slowParts_one] at he
    exact he
  · refine (congrArg Res.F hpull).trans ?_
    have he := law.flat
    rw [hα, slowParts_one] at he
    let Q : Two TAlg →ₗ[ℝ] Two TAlg := pull₂L (d.tang p)
    change Q _ = 0 at he
    rw [(h.self_of_nhdsWithin hp).1]
    change Q (curv (P.shadow p).A (d₁ (parts (fun q => (P.shadow q).A) p)) - _) = _
    rw [map_sub, he, zero_sub]
    rfl

/-- Reading wall parity from F and algebraic recovery error. h holds
the latter as a Raw increment (only r component used here). -/
def traceRead (ν : V 4) (x : Raw) (F : Two TAlg) (h : Raw) : State :=
  let n := tail x.I.n
  let W := wallTest ν x.I h.r - pull₂ (plane ν) F
  (0, read n (pull₂ (x.cof⁻¹ * plane (normal4 n)) (map₂ (fun a : TAlg => -a.p) W)))

poly_compile [traceRead]

lemma traceRead_zero (ν : V 4) (x : Raw) : traceRead ν x 0 0 = 0 :=
  (plin% (fun z : Two TAlg × Raw => traceRead ν x z.1 z.2)).map_zero

lemma boundary_read [TransformAPI] (hα : P.α = 1)
    (hp : p ∈ d.wall) (hv : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hu : DifferentiableAt ℝ u p) (hd : (u p).cof.det ≠ 0)
    (h : ∀ᶠ q in 𝓝[d.wall] p, AtShadow P d u q) :
    P.gap d (readState ∘ u) p =
      traceRead (d.conormal p) (u p) (defects u p).F (recode (u p) - u p) := by
  have val := hv.self_of_nhdsWithin hp
  have hu0 := h.self_of_nhdsWithin hp
  have hi := hu0.1
  have ha := hu0.2
  have ht : (P.shadow p).A 0 = (u p).A 0 := by
    rw [← Problem.pull₁_tang_zero d p (P.shadow p).A, ← ha, Problem.pull₁_tang_zero]
  let N := (u p).I.n
  have had : Adapted (u p).I := hi.symm ▸ (val.wallLaw hp).law.adap
  have hal : Symbol.Aligned (u p).cof (d.conormal p) (tail N) := by
    apply aligned_of_tangent had.unit hd
    rw [normal4_tail had, hi]
    exact Problem.tangent hp hv ha
  refine Prod.ext ((traceGap_tr_iff ht).mpr ⟨hi, ?_⟩) ?_
  · change pull₁ _ ((stateOf _).A _) = _
    rw [stateOf_spatial_A]
    exact ha
  let s := (readState (u p)).spin
  dsimp only [Problem.gap, traceGap, traceRead, Function.comp_apply, Shadow.normal]
  have e : (recode (u p)).r = curvature (u p).cof s := by
    change (1:ℝ) • curvature ((stateOf (u p).spatial).cof ((u p).A 0)) s = _
    rw [stateOf_spatial_cof, one_smul]
  let W : Two LorAlg →ₗ[ℝ] Two TAlg :=
    IsLinearMap.mk' (wallTest (d.conormal p) (u p).I) (by poly_fam)
  have k : W ((recode (u p)).r - (u p).r) - pull₂ (d.tang p) (defects u p).F =
      W (curvature (u p).cof s) := by
    rw [(wallEF hα hp val hu h).2, map_sub, e, sub_neg_eq_add]
    exact sub_add_cancel ..
  dsimp only [W, IsLinearMap.mk'_apply] at k
  erw [show (recode (u p) - u p).r = (recode (u p)).r - (u p).r from rfl,
    show plane (d.conormal p) = d.tang p from rfl, k, ← hi]
  exact (read_wall (normal4_tail had).symm hd hal (show s 0 = 0 from rfl)).symm

lemma recode_zero [StateAPI] {u : V 4 → Raw} (ht : TimeFrame (u p).cof)
    (hz : (defects u p).H = 0) : recode (u p) = u p :=
  recode_eq_self ht ((defects_H _ _).symm.trans hz)

lemma gap_zero [TransformAPI] [StateAPI] (hα : P.α = 1)
    (hp : p ∈ d.wall) (hv : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hu : DifferentiableAt ℝ u p) (ht : TimeFrame (u p).cof)
    (h : ∀ᶠ q in 𝓝[d.wall] p, AtShadow P d u q)
    (hf : (defects u p).F = 0)
    (hh : (defects u p).H = 0) :
    P.gap d (readState ∘ u) p = 0 := by
  rw [boundary_read hα hp hv hu ht.det h, hf, recode_zero ht hh, sub_self, traceRead_zero]

lemma ev_diff {U : V 4 → Raw} (h : ContDiffAt ℝ ∞ U p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ U q :=
  ((h.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
    fun _ h => h.differentiableAt one_ne_zero

lemma agree_defects {v : V 4 → Raw} (h : Agree u v p) :
    Agree (defects u) (defects v) p := by
  have hp : Agree (parts u) (parts v) p := .pi h.pd
  refine ((h.prodMk hp).post
    (i := fun x => unsplitRaw x.1 x.2 0) (by poly_fam)).congr ?_ ?_
  · exact (ev_diff h.left).mono fun _ h => (unsplitAt_eq h 0).symm
  · exact (ev_diff h.right).mono fun _ h => (unsplitAt_eq h 0).symm

lemma retract_agree {f g : V 4 → E} (h : Agree f g p) (hp : p ∈ d.wall) :
    Agree (f ∘ d.retract) (g ∘ d.retract) p :=
  .comp (f := d.retract) (g := d.retract) (f' := f) (g' := g)
    (by rwa [retract_eq hp]) (.refl (contDiffAt_retract hp))

lemma formal_gap [TransformAPI] [StateAPI] (hα : P.α = 1)
    (hp : p ∈ d.wall) (hv : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hu : ContDiffAt ℝ ∞ u p) (ht : TimeFrame (u p).cof)
    (h : ∀ᶠ q in 𝓝[d.wall] p, AtShadow P d u q)
    (he : FlatAt (defects u ∘ d.retract) p) :
    FlatAt (P.gap d (readState ∘ u) ∘ d.retract) p := by
  obtain ⟨f, h0, hs, hf⟩ := fill
  let W := fun x : V 4 × Raw × Res => traceRead x.1 x.2.1 x.2.2.F (f x.2 - x.2.1)
  have hw : ContDiffAt ℝ ∞ W
      (d.conormal (d.retract p), u (d.retract p), defects u (d.retract p)) := by
    rw [retract_eq hp]
    unfold W
    poly_fam
    · exact (hs _ ht _ _).comp _ (f := Prod.snd) contDiffAt_id.snd
    · exact ht.det
  refine ((Agree.prodMk (retract_agree (.refl (d.contDiff_conormal.contDiffAt)) hp)
    ((retract_agree (.refl hu) hp).prodMk he.agree)).post hw).congr ?_ ?_ |>.zero
  · have ht' := hu.continuousAt.eventually (frame_near ht)
    have t := tendsto_retract hp
    filter_upwards [t self_mem_nhdsWithin,
      t.eventually (eventually_nhdsWithin_of_eventually_nhds (ev_diff hu)),
      t.eventually (eventually_nhdsWithin_of_eventually_nhds ht'),
      t.eventually (eventually_eventually_nhdsWithin.mpr hv),
      t.eventually (eventually_eventually_nhdsWithin.mpr h)]
      with q hq hu ht hv h
    change d.retract q ∈ d.wall at hq
    dsimp only [W, Function.comp_apply]
    rw [boundary_read hα hq hv hu ht.det h, hf _ _ ht]
  · refine .of_forall fun _ => ?_
    dsimp only [W]
    rw [h0, sub_self]
    exact traceRead_zero ..

lemma impose {P : Problem}
    (hu : ContDiffAt ℝ ∞ u p)
    (hi : FlatAt ((fun q => (u q).I - (P.shadow q).I) ∘ d.retract) p)
    (ha : FlatAt ((fun q =>
      pull₁ (d.tang q) (u q).A - pull₁ (d.tang q) (P.shadow q).A) ∘ d.retract) p) :
    ∃ v, Agree u v p ∧ ∀ q ∈ d.wall, AtShadow P d v q := by
  let w : V 4 → Raw := fun q => ((u q).I - (P.shadow q).I,
    pull₁ (d.tang q) (u q).A - pull₁ (d.tang q) (P.shadow q).A, 0)
  have hw : FlatAt (w ∘ d.retract) p := hi.prodMk (ha.prodMk .zero)
  refine ⟨fun q => u q - w (d.retract q), Agree.of_flat hu
    (hw.congr (.of_forall fun _ => (sub_sub_cancel _ _).symm)), ?_⟩
  intro q hq
  dsimp only [AtShadow]
  rw [retract_eq hq]
  let L : Frm TAlg →ₗ[ℝ] Frm TAlg := pull₁L (d.tang q)
  have hL (a) : L (L a) = L a := by
    change pull₁ _ (pull₁ _ _) = _
    rw [← pull₁_mul, tang_idem hq]; rfl
  refine ⟨sub_sub_cancel .., ?_⟩
  change L ((u q).A - (L (u q).A - L (P.shadow q).A)) = L _
  rw [map_sub, map_sub, hL, hL, sub_sub_cancel]

lemma raw_read [StateAPI] {κ : ℝ}
    (hc : P.c = 1) (ht : TimeFrame (u p).cof)
    (he : Exact u κ p 0) (ha : (u p).A 0 = P.a p) :
    P.raw (readState ∘ u) p = u p := by
  rw [Problem.raw, ← ha, hc]
  exact recode_zero ht (congrArg Res.H he.eqn)

theorem makeWallDecode [TransformAPI] [StateAPI] : WallDecode where
  gap_decode hp hα hv hu ht h hf hh := gap_zero hα hp hv hu ht h hf hh
  gap_decode_formal {d P u p} hp hα hv hz hu ht hi ha he := by
    obtain ⟨v, huv, htang⟩ := impose hu hi ha
    have hag := huv.post (cd_readState ht)
    have hgap := Problem.agree_gap (P := P) (Q := P) (d := d) hag (.refl hz)
    refine (retract_agree hgap hp).flat_left ?_
    exact formal_gap hα hp hv huv.right (huv.val ▸ ht)
      (eventually_mem_nhdsWithin.mono htang)
      ((retract_agree (agree_defects huv.symm) hp).flat_left he)
  sol_decode {d P u p κ} hp hα hc hv hu ht he ha hz hf := by
    let w := readState ∘ u
    have ht' := ht.toTimeFrame
    have val := hv.self_of_nhdsWithin hp
    have exactP := he.self_of_nhdsWithin hp
    have hw : ContDiffAt ℝ 2 w p := (cd_readState ht').comp p hu
    have hraw := Problem.cd_raw hw val.cd_a
    have hr : P.raw w =ᶠ[𝓝[d.tube] p] u := by
      filter_upwards [he, ha, eventually_nhdsWithin_of_eventually_nhds
        (hu.continuousAt.eventually (frame_near ht'))] with q he ha ht
      exact raw_read hc ht he ha
    have hr0 := hr.eq_of_nhdsWithin hp
    have hx := exactP.congr_rel d.uniqueDiffOn_tube hp
      (hu.differentiableAt (by decide)) (hraw.differentiableAt (by decide)) hr.symm
    have hm : Thread (P.cof w p) 0 := by
      rwa [show P.cof w p = (P.raw w p).cof from rfl, hr0]
    change P.Sol d w p ∧ P.raw w p = u p ∧ P.Full w κ p
    refine ⟨⟨val, hw, hm, ?_, ?_⟩, hr0, hx, rfl⟩
    · have h := read_response hα hc (hw.of_le (by decide)) (val.cd_a.of_le (by decide))
        hm.det (z_zero rfl)
      rw [R, hx.eqn, drop_zero, response, show P.source w p = 0 from hf, add_zero] at h
      exact h.symm
    · intro hw
      exact gap_zero hα hw (hv.filter_mono (nhdsWithin_mono _ d.wall_subset_tube))
        (hu.differentiableAt (by decide)) ht' (hz hw)
        (congrArg Res.F exactP.eqn) (congrArg Res.H exactP.eqn)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Reduction.makeWallDecode

/-! ## Wall parity for constraint propagation

This section proves the boundary condition for the auxiliary constraint
variable z. This plays the role of homogeneous wave boundary conditions
for ψ:

* For the tangential components of z, differentiate the wall condition
  for ψ using compatibility with the wall connection.
* For the normal component, which occurs in the tangential triple of G,
  use tangential Bianchi (via the tractor).

Proof by pulling back to a wall chart. No reflection/extension past the
boundary is used.
-/

section
variable {n : V 3}

/-- The adjugate of a hyperplane projector. -/
lemma plane_adj (hn : dot n n = 1) :
    (plane (normal4 n)).adjugate = Matrix.vecMulVec (normal4 n) (normal4 n) := by
  rw [adj_eq]
  vring_mod [hn]

lemma pull₃_plane (hn : dot n n = 1) (s : Tri E) :
    pull₃ (plane (normal4 n)) s =
      long4 (normal4 n) (contract4 (normal4 n) s) := by
  rw [pull₃, plane_adj hn]
  funext i
  simp only [push, long4, contract4, Matrix.vecMulVec_apply, sum4_eq, Finset.smul_sum, mul_smul]

lemma odd_z (hn : dot n n = 1) (s : Spin)
    (ht : ∀ i, (pull₁ (plane (normal4 n)) s i).dual.act (normal4 n) = 0)
    (hp : ∀ i, (pull₃ (plane (normal4 n)) (flip3 s) i).act (normal4 n) = 0) :
    oddSpin n (flip3 s) = 0 := by
  have h : oddSpin n s = 0 := by
    have e : oddSpin n s = (fun i =>
        - (skew ((pull₁ (plane (normal4 n)) s i).dual.act (normal4 n)) (normal4 n)).dual -
          skew ((pull₃ (plane (normal4 n)) (flip3 s) i).act (normal4 n)) (normal4 n)) := by
      rw [pull₃_plane hn]; vring_mod [hn]
    rw [e]
    funext i
    rw [ht, hp]
    vring
  have e : oddSpin n (flip3 s) = flip3 (oddSpin n s) := by vring
  exact e.trans ((congrArg flip3 h).trans (show flip3 0 = 0 by vring))

lemma aux_odd {s : Spin} (hn : dot n n = 1) (h : oddSpin n s = 0) :
    (s 0).dual.act (normal4 n) = 0 := by
  have e : (s 0).dual.act (normal4 n) = (oddSpin n s 0).dual.act (normal4 n) := by
    vring_mod [hn]
  exact e.trans ((congrArg (fun v : Spin => (v 0).dual.act (normal4 n)) h).trans
    (show ((0 : Spin) 0).dual.act (normal4 n) = 0 by vring))

/-- If F has no tangential part, neither does its wedge contraction
with the curvature. -/
lemma torsion_plane (hn : dot n n = 1) (s : Spin) {F : Two TAlg}
    (hf : pull₂ (plane (normal4 n)) F = 0) :
    pull₃ (plane (normal4 n)) (torsion s F) = 0 := by
  have e :
      contract4 (normal4 n) (torsion s F) =
      contract4 (normal4 n) (torsion s (pull₂ (plane (normal4 n)) F)) := by
    vring_mod [n, F]
  have h : IsLinearMap ℝ (fun f =>
      long4 (normal4 n) (contract4 (normal4 n) (torsion s f))) := by poly_fam
  rw [pull₃_plane hn, e, hf]
  exact h.map_zero

end

lemma div_defects [DivAPI] (hu : ContDiffAt ℝ 2 u p) :
    divRes (defects u) p = (u p).div 0 (defects u p) 0 := by
  unfold defects
  rw [DivAPI.div_raw (Y := fun _ => 0) hu (differentiableAt_const _) 0]
  have he : parts (fun _ => (0 : Current)) p = 0 := funext fun _ => pd_const 0
  rw [srcErrAt, he]
  congr 1
  generalize (u p) = x
  vring

lemma divRes_F {r : V 4 → Res} (h : DifferentiableAt ℝ r p) :
    (divRes r p).dF = d₂ (parts (fun q => (r q).F) p) := by
  let L : Res →L[ℝ] Two TAlg :=
    (IsLinearMap.mk' Res.F (by poly_fam)).toContinuousLinearMap
  have he : parts (fun q => (r q).F) p = fun i => (parts r p i).F :=
    funext fun _ => pd_clm_comp L h
  rw [he]
  rfl

lemma couple_zero (I : Tcr) (A : Frm TAlg) (m : Two Slot) {r : Res}
    (he : r.E = 0) (hf : r.F = 0) (hs : I.s = 0)
    (hz : (divModel I A m 0 r 0).dF = 0) (i : Fin 4) :
    (r.G i).act I.n = 0 := by
  have h1 : w12 couple 0 m = 0 := (plin% (fun a => w12 couple a m)).map_zero
  have h2 : w12 TAlg.br A 0 = 0 := (plin% (w12 TAlg.br A)).map_zero
  change w12 couple r.E m + (fun i => couple I (r.W i)) - w12 TAlg.br A r.F = 0 at hz
  rw [he, hf, h1, h2, zero_add, sub_zero] at hz
  have h := congrArg TAlg.p (congrFun hz i)
  change (-I.s) • (r.H i).1 - -(r.G i).act I.n = 0 at h
  rwa [hs, neg_zero, zero_smul, zero_sub, neg_neg] at h

lemma G_act [DivAPI] (hu : ContDiffAt ℝ 2 u p)
    (he : (defects u p).E = 0)
    (hf : ∀ᶠ q in 𝓝 p, (defects u q).F = 0)
    (hs : (u p).I.s = 0) (i : Fin 4) :
    ((defects u p).G i).act (u p).I.n = 0 := by
  have hd := (cd_defects (k := 1) hu).differentiableAt one_ne_zero
  have h0 : parts (fun q => (defects u q).F) p = 0 := by
    have heq : (fun q => (defects u q).F) =ᶠ[𝓝 p] (fun _ => 0) := hf
    exact funext fun _ => heq.pd_eq.trans (pd_const 0)
  have h : (divRes (defects u) p).dF = 0 := by
    rw [divRes_F hd, h0]
    exact (plin% (fun r : Frm (Two TAlg) => d₂ r)).map_zero
  rw [div_defects hu] at h
  exact couple_zero _ _ _ he hf.self_of_nhds hs h i

lemma tangent_odd_alg (A : TAlg) (ψ dψ : LorAlg) (I dI : Tcr)
    (h : Adapted I) (ho : ψ.dual.act I.n = 0) (hp : dI + A.act I = 0)
    (hz : dψ.dual.act I.n + ψ.dual.act dI.n = 0) :
    (dψ + A.op ψ).dual.act I.n = 0 := by
  -- commutation
  have k : (dψ + A.op ψ).dual.act I.n =
      dψ.dual.act I.n - ψ.dual.act (A.act I).n +
      A.γ.act (ψ.dual.act I.n) - A.lam • ψ.dual.act I.n := by
    vring_mod [h.Ω, h.s]
  have hp' : ψ.dual.act (A.act I).n = -ψ.dual.act dI.n := by
    rw [show A.act I = -dI from eq_neg_of_add_eq_zero_right hp]
    vring
  rw [k, ho, hp', sub_neg_eq_add, hz, zero_add, smul_zero, sub_zero,
    show A.γ.act 0 = 0 by vring]

lemma tangent_odd {ψ : V 4 → LorAlg}
    (hu : DifferentiableAt ℝ u p) (hψ : DifferentiableAt ℝ ψ p)
    (h : Adapted (u p).I) (ho : ∀ᶠ q in 𝓝 p, (ψ q).dual.act (u q).I.n = 0)
    (he : (defects u p).E = 0)
    (i : Fin 4) :
    (cov (u p).A (ψ p) (parts ψ p) i).dual.act (u p).I.n = 0 := by
  let I := fun q => (u q).I
  let L : LorAlg →L[ℝ] Tcr →L[ℝ] V 4 := Symbol.asCL₂ <|
    (show IsBilinearMap ℝ (fun (a : LorAlg) (x : Tcr) => a.dual.act x.n) by poly_fam).toLinearMap
  have heq : (fun q => L (ψ q) (I q)) =ᶠ[𝓝 p] (fun _ => 0) := ho
  exact tangent_odd_alg _ _ _ _ (pd i I p) h ho.self_of_nhds (congrFun he i)
    ((pd_bilinear L hψ (show DifferentiableAt ℝ I p from hu.fst)).symm.trans
      (heq.pd_eq.trans (pd_const 0)))

/-- Pulling a PEC solution back to a wall chart gives E=F=0 and
the zeroth-order condition on the auxiliary. -/
lemma surface_eq [TransformAPI] (hα : P.α = 1)
    {y : V 4 → V 4} (hy : ContDiffAt ℝ 2 y p) (hz : ∀ᶠ q in 𝓝 p, y q ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.wall] (y p), P.Sol d w q) :
    let v := pullRaw (P.raw w) y
    (v p).I = (P.shadow (y p)).I ∧
    Adapted (v p).I ∧
    (aux w (y p)).dual.act (v p).I.n = 0 ∧
    (defects v p).E = 0 ∧
    (defects v p).F = 0 := by
  have hp := hz.self_of_nhds
  have hv := h.mono (fun _ h => h.valid)
  have sol := h.self_of_nhdsWithin hp
  have hu := sol.cd_raw.differentiableAt (by decide)
  have hl := sol.valid.wallLaw hp
  have hg := sol.bc hp
  have hs : ∀ᶠ q in 𝓝[d.wall] (y p), AtShadow P d (P.raw w) q := by
    filter_upwards [h, self_mem_nhdsWithin] with q h hq
    obtain ⟨hi, ha, -⟩ := (traceGap_iff (h.valid.wallLaw hq).time).mp (h.bc hq)
    exact ⟨hi, ha⟩
  obtain ⟨he, hf⟩ := wallEF hα hp sol.valid hu hs
  have hi : wallTest (d.conormal (y p)) (P.raw w (y p)).I (P.raw w (y p)).r = 0 :=
    Problem.wall_insert hp hv hg
  rw [hi, neg_zero] at hf
  dsimp only
  rw [pullRaw_I, (hs.self_of_nhdsWithin hp).1]
  refine ⟨rfl, hl.law.adap, ?_, ?_⟩
  · rw [← normal4_tail hl.law.adap]
    exact aux_odd hl.law.adap.unit (s := (w (y p)).spin) (congrArg State.spin hg)
  rw [defects, unsplit_pull hu hy, ← tangent_jac (hy.differentiableAt (by decide)) hz]
  change pull₁ _ (defects _ _).E = 0 ∧ pull₂ _ (defects _ _).F = 0
  rw [pull₁_mul, pull₂_mul, he, hf]
  exact ⟨map_zero (pull₁L _), pull₂_zero _⟩

lemma wall_chart {m : Mat 4 4} {n : V 3} (hp : p ∈ d.wall)
    (ha : Symbol.Aligned m (d.conormal p) n) :
    ∃ y : V 4 → V 4, y 0 = p ∧ jacmat y 0 = m⁻¹ * plane (normal4 n) ∧
      ContDiffAt ℝ ∞ y 0 ∧ (∀ᶠ q in 𝓝 0, y q ∈ d.wall) := by
  obtain ⟨a, ha0, hj, hc⟩ := affine (m⁻¹ * plane (normal4 n)) p
  subst p
  refine ⟨d.retract ∘ a, retract_eq hp, ?_,
    (contDiffAt_retract hp).comp _ hc.contDiffAt,
    hc.continuous.continuousAt.eventually ((tendsto_retract hp) self_mem_nhdsWithin)⟩
  rw [jacmat_comp (differentiableAt_retract hp) (hc.contDiffAt.differentiableAt (by simp)),
    hj, jacmat_retract hp]
  exact plane_lift ha

lemma z_normal_alg {s Z : Spin} {F : Two TAlg} {g : Tri LorAlg} {n : V 3} {c : ℝ}
    (hc : c ≠ 0)
    (hn : dot n n = 1)
    (hg : g = c • (torsion s F + flip3 (0 - Z)))
    (hf : pull₂ (plane (normal4 n)) F = 0)
    (hg₀ : ∀ i, (pull₃ (plane (normal4 n)) g i).act (normal4 n) = 0)
    (i : Fin 4) :
    (pull₃ (plane (normal4 n)) (flip3 Z) i).act (normal4 n) = 0 := by
  let L : Tri LorAlg →ₗ[ℝ] V 4 := IsLinearMap.mk'
    (fun u => (pull₃ (plane (normal4 n)) u i).act (normal4 n)) (by poly_fam)
  have e : L (torsion s F) = 0 := by
    change LorAlg.act (pull₃ _ _ i) _ = _
    rw [torsion_plane hn s hf]
    exact (plin% (fun u : Tri LorAlg => (u i).act (normal4 n))).map_zero
  have h : L g = 0 := hg₀ i
  rw [hg, zero_sub, (plin% flip3).map_neg, map_smul, map_add, e, map_neg, zero_add,
    smul_eq_zero_iff_right hc, neg_eq_zero] at h
  exact h

/-- Parity of the constraint variable in the Dirac reduction. -/
lemma wall_z [TransformAPI] [DivAPI] (hα : P.α = 1) (hc : P.c ≠ 0)
    (hp : p ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.wall] p, P.Sol d w q)
    (hs : P.source w p = 0) :
    oddSpin (P.shadow p).normal (flip3 (z P w p)) = 0 := by
  have sol := h.self_of_nhdsWithin hp
  have hal : Symbol.Aligned (P.cof w p) (d.conormal p) (P.shadow p).normal :=
    Problem.aligned hp (h.mono fun _ h => h.valid) (congrArg State.tr (sol.bc hp))
      sol.thread.det
  obtain ⟨y, rfl, hj, hy, hz⟩ := wall_chart hp hal
  let n := (P.shadow (y 0)).normal
  let N := normal4 n
  let v := pullRaw (P.raw w) y
  have hv : ContDiffAt ℝ 2 v 0 := cd_pullRaw sol.cd_raw (hy.of_le (by decide))
  have hy₂ : ContDiffAt ℝ 2 y 0 := hy.of_le (by decide)
  obtain ⟨hi, ha, -, he, hf⟩ := surface_eq hα hy₂ hz h
  have hN : N = (v 0).I.n := (normal4_tail (sol.valid.wallLaw hp).law.adap).trans
    (congrArg Tcr.n hi).symm
  have hw : ∀ᶠ q in 𝓝 0,
      (aux w (y q)).dual.act (v q).I.n = 0 ∧ (defects v q).F = 0 := by
    have ht : Tendsto y (𝓝 0) (𝓝[d.wall] (y 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy.continuousAt, hz⟩
    filter_upwards [hy₂.eventually (by decide), eventually_eventually_nhds.mpr hz,
      ht.eventually (eventually_eventually_nhdsWithin.mpr h)] with q hy hz h
    obtain ⟨-, -, ho, -, hf⟩ := surface_eq hα hy hz h
    exact ⟨ho, hf⟩
  apply odd_z hal.unit
  · intro i
    have hd : DifferentiableAt ℝ (aux w) (y 0) := by
      poly_fam; exact sol.cd.differentiableAt (by decide)
    have yd := hy₂.differentiableAt (by decide)
    have ht := tangent_odd (hv.differentiableAt (by decide)) (hd.comp _ yd) ha
      (hw.mono fun _ h => h.1) he i
    unfold v at ht
    rw [← hN, pullRaw_A, parts_pull hd yd, cov_pull, hj, pull₁_mul] at ht
    exact ht
  · have hg := G hα (sol.cd.of_le (by decide)) (sol.valid.cd_a.of_le (by decide))
      sol.thread.det
    rw [response, sol.eqn, hs, add_zero, show (0 : State).spin = 0 from rfl] at hg
    have eq : defects v 0 = pullRes ((P.cof w (y 0))⁻¹ * plane N) (R P w (y 0)) := by
      unfold defects v
      rw [unsplit_pull (sol.cd_raw.differentiableAt (by decide)) hy₂, hj]
      rfl
    refine z_normal_alg hc hal.unit hg ?_ ?_
    · rw [← pull₂_mul]
      exact (congrArg Res.F eq.symm).trans hf
    · intro i
      rw [← pull₃_mul]
      change ((pullRes _ _).G i).act N = 0
      rw [← eq, hN]
      exact G_act hv he (hw.mono fun _ h => h.2) ha.s i

end Reduction

end ADS.Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
