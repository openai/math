module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# A localized temporal primitive

Start with a smooth family contracting positive-frequency data
(`Diamond.Contracts`). Each datum produces a closed Cartan
flux F, matching at the wall. Time translation on the data lifts
on F to time translation with an ambient rotation. We use this
to take a temporal antiderivative just by integrating in the
contraction parameter. This route will give sharp packet estimates.

We then change gauge and construct the metric. See `wave` and `note`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WCart Matrix Filter MeasureTheory
open Collar (z tail put)
open scoped Matrix.Norms.Elementwise ContDiff Topology Real

local notation "I" => Complex.I
local notation "φ" => algebraMap ℝ ℂ

abbrev Mix := CM 3 × CM 3
abbrev M := CM 5

/-- Smooth coherent family, as in `Diamond.Contracts`. -/
structure Input where
  osc : ℝ → GravOsc
  state (s : ℝ) : Grav.State (osc s)
  pair : ℝ → V 4 → Mix
  data (s : ℝ) : pair s = Diamond.pair (osc s)
  cd : ContDiff ℝ ∞ fun z : ℝ × V 4 => pair z.1 z.2
  evo (s : ℝ) (x : V 4) :
    s • deriv (fun r => pair r x) s =
      I • pd 0 (pair s) x - (3 : ℂ) • pair s x

variable (b : Input)

export Input (pair)

def W (s : ℝ) (x : V 4) : R4 ℂ := TT.bothL I (pair b s x)

theorem packW (s) : W b s = (TT.pack (graviton (b.osc s))) ∘ ESU.stereo.symm := by
  funext y
  rw [W, b.data]
  rfl

theorem free [TT.Theory] (s : ℝ) : TT.Free (graviton (b.osc s)) :=
  TT.Theory.free_graviton (b.state s).1

theorem valid [TT.Theory] [DiracTheory] (s : ℝ) (x : V 4) : IsW (W b s x) := by
  rw [packW]
  exact isW_both ((free b s).stf _) (pullC_stf (TT.flipO_orth _) ((free b s).stf _)) I

theorem diskFree [TT.Theory] [FluxTheory] [Hyp.RealAPI] (s : ℝ) :
    TT.DiskFree (W b s) := by
  rw [packW]
  exact (TT.Theory.weak_pack (free b s)).disk

theorem projective [TT.Theory] [FluxTheory] [Hyp.RealAPI] (s : ℝ) (x : V 4) :
    WCart.pull ((Hyp.frameRot (-1) x).map φ) (W b s (Hyp.transform π (-1) x)) = -W b s x := by
  rw [packW]
  change WCart.pull _ (TT.pack (graviton (b.osc s)) (ESU.stereo.symm _)) = _
  rw [TT.unstereo_transform_inv, Hyp.frameRot_inv]
  exact (free b s).projective_pack _

theorem cd_pair (s : ℝ) : ContDiff ℝ ∞ (pair b s) :=
  b.cd.comp (show ContDiff ℝ ∞ (fun x : V 4 => (s, x)) from contDiff_const.prodMk contDiff_id)

theorem niceW (s : ℝ) (x : V 4) : niceR (W b s) x := by
  have h : ContDiff ℝ ∞ (W b s) :=
    ((TT.bothL I).restrictScalars ℝ).contDiff.comp (cd_pair b s)
  intro i j k l
  exact Cal.SmoothNear.pi.mp (Cal.SmoothNear.pi.mp (Cal.SmoothNear.pi.mp
    (Cal.SmoothNear.pi.mp (Cal.SmoothNear.of_contDiff h) i) j) k) l

/-! ### Flux -/

def warpC (i j : Fin 4) (x : V 4) : Mix →L[ℂ] M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => fluxAt x 0 (TT.bothL I u) i j
    map_add' := fun a c => by
      simpa using congrArg (fun R => R i j) (fluxAt_add x 0 0 (TT.bothL I a) (TT.bothL I c))
    map_smul' := fun c a => by
      simpa using congrArg (fun R => R i j) (fluxAt_smul x c 0 (TT.bothL I a)) }

abbrev Linear (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] := E →L[ℝ] G

def warp (i j : Fin 4) (x : V 4) : Linear Mix M :=
  (warpC i j x).restrictScalars ℝ

def F (s : ℝ) (i j : Fin 4) (x : V 4) : M :=
  warp i j x (pair b s x)

theorem Fflux (s i j x) : F b s i j x = flux 0 (W b s) x i j := rfl

section

variable [Hyp.API] [Collar.Theory]

theorem cd_warp (i j) : ContDiff ℝ ∞ (warp i j) := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_iff_contDiffAt.mpr fun x => ?_
  have h : niceR (fun _ => TT.bothL I a) x := fun _ _ _ _ => Cal.nice_const _
  exact (Cal.niceM_real.mp (nice_flux (Cal.niceM.const 0) h i j)).contDiffAt

theorem cdF (i j) : ContDiff ℝ ∞ fun z : ℝ × V 4 => F b z.1 i j z.2 :=
  ((cd_warp i j).comp contDiff_snd).clm_apply b.cd

theorem cdFs (s i j) : ContDiff ℝ ∞ (F b s i j) :=
  (cd_warp i j).clm_apply (cd_pair b s)

end

section

variable [TT.Theory] [DiracTheory] [FluxTheory]

theorem skF (s i j x) : Skew (F b s i j x) :=
  (fluxAt_valid x 0 (valid b s x)).1.1 i j

theorem altF (s i j x) : F b s i j x = -F b s j i x :=
  (fluxAt_valid x 0 (valid b s x)).1.2 i j

theorem horF (s i j x) : F b s i j x *ᵥ (φ ∘ Hyp.n x) = 0 :=
  (fluxAt_valid x 0 (valid b s x)).2.1 i j

variable [Hyp.RealAPI]

theorem wallF (s : ℝ) {x v : V 4} (hx : z x = 0) (hv : tail x ⬝ᵥ tail v = 0) :
    ∑ j, v j • F b s 0 j x = 0 := by
  have h := fluxAt_trace 0 hx (valid b s x) ((diskFree b s).reflects x hx) (Pi.single 0 1) v
    (by simp [Collar.tail, dotProduct]) hv
  simpa [Fflux, flux, eval2, Pi.single_apply] using h

end

open Ext in
theorem divC0 (x : V 4) : WAction.divC z (FG.base ℂ) 0 x = 0 := by
  ext i : 1
  simp [WAction.divC, EE.pair, EE.Spot.divCov, EE.divCov, EE.nabla, EE.Spot.dm, Cal.D_const]

theorem side0 (x : V 4) : FG.SymSide (E := ℂ) 0 x :=
  ⟨Cal.niceM.const _, Eventually.of_forall (fun _ => isSymm_zero)⟩

theorem d0_pd {f : V 4 → M} (h : ContDiff ℝ ∞ f) (x i) :
    d0 f x i = pd i f x :=
  ext fun _ _ => ((Cal.niceM_real.mpr (Cal.SmoothNear.of_contDiff h)).fderiv_D i _ _).symm

theorem closedF [TT.Theory] [DiracTheory] [FluxTheory] [Hyp.RealAPI] [Hyp.API] [Collar.Theory]
    (s i j k) {x : V 4} (hx : 0 ≤ z x) :
    pd i (F b s j k) x + pd j (F b s k i) x + pd k (F b s i j) x = 0 := by
  simp only [← d0_pd (cdFs b s _ _)]
  exact closed_flux hx (side0 _) (Eventually.of_forall divC0) (niceW b s x)
    (Eventually.of_forall (valid b s)) Complex.I_sq
    (FG.side_pos.mono fun y h => (diskFree b s).plus y h.le)
    (FG.side_pos.mono fun y h => (diskFree b s).minus y h.le) i j k

/-! ### Projective parity -/

def P : V 4 → V 4 := Hyp.transform π (-1)
def sign (i : Fin 4) : ℝ := if i = 0 then 1 else -1
@[simp] theorem sign0 : sign 0 = 1 := rfl
@[simp] theorem sign_succ (i : Fin 3) : sign i.succ = -1 := by simp [sign]
@[simp] theorem sq_sign (i) : sign i * sign i = 1 := by unfold sign; split <;> simp

def J : CM 4 := (Collar.border (-1)).map φ

theorem J_apply (i j) : J i j = if i = j then φ (sign j) else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [J, Collar.border, Collar.block, sign, Matrix.one_apply, Collar.put,
      Ne.symm (Fin.succ_ne_zero _)]
  split <;> simp

theorem pull2J (B : Form2 ℂ) (j) :
    pull2 J (-1) B 0 j = sign j • B 0 j := by
  simp [pull2, eval2, J_apply, Algebra.algebraMap_eq_smul_one]

theorem P_eq (x) : P x = put (x 0 + π) (-tail x) := by simp [P, Hyp.transform, neg_mulVec]

private theorem cases5 {motive : Fin 5 → Prop} (hz : motive 0) (ho : motive (0:Fin 4).succ)
    (hs : ∀ i : Fin 3, motive i.succ.succ) : ∀ i, motive i :=
  Fin.cases hz (Fin.cases ho hs)

theorem rotP : (Hyp.rot π (-1)).map φ = -1 := by
  have h : Hyp.rot π (-1) = -1 := by
    unfold Hyp.rot
    rw [show Cal.Circle.cos π = -1 from Real.cos_pi, show Cal.Circle.sin π = 0 from Real.sin_pi]
    ext i j
    cases i using cases5 <;> cases j using cases5 <;>
      simp only [of_apply, Hyp.pair, Collar.put, Fin.cons_zero, Fin.cons_succ, Matrix.neg_apply,
        Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)] <;> simp
  rw [h]
  ext
  simp [Matrix.one_apply]; split <;> simp

theorem projF [FluxTheory] [TT.Theory] [Hyp.RealAPI] (s j x) :
    sign j • F b s 0 j (P x) = -F b s 0 j x := by
  have h := fluxAt_pull (R := -1) π x 0 (W b s (P x)) (by simp)
  dsimp only [P] at h
  rw [rotP, Matrix.mul_zero, Matrix.zero_mul, projective] at h
  simp only [Fflux, flux, Pi.zero_apply, ← pull2J, P]
  rw [J, ← h]
  simpa using congrArg (fun R => R 0 j) (fluxAt_smul x (-1) 0 (W b s x))

/-! ### The time action -/

def R (t : ℝ) : M := (Hyp.rot t 1).map φ
def T : M := single 1 0 1 - single 0 1 1

theorem Ttrans : Tᵀ = -T := by simp [T]

theorem Tsq : T * T = -(single 0 0 1 + single 1 1 1) := by
  simp [T, sub_mul, mul_sub, single_mul_single_of_ne]
  abel

theorem Tcube : T * T * T = -T := by
  rw [Tsq]
  simp [T, mul_sub, add_mul, single_mul_single_of_ne]
  abel

theorem Req (t) :
    R t = 1 + Real.sin t • T + (1 - Real.cos t) • (T * T) := by
  rw [Tsq]
  ext i j : 1
  simp only [R, T, Hyp.rot, show Cal.Circle.cos = Real.cos from rfl,
    show Cal.Circle.sin = Real.sin from rfl]
  cases i using cases5 <;> cases j using cases5 <;>
    simp only [map_apply, of_apply, Hyp.pair, Collar.put, Fin.cons_zero, Fin.cons_succ,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.neg_apply, single, show (1:Fin 5) = (0:Fin 4).succ from rfl,
      Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)] <;>
    simp

@[simp] theorem R0 : R 0 = 1 := by simp [Req]

theorem dR : HasDerivAt R T 0 := by
  rw [funext Req]
  simpa using! (((Real.hasDerivAt_sin 0).smul_const T).const_add 1).add
    (((Real.hasDerivAt_cos 0).const_sub 1).smul_const (T*T))

def mm : Linear M (Linear M M) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => ((LinearMap.mul ℝ M) u).toContinuousLinearMap
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => add_mul ..
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => smul_mul_assoc .. }

def tt : Linear M M :=
  (transposeLinearEquiv _ _ _ _).toLinearMap.toContinuousLinearMap

theorem hdM {f g : ℝ → M} {a c : M} {t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g c t) :
    HasDerivAt (fun y => f y * g y) (a * g t + f t * c) t :=
  (mm.hasFDerivAt.comp_hasDerivAt _ hf).clm_apply hg

theorem hdT {f : ℝ → M} {a : M} {t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun y => (f y)ᵀ) aᵀ t :=
  tt.hasFDerivAt.comp_hasDerivAt _ hf

def tick (t : ℝ) (x : V 4) : V 4 := x + t • Pi.single 0 1
@[simp] theorem tick0 (x) : tick 0 x = x := by simp [tick]

theorem tickH (t x) : Hyp.transform t 1 x = tick t x := by
  simp only [Hyp.transform, one_mulVec]
  ext i
  cases i using Fin.cases <;> simp [tick, put, Collar.tail]

theorem tickD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : ContDiff ℝ ∞ f) (x : V 4) :
    HasDerivAt (fun t => f (tick t x)) (pd 0 f x) 0 := by
  have h : HasDerivAt (fun t => tick t x) (Pi.single 0 1) 0 := by
    simpa [tick] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single 0 1 : V 4)).const_add x
  have d := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h
  simpa only [tick0] using! d

theorem tickF [FluxTheory] [Hyp.API] (s i j x t) :
    warp i j x (pair b s (tick t x)) =
      (R t)ᵀ * F b s i j (tick t x) * R t := by
  have h := fluxAt_pull (R := 1) t x 0 (W b s (tick t x)) (by simp)
  dsimp only at h
  rw [Hyp.frameRot_rot (by simp) (by simp), tickH, Collar.border_one,
    Matrix.map_one, WCart.pull_one, Matrix.mul_zero, Matrix.zero_mul] at h
  · change fluxAt x 0 (W b s (tick t x)) i j = _
    rw [h]
    simp [pull2, eval2, Matrix.one_apply, Fflux, flux, R]
  all_goals simp

theorem tickF' [FluxTheory] [Hyp.API] [Collar.Theory] (s i j x) :
    warp i j x (pd 0 (pair b s) x) =
      (-T * F b s i j x + pd 0 (F b s i j) x) + F b s i j x * T := by
  have h : HasDerivAt (fun t => warp i j x (pair b s (tick t x)))
      (warp i j x (pd 0 (pair b s) x)) 0 :=
    (warp i j x).hasFDerivAt.comp_hasDerivAt _ (tickD (cd_pair b s) x)
  rw [funext (tickF b s i j x)] at h
  simpa [Ttrans] using! h.unique
    (hdM (hdM (hdT dR) (tickD (cdFs b s i j) x)) dR)

theorem pairD (s x) :
    HasDerivAt (fun r => pair b r x) (deriv (fun r => pair b r x) s) s := by
  have h : ContDiff ℝ ∞ fun r => pair b r x := b.cd.comp (contDiff_id.prodMk contDiff_const)
  exact (h.differentiable (by simp) s).hasDerivAt

theorem FD [FluxTheory] [Hyp.API] [Collar.Theory] (s i j x) :
    ∃ f', HasDerivAt (fun r => F b r i j x) f' s ∧
      s • f' = I • (-T * F b s i j x + pd 0 (F b s i j) x + F b s i j x * T)
        - (3 : ℂ) • F b s i j x := by
  refine ⟨_, (warp i j x).hasFDerivAt.comp_hasDerivAt _ (pairD b s x), ?_⟩
  rw [← map_smul, b.evo, ← tickF']
  change warpC i j x (_ - _) = _
  rw [map_sub, map_smul, map_smul]
  rfl

/-! ### Ambient weight correction

The ambient time-generator T has eigenvalues among 0,±i.
Q(s) multiplies by `s^(1+iT)`: integral powers, smooth through s=0.
-/

def A : M := 1 + I • T
def B : M := (2 : ℂ)⁻¹ • (I • T - T * T)

theorem Ai : I • (A * T) = B + B := by
  rw [A, B, add_mul, one_mul, Matrix.smul_mul, smul_add, smul_smul, Complex.I_mul_I]
  module

theorem Bi : I • (B * T) = B := by
  rw [B, Matrix.smul_mul, sub_mul, Tcube, Matrix.smul_mul, smul_comm I, smul_sub,
    smul_smul, Complex.I_mul_I]
  module

def Q (s : ℝ) : M := 1 + (s-1) • A + (s-1)^2 • B

theorem oneQ : Q 1 = 1 := by simp [Q]

theorem cdQ : ContDiff ℝ ∞ Q := by
  have h := (contDiff_id (𝕜 := ℝ) (n := ∞) (E := ℝ)).sub contDiff_const (g := fun _ => 1)
  exact (contDiff_const.add (h.smul contDiff_const)).add ((h.pow 2).smul contDiff_const)

theorem QD (s) :
    ∃ q', HasDerivAt Q q' s ∧ s • q' = Q s + I • (Q s * T) := by
  have h := (hasDerivAt_id' s).sub_const 1
  refine ⟨A + (2*(s-1)) • B, ?_, ?_⟩
  · simpa [Q] using! ((h.smul_const A).const_add 1).add ((h.pow 2).smul_const B)
  · rw [Q, add_mul, add_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul, smul_add, smul_add,
      smul_add, smul_comm I (s-1), smul_comm I ((s-1)^2), Ai, Bi, show I • T = A - 1 by simp [A]]
    module

def Z (s : ℝ) : Linear M M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => I • (Q s * X * (Q s)ᵀ)
    map_add' := fun _ _ => by rw [mul_add, add_mul, smul_add]
    map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl }

theorem cdZ : ContDiff ℝ ∞ Z := by
  refine contDiff_clm_apply_iff.mpr fun X => ?_
  have h : ContDiff ℝ ∞ (fun s => Q s * X) :=
    (mm.contDiff.comp cdQ).clm_apply contDiff_const
  have g : ContDiff ℝ ∞ (fun s => Q s * X * (Q s)ᵀ) :=
    (mm.contDiff.comp h).clm_apply (tt.contDiff.comp cdQ)
  exact g.const_smul I

private theorem evolve_aux {s : ℝ} {q q' f f' p : M}
    (hq : s • q' = q + I • (q * T))
    (hf : s • f' = I • (-T * f + p + f * T) - (3 : ℂ) • f) :
    q * f * qᵀ + s • ((q' * f + q * f') * qᵀ + q * f * q'ᵀ) =
      I • (q * p * qᵀ) := by
  rw [smul_add, ← Matrix.smul_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.mul_smul, ← transpose_smul, hq, hf]
  simp only [transpose_add, transpose_smul, transpose_mul, Ttrans,
    add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    mul_neg, neg_mul, mul_assoc]
  module

theorem evolve [FluxTheory] [Hyp.API] [Collar.Theory] (s i j x) :
    HasDerivAt (fun r => r • (Q r * F b r i j x * (Q r)ᵀ))
      (Z s (pd 0 (F b s i j) x)) s := by
  obtain ⟨_, f, hf⟩ := FD b s i j x
  obtain ⟨_, q, hq⟩ := QD s
  have h := (hasDerivAt_id' s).smul (hdM (hdM q f) (hdT q))
  rw [one_smul, add_comm, evolve_aux hq hf] at h
  exact h

/-! ### Integration -/

abbrev box : Set ℝ := Set.Icc 0 1

/-- Integrand for the temporal primitive. -/
def H (i : Fin 4) (x : V 4) (s : ℝ) : M := Z s (F b s 0 i x)

/-- Temporal primitive. -/
def a (x : V 4) : Form1 ℂ := fun i => ∫ s in box, H b i x s

private theorem cdH_aux {f : ℝ → V 4 → M} {L : ℝ → Linear M M}
    (hf : ContDiff ℝ ∞ fun z : ℝ × V 4 => f z.1 z.2) (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (Function.uncurry fun x s => L s (f s x)) :=
  (hL.comp contDiff_snd).clm_apply (hf.comp (contDiff_snd.prodMk contDiff_fst))

theorem cdH [Hyp.API] [Collar.Theory] (i) : ContDiff ℝ ∞ (Function.uncurry (H b i)) :=
  cdH_aux (f := fun s => F b s 0 i) (cdF b 0 i) cdZ

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : V 4 → ℝ → E} (hf : ContDiff ℝ ∞ (Function.uncurry f))

omit [NormedSpace ℝ E] in
theorem integrate_box {g : ℝ → E} (h : Continuous g) :
    IntegrableOn g box :=
  h.continuousOn.integrableOn_compact isCompact_Icc

theorem box_interval (g : ℝ → E) : ∫ s in box, g s = ∫ s in (0:ℝ)..1, g s := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_eq_integral_Ioc

theorem box_sub [CompleteSpace E] {f g p : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ r, HasDerivAt p (f r - g r) r) :
    (∫ r in box, f r) - (∫ r in box, g r) = p 1 - p 0 := by
  rw [← integral_sub (integrate_box hf) (integrate_box hg), box_interval]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hp r)
    ((hf.sub hg).intervalIntegrable ..)

include hf

theorem cd_box : ContDiff ℝ ∞ (fun x => ∫ s in box, f x s) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact isCompact_Icc (fun _ _ => hf.contDiffAt) (by simp)

theorem ct_right (x) : Continuous (f x) :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem pd_box (x i) :
    pd i (fun y => ∫ s in box, f y s) x = ∫ s in box, pd i (fun y => f y s) x :=
  pd_setIntegral_compact isCompact_Icc (fun _ _ => hf.contDiffAt.of_le (by simp)) i

theorem ct_pd (x i) : Continuous fun s => pd i (fun y => f y s) x :=
  ct_right (f := fun u s => pd i (fun y => f y s) u)
    (contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffAt_pds_param hf.contDiffAt [i] (by simp)) x

end

section

variable [Hyp.API] [Collar.Theory]

abbrev BoxInt {E : Type} [NormedAddCommGroup E] (f : ℝ → E) := IntegrableOn f box

theorem intH (i x) : BoxInt (H b i x) := integrate_box (ct_right (cdH b i) x)

theorem cda (i) : ContDiff ℝ ∞ (fun x => a b x i) := cd_box (cdH b i)

theorem pdH (s i j x) :
    pd i (fun y => H b j y s) x = Z s (pd i (F b s 0 j) x) :=
  pd_clm_comp (Z s) ((cdFs b s 0 j).differentiable (by simp) x)

variable [TT.Theory] [DiracTheory] [FluxTheory] [Hyp.RealAPI]

theorem pdH_evolve {x} (hx : 0 ≤ z x) (s i j) :
    HasDerivAt (fun r => r • (Q r * F b r i j x * (Q r)ᵀ))
      (pd i (fun y => H b j y s) x - pd j (fun y => H b i y s) x) s := by
  have h := closedF b s 0 i j hx
  rw [show F b s j 0 = -F b s 0 j from funext (altF b s j 0), show pd i (-F b s 0 j) x =
    -pd i (F b s 0 j) x from pd_neg] at h
  rw [pdH, pdH, ← map_sub, show pd i _ x - pd j _ x = pd 0 (F b s i j) x from ?_]
  · exact evolve ..
  · rw [← sub_eq_zero]
    apply (neg_eq_zero.mpr h).symm.trans ?_ |>.symm
    abel

theorem d_a {x} (hx : 0 ≤ z x) : d1 (a b) x = flux 0 (W b 1) x := by
  ext i j : 1
  rw [d1, of_apply, d0_pd (cda b j), d0_pd (cda b i)]
  have d (i j) : pd i (fun y => a b y j) x = ∫ s in box, pd i (fun y => H b j y s) x :=
    pd_box (cdH b j) x i
  rw [d, d, ← Fflux]
  simpa [oneQ] using! box_sub (ct_pd (cdH b j) x i) (ct_pd (cdH b i) x j)
    (fun s => pdH_evolve b hx s i j)

end

/-! ### Boundary and symmetry -/

theorem skew_box {f : ℝ → M} (hf : BoxInt f) (sk : ∀ s, Skew (f s)) :
    Skew (∫ s in box, f s) := by
  change tt _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hf,
    show (fun s => tt (f s)) = (fun s => -f s) from funext sk, integral_neg]

theorem skew_smul {b : M} (h : Skew b) (t : ℝ) : Skew (t • b) := by
  unfold Skew
  rw [transpose_smul, h, smul_neg]

theorem skew_Z {b : M} (h : Skew b) (s) : Skew (Z s b) := by
  change Skew (I • _)
  unfold Skew
  rw [transpose_smul, transpose_mul, transpose_mul, h]
  simp [mul_assoc]

section

variable [Hyp.API] [Collar.Theory] [TT.Theory] [FluxTheory]

theorem sk_a [DiracTheory] (x) : Skew1 (a b x) :=
  fun i => skew_box (intH b i x) fun s => skew_Z (skF b s 0 i x) s

end

section

variable [TT.Theory] [FluxTheory] [Hyp.RealAPI]

theorem proj_a (x i) : sign i • a b (P x) i = -a b x i := by
  rw [a, a, ← integral_smul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [H, H, ← map_smul, projF, map_neg]

theorem wall_a [DiracTheory] [Hyp.API] [Collar.Theory] {x v : V 4} (hx : z x = 0)
    (hv : tail x ⬝ᵥ tail v = 0) :
    eval1 (a b x) v = 0 := by
  simp only [eval1, a, ← integral_smul]
  rw [← integral_finsetSum]
  · simp only [H, ← map_smul, ← map_sum, wallF b _ hx hv, map_zero, integral_zero]
  · exact fun i _ => Integrable.smul (v i) (intH b i x)

end

end

/-!
# Metric representatives

Starting with the temporal primitive, we change gauge to an **exact**
radial gauge near the wall. The gauge correction is supported where
the distance is comparable to or smaller than one wavelength.

This step is still exact; no estimates on the datum are needed.
-/

open SmoothBranching.Extensions

open WCart Matrix _root_.Filter MeasureTheory
open Collar (z tail put)
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "I" => Complex.I
local notation "φ" => algebraMap ℝ ℂ

/-! ### Geometry of the patch -/

def σ (x : V 4) : ℝ := tail x ⬝ᵥ tail x - 1

theorem cdσ : ContDiff ℝ ∞ σ := by
  have d : ContDiff ℝ ∞ (tail : V 4 → V 3) :=
    contDiff_pi.mpr fun _ => contDiff_apply ..
  exact (d.dotProduct d).sub contDiff_const

theorem σ_zero {x : V 4} : σ x = 0 ↔ z x = 0 :=
  sub_eq_zero.trans FG.z_eq_zero.symm

theorem σ_neg {x : V 4} : σ x < 0 ↔ 0 < z x := by
  have h : 0 ≤ tail x ⬝ᵥ tail x := rad_sq _ ▸ sq_nonneg _
  rw [σ, z, Collar.factor, sub_pos, lt_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

theorem σ_nonpos {x : V 4} : σ x ≤ 0 ↔ x ∈ tube :=
  sub_nonpos

theorem σ_P (x) : σ (P x) = σ x := by simp [σ, P_eq]

def line (t : ℝ) (w : V 3) (r : ℝ) : V 4 := put t (r • w)

variable {w : V 3}

theorem σ_line (hw : w ⬝ᵥ w = 1) (t r) : σ (line t w r) = r^2 - 1 := by
  simp [σ, line, smul_dotProduct, dotProduct_smul, hw, sq]

theorem polar {x} (hx : -(1/4) ≤ σ x) :
    ∃ t w r, w ⬝ᵥ w = 1 ∧ 0 < r ∧ x = line t w r := by
  let r := rad (tail x)
  have nn : 0 ≤ r := rad_nonneg _
  have h : r^2 = tail x ⬝ᵥ tail x := rad_sq _
  have p : 0 < r := by unfold σ at hx; nlinarith
  refine ⟨x 0, r⁻¹ • tail x, r, ?_, p, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, ← h, smul_eq_mul, smul_eq_mul]; field_simp
  · simp [line, smul_smul, p.ne', Collar.put_tail]

theorem lineD (t w r) : HasDerivAt (line t w) (put 0 w) r := by
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact hasDerivAt_const _ _
  | succ i =>
    simpa [line, put] using (hasDerivAt_id' r).mul_const (w i)

theorem ct_line (t w) : Continuous (line t w) :=
  continuous_iff_continuousAt.mpr fun r => (lineD t w r).continuousAt

def ρ (x : V 4) : ℝ :=
  Real.sqrt (σ x + 1 + Real.smoothTransition (-2 * σ x - 1))

def v (x : V 4) : V 4 :=
  ((ρ x + 1) * ρ x)⁻¹ • put 0 (tail x)

theorem cdv : ContDiff ℝ ∞ v := by
  have h (x) : 0 < σ x + 1 + Real.smoothTransition (-2 * σ x - 1) := by
    have n : -1 ≤ σ x := by
      rw [σ, ← rad_sq]; nlinarith
    rcases n.eq_or_lt with e|e
    · rw [Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith)]
      linarith
    · exact add_pos_of_pos_of_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have c : ContDiff ℝ ∞ ρ :=
    ((cdσ.add contDiff_const).add (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul cdσ).sub contDiff_const))).sqrt fun x => (h x).ne'
  refine (((c.add contDiff_const).mul c).inv ?_).smul (contDiff_pi.mpr ?_)
  · intro x; have p : 0 < ρ x := Real.sqrt_pos.mpr (h x); positivity
  · intro i
    cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact contDiff_apply ..

@[simp] theorem v_time (x) : v x 0 = 0 := by simp [v]

theorem vP (x i) : v (P x) i = sign i * v x i := by
  have : ρ (P x) = ρ x := by simp [ρ, σ_P]
  cases i using Fin.cases <;> simp only [v, this] <;> simp [P_eq, put, Collar.tail]

def path (x : V 4) (s : ℝ) : V 4 := x + ((s-1) * σ x) • v x

theorem cd_path : ContDiff ℝ ∞ (Function.uncurry path) :=
  contDiff_fst.add (((contDiff_snd.sub contDiff_const).mul (cdσ.comp contDiff_fst)).smul
    (cdv.comp contDiff_fst))

@[simp] theorem path_time (x s) : path x s 0 = x 0 := by simp [path]

theorem pathP (x s) : path (P x) s = P (path x s) := by
  ext i
  rw [path, Pi.add_apply, Pi.smul_apply, vP, σ_P]
  cases i using Fin.cases <;> simp [P_eq, path, put, Collar.tail]
  ring

variable {t r : ℝ}

theorem v_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : -(1/4) ≤ σ (line t w r)) :
    v (line t w r) = (r+1)⁻¹ • put 0 w := by
  have e : ρ (line t w r) = r := by
    rw [ρ, Real.smoothTransition.zero_iff_nonpos.mpr (by linarith),
      σ_line hw, add_zero, sub_add_cancel, Real.sqrt_sq hr.le]
  rw [v, e, line, Collar.tail_put]
  ext i
  cases i using Fin.cases <;> simp [put]
  field_simp

theorem disp_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : -(1/4) ≤ σ (line t w r)) :
    σ (line t w r) • v (line t w r) = (r-1) • put 0 w := by
  rw [v_line hw hr hx, σ_line hw, smul_smul]
  congr 1; field_simp; ring

theorem path_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : -(1/4) ≤ σ (line t w r)) (s : ℝ) :
    path (line t w r) s = line t w (1+s*(r-1)) := by
  rw [path, mul_smul, disp_line hw hr hx]
  ext i
  cases i using Fin.cases <;> simp [line, put]
  ring

theorem path_tube {x s} (h : x ∈ tube) (hx : -(1/4) ≤ σ x) (hs : s ∈ box) : path x s ∈ tube := by
  obtain ⟨t, w, r, hw, hr, rfl⟩ := polar hx
  rw [path_line hw hr hx, ← σ_nonpos, σ_line hw]
  rw [← σ_nonpos, σ_line hw] at h
  have rr : r ≤ 1 := by nlinarith
  have h₀ : 0 < 1+s*(r-1) := by nlinarith [hs.1, hs.2]
  have h₁ : 1+s*(r-1) ≤ 1 := by nlinarith [hs.1]
  nlinarith

def χ (y : ℝ) := Real.smoothTransition (2 - 32 * y^2)

theorem cdχ : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem χ1 {y} (hy : |y| ≤ 1/8) : χ y = 1 :=
  Real.smoothTransition.eq_one_iff_one_le.mpr (by nlinarith [sq_abs y, abs_nonneg y])

theorem χ0 {y} (hy : 1/4 ≤ |y|) : χ y = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr (by nlinarith [sq_abs y])

/-! ### Patch -/

variable (b : Input) (n : ℝ)

def integrand (x : V 4) (s : ℝ) : M :=
  eval1 (a b (path x s)) (v x)

def avg (x : V 4) : M :=
  ∫ s in box, integrand b x s

def gauge (x : V 4) : M :=
  σ x • (χ (n * σ x) • avg b x)

/-- Radially patched primitive. -/
def edge (x : V 4) : Form1 ℂ :=
  a b x - d0 (gauge b n) x

/-- Localized metric representative. -/
def wave : RSec.TDisk :=
  seed (edge b n)

section

variable [Hyp.API] [Collar.Theory]

theorem cdi : ContDiff ℝ ∞ (Function.uncurry (integrand b)) := by
  have h (i) : ContDiff ℝ ∞ fun z : V 4 × ℝ => v z.1 i • a b (path z.1 z.2) i :=
    ((contDiff_pi.mp cdv i).comp contDiff_fst).smul ((cda b i).comp cd_path)
  unfold Function.uncurry integrand eval1
  exact ContDiff.sum fun i _ => h i

theorem cd_avg : ContDiff ℝ ∞ (avg b) := cd_box (cdi b)

theorem cdg : ContDiff ℝ ∞ (gauge b n) :=
  cdσ.smul ((cdχ.comp (contDiff_const.mul cdσ)).smul (cd_avg b))

theorem nice_a (x) : nice1 (a b) x :=
  fun i => Cal.niceM_real.mpr (Cal.SmoothNear.of_contDiff (cda b i))

theorem nice_g (x) : Cal.niceM (gauge b n) x :=
  Cal.niceM_real.mpr (Cal.SmoothNear.of_contDiff (cdg b n))

theorem nice_edge (x) : nice1 (edge b n) x :=
  fun i => (nice_a b x i).sub (nice_d0 (nice_g b n x) i)

theorem nice_wave (x) : Cal.niceM (wave b n) x :=
  nice_seed (nice_edge b n x)

theorem cd_edge (i) : ContDiff ℝ ∞ fun x => edge b n x i :=
  contDiff_iff_contDiffAt.mpr fun x => (Cal.niceM_real.mp (nice_edge b n x i)).contDiffAt

theorem cd_wave : ContDiff ℝ ∞ (wave b n) :=
  contDiff_iff_contDiffAt.mpr fun x => (Cal.niceM_real.mp (nice_wave b n x)).contDiffAt

end

theorem d0_sub {u v : V 4 → M} {x} (h : Cal.niceM u x) (g : Cal.niceM v x) (i) :
    d0 (u - v) x i = d0 u x i - d0 v x i :=
  ext fun j k => Cal.D_sub (h j k) (g j k) i

theorem d1_sub {u v : V 4 → Form1 ℂ} {x} (h : nice1 u x) (g : nice1 v x) :
    d1 (u - v) x = d1 u x - d1 v x := by
  ext i j : 1
  simp only [d1, of_apply, Matrix.sub_apply]
  exact (congrArg₂ (· - ·) (d0_sub (h j) (g j) i) (d0_sub (h i) (g i) j)).trans
    (sub_sub_sub_comm ..)

theorem skew_d0 {f : V 4 → M} (hf : ContDiff ℝ ∞ f) (sk : ∀ x, Skew (f x)) (x) :
    Skew1 (d0 f x) := by
  intro i
  rw [d0_pd hf]
  rw [Skew]
  refine (pd_clm_comp (i := i) tt (hf.differentiable (by simp) x)).symm.trans ?_
  rw [show (fun y => tt (f y)) = -f from funext sk]
  exact pd_neg

section

variable [TT.Theory] [DiracTheory] [FluxTheory] [Hyp.API] [Collar.Theory]

theorem sk_g (x) : Skew (gauge b n x) := by
  refine skew_smul (skew_smul (skew_box (integrate_box (ct_right (cdi b) x)) ?_) _) _
  intro s
  simp only [integrand, eval1, Skew, transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => skew_smul (sk_a b _ _) _

theorem sk_edge (x) : Skew1 (edge b n x) := by
  intro i
  simp only [Skew, edge, Pi.sub_apply, transpose_sub]
  rw [sk_a b x i, skew_d0 (cdg b n) (sk_g b n) x i, neg_sub_neg, neg_sub]

variable [Hyp.RealAPI]

theorem d_edge {x} (hx : 0 ≤ z x) :
    d1 (edge b n) x = flux 0 (W b 1) x := by
  refine (d1_sub (nice_a b x) (nice_d0 (nice_g b n x))).trans ?_
  rw [d_a b hx, d1_d0 (nice_g b n x), sub_zero]

theorem hor_edge {x} (hx : 0 ≤ z x) : Horizontal x (d1 (edge b n) x) := by
  rw [d_edge b n hx]
  exact fun i j => horF b 1 i j x

end

/-! ### Projective oddness -/

theorem proj_g [TT.Theory] [FluxTheory] [Hyp.RealAPI] (x) :
    gauge b n (P x) = -gauge b n x := by
  rw [gauge, gauge, σ_P, avg, avg, ← smul_neg, ← smul_neg, ← integral_neg]
  have e (s) : integrand b (P x) s = -integrand b x s := by
    simp only [integrand, pathP, eval1, vP, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_smul, proj_a, smul_neg]
  simp only [e]

theorem eval_d0 {f : V 4 → M} (hf : ContDiff ℝ ∞ f) (x v : V 4) :
    eval1 (d0 f x) v = fderiv ℝ f x v := by
  simp only [eval1, d0_pd hf, pd, ← map_smul, ← map_sum]
  congr 1
  ext
  simp [Finset.sum_apply, Pi.single_apply]

theorem hd_add {f : V 4 → M} (hf : ContDiff ℝ ∞ f) (x v : V 4) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  simpa using! (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem P_add (x : V 4) (r : ℝ) (i : Fin 4) :
    P (x + r • Pi.single i 1) = P x + r • (sign i • Pi.single i 1) := by
  ext j
  cases j using Fin.cases <;> cases i using Fin.cases <;>
    simp [P_eq, put, Collar.tail, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _)] <;> ring

theorem proj_d0 {f : V 4 → M} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, f (P x) = -f x) (x i) :
    sign i • d0 f (P x) i = -d0 f x i := by
  have h := hd_add hf (P x) (sign i • Pi.single i 1)
  simp only [map_smul, ← P_add, hp] at h
  rw [d0_pd hf, d0_pd hf]
  exact h.unique (hd_add hf _ _).neg

theorem pullJ (u : Form1 ℂ) (i) : pull1 J (-1) u i = sign i • u i := by
  simp [pull1, eval1, J_apply, Algebra.algebraMap_eq_smul_one]

theorem JJ : J * J = 1 := by
  ext i j : 1
  simp only [Matrix.mul_apply, J_apply]
  simp [Matrix.one_apply]
  split
  · subst j; rw [← Complex.ofReal_mul, sq_sign]; simp
  · rfl

theorem border_x (x : V 4) :
    Collar.border (-1) *ᵥ x = put (x 0) (-tail x) := by
  ext i
  cases i using Fin.cases <;>
    simp [Collar.border, Collar.block, put, Collar.tail, mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.one_apply]

theorem PP (x) : P (P x) = tick (2*π) x := by
  rw [← tickH, Hyp.transform, one_mulVec, P_eq, P_eq, Collar.tail_put, neg_neg,
    Collar.put_zero, add_assoc, two_mul]

section

variable [TT.Theory] [FluxTheory] [Hyp.RealAPI] [Hyp.API] [Collar.Theory]

theorem proj_edge (x) :
    pull1 J (-1) (edge b n (P x)) = -edge b n x := by
  funext i
  rw [pullJ]
  simp [edge, smul_sub, proj_a, proj_d0 (cdg _ _) (proj_g _ _)]
  abel

theorem proj_wave (x) :
    Jᵀ * wave b n (P x) * J = -wave b n x := by
  unfold wave seed J
  rw [P, ← seedAt_pull _ _ _ (by simp), rotP, ← J, ← P, proj_edge]
  simpa using seedAt_smul x (-1) (edge b n x)

theorem odd_wave : Ward.POdd (wave b n) := by
  intro x _
  let q := Collar.border (-1) *ᵥ x
  change Jᵀ * wave b n (put (q 0 + π) (tail q)) * J = -wave b n x
  dsimp only [q]
  rw [border_x, Collar.put_zero, Collar.tail_put, ← P_eq, proj_wave]

theorem per_wave (x) : wave b n (tick (2*π) x) = wave b n x := by
  rw [← PP]
  have h : Jᵀ * (Jᵀ * wave b n (P (P x)) * J) * J = wave b n x := by
    rw [proj_wave, mul_neg, neg_mul, proj_wave, neg_neg]
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, JJ, transpose_one, one_mul, mul_assoc,
    JJ, mul_one] at h
  exact h

end

/-! ### The radial gauge -/

def Zone (n : ℝ) (x : V 4) : Prop :=
  -(1/4) < σ x ∧ |n*σ x| < 1/8

theorem Zone.wall {x : V 4} (hx : z x = 0) : Zone n x := by
  unfold Zone
  rw [σ_zero.mpr hx, mul_zero]
  norm_num

variable {n} in
theorem Zone.eventually {x} (h : Zone n x) : ∀ᶠ y in 𝓝 x, Zone n y :=
  (isOpen_lt continuous_const cdσ.continuous |>.inter
    (isOpen_lt (continuous_const.mul cdσ.continuous).abs continuous_const)).mem_nhds h

def along (t : ℝ) (w : V 3) (r : ℝ) : M :=
  eval1 (a b (line t w r)) (put 0 w)

theorem eval_smul (u : Form1 ℂ) (r : ℝ) (v : V 4) :
    eval1 u (r • v) = r • eval1 u v := by
  simp [eval1, Finset.smul_sum, smul_smul]

section

variable [Hyp.API] [Collar.Theory]

theorem ct_along (t w) : Continuous (along b t w) := by
  unfold along eval1
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const (y := put 0 w i)).smul ((cda b i).continuous.comp (ct_line t w))

omit [Hyp.API] [Collar.Theory] in
theorem integrand_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : Zone n (line t w r)) (s) :
    σ (line t w r) • integrand b (line t w r) s =
      (r-1) • along b t w (1+s*(r-1)) := by
  rw [integrand, path_line hw hr hx.1.le]
  rw [← eval_smul, disp_line hw hr hx.1.le, eval_smul]
  rfl

omit [Hyp.API] [Collar.Theory] in
theorem gauge_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : Zone n (line t w r)) :
    gauge b n (line t w r) = ∫ s in (1:ℝ)..r, along b t w s := by
  rw [gauge, χ1 hx.2.le, one_smul, avg, ← integral_smul]
  have e (s) : σ (line t w r) • integrand b (line t w r) s =
      (r-1) • along b t w ((r-1)*s+1) := by
    rw [integrand_line b n hw hr hx, add_comm 1, mul_comm s]
  simp only [e]
  rw [integral_smul, box_interval, intervalIntegral.smul_integral_comp_mul_add]
  simp

theorem eval_edge (x v) : eval1 (edge b n x) v =
    eval1 (a b x) v - fderiv ℝ (gauge b n) x v := by
  rw [← eval_d0 (cdg b n)]
  simp [edge, eval1, smul_sub, Finset.sum_sub_distrib]

omit [Hyp.API] [Collar.Theory] in
private theorem ftc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : Continuous f) (r : ℝ) :
    HasDerivAt (fun s => ∫ u in (1:ℝ)..s, f u) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 1 r)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem eval_edge_line (hw : w ⬝ᵥ w = 1) (hr : 0 < r) (hx : Zone n (line t w r)) :
    eval1 (edge b n (line t w r)) (put 0 w) = 0 := by
  rw [eval_edge, sub_eq_zero]
  have c := ct_along b t w
  have hd : HasDerivAt (fun s => gauge b n (line t w s)) (along b t w r) r := by
    apply (ftc c r).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr, (ct_line t w).continuousAt.eventually hx.eventually]
    exact fun s => gauge_line b n hw
  exact hd.unique (((cdg b n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (lineD ..))

theorem radial {x} (hx : Zone n x) : Radial (edge b n) x := by
  obtain ⟨t, w, r, hw, hr, rfl⟩ := polar hx.1.le
  have h : put 0 (tail (line t w r)) = r • put 0 w := by
    rw [line, Collar.tail_put]
    ext i
    cases i using Fin.cases <;> simp [put]
  rw [Radial, h, eval_smul, eval_edge_line b n hw hr hx, smul_zero]

theorem dg_tan {x u} (hx : z x = 0) (hu : tail x ⬝ᵥ tail u = 0) :
    fderiv ℝ (gauge b n) x u = 0 := by
  have eq (s : ℝ) : σ (x + s • u) = s^2 * (tail u ⬝ᵥ tail u) := by
    rw [σ, show tail (x + s • u) = tail x + s • tail u from rfl]
    simp [add_dotProduct, dotProduct_add, FG.z_eq_zero.mp hx, dotProduct_smul, smul_dotProduct,
      dotProduct_comm (tail u) (tail x), hu]
    ring
  have d : HasDerivAt (fun s : ℝ => σ (x + s • u)) 0 0 := by
    simp only [eq]
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (tail u ⬝ᵥ tail u)
  apply (hd_add (cdg b n) x u).unique
  have c : ContDiff ℝ ∞ (fun y => χ (n * σ y) • avg b y) :=
    (cdχ.comp (contDiff_const.mul cdσ)).smul (cd_avg b)
  have h := d.smul (hd_add c x u)
  rw [zero_smul, add_zero, σ_zero.mpr hx, zero_smul, zero_smul, add_zero] at h
  exact h

variable [TT.Theory] [FluxTheory] [DiracTheory] [Hyp.RealAPI]

theorem wall_edge {x} (hx : z x = 0) : edge b n x = 0 := by
  have rad := radial b n (Zone.wall n hx)
  have e (u : V 4) : eval1 (edge b n x) u = 0 := by
    let t := tail x ⬝ᵥ tail u
    let v := t • put 0 (tail x)
    have hu : tail x ⬝ᵥ tail (u-v) = 0 := by
      change tail x ⬝ᵥ (tail u - t • tail (put 0 (tail x))) = 0
      simp [dotProduct_sub, dotProduct_smul, FG.z_eq_zero.mp hx, t]
    have hv : eval1 (edge b n x) v = 0 := by
      unfold v
      rw [eval_smul, rad, smul_zero]
    have h : eval1 (edge b n x) (u-v) = 0 := by
      rw [eval_edge, dg_tan b n hx hu, wall_a b hx hu, sub_self]
    rw [show eval1 (edge b n x) (u-v) = eval1 (edge b n x) u - eval1 (edge b n x) v by
      simp [eval1, sub_smul, Finset.sum_sub_distrib], hv, sub_zero] at h
    exact h
  funext i
  simpa [eval1, Pi.single_apply] using e (Pi.single i 1)

end

theorem diff_line (t w) : Differentiable ℝ (line t w) :=
  fun r => (lineD t w r).differentiableAt

section

variable [Hyp.API] [Collar.Theory]

theorem diff_skew (t w u) : Differentiable ℝ (skewConst (edge b n) t w u) := by
  have dN (i) : Differentiable ℝ (fun r => φ (Hyp.n (line t w r) i)) := by
    have h : Differentiable ℝ (fun x => Hyp.n x i) := fun x =>
      (Cal.nice_real.mp (Hyp.nice_n x i)).differentiableAt
    exact Complex.ofRealCLM.differentiable.comp (h.comp (diff_line t w))
  have da (i j k) : Differentiable ℝ (fun r => edge b n (line t w r) i j k) := by
    have h : Differentiable ℝ (fun x => edge b n x i j k) := fun x =>
      (Cal.nice_real.mp (nice_edge b n x i j k)).differentiableAt
    exact h.comp (diff_line t w)
  have du (i) : Differentiable ℝ (fun r => put (u 0) (r • tail u) i) :=
    differentiable_pi.mp (diff_line (u 0) (tail u)) i
  unfold skewConst
  simp only [mulVec, dotProduct, Function.comp_apply, eval1, Matrix.sum_apply, Matrix.smul_apply]
  exact Differentiable.fun_sum fun i _ => differentiable_const _ |>.mul (Differentiable.fun_sum fun j _ =>
    (Differentiable.fun_sum fun k _ => (du k).smul (da k i j)).mul (dN j))

end

section

variable [Hyp.API] [Collar.Theory] [TT.Theory] [DiracTheory] [FluxTheory] [Hyp.RealAPI]

theorem radial_wave {x} (hx : Zone n x) (hz : 0 < z x) :
    FG.RadialVar (wave b n) x := by
  obtain ⟨t, w, r, hw, hr, rfl⟩ := polar hx.1.le
  rw [← σ_neg, σ_line hw] at hz
  have rr : r < 1 := by nlinarith
  refine seed_radial hr hw (radial b n hx) fun u => ?_
  let f := skewConst (edge b n) t w u
  have d : Differentiable ℝ f := diff_skew b n t w u
  have d0 (s : ℝ) (hs : s ∈ Set.Ioo r 1) : HasDerivAt f 0 s := by
    obtain ⟨lo, hi⟩ := hs
    have neg : σ (line t w s) < 0 := by rw [σ_line hw]; nlinarith
    have le : σ (line t w r) ≤ σ (line t w s) := by rw [σ_line hw, σ_line hw]; nlinarith
    have zone : Zone n (line t w s) := by
      refine ⟨hx.1.trans_le le, lt_of_le_of_lt ?_ hx.2⟩
      rw [abs_mul, abs_mul, abs_of_neg neg, abs_of_neg (le.trans_lt neg)]
      gcongr
    have e : Cal.dot f s = 0 := skewConst_deriv (hr.trans lo) hi hw
      (nice_edge b n _) (sk_edge b n _) (hor_edge _ _ (σ_neg.mp neg).le)
      (zone.eventually.mono fun _ => radial b n) u
    rw [Cal.dot_real] at e
    rw [← e]
    exact (d s).hasDerivAt
  have endpt : f 1 = 0 := by
    have eq : z (put t w) = 0 := FG.z_eq_zero.mpr (by simpa using hw)
    simp [f, skewConst, wall_edge b n eq, eval1]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le rr.le d.continuous.continuousOn
    (f' := fun _ => 0) d0 intervalIntegrable_const
  simpa [endpt] using e.symm

theorem quiet_wave [FG.Theory] (t) (hw : w ⬝ᵥ w = 1) :
    FG.Quiet (wave b n) t w ∧ FG.CubicTF (FG.base ℂ) (wave b n) t w := by
  have h : z (put t w) = 0 := FG.z_eq_zero.mpr (by simpa using hw)
  apply quiet_seed hw (nice_edge b n _) (side0 _) (niceW b 1 _)
    (Eventually.of_forall (sk_edge b n)) (Eventually.of_forall (valid b 1))
    (FG.side_pos.mono fun x hx => d_edge b n hx.le)
  · exact FG.Here.of_forall fun p v hv => wall_edge b n (FG.z_eq_zero.mpr (by simpa using hv))
  · filter_upwards [FG.side_pos, (Zone.wall n h).eventually.filter_mono FG.side_le]
    exact fun y hy zone => radial_wave b n zone hy

variable [FG.Theory]

open RSec

theorem solves_wave {x} (hx : 0 < defZ x) :
    L (wave b n) x = 0 ∧
      curvature (wave b n) x = defZ x • WCart.disk x (W b 1 x) := by
  have e := seed_solves (show 0 ≤ z x from hx.le)
    (nice_edge b n _) (side0 x) (niceW b 1 x)
    (Eventually.of_forall (sk_edge b n)) (Eventually.of_forall (valid b 1))
    (FG.side_pos.mono fun _ hy => d_edge b n hy.le)
  refine ⟨?_, e.2⟩
  have S : (wave b n x).IsSymm := seed_symm _ _
  have c (o) := WAction.convert_dT o z volB (Fintype.card_fin _)
    FG.metric_base.isMetric S (FG.Theory.N_base x)
  have ein := c .ein
  have db : WAction.dB z (FG.base ℂ) (wave b n) x = 0 := e.1.trans (smul_zero _)
  rw [WAction.dT_ein, db] at ein
  refine (c .den).trans ?_
  simp only [WAction.Raw.convertOut] at ein ⊢
  rw [← ein]
  simp [Ext.EE.raise]

theorem note : Ward.Note (b.osc 1) (wave b n) where
  smooth _ _ := (cd_wave b n).contDiffAt
  symm _ _ := seed_symm _ _
  per := by
    intro x _
    have h := per_wave b n x
    rw [← tickH, Hyp.transform, one_mulVec] at h
    exact h
  nice x _ := nice_wave b n x
  symm_near _ _ := Eventually.of_forall (seed_symm _)
  quiet p := (quiet_wave b n _ p.2.2).1
  tf p := (quiet_wave b n _ p.2.2).2
  odd := odd_wave b n
  free _ hx := (solves_wave b n hx).1
  state := b.state _
  weyl _ hx := by
    have h := (solves_wave b n hx).2
    rw [packW] at h
    exact h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge
