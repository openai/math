module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Algebra in the coupled gravity / divergence system

This file proves identities for the cap stress construction and the
non-divergence coefficients, discharging both contracts in GravityFacts. The
Bianchi and Green identities are consequences of corresponding identities
in physical coordinates, while the gauge contribution is computed by
product rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ _root_.Matrix _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "U" => Mat 4 10

/-! ## First-variation helper -/

section

variable {E F H K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Compute value and first variation along a single direction. -/
structure Delta (x v : E) (f : E → F) (a da : F) : Prop where
  diff : DifferentiableAt ℝ f x
  val : f x = a
  der : fderiv ℝ f x v = da

namespace Delta

variable {x v : E} {f : E → F} {g : E → H} {a da : F} {b db : H}

theorem mk' (v : E) (df : DifferentiableAt ℝ f x) : Delta x v f (f x) (fderiv ℝ f x v) :=
  ⟨df, rfl, rfl⟩

theorem const (x v : E) (a : F) : Delta x v (fun _ => a) a 0 where
  diff := differentiableAt_const _
  val := rfl
  der := by rw [fderiv_fun_const]; rfl

theorem congr (hf : Delta x v f a da) {g : E → F} (he : g =ᶠ[𝓝 x] f) :
    Delta x v g a da where
  diff := hf.diff.congr_of_eventuallyEq he
  val := he.self_of_nhds.trans hf.val
  der := by rw [he.fderiv_eq, hf.der]

theorem prod (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => (f y, g y)) (a,b) (da,db) where
  diff := hf.diff.prodMk hg.diff
  val := Prod.ext hf.val hg.val
  der := by
    rw [(hf.diff.hasFDerivAt.prodMk hg.diff.hasFDerivAt).fderiv]
    exact Prod.ext hf.der hg.der

theorem chain (hf : Delta x v f a da) {h : F → H} (dh : DifferentiableAt ℝ h a) :
    Delta x v (fun y => h (f y)) (h a) (fderiv ℝ h a da) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  refine ⟨dh.comp x df, rfl, ?_⟩
  rw [fderiv_fun_comp _ dh df]
  rfl

theorem clm (hf : Delta x v f a da) (L : F →L[ℝ] H) :
    Delta x v (fun y => L (f y)) (L a) (L da) := by
  simpa only [L.fderiv] using hf.chain L.differentiableAt

theorem bil (hf : Delta x v f a da) (hg : Delta x v g b db)
    {B : F → H → K} (hB : IsBoundedBilinearMap ℝ (Function.uncurry B)) :
    Delta x v (fun y => B (f y) (g y)) (B a b) (B da b + B a db) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  obtain ⟨dg, rfl, rfl⟩ := hg
  exact ⟨hB.differentiableAt_comp df dg, rfl, hB.fderiv_comp_apply df dg v⟩

theorem smul {q : E → ℝ} {r dr} (hq : Delta x v q r dr) (hf : Delta x v f a da) :
    Delta x v (fun y => q y • f y) (r • a) (dr • a + r • da) :=
  hq.bil hf isBoundedBilinearMap_smul

theorem add {g : E → F} {b db} (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => f y + g y) (a+b) (da+db) :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem sub {g : E → F} {b db} (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => f y - g y) (a-b) (da-db) :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

theorem sum {ι : Type} [Fintype ι] {f : ι → E → F} {a da : ι → F}
    (hf : ∀ i, Delta x v (f i) (a i) (da i)) :
    Delta x v (fun y => ∑ i, f i y) (∑ i, a i) (∑ i, da i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const x v (0 : F)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

variable {m n k : ℕ}

theorem mv {f : E → Mat m n} {g : E → V n} {a da b db}
    (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => f y *ᵥ g y) (a *ᵥ b) (da *ᵥ b + a *ᵥ db) :=
  hf.bil hg isBoundedBilinearMap_matrix_mulVec

theorem mm {f : E → Mat m n} {g : E → Mat n k} {a da b db}
    (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => f y * g y) (a * b) (da * b + a * db) :=
  hf.bil hg isBoundedBilinearMap_matrix_mul

theorem dot {f : E → V m} {g : E → V m} {a da b db}
    (hf : Delta x v f a da) (hg : Delta x v g b db) :
    Delta x v (fun y => f y ⬝ᵥ g y) (a ⬝ᵥ b) (da ⬝ᵥ b + a ⬝ᵥ db) :=
  hf.bil hg isBoundedBilinearMap_dotProduct

theorem mvL {g : E → V n} {b db} (hg : Delta x v g b db) (A : Mat m n) :
    Delta x v (fun y => A *ᵥ g y) (A *ᵥ b) (A *ᵥ db) :=
  hg.clm (mulVecB A)

variable {f : T → F} {x : T} {i : Ix}

def vel (i : Ix) (x : T) : T := rad x • Pi.single i 1

theorem rcoord (i : Ix) (hf : DifferentiableAt ℝ f x) :
    Delta x (vel i x) f (f x) (rpd i f x) :=
  ⟨hf, rfl, map_smul _ _ _⟩

theorem rder (hf : Delta x (vel i x) f a da) : rpd i f x = da := by
  rw [← hf.der, vel, map_smul]
  rfl

end Delta

end

theorem Delta.self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : Delta x v (fun z => z) x v :=
  ⟨differentiableAt_id, rfl, congrArg (fun L : E →L[ℝ] E => L v) fderiv_id⟩

/-! ## Algebraic cap stress correction -/

namespace Stress

theorem lower (η : T) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (s : Jet1 G) :
    mat g.1 *ᵥ dJet η g s = dLower η g s := by
  let t : Jet1 G := (s.1, fun i => s.2 i - (2 * η i) • s.1)
  funext i
  rw [dJet_eq, dLower]
  change (mat g.1 *ᵥ dvg g t) i =
    (∑ j, (mat (g.2 j) *ᵥ q j *ᵥ t.1 + mat g.1 *ᵥ q j *ᵥ t.2 j -
      Pi.single j ((t.1 ⬝ᵥ g.2 j) / 2)) : T) i
  rw [lower_dvg hd, Finset.sum_sub_distrib, Pi.sub_apply, Finset.univ_sum_single]
  congr 1
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, add_comm]
  -- avoid unfolding q
  change _ = (mat g.1 i ⬝ᵥ (q j *ᵥ t.2 j)) + (mat (g.2 j) i ⬝ᵥ (q j *ᵥ t.1))
  rw [dotProduct_comm, dotProduct_comm (mat (g.2 j) i)]
  simp only [dotProduct, q_mulVec, mat_apply, Finset.sum_add_distrib]

theorem left (η : T) (s : Jet1 G) : IsLinearMap ℝ (fun g => dLower η g s) where
  map_add g h := by
    simp only [dLower, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      add_mulVec, dotProduct_add, add_div, Pi.single_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  map_smul r g := by
    simp only [dLower, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
      smul_mulVec, dotProduct_smul, div_eq_mul_inv, smul_mul_assoc, Pi.single_smul,
      ← smul_add, ← smul_sub, ← Finset.smul_sum]

theorem right (η : T) (g : Jet1 G) : IsLinearMap ℝ (dLower η g) where
  map_add s t := by
    simp only [dLower, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, mulVec_add,
      add_dotProduct, add_div, Pi.single_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_add_comm (s.2 i), mulVec_add, mulVec_add]
    abel
  map_smul r s := by
    simp only [dLower, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ r,
      ← smul_sub, mulVec_smul, smul_dotProduct, div_eq_mul_inv, smul_mul_assoc, Pi.single_smul,
      ← smul_add, ← Finset.smul_sum]

theorem mv (g s h : G) :
    stressJ g s *ᵥ h = stressCorrection g s h := by
  rw [stressJ]
  apply samples_mulVec
  · intro u v
    simp only [stressCorrection]
    rw [← map_add]
    congr 1
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, dotProduct_add, add_div, add_smul]
    abel
  · intro r u
    simp only [stressCorrection, map_smul, Matrix.mul_smul, dotProduct_smul,
      div_eq_mul_inv, smul_mul_assoc, smul_assoc, ← smul_add, ← smul_neg]

theorem linear (g : G) : IsLinearMap ℝ (stressJ g) where
  map_add s t := by
    refine ext_mulVec fun v => ?_
    rw [add_mulVec, mv, mv, mv]
    simp only [stressCorrection]
    rw [← map_add]
    congr 1
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, add_dotProduct, add_div, add_smul,
      smul_add]
    abel
  map_smul r s := by
    refine ext_mulVec fun v => ?_
    rw [smul_mulVec, mv, mv]
    simp only [stressCorrection, map_smul, Matrix.mul_smul, smul_dotProduct,
      div_eq_mul_inv, smul_mul_assoc, smul_assoc, smul_comm _ r, ← smul_add, ← smul_neg]

theorem dual_swap (A B : M) (h k : G) :
    dualTen (A * mat h * B) ⬝ᵥ k = dualTen (B * mat k * A) ⬝ᵥ h := by
  have e (D : M) (v : G) : dualTen D ⬝ᵥ v = (D * mat v).trace := by
    simp only [dualTen_dot, trace, diag_apply, mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mat_apply, ix_swap j i]
  rw [e, e, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc (B * mat k)]

theorem sym (g s : G) : (stressJ g s).IsSymm := by
  refine sym_of_dot fun v w => ?_
  simp only [mv, stressCorrection, map_add, map_neg, map_smul, dualTen_dualMat,
    add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dual_swap _ _ v w, dual_swap _ _ v w]
  ring

/-- Hard part of the linear divergence identity, on a single frequency. -/
theorem cancel {g : G} (hd : (mat g).det ≠ 0) (s h : G) (i : Ix) :
    mat h *ᵥ q i *ᵥ s - Pi.single i ((s ⬝ᵥ h) / 2) +
    mat g *ᵥ q i *ᵥ stressJ g s *ᵥ h =
    -(mat g *ᵥ dualMat s *ᵥ lorenz g (Pi.single i 1) *ᵥ h) := by
  let a := (mat g)⁻¹
  let S := dualMat s
  have ha : a.IsSymm := (isSymm_mat g).inv
  have hS : S.IsSymm := isSymm_dualMat _
  let r := (s ⬝ᵥ h) / 2
  let t := tr g h / 2
  let e : T := Pi.single i 1
  have hcorr : dualMat (stressJ g s *ᵥ h) =
      -(a * mat h * S + S * mat h * a) + r • a + t • S := by
    rw [mv]
    refine dualMat_dualTen_of_isSymm (A := -(a * mat h * S + S * mat h * a) + r • a + t • S) ?_
    unfold Matrix.IsSymm
    simp only [transpose_add, transpose_neg, transpose_smul, transpose_mul,
      ha.eq, hS.eq, (isSymm_mat h).eq, Matrix.mul_assoc]
    rw [add_comm (S * _) (a * _)]
  have hq (v : G) : q i *ᵥ v = dualMat v *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one]
    exact funext fun j => (q_mulVec i v j).trans ((isSymm_dualMat _).apply _ _)
  have he : Pi.single i r = r • e := by rw [show e = Pi.single i 1 from rfl, ← Pi.single_smul]; simp
  rw [lorenz_formula hd, hq, hq, hcorr, he]
  simp only [a, add_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec,
    mulVec_add, mulVec_neg, mulVec_smul, mv_inv hd, mulVec_sub]
  abel

theorem low_mv (η : T) (g s : Jet1 G) (v : G) :
    stressLinear η g s *ᵥ v =
      dLower η (v, 0) s +
      dLower η g (stressJ g.1 s.1 *ᵥ v, fun i => stressDJ g s i *ᵥ v) := by
  rw [stressLinear]
  apply samples_mulVec
  · intro u v
    rw [add_add_add_comm (dLower η (u,0) s), ← (right η g).map_add,
      ← (left η s).map_add]
    simp only [Prod.mk_add_mk, add_zero, mulVec_add]
    rfl
  · intro r u
    rw [smul_add, ← (right η g).map_smul, ← (left η s).map_smul]
    simp only [Prod.smul_mk, smul_zero, mulVec_smul]
    rfl

variable {x : T} (η : T) {g s h : Tensor}
  (hd : (mat (g x)).det ≠ 0) (hg : DifferentiableAt ℝ g x)
  (hs : DifferentiableAt ℝ s x) (hh : DifferentiableAt ℝ h x)
include hd hg hs hh

theorem deltaJ (i : Ix) :
    Delta x (Delta.vel i x) (fun y => stressJ (g y) (s y) *ᵥ h y)
      (stressJ (g x) (s x) *ᵥ h x)
      (stressDJ (rj1 g x) (rj1 s x) i *ᵥ h x + stressJ (g x) (s x) *ᵥ rpd i h x) := by
  rw [stressDJ]
  have hc : DifferentiableAt ℝ (Function.uncurry stressJ) (g x, s x) :=
    (stressJ_cd (x := (g x, s x)) (k := 1) contDiffAt_id.fst
      contDiffAt_id.snd hd).differentiableAt one_ne_zero
  exact (((Delta.rcoord i hg).prod (.rcoord i hs)).chain hc).mv (.rcoord i hh)

theorem linear_cancel :
    dLower η (rj1 g x) (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x) +
        dLower η (rj1 h x) (rj1 s x) =
      stressLinear η (rj1 g x) (rj1 s x) *ᵥ h x -
        mat (g x) *ᵥ dualMat (s x) *ᵥ
          ∑ i, lorenz (g x) (Pi.single i 1) *ᵥ rpd i h x := by
  rw [low_mv]
  simp only [dLower, rj1_fst, Pi.zero_apply, map_zero, zero_mulVec, dotProduct_zero,
    zero_div, Pi.single_zero, mulVec_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x).2 i = _
      from (deltaJ hd hg hs hh i).rder, add_comm (_ *ᵥ h x) (_ *ᵥ rpd i h x),
    add_sub_assoc (_ *ᵥ rpd i h x), mulVec_add, mulVec_add]
  rw [sub_eq_add_neg _ (mat (g x) *ᵥ dualMat _ *ᵥ _),
    ← cancel hd (s x) (rpd i h x) i, show (rj1 h x).2 i = rpd i h x from rfl]
  abel

theorem quadratic_cancel :
    dLower η (rj1 h x) (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x) =
      (∑ i, rpd i (fun y => stressFlux (g y) (s y) (h y) i) x) +
      stressLower η (rj1 g x) (rj1 s x) (h x) := by
  simp only [dLower, rj1_fst, stressLower, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := rpd i h x
  let A := stressJ (g x) (s x)
  let u := A *ᵥ h x
  let d := stressDJ (rj1 g x) (rj1 s x) i *ᵥ h x
  let v := d + A *ᵥ w
  have vh := Delta.rcoord i hh
  have vu := deltaJ hd hg hs hh i
  have e : rpd i (fun y => stressFlux (g y) (s y) (h y) i) x =
      mat w *ᵥ q i *ᵥ u + mat (h x) *ᵥ q i *ᵥ v -
        Pi.single i (((v ⬝ᵥ h x) + (u ⬝ᵥ w)) / 4) := by
    let L : ℝ →L[ℝ] T := LinearMap.toContinuousLinearMap {
      toFun := fun a => Pi.single i (a / 4)
      map_add' := by intros; rw [add_div, Pi.single_add]
      map_smul' := by intros; rw [smul_div_assoc, Pi.single_smul]; rfl
    }
    unfold stressFlux
    exact (((vh.clm mat).mv (vu.mvL _)).sub ((vu.dot vh).clm L)).rder
  have e' : ((v ⬝ᵥ h x) + (u ⬝ᵥ w)) / 4 = ((d ⬝ᵥ h x) / 4) + ((u ⬝ᵥ w) / 2) := by
    have ea : Aᵀ = A := (sym ..).eq
    unfold v u
    rw [add_dotProduct, mv_dot A w, ea, dotProduct_comm w]
    ring
  rw [e, e', Pi.single_add, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul,
    show (rj1 (fun y => stressJ (g y) (s y) *ᵥ h y) x).2 i = v from vu.rder,
    show (rj1 h x).2 i = w from rfl]
  abel

end Stress

public theorem makeStressAPI : StressAPI where
  lower_dJet := Stress.lower
  dLower_left := Stress.left
  dLower_right := Stress.right
  stressJ_symm := Stress.sym
  stressJ_linear := Stress.linear
  stressJ_mulVec := Stress.mv
  stressLinear_exact := Stress.linear_cancel
  stressFlux_exact := Stress.quadratic_cancel
  stressFlux_smul g s h r := by
    funext i
    simp only [stressFlux, map_smul, smul_mulVec, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_div_assoc, Pi.single_smul,
      ← smul_sub, Pi.smul_apply, sq, mul_smul]
  stressLower_smul η g s h r := by
    simp only [stressLower, map_smul, smul_mulVec, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_div_assoc, Pi.single_smul,
      smul_comm _ r, ← smul_sub, ← Finset.smul_sum, sq, mul_smul]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gravity.makeStressAPI

/-! ## Gauge part of the principal and lower coefficients -/

namespace Fix

/-- Package the changes of jet components needed to differentiate
`cJet`. This lets us handle both physical and normalized coordinates. -/
structure Family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : T) (v : Ix → T) (η : T) (f : T → Jet1 E) (a : Jet2 E) : Prop where
  fst (i) : Delta x (v i) (fun y => (f y).1) a.1.1 (a.1.2 i)
  snd (i j) : Delta x (v i) (fun y => (f y).2 j) (a.1.2 j)
    (a.2 i j + η i • a.1.2 j)

def top (j : Ix) : Block →L[ℝ] U :=
  (matrixMulB (q j)).comp Block.bMap

/-- Gauge detector coefficients. -/
def P (b : Jet1 Block) : U := b.1.A * cLow b
def Q (b : Block) (j : Ix) : U := b.A * cTop b j

def dP (η : T) (b : Jet2 Block) (i : Ix) : U :=
  (b.1.2 i).A * cLow b.1 + b.1.1.A * cLowDer η b i

def dQ (b : Jet1 Block) (i j : Ix) : U :=
  (b.2 i).A * cTop b.1 j + b.1.A * cTop (b.2 i) j

theorem cJet_eq (b : Jet1 Block) (h : Jet1 G) :
    cJet b h = P b *ᵥ h.1 + ∑ j, Q b.1 j *ᵥ h.2 j := by
  simp only [cJet, P, Q, mulVec_add, mulVec_sum, mulVec_mulVec]

section

variable {x : T} {v : Ix → T} {η : T}
    {b : T → Jet1 Block} {B : Jet2 Block} {h : T → Jet1 G} {H : Jet2 G}

theorem delta_low (hb : Family x v η b B) (i : Ix) :
    Delta x (v i) (fun y => cLow (b y)) (cLow B.1) (cLowDer η B i) := by
  have step (j : Ix) :
      Delta x (v i) (fun y => top j ((b y).2 j)) (top j (B.1.2 j))
        (top j (B.2 i j) + η i • top j (B.1.2 j)) := by
    rw [← map_smul, ← map_add]
    exact (hb.snd i j).clm (top j)
  exact (((hb.fst i).clm Block.gammaMap).mm ((hb.fst i).clm Block.bMap)).add
    (Delta.sum step)

/-- Expansion of the covariant-in-weight derivative of the gauge detector. -/
def row (η : T) (B : Jet2 Block) (H : Jet2 G) (i : Ix) : T :=
  (dP η B i - η i • P B.1) *ᵥ H.1.1 + P B.1 *ᵥ H.1.2 i +
  (∑ j, dQ B.1 i j *ᵥ H.1.2 j) +
  (∑ j, Q B.1.1 j *ᵥ H.2 i j)

theorem delta_c (hb : Family x v η b B) (hh : Family x v η h H) (i : Ix) :
    Delta x (v i) (fun y => cJet (b y) (h y)) (cJet B.1 H.1)
      (row η B H i + η i • cJet B.1 H.1) := by
  have a := (hb.fst i).clm Block.aMap
  have p : Delta x (v i) (fun y => P (b y)) (P B.1) (dP η B i) :=
    a.mm (delta_low hb i)
  have q (j : Ix) : Delta x (v i) (fun y => Q (b y).1 j) (Q B.1.1 j) (dQ B.1 i j) :=
    a.mm ((hb.fst i).clm (top j))
  simp only [cJet_eq]
  convert (p.mv (hh.fst i)).add (Delta.sum fun j => (q j).mv (hh.snd i j)) using 1
  simp only [row, sub_mulVec, smul_mulVec, smul_add, mulVec_add, mulVec_smul,
    Finset.sum_add_distrib, Finset.smul_sum]
  abel

end

theorem zJet_eq (η : T) (b : Block) (u : Jet1 T) :
    zJet η b u =
      (b.B * b.gammaᵀ) *ᵥ u.1 -
      ∑ i, (cTop b i)ᵀ *ᵥ (u.2 i - η i • u.1) := by
  simp only [zJet, mulVec_sub, mulVec_sum, mulVec_mulVec, cTop, transpose_mul, b.isSymm_B.eq]

def S (b : Block) : Mat 10 4 := b.B * b.gammaᵀ

theorem a_eq (b : Block) (i j : Ix) :
    fixA b i j = (cTop b i)ᵀ * Q b j :=
  Matrix.mul_assoc ..

theorem b_eq (b : Jet1 Block) (j : Ix) :
    fixB b j = (∑ i, (cTop b.1 i)ᵀ * dQ b i j) + (cTop b.1 j)ᵀ * P b
      - S b.1 * Q b.1 j := by
  simp only [fixB, P, Q, S, dQ, Matrix.mul_assoc]

theorem c_eq (η : T) (B : Jet2 Block) :
    fixC η B = (∑ i, (cTop B.1.1 i)ᵀ * (dP η B i - η i • P B.1)) -
      S B.1.1 * P B.1 := rfl

theorem assemble (η : T) (B : Jet2 Block) (H : Jet2 G) :
    S B.1.1 *ᵥ cJet B.1 H.1 - (∑ i, (cTop B.1.1 i)ᵀ *ᵥ row η B H i) =
      -(∑ i, ∑ j, fixA B.1.1 i j *ᵥ H.2 i j) -
      (∑ i, fixB B.1 i *ᵥ H.1.2 i) - fixC η B *ᵥ H.1.1 := by
  simp only [cJet_eq, row, a_eq, b_eq, c_eq, mulVec_add, add_mulVec, sub_mulVec,
    mulVec_sum, sum_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mulVec_mulVec]
  rw [Finset.sum_comm]
  abel

theorem expand (η : T) (B : Jet2 Block) (H : Jet2 G) (u : Jet1 T)
    (hu : u.1 = cJet B.1 H.1)
    (hd : ∀ i, u.2 i = row η B H i + η i • cJet B.1 H.1) :
    zJet η B.1.1 u =
      -(∑ i, ∑ j, fixA B.1.1 i j *ᵥ H.2 i j) -
      (∑ i, fixB B.1 i *ᵥ H.1.2 i) - fixC η B *ᵥ H.1.1 := by
  simp only [zJet_eq, hu, hd, add_sub_cancel_right]
  exact assemble ..

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : T} {f : T → E}

theorem phys (hf : ContDiffAt ℝ 2 f x) :
    Family x (fun i => Pi.single i 1) 0 (j1 f) (j2 f x) where
  fst _ := .mk' _ (hf.differentiableAt (by decide))
  snd i j := by
    have h : ContDiffAt ℝ 1 (pd j f) x := hf.pd j le_rfl
    rw [Pi.zero_apply, zero_smul, add_zero]
    exact Delta.mk' _ (h.differentiableAt one_ne_zero)

theorem normed (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) :
    Family x (fun i => Delta.vel i x) (dir x) (rj1 f) (rj2 f x) where
  fst _ := .rcoord _ (hf.differentiableAt (by decide))
  snd i j := by
    have h : ContDiffAt ℝ 1 (pd j f) x := hf.pd j le_rfl
    have d := (Delta.rcoord i (differentiableAt_rad hx)).smul
      (Delta.rcoord i (h.differentiableAt one_ne_zero))
    have e : (rj2 f x).2 i j + dir x i • (rj2 f x).1.2 j =
        rpd i rad x • pd j f x + rad x • rpd i (pd j f) x := by
      change rad x ^ 2 • pd i (pd j f) x + dir x i • (rad x • pd j f x) = _
      rw [rpd, rpd, pd_rad i hx, smul_eq_mul, mul_comm (rad x) (dir x i),
        mul_smul, sq, mul_smul, add_comm]
    rw [e]
    exact d

theorem expand_phys {b : BlockField} {h : Tensor}
    (hb : ContDiffAt ℝ 2 b x) (hh : ContDiffAt ℝ 2 h x) :
    zJet 0 (b x) (j1 (fun y => cJet (j1 b y) (j1 h y)) x) =
      -(∑ i, ∑ j, fixA (b x) i j *ᵥ (j2 h x).2 i j) -
      (∑ i, fixB (j1 b x) i *ᵥ pd i h x) - fixC 0 (j2 b x) *ᵥ h x :=
  expand _ (j2 b x) (j2 h x) _ rfl fun i =>
    (delta_c (phys hb) (phys hh) i).der

theorem expand_norm (hx : x ≠ 0) {b : BlockField} {h : Tensor}
    (hb : ContDiffAt ℝ 2 b x) (hh : ContDiffAt ℝ 2 h x) :
    gaugeZ b (gaugeC b h) x =
      -(∑ i, ∑ j, fixA (b x) i j *ᵥ (rj2 h x).2 i j) -
      (∑ i, fixB (rj1 b x) i *ᵥ rpd i h x) - fixC (dir x) (rj2 b x) *ᵥ h x := by
  rw [gaugeZ, puncture_eq _ hx, gaugeC, rj1_congr (puncture_ev _ hx)]
  exact expand _ (rj2 b x) (rj2 h x) _ rfl fun i =>
    (delta_c (normed hx hb) (normed hx hh) i).rder

/-- The gauge contribution to the subprincipal symmetric part.
Only the derivative-of-coefficient term contributes; all cross terms
between the zeroth and first order detector parts are skew. -/
theorem skew {b : BlockField} {v : Ix → T} {db : Ix → Block}
    (hb : ∀ i, Delta x (v i) b (b x) (db i)) (j : Ix) :
    ∃ D : Ix → N,
      (∀ i, Delta x (v i) (fun y => fixA (b y) i j) (fixA (b x) i j) (D i)) ∧
      fixB (b x, db) j + (fixB (b x, db) j)ᵀ = (∑ i, D i) + (∑ i, D i)ᵀ := by
  let B : Jet1 Block := (b x, db)
  let D (i) := (cTop (db i) i)ᵀ * Q (b x) j + (cTop (b x) i)ᵀ * dQ B i j
  refine ⟨D, fun i => ?_, ?_⟩
  · simp only [a_eq]
    exact (((hb i).clm (top i)).clm transposeL).mm
      (((hb i).clm Block.aMap).mm ((hb i).clm (top j)))
  let R := (cTop (b x) j)ᵀ * P B
  have hr : Rᵀ = (S (b x) + ∑ i, (cTop (db i) i)ᵀ) * Q (b x) j := by
    have hlo : (cLow B)ᵀ = S (b x) + ∑ i, (cTop (db i) i)ᵀ := by
      rw [cLow, transpose_add, transpose_mul, B.1.isSymm_B.eq, transpose_sum]
      rfl
    unfold R P
    rw [transpose_mul, transpose_transpose, transpose_mul, B.1.isSymm_A.eq, hlo,
      Matrix.mul_assoc]
    rfl
  have he : fixB (b x, db) j = (∑ i, D i) + R - Rᵀ := by
    rw [b_eq, hr, Matrix.add_mul, Matrix.sum_mul]
    simp only [D, R, B, Finset.sum_add_distrib]
    abel
  rw [he, transpose_sub, transpose_add, transpose_transpose]
  abel

theorem low_scale (r : ℝ) (b : Jet1 Block) :
    cLow (scaleBlock1 r b) = r • cLow b := by
  simp only [cLow, scaleBlock1, scaleBlock, Block.gamma, Block.B, Prod.smul_snd,
    Prod.smul_fst, map_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, smul_add]

theorem fixB_scale (r : ℝ) (b : Jet1 Block) :
    fixB (scaleBlock1 r b) = r • fixB b := by
  funext j
  simp only [Pi.smul_apply, fixB, low_scale]
  simp only [scaleBlock1, scaleBlock, cTop, Block.B, Block.A, Block.gamma,
    Prod.smul_snd, Prod.smul_fst, map_smul, transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← Finset.smul_sum, ← smul_sub]

theorem lowDer_scale (r : ℝ) (η : T) (b : Jet2 Block) (i) :
    cLowDer (r • η) (scaleBlock2 r b) i = r ^ 2 • cLowDer η b i := by
  simp only [cLowDer, scaleBlock2, scaleBlock1, scaleBlock, cTop, Block.B, Block.gamma,
    Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, map_smul, Matrix.mul_smul, Matrix.smul_mul,
    sq, smul_eq_mul, mul_smul, smul_comm (η i) r, ← smul_add, ← Finset.smul_sum]

theorem fixC_scale (r : ℝ) (η : T) (b : Jet2 Block) :
    fixC (r • η) (scaleBlock2 r b) = r ^ 2 • fixC η b := by
  have e (i : Ix) (u : U) : η i • r • u = r • η i • u := smul_comm ..
  simp only [fixC, lowDer_scale]
  simp only [scaleBlock2, low_scale]
  simp only [scaleBlock1, scaleBlock, cTop, Block.B, Block.A, Block.gamma,
    Pi.smul_apply, Prod.smul_fst, map_smul, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    sq, smul_eq_mul, mul_smul, e, ← smul_add, ← smul_sub, ← Finset.smul_sum]

end Fix

/-! ## Einstein coefficients

Write the derivative term by varying the slopes only. Polarization
against the Hessian of the Lagrangian exposes the symmetric part.
-/

namespace Ein

theorem moms_diff {g : Jet1 G} (hd : (mat g.1).det ≠ 0) :
    DifferentiableAt ℝ (moms 0) g :=
  (moms_cd (n := 1) contDiffAt_const contDiffAt_id hd).differentiableAt one_ne_zero

def mixed (g : Jet1 G) (j : Ix) (v : G) : G :=
  ∑ i, dA g.1 j i v *ᵥ g.2 i

theorem slope {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (r : Hess G)
    (j : Ix) (v : G) :
    fderiv ℝ (ein 0) (g,r) ((0, Pi.single j v), 0) =
      (fderiv ℝ (moms 0) g (0, Pi.single j v)).1 - mixed g j v -
      ∑ i, dA g.1 i j (g.2 i) *ᵥ v := by
  let w : Ix → G := Pi.single j v
  have dw := Delta.self g.2 w
  have dz := (Delta.const g.2 w g.1).prod dw
  have dw' (i) : Delta g.2 w (fun z => z i) (g.2 i) (w i) :=
    dw.clm (ContinuousLinearMap.proj i)
  have dm := (dz.chain (moms_diff (g := g) hd)).clm (ContinuousLinearMap.fst ℝ G _)
  have hnon := Delta.sum fun i => Delta.sum fun k =>
    ((dw' i).clm (dA g.1 i k)).mv (dw' k)
  let c := ∑ i, ∑ k, einA g.1 i k *ᵥ r i k
  have de := (dz.prod (.const _ _ r)).chain (ein_diff (g := (g, r)) hd)
  have key :
      fderiv ℝ (ein 0) (g,r) ((0,w), 0) =
      (fderiv ℝ (moms 0) g (0,w)).1 -
      (∑ i, ∑ k, (dA g.1 i k (w i) *ᵥ g.2 k + dA g.1 i k (g.2 i) *ᵥ w k)) - 0 :=
    de.der.symm.trans ((dm.sub hnon).sub (.const _ _ c)).der
  have ha : ∑ i, ∑ k, dA g.1 i k (w i) *ᵥ g.2 k = mixed g j v := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [show w j = v by simp [w]]
      rfl
    · intro i _ h
      simp only [w, Pi.single_eq_of_ne h, map_zero, zero_mulVec, Finset.sum_const_zero]
  have hb (i) : ∑ k, dA g.1 i k (g.2 i) *ᵥ w k = dA g.1 i j (g.2 i) *ᵥ v := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [show w j = v by simp [w]]
    · intro k _ h
      simp only [w, Pi.single_eq_of_ne h, mulVec_zero]
  simp only [Finset.sum_add_distrib, ha, hb, sub_add_eq_sub_sub, sub_zero] at key
  exact key

theorem b_mv (g : Jet1 G) (j : Ix) (v : G) :
    einB g j *ᵥ v = -fderiv ℝ (ein 0) (g,0) ((0, Pi.single j v), 0) := by
  rw [einB]
  apply samples_mulVec
  · intro a b
    rw [← neg_add, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, Pi.single_add,
      add_zero, add_zero]
  · intro c a
    rw [smul_neg, ← map_smul, Prod.smul_mk, Prod.smul_mk, Pi.single_smul, smul_zero,
      smul_zero]

theorem c_mv (g : Jet2 G) (v : G) :
    einC g *ᵥ v = -fderiv ℝ (ein 0) g ((v, 0), 0) := by
  rw [einC]
  apply samples_mulVec
  · intro a b
    rw [← neg_add, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero]
  · intro c a
    rw [smul_neg, ← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]

theorem C_scale (r : ℝ) {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) :
    einC (scaleJet2 r g) = r ^ 2 • einC g := by
  refine ext_mulVec fun v => ?_
  rw [c_mv, smul_mulVec, c_mv, smul_neg, ← ein_fderiv_scale r hd]
  simp only [scaleJet2, scaleJet1, smul_zero]

theorem expand {g : Jet2 G} (hd : (mat g.1.1).det ≠ 0) (v : Jet2 G) :
    fderiv ℝ (ein 0) g v = prin g.1.1 v.2 - (∑ i, einB g.1 i *ᵥ v.1.2 i) -
      einC g *ᵥ v.1.1 := by
  let w (i : Ix) : Jet2 G := ((0, Pi.single i (v.1.2 i)), 0)
  have hb (i) : einB g.1 i *ᵥ v.1.2 i = -fderiv ℝ (ein 0) g (w i) := by
    rw [b_mv, slope hd, ← slope hd g.2]
  simp only [hb, Finset.sum_neg_distrib]
  rw [c_mv, prin, ← fderiv_ein_hess 0 g hd, sub_neg_eq_add, sub_neg_eq_add,
    ← map_sum, ← map_add, ← map_add]
  congr 1
  symm
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, zero_add, add_zero, Prod.fst_sum, Prod.snd_sum,
      w, Finset.sum_const_zero, Finset.univ_sum_single]

theorem mixed_eq {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (u : G) (j : Ix) :
    (fderiv ℝ (moms 0) g (u,0)).2 j = mixed g j u := by
  have hf := (((Delta.self g.1 u).prod (.const _ _ g.2)).chain
    (moms_diff (g := g) hd)).clm (ContinuousLinearMap.snd ℝ G _)
  have da (i : Ix) : Delta g.1 u (fun z => einA z j i)
      (einA g.1 j i) (dA g.1 j i u) :=
    Delta.mk' _ ((einA_cd (n := 1) contDiffAt_id hd j i).differentiableAt one_ne_zero)
  have key : (fderiv ℝ (moms 0) g (u,0)).2 j =
      ∑ i, (dA g.1 j i u *ᵥ g.2 i + einA g.1 j i *ᵥ 0) :=
    (hf.clm (ContinuousLinearMap.proj j)).der.symm.trans
      (Delta.sum fun i => (da i).mv (.const _ _ _)).der
  simpa only [mixed, mulVec_zero, add_zero] using key

def dsum (g : Jet1 G) (j : Ix) : N :=
  ∑ i, dA g.1 i j (g.2 i)

theorem b_dot {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (u v : G) (j : Ix) :
    (einB g j *ᵥ v) ⬝ᵥ u =
      (dsum g j *ᵥ v) ⬝ᵥ u + (mixed g j v) ⬝ᵥ u - (mixed g j u) ⬝ᵥ v := by
  have e := fderiv_moms_symm hd 0 (0, Pi.single j v) (u,0)
  simp only [dotJ, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, add_zero,
    zero_add] at e
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at e
  · rw [Pi.single_eq_same, mixed_eq hd] at e
    rw [b_mv, slope hd, neg_dotProduct, sub_dotProduct, sub_dotProduct, e, dsum, sum_mulVec]
    abel
  · intro k _ h
    rw [Pi.single_eq_of_ne h, dotProduct_zero]

theorem b_scale (r : ℝ) {g : Jet1 G} (hd : (mat g.1).det ≠ 0) :
    einB (scaleJet1 r g) = r • einB g := by
  funext j
  refine ext_mulVec fun v => ext_dot fun u => ?_
  rw [Pi.smul_apply, smul_mulVec, smul_dotProduct,
    b_dot (g := scaleJet1 r g) hd, b_dot hd]
  simp only [scaleJet1, dsum, mixed, Pi.smul_apply, map_smul, mulVec_smul, ← Finset.smul_sum,
    smul_mulVec, smul_dotProduct, smul_sub, smul_add]

theorem sym_jet {g : Jet1 G} (hd : (mat g.1).det ≠ 0) (j : Ix) :
    einB g j + (einB g j)ᵀ = dsum g j + (dsum g j)ᵀ := by
  refine ext_mulVec fun v => ext_dot fun u => ?_
  have swap (A : N) : (Aᵀ *ᵥ v) ⬝ᵥ u = (A *ᵥ u) ⬝ᵥ v := by
    rw [← dot_mv, dotProduct_comm]
  simp only [add_mulVec, add_dotProduct, swap, b_dot hd]
  abel

theorem sym {x : T} {v : Ix → T} {g : Tensor} {dg : Ix → G}
    {b : BlockField} {db : Ix → Block} (hd : (mat (g x)).det ≠ 0)
    (hg : ∀ i, Delta x (v i) g (g x) (dg i))
    (hb : ∀ i, Delta x (v i) b (b x) (db i)) (j : Ix) :
    linB (g x, dg) (b x, db) j + (linB (g x, dg) (b x, db) j)ᵀ =
      ∑ i, fderiv ℝ (fun y => linA (g y) (b y) i j + linA (g y) (b y) j i) x (v i) := by
  obtain ⟨D, hD, e⟩ := Fix.skew hb j
  let E (i) := dA (g x) i j (dg i)
  have der (i) :
      fderiv ℝ (fun y => linA (g y) (b y) i j + linA (g y) (b y) j i) x (v i) =
      E i + D i + (E i + D i)ᵀ := by
    have de : DifferentiableAt ℝ (fun z => einA z i j) (g x) :=
      ((einA_cd (n := 1) contDiffAt_id hd i j).differentiableAt one_ne_zero)
    have dl : Delta x (v i) (fun y => linA (g y) (b y) i j)
        (linA (g x) (b x) i j) (E i + D i) := by
      unfold linA
      exact ((hg i).chain de).add (hD i)
    have ev : (fun y => linA (g y) (b y) j i) =ᶠ[𝓝 x]
        fun y => (linA (g y) (b y) i j)ᵀ := by
      have c : ContinuousAt (fun y => mat (g y)) x :=
        mat.continuous.continuousAt.comp (hg i).diff.continuousAt
      exact (c.matrix_det.eventually_ne hd).mono fun _ h => (transpose_linA h ..).symm
    exact (dl.add ((dl.clm transposeL).congr ev)).der
  simp only [linB, Pi.add_apply, der, Finset.sum_add_distrib, transpose_add, ← transpose_sum]
  rw [add_add_add_comm, e, sym_jet (g := (g x, dg)) hd, add_add_add_comm]
  rfl

end Ein

/-! ## Green identity -/

namespace Green

def detector (b : BlockField) (k : Tensor) (x : T) : T :=
  (b x).gamma *ᵥ (b x).B *ᵥ k x +
    ∑ i, q i *ᵥ rpd i (fun y => (b y).B *ᵥ k y) x

def fluxZ (b : BlockField) (u : VField) (k : Tensor) (i : Ix) (x : T) : ℝ :=
  ((q i *ᵥ (b x).B *ᵥ k x) ⬝ᵥ u x) / rad x

variable {x : T}

/-- Product rule for the radial flux. -/
theorem z_row (hx : x ≠ 0) {f u : VField}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (i : Ix) :
    rad x ^ 2 * pd i (fun y => (f y ⬝ᵥ u y) / rad y) x =
      (rpd i f x) ⬝ᵥ u x + f x ⬝ᵥ (rpd i u x - dir x i • u x) := by
  let F := fun y => (f y ⬝ᵥ u y) / rad y
  have er := (rad_pos_iff.mpr hx).ne'
  have hF : DifferentiableAt ℝ F x := by
    simp only [F, div_eq_mul_inv]
    exact (hf.dotProduct hu).mul ((differentiableAt_rad hx).inv er)
  have he : F * rad =ᶠ[𝓝 x] fun y => f y ⬝ᵥ u y :=
    (eventually_ne_nhds hx).mono fun _ hy =>
      div_mul_cancel₀ _ (rad_pos_iff.mpr hy).ne'
  have he' : pd i (F * rad) x = pd i (fun y => f y ⬝ᵥ u y) x := by
    rw [pd, he.fderiv_eq]; rfl
  rw [pd_mul hF (differentiableAt_rad hx), pd_dotProduct hf hu, pd_rad i hx] at he'
  simp only [rpd, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have e : F x * rad x = f x ⬝ᵥ u x := he.self_of_nhds
  linear_combination rad x * he' - dir x i * e

theorem z (hx : x ≠ 0) {b : BlockField} {k : Tensor} {u : VField}
    (hb : DifferentiableAt ℝ b x) (hk : DifferentiableAt ℝ k x) (hu : DifferentiableAt ℝ u x) :
    k x ⬝ᵥ gaugeZ b u x + rad x ^ 2 * ∑ i, pd i (fluxZ b u k i) x =
      detector b k x ⬝ᵥ u x := by
  let p := fun y => (b y).B *ᵥ k y
  have hp : DifferentiableAt ℝ p x :=
    (Block.bMap.differentiableAt.comp x hb).matrix_mulVec hk
  have e (i) : rad x ^ 2 * pd i (fluxZ b u k i) x =
      (q i *ᵥ rpd i p x) ⬝ᵥ u x +
        p x ⬝ᵥ ((q i)ᵀ *ᵥ (rpd i u x - dir x i • u x)) := by
    have h := (Delta.rcoord i hp).mvL (q i)
    rw [← h.rder, ← mv_dot]
    exact z_row hx h.diff hu i
  rw [gaugeZ, puncture_eq _ hx, zJet, dot_mv, (b x).isSymm_B.eq,
    dotProduct_sub, ← mv_dot, dotProduct_sum, detector, add_dotProduct,
    sum_dotProduct, Finset.mul_sum]
  simp only [e, Finset.sum_add_distrib]
  rw [add_comm (∑ i, ((q i *ᵥ rpd i p x) ⬝ᵥ u x)), ← add_assoc]
  exact congrArg₂ (· + ·) (sub_add_cancel ..) rfl

open EAlg.Weak (momentum fluxM)

def flux (g : Tensor) (b : BlockField) (h k : Tensor) (i : Ix) : T → ℝ :=
  fluxM (momentum 0 g h) k i + fluxZ b (gaugeC b h) k i

def adj (g : Tensor) (b : BlockField) (h k : Tensor) (x : T) : ℝ :=
  rad x ^ 2 * dotJ (momentum 0 g h x) (j1 k x) +
  detector b k x ⬝ᵥ ((b x).A *ᵥ detector b h x)

theorem zero_right (g : Tensor) (b : BlockField) (h k : Tensor) (i : Ix)
    (hk : k x = 0) : flux g b h k i x = 0 := by
  simp only [flux, Pi.add_apply, fluxM, fluxZ, hk, dotProduct_zero, mulVec_zero,
    zero_dotProduct, zero_div, add_zero]

theorem zero_left (g : Tensor) (b : BlockField) (h k : Tensor) (i : Ix)
    (hh : h =ᶠ[𝓝 x] 0) : flux g b h k i x = 0 := by
  simp only [flux, Pi.add_apply, fluxM, Weak.momentum_zero_at hh,
    Prod.snd_zero, Pi.zero_apply, zero_dotProduct, fluxZ, gaugeC_congr .rfl hh,
    (gaugeC_linear b).zero, dotProduct_zero, zero_div, add_zero]

variable {g h k : Tensor} {b : BlockField} (hd : Good g) (hg : IsCd 2 g) (hb : IsCd 2 b)
  (hh : IsCd 2 h) (hk : IsCd 2 k)

include hd hg hh hk in
theorem m_cd (hx : x ≠ 0) (i : Ix) :
    ContDiffAt ℝ 1 (fluxM (momentum 0 g h) k i) x :=
  Weak.fluxM_cd (det_ne_of_good hd hx) (hg.contDiffAt hx) (hh.contDiffAt hx)
    (hk.contDiffAt hx) i

include hb hh hk in
theorem z_cd (hx : x ≠ 0) (i : Ix) :
    ContDiffAt ℝ 1 (fluxZ b (gaugeC b h) k i) x :=
  have hg : IsCd 1 (gaugeC b h) := gaugeC_isCd hb hh
  have c : ContDiffAt ℝ 1 (fun y => (q i *ᵥ (b y).B *ᵥ k y) ⬝ᵥ gaugeC b h y) x :=
    (contDiffAt_const.matrix_mulVec
      (((Block.bMap.contDiff.contDiffAt.comp x (hb.contDiffAt hx)).matrix_mulVec
        (hk.contDiffAt hx)).of_le (by decide))).dotProduct (hg.contDiffAt hx)
  c.div (contDiffAt_rad hx) (rad_pos_iff.mpr hx).ne'

include hd hg hb hh hk

theorem cd (i : Ix) : IsCd 1 (flux g b h k i) where
  at_zero := zero_right _ _ _ _ _ hk.at_zero
  contDiffAt hx := (m_cd hd hg hh hk hx i).add (z_cd hb hh hk hx i)

theorem one_side (hx : x ≠ 0) :
    k x ⬝ᵥ (gravLin g h x + gaugeZ b (gaugeC b h) x) +
      rad x ^ 2 * (∑ i, pd i (flux g b h k i) x) = adj g b h k x := by
  have hk₀ : ContDiffAt ℝ 1 k x := (hk.contDiffAt hx).of_le (by decide)
  have m := Weak.one_side (lam := 0) (det_ne_of_good hd hx) (hg.contDiffAt hx)
    (hh.contDiffAt hx) (hk.contDiffAt hx)
  rw [Weak.lin] at m
  have db := (hb.contDiffAt hx).differentiableAt (by decide)
  have hu : IsCd 1 (gaugeC b h) := gaugeC_isCd hb hh
  have z := z hx db (hk₀.differentiableAt one_ne_zero)
    ((hu.contDiffAt hx).differentiableAt one_ne_zero)
  have eu : gaugeC b h x = (b x).A *ᵥ detector b h x :=
    gaugeC_eq hx db ((hh.contDiffAt hx).differentiableAt (by decide))
  have e (i : Ix) :
      pd i (flux g b h k i) x =
      pd i (fluxM (momentum 0 g h) k i) x + pd i (fluxZ b (gaugeC b h) k i) x :=
    pd_add ((m_cd hd hg hh hk hx i).differentiableAt one_ne_zero)
      ((z_cd hb hh hk hx i).differentiableAt one_ne_zero)
  simp only [gravLin_physical hx (det_ne_of_good hd hx), dotProduct_add,
    dotProduct_smul, smul_eq_mul, e, Finset.sum_add_distrib]
  rw [mul_add, add_add_add_comm, ← mul_add, m, z, eu, adj]

theorem green_id (hx : x ≠ 0) :
    k x ⬝ᵥ (gravLin g h x + gaugeZ b (gaugeC b h) x) -
    h x ⬝ᵥ (gravLin g k x + gaugeZ b (gaugeC b k) x) =
      rad x ^ 2 * ∑ i, pd i (flux g b k h i - flux g b h k i) x := by
  have hs : dotJ (momentum 0 g h x) (j1 k x) = dotJ (momentum 0 g k x) (j1 h x) :=
    fderiv_moms_symm (z := j1 g x) (det_ne_of_good hd hx) ..
  have e : adj g b h k x = adj g b k h x := by
    rw [adj, adj, hs, dot_mv, (b x).isSymm_A.eq, dotProduct_comm]
  have d (i) : pd i (flux g b k h i - flux g b h k i) x =
      pd i (flux g b k h i) x - pd i (flux g b h k i) x :=
    pd_sub (((cd hd hg hb hk hh i).contDiffAt hx).differentiableAt one_ne_zero)
      (((cd hd hg hb hh hk i).contDiffAt hx).differentiableAt one_ne_zero)
  simp only [d, Finset.sum_sub_distrib]
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, one_side hd hg hb hh hk hx,
    add_comm, one_side hd hg hb hk hh hx, e]

end Green

/-! ## Bianchi identities -/

namespace Bianchi

def einF (g : Tensor) (x : T) : G := ein 0 (j2 g x)
def linF (g h : Tensor) (x : T) : G := fderiv ℝ (ein 0) (j2 g x) (j2 h x)

theorem gravF (g : Tensor) : grav g = fun x => rad x ^ 2 • einF g x := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  exact grav_physical hx g

variable {x : T} {g h : Tensor}

theorem linF_eq (hd : Good g) (h : Tensor) :
    gravLin g h = fun x => rad x ^ 2 • linF g h x := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  exact gravLin_physical hx (det_ne_of_good hd hx) h

theorem base (hd : Good g) (hg : IsCd 3 g)
    (he : ∀ x, x ≠ 0 → dvg (j1 g x) (j1 (einF g) x) = 0) :
    divert g (grav g) = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have c : ContDiffAt ℝ 1 (einF g) x :=
    ein_cd contDiffAt_const (j2_cd (hg.contDiffAt hx) le_rfl) (det_ne_of_good hd hx)
  rw [gravF, divert_physical hx _ (c.differentiableAt one_ne_zero), he _ hx,
    smul_zero, Pi.zero_apply]

theorem lin (hd : Good g) (hg : IsCd 3 g) (hh : IsCd 3 h)
    (he : ∀ x, x ≠ 0 → dvg (j1 g x) (j1 (linF g h) x) +
      fderiv ℝ chr (j1 g x) (j1 h x) *ᵥ einF g x = 0) :
    divert g (gravLin g h) + divertLin g h (grav g) = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have c : ContDiffAt ℝ 1 (linF g h) x :=
    (ein_fderiv_cd (j2_cd (hg.contDiffAt hx) le_rfl) (det_ne_of_good hd hx)).clm_apply
      (j2_cd (hh.contDiffAt hx) le_rfl)
  rw [Pi.add_apply, gravF, linF_eq hd, divert_physical hx _ (c.differentiableAt one_ne_zero),
    divertLin_physical hx (det_ne_of_good hd hx), ← smul_add, he _ hx, smul_zero,
    Pi.zero_apply]

end Bianchi

/-! ## Conclusion -/

theorem combine (g v : Jet2 G) (hd : (mat g.1.1).det ≠ 0)
    (η : T) (b : Jet2 Block) :
    fderiv ℝ (ein 0) g v +
      (-(∑ i, ∑ j, fixA b.1.1 i j *ᵥ v.2 i j) -
      (∑ i, fixB b.1 i *ᵥ v.1.2 i) - fixC η b *ᵥ v.1.1) =
    -(∑ i, ∑ j, linA g.1.1 b.1.1 i j *ᵥ v.2 i j) -
      (∑ i, linB g.1 b.1 i *ᵥ v.1.2 i) - linC η g b *ᵥ v.1.1 := by
  rw [Ein.expand hd]
  simp only [prin, linA, linB, linC, Pi.add_apply, add_mulVec, Finset.sum_add_distrib]
  abel

public theorem makeAPI [GeometryAPI] : API where
  ein_expand := Ein.expand
  lin_expand {x} hx {g h b} hd hb hh := by
    rw [gravLin, puncture_eq _ hx, Fix.expand_norm hx hb hh]
    exact combine (rj2 g x) (rj2 h x) hd (dir x) (rj2 b x)
  lin_expand_physical {x g h b} hd hb hh := by
    rw [Fix.expand_phys hb hh]
    exact combine (j2 g x) (j2 h x) hd 0 (j2 b x)
  linB_sym_physical hd hg hb i :=
    Ein.sym (v := fun j => Pi.single j 1) hd (fun _ => Delta.mk' _ hg)
      (fun _ => Delta.mk' _ hb) i
  linB_sym hd hg hb i := by
    refine (Ein.sym hd (fun j => Delta.rcoord j hg) (fun j => Delta.rcoord j hb) i).trans ?_
    simp only [Delta.vel, map_smul]
    rfl
  einB_sym hd j := Ein.sym_jet hd j
  einB_scale := Ein.b_scale
  einC_scale := Ein.C_scale
  linB_scale r {g} hd b := by
    rw [linB, Ein.b_scale _ hd, Fix.fixB_scale, linB, smul_add]
  linC_scale r {g} hd η b := by
    rw [linC, Ein.C_scale _ hd, Fix.fixC_scale, linC, smul_add]
  bianchi hd hg := Bianchi.base hd hg fun _ hx =>
    dvg_ein (hg.contDiffAt hx) (det_ne_of_good hd hx) 0
  bianchi_lin hd hg hh := Bianchi.lin hd hg hh fun _ hx =>
    dvg_fderiv_ein (hg.contDiffAt hx) (hh.contDiffAt hx) (det_ne_of_good hd hx) 0
  green {g h k b} hd hg hb hh hk := by
    refine ⟨fun i => Green.flux g b k h i - Green.flux g b h k i, fun i =>
      (Green.cd hd hg hb hk hh i).sub (Green.cd hd hg hb hh hk i), ?_, ?_⟩
    · rintro x (hx|hx) i <;> dsimp only
      · rw [Pi.sub_apply, Green.zero_right _ _ _ _ _ hx.self_of_nhds,
          Green.zero_left _ _ _ _ _ hx, sub_self]
      · rw [Pi.sub_apply, Green.zero_left _ _ _ _ _ hx,
          Green.zero_right _ _ _ _ _ hx.self_of_nhds, sub_self]
    · exact fun _ hx => Green.green_id hd hg hb hh hk hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gravity.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
