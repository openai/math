module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GaugeState
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The wall condition in the Dirac PEC system

Boundary algebra (ADf1) and decoder contract.

* The wall conditions are affine projections, with linear part
  `traceL`.
* Parity on the Dirac block is equivalently expressed, modulo
  the auxiliary, by vanishing of **tangential** curvature after
  action on the tractor normal.
* `Problem.tangTr_lower`, `Problem.tangTr_resid`: the wall
  conditions *also* prescribe transport fields at the wall. These
  theorems express consistency of the transport equations with
  this prescription (on arbitrary fields).
* `WallDecode`: agreement with full CEFE (in particular wall);
  parity via tangential curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace ADS.Sweep
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open CEFE _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
variable {d : Drum} {p : V 4} {x : V 3} {α : ℝ} {P : Problem}

open Drum

/-! ## Linear projection -/

def tangTrL (d : Drum) (x : V 3) : Tr →L[ℝ] Tr :=
  (IsLinearMap.mk' (tangTr d x) (by poly_fam [Drum.normal])).toContinuousLinearMap

lemma tangTrL_apply (d : Drum) (x : V 3) (u : Tr) :
    tangTrL d x u = tangTr d x u := rfl

lemma tangTr_idem (hx : x ∈ d.rim) (u : Tr) :
    tangTr d x (tangTr d x u) = tangTr d x u := by
  vring_mod [normal_dot_self hx]

lemma cd_tangTrL (d : Drum) (k : ℕ∞ω) : ContDiff ℝ k (tangTrL d) := by
  rw [contDiff_clm_apply_iff]
  intro u
  simp_rw [tangTrL_apply]
  poly_fam [Drum.normal]
  exact d.contDiff_normal.contDiffAt

/-- Linear part of trace; argument n is internal normal. -/
def traceL (d : Drum) (x n : V 3) : State →L[ℝ] State :=
  (tangTrL d x).prodMap (Symbol.oddL n)

lemma traceL_apply (d : Drum) (x n : V 3) (u : State) :
    traceL d x n u = (tangTr d x u.tr, oddSpin n u.spin) := rfl

lemma traceL_idem (hx : x ∈ d.rim) {n : V 3} (hn : dot n n = 1) (u : State) :
    traceL d x n (traceL d x n u) = traceL d x n u :=
  Prod.ext (tangTr_idem hx u.tr) (DFunLike.congr_fun (Symbol.odd_idem hn) u.spin)

lemma traceL_gap (hx : x ∈ d.rim) {z : Shadow} (hn : Adapted z.I) (u : State) :
    traceL d x z.normal (traceGap d x z u) = traceGap d x z u :=
  Prod.ext (tangTr_idem hx _) (DFunLike.congr_fun (Symbol.odd_idem hn.unit) u.spin)

lemma cd_traceL (d : Drum) (k : ℕ∞ω) : ContDiff ℝ k (Function.uncurry (traceL d)) := by
  rw [contDiff_clm_apply_iff]
  intro u
  have h : ContDiff ℝ k (fun s : V 3 × V 3 => oddSpin s.2 u.spin) := by poly_fam
  exact (((cd_tangTrL d k).comp contDiff_fst).clm_apply (contDiff_const (c := u.tr))).prodMk h

lemma traceGap_sub (d : Drum) (x : V 3) (z : Shadow) (u v : State) :
    traceGap d x z u - traceGap d x z v = traceL d x z.normal (u - v) :=
  Prod.ext
    (show tangTrL _ _ _ - tangTrL _ _ _ = tangTrL _ _ (u.tr - v.tr) from by
      rw [← map_sub, sub_sub_sub_cancel_right])
    (map_sub (Symbol.oddL z.normal) _ _).symm

lemma traceGap_add (d : Drum) (x : V 3) (z : Shadow) (u v : State) :
    traceGap d x z (u+v) = traceGap d x z u + traceL d x z.normal v := by
  rw [← sub_eq_iff_eq_add', traceGap_sub, add_sub_cancel_left]

lemma traceGap_correct (hx : x ∈ d.rim) {z : Shadow} (hn : Adapted z.I) (u : State) :
    traceGap d x z (u - traceGap d x z u) = 0 := by
  rw [sub_eq_add_neg, traceGap_add, map_neg, traceL_gap hx hn, add_neg_cancel]

lemma traceGap_tr (s : State) (z : Shadow) (a : TAlg) :
    (traceGap d (sp p) z s).tr =
      (s.I - z.I, tail (pull₁ (d.tang p) (s.A a) - pull₁ (d.tang p) z.A)) := by
  vring

lemma traceGap_tr_iff {z : Shadow} {a : TAlg} (ht : z.A 0 = a) {s : State} :
    (traceGap d (sp p) z s).tr = 0 ↔
      s.I = z.I ∧ pull₁ (d.tang p) (s.A a) = pull₁ (d.tang p) z.A := by
  rw [traceGap_tr _ _ a]
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp (congrArg Prod.fst h), sub_eq_zero.mp (funext fun i => ?_)⟩
    cases i using Fin.cases
    · subst a
      vring
    · rename_i i
      exact congrFun (congrArg Prod.snd h) i
  · rintro ⟨he, hA⟩
    rw [he, hA, sub_self, sub_self]; rfl

lemma traceGap_iff {z : Shadow} {a : TAlg} (ht : z.A 0 = a) {s : State} :
    traceGap d (sp p) z s = 0 ↔
      s.I = z.I ∧ pull₁ (d.tang p) (s.A a) = pull₁ (d.tang p) z.A ∧
      oddSpin z.normal s.spin = 0 := by
  rw [← and_assoc, ← traceGap_tr_iff ht]
  exact Prod.ext_iff

/-! ## Restricted derivatives -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}

lemma pull₁_slowParts (hp : p ∈ d.wall) (hα : d.Allows α)
    (hf : DifferentiableAt ℝ f p) :
    pull₁ (d.tang p) (slowParts α f p) = slowParts α (f ∘ d.retract) p := by
  funext i
  have e : pd i d.retract p = fun j => d.tang p j i := by
    rw [pd, fderiv_retract_eq_tang hp, Matrix.mulVec_single_one]; rfl
  simp only [pull₁, push, Matrix.transpose_apply, slowParts, parts]
  rw [sum4_eq, pd_comp (by rwa [retract_eq hp]) (differentiableAt_retract hp), e,
    retract_eq hp, fderiv_apply_eq_sum_pd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [smul_smul, smul_smul, mul_comm _ (slow α j), slow_tang hα]

lemma pull₁_slowParts_congr (hp : p ∈ d.wall) (hα : d.Allows α)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : f =ᶠ[𝓝[d.wall] p] g) :
    pull₁ (d.tang p) (slowParts α f p) = pull₁ (d.tang p) (slowParts α g p) := by
  rw [pull₁_slowParts hp hα hf, pull₁_slowParts hp hα hg]
  funext i
  simp only [slowParts, parts, (he.comp_tendsto (tendsto_retract hp)).pd_eq]

end

/-! ## Parity probe

A curvature test for parity using *only tangential pairs* (including
time). In the orthonormal frame, let N=(0,n) be the unit normal. For
the spatial Lorentz-algebra triple v:

* testing the spatial-spatial curvature on tangents tests n·v
* testing time-space there tests dual(v) transverse to n
* a Lorentz matrix M that changes sign under the reflection can
  be recovered from M N, as skew(M N,N); in general this recovers
  the odd part. By duality one can recover also the even part, from
  dual(M) N.

In particular we can recover exactly the curvature part of the Dirac
BC from the action on N. `read` implements this.
-/

namespace TwoForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pull₂L (m : Mat 4 4) : Two E →ₗ[ℝ] Two E :=
  IsLinearMap.mk' (pull₂ m) (by poly_fam)

lemma pull₂_zero (m : Mat 4 4) : pull₂ m (0 : Two E) = 0 := map_zero (pull₂L m)
lemma pull₂_add (m : Mat 4 4) (r s : Two E) :
    pull₂ m (r+s) = pull₂ m r + pull₂ m s := map_add (pull₂L m) ..
lemma pull₂_smul (m : Mat 4 4) (c : ℝ) (r : Two E) :
    pull₂ m (c • r) = c • pull₂ m r := map_smul (pull₂L m) ..

def pull₁L (m : Mat 4 4) : Frm E →ₗ[ℝ] Frm E :=
  IsLinearMap.mk' (pull₁ m) (by poly_fam)

def pull₃L (m : Mat 4 4) : Tri E →ₗ[ℝ] Tri E :=
  IsLinearMap.mk' (pull₃ m) (by poly_fam)

end TwoForm

open TwoForm

namespace Parity

/-- Euclidean tangent projection (unit normal). -/
def plane (ν : V 4) : Mat 4 4 :=
  1 - Matrix.vecMulVec ν ν

/-- Internal normal vector. -/
def normal4 (n : V 3) : V 4 := join 0 n

def test (N : V 4) (r : Two LorAlg) : Two (V 4) :=
  map₂ (fun M => M.act N) r

def sample (n : V 3) (s : Spin) : Two (V 4) :=
  let N := normal4 n
  pull₂ (plane N) (test N (diagonal (tail s)))

def read (n : V 3) (t : Two (V 4)) : Spin :=
  let N := normal4 n
  join 0 fun i => skew (t.2 i) N - (skew (t.1 i) N).dual

variable {n : V 3} {s : Spin}

lemma read_sample (hn : dot n n = 1) (hψ : s 0 = 0) :
    read n (sample n s) = oddSpin n s := by
  vring_mod [hn, hψ]

lemma sample_odd (hn : dot n n = 1) (s : Spin) :
    sample n (oddSpin n s) = sample n s := by
  vring_mod [hn]

lemma test_pull (m : Mat 4 4) (N : V 4) (r : Two LorAlg) :
    test N (pull₂ m r) = pull₂ m (test N r) := by
  let f : LorAlg →ₗ[ℝ] V 4 := IsLinearMap.mk' (fun a : LorAlg => a.act N) (by poly_fam)
  exact (pull₂_map₂_linear f r m).symm

/-- Curvature-insertion restricted to tangents. -/
def wallTest (ν : V 4) (I : Tcr) (r : Two LorAlg) : Two TAlg :=
  pull₂ (plane ν) (map₂ (insertJ I) r)

lemma wallTest_eq (ν : V 4) (I : Tcr) (r : Two LorAlg) :
    wallTest ν I r = map₂ (insertJ I) (pull₂ (plane ν) r) :=
  pull₂_map₂_linear (IsLinearMap.mk' (insertJ I) (by poly_fam)) ..

lemma wallTest_zero_iff (ν : V 4) {I : Tcr} (h : I.Ω = 0) (r : Two LorAlg) :
    wallTest ν I r = 0 ↔ test I.n (pull₂ (plane ν) r) = 0 := by
  rw [wallTest_eq]
  have ext (w : Two TAlg) : w = 0 ↔ (∀ i, w.1 i = 0) ∧ (∀ i, w.2 i = 0) :=
    Prod.ext_iff.trans (and_congr funext_iff funext_iff)
  have e (a) : insertJ I a = 0 ↔ a.act I.n = 0 := by
    rw [insertJ, h, zero_smul]
    constructor
    · exact fun he => neg_eq_zero.mp (congrArg TAlg.p he)
    · intro he; rw [he, neg_zero]; rfl
  rw [ext]
  simp only [CEFE.map₂, e]
  symm
  exact Prod.ext_iff.trans (and_congr funext_iff funext_iff)

lemma plane_mulVec (ν v : V 4) :
    plane ν *ᵥ v = v - (ν ⬝ᵥ v) • ν := by
  rw [plane, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

variable {m : Mat 4 4} {ν : V 4}

lemma plane_mul_of (h : ∀ v, ν ⬝ᵥ m *ᵥ v = 0) : plane ν * m = m := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, plane_mulVec, h, zero_smul, sub_zero]

lemma normal4_unit (hn : dot n n = 1) : normal4 n ⬝ᵥ normal4 n = 1 := by
  rw [dotProduct, Fin.sum_univ_four, ← hn]
  vring

lemma normal4_tx (n : V 3) : normal4 n = tx 0 n := by
  funext i; fin_cases i <;> rfl

lemma plane_lift (h : Symbol.Aligned m ν n) :
    plane ν * (m⁻¹ * plane (normal4 n)) = m⁻¹ * plane (normal4 n) := by
  apply plane_mul_of
  obtain ⟨c, hc⟩ := h.exists
  change m⁻¹ᵀ *ᵥ ν = c • normal4 n at hc
  intro v
  rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_dot, hc, smul_dotProduct, plane_mulVec,
    dotProduct_sub, dotProduct_smul, normal4_unit h.unit, smul_eq_mul, smul_eq_mul,
    mul_one, sub_self, mul_zero]

lemma read_wall {I : Tcr} (hI : I.n = normal4 n)
    (hm : m.det ≠ 0) (ha : Symbol.Aligned m ν n) (hψ : s 0 = 0) :
    read n (pull₂ (m⁻¹ * plane (normal4 n)) <|
      map₂ (fun a : TAlg => -a.p) (wallTest ν I (curvature m s))) = oddSpin n s := by
  have e (r : Two LorAlg) :
      map₂ (fun a : TAlg => -a.p) (map₂ (insertJ I) r) = test I.n r :=
    Prod.ext (funext fun _ => neg_neg _) (funext fun _ => neg_neg _)
  rw [wallTest_eq, e, curvature, ← test_pull, ← pull₂_mul, ← pull₂_mul,
    plane_lift ha, ← mul_assoc, mat_mul_inv hm, one_mul, hI, test_pull]
  exact read_sample ha.unit hψ

lemma normal4_tail {I : Tcr} (h : Adapted I) : normal4 (tail I.n) = I.n := by
  funext i; fin_cases i
  · exact h.time.symm
  all_goals rfl

lemma wallTest_zero {I : Tcr} (hI : Adapted I)
    (hm : plane I.n * (m * plane ν) = m * plane ν)
    (hs : oddSpin (tail I.n) s = 0) :
    wallTest ν I (curvature m s) = 0 := by
  have hz := sample_odd hI.unit s
  have h0 : sample (tail I.n) 0 = 0 := by
    rw [sample, show test _ (diagonal (tail (0 : Spin))) = 0 by vring, pull₂_zero]
  rw [hs, h0, sample, normal4_tail hI] at hz
  rw [wallTest_zero_iff _ hI.Ω, curvature, ← pull₂_mul, test_pull, ← hm, pull₂_mul,
    ← hz, pull₂_zero]

lemma wallTest_smul (ν : V 4) (I : Tcr) (c : ℝ) (r : Two LorAlg) :
    wallTest ν I (c • r) = c • wallTest ν I r := by
  rw [wallTest, wallTest, ← pull₂_smul]
  congr 1; vring

poly_compile [plane, normal4, test, sample, read, wallTest]

end Parity

open Parity

lemma odd_of_tang_insert_zero {I : Tcr} {m : Mat 4 4} {ν : V 4} {s : Spin}
    (hI : Adapted I) (hm : m.det ≠ 0)
    (ha : Symbol.Aligned m ν (tail I.n)) (hψ : s 0 = 0)
    (hz : wallTest ν I (curvature m s) = 0) :
    oddSpin (tail I.n) s = 0 := by
  rw [← read_wall (normal4_tail hI).symm hm ha hψ, hz,
    show map₂ (fun a : TAlg => -a.p) 0 = 0 by vring, pull₂_zero]
  vring

/-! ## Solder and alignment -/

lemma aligned_of_tangent {ν : V 4} {n : V 3} {m : Mat 4 4}
    (hn : dot n n = 1) (hm : m.det ≠ 0)
    (ht : ∀ v, normal4 n ⬝ᵥ (m * plane ν) *ᵥ v = 0) :
    Symbol.Aligned m ν n := by
  let N := normal4 n
  let c := N ⬝ᵥ m *ᵥ ν
  have h (v : V 4) : N ⬝ᵥ v = c * ((Symbol.frame m ν) ⬝ᵥ v) := by
    have e := ht (m⁻¹ *ᵥ v)
    rw [← Matrix.mulVec_mulVec, plane_mulVec, Matrix.mulVec_sub, mulVec_inv_mulVec₀ hm,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_eq_zero, mul_comm] at e
    rw [Symbol.frame_apply, transpose_mulVec_dot]
    exact e
  have hc : c ≠ 0 := by
    intro hc
    have e := h N
    rw [normal4_unit hn, hc, zero_mul] at e
    exact one_ne_zero e
  refine ⟨hn, c⁻¹, ?_⟩
  rw [← normal4_tx n]
  funext i
  have e := h (Pi.single i 1)
  rw [dotProduct_single_one, dotProduct_single_one] at e
  change _ = c⁻¹ * N i
  rw [e, inv_mul_cancel_left₀ hc]

/-- The shadow law implies that the solder sends tangents to
internal tangents. -/
lemma Law.solder_tangent {z : V 4 → Shadow} (hp : p ∈ d.wall) (hα : d.Allows α)
    (hz : DifferentiableAt ℝ z p)
    (h : ∀ᶠ q in 𝓝[d.wall] p, Law d α z q)
    {A : Frm TAlg} (hA : pull₁ (d.tang p) A = pull₁ (d.tang p) (z p).A)
    (v : V 4) :
    (z p).I.n ⬝ᵥ (legsMat (legs A) * d.tang p) *ᵥ v = 0 := by
  have law := h.self_of_nhdsWithin hp
  let T := d.tang p
  let I := fun q => (z q).I
  have hzI : DifferentiableAt ℝ I p := hz.fst
  have hΩ (i : Fin 4) : (pull₁ T (slowParts α I p) i).Ω = 0 := by
    rw [pull₁_slowParts hp hα hzI]
    have h0 : (fun q => (I (d.retract q)).Ω) =ᶠ[𝓝 p] 0 :=
      ((tendsto_retract hp).eventually h).mono fun _ h => h.adap.Ω
    have hr := (show DifferentiableAt ℝ I (d.retract p) by rwa [retract_eq hp]).comp p
      (differentiableAt_retract hp)
    change slow α i * (pd i (I ∘ d.retract) p).1 = 0
    refine mul_eq_zero_of_right _ ((pd_fst hr).symm.trans (h0.pd_eq.trans ?_))
    simp [pd]
  have hN (i : Fin 4) : (z p).I.n ⬝ᵥ (pull₁ T A i).e = 0 := by
    have aux (i : Fin 4) (M : Mat 4 4) (B : Frm TAlg) (r : Frm Tcr)
        {J : Tcr} (hJ : Adapted J) :
        (pull₁ M (par J B r) i).Ω = (pull₁ M r i).Ω - J.n ⬝ᵥ (pull₁ M B i).e := by
      rw [dotProduct, Fin.sum_univ_four]; vring_mod [hJ.Ω, hJ.time]
    have haux := aux i T (z p).A (slowParts α I p) law.adap
    rw [law.par_eq, hΩ, ← hA, zero_sub] at haux
    exact neg_eq_zero.mp haux.symm
  rw [← legsMat_pull, ← transpose_mulVec_dot]
  have e : (legsMat (pull₁ (d.tang p) (legs A)))ᵀ *ᵥ (z p).I.n = 0 := by
    funext i
    exact (dotProduct_comm ..).trans (hN i)
  rw [e, zero_dotProduct]

namespace Problem

variable {s : State}

lemma tangent (hp : p ∈ d.wall) (h : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    {A : Frm TAlg} (hA : pull₁ (d.tang p) A = pull₁ (d.tang p) (P.shadow p).A)
    (v : V 4) :
    (P.shadow p).I.n ⬝ᵥ (legsMat (legs A) * d.tang p) *ᵥ v = 0 := by
  have hv := h.self_of_nhdsWithin hp
  exact Law.solder_tangent hp hv.allows ((hv.cd_shadow hp).differentiableAt one_ne_zero)
    ((h.and self_mem_nhdsWithin).mono fun _ h => (h.1.wallLaw h.2).law) hA v

lemma aligned (hp : p ∈ d.wall) (h : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hg : (traceGap d (sp p) (P.shadow p) s).tr = 0)
    (hm : (s.cof (P.a p)).det ≠ 0) :
    Symbol.Aligned (s.cof (P.a p)) (d.conormal p) (P.shadow p).normal := by
  have hl := (h.self_of_nhdsWithin hp).wallLaw hp
  refine aligned_of_tangent hl.law.adap.unit hm ?_
  rw [Shadow.normal, normal4_tail hl.law.adap]
  exact tangent hp h ((traceGap_tr_iff hl.time).mp hg).2

lemma wall_insert (hp : p ∈ d.wall) (h : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hg : traceGap d (sp p) (P.shadow p) s = 0) :
    pull₂ (d.tang p) (map₂ (insertJ s.I) (s.r P.c (P.a p))) = 0 := by
  have hl := (h.self_of_nhdsWithin hp).wallLaw hp
  obtain ⟨hI, hA, hs⟩ := (traceGap_iff hl.time).mp hg
  change wallTest (d.conormal p) s.I (P.c • curvature (s.cof (P.a p)) s.spin) = 0
  rw [wallTest_smul, hI, State.cof,
    wallTest_zero hl.law.adap (plane_mul_of (tangent hp h hA)) hs, smul_zero]

/-! ## Transport along wall -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma tang_time (d : Drum) (p : V 4) (i : Fin 4) :
    d.tang p i 0 = if i = 0 then 1 else 0 := by
  simp [tang_apply, Matrix.one_apply]

lemma pull₁_tang_zero (d : Drum) (p : V 4) (a : Frm E) :
    pull₁ (d.tang p) a 0 = a 0 := by
  simp [pull₁, push, sum4_eq, tang_time]

lemma pull₂_tang_zero (d : Drum) (p : V 4) (r : Two E) :
    (pull₂ (d.tang p) r).get 0 = pull₁ (d.tang p) (r.get 0) := by
  funext i
  rw [pull₂_get]
  simp [pull₁, push, sum4_eq, tang_time]

omit [Module ℝ E] in
lemma tail_get_zero (r : Two E) : tail (r.get 0) = r.1 := by
  funext i; fin_cases i <;> rfl

lemma mixed_zero (r : Two E) (h : pull₂ (d.tang p) r = 0) :
    pull₁ (d.tang p) (r.get 0) = 0 := by
  rw [← pull₂_tang_zero, h]
  funext i; fin_cases i <;> rfl

end

private lemma tangTr_eq_zero (b : Tr) (u : Frm TAlg) (hb : b.1 = 0)
    (hu : pull₁ (d.tang p) u = 0) (h : b.2 = tail u) :
    tangTr d (sp p) b = 0 := by
  obtain ⟨_, _⟩ := b
  dsimp only at hb h; subst_vars
  suffices tangTr d (sp p) (0, tail u) = (0, tail (pull₁ (d.tang p) u)) from
    this.trans (by rw [hu]; rfl)
  vring

private lemma curv_zero_slot (A : Frm TAlg) (da : Frm (Frm TAlg)) :
    (curv A (d₁ da)).get 0 = da 0 - (fun i => da i 0) + (fun i => (A 0).br (A i)) := by
  funext i
  cases i using Fin.cases
  · vring
  · rename_i i; fin_cases i <;> rfl

private lemma pull₁_br (M : Mat 4 4) (a : TAlg) (B : Frm TAlg) :
    pull₁ M (fun i => a.br (B i)) = (fun i => a.br (pull₁ M B i)) := by
  let f : TAlg →ₗ[ℝ] TAlg := IsLinearMap.mk' a.br (by poly_fam)
  funext i
  change pull₁ M (fun j => f (B j)) i = f (pull₁ M B i)
  simp only [pull₁, push, sum4_eq, map_sum, map_smul]

lemma slowParts_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : V 4 → E) (p : V 4) : slowParts α f p 0 = pd 0 f p :=
  one_smul ℝ _

/-- At a wall value satisfying BC, the restricted transport RHS is
determined: exactly the transport derivative of the shadow. Here
with no forcing; a valid forcing adds nothing there. -/
lemma tangTr_lower (hp : p ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hg : traceGap d (sp p) (P.shadow p) s = 0) :
    tangTr d (sp p) ((pd 0 P.shadow p).tr +
      lowerTr P.c (P.a p) (slowParts P.α P.a p) s) = 0 := by
  have hv := h.self_of_nhdsWithin hp
  have hz := (hv.cd_shadow hp).differentiableAt one_ne_zero
  have hl := hv.wallLaw hp
  obtain ⟨hI, hA, -⟩ := (traceGap_iff hl.time).mp hg
  let da := slowParts P.α P.a p
  let B := fun q => (P.shadow q).A
  let dB := slowParts P.α B p
  let A := s.A (P.a p)
  let J := map₂ (insertJ s.I) (s.r P.c (P.a p))
  let b := fun i => (P.a p).br (A i)
  apply tangTr_eq_zero _ (dB 0 - da + b - J.get 0)
  · have he := congrFun hl.law.par_eq 0
    rw [pull₁_tang_zero, par, Pi.add_apply, tAct, hl.time, ← hI, slowParts_zero] at he
    have ei : pd 0 (fun q => (P.shadow q).I) p = (pd 0 P.shadow p).I := pd_fst hz
    rw [ei] at he
    exact he
  · let π : Frm TAlg →ₗ[ℝ] Frm TAlg := pull₁L (d.tang p)
    have hJ : π (J.get 0) = 0 := mixed_zero J (wall_insert hp h hg)
    have hdB : DifferentiableAt ℝ B p := hz.snd
    have hda : π (fun i => dB i 0) = π da := by
      have e : (fun i => dB i 0) = slowParts P.α (fun q => B q 0) p := by
        funext i
        simp only [dB, slowParts, parts, pd_apply hdB, Pi.smul_apply]
      rw [e]
      exact pull₁_slowParts_congr hp hv.allows (differentiableAt_pi.mp hdB 0)
        (hv.cd_a.differentiableAt (by decide))
        ((h.and self_mem_nhdsWithin).mono fun _ h => (h.1.wallLaw h.2).time)
    have hbr : π b = π (fun i => (B p 0).br (B p i)) := by
      rw [show B p 0 = P.a p from hl.time]
      change pull₁ (d.tang p) (fun i => (P.a p).br (A i)) =
        pull₁ (d.tang p) (fun i => (P.a p).br (B p i))
      rw [pull₁_br, pull₁_br, show pull₁ _ A = pull₁ _ (B p) from hA]
    change π _ = 0
    rw [map_sub, hJ, sub_zero, map_add, map_sub, hbr, ← hda, ← map_sub, ← map_add,
      ← curv_zero_slot]
    exact mixed_zero _ hl.law.flat
  · have e : dB 0 = (pd 0 P.shadow p).A :=
      (slowParts_zero _ B _).trans (pd_snd hz)
    rw [e]
    funext i
    change (pd 0 P.shadow p).A i.succ +
      (-(da i.succ) + (P.a p).br (s.tr.2 i) - J.1 i)
      = (pd 0 P.shadow p).A i.succ - da i.succ + (P.a p).br (A i.succ) -
        J.get 0 i.succ
    rw [show A i.succ = s.tr.2 i from by fin_cases i <;> rfl,
      show J.get 0 i.succ = J.1 i by fin_cases i <;> rfl]
    abel

lemma tangTr_force (hp : p ∈ d.wall) (hv : P.Valid d p)
    (hg : traceGap d (sp p) (P.shadow p) s = 0) :
    tangTr d (sp p) (P.force (p, s.I.Ω)).tr = 0 := by
  have hl := hv.wallLaw hp
  rw [((traceGap_iff hl.time).mp hg).1, hl.law.adap.Ω]
  exact hl.tang_zero

lemma resid_tr (P : Problem) (w : V 4 → State) (p : V 4) :
    (P.resid w p).tr = (pd 0 w p).tr +
      lowerTr P.c (P.a p) (slowParts P.α P.a p) (w p) - (P.source w p).tr := by
  rw [← slowParts_zero P.α w p]; rfl

lemma resid_I (P : Problem) (w : V 4 → State) (p : V 4) :
    (P.resid w p).I = (pd 0 w p).I + (P.a p).act (w p).I - (P.source w p).I :=
  congrArg Prod.fst (P.resid_tr w p)

/-- Transport residual has zero tangential part when BC holds. -/
lemma tangTr_resid {w : V 4 → State}
    (hp : p ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
    (hw : DifferentiableAt ℝ w p)
    (hg : ∀ᶠ q in 𝓝[d.wall] p, P.gap d w q = 0) :
    tangTr d (sp p) (P.resid w p).tr = 0 := by
  have hv := h.self_of_nhdsWithin hp
  have hg' := hg.self_of_nhdsWithin hp
  have hz := (hv.cd_shadow hp).differentiableAt one_ne_zero
  have e : tangTrL d (sp p) (pd 0 w p).tr = tangTrL d (sp p) (pd 0 P.shadow p).tr := by
    obtain ⟨t, x, rfl⟩ : ∃ t x, tx t x = p := ⟨_, _, tx_sp p⟩
    rw [sp_tx]
    let π := tangTrL d x
    let L := π.comp Symbol.projTr
    let T : Shadow →L[ℝ] Tr :=
      (IsLinearMap.mk' Shadow.tr (by poly_fam)).toContinuousLinearMap
    let R := π.comp T
    have ht : Tendsto (fun r => tx r x) (𝓝 t) (𝓝[d.wall] (tx t x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tx continuousAt_const,
        .of_forall fun r => ?_⟩
      change sp _ ∈ d.rim at hp ⊢
      rwa [sp_tx] at hp ⊢
    have he : (fun r => R (P.shadow (tx r x))) =ᶠ[𝓝 t] (fun r => L (w (tx r x))) := by
      filter_upwards [ht.eventually hg] with r hr
      unfold gap at hr
      rw [sp_tx] at hr
      symm
      change π _ = π _
      rw [← sub_eq_zero, ← map_sub]
      exact congrArg State.tr hr
    have hL := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tx_left hw)
    have hR := R.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tx_left hz)
    exact (hL.congr_of_eventuallyEq he).unique hR
  have hf : tangTrL d (sp p) (P.source w p).tr = 0 := tangTr_force hp hv hg'
  rw [resid_tr, ← tangTrL_apply, map_sub, hf, sub_zero, map_add, e, ← map_add]
  exact tangTr_lower hp h hg'

end Problem

/-! ## Decoder contract -/

class WallDecode : Prop where
  /-- A pointwise criterion for the wall condition of the encoding:
  agreement of tractor and tangential connection along the wall,
  vanishing F and H. -/
  gap_decode {d : Drum} {P : Problem} {u : V 4 → Raw} {p : V 4}
      (hp : p ∈ d.wall) (hα : P.α = 1)
      (hv : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
      (hu : DifferentiableAt ℝ u p) (ht : TimeFrame (u p).cof)
      (h : ∀ᶠ q in 𝓝[d.wall] p,
        (u q).I = (P.shadow q).I ∧
        pull₁ (d.tang q) (u q).A = pull₁ (d.tang q) (P.shadow q).A)
      (hf : (unsplitAt u p 0).F = 0)
      (hh : (unsplitAt u p 0).H = 0) :
    P.gap d (fun q => stateOf (u q).spatial) p = 0
  /-- Formal version. -/
  gap_decode_formal {d : Drum} {P : Problem} {u : V 4 → Raw} {p : V 4}
      (hp : p ∈ d.wall) (hα : P.α = 1)
      (hv : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q)
      (hz : ContDiffAt ℝ ∞ P.shadow p)
      (hu : ContDiffAt ℝ ∞ u p) (ht : TimeFrame (u p).cof)
      (hi : FlatAt ((fun q => (u q).I - (P.shadow q).I) ∘ d.retract) p)
      (ha : FlatAt ((fun q =>
        pull₁ (d.tang q) (u q).A - pull₁ (d.tang q) (P.shadow q).A) ∘ d.retract) p)
      (he : FlatAt ((fun q => unsplitAt u q 0) ∘ d.retract) p) :
    FlatAt (P.gap d (fun q => stateOf (u q).spatial) ∘ d.retract) p
  /-- In the proper gauge an exact CEFE solution gives a PEC solution. -/
  sol_decode {d : Drum} {P : Problem} {u : V 4 → Raw} {p : V 4} {κ : ℝ}
      (hp : p ∈ d.tube) (hα : P.α = 1) (hc : P.c = 1)
      (hv : ∀ᶠ q in 𝓝[d.tube] p, P.Valid d q)
      (hu : ContDiffAt ℝ 2 u p) (ht : Thread (u p).cof 0)
      (he : ∀ᶠ q in 𝓝[d.tube] p, Exact u κ q 0)
      (ha : ∀ᶠ q in 𝓝[d.tube] p, (u q).A 0 = P.a q)
      (hz : p ∈ d.wall → ∀ᶠ q in 𝓝[d.wall] p,
        (u q).I = (P.shadow q).I ∧
        pull₁ (d.tang q) (u q).A = pull₁ (d.tang q) (P.shadow q).A)
      (hf : P.force (p, (u p).I.Ω) = 0) :
    let w := fun q => stateOf (u q).spatial
    P.Sol d w p ∧ P.raw w p = u p ∧ P.Full w κ p

export WallDecode (gap_decode gap_decode_formal sol_decode)

end ADS.Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
