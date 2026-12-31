module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut.CartanInitialFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
## Recovery of the physical spin and curvature

In seated gauge (physical scale, zero normal tractor slot, canonical legs),
read the slice connection from Cauchy data and low residuals. For the rotation
part we use Koszul with torsion; keeping the explicit error terms here will
give a factorization estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

open SmoothBranching.Extensions
open scoped PolyFamily VRing

attribute [local irreducible] RawSp.gram

variable {h : Mat 3 3} {d : Data} {u : V 3 → RawSp} {x : V 3} {κ : ℝ} {k : ℕ∞ω}

lemma unit_det (hp : h.PosDef) : IsUnit h.det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit

/-! ## Rotation / Christoffel slots -/

def spinCL : V 3 × Mat 3 3 →L[ℝ] LorAlg :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun z => spinSlots z.1 z.2) (by unfold spinSlots; poly_fam))

lemma spin_sub (b b' : V 3) (R R' : Mat 3 3) :
    spinSlots b R - spinSlots b' R' = spinSlots (b-b') (R-R') :=
  (map_sub spinCL (b,R) (b',R')).symm

lemma spin_zero : spinSlots 0 0 = 0 := spinCL.map_zero

def koszul (dh : Sp3 (Mat 3 3)) (i : Fin 3) : Mat 3 3 :=
  Matrix.of fun k j => 2⁻¹ * (dh i j k + dh j i k - dh k i j)

def koszulCL (i : Fin 3) : Sp3 (Mat 3 3) →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun dh => koszul dh i) (by
      constructor
      · intros; ext; simp [koszul]; ring
      · intros; ext; simp [koszul]; ring))

lemma christSlot_eq (h : Mat 3 3) (dh : Sp3 (Mat 3 3)) (i : Fin 3) :
    christSlot h dh i = h⁻¹ * koszul dh i := by
  ext k j
  simp only [christSlot, koszul, mul_apply, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma linear_admGamma (h : Mat 3 3) :
    IsLinearMap ℝ (fun z : Mat 3 3 × Sp3 (Mat 3 3) => admGamma h z.1 z.2) := by
  unfold admGamma
  simp only [christSlot_eq, show ∀ d i, koszul d i = koszulCL i d from fun _ _ => rfl,
    show ∀ b R, spinSlots b R = spinCL (b,R) from fun _ _ => rfl]
  constructor
  · intro a b
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Matrix.mul_add, add_sub_add_comm,
      Matrix.add_mul, show (a.1+b.1) i = a.1 i + b.1 i from rfl, mulVec_add, ← Prod.mk_add_mk]
  · intro t a
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, Matrix.mul_smul,
      ← smul_sub, Matrix.smul_mul, show (t • a.1) i = t • a.1 i from rfl, mulVec_smul, ← Prod.smul_mk]

lemma cd_admGamma (hp : h.PosDef) (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) :
    ContDiffAt ℝ k (fun z => admGamma z.1 z.2.1 z.2.2) (h,s,dh) := by
  have c : ContDiffAt ℝ k id (h,s,dh) := contDiffAt_id
  have C := (contDiffAt_cholesky hp).comp _ c.fst
  have D := ((contDiffAt_cholesky hp).fderiv_right le_rfl).comp _ c.fst
  have B := C.matrix_inv (isUnit_det_cholesky hp).ne_zero
  refine contDiffAt_pi.mpr fun i => ?_
  have ch := (c.fst.matrix_inv (unit_det hp).ne_zero).matrix_mul
    ((koszulCL i).contDiff.comp_contDiffAt _ c.snd.snd)
  simp only [admGamma, christSlot_eq]
  exact spinCL.contDiff.comp_contDiffAt _
    ((B.matrix_transpose.matrix_mulVec (contDiffAt_pi.mpr
      (contDiffAt_matrix.mp c.snd.fst i))).prodMk
    (((C.matrix_mul ch).sub (D.clm_apply (contDiffAt_pi.mp c.snd.snd i))).matrix_mul B))

lemma cd_admASlot (hp : h.PosDef) (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) (κ : ℝ) :
    ContDiffAt ℝ k (fun z => admASlot κ z.1 z.2.1 z.2.2) (h,s,dh) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have cl : ContDiffAt ℝ k (fun z => admLeg z.1 i) (h,s,dh) :=
    contDiffAt_pi.mp ((cd_admLeg (k := k) hp).comp (h,s,dh) contDiffAt_fst) i
  exact contDiffAt_const.prodMk (cl.prodMk ((contDiffAt_const.fun_smul cl).prodMk
    (contDiffAt_pi.mp (cd_admGamma hp s dh) i)))

lemma cd_admFromA (κ : ℝ) :
    ContDiff ℝ k (fun z : Sp3 TAlg × Sp3 (Sp3 TAlg) => admFromA κ z.1 z.2) := by
  unfold admFromA pair3; poly_fam

lemma cd_admA (hd : ContDiffAt ℝ (k+1) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (admA κ d) x :=
  (cd_admASlot hp _ _ κ).comp (f := fun z => (d.h z, d.k z, parts3 d.h z)) x
    (((hd.of_le le_self_add).fst).prodMk
    ((hd.of_le le_self_add).snd.prodMk (cd_parts3 hd.fst)))

lemma cd_adm (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (adm κ d) x := by
  have ca := cd_admA (k := k+1) (by rwa [add_assoc]) hp κ
  exact (cd_admFromA κ).comp_contDiffAt x ((ca.of_le le_self_add).prodMk (cd_parts3 ca))

lemma adm_leg (d : Data) (x : V 3) (κ : ℝ) :
    (adm κ d x).leg = admLeg (d.h x) := rfl

lemma adm_gram (hp : (d.h x).PosDef) (κ : ℝ) :
    (adm κ d x).gram = d.h x ∧ CanonicalSp (adm κ d x) :=
  have a := aligned_leg hp (adm_leg d x κ)
  ⟨(legs_adm hp).raw_gram (adm_leg d x κ), ⟨a.1, a.2, fun _ => rfl⟩⟩

lemma seated_adm (hp : (d.h x).PosDef) (κ : ℝ) : Seated (adm κ d x) :=
  ⟨aligned_can (adm_gram hp κ).2, rfl, rfl⟩

lemma act_time (M : LorAlg) (v : V 3) : M.act (tx 0 v) 0 = M.1 ⬝ᵥ v := by
  simp [LorAlg.act, tail, dot, sum3, dotProduct, Fin.sum_univ_succ, add_assoc]
  rfl

lemma boost_row {a : RawSp} (e : a.leg = admLeg h) (i : Fin 3) :
    a.boost i = (cholesky h)ᵀ *ᵥ (a.A i).γ.1 := by
  funext j
  rw [RawSp.boost, of_apply, e, admLeg, act_time, dotProduct_comm]
  rfl

lemma boost_adm (hp : (d.h x).PosDef) (κ : ℝ) : (adm κ d x).boost = d.k x := by
  ext i j
  rw [boost_row (adm_leg d x κ)]
  change ((cholesky _)ᵀ *ᵥ (cholesky _)⁻¹ᵀ *ᵥ d.k x i) j = _
  rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (isUnit_det_cholesky hp),
    transpose_one, one_mulVec]

lemma diff_adm (hd : DataAt 3 d x) (κ : ℝ) : DifferentiableAt ℝ (adm κ d) x :=
  (cd_adm (k := 1) hd.cd hd.valid.self_of_nhds.pos κ).differentiableAt (by decide)

lemma selector_adm (hd : DataAt 3 d x) (κ : ℝ) : selector (adm κ d) x = d x := by
  have hp := hd.valid.self_of_nhds
  rw [selector_seated (diff_adm hd κ) (hd.valid.mono fun _ h => seated_adm h.pos κ),
    (adm_gram hp.pos κ).1, boost_adm hp.pos, sym_self hp.symm]

/-! ## Explicit errors in seated gauge -/

def eTorsion (l : Sp3 (V 4)) (e : SpEF) (i j : Fin 3) : V 4 :=
  Two.get (0, fun r => (e.2.2 r).e) i.succ j.succ -
    (e.2.1 i).Ω • l j + (e.2.1 j).Ω • l i

def eKoszul (l : Sp3 (V 4)) (t : Sp3 (Sp3 (V 4))) (i : Fin 3) : Mat 3 3 :=
  Matrix.of fun k j => 2⁻¹ * (mdot (l k) (t i j) - mdot (l j) (t i k) - mdot (l i) (t j k))

def eGamma (l : Sp3 (V 4)) (b : Mat 3 3) (t : Sp3 (Sp3 (V 4))) (i : Fin 3) : LorAlg :=
  spinSlots (bᵀ *ᵥ (fun j => 2⁻¹ * t i j 0)) (bᵀ * eKoszul l t i * b)

def eA (l : Sp3 (V 4)) (b : Mat 3 3) (e : SpEF) (i : Fin 3) : TAlg :=
  ((e.2.1 i).Ω, 0, (e.2.1 i).n - (2⁻¹ * e.1) • l i, eGamma l b (eTorsion l e) i)

lemma eA_zero (l : Sp3 (V 4)) (b : Mat 3 3) : eA l b 0 = 0 := by
  have : IsLinearMap ℝ (eA l b) := by
    unfold eA eGamma spinSlots eKoszul eTorsion; poly_fam
  exact this.map_zero

lemma cd_eA :
    ContDiff ℝ k (fun z : Sp3 (V 4) × Mat 3 3 × SpEF => eA z.1 z.2.1 z.2.2) := by
  unfold eA eGamma spinSlots eKoszul eTorsion; poly_fam

def eI (e : SpEF) : Tcr := (0,0,2⁻¹ * e.1)

lemma eI_zero : eI 0 = 0 := by
  change ((0:ℝ), (0 : V 4), (2:ℝ)⁻¹ * 0) = (0, 0, 0)
  rw [mul_zero]

def readR (a : Sp3 TAlg) (da : Sp3 (Sp3 TAlg)) (i : Fin 3) : LorAlg :=
  ((curl3 da + pair3 TAlg.br a) i).γ

lemma seated_r (ho : (u x).I.Ω = 1) (κ : ℝ) (i : Fin 3) :
    (u x).r i = readR (u x).A (parts3 (fun z => (u z).A) x) i -
      ((selectorEF κ u x).2.2 i).γ := by
  let r := readR (u x).A (parts3 (fun z => (u z).A) x) i
  change (u x).r i = r - (r - (u x).I.Ω • (u x).r i)
  rw [ho, one_smul, sub_sub_cancel]

lemma exact_EF {y : V 4} (he : ExactSp u κ x y) : selectorEF κ u x = 0 := by
  change ((u x).I.dot (u x).I - κ, (unsplitSpAt u x y).1, (unsplitSpAt u x y).2.1) = _
  rw [he.normEq, sub_self, unsplitSpAt_zero_iff.mpr he.cons]
  rfl

lemma eΩ (hu : DifferentiableAt ℝ u x) (κ : ℝ) (i : Fin 3) :
    ((selectorEF κ u x).2.1 i).Ω = pd i (fun z => (u z).I.Ω) x +
      (((u x).A i).lam * (u x).I.Ω - mdot ((u x).leg i) (u x).I.n) :=
  congrArg (· + _) (pd_fst hu.fst).symm

lemma en (hu : DifferentiableAt ℝ u x) (κ : ℝ) (i : Fin 3) :
    ((selectorEF κ u x).2.1 i).n = pd i (fun z => (u z).I.n) x +
      ((u x).I.Ω • ((u x).A i).p + ((u x).A i).γ.act (u x).I.n +
        (u x).I.s • (u x).leg i) := by
  unfold Tcr.n RawSp.I
  rw [pd_fst hu.fst.snd, pd_snd hu.fst]; rfl

def aut (a : Sp3 TAlg) (da : Sp3 (Sp3 TAlg)) (i j : Fin 3) :=
  (da i j).e + (a i).γ.act (a j).e + (a i).lam • (a j).e

lemma aut_pair (a : Sp3 TAlg) (da : Sp3 (Sp3 TAlg)) (i j : Fin 3) :
    (da i j - da j i + (a i).br (a j)).e = aut a da i j - aut a da j i := by
  change (da i j).e - (da j i).e +
    ((a i).γ.act (a j).e - (a j).γ.act (a i).e +
      (a i).lam • (a j).e - (a j).lam • (a i).e) = _
  unfold aut; abel

lemma aut_curl (a : Sp3 TAlg) (da : Sp3 (Sp3 TAlg)) (i : Fin 3) :
    ((curl3 da + pair3 TAlg.br a) i).e = curl3 (aut a da) i := by
  fin_cases i
  · exact aut_pair a da 1 2
  · exact aut_pair a da 2 0
  · exact aut_pair a da 0 1

lemma get_curl {α : Type} [AddCommGroup α] (t : Sp3 (Sp3 α)) (i j : Fin 3) :
    Two.get (0, curl3 t) i.succ j.succ = t i j - t j i := by
  fin_cases i <;> fin_cases j
  all_goals first | rfl | rw [sub_self]; rfl | rw [← neg_sub]; rfl

lemma aut_legD (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    aut (u x).A (parts3 (fun z => (u z).A) x) i j =
      legD u x i j + ((u x).A i).lam • (u x).leg j := by
  let L : Sp3 TAlg →L[ℝ] V 4 :=
    LinearMap.toContinuousLinearMap ⟨⟨fun a => (a j).e, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact congrArg (fun v => v + _ + _) (pd_clm_comp L hu.snd.fst).symm

lemma f_aut (κ : ℝ) (u : V 3 → RawSp) (x : V 3) :
    (fun r => ((selectorEF κ u x).2.2 r).e) =
      curl3 (aut (u x).A (parts3 (fun z => (u z).A) x)) := by
  funext i
  rw [← aut_curl]
  exact sub_zero _

lemma m_zero (v : V 4) : mdot v 0 = 0 := by rw [mdot_eq_bil, bil_zero_right]

def plane (M : LorAlg) : Mat 3 3 :=
  M.mat.submatrix Fin.succ Fin.succ

lemma sp_act (M : LorAlg) (v : V 3) :
    sp (M.act (tx 0 v)) = plane M *ᵥ v := by
  rw [← LorAlg.mat_mulVec]
  funext i
  change (∑ j, M.mat i.succ j * tx 0 v j) = _
  rw [Fin.sum_univ_succ]
  simp only [tx_zero, mul_zero, tx_succ, zero_add]
  rfl

lemma spin_plane (M : LorAlg) : spinSlots M.1 (plane M) = M := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

lemma act_mdot (M : LorAlg) (v w : V 4) :
    mdot w (M.act v) + mdot v (M.act w) = 0 := by vring

lemma m_tx_leg (v : V 3) (z : V 4) :
    mdot (tx 0 v) z = v ⬝ᵥ sp z := by
  nth_rewrite 1 [← tx_sp z]
  rw [m_tx, zero_mul, neg_zero, zero_add]

def colCL (i : Fin 3) : Mat 3 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap ⟨⟨fun a => a.col i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma tractor_sub {r s t : Tcr} (e₁ : r.Ω - s.Ω = t.Ω)
    (e₂ : r.n - s.n = t.n) (e₃ : r.s - s.s = t.s) : r - s = t :=
  Prod.ext e₁ (Prod.ext e₂ e₃)

/-- First order matching to data. -/
structure Match (u : V 3 → RawSp) (d : Data) (x : V 3) : Prop where
  diff : DifferentiableAt ℝ u x
  seated : ∀ᶠ z in 𝓝 x, Seated (u z)
  h : d.h =ᶠ[𝓝 x] fun z => (u z).gram
  k : d.k x = sym (u x).boost

namespace Match
variable (m : Match u d x)
include m

lemma here : Seated (u x) := m.seated.self_of_nhds
lemma gram : d.h x = (u x).gram := m.h.eq_of_nhds
lemma pos : (d.h x).PosDef := m.gram.symm ▸ m.here.aligned.1
lemma leg : (u x).leg = admLeg (d.h x) := by rw [m.gram]; exact m.here.aligned.2

lemma dh : DifferentiableAt ℝ d.h x :=
  (((cd_gram (k := 1)).differentiable (by decide) _).comp x m.diff).congr_of_eventuallyEq m.h

lemma dl (j : Fin 3) : DifferentiableAt ℝ (fun z => (u z).leg j) x :=
  (legCL j).differentiableAt.comp x m.diff

variable (κ)
local notation "E" => selectorEF κ u x
local notation "l₀" => admLeg (d.h x)

lemma norm : E.1 = 2 * (u x).I.s - κ := by
  change (u x).I.dot (u x).I - κ = _
  rw [Tcr.dot, m.here.omega, m.here.zero, m_zero]
  ring

lemma I : (u x).I - unitTractor κ = eI E := by
  refine tractor_sub (show (u x).I.Ω - 1 = 0 by rw [m.here.omega, sub_self])
    (show (u x).I.n - 0 = 0 by rw [m.here.zero, sub_self]) ?_
  change (u x).I.s - κ/2 = 2⁻¹ * E.1
  rw [m.norm]; ring

lemma lam (i : Fin 3) : (E.2.1 i).Ω = ((u x).A i).lam := by
  have he : (fun z => (u z).I.Ω) =ᶠ[𝓝 x] fun _ => 1 := m.seated.mono fun _ hz => hz.omega
  rw [eΩ m.diff, he.pd_eq, pd_const, zero_add, m.here.omega, m.here.zero, m_zero, mul_one, sub_zero]

lemma p (i : Fin 3) :
    (E.2.1 i).n - (2⁻¹ * E.1) • l₀ i = ((u x).A i).p - (-(κ/2)) • l₀ i := by
  have he : (fun z => (u z).I.n) =ᶠ[𝓝 x] fun _ => 0 := m.seated.mono fun _ hz => hz.zero
  rw [en m.diff, he.pd_eq, pd_const, zero_add, m.here.omega, m.here.zero,
    ← LorAlg.mat_mulVec, mulVec_zero, add_zero, one_smul, m.leg, m.norm]
  module

lemma torsion (i j : Fin 3) :
    eTorsion l₀ E i j = legD u x i j - legD u x j i := by
  rw [eTorsion, f_aut, get_curl, aut_legD m.diff, aut_legD m.diff, m.lam, m.lam, m.leg]
  abel

lemma legD_zero (i j : Fin 3) : legD u x i j 0 = (u x).boost i j := by
  have he : (fun z => (u z).leg j 0) =ᶠ[𝓝 x] fun _ => 0 :=
    m.seated.mono fun _ hz => hz.aligned.zero j
  rw [legD, Pi.add_apply, ← pd_apply (m.dl j), he.pd_eq, pd_const, zero_add]
  rfl

local notation "C" => cholesky (d.h x)
local notation "t₀" => eTorsion l₀ E
local notation "W" i:arg => TAlg.γ (RawSp.A (u x) i)

lemma boost (i : Fin 3) :
    (W i).1 - C⁻¹ᵀ *ᵥ d.k x i = C⁻¹ᵀ *ᵥ (fun j => 2⁻¹ * t₀ i j 0) := by
  have e : (W i).1 = C⁻¹ᵀ *ᵥ (u x).boost i := by
    rw [boost_row m.leg, mulVec_mulVec, ← transpose_mul,
      mul_nonsing_inv _ (isUnit_det_cholesky m.pos), transpose_one, one_mulVec]
  rw [e, ← mulVec_sub, m.k]
  congr 1
  funext j
  rw [Pi.sub_apply, sym_apply, m.torsion, Pi.sub_apply, m.legD_zero, m.legD_zero]
  ring

lemma compat (i j k : Fin 3) :
    parts3 d.h x i j k = mdot (l₀ k) (legD u x i j) + mdot (l₀ j) (legD u x i k) := by
  let L := (ContinuousLinearMap.proj j).comp (colCL k)
  have he : (fun z => L (d.h z)) =ᶠ[𝓝 x] fun z =>
      bil (eta 4) ((u z).leg j) ((u z).leg k) := by
    filter_upwards [m.h] with z hz
    rw [hz, ← mdot_eq_bil, ← gram_leg]; rfl
  have bz (v w : V 4) : bil 0 v w = 0 := by simp [bil]
  change L (pd i d.h x) = _
  rw [← pd_clm_comp L m.dh, he.pd_eq, pd_bil (differentiableAt_const _) (m.dl j) (m.dl k),
    pd_const, bz, zero_add, ← mdot_eq_bil, ← mdot_eq_bil, m_comm, ← m.leg,
    legD, legD, m_add, m_add, add_add_add_comm, act_mdot, add_zero]

lemma koszul_eq (i j k : Fin 3) :
    mdot (l₀ k) (legD u x i j) =
      (koszul (parts3 d.h x) i + eKoszul l₀ t₀ i) k j := by
  simp only [koszul, eKoszul, Matrix.add_apply, of_apply, m.torsion, m_sub, m.compat]
  ring

local notation "dC" i:arg => fderiv ℝ cholesky (d.h x) (parts3 d.h x i)

lemma sp_pd_leg (i j : Fin 3) :
    sp (pd i (fun z => (u z).leg j) x) = (dC i).col j := by
  let s : V 4 →L[ℝ] V 3 :=
    LinearMap.toContinuousLinearMap ⟨⟨sp, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have he : (fun z => s ((u z).leg j)) =ᶠ[𝓝 x] fun z => colCL j ((cholesky ∘ d.h) z) := by
    filter_upwards [m.h, m.seated] with z hz hs
    change sp ((u z).leg j) = (cholesky (d.h z)).col j
    rw [hs.aligned.2, hz, admLeg, sp_tx]
  have dc := (contDiffAt_cholesky (k := 1) m.pos).differentiableAt (by decide)
  change s (pd i (fun z => (u z).leg j) x) = _
  rw [← pd_clm_comp s (m.dl j), he.pd_eq, pd_clm_comp _ (dc.comp x m.dh), pd_comp dc m.dh]
  rfl

lemma matrix (i : Fin 3) :
    Cᵀ * ((dC i) + plane (W i) * C) =
      koszul (parts3 d.h x) i + eKoszul l₀ t₀ i := by
  ext k j
  rw [← m.koszul_eq, admLeg, m_tx_leg, legD, sp_add, m.sp_pd_leg, m.leg, admLeg, sp_act]
  rfl

local notation "christ" => christSlot (d.h x) (parts3 d.h x)

lemma plane_diff (i : Fin 3) :
    plane (W i) - (C * christ i - (dC i)) * C⁻¹ = C⁻¹ᵀ * eKoszul l₀ t₀ i * C⁻¹ := by
  have ch : Cᵀ * (C * christ i) = koszul (parts3 d.h x) i := by
    rw [christSlot_eq, ← Matrix.mul_assoc, cholesky_spec m.pos,
      ← Matrix.mul_assoc, mul_nonsing_inv _ (unit_det m.pos), one_mul]
  have R : Cᵀ * (plane (W i) * C - (C * christ i - (dC i))) = eKoszul l₀ t₀ i := by
    rw [sub_sub_eq_add_sub, add_comm, Matrix.mul_sub, m.matrix, ch, add_sub_cancel_left]
  have ein := mul_nonsing_inv _ (isUnit_det_cholesky m.pos)
  rw [← R, ← Matrix.mul_assoc C⁻¹ᵀ Cᵀ, ← transpose_mul, ein, transpose_one,
    one_mul, Matrix.sub_mul (plane _ * _), Matrix.mul_assoc (plane _), ein, mul_one]

lemma gamma (i : Fin 3) :
    (W i) - admGamma (d.h x) (d.k x) (parts3 d.h x) i = eGamma l₀ C⁻¹ t₀ i := by
  simp only [admGamma, eGamma]
  rw [← spin_plane (W i), spin_sub, m.boost κ, m.plane_diff κ]

lemma A :
    (u x).A - admA κ d x = eA l₀ C⁻¹ E := by
  funext i
  refine Prod.ext (show ((u x).A i).lam - 0 = (E.2.1 i).Ω by rw [m.lam, sub_zero])
    (Prod.ext (show (u x).leg i - l₀ i = 0 by rw [m.leg, sub_self])
      (Prod.ext (m.p κ i).symm (m.gamma κ i)))

end Match

lemma Input.match_seat (hu : Input u x) : Match (seat u) (selector u) x :=
  ⟨hu.diff_seat, hu.near.mono fun _ h => h.seated,
    hu.near.mono fun _ h => congrArg Prod.fst h.seat_data,
    congrArg Prod.snd hu.seat_data⟩

lemma eq_matching
    (hm : ∀ᶠ z in 𝓝 x, Match u d z)
    (he : ∀ᶠ z in 𝓝 x, ∃ y, ExactSp u κ z y) :
    u x = adm κ d x := by
  have ea : (fun z => (u z).A) =ᶠ[𝓝 x] admA κ d := by
    filter_upwards [hm, he] with z m hz
    obtain ⟨_,hz⟩ := hz
    rw [← sub_eq_zero, m.A, exact_EF hz, eA_zero]
  have m := hm.self_of_nhds
  obtain ⟨_,hz⟩ := he.self_of_nhds
  refine Prod.ext (show (u x).I = unitTractor κ by rw [← sub_eq_zero, m.I, exact_EF hz, eI_zero])
    (Prod.ext ea.eq_of_nhds ?_)
  funext i
  change (u x).r i = readR (admA κ d x) (parts3 (admA κ d) x) i
  rw [seated_r m.here.omega κ, exact_EF hz, parts3_congr ea, ea.eq_of_nhds]
  exact sub_zero _

lemma input_of_sol (h : SolSp u κ x) : Input u x := ⟨h.cd,h.inside⟩

lemma near_sol (h : SolSp u κ x) : ∀ᶠ z in 𝓝 x, SolSp u κ z := by
  filter_upwards [(input_of_sol h).near, h.exact.eventually_nhds] with z hz he
  exact ⟨hz.cd,hz.inside,he⟩

lemma match_seated (hu : DifferentiableAt ℝ u x)
    (hs : ∀ᶠ z in 𝓝 x, Seated (u z)) : Match u (selector u) x := by
  refine ⟨hu, hs, ?_, congrArg Prod.snd (selector_seated hu hs)⟩
  filter_upwards [hs] with z hz
  rw [selector_h, hz.omega, inv_one, one_pow, one_smul]

lemma eq_adm (h : SolSp u κ x)
    (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u z))
    (ho : ∀ᶠ z in 𝓝 x, (u z).I.Ω = 1 ∧ (u z).I.n = 0) :
    u x = adm κ (selector u) x := by
  refine eq_matching ?_ h.exact
  have seated : ∀ᶠ z in 𝓝 x, Seated (u z) := by
    filter_upwards [hs,ho] with _ a b
    exact ⟨aligned_can a,b.1,b.2⟩
  filter_upwards [(input_of_sol h).near, seated.eventually_nhds] with _ a b
  exact match_seated a.diff b

lemma Input.seat_inv (h : Input u x) :
    u x = gaugeSp (seat u) (fun z => (physicalGauge (u z))⁻¹) x :=
  (gaugeSp_inv h.change.diff h.change.gs).symm

section
variable [TransformAPI]

lemma Input.exact_seat (h : Input u x) {y : V 4} (he : ExactSp u κ x y) :
    ExactSp (seat u) κ x (gaugeY (physicalGauge (u x)) y) :=
  exact_gaugeSp h.diff h.change.cd h.change.gs he

lemma seat_eq (h : SolSp u κ x) :
    seat u x = adm κ (selector u) x := by
  have hn := (input_of_sol h).near
  refine eq_matching (hn.mono fun _ hz => hz.match_seat) ?_
  filter_upwards [hn,h.exact] with _ hz he
  obtain ⟨_,he⟩ := he
  exact ⟨_,hz.exact_seat he⟩

lemma eq_back (h : SolSp u κ x) : u x = back κ u x :=
  (input_of_sol h).seat_inv.trans (gaugeSp_congr (seat_eq h) .rfl)

end

/-! ## Factorization through residuals

The final two charge statements here are parametrized on the ADM lifting
lemma established separately.
-/

def LiftCorrect : Prop :=
  ∀ {d : Data} {x}, DataAt 4 d x → ∀ κ, ExactSp (adm κ d) κ x (charge κ d x)

lemma exact_wedge {y : V 4} (he : ExactSp u κ x y) (ho : (u x).I.Ω = 1) :
    (hWedgeSp (u x).leg (u x).r).2 = y := by
  have e : hWedgeSp (u x).leg (u x).r - (0, (u x).I.Ω • y) = 0 :=
    congrArg (fun z => z.2.2.2) (unsplitSpAt_zero_iff.mpr he.cons)
  rw [sub_eq_zero.mp e, ho, one_smul]

lemma gaugeY_zero_iff {g : Mat 6 6} (hg : IsGauge g) (y : V 4) :
    gaugeY g y = 0 ↔ y = 0 := by
  rw [gaugeY, smul_eq_zero,
    or_iff_right (mul_ne_zero (inv_ne_zero hg.factor_ne) hg.det_quotientMap)]
  constructor
  · intro e
    rw [← inv_mulVec_mulVec₀ hg.det_quotientMap y, e, mulVec_zero]
  · intro e; rw [e, mulVec_zero]

lemma selector_charge [TransformAPI] (lift : LiftCorrect)
    {y : V 4} (h : SolSp u κ x) (hu : ContDiffAt ℝ 5 u x)
    (he : ExactSp u κ x y) :
    charge κ (selector u) x = gaugeY (physicalGauge (u x)) y ∧
      ((selector u).VacAtΛ (-3*κ) x ↔ y = 0) := by
  have hd := cd_selector (k := 4) hu h.inside
  have hi := input_of_sol h
  have eq : charge κ (selector u) x = gaugeY (physicalGauge (u x)) y := by
    rw [← exact_wedge (lift hd κ) rfl, ← seat_eq h]
    exact exact_wedge (hi.exact_seat he) hi.seated.omega
  refine ⟨eq, ?_⟩
  rw [← charge_zero_iff hd.valid.self_of_nhds, eq]
  exact gaugeY_zero_iff hi.change.g y

lemma linear_gaugeSp (g : Mat 6 6) :
    IsLinearMap ℝ (fun z : Sp3 (Mat 6 6) × RawSp => gaugeSpAt g z.1 z.2) := by poly_fam

lemma gaugeSp_sub (a b : RawSp) (g : Mat 6 6) (d : Sp3 (Mat 6 6)) :
    gaugeSpAt g d a - gaugeSpAt g d b = gaugeSpAt g 0 (a-b) := by
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_self] using
    ((linear_gaugeSp g).map_sub (d,a) (d,b)).symm

namespace Error

def phys (a : RawSp) := a.I.Ω⁻¹ ^ 2 • a.gram

variable {a : RawSp}

lemma pos (ha : a.Inside) : (phys a).PosDef := pos_scale ha.1 (inv_ne_zero ha.2)

lemma gauge (ha : a.Inside) : IsGauge (physicalGauge a) := (physicalGauge_future ha).1

lemma cd_phys (ha : a.Inside) : ContDiffAt ℝ k phys a :=
  ((cd_Ω.contDiffAt.inv ha.2).pow _).smul cd_gram.contDiffAt

def gef (p : RawSp × SpEF) : SpEF :=
  (p.2.1, fun i => gaugeI (physicalGauge p.1) (p.2.2.1 i),
    fun i => gaugeA (physicalGauge p.1) 0 (p.2.2.2 i))

lemma gef_zero (a : RawSp) : gef (a,0) = 0 := by
  have : IsLinearMap ℝ (fun e => gef (a,e)) := by simp only [gef]; poly_fam
  exact this.map_zero

lemma cd_gef {p : RawSp × SpEF} (hp : p.1.Inside) : ContDiffAt ℝ k gef p := by
  have C : ContDiffAt ℝ k Prod.snd p := contDiffAt_snd
  have cg := (cd_physicalGauge (k := k) hp).comp p contDiffAt_fst
  exact C.fst.prodMk
    ((contDiffAt_pi.mpr fun i => cd_gaugeI cg (contDiffAt_pi.mp C.snd.fst i)).prodMk
    (contDiffAt_pi.mpr fun i => cd_gaugeA cg (gauge hp).det_ne contDiffAt_const
      (contDiffAt_pi.mp C.snd.snd i)))

def ΔA (p : RawSp × SpEF) :=
  eA (admLeg (phys p.1)) (cholesky (phys p.1))⁻¹ (gef p)

lemma ΔA_zero (a : RawSp) : ΔA (a,0) = 0 := by rw [ΔA, gef_zero, eA_zero]

lemma cd_ΔA {p : RawSp × SpEF} (hp : p.1.Inside) : ContDiffAt ℝ k ΔA p := by
  have C := (cd_phys (k := k) hp).comp p contDiffAt_fst
  exact cd_eA.comp_contDiffAt p (((cd_admLeg (pos hp)).comp p C).prodMk
    ((((contDiffAt_cholesky (pos hp)).comp p C).matrix_inv
      (isUnit_det_cholesky (pos hp)).ne_zero).prodMk (cd_gef hp)))

abbrev J := SpJet (RawSp × SpEF)

def zext (j : SpJet RawSp) : J :=
  ((j.1,0), fun i => (j.2 i,0))

def dΔA (j : J) (i : Fin 3) := fderiv ℝ ΔA j.1 (j.2 i)

variable {j : J}

lemma cd_dΔA (hp : j.1.1.Inside) : ContDiffAt ℝ k dΔA j :=
  contDiffAt_pi.mpr fun i => (((cd_ΔA hp).fderiv_right le_rfl).comp _ contDiffAt_fst).clm_apply
    (contDiffAt_pi.mp contDiffAt_snd i)

lemma dΔA_zero {j : SpJet RawSp} (hp : j.1.Inside) : dΔA (zext j) = 0 := by
  let L : RawSp →L[ℝ] RawSp × SpEF := (ContinuousLinearMap.id ..).prod 0
  have hz : ΔA ∘ L = fun _ => 0 := funext ΔA_zero
  have eq := fderiv_comp j.1 ((cd_ΔA (p := L j.1) (k := 1) hp).differentiableAt (by decide))
    L.differentiableAt
  rw [hz, fderiv_fun_const, L.fderiv] at eq
  exact funext fun i => DFunLike.congr_fun eq.symm (j.2 i)

lemma cd_gsp {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S}
    {g : S → Mat 6 6} {d : S → Sp3 (Mat 6 6)} {a : S → RawSp}
    (cg : ContDiffAt ℝ k g x) (hg : IsGauge (g x))
    (cd : ContDiffAt ℝ k d x) (ca : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => gaugeSpAt (g z) (d z) (a z)) x :=
  (cd_gaugeSpAt _ hg (d x) (a x)).comp (f := fun z => (g z,d z,a z)) x
    (cg.prodMk (cd.prodMk ca))

def v (j : J) : RawSp :=
  gaugeSpAt (physicalGauge j.1.1)
    (fun i => fderiv ℝ physicalGauge j.1.1 (j.2 i).1) j.1.1

lemma cd_v (hp : j.1.1.Inside) : ContDiffAt ℝ k v j := by
  have c : ContDiffAt ℝ k id j := contDiffAt_id
  have cd := ((cd_physicalGauge hp).fderiv_right le_rfl).comp j c.fst.fst
  have cg := (cd_physicalGauge hp).comp j c.fst.fst
  exact cd_gsp cg (gauge hp)
    (contDiffAt_pi.mpr fun i => cd.clm_apply (contDiffAt_pi.mp c.snd i).fst) c.fst.fst

def piece (e : SpEF) (a b : Sp3 TAlg) (db : Sp3 (Sp3 TAlg)) : RawSp :=
  (eI e, b, readR a db - readR (a - b) 0 - (fun i => (e.2.2 i).γ))

lemma cd_piece :
    ContDiff ℝ k (fun z : SpEF × Sp3 TAlg × Sp3 TAlg × Sp3 (Sp3 TAlg) =>
      piece z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold piece eI readR pair3; poly_fam

lemma piece_zero (a : Sp3 TAlg) : piece 0 a 0 0 = 0 := by
  rw [piece, eI_zero, sub_zero, sub_self]
  change ((0 : Tcr), (0 : Sp3 TAlg), (0 : Sp3 LorAlg) - 0) = _
  rw [sub_self]; rfl

def Δ (j : J) := piece (gef j.1) (v j).A (ΔA j.1) (dΔA j)

lemma cd_Δ (hp : j.1.1.Inside) : ContDiffAt ℝ k Δ j :=
  cd_piece.comp_contDiffAt _ (((cd_gef hp).comp j contDiffAt_fst).prodMk
    ((cd_v hp).snd.fst.prodMk (((cd_ΔA hp).comp j contDiffAt_fst).prodMk (cd_dΔA hp))))

lemma Δ_zero {j : SpJet RawSp} (hp : j.1.Inside) : Δ (zext j) = 0 := by
  rw [Δ, dΔA_zero hp]
  simp only [zext, gef_zero, ΔA_zero, piece_zero]

def decode (h : Mat 3 3) (q : V 4) : ℝ × V 3 :=
  let v := (cholesky h).det⁻¹ • q
  (2 * v 0, -((cholesky h)ᵀ *ᵥ sp v))

lemma decode_zero (h : Mat 3 3) : decode h 0 = 0 := by simp [decode]

lemma decode_charge (hp : (d.h x).PosDef) (κ : ℝ) :
    decode (d.h x) (charge κ d x) = (d.ham x + 6*κ, d.mom x) := by
  have e := isUnit_det_cholesky hp
  simp only [charge, decode, inv_smul_smul₀ e.ne_zero, tx_zero, sp_tx,
    mulVec_neg, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ e, transpose_one,
    one_mulVec, neg_neg]
  exact Prod.ext (show 2 * (d.ham x / 2 + 3 * κ) = d.ham x + 6*κ by ring) rfl

def chargeOut (j : J) (r : HP) : V 4 :=
  (gaugeH (physicalGauge j.1.1) r -
    hWedgeSp (admLeg (phys j.1.1)) (Δ j).r).2

def finish (p : J × HP) : RawSp × ℝ × V 3 :=
  (gaugeSpAt (physicalGauge p.1.1.1)⁻¹ 0 (Δ p.1),
    decode (phys p.1.1.1) (chargeOut p.1 p.2))

lemma lin_wedge (l : Sp3 (V 4)) : IsLinearMap ℝ (hWedgeSp l) := by poly_fam

lemma finish_zero {j : SpJet RawSp} (hp : j.1.Inside) : finish (zext j,0) = 0 := by
  have gh (g : Mat 6 6) : gaugeH g 0 = 0 := by simp [gaugeH]
  simp only [finish, chargeOut, Δ_zero hp, show (0 : RawSp).r = 0 from rfl,
    gh, (lin_wedge _).map_zero, sub_self, Prod.snd_zero, decode_zero]
  exact Prod.ext ((linear_gaugeSp _).map_zero) rfl

lemma cd_finish {p : J × HP} (hp : p.1.1.1.Inside) : ContDiffAt ℝ k finish p := by
  have cw : ContDiff ℝ k (fun z : Sp3 (V 4) × Sp3 LorAlg => hWedgeSp z.1 z.2) := by poly_fam
  have c : ContDiffAt ℝ k id p := contDiffAt_id
  have cg := (cd_physicalGauge hp).fun_comp p c.fst.fst.fst
  have cq := cd_quotientMap cg
  have ch := (cd_phys hp).fun_comp p c.fst.fst.fst
  have cΔ := (cd_Δ hp).fun_comp p c.fst
  have cl := (cd_admLeg (pos hp)).fun_comp p ch
  have co : ContDiffAt ℝ k (fun p => chargeOut p.1 p.2) p :=
    (((cq.matrix_mulVec c.snd.fst).prodMk (cq.matrix_det.smul
      (cq.matrix_mulVec c.snd.snd))).sub (cw.comp_contDiffAt _ (cl.prodMk cΔ.snd.snd))).snd
  have C := (contDiffAt_cholesky (pos hp)).fun_comp p ch
  have cv := (C.matrix_det.inv (isUnit_det_cholesky (pos hp)).ne_zero).smul co
  exact (cd_gsp (cg.matrix_inv (gauge hp).det_ne) (gauge hp).inv contDiffAt_const cΔ).prodMk
    (((contDiffAt_const (c := (2:ℝ))).mul (contDiffAt_pi.mp cv 0)).prodMk
      (C.matrix_transpose.matrix_mulVec cv.sp).neg)

lemma cd_usp (hu : ContDiffAt ℝ (k+1) u x) :
    ContDiffAt ℝ k (fun z => unsplitSpAt u z 0) x := by
  have c : ContDiff ℝ k (fun z : RawSp × Sp3 Tcr × Sp3 (Sp3 TAlg) × Sp3 (Sp3 LorAlg) =>
      unsplitSp z.1 z.2.1 (curl3 z.2.2.1) (div3 z.2.2.2) 0) := by poly_fam
  exact c.comp_contDiffAt x ((hu.of_le le_self_add).prodMk ((cd_parts3 hu.fst).prodMk
    ((cd_parts3 hu.snd.fst).prodMk (cd_parts3 hu.snd.snd))))

lemma cd_EF (hu : ContDiffAt ℝ (k+1) u x) (κ : ℝ) :
    ContDiffAt ℝ k (selectorEF κ u) x := by
  have c : ContDiff ℝ k (fun a : RawSp => a.I.dot a.I - κ) := by poly_fam
  exact (c.comp_contDiffAt x (hu.of_le le_self_add)).prodMk
    ((cd_usp hu).fst.prodMk (cd_usp hu).snd.fst)

lemma curl_sub (a b : Sp3 (Sp3 TAlg)) :
    curl3 (a-b) = curl3 a - curl3 b :=
  (show IsLinearMap ℝ (@curl3 TAlg _) by poly_fam).map_sub a b

lemma readR_sub (a e : Sp3 TAlg) (da de : Sp3 (Sp3 TAlg)) (i : Fin 3) :
    readR a de i - readR (a-e) 0 i = readR a da i - readR (a-e) (da-de) i := by
  have z : curl3 (0 : Sp3 (Sp3 TAlg)) = 0 := by
    simpa only [sub_self] using curl_sub da da
  have h (v w : TAlg) : v.γ - w.γ = (v-w).γ := rfl
  unfold readR
  rw [h, h, curl_sub, z, zero_add, ← Pi.sub_apply, ← Pi.sub_apply]
  apply congrArg (fun b : Sp3 TAlg => (b i).γ)
  abel

def pack (κ : ℝ) (u : V 3 → RawSp) (z : V 3) := (u z, selectorEF κ u z)

variable (κ) (hu : Input u x)
include hu

lemma diff_pack : DifferentiableAt ℝ (pack κ u) x :=
  hu.diff.prodMk ((cd_EF (k := 1) hu.cd κ).differentiableAt (by decide))

local notation "P" => pack κ u x
local notation "J₀" => spJet (pack κ u) x

lemma v_eq : v J₀ = seat u x := by
  have eq (i : Fin 3) : parts3 (physGauge u) x i =
      fderiv ℝ physicalGauge P.1 (J₀.2 i).1 := by
    rw [spJet]
    simp only [parts3]
    rw [← pd_fst (diff_pack κ hu)]
    exact pd_comp ((cd_physicalGauge (k := 1) hu.inside).differentiableAt (by decide)) hu.diff
  rw [seat, gaugeSp, funext eq]
  rfl

variable [TransformAPI]

lemma unsplit_eq :
    unsplitSpAt (seat u) x 0 =
      gaugeResSp (physicalGauge (u x)) (unsplitSpAt u x 0) :=
  by simpa only [gaugeY_zero, seat, physGauge] using unsplit_gaugeSp hu.diff hu.change.cd hu.change.gs 0

lemma gef_eq : gef P = selectorEF κ (seat u) x := by
  have ed : (seat u x).I.dot (seat u x).I = (u x).I.dot (u x).I :=
    gaugeI_dot _ hu.change.g _
  rw [selectorEF, unsplit_eq hu, ed]
  rfl

local notation "ad" => adm κ (selector u)
local notation "a₀" => RawSp.A (seat u x)

lemma admA_eq : admA κ (selector u) x = a₀ - ΔA P := by
  rw [ΔA, gef_eq κ hu]
  exact eq_sub_of_top (hu.match_seat.A κ)
where eq_sub_of_top {a b c : Sp3 TAlg} (e : a - b = c) : b = a - c := by rw [← e, sub_sub_cancel]

lemma parts_a :
    parts3 (admA κ (selector u)) x =
      parts3 (fun z => (seat u z).A) x - dΔA J₀ := by
  have eq : admA κ (selector u) =ᶠ[𝓝 x] fun z =>
      (seat u z).A - (ΔA ∘ pack κ u) z := hu.near.mono fun _ h => admA_eq κ h
  have ds : DifferentiableAt ℝ (fun z => (seat u z).A) x := hu.diff_seat.snd.fst
  have dp := (cd_ΔA (p := P) (k := 1) hu.inside).differentiableAt (by decide)
  funext i
  rw [parts3, eq.pd_eq, pd_fun_sub ds (dp.comp x (diff_pack κ hu)), pd_comp dp (diff_pack κ hu)]
  rfl

lemma Δ_eq : Δ J₀ = seat u x - ad x := by
  have ea : ΔA P = a₀ - (ad x).A := by rw [adm_A, admA_eq κ hu, sub_sub_cancel]
  rw [Δ, v_eq κ hu]
  change piece (gef P) a₀ (ΔA P) (dΔA J₀) = _
  rw [gef_eq κ hu]
  refine Prod.ext (hu.match_seat.I κ).symm (Prod.ext ea ?_)
  funext i
  change readR a₀ (dΔA J₀) i - readR (a₀ - ΔA P) 0 i -
      ((selectorEF κ (seat u) x).2.2 i).γ =
    (seat u x).r i - readR (admA κ (selector u) x) (parts3 (admA κ (selector u)) x) i
  rw [admA_eq κ hu, parts_a κ hu, seated_r hu.seated.omega κ,
    sub_right_comm (readR a₀ (parts3 _ _) i), ← readR_sub]

lemma gaugeH_eq :
    gaugeH (physicalGauge (u x)) (unsplitSpAt u x 0).2.2.2 = hWedgeSp (seat u x).leg (seat u x).r := by
  have h : gaugeH (physicalGauge (u x)) (unsplitSpAt u x 0).2.2.2 =
      hWedgeSp (seat u x).leg (seat u x).r - (0,(seat u x).I.Ω • 0) :=
    congrArg (fun z => z.2.2.2) (unsplit_eq hu).symm
  rw [h, smul_zero]
  exact sub_zero _

lemma finish_eq (he : ExactSp ad κ x (charge κ (selector u) x)) :
    finish (J₀,(unsplitSpAt u x 0).2.2.2) = selectorErrors κ u x := by
  refine Prod.ext ?_ ?_
  · change gaugeSpAt (physicalGauge (u x))⁻¹ 0 (Δ J₀) = u x - back κ u x
    rw [Δ_eq κ hu]
    exact (gaugeSp_sub (seat u x) (ad x) (physicalGauge (u x))⁻¹
      (parts3 (fun z => (physicalGauge (u z))⁻¹) x)).symm.trans (congrArg (· - _) hu.seat_inv.symm)
  · have er : (Δ J₀).r = (seat u x).r - (ad x).r := by rw [Δ_eq κ hu]; rfl
    have ec : chargeOut J₀ (unsplitSpAt u x 0).2.2.2 = charge κ (selector u) x := by
      change (gaugeH (physicalGauge (u x)) (unsplitSpAt u x 0).2.2.2 -
        hWedgeSp (admLeg ((selector u).h x)) (Δ J₀).r).2 = _
      rw [gaugeH_eq hu, hu.match_seat.leg, er, (lin_wedge _).map_sub, sub_sub_cancel]
      exact exact_wedge he rfl
    change decode ((selector u).h x) (chargeOut J₀ _) = _
    rw [ec]
    exact decode_charge hu.match_seat.pos κ

def fromArgs : SpJet (SpJet RawSp) × (SpJet SpEF × HP) →L[ℝ] J × HP :=
  LinearMap.toContinuousLinearMap
    ⟨⟨(fun z => (((z.1.1.1,z.2.1.1),fun i => (z.1.1.2 i,z.2.1.2 i)), z.2.2)),
      fun _ _ => rfl⟩, fun _ _ => rfl⟩

end Error

open Error

lemma selector_estimate [TransformAPI] (lift : LiftCorrect) (κ : ℝ) : SelectorEstimate κ := by
  refine ⟨finish ∘ fromArgs, fun j hp =>
    ⟨fun r => (cd_finish (p := fromArgs (j,r)) hp).comp _ fromArgs.contDiff.contDiffAt,
      finish_zero (j := j.1) hp⟩, ?_⟩
  intro u x hu hp
  have hi : Input u x := ⟨hu.of_le (by decide),hp⟩
  have hd := cd_selector (k := 4) hu hp
  rw [← finish_eq κ hi (lift hd κ)]
  refine congrArg finish (Prod.ext (Prod.ext rfl ?_) rfl)
  funext i
  exact pd_prodMk hi.diff ((cd_EF (k := 1) hi.cd κ).differentiableAt (by decide))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut
