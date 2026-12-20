module

public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.AG.Metric.LeadProof
import OAI.NumberTheory.BSD.C04.B.Complete.Roots
import OAI.NumberTheory.ShaFiniteness.Section.Monomials
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
## A section peaking at one point

Normalize a Euclidean metric on the degree-four space so that the
maximum evaluation norm is one. At a maximizing point `a`, let `s`
be its evaluation vector. Given `P`, we decompose `s=u+v` with `v`
the component in the vanishing space at `P`. Its norm is bounded
below by a constant times the distance between `a` and `P`, as
seen by pairing with a test vector (root `P` and three other roots
kept away from `a`). Thus `u + z v` is discounted on the half disk.

Powering and applying a jet functional will lead to exponential
discount (see next file).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Peak

open RankCircuits RankCircuits.EC ShaFiniteness Real
open scoped InnerProductSpace

variable (E : Geo)

local notation "S" => Sects E 1 4
local notation "w" => World.inf 1

lemma existsFar (a P : Pt) : ∃ Q : Pt, 3 • Q = -P ∧ 1/6 ≤ ‖a-Q‖ := by
  let Q := pr (Z.frac 3 (-P).up)
  have hQ : 3 • Q = -P := by unfold Q; rw [← map_nsmul]; simp
  rcases le_or_gt (1/6) ‖a-Q‖ with h|h
  · exact ⟨Q,hQ,h⟩
  obtain ⟨T,hT⟩ := exists_order 3 (by decide)
  have ht : 3 • T = 0 := hT ▸ addOrderOf_nsmul_eq_zero T
  have ht' : T ≠ 0 := by rintro rfl; simp at hT
  refine ⟨Q+T, by rw [smul_add,hQ,ht,add_zero], ?_⟩
  have hd := norm_sub_le (a-Q) (a-(Q+T))
  rw [show a-Q - (a-(Q+T)) = T by abel] at hd
  have hb := norm_grid (n := 3) ht ht'
  push_cast at hb
  linarith

lemma separate : ∃ C : ℝ, 0 < C ∧ ∀ a P : Pt,
    ∃ t : S, t ≠ 0 ∧ t.val P = 0 ∧
      dist P a * supS E 4 w t ≤ C * feeS E 1 4 w t a := by
  refine ⟨6^3 * E.slack w ^ 8,by mist only,fun a P => ?_⟩
  obtain ⟨Q,hQ,h⟩ := existsFar a P
  let s := P ::ₘ Multiset.replicate 3 Q
  obtain ⟨t,ht⟩ := exists_with_unaryRoots E
    (show s.card = 4 by simp [s]) (by unfold s; rw [Multiset.sum_cons,Multiset.sum_replicate,hQ,add_neg_cancel])
  obtain ⟨c,hc,hfac⟩ := ht.factor w
  simp only [s,Multiset.map_cons,Multiset.map_replicate,
    Multiset.prod_cons,Multiset.prod_replicate] at hfac
  refine ⟨t,ht.ne,(feeS_eq_zero E 1 4 w t P).mp (by simp [hfac]),?_⟩
  have hb : supS E 4 w t ≤ c * E.slack w ^ 4 := by
    refine supS_le fun R => ?_
    rw [hfac]
    mist only [hc]
  rw [hfac, dist_comm, dist_eq_norm]
  have hr (X) : ‖X‖ = E.rho w X := by rw [E.rho_inf]; simp
  mist only [hb,hc,h,hr (a-P),hr (a-Q)]

abbrev V := EuclideanSpace ℂ (Fin 4)

def coord : S ≃ₗ[ℂ] V :=
  (unaryBasis E 4).equivFun.trans (WithLp.linearEquiv _ _ _).symm

def ev (P : Pt) : V :=
  WithLp.toLp _ (fun i =>
    star ( ((unaryBasis E 4 i).val P) * ((green E w P ^ 4 : ℝ) : ℂ)))

lemma fee (t : S) (P : Pt) :
    feeS E 1 4 w t P = ‖⟪ev E P,coord E t⟫_ℂ‖ := by
  obtain ⟨x,rfl⟩ := (coord E).symm.surjective t
  rw [LinearEquiv.apply_symm_apply,feeS,one_smul]
  have e : ⟪ev E P,x⟫_ℂ =
      ((coord E).symm x).val P * ((green E w P ^ 4 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    conv_rhs =>
      rw [show (coord E).symm x = ∑ i, x i • unaryBasis E 4 i from
        (unaryBasis E 4).equivFun_symm_apply x.ofLp]
    simp [ev,Finset.sum_apply,Finset.sum_mul,mul_assoc]
  rw [e, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (green_pos ..).le _)]
  rfl

lemma cont : Continuous (fun P => ‖ev E P‖) := by
  have e (P i) : ‖ev E P i‖ = feeS E 1 4 w (unaryBasis E 4 i) P := by
    change ‖star (_ * _)‖ = _
    rw [norm_star,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (green_pos ..).le _),feeS,one_smul]
    rfl
  simp_rw [EuclideanSpace.norm_eq,e]
  exact (continuous_finsetSum _ fun i _ =>
    (fee_continuous (unaryBasis E 4 i).property).pow 2).sqrt

lemma coord_le [UnaryBasisAPI] (t : S) :
    ‖coord E t‖ ≤ (2 * exp (unaryErr E 4)) * supS E 4 w t := by
  let b := exp (unaryErr E 4) * supS E 4 w t
  rw [mul_assoc]
  apply le_of_sq_le_sq _ (by mist only)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 4, b^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (UnaryBasisAPI.coord E 4 w t i) 2
    _ = (2*b)^2 := by simp; ring

def kernel (P : Pt) : Submodule ℂ V where
  carrier := { x | ((coord E).symm x).val P = 0 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at *
    simp [hx,hy]
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at *
    simp [hx]

lemma split [UnaryBasisAPI] : ∃ C : ℝ, 0 < C ∧ ∀ a P : Pt,
    ∃ x y, ev E a = x + y ∧ y ∈ kernel E P ∧ ⟪x,y⟫_ℂ = 0 ∧ dist P a ≤ C * ‖y‖ := by
  obtain ⟨D,hD,h⟩ := separate E
  refine ⟨D * (2 * exp (unaryErr E 4)),by positivity,fun a P => ?_⟩
  obtain ⟨y,hy,x,hx,e⟩ := (kernel E P).exists_add_mem_mem_orthogonal (ev E a)
  rw [add_comm] at e
  have ho {z} (hz : z ∈ kernel E P) : ⟪x,z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hx z hz)
  refine ⟨x,y,e,hy,ho hy,?_⟩
  obtain ⟨t,ht,hz,hb⟩ := h a P
  have hk : coord E t ∈ kernel E P := by
    change ((coord E).symm _).val P = 0
    rwa [LinearEquiv.symm_apply_apply]
  rw [fee,e,inner_add_left,ho hk,zero_add] at hb
  apply le_of_mul_le_mul_right _ (supS_pos w t.property (fun e => ht (Subtype.ext e)))
  refine hb.trans ?_
  calc
    _ ≤ D * (‖y‖ * ((2 * exp (unaryErr E 4)) * supS E 4 w t)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (coord_le E t) (norm_nonneg y))) hD.le
    _ = _ := by ring

lemma discount {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y : X) (ho : ⟪x,y⟫_ℂ = 0) (z : ℂ) (hz : ‖z‖ = 1/2)
    {C M d : ℝ} (hC : 0 < C) (hM : 0 < M) (he : ‖x+y‖ = M)
    (hd : 0 ≤ d) (h : d ≤ C * ‖y‖) :
    ‖x + z • y‖ / M ≤ exp (-(3 / (8*(C*M)^2)) * d^2) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  have ho' : ⟪x,z • y⟫_ℂ = 0 := by rw [inner_smul_right,ho,mul_zero]
  have hxy := norm_add_sq (𝕜 := ℂ) x y
  rw [he,ho,map_zero,mul_zero,add_zero] at hxy
  rw [div_pow,norm_add_sq (𝕜 := ℂ), ho',map_zero,mul_zero,add_zero,norm_smul,hz]
  field_simp
  linarith only [congrArg (C^2 * ·) hxy, pow_le_pow_left₀ hd h 2]

lemma seedOne [UnaryBasisAPI] : ∃ c : ℝ, 0 < c ∧ ∃ a : Pt,
    ∃ s : S, supS E 4 w s = 1 ∧
      ∀ P : Pt, ∃ u v : S, s = u + v ∧ v.val P = 0 ∧
        ∀ z : ℂ, ‖z‖ = 1/2 →
          supS E 4 w (u + z • v : S) ≤ exp (-c * dist P a ^ 2) := by
  obtain ⟨a,-,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (cont E).continuousOn
  obtain ⟨C,hC,hs⟩ := split E
  let M := ‖ev E a‖
  have hb (t : S) : supS E 4 w t ≤ M * ‖coord E t‖ := by
    refine supS_le (fun P => ?_)
    rw [fee]
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (ha (Set.mem_univ P)) (norm_nonneg _))
  have hM : 0 < M := by
    let t := unaryBasis E 4 0
    exact pos_of_mul_pos_left ((supS_pos w t.property
      (fun e => (unaryBasis E 4).ne_zero 0 (Subtype.ext e))).trans_le (hb t)) (norm_nonneg _)
  let L : V →ₗ[ℂ] S := ((M:ℂ)^2)⁻¹ • (coord E).symm.toLinearMap
  have hL (x) : coord E (L x) = ((M:ℂ)^2)⁻¹ • x := by simp [L]
  have hM' : ‖(M : ℂ)‖ = M := by simp [hM.le]
  have hb' (x) : supS E 4 w (L x) ≤ ‖x‖ / M := by
    refine (hb (L x)).trans_eq ?_
    rw [hL,norm_smul,norm_inv,norm_pow,hM']
    field_simp
  refine ⟨3 / (8*(C*M)^2),by positivity,a,L (ev E a),?_,fun P => ?_⟩
  · refine le_antisymm ((hb' _).trans_eq (div_self hM.ne')) ?_
    refine le_trans ?_ (feeS_le_supS w (L (ev E a)).property a)
    rw [fee,hL,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change 1 ≤ ‖((M:ℂ)^2)⁻¹ * (M:ℂ)^2‖
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hM.ne')),norm_one]
  obtain ⟨x,y,e,hy,ho,h⟩ := hs a P
  refine ⟨L x,L y,by rw [e,map_add],?_,fun z hz => ?_⟩
  · change ((coord E).symm y).val P = 0 at hy
    simp [L,hy]
  rw [← map_smul, ← map_add]
  exact (hb' _).trans (discount x y ho z hz hC hM (by rw [← e]) dist_nonneg h)

public lemma seed [UnaryBasisAPI] : ∃ c : ℝ, 0 < c ∧ ∃ a : Pt,
    ∀ g : AutC, ∃ s : S, supS E 4 (.inf g) s = 1 ∧
      ∀ P : Pt, ∃ u v : S, s = u + v ∧ v.val P = 0 ∧
        ∀ z : ℂ, ‖z‖ = 1/2 →
          supS E 4 (.inf g) (u + g.symm z • v : S) ≤ exp (-c * dist (E.auto g P) a ^ 2) := by
  obtain ⟨c,hc,a,s,hs,h⟩ := seedOne E
  refine ⟨c,hc,a,fun g => ?_⟩
  let L (t : S) : S := ⟨_,Sects.conj t.property g⁻¹⟩
  have e (t : S) (P : Pt) : (L t).val P = g.symm (t.val (E.auto g P)) := by
    change g.symm (t.val (E.auto _ P)) = _
    rw [inv_inv]
  have eq (t : S) : supS E 4 (.inf g) (L t) = supS E 4 w t := by
    have hg : wact (.inf g) g⁻¹ = w :=
      congrArg World.inf (mul_inv_cancel g)
    exact (supS_conj ..).trans (by rw [hg])
  refine ⟨L s,(eq s).trans hs,fun P => ?_⟩
  obtain ⟨u,v,hu,hv,hz⟩ := h (E.auto g P)
  refine ⟨L u,L v,?_,by rw [e,hv,map_zero],fun z h' => ?_⟩
  · ext; simp [e,hu]
  rw [show L u + _ = L (u+z • v) by ext; simp [e], eq]
  exact hz z h'

end OAI.NumberTheory.BSD.AG.Peak
