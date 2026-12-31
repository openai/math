module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Profile
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Complete directions for the two homogeneous profiles

At the center of the negative cone there are two spatially opposite
null directions with a complete side. For the linear profile, one is the
past ray parallel to the level set. The other approaches a zero in the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

def past : Set X := {x | (Cone.minkowski 4).time (-x)}

def base : X := -vertical

lemma base_mem : base ∈ past := show (Cone.minkowski 4).time (- -vertical) by
  rw [neg_neg]
  exact vertical_time

lemma open_past : IsOpen past :=
  (Cone.good_minkowski 4).isOpen_time.preimage continuous_neg

lemma convex_past : Convex ℝ past := (Cone.good_minkowski 4).convex_time.neg

lemma smul_past {r : ℝ} (hr : 0 < r) : MapsTo (fun x => r • x) past past :=
  fun x hx => show (Cone.minkowski 4).time (-(r • x)) from
    smul_neg r x ▸ (Cone.good_minkowski 4).time_smul hr hx

lemma vertical_zero : vertical 0 = 1 := Pi.single_eq_same ..

lemma bil_vertical (v : X) : bil (eta 4) vertical v = -v 0 := bil_eta_single_zero v

namespace Tested
open scoped SmoothBranching.RealArith

variable {S : Set X} {x k : X} {q : Coeff}

private def Kills (B : Matrix4) (S : Set X) (x : X) (q : Coeff) :=
  ∀ γ v a, Ray S (Flight q) γ v a → γ 0 = x → B *ᵥ v 0 = 0

variable {B : Matrix4}

/-- Explicit affine parameter. -/
private lemma kill (h : Kills B S x q)
    (c : ℝ) (hc : 0 ≤ c) (hk : bil (eta 4) k k = 0)
    (line : ∀ t : ℝ, Q q (x + t • k) = Q q x * (1 - c*t))
    (stay : ∀ t : ℝ, 0 ≤ t → c*t < 1 → x + t • k ∈ S) :
    B *ᵥ k = 0 := by
  let d (t : ℝ) := 1 + c*t
  let r t := t / d t
  let γ t := x + r t • k
  let v t := (1 / d t ^ 2) • k
  let a t := (-2*c / d t ^ 3) • k
  have z : v 0 = k := by simp [v,d]
  rw [← z]
  refine h γ v a ?_ (by simp [γ,r])
  intro t ht
  have p : 0 < d t := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc ht)
  have dd : HasDerivAt d c t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).const_add 1)
  have dr : HasDerivAt r (1 / d t ^ 2) t := by
    have hd : 1 * d t - t * c = 1 := by unfold d; rarith
    simpa only [hd] using! (hasDerivAt_id' t).div dd p.ne'
  have dg : HasDerivAt γ (v t) t := (dr.smul_const k).const_add x
  refine ⟨stay _ (div_nonneg ht p.le) ?_, dg, ?_, ?_, ?_⟩
  · unfold r
    rw [← mul_div_assoc,(div_lt_one p)]
    exact lt_add_of_pos_left _ one_pos
  · have e := (hasDerivAt_const t 1).div (dd.pow 2) (pow_ne_zero _ p.ne')
    have dv : HasDerivAt (fun u => 1 / d u ^ 2) (-2*c / d t ^ 3) t := by
      convert! e using 1
      dsimp only [Pi.pow_apply]
      field_simp
      ring
    exact dv.smul_const k
  · unfold v; rw [bil_smul_smul,hk,mul_zero]
  · have grad := ((Q_contDiff q 1).differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t dg
    rw [show Q q ∘ γ = (fun u => Q q x * (1 - c * r u)) from funext fun _ => line _] at grad
    rw [grad.unique (((dr.const_mul c).const_sub 1).const_mul _)]
    unfold γ v a
    rw [line,smul_smul,smul_smul]
    congr 1
    unfold r
    field_simp
    unfold d
    ring

private def UnitDirection (k : X) := bil (eta 4) k k = 0 ∧ k 0 = 1

private lemma exists_unit : ∃ k, UnitDirection k := by
  refine ⟨tx 1 (Pi.single 0 1), ?_, tx_zero ..⟩
  rw [bil_eta_tx, single_one_dotProduct,Pi.single_eq_same,one_mul,neg_add_cancel]

private def opp (k : X) := (2:ℝ) • vertical - k

private lemma opp_unit (h : UnitDirection k) : UnitDirection (opp k) := by
  unfold opp
  constructor
  · rw [bil_sub_self (isSymm_eta _),bil_smul_smul,bil_smul_left,bil_vertical,
      bil_vertical,h.1,h.2,vertical_zero]
    norm_num
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vertical_zero,h.2]
    norm_num

private lemma in_past (h : UnitDirection k) {t : ℝ} (ht : 2*t < 1) :
    base + t • k ∈ past := by
  refine Cone.minkowski_time.mpr ⟨?_,?_⟩
  · rw [bil_neg_neg,bil_add_self (isSymm_eta _),base,bil_neg_neg,bil_neg_left,
      bil_smul_right,bil_smul_smul,bil_vertical,bil_vertical,h.1,h.2,vertical_zero]
    linarith only [ht]
  · rw [base,Pi.neg_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,vertical_zero,h.2]
    linarith only [ht]

private lemma pair (p : Points B) (h : B *ᵥ k = 0) (h' : B *ᵥ opp k = 0) : B = 0 := by
  rw [opp,mulVec_sub,mulVec_smul,h,sub_zero] at h'
  by_contra n
  have z := p n
  rw [(smul_eq_zero.mp h').resolve_left two_ne_zero] at z
  exact lt_irrefl (0:ℝ) z

private lemma backwards (h : Kills B S x q) (hk : UnitDirection k)
    (line : ∀ t : ℝ, Q q (x + t • k) = Q q x)
    (stay : ∀ t : ℝ, t ≤ 0 → x + t • k ∈ S) : B *ᵥ k = 0 := by
  rw [← neg_eq_zero, ← mulVec_neg]
  refine kill h 0 le_rfl (by rw [bil_neg_neg,hk.1]) ?_ ?_
  · intro t
    rw [smul_neg,← neg_smul,line,zero_mul,sub_zero,mul_one]
  · intro t ht _
    rw [smul_neg,← neg_smul]
    exact stay _ (neg_nonpos.mpr ht)

private lemma constant (hc : Constant q)
    (stay : ∀ k, UnitDirection k → ∀ t : ℝ, t ≤ 0 → x + t • k ∈ S) :
    Tested S x q := by
  intro B p h
  have one k (hk : UnitDirection k) :=
    backwards h hk (fun _ => (hc.value _).trans (hc.value _).symm) (stay k hk)
  obtain ⟨k,hk⟩ := exists_unit
  exact pair p (one k hk) (one _ (opp_unit hk))

theorem all_space (hc : Constant q) : Tested univ 0 q := constant hc fun _ _ _ _ => trivial

private lemma special (lin : LinearQ q) (hp : 0 < Q q base) (sharp : Sharp q) :
    ∃ k, UnitDirection k ∧ q.2.1 ⬝ᵥ k = 0 := by
  rw [lin.value, base, dotProduct_neg, vertical, dotProduct_single_one] at hp
  have z := sharp lin.2
  refine ⟨(-q.2.1 0)⁻¹ • ((eta 4)⁻¹ *ᵥ q.2.1), ⟨?_,?_⟩, ?_⟩
  · rw [bil_smul_smul,bil_raise (isSymm_eta _) (lorentz_eta _).det_ne,inv_eta,z,mul_zero]
  · rw [Pi.smul_apply,smul_eq_mul,inv_eta,eta_mulVec_apply,ite_eq_left rfl,inv_mul_cancel₀ hp.ne']
  · rw [inv_eta,dotProduct_smul, ← bil,z,smul_zero]

theorem homogeneous (pos : Positive past q) (sharp : Sharp q)
    (shape : Constant q ∨ LinearQ q) : Tested past base q := by
  have stay k (hk : UnitDirection k) (t : ℝ) (ht : t ≤ 0) : base + t • k ∈ past :=
    in_past hk ((mul_nonpos_of_nonneg_of_nonpos zero_le_two ht).trans_lt one_pos)
  rcases shape with hc|lin
  · exact constant hc stay
  intro B p h
  obtain ⟨k,hk,z⟩ := special lin (pos _ base_mem) sharp
  refine pair p (backwards h hk ?_ (stay k hk))
    (kill h 2 zero_le_two (opp_unit hk).1 ?_ fun _ _ ht => in_past (opp_unit hk) ht)
  · intro t
    rw [lin.value,lin.value,dotProduct_add,dotProduct_smul,z,smul_zero,add_zero]
  · intro t
    rw [lin.value,lin.value,dotProduct_add,dotProduct_smul,opp,dotProduct_sub,dotProduct_smul,
      z,base,dotProduct_neg,smul_eq_mul,smul_eq_mul]
    rarith

end Tested

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
