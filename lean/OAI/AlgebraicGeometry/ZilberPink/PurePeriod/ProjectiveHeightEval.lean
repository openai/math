module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeightPoly
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
import Mathlib.Data.Finsupp.Encodable
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Countable
import OAI.AlgebraicGeometry.ZilberPink.AG.QSupport
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Log bounds via height
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}
variable [Finite ι]

open MvPolynomial Real

lemma eval_bound (p : MvPolynomial ι qbar) :
    ∃ C, ∀ v, Arith.height (eval v p) ≤ C * (1 + affineHeight v) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Arith.height a,fun v => by rw [eval_C]; nlinarith [height_nonneg a, affineHeight_nonneg v]⟩
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨C+D+log 2,fun v => ?_⟩
    rw [map_add]
    apply (height_add_le ..).trans
    nlinarith [hC v,hD v, log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), affineHeight_nonneg v]
  | mul_X p i hp =>
    obtain ⟨C,hC⟩ := hp
    refine ⟨C+1,fun v => ?_⟩
    rw [map_mul,eval_X]
    apply (height_mul_le ..).trans
    linarith [hC v, height_le_affineHeight (finite_range v) i]

lemma eval_log_bound (p : MvPolynomial ι qbar) (D : ℕ) :
    ∃ B, ∀ v, jointDegree v ≤ D →
      |log ‖aeval (inflate v) p‖| ≤ B * (1 + affineHeight v) := by
  obtain ⟨C,h⟩ := eval_bound p
  let c j := p.coeff j
  refine ⟨((D * jointDegree c : ℕ) : ℝ) * C,fun v hv => ?_⟩
  let w := Sum.elim v c
  have d : (minpoly ℚ (eval v p)).natDegree ≤ D * jointDegree c := by
    rw [← jointDegree_const (ι := Unit)]
    refine (jointDegree_mono (finiteRange_sumElim (finite_range v) (finiteRange_mvCoeff p))
      (fun _ => ?_)).trans ((jointDegree_sumElim_le ..).trans (Nat.mul_le_mul_right _ hv))
    exact eval_mem (fun i _ => mem_jointField w (.inr i)) (fun i => mem_jointField w (.inl i))
  change |log ‖aeval (algebraMap qbar ℂ ∘ v) p‖| ≤ _
  rw [aeval_algebraMap_apply,aeval_eq_eval,mul_assoc]
  exact (abs_log_norm_map_le ..).trans
    (mul_le_mul (Nat.cast_le.mpr d) (h v) (height_nonneg _) (by positivity))

variable {X : Type} [Var X]

lemma subcover {S : Set X} (hs : ZK S) {A : Type} [Countable A] (s : A → Set X)
    (hk : ∀ i, ZK (s i)) (h : ∀ x ∈ S, ∃ i, x ∈ s i) :
    ∃ t : Finset A, ∀ x ∈ S, ∃ i ∈ t, x ∈ s i := by
  classical
  let b (t : Finset A) := S \ ⋃ i : t, s i
  have anti : Antitone b := fun t u ht =>
    sdiff_subset_sdiff_right (iUnion_subset fun i => subset_iUnion (fun i : u => s i)
      ⟨_,ht i.property⟩)
  by_contra! n
  obtain ⟨x,hx⟩ := exists_forall_mem_zk b
    (fun t => hs.sdiff (zk_iUnion fun _ => hk _))
    (fun t => by
      obtain ⟨x,hx,k⟩ := n t
      exact ⟨x,hx,fun m => by obtain ⟨i,hi⟩ := mem_iUnion.mp m; exact k _ i.property hi⟩)
    anti.directed_ge
  obtain ⟨i,hi⟩ := h x (hx ∅).1
  exact (hx {i}).2 (mem_iUnion.mpr ⟨⟨i,by simp⟩,hi⟩)

lemma fld_log_bound {f : X → ι → ℂ} {g : X → ℂ} {S : Set X} (hs : ZK S)
    (hf : Morph f) (hg : Morph g) (h : ∀ x ∈ S, g x ∈ fld (f x)) (D : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ S, ∀ v, jointDegree v ≤ D → inflate v = f x →
      |log ‖g x‖| ≤ B * (1 + affineHeight v) := by
  have qc := countable_qbar
  have : Countable (MvPolynomial ι qbar) :=
    AddMonoidAlgebra.coeff_injective.countable
  let s (r : MvPolynomial ι qbar × MvPolynomial ι qbar) :=
    {x | g x * aeval (f x) r.2 = aeval (f x) r.1 ∧ aeval (f x) r.2 ≠ 0}
  obtain ⟨t,ht⟩ := subcover hs s
    (fun r => by
      have e := Morph.aeval hf.apply r.2
      exact (zc_eq (hg.mul e) (Morph.aeval hf.apply r.1)).zk.inter
        (zc_eq e (.const 0)).zk.compl)
    (fun x hx => by
      have e := h x hx
      rw [fld_vec, IntermediateField.mem_adjoin_range_iff] at e
      obtain ⟨p,q,r⟩ := e
      by_cases n : aeval (f x) q = 0
      · exact ⟨(0,1),by simp [s,r,n]⟩
      · exact ⟨(p,q),(eq_div_iff n).mp r,n⟩)
  choose C hC using fun p : MvPolynomial ι qbar => eval_log_bound p D
  obtain ⟨B,hB⟩ := (t.finite_toSet.image (fun r => C r.1 + C r.2)).bddAbove
  refine ⟨max B 0,le_max_right ..,fun x hx v hv e => ?_⟩
  have hn := affineHeight_nonneg v
  by_cases n : g x = 0
  · simp only [n,norm_zero,log_zero,abs_zero]; positivity
  obtain ⟨r,hr,w,m⟩ := ht x hx
  rw [← e] at w m
  replace w := congrArg (fun a => log ‖a‖) w
  simp only [norm_mul,log_mul (norm_ne_zero_iff.mpr n) (norm_ne_zero_iff.mpr m)] at w
  rw [eq_sub_of_add_eq w]
  refine (abs_sub ..).trans ((add_le_add (hC _ _ hv) (hC _ _ hv)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((hB ⟨r,hr,rfl⟩).trans (le_max_left ..)) (by positivity)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
