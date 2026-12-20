module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Spread
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Mono
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selecting an interpolating tuple
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG AG.Space Matrix

private theorem select_samples {k : Type} [Field k]
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : Type}
    (f : S → ι → k) (h : ∀ v : ι → k, (∀ s, v ⬝ᵥ f s = 0) → v = 0) :
    ∃ a : ι → S, (Matrix.of fun i => f (a i)).det ≠ 0 := by
  have go (t : Finset ι) : ∃ M : Matrix ι ι k, M.det ≠ 0 ∧ ∀ i ∈ t, M i ∈ Set.range f := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨M,hm,hf⟩ := ih
      have hu (r : ι → k) : (M.updateRow i r).det = Mᵀ.adjugate i ⬝ᵥ r := by
        rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]
        rfl
      obtain ⟨s,hs⟩ : ∃ s, Mᵀ.adjugate i ⬝ᵥ f s ≠ 0 := by
        by_contra! e
        have e' := hu (M i)
        rw [updateRow_eq_self, h _ e, zero_dotProduct] at e'
        exact hm e'
      refine ⟨M.updateRow i (f s), (hu _).trans_ne hs, ?_⟩
      intro j hj
      by_cases hji : j = i
      · rw [hji, updateRow_self]
        exact Set.mem_range_self _
      rw [updateRow_ne hji]
      exact hf j (by simpa [hji] using hj)
  obtain ⟨M,hm,hf⟩ := go Finset.univ
  choose a ha using fun i => hf i (Finset.mem_univ i)
  have e : Matrix.of (fun i => f (a i)) = M := Matrix.ext fun i => congrFun (ha i)
  exact ⟨a, by rw [e]; exact hm⟩

variable {A : Type} [CommRing A] [IsLocalRing A] (E : Curve) {n : ℕ}

private theorem eval_combo {B : Type} [CommRing B] [IsLocalRing B] (φ : A →+* B)
    (x : E.X A (.self A)) (c : Pole n → B) :
    ((∑ p, c p • E.mono B p) ((E.X A).mapValue φ x) : B) =
      (n • E.theta A).mapAct φ x * (c ⬝ᵥ fun p => φ (E.mono A p x)) := by
  rw [Fn.sum_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fn.smul_apply, ← extend_mono E φ, Line.extend_mapValue (E.mono_mem A p)]
  exact mul_left_comm (c p) _ _

private theorem combo_mem {B : Type} [CommRing B] (c : Pole n → B) :
    (∑ p, c p • E.mono B p) ∈ (n • E.theta B).sects :=
  Submodule.sum_mem _ (fun p _ => Submodule.smul_of_tower_mem _ _ (E.mono_mem B p))

open IsLocalRing

private theorem exists_eval (hd : (E.X A).Dense Set.univ) (n : ℕ) :
    ∃ x : Pole n → E.X A (.self A),
      IsUnit (Matrix.of (fun i p => E.mono A p (x i)) : Matrix (Pole n) (Pole n) A) := by
  let φ := residue A
  obtain ⟨x,hx⟩ := select_samples
    (fun (x : E.X A (.self A)) (p : Pole n) => φ (E.mono A p x)) (by
      intro c h
      apply funext
      apply Fintype.linearIndependent_iff.mp (E.mono_linearIndependent _ n)
      apply (hd.base φ).eq_zero_value (combo_mem E c)
      rintro _ ⟨p,-,rfl⟩
      rw [← mapValue_value, eval_combo, h, mul_zero])
  refine ⟨x, (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_map_iff φ _).mp ?_)⟩
  rw [RingHom.map_det]
  exact hx.isUnit

/-- Get a unary interpolation grid of base-valued points. -/
theorem exists_eval_grid {K : Type} [Field K] (hd : (E.X A).Dense Set.univ) (φ : A →+* K)
    (n : ℕ) :
    ∃ x : Pole n → E.X A (.self A),
      Function.Surjective (fun s : (n • E.theta A).sects => fun i => s.val (x i)) ∧
      Function.Injective (fun s : (n • E.theta K).sects =>
        fun i => s.val ((E.X A).mapValue φ (x i))) := by
  obtain ⟨x,hx⟩ := exists_eval E hd n
  refine ⟨x, ?_, ?_⟩
  · intro v
    obtain ⟨c,hc⟩ := mulVec_surjective_iff_isUnit.mpr hx v
    refine ⟨⟨_,combo_mem E c⟩, funext fun i => ?_⟩
    change (∑ p, c p • E.mono A p) (x i) = _
    rw [Fn.sum_apply, ← hc]
    exact Finset.sum_congr rfl fun p _ => mul_comm (c p) _
  · rintro ⟨s,hs⟩ ⟨t,ht⟩ e
    obtain ⟨a,rfl⟩ := E.mono_expansion K hs
    obtain ⟨b,rfl⟩ := E.mono_expansion K ht
    suffices a = b by subst b; rfl
    apply mulVec_injective_iff_isUnit.mpr (hx.map φ.mapMatrix)
    funext i
    have ee : (∑ p, a p • E.mono K p) ((E.X A).mapValue φ (x i)) =
        (∑ p, b p • E.mono K p) ((E.X A).mapValue φ (x i)) := congrFun e i
    rw [eval_combo, eval_combo, dotProduct_comm a, dotProduct_comm b] at ee
    exact (Units.isUnit _).mul_left_cancel ee

end OAI.NumberTheory.BSD.RADCOM.Curve

namespace OAI.NumberTheory.BSD.RADCOM.AG.Line
open Space

/-- Spread via an interpolating tuple. -/
theorem Spread.of_eval {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {X : Space A} {L : Line X} {φ : A →+* B} {ι : Type} (x : ι → X (.self A))
    (hs : Function.Surjective (fun t : L.sects => fun i => t.val (x i)))
    (hi : Function.Injective (fun t : (L.base φ).sects => fun i => t.val (X.mapValue φ (x i)))) :
    L.Spread φ := by
  intro s hm ho
  choose a ha using fun i => ho (x i)
  obtain ⟨⟨t,ht⟩,et⟩ := hs a
  refine ⟨t,ht, congrArg Subtype.val (show (⟨_,L.extend_mem φ ht⟩ : (L.base φ).sects) = ⟨s,hm⟩ from
    hi (funext fun i => ?_))⟩
  dsimp only
  rw [extend_mapValue ht, ha, ← et]

end OAI.NumberTheory.BSD.RADCOM.AG.Line

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG

theorem spread_nsmul_theta (E : Curve) {A K : Type} [CommRing A] [IsLocalRing A] [Field K]
    (hd : (E.X A).Dense Set.univ) (φ : A →+* K) (n : ℕ) :
    (n • E.theta A).Spread φ := by
  obtain ⟨x,hs,hi⟩ := E.exists_eval_grid hd φ n
  apply Line.Spread.of_eval x hs
  rw [Line.base_nsmul]
  exact hi

end OAI.NumberTheory.BSD.RADCOM.Curve
