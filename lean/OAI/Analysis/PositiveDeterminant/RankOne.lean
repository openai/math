import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Rank-one updates yield an induction principle for real endomorphisms of positive determinant.
-/

namespace OAI.Analysis.PositiveDeterminant

open Set Filter _root_.Topology Function
open scoped unitInterval
noncomputable section

abbrev Endo (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E

abbrev Covector (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def rankOneUpdate (F : Covector E) (v : E) : Endo E :=
  LinearMap.id + (LinearMap.toSpanSingleton ℝ E v) ∘ₗ F

lemma det_rankOneUpdate (F : Covector E) (v : E) : LinearMap.det (rankOneUpdate F v) = 1 + F v := by
  let G := LinearMap.toSpanSingleton ℝ E v
  let b := Module.finBasis ℝ E
  let a := Module.finBasis ℝ ℝ
  rw [←LinearMap.det_toMatrix b, rankOneUpdate, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp _ a _, Matrix.det_one_add_mul_comm,
    ←LinearMap.toMatrix_comp, ←LinearMap.toMatrix_id a, ←map_add, LinearMap.det_toMatrix]
  have h : LinearMap.id + F ∘ₗ G = (1+F v) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change  x + F (x • v) = _*x
    rw [map_smul]; ring
  rw [h, LinearMap.det_smul];simp

omit [FiniteDimensional ℝ E] in
lemma rankOneUpdate_apply {F : Covector E} {v x} : rankOneUpdate F v x = x+F x • v := rfl

private lemma exists_covector_vanishing (W : Submodule ℝ E) (v) (n : v ∉ W) :
    ∃ F : Covector E, W ≤ LinearMap.ker F ∧ F v = 1 := by
  classical

  let b := Module.finBasis ℝ (E ⧸ W)
  let h := b.equivFun
  have p : h (W.mkQ v) ≠ 0 :=
    mt (fun u => (Submodule.Quotient.mk_eq_zero W).mp (h.injective (u.trans (map_zero h).symm))) n
  obtain ⟨i, r⟩ := Function.ne_iff.mp p
  refine ⟨(h (W.mkQ v) i)⁻¹ • ((LinearMap.proj i) ∘ₗ h.toLinearMap ∘ₗ W.mkQ),
      fun x j => LinearMap.mem_ker.mpr ?_, ?_⟩
  · have z : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr j
    simp [z]
  exact inv_mul_cancel₀ (show _ ≠ 0 from r)

open LinearMap
variable {P : Endo E →Prop} (one : P LinearMap.id)
    (s : ∀ T : Endo E, 0 < LinearMap.det T → ∀ F v, 0 < 1 + F v → P (rankOneUpdate F v ∘ₗ T) → P T)

private def FixesSubspace (T : Endo E) (W : Submodule ℝ E) := ∀ x ∈ W, T x = x

include one s
private lemma induction_on_fixed_subspace (W : Submodule ℝ E) :
    ∀ T : Endo E, 0 < LinearMap.det T→ FixesSubspace T W→ P T := by
  classical
  induction W using ((inferInstance : IsNoetherian ℝ E).wf).induction with
  | ind W ih =>
    intro T u q
    by_cases w : W=⊤
    · subst W
      exact (show T = LinearMap.id from LinearMap.ext (fun x => q x trivial)).symm ▸ one

    obtain ⟨v, v'⟩ : ∃ v, v ∉ W := by
      exact not_forall.mp (mt (fun a => top_unique (fun x _ => a x)) w)

    have j (T : Endo E) (u : 0 < LinearMap.det T) (q : FixesSubspace T W) (r : T v = v) : P T := by
      let E := LinearMap.ker (T-LinearMap.id)
      have i : W ≤ E := fun x p => mem_ker.mpr (sub_eq_zero.mpr (q _ p))
      have k : v ∈ E := mem_ker.mpr (sub_eq_zero.mpr r)
      exact ih E (lt_of_le_of_ne i (mt (fun e => e ▸ k) v')) T u (fun x p => sub_eq_zero.mp
          (mem_ker.mp p))
    have fix_step {F : Covector E} (h : W ≤ ker F) (y) : FixesSubspace (rankOneUpdate F y) W :=
      fun x p=> by rw [rankOneUpdate_apply,mem_ker.mp (h p),zero_smul,add_zero]

    have go (T : Endo E) (u : 0 < LinearMap.det T) (q : FixesSubspace T W) (F : Covector E)
        (h : W ≤ ker F) (i : 0 < F (T v)) (y) (a : 0 < F y) :
        ∃ T' : Endo E, 0 < LinearMap.det T' ∧ FixesSubspace T' W ∧ T' v = y ∧ (P T'→P T) := by
      let x := (F (T v))⁻¹ • (y-T v)
      have b:T v+ F (T v)•x=y := by unfold x; rw [smul_inv_smul₀ i.ne',add_sub_cancel]
      have p : 0 < 1+F x := by
        apply pos_of_mul_pos_right _ i.le
        rw [←b, map_add, map_smul, smul_eq_mul] at a
        nlinarith

      refine ⟨_, ?_, ?_, ?_, s T u F x p⟩
      · rw [det_comp, det_rankOneUpdate]; exact mul_pos p u
      · intro z i; rw[LinearMap.comp_apply, q _ i]; exact fix_step h _ _ i
      exact b

    obtain ⟨f, d, g⟩ := exists_covector_vanishing W v v'
    by_cases a : W = ker f
    · have t : T = rankOneUpdate f (T v-v) := by
        refine LinearMap.ext fun x => ?_
        have r:x - f x • v ∈ W := by rw [a]; simp[g]
        have l := q _ r; rw [map_sub, map_smul] at l
        rw [rankOneUpdate_apply, smul_sub]; exact (by rw [←sub_add_cancel (T x) (f x•T v), l];abel)
      have l : 0 < f (T v) := by
        have p : LinearMap.det T = 1+ (f (T v)-1) :=
          (congrArg (fun a : Endo E => LinearMap.det a) t).trans ((det_rankOneUpdate ..).trans
              (by rw [map_sub, g]))
        linarith
      obtain ⟨A, b, c, h, m⟩ := go T u q f d l v (g ▸ zero_lt_one)
      exact m (j _ b c h)

    have w : T v ∉ W := by
      intro h
      have i : Injective T :=
        LinearMap.coe_equivOfIsUnitDet (f := T) (isUnit_iff_ne_zero.mpr u.ne') ▸
          LinearEquiv.injective _
      exact v' (i (q _ h) ▸ h)
    obtain ⟨e, h, p⟩ := exists_covector_vanishing W (T v) w
    obtain ⟨z, k, l⟩ :=
      (Set.not_subset (s := ((ker f) : Set E)) (t := (W : Set E))).mp (mt (fun i => d.antisymm i) a)
    obtain ⟨F, s', y, o⟩ : ∃ F : Covector E, W ≤ ker F ∧ 0 < F (T v) ∧ F z ≠ 0 := by

      by_cases i : e z ≠ 0
      · exact ⟨e, h, p.symm ▸ zero_lt_one, i⟩
      obtain ⟨L, i', b⟩ := exists_covector_vanishing W z l
      refine ⟨e + L - L (T v) • e, fun x p => mem_ker.mpr ?_, ?_, ?_⟩
      · simp [mem_ker.mp (i' p), mem_ker.mp (h p)]
      · simp [p]
      simp [not_not.mp i, b]

    let x := v + ((1-F v)/F z) • z
    obtain ⟨A, b, c, k', m⟩ := go T u q F s' y x (by
      unfold x; rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ o]; linarith)
    have g' : 0<f (A v):= by rw [k']; unfold x; rw [map_add,map_smul,g,mem_ker.mp k];simp
    obtain ⟨B, d, e, h, w⟩ := go A b c f d g' v (g ▸ zero_lt_one)
    exact m (w (j _ d e h))

lemma induction_of_pos (T : Endo E) (u : 0 < LinearMap.det T) : P T :=
  induction_on_fixed_subspace one s ⊥ T u (fun x p => by simp [show x = 0 from p])

end

end OAI.Analysis.PositiveDeterminant
