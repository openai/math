module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymmetricPower
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility

/-!
# Monodromy of binary symmetric powers

A transvection acts by a single Jordan block. A second shift moving its
fixed line rules out each proper nonzero invariant subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open FlagGeneration.CurveDetection BinarySym Modularity.Pat

variable {m : ℕ}

private lemma segment {N : DP.MatDP m ℂ}
    (diag : ∀ i j, j ≤ i → N i j = 0)
    (hn : ∀ i j : Fin (m+1), i.val + 1 = j.val → N i j ≠ 0)
    (W : Submodule ℂ (Fin (m+1) → ℂ)) (s : ∀ v ∈ W, N *ᵥ v ∈ W)
    (j : Fin (m+1)) (v : Fin (m+1) → ℂ) (hv : v ∈ W) (h : v j ≠ 0)
    (tail : ∀ k, j < k → v k = 0)
    (w : Fin (m+1) → ℂ) (t : ∀ k, j < k → w k = 0) :
    w ∈ W := by
  induction j using WellFoundedLT.induction generalizing v w with
  | ind j ih =>
    have kill (k : Fin (m+1)) (hk : j ≤ k) : (w - (w j / v j) • v) k = 0 := by
      rcases hk.eq_or_lt with rfl|hk
      · simp [h]
      · simp [t k hk, tail k hk]
    apply (W.sub_mem_iff_left (W.smul_mem (w j / v j) hv)).mp
    by_cases hz : j = 0
    · rw [show w - (w j / v j) • v = 0 from funext (fun k => kill _ (by simp [hz]))]
      exact W.zero_mem
    have : j.val ≠ 0 := fun h => hz (Fin.ext h)
    obtain ⟨i,e⟩ : ∃ i : Fin (m+1), i.val + 1 = j.val :=
      ⟨⟨j.val - 1, by omega⟩, by dsimp; omega⟩
    have eval (k : Fin (m+1)) (hk : i ≤ k) : (N *ᵥ v) k = N k j * v j := by
      apply Fintype.sum_eq_single j
      intro l ne
      change N k l * v l = 0
      rcases lt_or_gt_of_ne ne with lk|lk
      · rw [diag k l (by omega), zero_mul]
      · rw [tail l lk, mul_zero]
    refine ih i (by omega) _ (s v hv) ?_ (fun k hk => ?_) _ (fun k hk => kill k (by omega))
    · rw [eval i le_rfl]
      exact mul_ne_zero (hn i j e) h
    · rw [eval k hk.le, diag k j (by omega), zero_mul]

private def u : DP.Mat ℂ := !![1,1;0,1]

private lemma rich_in_basis (W : Submodule ℂ (Fin (m+1) → ℂ))
    (s : ∀ v ∈ W, DP.mat m u *ᵥ v ∈ W)
    (g : DP.Mat ℂ) (hg : ∀ v ∈ W, DP.mat m g *ᵥ v ∈ W) (ne : g 1 0 ≠ 0) :
    W = ⊥ ∨ W = ⊤ := by
  let N := DP.mat m u - 1
  have d i j (h : j ≤ i) : N i j = 0 := by
    simp only [N, Matrix.sub_apply,
      DP.mat_upper (show u 1 0 = 0 from rfl) h, Matrix.one_apply]
    simp [u, eq_comm]
  have p (i j : Fin (m+1)) (e : i.val + 1 = j.val) : N i j ≠ 0 := by
    have ine : i ≠ j := by omega
    have e' : j.val = 1 + i.val := by omega
    simp [N, ine, DP.mat, DP.pure, u, e',
      Polynomial.coeff_mul_X_pow, Polynomial.coeff_one_add_X_pow]
    exact_mod_cast (by omega : m - i.val ≠ 0)
  have s' v (h : v ∈ W) : N *ᵥ v ∈ W := by
    simpa only [N, sub_mulVec, one_mulVec] using W.sub_mem (s v h) h
  apply or_iff_not_imp_left.mpr
  intro nw
  obtain ⟨v,hv,vne⟩ := (Submodule.ne_bot_iff _).mp nw
  obtain ⟨j,hj,max⟩ := Finset.exists_max_image ({k | v k ≠ 0}) id (by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp vne
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj max
  have first : Pi.single (0 : Fin (m+1)) 1 ∈ W := by
    refine segment d p W s' j v hv hj
      (fun k hk => Classical.byContradiction fun h => hk.not_ge (max k h)) _ ?_
    intro k hk
    simp [show k ≠ 0 from ((Fin.zero_le _).trans_lt hk).ne']
  apply top_unique
  intro w _
  refine segment d p W s' (Fin.last m) _ (hg _ first) ?_
    (fun k hk => False.elim (hk.not_ge (Fin.le_last _))) w
    (fun k hk => False.elim (hk.not_ge (Fin.le_last _)))
  simp [DP.mat, DP.pure, Polynomial.coeff_zero_eq_eval_zero, ne]

variable {H : Hall}

theorem HasTransverseShifts.rich {V : ArithmeticSystem 2 H (Fin 2)} (h : HasTransverseShifts V) (m : ℕ) :
    Rich (arithmeticSystem m V) := by
  obtain ⟨g,⟨s,t,e,u'⟩,p,q,f,ne⟩ := h
  rw [rich_irreducible_iff]
  intro R a
  let W := R.comap ((gl m g).val.mulVecLin)
  have stable (x y z) : ∀ v ∈ W,
      DP.mat m ((g⁻¹).val * (V.shift x y z).val.map (algebraMap ℚ ℂ) * g.val) *ᵥ v ∈ W := by
    intro v hv
    apply Submodule.mem_comap.mpr
    change (DP.mat m g.val *ᵥ _ *ᵥ v) ∈ R
    rw [mulVec_mulVec, ← DP.mat_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
      DP.mat_mul, DP.mat_map, ← mulVec_mulVec]
    exact a x y z _ hv
  have hu := stable s t e
  rw [u'] at hu
  rcases rich_in_basis W hu _ (stable p q f) ne with hw|hw
  · left
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := mat_surj (gl m g).isUnit x
    have hv : v ∈ W := hx
    rw [hw, Submodule.mem_bot] at hv
    simp [hv]
  · right
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := mat_surj (gl m g).isUnit x
    change v ∈ W
    rw [hw]
    exact Submodule.mem_top

theorem LegendreFamily.Spec.rich {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (LegendreFamily.line E).H (Fin 2)} (h : LegendreFamily.Spec V) (m : ℕ) :
    Rich (V.sym m).toArithmeticSystem :=
  h.crossed.rich m

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
