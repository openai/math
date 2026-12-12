module

public import Mathlib.RingTheory.Nilpotent.Exp
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.ResidueLine
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.FilteredComparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Logarithms
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GraphClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Logarithmic graph filtrations
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

open ResidueLines IsNilpotent
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)
variable {I : Type} [DecidableEq I] [Fintype I]

section
variable {K : Type} [Field K]

def bias (t : K) (v : Unit ⊕ Unit → K) : Unit ⊕ Unit → K :=
  Sum.elim (fun _ => v (.inl ())) (fun _ => v (.inr ()) - t * v (.inl ()))

lemma bias_mem (t : K⟦X⟧) (v) (n : ℕ) (i : ℤ) :
    bias (t : K⸨X⸩) v ∈ (ModuleFlag.jump (-(n : ℤ))).plus (ModuleFlag.jump (-(n+1))) i ↔
      v ∈ (ModuleFlag.graph t).shift (-(n+1)) i := by
  rw [ModuleFlag.mem_plus,ModuleFlag.jump,ModuleFlag.jump,ModuleFlag.shift]
  rcases lt_trichotomy (i - -(n+1)) 1 with h|h|h
  · rw [ModuleFlag.graph_top _ (show i - -(n+1) ≤ 0 by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  · rw [h, ModuleFlag.mem_graph, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp [funext_iff,bias,sub_eq_zero]
  · rw [ModuleFlag.graph_bot _ h, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [funext_iff, Sum.forall, bias, sub_eq_zero]
    by_cases w : v (.inl ()) = 0 <;> simp [w]
    exact ⟨fun h _ => h, fun h => h ()⟩

variable [CharZero K]

lemma residuePair_exp {C : Matrix I I K} {n : ℕ} (z : C^(n+1+1) = 0) (t : K) (v) :
    (exp (t • C) ⊗ₖ (1 : Matrix I I K)) *ᵥ (pair C n *ᵥ bias t v) =
      pair C n *ᵥ v := by
  rw [pair_apply, pair_apply]
  nth_rw 1 [← transpose_transpose (exp _)]
  rw [kronecker_mulVec_vec, Matrix.one_mul, ← transpose_mul]
  congr 2
  rw [transpose_transpose]
  have hc : IsNilpotent (t • C) := (show IsNilpotent C from ⟨_,z⟩).smul t
  rw [← smul_eq_mul, exp_smul_eq_sum (k := 2) _ hc]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
      Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_zero,pow_one,bias,
      Sum.elim_inl,Sum.elim_inr]
    rw [smul_eq_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        ← pow_succ', ← pow_succ', z, smul_zero, add_zero, smul_smul, sub_smul]
    abel
  · rw [smul_pow, smul_eq_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, ← pow_add, ← pow_add,
      pow_eq_zero_of_le (show n+1+1 ≤ 2+n by omega) z,
      pow_eq_zero_of_le (show n+1+1 ≤ 2+(n+1) by omega) z]
    simp

lemma residuePair_graph {C : Matrix I I K⸨X⸩} {n : ℕ} (z : C^(n+1+1) = 0)
    {F G : ModuleFlag K⸨X⸩ I}
    (e : (F.tensor G).comap (pair C n) =
      (ModuleFlag.jump (-(n : ℤ))).plus (ModuleFlag.jump (-(n+1))))
    (t : K⟦X⟧) :
    ((F.map (exp ((t : K⸨X⸩) • C))).tensor G).comap (pair C n) =
      (ModuleFlag.graph t).shift (-(n+1)) := by
  rw [← ModuleFlag.map_one_mat G, ← ModuleFlag.map_tensor]
  have hc := (show IsNilpotent C from ⟨_,z⟩).smul (t : K⸨X⸩)
  have inj := minj_kronecker
    (minj_iff_leftInverse.mpr ⟨_, hc.exp_neg_mul_exp_self⟩)
    (minj_one (m:=I))
  ext i v
  rw [← bias_mem, ← e, ModuleFlag.mem_comap, ModuleFlag.mem_comap,
      ← residuePair_exp z (t : K⸨X⸩) v, ModuleFlag.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => inj e ▸ h, fun h => ⟨_,h,rfl⟩⟩

end

namespace RealizationRules

variable {R : Diagram} [CharZero R.K] {S : RealizationRules R} {Z : FilteredComparison R I}

@[expose] public def logFlag (Z : FilteredComparison R I) (C : Matrix I I R.K) (t : R.K) :
    ModuleFlag R.K⸨X⸩ I :=
  Z.L.map (exp ((logLine t : R.K⸨X⸩) • castL C))

public lemma rich {C N} (m : ResidueCompatibility Z.snap C N) (nz : C ≠ 0) (nil : IsNilpotent C)
    {p} (paint : Z.snap.GradingCompatibility p Z.F)
    (lr : ∀ t, S.LR (Z.snap.tensor Z.snap.dual) ((logFlag Z C t).tensor (dualF Z.L))) :
    S.Rich := by
  obtain ⟨n,y,z⟩ : ∃ n : ℕ, C^(n+1) ≠ 0 ∧ C^(n+1+1) = 0 := by
    by_contra! h
    obtain ⟨i,e⟩ := nil
    have g (j : ℕ) : C^(j+1) ≠ 0 := by induction j with
      | zero => rwa [pow_one]
      | succ j ih => exact h j ih
    exact g i (pow_eq_zero_of_le (by omega) e)
  obtain ⟨X,x,a,f⟩ := line_map n m
  obtain ⟨Y,s,b,g⟩ := line_map (n+1) m
  have fg : (X.sum Y).GoodMap (Z.snap.tensor Z.snap.dual) (pair C n) := by
    have j := f.comp (X.goodMap_Fst Y)
    have h := j.sub ((j.sub j).sub (g.comp (X.goodMap_Snd Y)))
    rw [sub_self, zero_sub, sub_neg_eq_add] at h
    exact h
  have mono := pair_injective y z
  have e := ((a p).sum (b p)).comap_eq (paint.tensor paint.dual) fg mono
  apply FlagCategory.rich_of_log (C := S.arena) (A := ⟨X,x⟩) (B := ⟨Y,s⟩) (d := -(n+1))
  intro t
  suffices ((logFlag Z C t).tensor (dualF Z.L)).comap (castL (pair C n)) =
      (ModuleFlag.graph (logLine t)).shift (-(n+1)) by
    rw [← this]
    exact S.lr_comap fg mono (lr t)
  rw [castL, pair_map]
  apply residuePair_graph
  · rw [← Matrix.map_pow, z, Matrix.map_zero _ (map_zero _)]
  · rw [FilteredComparison.L, ← scale_dual, ← scale_tensor, ← pair_map, ← ModuleFlag.scale_comap,
        e, ModuleFlag.scale_plus, scale_jump, scale_jump, Nat.cast_add, Nat.cast_one]

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
