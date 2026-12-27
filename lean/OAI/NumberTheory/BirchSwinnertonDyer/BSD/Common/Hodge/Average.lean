module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Reading the characteristic polynomial on invariants

Compare two operators over possibly different coefficients on inertia
invariants in two representations, given agreement of traces after
embedding in ℂ. No topology on the coefficients is involved.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Module Function Filter Topology

variable (I : Type*) [Group I] [TopologicalSpace I]
  {k : Type*} [Field k]
  {X : Type*} [AddCommGroup X] [Module k X]
  (V : Type*) [AddCommGroup V] [Module k V]

/-- Input to the averaging argument. A smooth representation and
an operator (`F`) inducing `f` on the invariant space. -/
structure Broadcast (f : End k X) where
  act : I →* End k V
  smooth : ∀ᶠ g in 𝓝 1, act g = 1
  F : End k V
  i : X →ₗ[k] V
  injective : Injective i
  image (y : V) : y ∈ LinearMap.range i ↔ ∀ g, act g y = y
  intertwines (x) : F (i x) = i (f x)

namespace Broadcast

variable {I V} {f : End k X} (B : Broadcast I V f)

lemma pow_apply (n : ℕ) (x) : (B.F ^ n) (B.i x) = B.i ((f ^ n) x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n h => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h, B.intertwines]

lemma sum_fixed (H : Subgroup I) [Fintype (I ⧸ H)]
    (h : H ≤ B.act.ker) (g : I) :
    B.act g * (∑ q : I ⧸ H, B.act q.out) = ∑ q : I ⧸ H, B.act q.out := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  have e : (↑(g*q.out) : I ⧸ H) = ↑((g • q).out) := by
    change g • (↑q.out : I ⧸ H) = _
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
  have ee : B.act ((g*q.out)⁻¹ * (g • q).out) = 1 := h (QuotientGroup.eq.mp e)
  rw [← map_mul, ← mul_one (B.act (g*q.out)), ← ee, ← map_mul, mul_inv_cancel_left]; rfl

variable [Module.Finite k X] [Module.Finite k V]

lemma trace_pow (H : Subgroup I) [Fintype (I ⧸ H)] (h : H ≤ B.act.ker) (n : ℕ) :
    Fintype.card (I ⧸ H) • LinearMap.trace k X (f ^ n) =
      ∑ q : I ⧸ H, LinearMap.trace k V (B.F ^ n * B.act q.out) := by
  let s := ∑ q : I ⧸ H, B.act q.out
  obtain ⟨r,ri⟩ := B.i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr B.injective)
  have hl (x) : r (B.i x) = x := DFunLike.congr_fun ri x
  have e : B.i.comp (r.comp s) = s := by
    ext y
    have : s y ∈ LinearMap.range B.i := (B.image _).mpr fun g =>
      DFunLike.congr_fun (B.sum_fixed H h g) y
    obtain ⟨x,hx⟩ := this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hx, hl]
  have a : (r.comp s).comp ((B.F ^ n).comp B.i) = Fintype.card (I ⧸ H) • (f ^ n) := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, B.pow_apply]
    have hg := (B.image _).mp (show B.i ((f ^ n) x) ∈ LinearMap.range B.i from ⟨_,rfl⟩)
    simp only [s, LinearMap.sum_apply, hg, Finset.sum_const, Finset.card_univ,
      map_nsmul, hl, LinearMap.smul_apply]
  rw [← map_nsmul, ← a, LinearMap.trace_comp_comm', LinearMap.comp_assoc, e,
    ← map_sum, ← Finset.mul_sum]
  rfl

variable [Algebra k ℂ] [IsTopologicalGroup I] [CompactSpace I]
  {k' : Type*} [Field k'] [Algebra k' ℂ]
  {X' : Type*} [AddCommGroup X'] [Module k' X'] [Module.Finite k' X']
  {V' : Type*} [AddCommGroup V'] [Module k' V'] [Module.Finite k' V']
  {f' : End k' X'}

/-- The comparison on invariants. -/
lemma charpoly (B' : Broadcast I V' f')
    (h : ∀ (n : ℕ) (g : I),
      algebraMap k ℂ (LinearMap.trace k V (B.F ^ n * B.act g)) =
      algebraMap k' ℂ (LinearMap.trace k' V' (B'.F ^ n * B'.act g))) :
    f.charpoly.map (algebraMap k ℂ) = f'.charpoly.map (algebraMap k' ℂ) := by
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange]
  apply charpoly_eq_of_trace_pow
  intro n
  rw [← LinearMap.baseChange_pow, ← LinearMap.baseChange_pow,
    LinearMap.trace_baseChange, LinearMap.trace_baseChange]
  let H := B.act.ker ⊓ B'.act.ker
  have : Finite (I ⧸ H) :=
    H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds (B.smooth.and B'.smooth))
  let := Fintype.ofFinite (I ⧸ H)
  apply mul_left_cancel₀ (show (Fintype.card (I ⧸ H) : ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul (algebraMap k' ℂ),
    B.trace_pow H inf_le_left, B'.trace_pow H inf_le_right, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

end Broadcast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
