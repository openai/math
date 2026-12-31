module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Freight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI

/-!
# Freight from excess
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}

variable {P : PrimePlaces R} (h : P.Valid)
include h

private lemma shut_eq (p : Nat.Primes) (d : ℝ)
    {x y : V.Cut} (hxy : x ⊔ y = ⊤) :
    shut P p d x y =
      (P.place p).weight * (P.spec p).excess (-d) 0 V x y := by
  have := h.spec (Set.mem_univ p)
  rw [(P.spec p).excess_eq, hxy, ← (P.spec p).len_sp, Specialization.sp_top,
    shut, gap, top_inf_eq]
  simp only [Place.len, h.weight (Set.mem_univ p), one_mul, div_one]
  rfl

private lemma bypass_eq (p : Nat.Primes) (d : ℝ) (f : Mor V.obj T.obj) :
    bypass (V := V) (T := T) P f p d =
      (P.place p).weight * (P.spec p).excessMap (-d) 0 V T f ⊤ ⊥ := by
  have := h.spec (Set.mem_univ p)
  have hh := (P.spec p).push_sp_le (-d) 0 V T f
    ((V.map T f).push_le_iff.mpr (show (V.map T f).ker ≤ (V.map T f).pull ⊥ from
      by rw [Mor.pull_bot]))
  rw [Specialization.sp_bot, Mor.push_le_iff, Mor.pull_bot] at hh
  rw [Specialization.excessMap, Specialization.sp_top, Specialization.sp_bot,
    top_inf_eq, top_inf_eq, Mor.pull_bot, Mor.pull_bot, ← (P.spec p).len_sp,
    bypass, gap]
  simp only [Place.len, h.weight (Set.mem_univ p), one_mul, div_one]
  erw [inf_eq_right.mpr hh]
  rfl

lemma freight [Excess R] : Freight P := by
  have : ∀ p, (P.spec p).Good := fun p => h.spec (Set.mem_univ p)
  have cop : Pairwise (fun i j => (P.place i).Coprime (P.place j)) :=
    fun {_ _} => h.coprime (Set.mem_univ _) (Set.mem_univ _)
  constructor
  · intro V w x y hx hy hxy
    have z := sum_weight_mul_excess_le cop P.spec w.s (-w.d) 0 hx hy
    rw [hxy] at z
    simp only [Pi.neg_apply, Pi.zero_apply, ← shut_eq h _ _ hxy] at z
    unfold fee toll
    linarith
  · intro V T f d _
    apply summable_of_sum_le (fun _ => gap_nonneg _ _)
    intro s
    simp only [bypass_eq h]
    exact sum_weight_mul_excessMap_le cop P.spec s (-d) 0 f V.rational_top T.rational_bot

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
