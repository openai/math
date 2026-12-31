module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SimultaneousCore
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Embedding sector inks in prime inks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {p : Nat.Primes} {X Y : Block}

theorem embed_bound {K L : Type} [Norm K] [Norm L] (f : K → L) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (M : Ink X Y K) (c : ℝ) :
    (embed f M).Bound c ↔ M.Bound c := by
  simp only [Ink.Bound, embed, Matrix.map_apply, hf]

variable (T : PlaceTower) {n : ℕ} (v : AbovePrime (T.K n) p)

-- As in OC.PrimeAct.PrimeSlot (`always`, private). Use a basis of the finite number field.
private theorem contains :
    ∀ᶠ E in stages p, ∀ x, T.castComp _ v x ∈ E := by
  let b := Module.finBasis ℚ (T.K n)
  have h : ∀ᶠ E in stages p, ∀ i, T.emb p n v (b i) ∈ E :=
    eventually_all.mpr fun _ => stages_eventually_mem ..
  filter_upwards [h, stages_eventually_finite p] with E e hE
  have : FiniteDimensional ℚ_[p.val] E.toSubmodule := hE
  have c : IsClosed (E : Set (QpBar p)) := E.toSubmodule.closed_of_finiteDimensional
  intro x
  refine (Place.finite v.val).denseRange.induction_on x
    (c.preimage (T.isometry_castComp _ v).continuous) ?_
  intro y
  rw [T.castComp_algebraMap, ← b.sum_repr y, map_sum]
  apply sum_mem
  intro i _
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact E.mul_mem
    (by rw [← map_ratCast (algebraMap ℚ_[p.val] (QpBar p))]; exact E.algebraMap_mem _) (e i)

variable {M : Ink X Y (Place.finite v.val).Comp} {c : ℝ}

theorem cast_bound (h : M.Bound c) : (embed (T.castComp _ v) M).Bound c :=
  (embed_bound _ (fun x => by simpa using (T.isometry_castComp _ v).dist_eq x 0) M c).mpr h

theorem cast_small (h : M.Bound c) : (embed (T.castComp _ v) M).Small :=
  ⟨(contains T v).mono fun _ e => .of_forall fun _ _ _ => e _, c, cast_bound T v h⟩

/-- Under archive validity, sector inputs of bound zero give integral prime arrows. -/
theorem cast_integral {B : Base} {b : Archive B} (hb : b.Valid)
    (a : PosReal) (h : M.Bound 0) :
    letI := (b p).central
    (B.prime p).HasBound (((b p).shelf a).map (embed (T.castComp _ v) M)) 0 := by
  let := (b p).central
  have H := (hb p).law.cost_bound a (cast_small T v h) (cast_bound T v h)
  rwa [mul_zero] at H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
