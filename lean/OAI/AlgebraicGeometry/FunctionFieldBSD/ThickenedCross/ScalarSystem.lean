module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Split
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Shift
import Mathlib.RingTheory.Artinian.Module

/-!
# Uniform interpolation for scalar jets

After finite-dimensionality and meromorphic lifting, we only use one
feature of the surface flag here. At x-layer r we have the meromorphic
multiplier
`x^r z^(2s−r) / (yw)^s`, `s=⌈r/2⌉`, of horizontal order ≥ ⌊r/2⌋.
Thus a fixed approximation error bound on the reduced curve gives
arbitrarily good bounds on high x-layers.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

open Jet

variable {k S : Type} [Field k]

structure ScalarSystem (R : ∀ n, Submodule k (Jet k S n)) : Prop where
  sections (n) :
    FiniteDimensional k (R n ⊓ filtration k S n none .vert 0 : Submodule k _)
  quotient (n) :
    FiniteDimensional k (Jet k S n ⧸ (R n ⊔ filtration k S n none .vert 0))
  lift {n n'} (h : n' ≤ n) : ∀ z ∈ R n', ∃ z' ∈ R n, cut h z' = z
  multiplier (n r : ℕ) :
    ∃ g : Jet k S n, g.Hor (r / 2 : ℕ) ∧ Associated g (x ^ r) ∧
      ∀ z ∈ R n, g * z ∈ R n

namespace ScalarSystem

variable {R : ∀ n, Submodule k (Jet k S n)} (hR : ScalarSystem R)

include hR

lemma separated (n : ℕ) :
    ∃ K : ℤ, ∀ z ∈ R n, z.Hor K → z = 0 := by
  let W := R n ⊓ filtration k S n none .vert 0
  have : FiniteDimensional k W := hR.sections n
  let F : ℕ →o (Submodule k W)ᵒᵈ :=
    { toFun := fun m => (filtration k S n none .hor m).comap W.subtype
      monotone' := fun _ _ h _ hz => Bound.mono hz (by omega) }
  obtain ⟨M, hM⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨max (n : ℤ) M, ?_⟩
  intro z hz hi
  have hzw : z ∈ W := ⟨hz, hi.toVert (by omega)⟩
  have hzM : (⟨z, hzw⟩ : W) ∈ (F M).ofDual := hi.mono (by omega)
  refine Jet.ext fun i j => ?_
  let m := max M (i + j + 1).toNat
  rw [hM m (le_max_left ..)] at hzM
  have hzm : z.Hor m := hzM
  rw [hzm.cf_zero, map_zero]
  simp only [Dir.wt, m]
  omega

private lemma approx_reduced :
    ∃ M : ℕ, ∀ z : Jet k S 1, ∃ y ∈ R 1, (z - y).Hor (-M) := by
  let N := R 1 ⊔ filtration k S 1 none .vert 0
  have : FiniteDimensional k (Jet k S 1 ⧸ N) := hR.quotient 1
  let F : ℕ →o Submodule k (Jet k S 1 ⧸ N) :=
    { toFun := fun m => (filtration k S 1 none .hor (-m : ℤ)).map N.mkQ
      monotone' := fun _ _ h => Submodule.map_mono (fun _ hz => Bound.mono hz (by omega)) }
  obtain ⟨M, hM⟩ := WellFoundedGT.monotone_chain_condition F
  refine ⟨M, ?_⟩
  intro z
  have hz : N.mkQ z ∈ F M := by
    obtain ⟨m, hm⟩ := z.exists_vert
    rw [hM (max M (-m).toNat) (le_max_left ..)]
    exact ⟨_, hm.toHor.mono (by omega), rfl⟩
  obtain ⟨x, hx, e⟩ := hz
  have : z - x ∈ N := by
    apply Submodule.Quotient.mk_eq_zero _ |>.mp
    change N.mkQ _ = 0
    rw [map_sub, e, sub_self]
  obtain ⟨y, hy, v, hv, h⟩ := Submodule.mem_sup.mp this
  refine ⟨y, hy, ?_⟩
  rw [← sub_add_cancel z x, ← h, add_assoc, add_sub_cancel_left]
  exact ((mem_filtration.mp hv).toHor.mono (by omega)).add hx

lemma approximate :
    ∃ M : ℕ, ∀ (n r : ℕ) (z : Jet k S n), z.X r →
      ∃ y ∈ R n, y.X r ∧ (z - y).Hor ((r / 2 : ℕ) - (M : ℤ)) := by
  obtain ⟨M, hM⟩ := hR.approx_reduced
  refine ⟨M, ?_⟩
  intro n r
  induction hr : n - r using Nat.strong_induction_on generalizing r with
  | h _ ih =>
    intro z hz
    by_cases hnr : n ≤ r
    · refine ⟨0, (R n).zero_mem, Bound.zero, ?_⟩
      rw [hz.vanish (by omega), sub_zero]
      exact Bound.zero
    have hn : 1 ≤ n := by omega
    obtain ⟨g, hg, eg, hgR⟩ := hR.multiplier n r
    have hgx : g.X r := x_pow_dvd.mp eg.symm.dvd
    obtain ⟨z, rfl⟩ := eg.dvd.trans (x_pow_dvd.mpr hz)
    obtain ⟨_, hy, he⟩ := hM (cut hn z)
    obtain ⟨y, hyR, rfl⟩ := hR.lift hn _ hy
    let e := resize n none (cut hn z - cut hn y)
    have heX : (z - y - e).X 1 := by
      apply (cut_eq_zero hn).mp
      rw [map_sub, map_sub, cut_resize, sub_self]
    obtain ⟨y', hy', hy'X, he'⟩ :=
      ih (n - (r + 1)) (by omega) (r + 1) rfl (g * (z - y - e)) (by
        rw [Nat.cast_add, Nat.cast_one]
        exact hgx.mul heX)

    refine ⟨g * y + y', (R n).add_mem (hgR y hyR) hy',
      (hgx.mul_X_right _).add (hy'X.mono (by omega)), ?_⟩
    rw [← sub_sub, ← mul_sub, ← sub_add_cancel (z - y) e, mul_add, add_sub_right_comm]
    exact (he'.mono (by omega)).add (hg.mul he.resize)

/-- Coarse estimates at any fixed thickness. -/
lemma bounds (n : ℕ) : ∃ K, ScalarBounds (R n) K := by
  obtain ⟨K, hK⟩ := hR.separated n
  obtain ⟨M, hM⟩ := hR.approximate
  refine ⟨max K M, ?_, fun z hz hi => hK z hz (hi.mono (le_max_left ..))⟩
  intro z r hz
  obtain ⟨y, hy, hyX, he⟩ := hM _ _ _ hz
  exact ⟨y, hy, hyX, he.mono (by omega)⟩

lemma bounds_le (N : ℕ) :
    ∃ K, ∀ n, n ≤ N → ScalarBounds (R n) K := by
  choose K hK using hR.bounds
  obtain ⟨K', h⟩ := ((Set.finite_Iic N).image K).bddAbove
  exact ⟨K', fun n hn => (hK n).mono (h ⟨_, hn, rfl⟩)⟩

end ScalarSystem
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
