module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
public import OAI.NumberTheory.Langlands.OC.Scale
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Indexing for `exist:prescribed`

Arbitrarily large cardinals of the required kind; scale existence;
recovering arbitrary scales from injective scales, while
exhausting a directed set.
-/

namespace OAI.NumberTheory.Langlands

open Cardinal in
/-- The cardinal condition of existential closure can be fulfilled
arbitrarily high. -/
public theorem ArithmeticIntersections.Arith.exists_largeCard_ge (κ : Cardinal.{0}) :
    ∃ Λ ≥ κ, LargeCard Λ := by
  let c := Order.succ (max κ 𝔠)
  have hc : c.IsRegular := isRegular_succ (aleph0_lt_continuum.le.trans (le_max_right ..))
  have hk : κ < c := (le_max_left ..).trans_lt (Order.lt_succ _)
  have hr : 𝔠 < c := (le_max_right ..).trans_lt (Order.lt_succ _)
  have hle : c ≤ (preBeth c.ord).ord.cof :=
    hc.le_cof_ord.trans (Ordinal.le_cof_map_of_isNormal
      (isNormal_ord.comp isNormal_preBeth) _)
  exact ⟨_, hk.le.trans (hle.trans (Ordinal.cof_ord_le _)),
    isStrongLimit_preBeth.mpr (isSuccLimit_ord hc.aleph0_le), hr.trans_le hle⟩

namespace OC.Scale

open Filter

/-- Example scale (e.g. use `UFrame.omega_le_atTop`). -/
@[expose] public def factorial (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : Scale where
  ι := ℕ
  U := U
  D := Nat.factorial
  D_pos := Nat.factorial_pos
  grows := by
    refine tendsto_atTop.2 fun m => ?_
    exact ((eventually_ge_atTop m).filter_mono hU).mono
      fun n h => h.trans (Nat.self_le_factorial n)
  dvd m hm := ((eventually_ge_atTop m).filter_mono hU).mono fun _ => Nat.dvd_factorial hm

public theorem exists_scale : Nonempty Scale := ⟨factorial _ UFrame.omega_le_atTop⟩

variable (s : Scale)

/-- Compress the index to the attained values of D, with the pushforward ultrafilter. -/
private def compress : Scale where
  ι := Set.range s.D
  U := s.U.map (Set.rangeFactorization s.D)
  D := Subtype.val
  D_pos := by rintro ⟨_, i, rfl⟩; exact s.D_pos i
  grows := s.grows
  dvd := s.dvd

private theorem compress_inj : Function.Injective s.compress.K := by
  intro i j e
  apply Subtype.ext
  exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp e

/-- A section covering a desired set a.e. -/
private theorem lift (A : Set s.ι) (hA : A ∈ s.U) :
    ∃ g : s.compress.ι → s.ι, (∀ n, s.D (g n) = s.compress.D n) ∧
      (∀ᶠ n in s.compress.U, g n ∈ A) := by
  have step (n : Set.range s.D) :
      ∃ i, s.D i = n ∧ (n.1 ∈ s.D '' A → i ∈ A) := by
    by_cases h : n.1 ∈ s.D '' A
    · obtain ⟨i, hi, e⟩ := h
      exact ⟨_, e, fun _ => hi⟩
    · obtain ⟨i, e⟩ := n.property
      exact ⟨_, e, fun he => (h he).elim⟩
  choose g hg hg' using step
  refine ⟨g, hg, ?_⟩
  change ∀ᶠ i in s.U, g (Set.rangeFactorization s.D i) ∈ A
  filter_upwards [hA] with i hi
  exact hg' _ ⟨i, hi, rfl⟩

/-- Obtain s as a projection from an iterated filter whose inner scale
is a single injective t. Simultaneously exhaust any directed set
(e.g. the field tower), with countable incompleteness. -/
public theorem exhaustion (F : Type) [Preorder F] [Nonempty F] [IsDirectedOrder F] :
    ∃ (t : Scale) (_ : Function.Injective t.K)
      (J : Type) (U : UFrame J) (_ : U.CI)
      (L : J → F), (∀ E, ∀ᶠ j in U.f, E ≤ L j) ∧
    ∃ e : (Σ _ : J, t.ι) → s.ι,
      Tendsto e (U.bind (fun _ => ⟨t.U⟩)).f s.U ∧ ∀ k, s.D (e k) = t.D k.2 := by
  let S := {A : Set s.ι // A ∈ s.U}
  have sn : Nonempty S := ⟨⟨_, Filter.univ_mem⟩⟩
  have : IsCodirectedOrder S := ⟨fun a b =>
    ⟨⟨_, Filter.inter_mem a.2 b.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  let J := ℕ × F × Sᵒᵈ
  have jd : IsDirectedOrder J := by
    constructor
    rintro ⟨i, E, a⟩ ⟨j, H, b⟩
    obtain ⟨L, l, h⟩ := exists_ge_ge E H
    obtain ⟨c, d, e⟩ := exists_ge_ge a b
    exact ⟨(max i j, L, c), ⟨le_max_left .., l, d⟩, ⟨le_max_right .., h, e⟩⟩
  let j₀ : J := Classical.ofNonempty
  let U : UFrame J := ⟨Ultrafilter.of atTop⟩
  have cofinal (j : J) : ∀ᶠ j' in U.f, j ≤ j' :=
    Ultrafilter.of_le _ (eventually_ge_atTop j)
  have ci : U.CI := ⟨Prod.fst, tendsto_atTop.2 fun n =>
    (cofinal (n, j₀.2)).mono fun _ h => h.1⟩
  let A (j : J) : S := j.2.2
  choose g hg ha using fun j => s.lift (A j).1 (A j).2
  refine ⟨s.compress, s.compress_inj, J, U, ci, fun j => j.2.1, fun E =>
    (cofinal (0, E, j₀.2.2)).mono fun _ h => h.2.1,
    fun k => g k.1 k.2, ?_, fun _ => hg _ _⟩
  intro X hX
  apply U.eventually_bind.mpr
  let x : S := ⟨X, hX⟩
  filter_upwards [cofinal (0, j₀.2.1, x)] with j hj
  have h : (A j).1 ⊆ X := hj.2.2
  exact (ha j).mono fun _ hk => h hk

end OC.Scale
end OAI.NumberTheory.Langlands
