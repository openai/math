module

public import OAI.Analysis.Nonarchimedean.Saturation.Diagonal
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.Analysis.Nonarchimedean.Reduction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.Analysis.Nonarchimedean.NormedSpace.Basis

/-!
# Operations preserving saturation

* finite extension (use orthogonal coordinates)
* passage to a power subfield

In addition, a descending countable intersection preserves residue infinitude.
-/

public section

namespace OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable

open OAI.Analysis.Nonarchimedean Reduction Ultraproduct Filter
open OAI.Analysis.Nonarchimedean.NormedSpace
open scoped OAI.Analysis.Nonarchimedean.Unramified

local notation "U" => Filter.hyperfilter ℕ

variable {Z : Type*} [NormedField Z] {s : Saturation Z} {D : Subfield Z}

theorem mk
    (h : ∀ (x : ℕ → D) (y : (ℕ → ℕ) → Z), s.IsDiagonal (fun n => x n) y →
      ∀ᶠ i in s.filter, y i ∈ D) :
    s.DiagonalStable D := by
  intro x y hr hx
  obtain ⟨x', hx'⟩ := (hx.mono (q := fun n => ∃ z : D, x n = z)
    fun n hn => ⟨⟨_, hn⟩, rfl⟩).choice
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨y', hr'⟩ := s.exists_diagonal (x := fun n => x' n) ⟨c, by
    filter_upwards [hc, hx'] with n hn hn' using hn' ▸ hn⟩
  filter_upwards [hr.eq hr' hx', h x' y' hr'] with i hi hi' using hi.symm ▸ hi'

theorem mem_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) {x : ℕ → Z} {y : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal x y) (hx : ∀ n, x n ∈ D n) :
    ∀ᶠ i in s.filter, y i ∈ (⨅ n, D n) := by
  simp only [Subfield.mem_iInf]
  exact eventually_countable_forall.mpr fun n => h n hy
    (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hD hk (hx k)))

theorem bounded_of_pow {x : ℕ → Z} {q : ℕ} [NeZero q] {c : ℝ}
    (h : ∀ᶠ n in U, ‖x n‖ ^ q ≤ c) :
    EventuallyNormBounded U x :=
  ⟨max 1 c, h.mono fun n hn => (le_total ‖x n‖ 1).elim (le_max_of_le_left ·)
    fun h' => le_max_of_le_right ((le_self_pow₀ h' (NeZero.ne q)).trans hn)⟩

theorem pow_image (h : s.DiagonalStable D) (C : Subfield Z) (q : ℕ) [NeZero q]
    (hC : ∀ x, x ∈ C ↔ ∃ y ∈ D, y ^ q = x) :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  choose z hz he using fun n => (hC _).mp (x n).property
  obtain ⟨c, hc⟩ := hr.bounded
  obtain ⟨w, hw⟩ := s.exists_diagonal (bounded_of_pow (x := z) (q := q)
    (c := c) (hc.mono fun n hn => by rw [← norm_pow, he]; exact hn))
  filter_upwards [(hw.pow q).eq hr (Eventually.of_forall he), h hw (Eventually.of_forall hz)]
    with i hi hi' using (hC _).mpr ⟨_, hi', hi⟩

variable [IsUltrametricDist Z]

theorem of_finite_extension (h : s.DiagonalStable D) (C : Subfield Z)
    [Fact (D ≤ C)] [FiniteDimensional D C] :
    s.DiagonalStable C := by
  refine mk fun x y hr => ?_
  have := h.sphericallyComplete
  obtain ⟨b, hb⟩ := exists_orthogonal_basis D C
  obtain ⟨c, hc⟩ := hr.bounded
  let v n j := (b.repr (x n) j : Z)
  have hv (j) : EventuallyNormBounded U (fun n => v n j) := by
    refine ⟨c / ‖b j‖, hc.mono fun n hn => (le_div_iff₀ (norm_pos_iff.mpr (b.ne_zero j))).mpr ?_⟩
    exact (hb.bound_repr _ _).trans ((one_mul _).trans_le hn)
  choose w hw using fun j => s.exists_diagonal (hv j)
  have hw' : ∀ᶠ i in s.filter, ∀ j, w j i ∈ D :=
    eventually_all.mpr fun j => h (hw j) (Eventually.of_forall fun n => (b.repr (x n) j).property)
  have hw'' : s.IsDiagonal (fun n => ∑ j, v n j * (b j : Z)) (fun i => ∑ j, w j i * (b j : Z)) :=
    IsDiagonal.sum fun j => (hw j).mul (IsDiagonal.const _)
  have he (n) : (x n : Z) = ∑ j, v n j * (b j : Z) := by
    exact (congrArg C.subtype (b.sum_repr (x n))).symm.trans (map_sum ..)
  filter_upwards [hr.eq hw'' (Eventually.of_forall he), hw'] with i hi hi'
  rw [hi]
  exact C.sum_mem fun j _ => C.mul_mem ((Fact.out : D ≤ C) (hi' j)) (b j).property

theorem infinite_residue_iInf {D : ℕ → Subfield Z} (h : ∀ n, s.DiagonalStable (D n))
    (hD : Antitone D) (hi : ∀ n, Infinite (ResidueRing (D n))) :
    Infinite (ResidueRing ↑(⨅ n, D n)) := by
  let f n := Infinite.natEmbedding (ResidueRing (D n))
  choose a ha using fun n j => ResidueRing.mk_surjective (f n j)
  let x j n := ((a n j : D n) : Z)
  have hx (j) : ∀ᶠ n in U, ‖x j n‖ ≤ 1 := Eventually.of_forall fun n => (a n j).norm_le
  choose y hy using fun j => s.exists_diagonal ⟨_, hx j⟩
  have h' : ∀ᶠ i in s.filter, ∀ j,
      y j i ∈ (⨅ n, D n) ∧ ‖y j i‖ ≤ 1 ∧ ∀ k, j ≠ k → 1 ≤ ‖y j i - y k i‖ := by
    refine eventually_countable_forall.mpr fun j =>
      (mem_iInf h hD (hy j) (fun n => (a n j : D n).property)).and
        (((hy j).norm_le (hx j)).and (eventually_countable_forall.mpr fun k => ?_))
    refine ((hy j).sub (hy k)).norm.mono fun _ hn hjk =>
      ge_of_tendsto hn (Eventually.of_forall fun n =>
        le_of_not_gt fun hn' => hjk ((f n).injective ?_))
    rw [← ha, ← ha n k, ResidueRing.mk_eq_mk]
    exact hn'
  obtain ⟨i, hi'⟩ := h'.exists
  let b j : UnitBall ↑(⨅ n, D n) := ⟨⟨_, (hi' j).1⟩, (hi' j).2.1⟩
  exact Infinite.of_injective (fun j => ResidueRing.mk (b j)) fun j k he =>
    by_contra fun hjk => ((hi' j).2.2 k hjk).not_gt (ResidueRing.mk_eq_mk.mp he)

end OAI.Analysis.Nonarchimedean.Saturation.DiagonalStable
