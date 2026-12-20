module

public import Mathlib.Algebra.Field.Subfield.Basic
public import OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness
public import Mathlib.Order.Filter.CountableInter

/-!
# Countable diagonalization in a metric ultrapower

For a free ultrafilter on the natural numbers, `Saturation.IsDiagonal` relates an
eventually bounded sequence to a family of possible diagonals. This relation
preserves ring operations and constants. On a set in the diagonal filter, the norm
of the diagonal equals the ultralimit of the norms. The filter is closed under
countable intersections, so countably many norm conditions hold simultaneously.

Subfields stable under diagonalization, and their countable intersections, are
spherically complete. For metric ultrapowers the diagonalization is constructed
on representatives.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

open OAI.Analysis.Nonarchimedean Ultraproduct

local notation "U" => Filter.hyperfilter ℕ

/-- Data for diagonalizing bounded sequences. -/
structure Saturation (Z : Type*) [NormedField Z] where
  filter : Filter (ℕ → ℕ)
  [neBot : filter.NeBot]
  [countableInter : CountableInterFilter filter]
  IsDiagonal : (ℕ → Z) → ((ℕ → ℕ) → Z) → Prop
  exists_diagonal {x : ℕ → Z} : EventuallyNormBounded U x → ∃ y, IsDiagonal x y
  diagonal_const (z : Z) : IsDiagonal (fun _ => z) (fun _ => z)
  diagonal_sub {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i)
  diagonal_mul {x x' y y'} : IsDiagonal x y → IsDiagonal x' y' →
    IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i)
  norm_tendsto {x y} : IsDiagonal x y →
    ∀ᶠ i in filter, Tendsto (fun n => ‖x n‖) U (𝓝 ‖y i‖)

attribute [instance] Saturation.neBot Saturation.countableInter

namespace Saturation

variable {Z : Type*} [NormedField Z]

namespace IsDiagonal

variable {s : Saturation Z} {x x' : ℕ → Z} {y y' : (ℕ → ℕ) → Z}

theorem norm (h : s.IsDiagonal x y) :
    ∀ᶠ i in s.filter, Tendsto (fun n => ‖x n‖) U (𝓝 ‖y i‖) := s.norm_tendsto h

theorem bounded (h : s.IsDiagonal x y) : EventuallyNormBounded U x :=
  h.norm.exists.elim fun _ => EventuallyNormBounded.of_tendsto

theorem norm_le {r : ℝ} (h : s.IsDiagonal x y) (hx : ∀ᶠ n in U, ‖x n‖ ≤ r) :
    ∀ᶠ i in s.filter, ‖y i‖ ≤ r := h.norm.mono fun _ hi => le_of_tendsto hi hx

theorem const (z : Z) : s.IsDiagonal (fun _ => z) (fun _ => z) :=
  s.diagonal_const z

theorem sub (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n - x' n) (fun i => y i - y' i) := s.diagonal_sub h h'

theorem mul (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n * x' n) (fun i => y i * y' i) := s.diagonal_mul h h'

theorem eq (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') (hx : ∀ᶠ n in U, x n = x' n) :
    ∀ᶠ i in s.filter, y i = y' i := by
  simpa only [norm_le_zero_iff, sub_eq_zero] using
    (h.sub h').norm_le (r := 0) (by simpa only [norm_le_zero_iff, sub_eq_zero] using hx)

theorem add (h : s.IsDiagonal x y) (h' : s.IsDiagonal x' y') :
    s.IsDiagonal (fun n => x n + x' n) (fun i => y i + y' i) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((const 0).sub h')

theorem pow (h : s.IsDiagonal x y) (k : ℕ) :
    s.IsDiagonal (fun n => x n ^ k) (fun i => y i ^ k) := by
  induction k with
  | zero => simpa using const (s := s) 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {x : ℕ → ι → Z} {y : (ℕ → ℕ) → ι → Z}
    (h : ∀ j, s.IsDiagonal (fun n => x n j) (fun i => y i j)) :
    s.IsDiagonal (fun n => ∑ j ∈ t, x n j) (fun i => ∑ j ∈ t, y i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (s := s) 0
  | @insert j t hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

end IsDiagonal

/-- A subfield stable under diagonalization. -/
def DiagonalStable (s : Saturation Z) (D : Subfield Z) : Prop :=
  ∀ ⦃x y⦄, s.IsDiagonal x y → (∀ᶠ n in U, x n ∈ D) → ∀ᶠ i in s.filter, y i ∈ D

namespace DiagonalStable

variable {s : Saturation Z} {D : Subfield Z}

theorem top : s.DiagonalStable (⊤ : Subfield Z) :=
  fun _ _ _ _ => Eventually.of_forall fun _ => trivial

theorem iInf {ι : Sort*} [Countable ι] {D : ι → Subfield Z}
    (h : ∀ i, s.DiagonalStable (D i)) :
    s.DiagonalStable (⨅ i, D i) := by
  intro x y hy hx
  simp only [Subfield.mem_iInf] at hx ⊢
  exact eventually_countable_forall.mpr fun i => h i hy (hx.mono fun _ hn => hn i)

/-- For a descending sequence, a closed ball meeting each field meets the intersection. -/
theorem exists_mem_iInf {D : ℕ → Subfield Z} {a : Z} {r : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hmono : Antitone D)
    (ha : ∀ n, ∃ x ∈ D n, ‖a - x‖ ≤ r) :
    ∃ x ∈ ⨅ n, D n, ‖a - x‖ ≤ r := by
  choose x hx hx' using ha
  obtain ⟨y, hy⟩ := s.exists_diagonal (x := x) ⟨‖a‖ + r, Eventually.of_forall fun n => by
    simpa using (norm_sub_le a (a - x n)).trans (add_le_add le_rfl (hx' n))⟩
  have hyi : ∀ᶠ i in s.filter, y i ∈ ⨅ n, D n := by
    simp only [Subfield.mem_iInf]
    refine eventually_countable_forall.mpr fun n => h n hy ?_
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => hmono hk (hx k))
  obtain ⟨i, hi, hi'⟩ := (hyi.and (((IsDiagonal.const a).sub hy).norm_le
    (Eventually.of_forall hx'))).exists
  exact ⟨_, hi, hi'⟩

theorem sphericallyComplete (h : s.DiagonalStable D) : SphericallyComplete D := by
  constructor
  intro c r _ hn
  have hb : EventuallyNormBounded U (fun n => (c n : Z)) := by
    refine ⟨‖c 0‖ + r 0, Eventually.of_forall fun n => ?_⟩
    change ‖c n‖ ≤ _
    simpa using (norm_sub_le (c 0) (c 0 - c n)).trans
      (add_le_add le_rfl (show ‖c 0 - c n‖ ≤ r 0 from
        (dist_eq_norm ..).symm.trans_le (hn _ _ (Nat.zero_le n))))
  obtain ⟨y, hy⟩ := s.exists_diagonal hb
  have hy' : ∀ᶠ i in s.filter, ∀ n, ‖y i - (c n : Z)‖ ≤ r n := by
    refine eventually_countable_forall.mpr fun n => (hy.sub (IsDiagonal.const _)).norm_le
      (Nat.hyperfilter_le_atTop ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    change ‖c k - c n‖ ≤ _
    rw [← dist_eq_norm, dist_comm]
    exact hn _ _ hk
  obtain ⟨i, hi, hi'⟩ := ((h hy (Eventually.of_forall fun n => (c n).property)).and hy').exists
  exact ⟨⟨_, hi⟩, fun n => (dist_eq_norm ..).trans_le (hi' n)⟩

end DiagonalStable

end Saturation

-- Construction

namespace Saturation.Ultrapower

/-- A diagonal index is a choice `i m` of a row for each column `m`. We impose countably
many conditions on the diagonal at a time. -/
private noncomputable def diagonalFilter : Filter (ℕ → ℕ) :=
  countableGenerate {
    s | ∃ p : ℕ → ℕ → Prop,
      (∀ᶠ n in U, ∀ᶠ m in U, p n m) ∧
      s = {i | ∀ᶠ m in U, p (i m) m} }

private theorem diagonal {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ n in U, ∀ᶠ m in U, p n m) :
    ∀ᶠ i in diagonalFilter, ∀ᶠ m in U, p (i m) m :=
  CountableGenerateSets.basic ⟨p, h, rfl⟩

private local instance : CountableInterFilter diagonalFilter := by
  unfold diagonalFilter
  infer_instance

private theorem diagonal_neBot : diagonalFilter.NeBot := by
  refine Filter.neBot_iff.mpr fun hempty => ?_
  have h : ∅ ∈ diagonalFilter := by rw [hempty]; simp
  obtain ⟨t, ht, htc, h⟩ := mem_countableGenerate_iff.mp h
  rcases Set.eq_empty_or_nonempty t with rfl|htne
  · simp at h
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  subst t
  choose p hp hp' using fun j => ht (Set.mem_range_self j)
  have hf (k : ℕ) : ∀ᶠ m in U, ∃ n, ∀ j ≤ k, p j n m := by
    have : ∀ᶠ n in U, ∀ j ≤ k, ∀ᶠ m in U, p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hp j
    obtain ⟨n, hn⟩ := this.exists
    have : ∀ᶠ m in U, ∀ j ≤ k, p j n m :=
      (eventually_all_finite (Set.finite_Iic k)).mpr hn
    exact this.mono fun _ hm => ⟨n, hm⟩
  obtain ⟨i, hi⟩ := Ultraproduct.exists_diagonal
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
    (fun k m n => ∀ j ≤ k, p j n m)
    (fun k l hkl m n h j hj => h j (hj.trans hkl))
    hf
  apply h (a := i)
  rw [Set.sInter_range, Set.mem_iInter]
  intro j
  rw [hp' j]
  exact (hi j).mono fun _ hm => hm j le_rfl

private theorem diagonal_lim {g : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {r : ℝ}
    (hg : ∀ᶠ n in U, Tendsto (g n) U (𝓝 (x n))) (hx : Tendsto x U (𝓝 r)) :
    ∀ᶠ i in diagonalFilter, Tendsto (fun m => g (i m) m) U (𝓝 r) := by
  obtain ⟨t, ht⟩ := (𝓝 r).exists_antitone_basis
  have h (k) : ∀ᶠ i in diagonalFilter, ∀ᶠ m in U, g (i m) m ∈ t k := by
    refine diagonal (p := fun n m => g n m ∈ t k) ?_
    filter_upwards [hg, hx.eventually (eventually_eventually_nhds.mpr (ht.mem k))]
      with n h h' using h.eventually h'
  refine (eventually_countable_forall.mpr h).mono fun i hi => ?_
  exact ht.tendsto_right_iff.mpr fun j _ => hi j

variable {K : Type*} [NormedField K]

local notation "Z" => Ultraproduct U (fun _ => K)

private theorem diagonal_rep {v : ℕ → ℕ → K} {x : ℕ → Z}
    (hx : EventuallyNormBounded U x) (hv : ∀ᶠ n in U, Represents (v n) (x n)) :
    ∃ y : (ℕ → ℕ) → Z, ∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i) := by
  apply skolem.mp
  exact (diagonal_lim (g := fun n m => ‖v n m‖)
    (hv.mono fun _ h => h.norm) hx.tendsto).mono fun _ h =>
      (EventuallyNormBounded.of_tendsto h).exists_rep

private noncomputable def ultrapowerDiagonal : Saturation Z where
  filter := diagonalFilter
  neBot := diagonal_neBot
  IsDiagonal x y := EventuallyNormBounded U x ∧ ∃ v : ℕ → ℕ → K,
    (∀ᶠ n in U, Represents (v n) (x n)) ∧
    (∀ᶠ i in diagonalFilter, Represents (fun m => v (i m) m) (y i))
  exists_diagonal {x} hx := by
    have hv := Eventually.of_forall (f := (U : Filter ℕ)) fun n => (x n).represents
    obtain ⟨y, hy⟩ := diagonal_rep hx hv
    exact ⟨y, hx, _, hv, hy⟩
  diagonal_const z :=
    ⟨⟨_, Eventually.of_forall fun _ => le_rfl⟩, fun _ => z.rep,
      Eventually.of_forall fun _ => z.represents, Eventually.of_forall fun _ => z.represents⟩
  diagonal_sub := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.sub hx', fun n m => v n m - w n m,
      (hv.and hw).mono fun _ h => h.1.sub h.2, (hv'.and hw').mono fun _ h => h.1.sub h.2⟩
  diagonal_mul := by
    rintro x x' y y' ⟨hx, v, hv, hv'⟩ ⟨hx', w, hw, hw'⟩
    exact ⟨hx.mul hx', fun n m => v n m * w n m,
      (hv.and hw).mono fun _ h => h.1.mul h.2, (hv'.and hw').mono fun _ h => h.1.mul h.2⟩
  norm_tendsto := by
    rintro x y ⟨hx, v, hv, hv'⟩
    filter_upwards [diagonal_lim (g := fun n m => ‖v n m‖)
      (hv.mono fun _ h => h.norm) hx.tendsto, hv'] with i hi hi'
    rw [tendsto_nhds_unique hi'.norm hi]
    exact hx.tendsto

/-- One diagonalization preserves every internal subfield of the metric ultrapower.
The predicate on representatives may depend on the index of the sequence. -/
theorem exists_diagonalStable_internal :
    ∃ s : Saturation Z, ∀ (D : Subfield Z) (P : ℕ → K → Prop),
      (∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in U, P m (v m)) →
      s.DiagonalStable D := by
  refine ⟨ultrapowerDiagonal, ?_⟩
  intro D P h x y hy hx
  obtain ⟨v, hv⟩ := (hx.mono fun n hn => (h _).mp hn).choice
  have hv' := hv.mono fun _ hn => hn.1
  obtain ⟨w, hw⟩ := diagonal_rep hy.bounded hv'
  have hw' : ultrapowerDiagonal.IsDiagonal x w := ⟨hy.bounded, v, hv', hw⟩
  have eq : ∀ᶠ i in diagonalFilter, y i = w i := hy.eq hw' (Eventually.of_forall fun _ => rfl)
  change ∀ᶠ i in diagonalFilter, y i ∈ D
  filter_upwards [eq, hw,
    diagonal (p := fun n m => P m (v n m)) (hv.mono fun _ hn => hn.2)] with i he hi hi'
  exact he.symm ▸ (h _).mpr ⟨_, hi, hi'⟩

/-- A subfield given by eventual membership on some representatives is stable under
the ultrapower diagonalization. -/
theorem exists_diagonalStable {D : Subfield Z} (P : K → Prop)
    (h : ∀ z, z ∈ D ↔ ∃ v, Represents v z ∧ ∀ᶠ m in U, P (v m)) :
    ∃ s : Saturation Z, s.DiagonalStable D := by
  obtain ⟨s, hs⟩ := exists_diagonalStable_internal (K := K)
  exact ⟨s, hs D (fun _ => P) h⟩

end Saturation.Ultrapower

end OAI.Analysis.Nonarchimedean
