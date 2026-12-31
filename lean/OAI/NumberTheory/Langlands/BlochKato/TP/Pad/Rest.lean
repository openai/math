module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Seats
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Spectator factors (global volume)

To factor the global volume along a finite set S of axes, we use
`rest`: it takes all spectator factors, normalized as usual; on S
it keeps the denominator and omits the numerator.
-/

@[expose] public section
noncomputable section
open Filter
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

theorem eventually_display_subset (S : Finset Axis) : ∀ᶠ n in atTop, S ⊆ display n := by
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => Finset.empty_subset _
  | @insert i S _ ih =>
    exact ((eventually_display i).and ih).mono fun _ => Finset.insert_subset_iff.mpr

namespace Chart

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths)
variable {n : ℕ} {c d : Cost P} {S : Finset Axis}

theorem factor_nonneg (i : Axis) (c : Cost P) : 0 ≤ A.factor w i c :=
  div_nonneg (le_max_right ..) (w.pos i).le

theorem wide_add (i : Axis) (c d : Cost P) :
    A.wide w i (c + d) = A.wide w i c + A.gw i d := by
  rw [wide, map_add, ← add_assoc]
  rfl

@[simp] theorem wide_zero (i : Axis) : A.wide w i 0 = w.refWidth i := by simp [wide]

@[simp] theorem factor_zero (i : Axis) : A.factor w i 0 = 1 := by
  rw [factor, wide_zero, max_eq_left (w.pos i).le, div_self (w.pos i).ne']

@[simp] theorem vol_zero : A.vol w 0 = 1 := by
  rw [A.vol_display w (n := 0) supported_zero]; simp

def rest (S : Finset Axis) (c : Cost P) : ℝ :=
  ∏ᶠ i, if i ∈ S then (w.refWidth i)⁻¹ else A.factor w i c

@[simp] theorem rest_empty (c : Cost P) : A.rest w ∅ c = A.vol w c := by
  simp [rest, vol]

theorem rest_display (h : S ⊆ display n) (hc : Supported n c) :
    A.rest w S c = ∏ i ∈ display n, if i ∈ S then (w.refWidth i)⁻¹ else A.factor w i c :=
  finprod_eq_prod_of_mulSupport_subset _ (fun i hi => by
    by_contra hi'
    have : i ∉ S := fun e => hi' (h e)
    apply hi
    dsimp only
    rw [ite_eq_right this, A.factor_outside w hc hi'])

theorem rest_nonneg (S : Finset Axis) (c : Cost P) : 0 ≤ A.rest w S c := by
  obtain ⟨_,h,hc⟩ := ((eventually_display_subset S).and (eventually_supported c)).exists
  rw [A.rest_display w h hc]
  refine Finset.prod_nonneg fun i _ => ?_
  split
  · exact inv_nonneg.mpr (w.pos i).le
  · exact A.factor_nonneg ..

theorem vol_nonneg (c : Cost P) : 0 ≤ A.vol w c := by
  rw [← rest_empty]
  apply rest_nonneg

theorem rest_zero (S : Finset Axis) : A.rest w S 0 = ∏ i ∈ S, (w.refWidth i)⁻¹ := by
  obtain ⟨n,h⟩ := (eventually_display_subset S).exists
  rw [A.rest_display w h supported_zero]
  simp only [factor_zero]
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr h]

theorem rest_mul_prod {T : Finset Axis} (h : S ⊆ T) (c : Cost P) :
    A.rest w T c * ∏ i ∈ T \ S, max (A.wide w i c) 0 = A.rest w S c := by
  obtain ⟨n,ht,hc⟩ := ((eventually_display_subset T).and (eventually_supported c)).exists
  have hs : S ⊆ display n := h.trans ht
  have hf := Finset.prod_ite_mem (display n) (T \ S) (fun i => max (A.wide w i c) 0)
  rw [Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans ht)] at hf
  rw [A.rest_display w ht hc, ← hf, ← Finset.prod_mul_distrib, A.rest_display w hs hc]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ T \ S
  · obtain ⟨hit,his⟩ := Finset.mem_sdiff.mp hi
    rw [ite_eq_left hit, ite_eq_left hi, ite_eq_right his, factor, div_eq_mul_inv, mul_comm]
  · have hi' : i ∈ T ↔ i ∈ S :=
      ⟨fun hit => by by_contra his; exact hi (Finset.mem_sdiff.mpr ⟨hit,his⟩), fun e => h e⟩
    simp only [ite_eq_right hi, mul_one, hi']

theorem rest_mul_insert {i : Axis} (hi : i ∉ S) (c : Cost P) :
    A.rest w (insert i S) c * max (A.wide w i c) 0 = A.rest w S c := by
  simpa [hi] using A.rest_mul_prod w (Finset.subset_insert i S) c

theorem vol_eq_rest (S : Finset Axis) (c : Cost P) :
    A.vol w c = A.rest w S c * ∏ i ∈ S, max (A.wide w i c) 0 := by
  simpa using (A.rest_mul_prod w (Finset.empty_subset S) c).symm

theorem rest_congr (h : ∀ i ∉ S, A.wide w i c = A.wide w i d) :
    A.rest w S c = A.rest w S d := by
  refine finprod_congr fun i => ?_
  split
  · rfl
  · rw [factor, factor, h i ‹_›]

theorem rest_add (hd : On S d) (c : Cost P) : A.rest w S (c + d) = A.rest w S c :=
  A.rest_congr w (fun _ hi => by rw [wide_add, hd.gw _ hi, add_zero])

/-- The effective widths at a slope vanish on the active axes. Then these
widths stay constant in frequency in each ribbon (given solely by intercept). -/
def Flat (S : Finset Axis) (s : Cost P) : Prop := ∀ i ∈ S, A.wide w i s = 0

variable {A w} {s : Cost P}

theorem Flat.wide (hf : A.Flat w S s) {i : Axis} (hi : i ∈ S) (c : Cost P) :
    A.wide w i (s + c) = A.gw i c := by
  rw [wide_add, hf i hi, zero_add]

theorem Flat.vol (hf : A.Flat w S s) (hd : On S d) :
    A.vol w (s + d) = A.rest w S s * ∏ i ∈ S, max (A.gw i d) 0 := by
  rw [A.vol_eq_rest w S, A.rest_add w hd]
  congr 1
  exact Finset.prod_congr rfl fun _ hi => by rw [hf.wide hi]


theorem Flat.vol_smul (hf : A.Flat w S s) (hd : On S d) {t : ℝ} (ht : 0 ≤ t) :
    A.vol w (s + t • d) = A.vol w (s + d) * t ^ S.card := by
  rw [hf.vol (hd.smul _), hf.vol hd, mul_assoc]
  congr 1
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by
    rw [map_smul, smul_eq_mul, mul_comm _ t, mul_max_of_nonneg _ _ ht, mul_zero]

variable {ι : Type} [Fintype ι]

theorem Flat.vol_seat {f : ι ↪ ℕ} (hf : A.Flat w (row f) s) (p : ι → P) :
    A.vol w (s + seat f p) =
      A.rest w (row f) s * ∏ j, max (A.width (p j)) 0 := by
  rw [hf.vol (on_seat f p)]
  congr 1
  simp [row]

variable (A w)

/-- Vary width by one. -/
def unit : Axis → Cost P
  | .inl i => poi i A.H
  | .inr q => mark P q (1,0)

theorem gw_unit (i j : Axis) : A.gw i (A.unit j) = if i = j then 1 else 0 := by
  cases j
  · rw [unit, gw_poi, width_H]
  · rw [unit, gw_mark]; simp

theorem on_unit {i : Axis} (hi : i ∈ S) : On S (A.unit i) := by
  cases i
  · exact on_poi hi _
  · exact on_mark hi _

theorem exists_flat (S : Finset Axis) (c : Cost P) :
    ∃ s, A.Flat w S s ∧ On S (c - s) := by
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨c, ?_, by rw [sub_self]; exact on_zero⟩
      simp [Flat]
  | @insert i S hi ih =>
      obtain ⟨s, hs, hon⟩ := ih
      refine ⟨s + (-A.wide w i s) • A.unit i, ?_, ?_⟩
      · intro j hj₀
        rw [wide_add, map_smul, smul_eq_mul, gw_unit]
        rcases Finset.mem_insert.mp hj₀ with rfl|hj
        · simp
        · rw [hs j hj, ite_eq_right (show j ≠ i from by rintro rfl; exact hi hj), mul_zero, add_zero]
      · rw [← sub_sub]
        exact (hon.mono (Finset.subset_insert ..)).sub
          ((A.on_unit (Finset.mem_insert_self ..)).smul _)

theorem exists_flat_row (f : ι ↪ ℕ) (c : Cost P) :
    ∃ (s : Cost P) (p : ι → P), A.Flat w (row f) s ∧ s + seat f p = c := by
  let p (j : ι) := (A.wide w (.inl (f j)) c) • A.H
  refine ⟨c - seat f p, p, ?_, sub_add_cancel ..⟩
  intro _ hi
  obtain ⟨j,rfl⟩ := (mem_row f).mp hi
  rw [sub_eq_add_neg, wide_add, map_neg, gw_seat]
  simp only [p, map_smul, width_H, smul_eq_mul, mul_one, add_neg_cancel]

end Chart
end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
