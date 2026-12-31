module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Chart

/-!
# Deep width bookkeeping

In x, go deep; optionally further by a wage. Stay negative,
within the basin depth budget.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open HB
open scoped Studio.Slices Studio.RowGrowth

def Waged (x : ℕ) (w : HD I G) : Prop :=
  ∃ q : HP I G, mark x q = w ∧ 0 ≤ q.width ∧ q.width ≤ wide

structure Sounding (p : Panel G) (x : ℕ) (d : HD I G) : Prop where
  unary : d.2 = 0
  cold : (p.bed I).w d x ≤ 0
  floor : -(natScale ^ 16) ≤ (p.bed I).w d x
  off {i} : i ≠ x → (p.bed I).w d i = (p.bed I).b i

variable {p : Panel G} {x y : ℕ} {T : Finset ℕ} {w : HD I G} {S : Finset (Place ℚ)}

theorem one_wide : 1 ≤ (wide : HB I) := by row_growth []

theorem Waged.zero : Waged x (0 : HD I G) :=
  ⟨0, map_zero _, by simp, by simpa using (wide_nonneg (I := I))⟩

theorem Waged.chart (h : Waged x w) (ne : x ≠ y) (mem : x ∈ T) :
    Chart p y T wide w := by
  obtain ⟨q,rfl,n,b⟩ := h
  refine Chart.axis ne one_wide ?_ fun out => (out mem).elim
  rw [abs_of_nonneg n]
  exact Nano.of_le b wide_nonneg

local notation "t" => p.bed I

private theorem basin_cold (p : Panel G) (nonempty : S.Nonempty) (x : ℕ) :
    (p.bed I).b x ≤ (S.card : HB I) * natScale ^ 15 := by
  have le : 1 ≤ (S.card : HB I) := by
    rw [← Nat.cast_one]; exact Nat.mono_cast nonempty.card_pos
  apply le_trans _ (le_mul_of_one_le_left (pow_nonneg natScale_nonneg _) le)
  exact ((bed_small p x).trans_pico (pico_via_mul fun _ => by row_growth [])).le

private theorem floor_bound (S : Finset (Place ℚ)) :
    (S.card : HB I) * natScale ^ 15 + wide ≤ natScale ^ 16 := by
  row_growth []

theorem Waged.deep (h : Waged x w) (ok : p.OK) (nonempty : S.Nonempty) :
    Sounding p x (basin S x - w) := by
  obtain ⟨q,rfl,n,b⟩ := h
  have wc :
      (t).w (basin S x - mark x q) x =
        (t).b x - (S.card : HB I) * natScale ^ 15 - q.width := by
    simp [basin,pike,Bed.w,Panel.bed,sub_eq_add_neg,← add_assoc]
  constructor
  · simp [basin,pike]
  · rw [wc]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (basin_cold p nonempty x)).trans n)
  · rw [wc, sub_sub]
    exact neg_le_sub_iff_le_add.mpr (((add_le_add_right b _).trans
      (floor_bound S)).trans (le_add_of_nonneg_left (bed_nn ok x)))
  · intro i ne
    simp [Bed.w,basin,pike,ne.symm]

theorem sounding_basin (ok : p.OK) (nonempty : S.Nonempty) (x : ℕ) :
    Sounding p x (basin S x : HD I G) := by
  simpa using Waged.zero.deep (I := I) (x := x) ok nonempty

abbrev dust (S : Finset (Place ℚ)) : HP I G := HP.stamp S (invScale ^ 90)

theorem dust_nn : 0 ≤ (dust S : HP I G) :=
  HP.stamp_nonneg S (pow_nonneg invScale_nonneg _)

theorem dust_thin : natScale ^ 16 * (dust S : HP I G).width ≪ₚ 1 := by
  apply pico_via_mul
  intro n
  rw [dust, HP.width_stamp]
  row_growth []

theorem dust_le (ok : p.OK) (i : ℕ) :
    (dust S : HP I G).width ≤ (t).b i := by
  refine (Pico.trans_nano ?_ (bed_solid ok i)).le
  apply pico_via_mul
  intro n
  rw [dust, HP.width_stamp]
  row_growth []

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
