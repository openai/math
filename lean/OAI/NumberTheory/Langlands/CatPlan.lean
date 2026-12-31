module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.ELength
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Plans for measured category ultralimits

Input a family of small abelian categories and a `ULPlan`:

* an extended length weight in each category;
* a condition on raw sequences of objects, additive and closed under subquotients.

We will take the category of admissible sequences and form its Serre quotient,
killing sequences whose weight tends to zero.

Examples:
* `U.huge ℓ`: all sequences.
* `U.bounded ℓ`: weight bounded along the ultrafilter.
* `U.ranked C`: on measured categories, the bounded length case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

variable {I : Type*}

/-- Data for a measured category ultralimit. -/
structure ULPlan (U : UFrame I) (C : I → Ac) [∀ i, Abel (C i)] where
  weight : ∀ i, Length (C i) ℝ≥0∞
  ok : (∀ i, C i) → Prop
  ok_zero : ok (fun _ => 0)
  ok_bip : ∀ {X Y}, ok X → ok Y → ok (fun i => bip (X i) (Y i))
  ok_monic : ∀ {X Y} (f : ∀ i, Mor (X i) (Y i)), (∀ i, (f i).Monic) → ok Y → ok X
  ok_epic : ∀ {X Y} (f : ∀ i, Mor (X i) (Y i)), (∀ i, (f i).Epic) → ok X → ok Y

variable {U : UFrame I} {C : I → Ac} [∀ i, Abel (C i)]

namespace ULPlan

variable (P : ULPlan U C)

/-- Limiting weight of any sequence. -/
def mass (X : ∀ i, C i) : ℝ≥0∞ := (U.ultra.map fun i => P.weight i (X i)).lim

theorem tendsto_mass (X : ∀ i, C i) :
    Tendsto (fun i => P.weight i (X i)) U.f (𝓝 (P.mass X)) :=
  (U.ultra.map _).le_nhds_lim

@[simp] theorem mass_zero : P.mass (fun _ => 0) = 0 :=
  tendsto_nhds_unique (P.tendsto_mass _) (by simp)

theorem mass_ne_top_iff (X : ∀ i, C i) :
    P.mass X ≠ ⊤ ↔ ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ᶠ i in U.f, P.weight i (X i) ≤ b := by
  constructor
  · intro h
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_top_iff_ne_top.mpr h)
    exact ⟨b, hb'.ne, (P.tendsto_mass X).eventually (ge_mem_nhds hb)⟩
  · rintro ⟨b, hb, h⟩
    exact ne_top_of_le_ne_top hb (le_of_tendsto (P.tendsto_mass X) h)

/-- Admissible sequences have finite limiting weight. -/
class FiniteMass : Prop where
  ne_top : ∀ ⦃X⦄, P.ok X → P.mass X ≠ ⊤

theorem mass_ne_top [P.FiniteMass] {X} (h : P.ok X) : P.mass X ≠ ⊤ :=
  FiniteMass.ne_top h

end ULPlan

namespace UFrame

variable (U) (ℓ : ∀ i, Length (C i) ℝ≥0∞)

/-- No boundedness condition. -/
@[instance_reducible]
def huge : ULPlan U C where
  weight := ℓ
  ok _ := True
  ok_zero := trivial
  ok_bip _ _ := trivial
  ok_monic _ _ _ := trivial
  ok_epic _ _ _ := trivial

@[simp] theorem huge_weight (i : I) : (U.huge ℓ).weight i = ℓ i := rfl

@[simp] theorem huge_ok (X : ∀ i, C i) : (U.huge ℓ).ok X := trivial

/-- Require finite limiting weight. -/
@[instance_reducible]
def bounded : ULPlan U C where
  weight := ℓ
  ok X := ∃ b, b ≠ ⊤ ∧ ∀ᶠ i in U.f, ℓ i (X i) ≤ b
  ok_zero := ⟨0, by simp⟩
  ok_bip := by
    rintro X Y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a+b, ENNReal.add_ne_top.mpr ⟨ha, hb⟩, ?_⟩
    filter_upwards [hx, hy] with i h k
    rw [Length.bip]
    exact add_le_add h k
  ok_monic := by
    rintro X Y f hf ⟨a, ha, h⟩
    exact ⟨a, ha, h.mono fun i hi => ((ℓ i).monic_le (hf i)).trans hi⟩
  ok_epic := by
    rintro X Y f hf ⟨a, ha, h⟩
    exact ⟨a, ha, h.mono fun i hi => ((ℓ i).epic_le (hf i)).trans hi⟩

@[simp] theorem bounded_weight (i : I) : (U.bounded ℓ).weight i = ℓ i := rfl

theorem bounded_ok (X : ∀ i, C i) :
    (U.bounded ℓ).ok X ↔ ∃ b, b ≠ ⊤ ∧ ∀ᶠ i in U.f, ℓ i (X i) ≤ b := .rfl

theorem bounded_ok_iff (X : ∀ i, C i) :
    (U.bounded ℓ).ok X ↔ (U.bounded ℓ).mass X ≠ ⊤ :=
  ((U.bounded ℓ).mass_ne_top_iff X).symm

instance : (U.bounded ℓ).FiniteMass := ⟨fun _ => (U.bounded_ok_iff ℓ _).mp⟩

variable (C) [∀ i, Measured (C i)]

/-- For measured categories, bounded-length ultralimit. -/
@[instance_reducible]
def ranked : ULPlan U C where
  weight i := (len (C i)).en
  ok X := ∃ b, ∀ᶠ i in U.f, len (C i) (X i) ≤ b
  ok_zero := ⟨0, by simp⟩
  ok_bip := by
    rintro X Y ⟨a, hx⟩ ⟨b, hy⟩
    refine ⟨a+b, ?_⟩
    filter_upwards [hx, hy] with i h k
    rw [Length.bip]
    exact add_le_add h k
  ok_monic := by
    rintro X Y f hf ⟨a, h⟩
    exact ⟨a, h.mono fun i hi => ((len _).monic_le (hf i)).trans hi⟩
  ok_epic := by
    rintro X Y f hf ⟨a, h⟩
    exact ⟨a, h.mono fun i hi => ((len _).epic_le (hf i)).trans hi⟩

@[simp] theorem ranked_weight (i : I) : (U.ranked C).weight i = (len (C i)).en := rfl

theorem ranked_ok (X : ∀ i, C i) :
    (U.ranked C).ok X ↔ ∃ b, ∀ᶠ i in U.f, len (C i) (X i) ≤ b := .rfl

theorem ranked_ok_iff (X : ∀ i, C i) :
    (U.ranked C).ok X ↔ (U.ranked C).mass X ≠ ⊤ := by
  rw [ranked_ok, ULPlan.mass_ne_top_iff]
  simp only [ranked_weight, Length.en_apply]
  constructor
  · rintro ⟨b, h⟩
    exact ⟨_, ENNReal.ofReal_ne_top, h.mono fun _ => ENNReal.ofReal_le_ofReal⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨_, h.mono fun _ => (ENNReal.ofReal_le_iff_le_toReal hb).mp⟩

instance : (U.ranked C).FiniteMass := ⟨fun _ => (U.ranked_ok_iff C _).mp⟩

end UFrame

end OAI.NumberTheory.Langlands
