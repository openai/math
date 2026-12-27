module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Period

/-!
# Period tests: refinement notation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Real
open scoped Classical

namespace BSD.P2

namespace Tint

lemma deg_pos (t : Tint) : 0 < t.deg := by
  cases t
  · exact Nat.zero_lt_one
  · exact Level.degree_pos _

lemma cast_deg_pos (t : Tint) : 0 < (t.deg : ℝ) := Nat.cast_pos.mpr t.deg_pos

def colors : Tint → Set GQ
  | .all => Set.univ
  | .single F g => {z | F.res z = g}

lemma colors_nonempty (t : Tint) : t.colors.Nonempty := by
  cases t with
  | all => exact Set.univ_nonempty
  | single F g => exact F.surjective_res g

def fiber (t : Tint) (F : Level) : Finset F.G :=
  (Set.toFinite (F.res '' t.colors)).toFinset

abbrev Good (t : Tint) (F : Level) := t.Allowed (Set.Iic F)

lemma good_eventually (t : Tint) : ∀ᶠ F in atTop, t.Good F := by
  cases t with
  | all => exact Eventually.of_forall fun _ => trivial
  | single F _ => exact eventually_ge_atTop F

@[simp] lemma allowed_univ (t : Tint) : t.Allowed Set.univ := by cases t <;> trivial

variable {F L : Level}

@[simp] lemma mem_fiber_all (g : F.G) : g ∈ Tint.all.fiber F := by
  obtain ⟨z,rfl⟩ := F.surjective_res g
  simpa only [fiber, Set.Finite.mem_toFinset] using
    Set.mem_image_of_mem F.res (show z ∈ Tint.all.colors from trivial)

lemma mem_fiber_single (h : L ≤ F) (g : L.G) (b : F.G) :
    b ∈ (Tint.single L g).fiber F ↔ Level.restr h b = g := by
  rw [fiber, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [Level.restr_res]; exact hz
  · intro hz
    obtain ⟨z,rfl⟩ := F.surjective_res b
    rw [Level.restr_res] at hz
    exact ⟨z,hz,rfl⟩

@[simp] lemma fiber_single_self (g : F.G) : (Tint.single F g).fiber F = {g} := by
  ext; simp only [mem_fiber_single le_rfl, Level.restr_rfl, Finset.mem_singleton]

lemma res_mem_fiber {t : Tint} (ht : t.Good F) (z : GQ) :
    F.res z ∈ t.fiber F ↔ z ∈ t.colors := by
  cases t with
  | all => simp [colors]
  | single L g =>
    rw [mem_fiber_single (show L ≤ F from ht), Level.restr_res]
    rfl

lemma fiber_nonempty (t : Tint) (F : Level) : (t.fiber F).Nonempty := by
  obtain ⟨z,hz⟩ := t.colors_nonempty
  refine ⟨F.res z, ?_⟩
  rw [fiber, Set.Finite.mem_toFinset]
  exact Set.mem_image_of_mem _ hz

end Tint

lemma Route.turn_allowed (r : Route) {allow : Set Level}
    (h : r.tint.Allowed allow) (i : ℤ) : (r.turn i).Allowed allow := by
  cases r <;> exact h

lemma lt_logPeriod (p : Nat.Primes) : 0.54 < logPeriod p :=
  FreqBox.log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le))

lemma logPeriod_pos (p : Nat.Primes) : 0 < logPeriod p :=
  lt_trans (by norm_num) (lt_logPeriod p)

namespace FreqBox

lemma μ_lt_active (B : FreqBox) (p : Nat.Primes) : B.μ < B.h * logPeriod p :=
  mul_lt_mul_of_pos_left (B.len_le'.trans_lt (lt_logPeriod p)) B.pos

lemma bound_nonneg {r : Option Level → ℝ} (hr : ∀ L, 0 ≤ r L) (B : FreqBox) (t : Tint)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ B.bound t r w :=
  mul_nonneg (div_nonneg B.ν_pos.le t.cast_deg_pos.le)
    (add_nonneg hw (mul_nonneg (mul_nonneg (hr _) B.pos.le) (inv_nonneg.mpr B.len_pos.le)))

@[ext] structure Tile (F : Level) where
  slot : FreqBox
  g : F.G

variable {F : Level}

namespace Tile

def pole (i : Tile F) : Pole := i.slot.pole (.single F i.g)

instance : PartialOrder (Tile F) where
  le i j := i.g = j.g ∧ i.slot ≤ j.slot
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Tile.ext (h.2.antisymm k.2) h.1

lemma le_iff (i j : Tile F) : i ≤ j ↔ i.g = j.g ∧ i.slot ≤ j.slot := Iff.rfl

def Apart (i j : Tile F) : Prop := i.g = j.g → Disjoint i.slot.band j.slot.band

end Tile

structure Tiling (s : Finset (Tile F)) (P : Pole) : Prop where
  apart : (s : Set (Tile F)).Pairwise Tile.Apart
  eq_sum : P = ∑ i ∈ s, i.pole

end FreqBox

def Tint.tiles (t : Tint) (B : FreqBox) (F : Level) : Finset (FreqBox.Tile F) :=
  (t.fiber F).image (fun g => ⟨B,g⟩)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
