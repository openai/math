module

public import OAI.CategoryTheory.Langlands.SeqA.Seq
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Basic.ENNReal.Inv
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Length on sequences by persistent rank

For a fixed starting stage, the rank still live at all later stages decreases
to a limit. As the starting stage increases, such limits increase to a length
(possibly infinite).
-/

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqA

open NumberTheory.Langlands

open scoped Ac ENNReal

variable {C : Ac} [Abel C] [Measured C] (X : SeqA C) {i j k : ℕ}

/-- Persistent rank from stage i. -/
@[expose] def live (i : ℕ) : ℝ≥0∞ :=
  ⨅ j, ⨅ h : i ≤ j, ENNReal.ofReal ((len C).rk (tr X h))

theorem live_le (h : i ≤ j) :
    live X i ≤ ENNReal.ofReal ((len C).rk (tr X h)) :=
  iInf₂_le j h

theorem le_live {r : ℝ≥0∞}
    (h : ∀ j (h : i ≤ j), r ≤ ENNReal.ofReal ((len C).rk (tr X h))) :
    r ≤ live X i :=
  le_iInf₂ h

theorem live_eq (i) :
    live X i = ⨅ j : Set.Ici i, ENNReal.ofReal ((len C).rk (tr X (show i ≤ j from j.2))) :=
  le_antisymm (le_iInf fun _ => live_le _ _) (le_live _ fun j h => iInf_le_of_le ⟨j,h⟩ le_rfl)

theorem live_monotone : Monotone (live X) := fun _ _ h => le_live _ fun _ h' =>
  (live_le X (h.trans h')).trans (ENNReal.ofReal_le_ofReal (by
    rw [← tr_tr X h h']; exact (len C).rk_seq_le_right _ _))

theorem live_le_len (i) : live X i ≤ ENNReal.ofReal (len C (ev i X)) := by
  simpa using live_le X (le_refl i)

private theorem rk_split {A B D S T : C} {f : Mor A B} {g : Mor B D}
    (h : ExactA f g) (u : Mor S B) (v : Mor B T) :
    (len C).rk (u ≫ₐ v) ≤ (len C).rk (f ≫ₐ v) + (len C).rk (u ≫ₐ g) := by
  let R := (f ≫ₐ v).range
  rw [← (len C).rk_seq_add (u ≫ₐ v) R.proj, add_comm]
  apply add_le_add
  · rw [Sb.ker_proj]
    exact (len C).sb_mono inf_le_right
  · refine (len C).rk_le_of_ker_le ?_
    intro x (hx : _ = 0)
    rw [Mor.seq_apply] at hx
    obtain ⟨a, ha⟩ := (h _).mp hx
    change ((u ≫ₐ v) ≫ₐ R.proj) x = 0
    rw [Mor.seq_apply, Mor.seq_apply, ← ha]
    exact ((f ≫ₐ v).exact_range _).mpr ⟨a,Mor.seq_apply ..⟩

variable {X} {Y Z : SeqA C} {f : Mor X Y} {g : Mor Y Z}

private theorem lower (h : ShortExactA f g) (hij : i ≤ j) :
    (len C).rk (tr X hij) + (len C).rk (tr Z hij) ≤ (len C).rk (tr Y hij) := by
  have hs := shape.short_iff.mp h
  rw [← (len C).rk_seq_add (tr Y hij) ((ev j).map g),
    ← natural hij g, (len C).rk_epic_seq (hs i).epic, add_comm]
  apply add_le_add le_rfl
  rw [← (len C).rk_seq_monic _ (hs j).monic]
  refine (len C).sb_mono (le_inf ?_ ?_)
  · rw [← natural]; exact Mor.range_seq_le _ _
  · rintro _ ⟨x,rfl⟩
    exact ((hs j).exact _).mpr ⟨tr X hij x, (Mor.seq_apply ..).symm⟩

private theorem upper (h : ShortExactA f g) (hij : i ≤ j) (hjk : j ≤ k) :
    (len C).rk (tr Y (hij.trans hjk)) ≤ (len C).rk (tr X hjk) + (len C).rk (tr Z hij) := by
  rw [← tr_tr _ hij hjk]
  refine (rk_split (shape.short_iff.mp h j).exact _ _).trans ?_
  rw [natural hjk f, ← natural hij g]
  exact add_le_add ((len C).rk_seq_le_left _ _) ((len C).rk_seq_le_right _ _)


theorem live_exact (h : ShortExactA f g) :
    (⨆ i, live Y i) = (⨆ i, live X i) + (⨆ i, live Z i) := by
  apply le_antisymm
  · refine iSup_le fun i => le_trans ?_ (add_le_add le_rfl (le_iSup (live Z) i))
    rw [live.eq_def Z, ENNReal.add_iInf]
    refine le_iInf fun j => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hij => le_trans ?_ (add_le_add (le_iSup (live X) j) le_rfl)
    rw [live.eq_def X, ENNReal.iInf_add]
    refine le_iInf fun k => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hjk => (live_le Y (hij.trans hjk)).trans ?_
    rw [← ENNReal.ofReal_add ((len C).rk_nonneg _) ((len C).rk_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (upper h hij hjk)
  · rw [ENNReal.iSup_add_iSup (fun i j =>
      ⟨max i j, add_le_add (live_monotone X (le_max_left ..)) (live_monotone Z (le_max_right ..))⟩)]
    refine iSup_mono fun i => le_live _ fun _ hij =>
      (add_le_add (live_le X hij) (live_le Z hij)).trans ?_
    rw [← ENNReal.ofReal_add ((len C).rk_nonneg _) ((len C).rk_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (lower h hij)

variable (C)

def length : Length (SeqA C) ℝ≥0∞ where
  toFun U := ⨆ i, live U i
  add := live_exact
  nonneg _ := zero_le
  zero := by
    refine le_antisymm (iSup_le fun i => (live_le_len _ i).trans ?_) (zero_le)
    change ENNReal.ofReal (len C 0) ≤ 0
    simp

variable {C} (X)

theorem length_eq : length C X = ⨆ i, live X i := by rfl

theorem live_le_length (i) : live X i ≤ length C X := le_iSup (live X) i

@[simp] theorem live_const (Y : C) (i) :
    live (const C Y) i = ENNReal.ofReal (len C Y) :=
  le_antisymm (live_le_len _ i) (le_live _ fun _ _ => by simp)

@[simp] theorem length_const (Y : C) :
    length C (const C Y) = ENNReal.ofReal (len C Y) := by simp [length_eq]

end OAI.CategoryTheory.Langlands.SeqA
