module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.CoordSingle
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face

/-!
# Coordinate faces (two colors)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD
namespace C05
namespace DWall

variable {ι κ : Bool → Type}

def coord (b : Bool) (i : ι b) : DWall ι := ⟨b, Wall.coord i⟩

theorem cost_coord (b : Bool) (i : ι b) :
    (coord b i).cost = DWidth.single b ((Col.axis i).sq ℝ) := rfl

@[simp] theorem coord_fst (b : Bool) (i : ι b) : (coord (ι := ι) b i).1 = b := rfl

@[simp] theorem coord_inj {b} {i j : ι b} :
    coord (ι := ι) b i = coord b j ↔ i = j := by simp [coord]

theorem coord_ne {b c} (h : b ≠ c) (i : ι b) (j : ι c) : coord (ι := ι) b i ≠ coord c j :=
  fun e => h (congrArg fst e)

theorem pad_coord (b) (i : ι b) (e : DInc ι κ) :
    (coord b i).pad e = coord b (e b i) :=
  congrArg (mk b) (Wall.pad_coord i (e b))

end DWall

namespace DFace

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

def coord (t : ∀ b, ι b → ℝ) : DFace ι :=
  fun b => Face.coord (t b)

@[simp] theorem coord_apply (t : ∀ b, ι b → ℝ) (b : Bool) :
    coord t b = Face.coord (t b) := rfl

variable {s t : ∀ b, ι b → ℝ} {c : Bool} {i : ι c}

@[simp] theorem thick_coord (t : ∀ b, ι b → ℝ) (c) (i) :
    (coord t).thick (.coord c i) = max 0 (t c i) :=
  Face.thick_coord ..

@[simp] theorem coord_mem_coord :
    DWall.coord c i ∈ (coord t).support ↔ 0 < t c i :=
  mk_mem_support.trans (Face.coord_mem_coord ..)

theorem mem_support_coord {w} :
    w ∈ (coord t).support ↔ ∃ c i, 0 < t c i ∧ DWall.coord c i = w := by
  refine ⟨fun h => ?_, by rintro ⟨_, _, hi, rfl⟩; exact coord_mem_coord.mpr hi⟩
  rcases w with ⟨c, u⟩
  obtain ⟨i, hi, rfl⟩ := (Face.mem_support_coord ..).mp (mk_mem_support.mp h)
  exact ⟨c, i, hi, rfl⟩

theorem dim_coord (t : ∀ b, ι b → ℝ) :
    (coord t).dim = Nat.card {i // t false i ≤ 0} + Nat.card {i // t true i ≤ 0} := by
  simp [dim, Face.dim_coord]

theorem point_coord : (coord t).Point ↔ ∀ b i, 0 < t b i := by
  rw [point_iff]
  refine forall_congr' fun b => ?_
  rw [coord_apply, Face.dim_coord]
  let := Fintype.ofFinite {i // t b i ≤ 0}
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  simp [isEmpty_subtype]

@[simp] theorem coord_zero : coord (ι := ι) 0 = ⊥ :=
  funext fun _ => Face.coord_zero

@[simp] theorem free_coord : (coord t).Free (.coord c i) ↔ t c i ≤ 0 :=
  Face.free_coord ..

theorem coord_le_coord (h : ∀ b i, 0 < s b i → 0 < t b i ∧ t b i ≤ s b i) :
    coord s ≤ coord t :=
  fun b => Face.coord_le_coord (h b)

theorem coord_subset_coord (h : ∀ b i, 0 < s b i → t b i = s b i) :
    (coord s).Subset (coord t) :=
  subset_iff.mpr (fun b => Face.coord_subset_coord (h b))

theorem coord_eq_coord (h : ∀ b i, max 0 (s b i) = max 0 (t b i)) : coord s = coord t :=
  funext fun b => Face.coord_eq_coord (h b)

theorem erase_coord (hi : t c i ≤ 0) (h : ∀ j, j ≠ i → s c j = t c j)
    (k : ∀ b, b ≠ c → s b = t b) :
    (coord s).erase (.coord c i) = coord t := by
  funext b
  by_cases e : b = c
  · subst b
    simpa [DWall.coord] using Face.erase_coord hi h
  · rw [erase_ne _ e, coord_apply, coord_apply, k b e]

theorem cuts_coord (hi : s c i ≤ 0) (ht : 0 < t c i)
    (h : ∀ j, j ≠ i → t c j = s c j) (k : ∀ b, b ≠ c → t b = s b) :
    (coord s).Cuts (coord t) (.coord c i) (t c i) := by
  exact Cuts.iff_erase.mpr ⟨coord_mem_coord.mpr ht, erase_coord hi h k, by simp [ht.le]⟩

end DFace
end C05
end OAI.NumberTheory.BSD
