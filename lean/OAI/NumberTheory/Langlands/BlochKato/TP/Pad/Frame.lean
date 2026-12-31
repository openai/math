module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PoleChart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Frame

/-! # Pole frame for spectral realization -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

open Spec Poles
variable (P : Type) [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] {n : ℕ}

/-- Insert a plain budget into the displayed local axes. -/
def pack : Plain (Axes n) →ₗ[ℝ] Local P n where
  toFun x := (fun i => box (x (.inl i)), fun q => x (.inr q))
  map_add' _ _ := Prod.ext (funext fun _ => map_add box _ _) rfl
  map_smul' _ _ := Prod.ext (funext fun _ => map_smul box _ _) rfl

@[simp] theorem pack_fst (x : Plain (Axes n)) (i) :
    (pack P x).1 i = box (x (.inl i)) := rfl

@[simp] theorem pack_snd (x : Plain (Axes n)) (i) :
    (pack P x).2 i = x (.inr i) := rfl

@[simp] theorem pack_le_pack (x y : Plain (Axes n)) :
    pack P x ≤ pack P y ↔ x ≤ y := by
  refine ⟨fun h => ?_,
    fun h => ⟨fun _ => box_mono (h _), fun _ => h _⟩⟩
  rintro (i | q)
  · exact (box_le_box ..).1 (h.1 i)
  · exact h.2 q

theorem pack_mono : Monotone (pack P (n := n)) :=
  fun _ _ => (pack_le_pack ..).2

/-- Pole frame. -/
def frame (n : ℕ) : Frame (Axes n) (Local P n) where
  width := (Chart.ofPoles P).lw
  width_mono := (Chart.ofPoles P).lw_mono
  j := pack P
  mono := pack_mono _
  width_j := by rintro (i | i) q <;> simp

variable {P}

/-- Least plain upper bound on a local budget. -/
def unpack (x : Local P n) : Plain (Axes n)
  | .inl i => cover (x.1 i)
  | .inr q => x.2 q

@[simp] theorem unpack_inl (x : Local P n) (i) :
    unpack x (.inl i) = cover (x.1 i) := rfl

@[simp] theorem unpack_inr (x : Local P n) (q) :
    unpack x (.inr q) = x.2 q := rfl

theorem unpack_le (x : Local P n) (y) : unpack x ≤ y ↔ x ≤ pack P y := by
  refine ⟨fun h => ⟨fun i => (cover_le ..).1 (h (.inl i)), fun q => h (.inr q)⟩, ?_⟩
  rintro h (i|i)
  · exact (cover_le ..).2 (h.1 i)
  · exact h.2 i

@[simp] theorem unpack_pack (x : Plain (Axes n)) :
    unpack (pack P x) = x :=
  eq_of_forall_ge_iff fun _ => (unpack_le ..).trans (pack_le_pack ..)
