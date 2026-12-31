module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Boost

/-!
# Horizontal meaning of a digit row pack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit Measurements

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D]

/-- Lattice template encoded by a finite list of rows.
Only their coefficients are used; depths are overwritten. -/
def imageAt (rs : List (Row p D)) (t : ℝ) : Raw p (DA p D) :=
  Sweep.field rs (fun _ => t) 0

lemma field_at (rs : List (Row p D)) (d : ℝ → ℝ) (u : ℝ) :
    Sweep.field rs d u = imageAt rs (d u) := by
  rw [imageAt,Sweep.field_eq,Sweep.field_eq]; rfl

lemma imageAt_between (rs : List (Row p D)) {t : ℝ} (ht : 0 ≤ t) :
    Between 0 t (imageAt rs t) :=
  rows_between ht fun _ hr => by rw [Sweep.lined rs hr]

variable [Finite D] {X : Type} [Finite X]

def spanned (p : ℕ) [Fact p.Prime] (f : X → D) :=
  (inc p _).comp (Measurements.Reading.combine p (DA.ι p ∘ f))

omit [Finite D] in
lemma spanned_add (f g : X → D) (z : X → AinfC p) :
    spanned p (f+g) z = spanned p f z + spanned p g z := by
  classical
  suffices spanned p (f+g) = spanned p f + spanned p g by rw [this]; rfl
  apply Measurements.Reading.linear_ext
  intro x
  simp [spanned]

namespace Battery

def rail (rs : List (Row p D)) : Battery p D where
  I := {r // r ∈ rs}
  finite := List.finite_toSet _ |>.to_subtype
  test r := r.val.reading
  valid r := r.val.valid_reading

lemma holds_rail (rs : List (Row p D)) (z d) :
    (rail rs).Holds z d ↔ spanned p id z ∈ imageAt rs d := by
  rw [imageAt,Sweep.field_eq,Submodule.mem_inf]
  simp only [Submodule.mem_iInf]
  have h0 : spanned p id z ∈ std p _ := ⟨_,rfl⟩
  constructor
  · intro h
    refine ⟨h0, fun r hr => ?_⟩
    exact ⟨h0,(r.mem_reading d z).mp (h ⟨r,hr⟩)⟩
  · rintro ⟨-,h⟩ ⟨r,hr⟩
    exact (r.mem_reading d z).mpr (h r hr).2

local notation "send" => Measurements.Reading.gather p

lemma via (rs : List (Row p D)) (f : X → D) (z d) :
    (rail rs).Holds (send f z) d ↔ spanned p f z ∈ imageAt rs d := by
  rw [holds_rail,spanned,LinearMap.comp_apply,← LinearMap.comp_apply
    (f := Measurements.Reading.combine p _) (g := send f), Measurements.Reading.combine_gather]
  exact Iff.rfl

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (c : LocalScene p N) (ap : Apt N)

lemma run_rail (m : ℝ) (w : Sweep p) (rs : List (Row p D)) (s : ℕ) :
    run c ap m (rise s) w (rail rs) = c.packet ap 0 (w.take m rs s) := by
  unfold LocalScene.packet run assays
  refine congrArg (putHeat c ap D 0 m ⊔ ·) ?_
  apply le_antisymm
  · apply iSup_le
    rintro ⟨r,hr⟩
    have h : Sweep.focus r (w.shape s) ∈ (w.take m rs s).rows :=
      List.mem_map.mpr ⟨r,hr,rfl⟩
    refine le_iSup₂_of_le _ h ?_
    rw [w.depth rs h]
    exact le_rfl
  · refine iSup₂_le fun r hr => ?_
    rw [w.depth rs hr]
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hr
    exact le_iSup_of_le ⟨r,h⟩ le_rfl

end Battery
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
