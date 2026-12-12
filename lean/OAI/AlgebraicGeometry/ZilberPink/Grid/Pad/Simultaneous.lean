module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Sharp

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Matrix
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

/-- Uniform stack. -/
def padSections (I : Type) [FrameIx I] [Finite I] (X : b.Orb Unit) : b.Orb I :=
  stack (fun _ => X)

/-- Entrywise gauge cost constraint. -/
abbrev Limits (k : ★ ℝ) (d : ℝ) {I J : Type} (f : Matrix J I (★ ℂ)) :=
  ∀ j i, Cost k d (cnorm (f j i))

/-- Two-sided gauge costs. -/
def FitsFrame (k : ★ ℝ) (d : ℝ) {I : Type} [DecidableEq I] [Fintype I]
    (g : GL I (★ ℂ)) :=
  Limits k d g.val ∧ Limits k d (g⁻¹).val

section
variable {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]

@[simp] theorem tutti_unit (X : b.Orb Unit) : padSections Unit X = X := stack_unit _

variable (I)

theorem tutti_sup (X Y : b.Orb Unit) : padSections I (X ⊔ Y) = padSections I X ⊔ padSections I Y :=
  stack_sup (fun _ => X) (fun _ => Y)

theorem tutti_inf (X Y : b.Orb Unit) : padSections I (X ⊓ Y) = padSections I X ⊓ padSections I Y :=
  stack_inf (fun _ => X) (fun _ => Y)

@[gcongr] theorem tutti_mono : Monotone (padSections (b := b) I) :=
  fun _ _ h => stack_mono (fun _ => h)

theorem tutti_sum (J : Type) [FrameIx J] [Finite J] (X : b.Orb Unit) :
    padSections (I ⊕ J) X = tensor (padSections I X) (padSections J X) :=
  stack_sum _

theorem ht_tutti (X : b.Orb Unit) :
    tally (padSections I X) = Nat.card I * tally X := by
  let := Fintype.ofFinite I
  simp [padSections,ht_stack,Nat.card_eq_fintype_card]

theorem scale_tutti {z : ★ ℂ} (hz : z ≠ 0) (X : b.Orb Unit) :
    scale z (padSections I X) = padSections I (scale z X) :=
  scale_stack hz _

@[simp] theorem conj_tutti (X : b.Orb Unit) : conj (padSections I X) = padSections I (conj X) :=
  conj_stack _

theorem Focused.padSections {X : b.Orb Unit} {w : ★ ℝ} (hx : Focused w X) :
    Focused w (padSections I X) :=
  Focused.stack (fun _ => hx)

variable {I}

theorem maps_tutti {f : Matrix J I (★ ℂ)} (hf : Limits k 0 f)
    (X : b.Orb Unit) : Maps f (padSections I X) (padSections J X) :=
  (maps_stacks ..).mpr (fun j i n => scale_le n (hf j i) _)

end

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
