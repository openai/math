module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Margin
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Test

/-!
# Geometric slots

Each slot in the detector comes from a bundle on the thick curve.
Here and below, bundles are given with (Godement-style) chosen frames,
in particular along the two sets of marks.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry BFlag Surf

variable {k : Type} [Field k] {d n : ℕ} (P : Panel k d)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Positive twist of a slot. -/
abbrev more (T : ℕ) (E : (P.D n).TB ι) : (P.D n).TB ι :=
  E.twist (P.HD n ^ T)

variable [IsAlgClosed k]

/-- Horizontal subspace of the corner. -/
def horSide (m : ι → ℤ) (w : ℕ) (E : (P.D n).TB ι) :
    Submodule k (ι → Band k (Mark d) n w) :=
  (P.mer E ⊓ inside m).map (tip m w)

/-- Input to detection. -/
def slot (T : ℕ) (m : ι → ℤ) (w : ℕ) (E : (P.D n).TB ι) :
    Detection.Slot k (Band k (Mark d) n w) ι where
  H := P.horSide m w E
  V := vertSide m w
  Hplus := P.horSide m w (P.more T E)

/-- Meromorphic elements inside the horizontal bound are determined
by their corner projection even when only W coordinates are retained. -/
def WDetect (m : ι → ℤ) (w : ℕ) (E : (P.D n).TB ι) : Prop :=
  ∀ z ∈ P.mer E, z ∈ inside m →
    (∀ i, Jet.lamp .W * tip m w z i = 0) → z = 0

variable {P} {T w : ℕ} {m : ι → ℤ} {E : (P.D n).TB ι}

lemma mem_horSide {v} :
    v ∈ P.horSide m w E ↔ ∃ z ∈ P.mer E, z ∈ inside m ∧ tip m w z = v := by
  simp only [horSide, Submodule.mem_map, Submodule.mem_inf, and_assoc]

lemma WDetect.zero (h : P.WDetect m w E)
    {z} (hz : z ∈ P.mer E) (hi : z ∈ inside m) (ht : tip m w z = 0) :
    z = 0 :=
  h _ hz hi (fun _ => by simp [ht])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
