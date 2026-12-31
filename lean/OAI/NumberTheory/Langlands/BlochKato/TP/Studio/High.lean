module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Palette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw

/-!
# Raw high grids and envelopes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}

namespace Packets

variable (P : Packets K) (b : ℕ → ℝ)

@[simp] lemma space_bed : (P.space b).bed = P.bed b := rfl

lemma space_null (d : Paint K) : (P.space b).Null d ↔ P.Null d := Iff.rfl

/-- Concrete grid world. -/
abbrev world (T : Point.Transfer E Scale.uf.ultra s κ) : Grid.World (Pole K) (Seam K) :=
  ⟨P.space b, E, s, κ, T⟩

@[simp] theorem world_space (T : Point.Transfer E Scale.uf.ultra s κ) :
    (P.world b T).s = P.space b := rfl

end Packets

namespace Raw

/-- Grid system of the signed stages. -/
abbrev system (U : Raw P b T) : Grid.System (P.world b T) where
  stage n :=
    { V := U.M n
      W := U.X n
      c := U.c n }

/-- Envelope of a rectangular gauge: on each high piece use the lifted gauge. -/
def sheet (U : Raw P b T) (I : ℕ → Type) (g : Grid.Gauge U.system) :
    Submodule T.target.R (U.ambient I) :=
  ⨆ d : HD I K, ⨆ (_ : (P.hbar I b).High d), g.lift.val (reps d)

lemma system_w (U : Raw P b T) {I : ℕ → Type} (d : HD I K) :
    U.system.w (reps d) = U.w d := rfl

/-- Full gauge. -/
def full (U : Raw P b T) : Grid.Gauge U.system :=
  ⟨fun d ↦ U.system.w d⟩

variable {U : Raw P b T} {I : ℕ → Type}

lemma full_rectRule (U : Raw P b T) : U.full.RectRule :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ hw _ ↦ hw⟩

lemma val_le_sheet (g : Grid.Gauge U.system) {d : HD I K} (hd : (P.hbar I b).High d) :
    g.lift.val (reps d) ≤ U.sheet I g :=
  le_iSup₂_of_le d hd le_rfl

end Raw

/-- The stronger stage hypotheses beyond those for Raw: all-width signed laws. -/
structure Packets.Saw (P : Packets K) {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    (X : Paint K → Submodule R V) : Prop where
  mono {d e} : P.Null d → P.Null e → d ≤ e → X d ≤ X e
  meet {d e x m} : P.Null d → P.Null e → d ≤ e → 0 ≤ m →
    (e.1 x - d.1 x) ⊓ m = 0 → X d ⊓ X (e - mark x m) ≤ X (d - mark x m)
  test {d q m a x y} : x ≠ y → P.Null d → 0 ≤ q → q ∈ P.null → 0 ≤ m → 0 ≤ a →
    (P.space 0).test q m a →
    X (d - seam x y q) ≤ X (d - mark x m) ⊔ X (d - mark y a)

namespace Raw

def Teethed (U : Raw P b T) : Prop := ∀ n, P.Saw (U.X n)

lemma OK.system_ok_of_space {U : Raw P b T} (h : U.OK) (hs : U.Teethed)
    (hok : (P.space b).OK) : U.system.OK where
  space := hok
  finite := h.finite
  stage n :=
    { space := hok
      nonneg := h.nonneg n
      length := h.length n _
      vanish := fun {d i} ↦ (h.source n).zero i d
      mono := (hs n).mono
      meet := (hs n).meet
      crt := by
        intro d x m p hm hp hd hw
        have t := (h.source n).crt x hm hp hd _ hw
        unfold Bar.Cover at t
        rw [map_add, ← sub_sub, sub_add_eq_add_sub, sub_add_cancel, sub_add_cancel,
          sub_add_cancel, sup_comm] at t
        exact t
      test := fun hxy hd hq ↦ (hs n).test hxy hd hq.1 hq.2 }

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
