module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.G.Reset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.BSD.RADCOM.C02
open AR

/-- Slots fuse, as a gate on the array. -/
def Frame.rowsFuse (F : Frame) [Copies F] (A : F) (K I : Slots) :
    F.copy K ▣ F.copy I ▣ A ⟶ᵍ F.copy (K.prod I) ▣ A :=
  (F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse K I ⊠ᵍ F.id A

/-- Slots permutation gate on the array. -/
def Frame.rowsPerm (F : Frame) [Copies F] (A : F) (I J : Slots) (e : I ≃ J) :
    F.copy I ▣ A ⟶ᵍ F.copy J ▣ A :=
  F.perm I J e ⊠ᵍ F.id A

namespace Web

variable {F : Frame} [Copies F] (W : Web F) [BlockData W]

/-- Array cell for A. -/
def cell (A : F) : Cell (fun I => W (F.copy I ▣ A)) where
  stack K I x := F.rowsFuse A K I ▷ᵍ stack K x
  perm I J e x := F.rowsPerm A I J e ▷ᵍ x
  mix I g x := mix I g x

variable [Lat W]

/-- Weak window law for arbitrary endpoints, even in full spaces. -/
def Windows : Prop :=
  ∀ {A : F} (a b : W A), a ≤ b →
    (W.cell A).Win (fun I => stack I fun _ => a) (fun I => stack I fun _ => b)

/-- Corner condition on scalar windows: a point supported on one axis
is the stack of a point there (and bottom elsewhere). -/
def Corner : Prop :=
  ∀ {A : F} {a b : ℝ}, a ≤ b → ∀ (I : Slots) (i : I) (x : W (F.copy I ▣ A)),
    anchor a ≤ x → x ≤ stack I (I.only i (anchor b) (anchor a)) →
    ∃ y : W A, anchor a ≤ y ∧ y ≤ anchor b ∧ x = stack I (I.only i y (anchor a))

end Web

variable {P : Type} {ν : P → ℝ}

/-- Weak windows through-condition for a stage. -/
structure Bare.Windows (S : Bare ν) : Prop where
  gen : S.X.Windows
  loc (v : P) : (S.Y v).Windows

/-- Goal final properties for the metric system before realization. -/
structure Stage.Refined (S : Stage ν) : Prop where
  windows : S.Windows
  corner : S.X.Corner
  corner_loc (v : P) : (S.Y v).Corner
  robust : Robust S
  trimmed : S.Trimmed

end OAI.NumberTheory.HeckeWeil.G
