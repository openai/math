module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Raw
public import OAI.NumberTheory.BSD.RADCOM.C06.Tagged
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Face

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet
open scoped Quaternion

section
variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]

/-- A pen has single-edge normalization. -/
structure Single (e : Face) (F : Pen T C) : Prop extends F.PD e.supp where
  diag {x y : ℚ} : 0 < x → 0 < y → (F.obj (e.diag x y)).rk = (x : ℝ) + (y : ℝ)

/-- Gap test on external square; basepoint half-identity. -/
def gap (e f : Face) (F : Pen T C) (q : ℍ) : ℝ :=
  SF.gap (fun W => (F.obj (W + (1/2 : ℚ) • HMat.diagId (e.supp ∪ f.supp))).rk)
    e.b f.b e.a f.a q

/-- Place e-sized pen on f. -/
def place (F : Pen T C) (e f : Face) : Pen T C :=
  F.ren f.supp (f.perm e)

end

/-- Aligned anchors criterion. -/
def Anchors (T : Tower) (C : Sheet) [C.Linear KB] [C.Length] [C.Tensor] : Prop :=
  ∀ c : Color, ∃ (e f : Face) (F : Pen T C),
    e.shape = ⟨c,.M⟩ ∧ f.shape = ⟨c,.M⟩ ∧ Disjoint e.supp f.supp ∧
    Single e F ∧ gap e f (F.prod (place F e f)) 1 = 0 ∧
    (c = .M → 0 < gap e f (F.prod (place F e f)) qi)

/-- Alignment theorem. -/
class AlignTheory : Prop where
  anchors [UPTheory] (T : Tower) [T.Laws] (C : Sheet) [C.Ab] [C.Linear KB] [C.Tensor]
    [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.Tag] [C.Length] [C.ProductLength]
    [C.Complete] [C.FullScale] [C.Sat] [Splitting C] : SF.Seed T C → Anchors T C

/-- Synthesis theorem. -/
class SynthesisTheory : Prop where
  tests [UPTheory] (T : Tower) [T.Laws] (C : Sheet) [C.Ab] [C.Linear KB] [C.Tensor]
    [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.Tag] [C.Length] [C.ProductLength]
    [C.Complete] [C.FullScale] [C.Sat] :
    Anchors T C → ∃ Y : Tests T C, Y.Good ∧ Y.Tagged

/-- Construction of quaternionic tests. -/
class Orientation : Prop where
  tests [UPTheory] (T : Tower) [T.Laws] (C : Sheet) [C.Ab] [C.Linear KB] [C.Tensor]
    [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.Tag] [C.Length] [C.ProductLength]
    [C.Complete] [C.FullScale] [C.Sat] [Splitting C] :
    SF.Seed T C → ∃ Y : Tests T C, Y.Good ∧ Y.Tagged

theorem orientation [AlignTheory] [SynthesisTheory] : Orientation where
  tests := fun T => fun C => fun seed => SynthesisTheory.tests T C (AlignTheory.anchors T C seed)

end OAI.NumberTheory.BSD.RADCOM.Ori
