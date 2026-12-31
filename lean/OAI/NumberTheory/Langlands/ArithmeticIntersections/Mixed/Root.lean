module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs
public import OAI.ArithmeticGeometry.Langlands.LetterDefs

/-!
# Contacts and returns

Definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open AinfOrder
variable {p : ℕ} [Fact p.Prime]

def Thick (δ : ℚ) (y : AinfC p) : Prop := boxBracket p δ ∣ y

def IsRoot (y : AinfC p) : Prop := ∃ δ : ℚ, 0 < δ ∧ Thick δ y

variable {F : GField} (r : Request F) (ι : F →+* Cp p)

def σ (h : F.G) : F →+* Cp p := ι.comp (h⁻¹).toAlgHom.toRingHom
def twig (k : ℤ) (h : F.G) : AinfOrder p F := branch p (σ ι h) (-k)

namespace Request

def At (e : ℕ) : Prop := Uniform (σ ι r.g) r.π e
def Local : Prop := ∃ e, r.At ι e

def sheet : Set (AinfOrder p F) := AinfOrder.sheet p (σ ι r.g) 0

def letter (y : AinfC p) : AinfOrder p F := motion p (r.sheet ι) r.π y

def Close (y y' : AinfC p) (d : ℚ) : Prop :=
  boxSlice p (r.letter ι y) d = boxSlice p (r.letter ι y') d

def Hits (k : ℤ) (h : F.G) (y : AinfC p) (d : ℚ) : Prop :=
  boxSlice p (r.letter ι y) d = boxSlice p (twig ι k h) d

def Return (k : ℤ) (h : F.G) : Prop :=
  r.sheet ι = AinfOrder.sheet p (σ ι h) (-k)

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

