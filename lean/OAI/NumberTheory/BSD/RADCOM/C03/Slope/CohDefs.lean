module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-! Bundle slopes and semistability: definitions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh)

/-- Degree on a bundle in the abstract slope framework. Domain on the
global cut lattice (regularity includes typing). -/
def D (A : W.C.Ob) : Deg W.G.Cut ℝ := ⟨W.Reg A, W.deg A⟩

@[simp] lemma D_Reg (A : W.C.Ob) : (W.D A).Reg = W.Reg A := rfl
@[simp] lemma D_deg (A : W.C.Ob) : (W.D A).deg = W.deg A := rfl

def slope (A : W.C.Ob) : SLaw := (W.D A).slope

/-- Untilted tensor compatibility on all bundles. Used under `W.Metric`. -/
class TensorCompat : Prop where
  mul {A B} : W.Bundle A → W.Bundle B → W.slope (A*B) = W.slope A * W.slope B

lemma slope_mul [W.TensorCompat] {A B} (hA : W.Bundle A) (hB : W.Bundle B) :
    W.slope (A*B) = W.slope A * W.slope B :=
  TensorCompat.mul hA hB

/-- Semistable bundle of slope t (including zero). -/
structure Semi (A : W.C.Ob) (t : ℝ) : Prop where
  bundle : W.Bundle A
  eq : W.d A = t * W.r A
  le {X} : W.Reg A X → W.deg A X ≤ t * len X

/-- Semistable of slope zero. -/
def Neutral (A : W.C.Ob) : Prop := W.Semi A 0

variable {W} {A : W.C.Ob}

lemma Neutral.semi (h : W.Neutral A) : W.Semi A 0 := h

lemma Neutral.bundle (h : W.Neutral A) : W.Bundle A := h.semi.bundle

lemma Neutral.eq (h : W.Neutral A) : W.d A = 0 := h.semi.eq.trans (zero_mul _)

lemma Neutral.le (h : W.Neutral A) {X} (hx : W.Reg A X) : W.deg A X ≤ 0 :=
  (h.semi.le hx).trans (zero_mul _).le

lemma neutral_iff :
    W.Neutral A ↔
      W.Bundle A ∧ W.d A = 0 ∧ ∀ X, W.Reg A X → W.deg A X ≤ 0 :=
  ⟨fun h => ⟨h.bundle, h.eq, fun _ hx => h.le hx⟩,
   fun ⟨b, e, l⟩ => ⟨b, e.trans (zero_mul _).symm, fun hx => (l _ hx).trans (zero_mul _).ge⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
