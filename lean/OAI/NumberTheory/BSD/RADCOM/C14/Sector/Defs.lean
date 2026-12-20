module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic

/-!
# Register sectors

Generically direct decomposition, often staying direct on reductions.
Used chiefly for horizontal packet sectors Z.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- A host and sectors. -/
structure Sector (W : Coh) (ι : Type*) where
  E : W.C.Ob
  part : ι → W.G.Back.Cut

namespace Sector
variable {W : Coh} {ι : Type*} (Z : Sector W ι)

/-- Specialization of a part. -/
def bar (v : W.Place) (h : ℝ) (i : ι) : W.C.Back.Cut :=
  v.bar h Z.E (Z.part i)

variable [Fintype ι]

/-- Rational sectors. -/
structure Good : Prop where
  bundle : W.Bundle Z.E
  regular (i) : W.Regular Z.E (Z.part i)
  direct : Direct (W.H Z.E) Z.part

/-- Uniform sectors in a register. -/
structure Even : Prop extends Z.Good where
  register : W.Register Z.E
  len (i) : len (Z.part i) = W.r Z.E / Fintype.card ι

/-- Direct on a reduction. -/
structure Here (v : W.Place) : Prop where
  bar_direct {h : ℝ} : 0 ≤ h → Direct (v.bred h Z.E) (Z.bar v h)

/-- Sum against the sectors. -/
def sum (U : ι → W.G.Back.Cut) : W.G.Back.Cut :=
  Finset.univ.sup fun i => U i * Z.part i

/-- Local sum against the sectors. -/
def lsum (v : W.Place) (h : ℝ) (U : ι → W.C.Back.Cut) : W.C.Back.Cut :=
  Finset.univ.sup fun i => U i ⊛ Z.bar v h i


lemma le_sum (U : ι → W.G.Back.Cut) (i : ι) :
    U i * Z.part i ≤ Z.sum U :=
  Finset.le_sup (f := fun i => U i * Z.part i) (Finset.mem_univ i)

lemma le_lsum (v : W.Place) (h : ℝ) (U : ι → W.C.Back.Cut) (i : ι) :
    U i ⊛ Z.bar v h i ≤ Z.lsum v h U :=
  Finset.le_sup (f := fun i => U i ⊛ Z.bar v h i) (Finset.mem_univ i)

variable {Z}

lemma Good.le (h : Z.Good) (i : ι) : Z.part i ≤ (W.H Z.E).full :=
  h.direct.le i

lemma Even.neutral (h : Z.Even) : W.Neutral Z.E := h.register.neutral
lemma Even.pos (h : Z.Even) : 0 < W.r Z.E := h.register.pos

end Sector
end OAI.NumberTheory.BSD.RADCOM.C14
