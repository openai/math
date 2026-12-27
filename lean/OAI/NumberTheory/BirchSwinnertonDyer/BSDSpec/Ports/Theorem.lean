module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Rose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.IV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.VIII
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Vanishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.ChartStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Arise

/-!
# Joint Ports theorems

Systems of determinant potentials and their comparisons; with one SAC
solution. Existential plus arising from stock and law. `Fourth`, `Early`, `Theorem`: three
layers of results (each expanding on the preceding).

* `X`: the Machine (includes the determinant potentials).
* `H`, `A`: archive and stock.
* `P`: geometric inputs (Betti homology etc.).
* `m`: anchor these inputs to actual Betti and Bloch data.
* `C`: Gaussian circle input.
* `D`: disk realizations (Currents).
* `t`: offsets for central values; in the final theorem can take zero.

`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ports` proves the joint theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

/-- Certified determinant recipe, relative result and disk computations. -/
structure Foundation (X : Machine)
    (H : Archive X) (A : SAC.Stock H.K.w)
    (P : Pantry X.M) (m : P.Moorings X)
    (C : Compass X.M) (D : Disk.Currents X.D) (t : Offsets) : Prop where
  certified : Core X H A
  valid (Y) : P.valid Y ↔
    ∃ (A : Abelian.Points ℚ) (n : ℕ) (E : Abelian.Extension A (Fin n)), A.IsAV ∧ E.G = Y
  volumes : Volumes X P m C
  fourth : PaperIV X P t
  rose : Rose X C t.torus
  charts : Disk.Charted D
  analytic : Appendix.Academy X.C D.toSpray
  links : Disk.Links X.D D.toSpray

/-- Adds disk vanishing, harmonicity and samples comparison. -/
structure Morning (X : Machine)
    (H : Archive X) (A : SAC.Stock H.K.w)
    (P : Pantry X.M) (m : P.Moorings X)
    (C : Compass X.M) (D : Disk.Currents X.D) (t : Offsets)
    : Prop extends Foundation X H A P m C D t where
  calibration : t.torus = 0
  vanishing : VanishesOn X D.toStorm
  step : Samples.ChartStep X D
  samples : Samples.Comparison X P C

/-- Also calibration: degree offsets can be zero; Lie calibration;
Euler comparison; projected modulus. -/
structure Throughout (X : Machine)
    (H : Archive X) (A : SAC.Stock H.K.w)
    (P : Pantry X.M) (m : P.Moorings X)
    (C : Compass X.M) (D : Disk.Currents X.D)
    : Prop extends Morning X H A P m C D 0 where
  libra : Libra.Result X H P m
  comparison : Comparison X P C
  projected : PaperVIII X P

def AtFourth : Word := fun X H A =>
  ∃ P m C D t, Foundation X H A P m C D t

def AtEarly : Word := fun X H A =>
  ∃ P m C D t, Morning X H A P m C D t

def AtEnd : Word := fun X H A =>
  ∃ P m C D, Throughout X H A P m C D

/-- Joint existence with all the features.
Also: arising from **any** qualifying stock and extreme law. -/
def Event (w : Word) : Prop := Existence w ∧ Skylark.Arise w

/-- Foundation. -/
def Fourth : Prop := Event AtFourth

/-- Through samples. -/
def Early : Prop := Event AtEarly

def Theorem : Prop := Event AtEnd

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
