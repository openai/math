module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.RingTheory.Norm.Basic

/-! Notation for Hasse norm theorem and auxiliary characters. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

local notation "QZ" => Multiplicative (AddCircle (1 : ℚ))

/-- A norm from the cyclic extension cut out by `χ`.
Used only in characteristic zero with character of open kernel. -/
def NormFrom {F : Type} [Field F] (χ : GalAbs F →* QZ) (x : Fˣ) : Prop :=
  x ∈ (Units.map (Algebra.norm F (S := IntermediateField.fixedField χ.ker))).range

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Package for constructing global cyclic symbols. The character cuts out an
extension of even degree at real places and degree a multiple of `n`, unramified,
at `S`. Also, the norm class group is detected by `loc`, with local evaluations
controlled at these places. -/
structure CyclicAux (S : Finset (FPlace K)) (n : ℕ) where
  char : GalAbs K →* QZ
  loc (v : Place K) : v.Completionˣ →* QZ
  open_ker : IsOpen (char.ker : Set (GalAbs K))
  unram : ∀ v ∈ S, v.inertia ≤ char.ker
  high : ∀ v ∈ S, n ∣ orderOf (char v.arithFrob)
  loc_finite : ∀ v ∈ S, ∀ (x : v.Completionˣ) (m : ℤ),
    ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ) ^ (-m) →
    loc (.finite v) x = char v.arithFrob ^ m
  loc_real (v : IPlace K) : v.localDegree = 1 → loc (.infinite v) (-1) ≠ 1
  char_real (v : IPlace K) :
    v.localDegree = 1 → char.comp v.loc.toMonoidHom ≠ 1
  norm_iff (y : ∀ v : Place K, v.Completionˣ)
      (_ : {v | y v ≠ 1}.Finite) :
    (∃ x : Kˣ, ∀ v : Place K, NormFrom (char.comp v.loc.toMonoidHom)
      (y v / Units.map (algebraMap K _).toMonoidHom x)) ↔
    (∏ᶠ v, loc v (y v)) = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
