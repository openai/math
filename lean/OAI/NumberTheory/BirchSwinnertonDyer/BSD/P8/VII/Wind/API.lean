module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.Sweep

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial
open Common Module
open scoped LocalNorm LocalIntAlgebra

variable (p : Nat.Primes)

local notation "K" => ℚ_[p]
local notation "R" => LocalInt K
local notation "Ω" => AlgebraicClosure K
local notation "S" => LocalInt Ω
local notation "M" => AV.localNeron (J.bc (algebraMap ℚ K))

/-- Néron fiber connectedness everywhere. -/
lemma model_connected : (M).scheme.GeomConnected := by
  exact connected_model (p_exact p)

-- Interface adapted from the module `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR.Grain`.
/-- The Abel-pair chart reaches arbitrary special-fiber nonempty opens,
even imposing an attainable polynomial nonvanishing mod the
maximal ideal on the pair. -/
lemma mobility
    (disc : ∀ {T : Type} [CommRing T], Cpt T → Cpt T → T)
    (nat : ∀ {T U : Type} [CommRing T] [CommRing U] (f : T →+* U) P Q,
      disc (P.map f) (Q.map f) = f (disc P Q))
    (vis : let ok (P : Cpt S) :=
             IsUnit ((derivative (quintic S)).eval P.x) ∨ IsUnit (2 * P.y)
           ∃ P Q, ok P ∧ ok Q ∧ IsUnit (P.x - Q.x) ∧ IsUnit (disc P Q))
    (V : (M).scheme.space.OpenSub)
    (ne : ∃ (k : Type) (_ : Field k) (b : R →+* k)
      (_ : IsLocalHom b) (x : (M).scheme.pt b), V.contains x) :
    ∃ (y : (M).scheme.pts S) (P Q : Cpt S),
      let t := algebraMap S Ω
      let i := algebraMap K Ω
      let j := i.comp (algebraMap ℚ K)
      (M).generic.app i ((M).scheme.map t rfl y) =
        J.α.app j (P.map t) + J.α.app j (Q.map t) ∧
      V.contains ((M).scheme.map (IsLocalRing.residue S) rfl y) ∧ IsUnit (disc P Q) := by
  exact mobility_impl p disc nat vis V ne

/-- Néron basis dual to dx/(2y), x dx/(2y). -/
lemma coordinates :
    ∃ b : Basis (Fin 2) ℚ J.toGS.Lie, J.IsNeronBasis b ∧
      ∀ {T : Type} [CommRing T] (f : ℚ →+* T) (Z : Cpt (DualNumber T)) (z : T),
        Z.x.snd = z * (2 * Z.y.fst) →
        Z.y.snd = z * ((derivative (quintic T)).eval Z.x.fst) →
        (J.toGS.bc f).toLie (J.α.app ((algebraMap T (DualNumber T)).comp f) Z) =
          z • (J.lieBaseChange f (b 0) + Z.x.fst • J.lieBaseChange f (b 1)) := by
  exact coordinates_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
