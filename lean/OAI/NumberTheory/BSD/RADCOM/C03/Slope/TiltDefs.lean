module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TransportFlag

/-!
# Tensor compatibility with tilt

We use arbitrary flags of finite second moment. The class takes indices
`Fin n` to avoid universe issues; this is equivalent to arbitrary finite
types by reindexing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace Deg
variable {C : Sheet} [C.Length] [C.Complete]
    (D : Deg C.Cut ℝ) {ι : Type*} [Fintype ι] {U : C.Cut}

/-- Add finitely many flag pairings with regular cuts. U is normally
the full cut bounding all regular cuts. The definition does not mention
the host object label, allowing tensor rules without casts. -/
def tilt (x : ι → U.Flag) : Deg C.Cut ℝ :=
  D.plus fun X => ∑ i, pair (x i) (indic (U.bound X))

@[simp] lemma reg_tilt (x : ι → U.Flag) : (D.tilt x).Reg = D.Reg := rfl

lemma deg_tilt (x : ι → U.Flag) (X : C.Cut) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic (U.bound X)) := rfl

@[simp] lemma tilt_empty [IsEmpty ι] (x : ι → U.Flag) : D.tilt x = D := by
  simp [tilt, plus]

end Deg

namespace Coh
variable (W : Coh) [W.Metric]

/-- Tilted tensor compatibility on bundles. Intended under `[W.Strict]`
(or at least strict tensor generic functor) since product flags are used
on the product's generic fiber without transport. -/
class TiltCompat : Prop where
  mul {A B} (hA : W.Bundle A) (hB : W.Bundle B)
    {n : ℕ} (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag) :
    ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope

instance [W.TiltCompat] : W.TensorCompat where
  mul hA hB := by
    simpa only [Deg.tilt_empty, slope] using TiltCompat.mul hA hB Fin.elim0 Fin.elim0

end Coh
end OAI.NumberTheory.BSD.RADCOM
