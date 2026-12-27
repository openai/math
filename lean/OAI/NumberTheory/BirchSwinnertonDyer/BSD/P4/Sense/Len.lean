module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.LocalLenOf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy

/-!
# Normalized entropy length of sensor observables

Length (possibly infinite) here, mean Euler formula in `Euler`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} (S : Sense R p I)

open scoped ENNReal

abbrev apply : Obj S.P ⥤ R.sat.RAb :=
  R.apply (p.val ^ S.n) _

abbrev read : S.P ⥤ R.sat.RAb :=
  R.read (p.val ^ S.n) _

abbrev applyReps : reps S.P ⋙ S.apply ≅ S.read :=
  R.applyReps (p.val ^ S.n) _

abbrev len : Len (Obj S.P) ℝ≥0∞ := (R.eyeLen p S.n).precomp S.apply

abbrev eye : LocalLen (Obj S.P) := LocalLen.finite S.len


theorem eye_ok (X) : S.eye.ok X ↔ S.len X ≠ ∞ := Iff.rfl

theorem eye_len (X) : S.eye.len X = (S.len X).toReal := rfl

theorem len_eq (X) :
    S.len X = elen (S.apply.obj X) / ENNReal.ofReal (Realization.eyeUnit p S.n) := rfl

theorem len_reps (x : S.P) :
    S.len ((reps _).obj x) =
      elen (S.read.obj x) / ENNReal.ofReal (Realization.eyeUnit p S.n) :=
  (R.eyeLen p S.n).len_iso (S.applyReps.app x)

def readUnitIso : S.read.obj (vunit S.P) ≅ R.Wmod (p.val ^ S.n) :=
  Log.Raw.Frame.unitIso (Log.RawOver.evaluateFrame (vunit S.P))

theorem len_unit : S.len ((reps _).obj (vunit S.P)) = if S.n = 0 then 0 else 1 := by
  rw [S.len_reps, elen_iso S.readUnitIso]
  change (R.Wmod _).entropy / _ = _
  rw [R.entropy_Wmod]
  split
  · rename_i h; simp [h]
  · rename_i h
    rw [← Realization.eyeUnit_log p h]
    exact ENNReal.div_self (ENNReal.ofReal_pos.mpr (Realization.eyeUnit_pos ..)).ne'
      ENNReal.ofReal_ne_top


theorem rk_eq {X Y : Obj S.P} (f : X ⟶ Y) :
    S.len.rk f = erk (S.apply.map f) / ENNReal.ofReal (Realization.eyeUnit p S.n) :=
  ((R.eyeLen p S.n).rk_map_eq_precomp S.apply f).symm

theorem rk_reps {X Y : S.P} (f : X ⟶ Y) :
    S.len.rk ((reps _).map f) =
      erk (S.read.map f) / ENNReal.ofReal (Realization.eyeUnit p S.n) := by
  rw [S.rk_eq]
  congr 1
  change erk ((reps _ ⋙ S.apply).map f) = _
  rw [← erk_comp_mono _ (S.applyReps.hom.app Y), S.applyReps.hom.naturality,
    erk_epi_comp]

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
