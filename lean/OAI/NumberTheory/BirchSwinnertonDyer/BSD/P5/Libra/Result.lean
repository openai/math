module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.Moorings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Prove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Caption
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Swing

/-!
# Libra endpoint

On any Basin, read the arithmetic Lie calibration.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open Common Hodge P4 P4.Spec BSDSpec.Libra
open BSDSpec.Abelian BSDSpec.Ports Module
open AnchorImpl

set_option autoImplicit false

namespace Assembly

abbrev ground : Grounding menu where
  a := P6.SampleSpec.atlas
  link := rfl
  F := P6.SampleSpec.actual
  X := double
  ready S := entry_double S
  k := ()
  only _ := rfl
  action p g := double_act p g () ()

variable (B : Basin)

section
variable (Y : GS ℚ) [Y.IsSplitSemiAV]

def n := Module.finrank ℚ Y.Lie

def basis : Basis (Fin (n Y)) ℚ Y.Lie := finBasis _ _

def liftCol (p : Nat.Primes) (i : Fin (n Y)) : Y.primary.dR p :=
  (Tangent.mk_surjective _ _ (Y.emptyMotive.tangentBasis p (basis Y) i)).choose

lemma lift_basis (p) (i) :
    Y.primary.tan p (liftCol Y p i) = Y.emptyMotive.tangentBasis p (basis Y) i :=
  (Tangent.mk_surjective _ _ _).choose_spec

lemma lift_chart (p) (i) :
    Y.cofLieChart p (Y.primary.tan p (liftCol Y p i)) = Y.lieExtend ℚ_[p] (basis Y i) := by
  rw [lift_basis, OneMotive.tangentBasis_apply, OneMotive.cofLieChart_empty,
    LinearEquiv.apply_symm_apply, Y.lieBasisOver_apply]

def labels :
    Labels ground ((moorings B).betti Y.spec (pantry_valid Y)) where
  n := n Y
  e := Lie.ofBasis Y (basis Y)
  per := Y.perMatrix (basis Y)
  col p i := Periods.col p (liftCol Y p i).val
  arch := by
    rw [moorings_betti]
    exact archTag Y (basis Y)
  low := low Y
  kum p i := by
    rw [moorings_betti]
    exact kummerTag Y p _ _ (lift_chart Y p i)

end

section
variable {B} {S : Finset Nat.Primes} (hs : Guard S) {d : Dial}
  (i : Bridge B d S (sill (bead B d)))

local instance : Subsingleton double.obj.ι :=
  inferInstanceAs (Subsingleton Unit)

def reference :
    Reference (archive B).Ω ground ((archive B).recd S hs) d where
  page := (sill (bead B d)).span double
  fits := i.val (ground.tag S)
  lamp := lamp (bead B d)
  sound := lamp_sound (bead B d)
  pitch := lamp_sloped (bead B d)
  jet p := jetAction (bead B d) p
  sectors U :=
    shadows (bead B d) U (i.arch (ground.tag S) (ground.tag S) () () U)

theorem read (Y : GS ℚ) [Y.IsSplitSemiAV]
    (h : pantry.ready S Y.spec (pantry_valid Y)) :
    Nonempty (Reading (reference hs i) (pantry.tag S Y.spec (pantry_valid Y) h) (labels B Y)) :=
  ⟨{
    page := (sill (bead B d)).span Y.primary
    fits := i.val (pantry.tag S Y.spec (pantry_valid Y) h)
    lyra := lyra (bead B d) Y (basis Y)
    sound := lyra_sound (bead B d) Y (basis Y)
    pitch := lyra_sloped (bead B d) Y (basis Y)
    arch j :=
      soundings (bead B d) Y (basis Y) j
        (i.arch (ground.tag S) (pantry.tag S Y.spec (pantry_valid Y) h) () j ⊤)
    fin p :=
      caption (bead B d) Y (basis Y) p (liftCol Y p) (lift_basis Y p)
        _ (i.fin (pantry.tag S Y.spec (pantry_valid Y) h) (ground.tag S) p)
  }⟩

end

end Assembly

open Assembly

public theorem result (B : Basin) :
    Result (machine B) (archive B) pantry (moorings B) := by
  refine ⟨ground, fun Y y => labels B (Supply.Back y), ?_⟩
  intro S hs d
  obtain ⟨i⟩ := bridge B d S hs
  exact ⟨reference hs i, fun _ y h => Assembly.read hs i (Supply.Back y) h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
