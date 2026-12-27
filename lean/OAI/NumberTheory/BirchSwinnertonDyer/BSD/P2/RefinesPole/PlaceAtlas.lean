module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine

/-!
# Atlas at two rational places

A compatible choice of atlas for the pole space and its refinements:
uniform pins at infinity and at 2 respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
namespace RefinesPole

def place : Bool → Place ℚ
  | false => .infinite ratInf
  | true => .finite (⟨2, Nat.prime_two⟩ : Nat.Primes)

theorem place_injective : Function.Injective place := by
  intro x y h
  cases x <;> cases y
  · rfl
  · cases h
  · cases h
  · rfl

variable (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
  [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]


def placeAtlas : Atlas P where
  ray b := (ordinary P).comp {
    toFun := fun x => x • Pole.atBase (place b)
    map_zero' := zero_smul _ _
    map_add' := fun _ _ => add_smul ..
    monotone' := fun _ _ h => smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _) }
  mass_ray b x := by
    change mass (ordinary P (x • Pole.atBase (place b))) = x
    simp
  apart_ray {x y} _ _ := by
    change apart (ordinary P (x • Pole.atBase (place false)))
      (ordinary P (y • Pole.atBase (place true)))
    apply RefinesPole.apart_ordinary
    rintro (a|z)
    · by_cases ha : a.base = place false
      · have hn : a.base ≠ place true := by
          intro he
          cases place_injective (ha.symm.trans he)
        exact .inr (by simp [Pole.atBase_inl, hn])
      · exact .inl (by simp [Pole.atBase_inl, ha])
    · exact .inl (by simp)

instance (priority := low) atlasOf : AtlasOf P where
  atlas := placeAtlas P

theorem atlas_ray (b : Bool) (x : ℝ) :
  (atlas P).ray b x = ordinary P (x • Pole.atBase (place b)) := rfl

theorem ordinary_atlas_ray (b : Bool) (x : ℝ) :
  ordinary P ((atlas Pole).ray b x) = (atlas P).ray b x := rfl

instance (priority := low) : ControlsAtlas P where
  controlled_ray _ w :=
    RefinesPole.controlled ((Controlled.const _ _).pole_smul w.expLin)

end RefinesPole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
