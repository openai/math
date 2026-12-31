module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Caption
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
Salary stills at a split donor:
time displacement and the resulting folds, clocks, species, tags.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {p₀ : Nat.Primes} (Q : Service g.setup L p₀)
variable (p : Spark g) (b : Take)

/-- Absolute log clocks (low fixed, additive turn lag on each high leg). -/
def absolute (p₀ : Nat.Primes) (p : Spark g) (b : Take) (a : Col) :=
  g.clock.shift ((takeFold g b).lag p₀) (p.colors a)

lemma fold_turns : takeFold g b = g.d.highFold (turns g b.1) :=
  congrArg _ (funext fun i => congrArg (turns g b.1) (Stage.pack_last _ i))

lemma absolute_regular (p₀ : Nat.Primes) (hp : p.Short) (a) :
    g.d.Regular g.clock (absolute p₀ p b a) := by
  rw [absolute,fold_turns]
  refine (hp.short a).regular.shift_highLag (k := turns g _) ?_ ?_ _
  · exact fun _ => Int.natCast_nonneg _
  · exact fun _ _ h => Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))

lemma absolute_chamber (p₀ : Nat.Primes) (hp : p.Short) (a) :
    g.clock.Chamber p₀ (takeFold g b) (absolute p₀ p b a) :=
  (hp.short a).chamber_shift p₀.property.one_lt _

lemma absolute_restored (a) :
    g.clock.fold p₀ (takeFold g b) (absolute p₀ p b a) = (terrain Q p b).colors a ∧
      (terrain Q p b).colors a = p.colors a := by
  refine ⟨?_,rfl⟩
  rw [absolute,ClockData.fold,ClockData.shift_shift]
  simpa using (show p.colors a = (terrain Q p b).colors a from rfl)

lemma terrain_tag (s i) :
    (terrain Q p b).venue.tag s (.inl i) =
      Tag.F ((takeFold g b).turn i) (FieldSetup.Coil.beta p₀) := rfl

lemma terrain_order (side) :
    (g.slot Q.scope).order side = g.d.order :=
  g.slot_order _ _

lemma terrain_species (i) :
    (g.slot Q.scope).step i = (g.d.letter i).toStep g.n := by
  change (((g.d.letter _).map ((Q.scope.perm ^ (g.d.highFold 0).turn i : Equiv.Perm _) : _ → _)).toStep _) = _
  have ht : (g.d.highFold 0).turn i = 0 := by cases i <;> rfl
  rw [ht,zpow_zero]
  rfl

/-- At a split point plain terrain has exactly the species for the fold. -/
lemma terrain_species_split (split : Q.scope.perm = 1) (i) :
    (g.slot Q.scope).step i =
      (g.d.arrangement panel Q.scope.perm (takeFold g b)).step i := by
  rw [terrain_species,Lists.arrangement,split]
  simp only [one_zpow]
  rfl

lemma absolute_ratLen (p₀ : Nat.Primes) (hp : p.Short) (a) :
    g.clock.RatLen (absolute p₀ p b a) :=
  (hp.rat a).shift_lag p₀.property.pos _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
