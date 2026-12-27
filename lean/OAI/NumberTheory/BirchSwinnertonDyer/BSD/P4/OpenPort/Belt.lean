module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ArchHub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair

/-!
# Specialization comparison: the static side

There is one recurrence differential on arithmetic endpoint objects,
the paired complex `B.pair`. On Entries it respects zero poles
at the unopened finite places; every lane satisfies the cutoff property.
Thus we may lift the pair to a category on which archival Y
is functorial. Applying this functor gives the arch-realized Y recurrence
on the arithmetic side of specialization.

In particular this differential is *not defined* by specialization:
we retain an actual comparison to all the realization data of
the arithmetic pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Shore Rope Wide P3.Paired

section
variable {C : Type*} [Category* C] [Preadditive C] (P : C → Prop)

@[instance_reducible]
def bag (X : Pair C ℤ) (h : ∀ n, P (X.R n)) : Pair (OnObj P) ℤ where
  R n := ⟨_,h n⟩
  blocks := Blocks.of (fun t n => X.blocks.get t n)
  isDiff := (isDiff_map_iff (OnObj.forget P)).mp X.isDiff

lemma bag_forget (X : Pair C ℤ) (h) : (bag P X h).map (OnObj.forget P) = X := rfl

end

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S)

@[instance_reducible]
def envelope (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S) :
    Pair (SoundAt B.R S) ℤ :=
  bag _ (B.enter hs U.property) (B.good_lane U.obj)

lemma envelope_forget :
    (envelope B S hs U).map (OnObj.forget _) = B.enter hs U.property := rfl

lemma envelope_pair :
    (envelope B S hs U).map (OnObj.forget _ ⋙ Restrict.forget B.R S) = B.pair U.obj :=
  rfl

lemma envelope_get (t n) :
    (OnObj.hom ((envelope B S hs U).blocks.get t n)).under =
      (B.pair U.obj).blocks.get t n := by
  cases t <;> rfl

lemma envelope_delta (t n) :
    (OnObj.hom
      (((envelope B S hs U).blocks - Blocks.basic (envelope B S hs U).R).get t n)).under =
      B.delta U.obj t n := by
  cases t <;> rfl

/-- Archive of the arithmetic recurrence. -/
@[instance_reducible]
def belt (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S) :
    Pair (StaticCat B.R) ℤ :=
  (envelope B S hs U).map (archYFun B.R S)

lemma belt_lane (n) :
    (belt B S hs U).R n = archY (B.lane U.obj n) (opens S) 0 (arch_mem_opens S) :=
  rfl

lemma belt_get (t n) :
    (belt B S hs U).blocks.get t n =
      archYMap (opens S) 0 0 (arch_mem_opens S) ((B.pair U.obj).blocks.get t n) := by
  cases t <;> rfl

lemma belt_delta (t n) :
    ((belt B S hs U).blocks - Blocks.basic _).get t n =
      archYMap (opens S) 0 0 (arch_mem_opens S) (B.delta U.obj t n) := by
  have e : (belt B S hs U).blocks - Blocks.basic _ =
      ((envelope B S hs U).blocks - Blocks.basic _).map (archYFun B.R S) := by
    rw [Blocks.map_sub,Blocks.map_basic]
    rfl
  rw [e,Blocks.map_get,← envelope_delta B S hs U]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
