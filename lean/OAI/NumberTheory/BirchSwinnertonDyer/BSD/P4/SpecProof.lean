module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Belt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflect

/-!
# Specialization comparison

## Argument

The pair over arithmetic Shore objects is known to realize
the reference recurrence: with the arithmetic rope and endpoint lines.
Everything lifts to the full subcategory on which archival Y is functorial,
hence the belt (the archival pair) realizes this same recurrence
with archived rope and lines.

On the other hand the analytic pair specializes to a pair
realizing the recurrence with the specialized rope and lines.
Taking the head (specializing) removes clock twists.
Thus the two realizations match operation by operation:
for rope operations use that we do not change arithmetic
choices, and for endpoint lines also that the representatives
at cutoff zero compute the archival maps.

This gives equality on the nose after complexifying.

## Implementation

Match the specialized rope with the archived rope
by a morphism whose components are identity.
It induces a pair comparison identity lanewise, hence equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3.Paired

namespace Rope
variable {C : Type*} [Category* C] [Preadditive C]
    {P : Config} {X : Sys P C}

lemma Lines.Inter.same {Y : Sys P C} {R : ℤ → C} {L : Lines X R} {M : Lines Y R}
    {f : X ⟶ Y} (h : L.Inter M f (fun _ => 𝟙 _)) (s : Script P) :
    s.blocks L = s.blocks M := by
  refine Blocks.get_ext fun t n => ?_
  simpa only [Category.comp_id,Category.id_comp] using ((h.blocks s).get t n).symm

lemma matchPairs (U V : Pair C ℤ) (e : U.R = V.R) (g : U.blocks ≍ V.blocks) : U = V := by
  rcases U; rcases V
  rw [Pair.mk.injEq]
  exact ⟨e,g⟩

end Rope

open Rope Depth P3.Vol P3.Stars
namespace Pond.KeepsTime
variable {ι M : Type} [DecidableEq ι] {p : P3.Stars.Aster ι Unit → Prop} {W : M → Window}
    {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {X : Pond p W (PropCat C)} (h : X.KeepsTime)

@[instance_reducible]
def specialize : h.twist.map (PMCat.head C) ⟶ X where
  app _ := 𝟙 _
  naturality e :=
    (Category.comp_id _).trans <| ((h.twist.map_step ..).symm.trans (h.head_step e)).trans
      (Category.id_comp _).symm

end Pond.KeepsTime

namespace OpenPort
open Shore
variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U : Entries S)
local notation "F" => shortFleet B S hs
local notation "c" => home B S hs

@[instance_reducible]
def wrapped : Sys P₀ (SoundAt B.R S) :=
  (F).bridge.sys ((c).soundAt U)

lemma wrapped_forget :
    (wrapped B S hs U).map (OnObj.forget _) = B.rrope hs U.property := rfl

@[instance_reducible]
def harness : Lines (wrapped B S hs U) (envelope B S hs U).R where
  give := (B.rlines hs U.property).give
  take := (B.rlines hs U.property).take

lemma envelope_realizes :
    (program P₀).Realizes (envelope B S hs U) (harness B S hs U) :=
  .of_map (OnObj.forget _) (B.enter_realizes hs U.property)

lemma belt_realizes :
    (program P₀).Realizes (belt B S hs U)
      ((harness B S hs U).map (archYFun B.R S)) :=
  (envelope_realizes B S hs U).map (archYFun B.R S)

@[instance_reducible]
def loosen :
    ((F).sys U).map (PMCat.head _) ⟶ (wrapped B S hs U).map (archYFun B.R S) :=
  (F).bridge.hom ((c).keepY U).specialize

private lemma square_id {C : Type*} [Category* C] {X Y : C} {a b : X ⟶ Y}
    (e : a = b) : a ≫ 𝟙 _ = 𝟙 _ ≫ b :=
  (Category.comp_id a).trans (e.trans (Category.id_comp b).symm)

lemma square_flash {R : P2.Realization} {X Y : Calm R} (x : Good X.toShore) (y : Good Y.toShore)
    (f : X ⟶ Y) (h : f.carry.In S) :
    (PMCat.head _).map (flashMap S f) ≫ 𝟙 _ =
      𝟙 _ ≫ (archYFun R S).map (X := ⟨X.toShore.restrict S,x⟩) (Y := ⟨Y.toShore.restrict S,y⟩)
        h.restrict := by
  have := square_id (archY_eq _ 0 0 (arch_mem_opens S) y (f.rep 0)).symm
  exact this

lemma inter_belt :
    (((F).lines U).map (PMCat.head _)).Inter
      ((harness B S hs U).map (archYFun B.R S))
      (loosen B S hs U) (fun _ => 𝟙 _) where
  give n i := by
    have := square_flash S ((c).good U.obj ((F).cell 0 n i)) (B.good_lane U.obj n)
      (B.give D₀ U.obj i) (B.give_in D₀ U.obj i)
    exact this
  take n i := by
    have := square_flash S (B.good_lane U.obj n) ((c).good U.obj ((F).cell 0 n i))
      (B.take D₀ U.obj i) (B.take_in D₀ U.obj i)
    exact this

lemma specialize_pair :
    ((F).pair U).map (PMCat.head _) = belt B S hs U := by
  refine matchPairs _ _ rfl (heq_of_eq ?_)
  exact (((F).realizes U).map (PMCat.head _)).blocks.trans
    (((inter_belt B S hs U).same _).trans (belt_realizes B S hs U).blocks.symm)

lemma specialize_manifest :
    ((F).manifest.obj U).map (EntCat.head _) =
      (belt B S hs U).map (PropCat.complexify _) :=
  congrArg (Pair.map (PropCat.complexify _)) (specialize_pair B S hs U)

lemma specialize_analytic :
    ((analytic B S hs).obj U).map (EntCat.head _) =
      (belt B S hs U).map (PropCat.complexify _) := by
  unfold analytic
  rw [analyticAdd_eq]
  exact specialize_manifest ..

end OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
