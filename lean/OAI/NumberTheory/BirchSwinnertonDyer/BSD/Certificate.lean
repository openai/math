module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Abs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

instance {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] (z r : 𝕜) :
    PreservesDel (Depth.EntCat.center (C := C) z r) where
  map_del h := Depth.Delayed.center h z r

namespace P6.Translate


/-- Fix context, punctures S, and a pair of admitted primaries compared over
the Tate shift by +1. -/
structure Setup where
  C : Context
  S : Finset Nat.Primes
  hs : Guarded S
  H : Entries S
  V : Entries S
  iso : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate

namespace Setup

@[instance_reducible] def entry (X : Setup) (i : Bool) : Entries X.S := Bool.rec X.V X.H i

/-- `false`: V on stars, unit spectator. `true`: H on stars, Tate spectator. -/
abbrev epoch (X : Setup) (i : Bool) : Epoch := ⟨X.C, X.S, X.hs, X.entry i⟩

abbrev source (X : Setup) := X.epoch false

abbrev target (X : Setup) := X.epoch true

end Setup

/-- A choice of disjoint axes sets: star block and one fresh axis. -/
structure Stage extends Setup where
  s : Finset ℝ
  y : ℝ
  t : Finset ℝ
  zone : C.Zone t
  split : SplitZone s {y} t

namespace Stage

variable {I : Type} (X : Stage)

lemma starZone : X.C.Zone X.s := X.zone.mono X.split.sub_left

lemma specZone : X.C.Zone {X.y} := X.zone.mono X.split.sub_right

/-- First category. -/
abbrev Stars := PCat (X.source.base X.s .spark)

/-- Spectator window. -/
abbrev specWX (u : I → ℝ) := X.specZone.wx u

/-- Second category. -/
abbrev Specs := X.C.exactCat {X.y} Bgt.spark.u

/-- Joint PCat. -/
abbrev Play := PCat (X.source.base X.t .spark)

abbrev yy : ↥({X.y} : Finset ℝ) := ⟨X.y, Finset.mem_singleton_self _⟩

@[instance_reducible] def specAtom (i : Bool) : Wrd ↥({X.y} : Finset ℝ) :=
  Bool.rec 1 (.ins (.plus Primary.tate) X.yy 0) i

abbrev specMark (u : I → ℝ) : Cut (X.specWX u).T :=
  (X.C.tateMarker (X.specWX u).b.u).atCut X.yy

abbrev specTray (u : I → ℝ) (i : Bool) : (X.specWX u).Tray :=
  ⟨fun _ => X.specAtom i, [X.specMark u]⟩

abbrev specSlot (u : I → ℝ) (i : Bool) :=
  (X.specZone.ink u).slot (X.specTray u i).w (X.specTray u i).ps

/-- The Spark to compare. -/
abbrev spark (i : Bool) : Epoch.Short X.s ⥤ X.Stars :=
  (X.epoch i).spark X.starZone none 0

/-- Compare over shift by 1. -/
structure Certificate where
  pair : BiAdd X.Stars X.Specs X.Play
  unit : Nonempty (pair.right (vunit _) ⋙ PCat.evalEntire _ () ≅ PCat.evalEntire _ ())
  shift {d : (X.specWX Bgt.spark.u).T} {U T : X.Specs} :
    RepAt (X.specSlot Bgt.spark.u false) d U →
    RepAt (X.specSlot Bgt.spark.u true) d T →
    Nonempty (X.spark false ⋙ pair.right U ⋙ PCat.evalEntire _ () ≅
      X.spark true ⋙ pair.right T ⋙ PCat.evalEntire _ () ⋙
        FKar.map (Depth.EntCat.center (1 : ℝ) 1))

end Stage

end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
