module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.VJaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw.JawRule

/-!
Engaging a vertical jaw. Coherent across all positive widths.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs) (b : Spark g) (P : Pact W S (h.next hs))
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)
    (ι : Bool) (cfg : Cache.Config ((c.diary I).years W₁))
    (z : (xy b ι).fy → ℂ)
    (ζ : PIT.Qty) (a : ℚ) (Ω : Worth.Mask g.setup)
    (yy : ∀ w, ((((c.diary I).years w).resize cfg.B).venue U .direct (xy b ι).fy i.data).C.Obj → ℝ)

local notation "J" => vjaw c b P i ι cfg z ζ a Ω yy

lemma vjaw_latch
    (look : LookLaw)
    (ready : c.d.Ready) (floats : P.Floats b c.d) (rings : P.Rings b c.d)
    (stem : Stem b (W.G S (h.next hs)) i)
    (valid : ∀ w, ((J).h w).Valid U)
    (axis : z ∈ (xy b ι).fy.cone.tube)
    (pos : 0 < a) (cash : (J).Cash) :
    (J).Latch := by
  have crew : c.d.Crew c.d.vert := .vert
  refine
    { cash with
      sound := strait_sound b ι (zero_lt_one.trans floats.ordered.g_large) pos
      axis := axis
      validity := ?_
      funded := ⟨_,fun w => (floats.current U crew (fun _ => w)).price stem ι pos⟩
      cross := fun le => look c b P ready floats rings (m := i.data) stem ι pos le }
  let button := c.d.vert.buttons W.shop (fun _ : I => W₁)
  refine ⟨button,sequence g,?_⟩
  intro w
  obtain ⟨_,x,y,_⟩ := ((floats.current U crew (fun _ => w)).ready stem ι).age
  exact ⟨valid w,⟨_,x⟩,⟨_,y⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
