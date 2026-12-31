module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Chime
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Press.Clapper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Jubilee

/-!
Putting era washer and jaw together.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

section

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Cuisine Jewel Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Diagonal.Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {M : Type}

namespace Press.Hammer

variable {b : Bell s I} (h : Hammer b M) [GeneralizedBooleanAlgebra M]

abbrev test (e : h.jaw.Tape) : b.q.Test := fun w => (h.shell e w).Accept

lemma awarded (P : K)
    (prize : ∀ e : h.jaw.Tape, b.q.Award h.yy (h.test e) ∧ b.q.Award (-h.yy) (h.test e)) :
    h.jaw.Polish (b.q.purse P) := by
  refine h.polish P ?_
  intro e p
  let z : ∀ w, b.q.Signal w _ := fun w => h.signal e (p w)
  have hz : ∀ w, h.test e w (z w).sight := fun w => h.accepts e (p w)
  exact ⟨(prize e).1.washed P z hz, (prize e).2.washed P z hz⟩

end Press.Hammer

end

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter
open Jewel
open scoped Ac

section

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} (d : Drum c)
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)

variable (f : ℂ →L[ℝ] ℝ) (P : Pact W S (h.next hs)) (a : ℚ) (Ω : Worth.Mask g.setup)

local notation "J" => highJaw d i f P a Ω
local notation "B" => bell d i
local notation "H" => hammer d i f P a Ω

abbrev regalia (e : (H).jaw.Tape) : Regalia d where
  p := P
  a := a
  Ω := Ω
  k := VHS.plan
  ξ := ((H).game e).ξ
  r := 1 / 16
  rX := ((H).game e).rX

variable [JubileeLaw]

lemma bright
    (o : d.Offer) (stem : Stem d.b d.G i)
    (fl : P.Floats d.b c.d) (pos : 0 < a)
    (clear : (H).jaw.Clearance)
    (X : W.bg.N.op) :
    (H).jaw.Polish ((B).q.purse X) := by
  have cabinet : d.Cabinet i := (H).cabinet clear
  apply (H).awarded
  intro e
  have crown : (regalia d i f P a Ω e).Crown :=
    ⟨fl, pos, by show (1 : ℝ) / 16 < 1 / 8; norm_num, plan_sound, e.hot⟩
  exact ⟨JubileeLaw.award o stem cabinet crown f, JubileeLaw.award o stem cabinet crown (-f)⟩

lemma held
    (look : LookLaw) (brake : BrakeLaw)
    (o : d.Offer) (stem : Stem d.b d.G i)
    (fl : P.Floats d.b c.d) (ri : P.Rings d.b c.d) (pos : 0 < a) (cash : (J).Cash) :
    (J).Guard := by
  have latch := readyLatch d i f P a Ω look o stem fl ri pos cash
  refine latch.guard brake ?_
  intro r
  obtain ⟨X, hX⟩ := payer d i r o
  exact ⟨_, hX, fun clear => bright d i f P a Ω o stem fl pos clear X⟩

theorem held_high [DrumLaw]
    (look : LookLaw) (brake : BrakeLaw)
    (o : d.Offer) (stem : Stem d.b d.G i) :
    Braked d i f where
  fleeting := vanishing d i f o stem
  guard P' a' Ω' := held d i f P' a' Ω' look brake o stem

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
