module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Resizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService.CoastResize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Flex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Activating width laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

class Vice.ResizeLaw : Prop where
  frames {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {G : GGov g L}
    {s : Stage g.d.N} {Ang : Type} {x y : s.Packet} {Ω : UFrame Ang}
    {P : Nat.Primes} {Q : WideService g.setup L P} {v : Variable L G.script Multiplier}
    {R : Q.service.Reader (v.stock G) s Ang} {m : Seal.Mode} :
    (bareDepot L m).Law → R.Flexible Q v x Ω → R.Open x y Ω → R.Frames Q v m x y Ω
  resizes {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {G : GGov g L}
    {s : Stage g.d.N} {Ang : Type} {x y : s.Packet} {Ω : UFrame Ang}
    {P : Nat.Primes} {Q : WideService g.setup L P} {v : Variable L G.script Multiplier}
    {R : Q.service.Reader (v.stock G) s Ang} {m : Seal.Mode}
    {a : Q.service.film.Tariff (bareDepot L m)} :
    (bareDepot L m).Law → R.Flexible Q v x Ω →
    R.Hired x y Ω a → Q.CoastResize g m a →
    (R.bonus x y Ω a).Resizes v m

end OAI.NumberTheory.Langlands.ArithmeticShtukas
