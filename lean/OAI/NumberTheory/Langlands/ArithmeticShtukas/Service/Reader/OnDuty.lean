module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.PayLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.ResizeLaw

/-!
# Full vertical commission status
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}

open Vice

namespace Service.Reader

variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable (Q : WideService g.setup L P)
variable (v : Variable L G.script Multiplier)
variable (R : Q.service.Reader (v.stock G) s Ang)

structure OnDuty (m : Seal.Mode) (x y : s.Packet) (Ω : UFrame Ang)
    (a : Q.service.film.Tariff (bareDepot L m)) : Prop
    extends R.Paid x y Ω a where
  flex : R.Flexible Q v x Ω
  frames : R.Frames Q v m x y Ω
  resizes : (R.bonus x y Ω a).Resizes v m

variable {Q v R}

theorem onDuty [PayLaw] [ResizeLaw]
    {m : Seal.Mode} {x y : s.Packet} {Ω : UFrame Ang}
    {a : Q.service.film.Tariff (bareDepot L m)} {q : Fuel}
    (law : (bareDepot L m).Law)
    (earth : Q.service.Funded q)
    (income : Q.service.CoastLodge g a)
    (raise : Q.CoastResize g m a)
    (live : R.Live x y Ω) (flex : R.Flexible Q v x Ω)
    (hs : (v.stock G).Sound) :
    R.OnDuty Q v m x y Ω a := by
  have hit : R.Hired x y Ω a := ⟨PayLaw.start earth live hs, income⟩
  exact {
    toPaid := PayLaw.paid law hit
    flex := flex
    frames := ResizeLaw.frames law flex hit.toOpen
    resizes := ResizeLaw.resizes law flex hit raise }

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
