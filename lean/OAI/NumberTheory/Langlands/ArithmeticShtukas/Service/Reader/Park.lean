module

public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeTicket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.VariableStock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Lander Rush Supply Emission
open Vice

variable {E : Type} [Field E] [NumberField E] {g : Config E}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}
variable {G : GGov g K}

variable {s : Stage g.d.N} {Ang : Type} {q : Nat.Primes} {l : g.setup.Scope q}
variable (P : Plate l C S) (v : Variable K G.script Multiplier)
variable (R : P.wideService.service.Reader (v.stock G) s Ang)

/-- Through every narrower journey (same ratio) during a wide trip:
narrow homes can board that wide journey and park on its terminal grilles. -/
def Service.Reader.Bascule (x y : s.Packet) (Ω : UFrame Ang) : Prop :=
  ∀ ⦃I J : Type⦄ ⦃U : UFrame I⦄ ⦃V : UFrame J⦄
    ⦃B : Book s Ang q J⦄ ⦃b : U.Branch V⦄ ⦃d e w W r⦄,
    B.Time x Ω b d w → B.Time x Ω b e W → WidthRatio d e r →
    ∀ ⦃z : v.Layout⦄ ⦃a : P.wideFilm.reel.Layout⦄,
      z.Valid → a.Valid →
      (R.close B b d w).Connects (fun _ => z) (fun _ => a) →
      (R.close B b e W).Connects (fun _ => z) (fun _ => a) →
      ∀ ⦃p : Spark g⦄ ⦃F c : Face⦄ ⦃i : G.Pad U⦄,
        p.Short → p.face ⊆ F → c.Nonempty →
        (G.workPatch p F).Fits ⊤ c F i →
        P.Parks a ((v.dress z).pair d e) c F
          (P.wideService.service.pages y p B) (wide W)
          ((R.close B b e W).resize (fun _ => z) (fun _ => a)) i

end OAI.NumberTheory.Langlands.ArithmeticShtukas
