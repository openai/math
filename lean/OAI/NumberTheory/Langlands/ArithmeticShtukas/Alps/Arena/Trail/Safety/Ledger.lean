module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Clinker
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold.Salvage

/-! Any D price admits a proxy family of actual prices. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}

lemma Safety.loan (w : k.Safety A μ) (H : a.Deeds A) :
    ∃ T, k.Loan μ H T := by
  let lo := k.aPrice (A := A) (fun _ => ⊥)
  let hi := k.aPrice (A := A) (fun _ => ⊤)
  choose t e using fun i => (k.shore i).salvage (a.j.level i) (deg (A i))
    (((k.twins i).hold (a.j.level i)).salvager ((k.shore i).coeff (deg (A i))))
    (k.dPrice H i)
  let T : k.Titles A := fun v => t v.1 v.2
  have eq i : k.aPrice T i = k.dPrice H i ⊓ hi i ⊔ lo i := e i
  have s i := (k.shore i).seaD (a.j.level i) (deg (A i)) (H i)
  refine ⟨T,?_,?_⟩
  · exact (((a.dTariff μ).small (k.dPrice H)).meet
      (w.hi.le.left (fun i => (s i).2))).right fun i => le_sup_left.trans (eq i).ge
  · exact Bill.Fits.left ((Bill.fits _ (.of_forall fun _ => inf_le_left)).join
      (w.lo.ge.right (fun i => (s i).1))) fun i => (eq i).le

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
