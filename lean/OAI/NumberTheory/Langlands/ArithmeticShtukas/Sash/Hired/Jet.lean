module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spout

/-!
# Lag spray earned
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission AG
open scoped Ac
open Alidade _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Sash

variable [Serre.Available.{0}] {o : x.Slot H} {k : Census}
    {B : (l.twilight floor).Tables} {r : Sash g l floor}

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTCoarsenAPI (l.roster Unit)]


lemma Hired.sells (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l)) (n : Seal.Mode) :
    Sells B (o.fountain n) (fun z => r.honor z n o) := by
  intro j c a Y slots h z
  have prom : r.Prom (g.plainLag l a Y) j c :=
    ⟨r.holds_late rfl slots h.sunset,h.valid⟩
  exact (eventually_ge_atTop _).mono fun _ hw =>
    (rdy.spout tab v h.fits prom h.sunset hw n z).symm

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
