module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Tree
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Stocks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Harvest.Local
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot

/-!
# Generic charter
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Grove

open Tender

variable {B : Backdrop} {W : WireSys B.N} {t : Tree g B W}
  {s : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {N : ℕ}

namespace Tree

theorem Author.charter (h : t.Author s) (q : Fuel) : (t.bureau q).GCharter s where
  settled U := {
    can := by
      intro x D hx hd
      change g.Variegated s U x at hx
      exact can_of_ripe (p := t.purse x) hd fun E =>
        (hx.cascade_packet E.cascade).mono fun _ hi => h.purse_ripe hi
    ext := by
      let r : Harvest g Unit B W := ⟨fun _ => 0,fun _ => t.harvest⟩
      have hr : r.Local := fun _ _ _ _ => h.site.locality
      intro x y D m _ _ he hd
      exact hr.ext_ok (q := q) (d := g.district s _) he hd
  }

end Tree

end Grove
end OAI.NumberTheory.Langlands.ArithmeticShtukas
