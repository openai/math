module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Oar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Voyage.Gulf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid

/-!
# Presenting a vertical reader by post-prefix cruises
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {E : Costumer L} {σ : Seal.Mode}
  {P : Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {G H : Hull g E} {s : Stage g.d.N} {A : Type}
variable {q : Haven g E P σ} {B : Buoy G}
variable {x y : s.Packet} {Z : UFrame A}

structure Mate (q : Haven g E P σ) (B : Buoy G) (x y : s.Packet) (Z : UFrame A) where
  reader : q.service.Reader B.stock s A
  cruise {I J : Type} {U : UFrame I} {V : UFrame J} (v : Voyage U V) :
    Cruise (B.deck v) (Service.tail (Vice.path P x V Z v.ν))
      (shore q.plate (v.sky P x Z) (Vice.wide (Vice.width v.d v.ν)))

namespace Mate

variable (m : Mate q B x y Z)

abbrev fee := m.reader.bonus x y Z q.a

structure Ready : Prop where
  hired : m.reader.Hired x y Z q.a
  tours {I J : Type} {U : UFrame I} {V : UFrame J} (v : Voyage U V) :
    (m.cruise v).Open ∧ m.reader.finalMove x V Z v.d v.ν = (m.cruise v).shift

variable (v : Voyage U V)

abbrev oar {s' : Stage g.d.N} (e : s'.Packet → s.Packet) :
    Oar q B v (VTraj.AddAngle.branch V Z) (v.line P x Z e) :=
  ⟨fun p => q.service.logPages A y p v.ν, m.cruise v⟩

abbrev handle {z : G.Front U} (c : Dock z B v) :=
  c.helix.trans (m.cruise v).helix

end Mate

/-! ## Long and thin comparison goals -/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {d : Donor K}

namespace Mate

def Bump (m : Mate q B x y Z) (sail : Sleigh d q G s)
    {v : Voyage U V} (dock : Dock (G.deck U) B v) : Prop :=
  ∀ ⦃p : Spark g⦄ ⦃i⦄, p.Short → G.Active p i →
    (m.oar v id).LongPay sail dock p i

def Brush (m : Mate q B x y Z) {s' : Stage g.d.N}
    (sail : Sleigh d q H s') (e : s'.Packet → s.Packet)
    {v : Voyage U V} {z : G.Front U}
    (dock : Dock z B v) (k : WestPath H z (v.morning Z)) : Prop :=
  ∀ ⦃p : Spark g⦄ ⦃i⦄, p.Short → G.Active p i →
    (m.oar v e).ThinPay sail dock k p i

end Mate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
