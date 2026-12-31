module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Oar.Oarlock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Vouchers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Comparisons give balances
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

namespace Mate

variable {m : Mate q B x y Z}

theorem Ready.fits (h : m.Ready) (v : Voyage U V)
    {s' : Stage g.d.N} (e : s'.Packet → s.Packet) :
    (m.oar v e).Fits m.fee where
  steers := (h.tours v).1
  receipt := by
    intro p j hp hj
    have g := h.hired.uniform (Vice.timing P x V Z v.d v.ν) hp le_rfl
    have r := Film.Tariff.Counter.receipt
      ⟨h.hired.final V v.d v.ν hp le_rfl, g.pocket, p.nonempty⟩ hj
    rw [(h.tours v).2] at r
    exact r
  reads := by
    intro p j
    exact congrArg (fun z => q.a.collect p.face p.face (q.service.logPages A y p v.ν)
      (Vice.wide (Vice.width v.d v.ν)) z j) (h.tours v).2

end Mate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {d : Donor K}

namespace Mate

variable [Theme.GrowLaw] [CableKit] [BareLaw] [TicketKit] [Lab.BookLaw]
variable {m : Mate q B x y Z} {v : Voyage U V}

theorem Bump.follows {sail : Sleigh d q G s}
    {dock : Dock (G.deck U) B v} (pay : m.Bump sail dock)
    (hr : m.Ready) (hs : sail.Ready) (ht : sail.Trial)
    {a : I → Multiplier} (hv : v.Long a) :
    dock.Follows a sail.tips m.fee :=
  Oar.follows hs ht (hr.fits v id) (hv.realizes v P x Z) pay

theorem Brush.shadows {s' : Stage g.d.N} {sail : Sleigh d q H s'}
    {z : G.Front U} {dock : Dock z B v} {k : WestPath H z (v.morning Z)}
    {e : s'.Packet → s.Packet} (pay : m.Brush sail e dock k)
    (hr : m.Ready) (hs : sail.Ready) (ht : sail.Trial)
    (he : Function.Injective e) :
    dock.Shadows k (v.ratio ∘ Sigma.fst) sail.tips m.fee :=
  Oar.shadows hs ht (hr.fits v e) (v.line_realizes P x Z e he) pay

end Mate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
