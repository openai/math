module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Hired.Post
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Vouchers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.ReceiptExpand
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt.ReceiptRepeat
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt.ReceiptSample

/-!
# Regularity across years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Vice Rush
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {x y : s.Packet} {Ω : UFrame Ang} {Q : Service g.setup L P}

variable {R : Q.Reader v s Ang}
variable {B : Book s Ang P J} {b : U.Branch V}
variable {d : I → Multiplier} {W : J → Multiplier}

variable {a : Q.film.Tariff D} {i : G.Pad U}
namespace Service.Reader.Hired
variable (h : R.Hired x y Ω a)
include h

open scoped MotionKit
open Filter

variable [MotionKit] (w : D.Law)
include w

lemma honest (hp : p.Short) (ha : p.face ⊆ A) :
    ∃ M, (R.bonus x y Ω a).Honest p A M := by
  obtain ⟨M,m⟩ := h.banked hp ha
  refine ⟨M * 1, ⟨?_, ?_⟩⟩
  · intro I U d ν i hi
    exact ((h.paystub d ν hp hi).through w).isCharge
  · intro I U d ν i hi
    have vch := m.voucher (timing P x U Ω d ν)
    have hz := (orth p.face).tube_subset_ctube (orth p.face).base_mem
    exact (h.paystub d ν hp hi).funds w hz (m := M)
      (vch.mono fun _ hj => hj.funds)

lemma earns : (R.bonus x y Ω a).Pays := by
  intro p A hp ha
  refine ⟨h.honest w hp ha, ?_, ?_, ?_, ?_⟩
  · intro I U d ν i j hi hj le
    exact (h.counter (timing P x U Ω d ν) hp ha).walk w hi hj le
  · intro I U d ν i h₀ hi
    have t := timing P x U Ω d ν
    exact ((h.counter t hp ha).full w (h.uniform t hp ha)
      (h.counter t hp (by exact Finset.Subset.refl _)) hi h₀).symm
  · intro I J U V f d ν i t hi hj sy
    have feed := h.feed U d ν V f
    have back := h.paystub (d ∘ f) (ν ∘ f) hp hj
    have eq := (h.paystub d ν hp hi).repeat_charge
      (p' := echoYear P x Ω ν f)
      (k' := R.finalMove x V Ω (d ∘ f) (ν ∘ f)) (r' := 1)
      w sy feed back.shot
    exact eq
  · intro I J S U V Z f d ν i t ci bf hi hj sy
    have pos : PosRate V (fun _ => 1) := ⟨1, one_pos, tendsto_const_nhds⟩
    have eq := (h.paystub d ν hp hi).sample
      (g' := gatherYear P x Ω ν f)
      (k' := fun j => R.finalMove x (Z j) Ω (d ∘ f.piece j) (ν ∘ f.piece j))
      w ci bf (gatherYear_bij P x Ω ν bf) pos sy
      (.of_forall fun j => h.feed U d ν (Z j) (f.piece j))
      (hj.mono fun j hj =>
        (h.paystub (d ∘ f.piece j) (ν ∘ f.piece j) hp hj).shot)
    exact eq.eq

end Service.Reader.Hired

end OAI.NumberTheory.Langlands.ArithmeticShtukas
