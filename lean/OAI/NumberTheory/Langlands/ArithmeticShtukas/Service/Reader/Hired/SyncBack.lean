module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Close
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Rewind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Hired.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt.ReceiptRepeat

/-!
# Pullback along replay insertion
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

lemma sync_back [MotionKit] (w : D.Law)
    {r : v.Replay Ang} (l : R.Recorded x Ω r) :
    (R.bonus x y Ω a).Replays Ω r := by
  intro I J U V b ζ proj d ν p A i n hp hi hj air
  have t := timing P x U Ω d ν
  have u := timing P x V Ω (d ∘ b.base) (ν ∘ b.base)
  -- read with an earlier angle, the one in the replay
  have mid := u.pre proj
  have rmid := h.receipt mid hp hi
  -- pay through the replay & the ordinary sampled angle
  have chains := Loops.closeChains (R := R) (ζ := ζ) (b := b) (d := d)
    (k := r.move b d (d ∘ b.base) ζ) (l proj d) u
  have e₁ := (h.receipt u hp hj).previous (o := i) w chains air rmid.shot
  -- or wind back and drop the sampled angle
  have feed := h.closeFeeds (e := windBack P b ζ) (f := id) t mid (bridgeBack P x Ω ν proj)
  have e₂ := (h.receipt t hp hi).repeat_here (p' := rewind P x Ω ν proj) w feed rmid
  exact e₁.trans e₂

end Service.Reader.Hired

end OAI.NumberTheory.Langlands.ArithmeticShtukas
