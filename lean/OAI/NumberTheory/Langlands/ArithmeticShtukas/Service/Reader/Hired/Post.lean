module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Vouchers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Cashier for the timed finale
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

lemma counter (t : B.Time x Ω b d W) (hp : p.Short) (ha : p.face ⊆ A) :
    a.Counter ⊤ (fork b ⊤) (v.coupon d) Q.dials g.dimensions
      (G.workPatch p A) p.face A (Q.pages y p B) (wide W)
      (R.close B b d W) (fun _ => 1) :=
  ⟨h.finale t hp ha, (h.uniform t hp ha).pocket, p.nonempty⟩

lemma receipt (t : B.Time x Ω b d W) (hp : p.Short) (hi : G.Works p A i) :
    a.Receipt (v.coupon d) Q.dials g.dimensions p.face A
      (Q.pages y p B) (wide W) (R.close B b d W) i 1 :=
  (h.counter t hp (hi.pal.1.trans hi.pal.2)).receipt hi

lemma paystub (d ν : I → Multiplier) (hp : p.Short) (hi : G.Works p A i) :
    a.Receipt (v.coupon d) Q.dials g.dimensions p.face A
      (Q.logPages Ang y p ν) (wide (width d ν))
      (R.finalMove x U Ω d ν) i 1 :=
  h.receipt (timing P x U Ω d ν) hp hi

end Service.Reader.Hired

end OAI.NumberTheory.Langlands.ArithmeticShtukas
