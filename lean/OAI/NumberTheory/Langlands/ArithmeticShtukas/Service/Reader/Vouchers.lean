module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.Flow

/-!
# Uniform voucher on vertical trajectories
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


open Filter

namespace Service.Reader

variable {R : Q.Reader v s Ang}
variable {B : Book s Ang P J} {b : U.Branch V}
variable {d : I → Multiplier} {W : J → Multiplier}


structure Banked (a : Q.film.Tariff D) (x y : s.Packet) (Ω : UFrame Ang)
    (p : Spark g) (A : Face) (M : ℝ) : Prop where
  voucher {I J : Type} {U : UFrame I} {V : UFrame J}
    {B : Book s Ang P J} {b : U.Branch V} {d W} :
    B.Time x Ω b d W →
      ∀ᶠ j in V.f, a.Voucher M p.face A (Q.pages y p B j) (wide W j)

variable {a : Q.film.Tariff D} (h : R.Hired x y Ω a)
include h

lemma Hired.banked (hp : p.Short) (ha : p.face ⊆ A) :
    ∃ M, Banked a x y Ω p A M := by
  obtain ⟨M,k,r,good⟩ := h.coast hp ha y
  refine ⟨M,⟨?_⟩⟩
  intro I J U V B b d W t
  have high : ∀ᶠ j in V.f, ∀ i, k ≤ B.k j i :=
    eventually_all.mpr fun i => (t.paces.escapes.high i).eventually (eventually_ge_atTop _)
  filter_upwards [high, (t.paces.sound y).deep.eventually (eventually_ge_atTop r),
    t.thick] with j hk hz hw
  exact good _ _ _ hk hz hw

lemma Hired.uniform (t : B.Time x Ω b d W) (hp : p.Short) (ha : p.face ⊆ A) :
    a.Uniform V p.face A (Q.pages y p B) (wide W) :=
  (h.banked hp ha).imp fun _ z => z.voucher t

end Service.Reader

end OAI.NumberTheory.Langlands.ArithmeticShtukas
