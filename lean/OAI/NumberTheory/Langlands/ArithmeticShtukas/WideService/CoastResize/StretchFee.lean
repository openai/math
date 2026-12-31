module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService.CoastResize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Pages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.TimeWidth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.Flow

/-!
# Termwise width law on a timed coast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {m : Seal.Mode}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {p : Spark g} {A : Face}

variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {Q : WideService g.setup L P}
variable {x : s.Packet} {Ω : UFrame Ang}

open Vice Filter

variable {a : Q.service.film.Tariff (bareDepot L m)}
variable {b : U.Branch V} {B : Book s Ang P J} {d e : I → Multiplier}
variable {w W : J → Multiplier} {r : ℝ}

lemma WideService.CoastResize.timed
    (h : Q.CoastResize g m a)
    (t : B.Time x Ω b d w) (u : B.Time x Ω b e W)
    (q : WidthRatio d e r)
    (y : s.Packet) (hp : p.Short) (ha : p.face ⊆ A) :
    ∀ᶠ j in V.f,
      (Q.reels.lift m p.face A (Q.service.pages y p B j) (wide w j) (wide W j)).pull
        (a.fee p.face A (Q.service.pages y p B j) (wide W j)) =
        r • a.fee p.face A (Q.service.pages y p B j) (wide w j) := by
  obtain ⟨k,z,good⟩ := h hp ha y
  have high : ∀ᶠ j in V.f, ∀ i, k ≤ B.k j i :=
    eventually_all.mpr fun i => (t.paces.escapes.high i).eventually (eventually_ge_atTop _)
  filter_upwards [high, (t.paces.sound y).deep.eventually (eventually_ge_atTop z),
    t.thick] with j hk hz hw
  have ratio := t.widthRatio u q
  rw [← ratio.div j]
  exact good _ _ _ _ hk hz hw (ratio.le j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
