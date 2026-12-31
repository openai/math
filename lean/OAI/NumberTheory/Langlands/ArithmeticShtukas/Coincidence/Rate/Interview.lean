module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Meeting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Focus.Bid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Quotes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.Cab
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive.DriverPay

/-!
# Agreeing by bilateral density

Reduces agreement for weights from basic forms
to focused estimates on the local tariff + agreement for unit plaques
at all bilateral meetings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {w : Street g K L}

open MGL Plaques
open scoped MotionKit

variable [HaveLocale]

/-- Issuance as a function of the local weight. -/
structure Rate (w : Street g K L) where
  pay (d : Donor K) (hd : d.p ∉ g.S₀) :
    (w.Q d hd).scope.Weight → (w.Q d hd).film.Tariff w.D

namespace Rate
variable (r : Rate w) {m : Meeting w}

abbrev wage (k : m.Guest) := r.pay k.d k.hd
abbrev claim (k : m.Guest) (u : k.l.Weight) := k.bill (r.wage k u)

/-- Test on plaques (`pass`) plus continuity (`sharp`).
Distinctness is only at the level of rational primes. -/
structure Agrees : Prop where
  sharp (m : Meeting w) (k : m.Guest) :
    k.Q.Focus (r.wage k) m.b.face m.b.face k.terrain
  pass (m : Meeting w) (j k : m.Guest) (ne : k.d.p ≠ j.d.p) (n : g.setup.FanMap) :
    ∃ (u : j.l.Weight) (v : k.l.Weight),
      u.val = ind n.land ∧ v.val = ind n.land ∧ r.claim j u = r.claim k v

variable [MotionKit] (φ : Basic F g.n g.b) {r : Rate w}

theorem agree (ok : r.Agrees) (j k : m.Guest) (ne : k.d.p ≠ j.d.p) :
    r.claim j (φ.weight j.l) = r.claim k (φ.weight k.l) := by
  funext Y
  have cont (u : m.Guest) : ∃ f : u.l.Weight →L[ℂ] ℂ, ∀ a, f a = r.claim u a Y :=
    (ok.sharp m u).bid (w.r u.d u.hd) (fun _ => m.c) m.i Y
  obtain ⟨f, hf⟩ := cont j
  obtain ⟨g, hg⟩ := cont k
  rw [← hf, ← hg]
  apply echo
  intro n
  obtain ⟨u, v, a, b, eq⟩ := ok.pass m j k ne n
  exact ⟨u, v, a, b, by rw [hf, hg, eq]⟩

theorem agreement (sun : w.Sunny) (ok : r.Agrees)
    (e : Estate w)
    (pays : ∀ d hd, e.a d hd = r.pay d hd (φ.weight (w.Q d hd).scope)) :
    Agreement e := by
  intro v d h n c
  obtain ⟨s, short⟩ := Spark.exists_short g n
  let b := Spark.mk n g.base s
  let p := v.soloPlan d 0
  have sh := shows_here h
  have hp : p.OK := h.cut sh.safe.alcove
  have pal : (b.palette mainU).Pal n (p.Color mainU) :=
    short.cut.abs_pal
  obtain ⟨i, hi⟩ := sun.drive.salary_exists hp pal
  refine ⟨b, i, short, hi, ?_⟩
  let m : Meeting w := ⟨p, b, short, i, hi, c⟩
  let j : m.Guest := ⟨d, h.good, sh⟩
  let k : m.Guest := ⟨v.clear, h.vista.good, shows_clear _⟩
  unfold quoteAt
  rw [pays, pays]
  exact agree φ ok j k h.distinct

end Rate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence
