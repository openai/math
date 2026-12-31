module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Stove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.ExtraSlip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Stipend.Trial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Regular legacy ingredients: stove via extra slip, light via horizontal Dawn
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {P : Nat.Primes}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {D : Depot L} {S : Finset Nat.Primes} {G : GGov g L}
variable {d : Donor K} {Q : Service g.setup L d.p}
variable {h : Q.GHitch K G s} {a : Q.film.Tariff D}

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]

/-- Stove criteria via lag movement. The realization of a line provides specifically
an experiment even with continuation after the draw; `extraSlip` covers it. -/
lemma fires (law : D.Law) (p : Q.GOvation d S h) (l : Q.LagLodge a)
    (hd : d.p ∉ S) : Stove d h a where
  receipt hr hp hi := by
    obtain ⟨_, _, b, k, n, hk, rfl⟩ := hr
    exact (p.extraSlip l hd hp hi hk _ n).receipt
  agrees trial hr hp hi := by
    obtain ⟨_, _, b, k, n, hk, rfl⟩ := hr
    exact (trial _ hp hi hk).trans
      (Service.Stipend.extra_eq (α := p.guide) (a := a) (d := d)
        (p.stipend l hd) law hp hi hk _ n).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

/-!
## Opening the horizontal tours on realizable lines

This uses Hanger's seal: apply the license to a fresh-lag drive,
then probe after it at widths chosen arbitrarily far out.
The probe may include continuations and the Rush stage.

-/

namespace Chandler

variable {W S s} (c : Chandler W)

lemma snow (lic : W.Seal) (ss : g.S₀ ⊆ S) (hd : c.d.p ∉ S)
    {b : U.Branch V} {k : J → s.Packet → ℤ} (hk : Lags.Fresh b k) :
    W.Licensed S s b (fun j => c.d.frobs (k j)) := by
  obtain ⟨_, hx⟩ := Spark.exists_short g 0
  have exp := hx.exposure hd (b := b) (k := k) (Eventually.of_forall hk)
  have eq : (Excursion.straight g s I c.d).drives b k = fun j => c.d.frobs (k j) :=
    funext fun _ => one_mul _
  rw [← eq]
  exact lic.drive ss exp

variable (s)

/-- Banked via license. -/
lemma banked (lic : W.Seal) (ss : g.S₀ ⊆ S) (hd : c.d.p ∉ S) :
    c.Banked S s := by
  intro I J U V r t hr
  obtain ⟨M, Y, b, k, n, hk, rfl⟩ := hr
  have hw : (Draw.after Y).Far (Draw.width (t ∘ b.base)) :=
    Eventually.of_forall (Draw.tendsto Y _)
  have g := lic.probe c.d c.away (c.snow lic ss hd hk) (hw.post (Service.tail n))
  exact g

end Chandler

namespace Chandler

variable {W} (c : Chandler W)

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]

/-- Readiness of the Hanger ride. `bank` opens the cruises. -/
lemma ready (bank : c.Banked S s) (law : (post W).Law)
    (p : c.Q.GOvation c.d S (c.chart S s)) (l : c.Q.LagLodge c.fare) (hd : c.d.p ∉ S) :
    (c.ride S s).Ready where
  stove := fires law p l hd
  rides h := ⟨(bank _ _ h).mono (fun _ a => a.warm), rfl⟩

end Chandler

lemma coach_lamp {q : Fuel}
    (up : GUp (W.G S s) q s) (key : W.hall.Keyed (W.glook S s)) :
    (coach W S s).Lamp where
  key := key.key
  dawn := by
    intro I U p hp
    have a := up.dawn (hp.variegated U s)
    exact a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
