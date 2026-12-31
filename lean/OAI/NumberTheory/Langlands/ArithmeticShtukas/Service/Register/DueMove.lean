module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Receivable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.ProspectMove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf.RShelfWalk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt

/-!
# Comparing receivables across the camp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i j : R.Pad V}

namespace Service

variable {Q : Service g.setup L x.d.p} {r : Q.RHitch R} {a : Q.film.Tariff D}
variable (σ : M.Sojourn v x δ p d)

variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

structure Register (f : Donor K) (Q : Service g.setup L f.p) (q : Fuel)
    (r : Q.RHitch R) (a : Q.film.Tariff D) (o : Payroll D R Ξ) : Prop
    extends Q.Desk f r a where
  cash : Q.MatchesRange f r a o
  fair : o.Fair
  day : R.Daytrip D q

namespace Register

open scoped MotionKit
variable [MotionKit] (k : Q.Register x.d q r a o)
include σ k

lemma charge (hi : R.Here (M.solo v x).grounds p.slot t (M.flag p d) i) (μ) :
    IsCharge (C := (R.hub D p.face i).C.triCat) (Q.receivable M x r a μ p d i) :=
  ((k.ticket σ.lit rfl hi.toAt μ).receipt.through k.day.law).isCharge

lemma walk (hi : R.Here (M.solo v x).grounds p.slot t (M.flag p d) i)
    (hj : R.Here (M.solo v x).grounds p.slot t (M.flag p d) j) (μ) :
    (R.through D (M.solo v x).grounds p.slot (M.flag p d) (M.flag p d) i j).pull
      (Q.receivable M x r a μ p d j) =
    Q.receivable M x r a μ p d i := by
  have w := k.day.rush (c := (M.solo v x).field) σ.secure.land
  rw [w.journey_inc hi hj le_rfl, w.inc_walk hj.toAt]
  exact (k.shelf σ.lit rfl hi.pal μ).walk k.day.law hi.apt hj.apt (hi.sync hj).le


variable (ci : X.CI) {e : H → g.d.Leg → ℝ} (τ : M.Sojourn v x δ p e)
    (hi : (M.solo v x).Banner R t p.slot (M.flag p d) i)
include ci τ hi

lemma move_banner (hj : (M.solo v x).Banner R t p.slot (M.flag p e) j) (c) :
    (R.through D (M.solo v x).grounds p.slot (M.flag p d) (M.flag p e) i j).pull
      (Q.receivable M x r a (c ∘ M.row) p e j) =
    Q.receivable M x r a (c ∘ M.row) p d i := by
  funext u
  obtain ⟨m, h⟩ := o.prospect_exists k.day σ.secure hi ci c u
  have g' := h.through k.day σ.secure hi ci k.fair hj
  have hd := σ.visit.visit.good
  have eq := tendsto_nhds_unique (k.limit_due τ k.day.law ci hj k.cash hd g')
    (k.limit_due σ k.day.law ci hi k.cash hd h)
  exact smul_right_injective ℂ (g.amp_pos δ).ne' eq

lemma move (hj : R.Here (M.solo v x).grounds p.slot t (M.flag p e) j) (c) :
    (R.through D (M.solo v x).grounds p.slot (M.flag p d) (M.flag p e) i j).pull
      (Q.receivable M x r a (c ∘ M.row) p e j) =
    Q.receivable M x r a (c ∘ M.row) p d i := by
  obtain ⟨l, hl⟩ := τ.secure.flag τ.opens k.day ci τ.short hi.steady
  have w := k.day.rush (c := (M.solo v x).field) σ.secure.land

  erw [← w.journey_comp hi.toHere hl.toHere hj, (k.charge τ hj _).pull_comp,
    k.walk τ hl.toHere hj]
  exact k.move_banner σ ci τ hi hl c

end Register
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
