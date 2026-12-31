module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.DeskYear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Prospect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ClaimRows
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Receivable: refunded table tends to amplitude times toll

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

abbrev receivable (M : Manifest V X) (x : Lander g K s H) (Q : Service g.setup L x.d.p)
    (r : Q.RHitch R) (a : Q.film.Tariff D) (μ : J → Multiplier) (p : Spark g) (d) :=
  Q.toll (U := V) r a μ p.face (M.flag p d).toRamp (M.spread x).visit

open scoped MotionKit
variable [MotionKit] (k : Q.Desk x.d r a) (l : D.Law) (ci : X.CI)
    (hi : (M.solo v x).Banner R t p.slot (M.flag p d) i)
include σ k l ci hi

lemma Desk.receives (c : H → Multiplier) {u w}
    (s : R.Proxy D (M.beat t) p.face i u w) :
    Tendsto (fun j => Q.glare X x r a c p d j (M.post R i j) (w j))
      X.f (𝓝 (Q.receivable M x r a (c ∘ M.row) p d i u)) := by
  have pos : PosRate X (g.clock.vol ∘ x.distance v) :=
    ⟨_, g.clock.vol_pos _, (g.clock.continuous_vol.tendsto _).comp σ.tendsto⟩
  have e := rate_rows (k.upper σ hi c) (k.years σ hi c) l ci pos hi.sync_rows s
  exact e


lemma Desk.limit_due (cash : Q.MatchesRange x.d r a o) (hd) {c : H → Multiplier} {u}
    (pr : o.Prospect M v c m t (M.flag p d) i u) :
    Tendsto (fun j => m j x.d hd (Ξ.refund x.d hd (x.turns j)))
      X.f (𝓝 (g.amp δ • Q.receivable M x r a (c ∘ M.row) p d i u)) := by
  obtain ⟨w, pw, hw⟩ := pr
  refine (((g.continuous_amp.tendsto _).comp σ.tendsto).smul
    (k.receives σ l ci hi c pw)).congr' ?_
  filter_upwards [hw, years_mark σ hi c cash hd] with j hj ej
  rw [hj]
  exact congrFun ej.symm (w j)

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
