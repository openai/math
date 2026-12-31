module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot.Surge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wage.Mandate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Locate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.CreditLine

/-!
# Making a mandate from funded tolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}

open Lab

variable {fuel : Fuel}

private lemma Market.breezy (m : Market R D fuel)
    {v : Vista g K} (ok : v.OK) : R.Breezy v where
  wind := fun hx hy le _ ne sub =>
    (m.rush _ ok.plain).stretch hx hy le ne sub

private lemma bench
    (l : D.BasicLaw)
    {v : Vista g K} (w : R.Breezy v)
    {s x xy i j}
    (e : R.Exercise v s x xy i j) :
    (R.hub D x.shape i).P.Bench (x.shape.light g.dimensions) :=
  l.base.bench ((e.ground w).grown e.apt)

variable [Price.InitialAPI]

omit [Serre.Available] [Price.InitialAPI] in
private lemma inflate {A : Face} {u : A.cone.Venue} {d z M N t χ}
    (bench : u.P.Bench d) (mem : z ∈ A.cone.ctube)
    (pos : 0 < N) (t0 : (0:ℝ) < t) (le : t ≤ 2)
    (bound : 2 * N ≤ M)
    (raw : u.Funds z N χ) :
    u.Funds z M (t • χ) := by
  have g := raw.smul (t:ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0, Complex.coe_smul] at g
  exact g.mono bench mem ((mul_le_mul_of_nonneg_right le pos.le).trans bound)

variable [Theme.GrowLaw] [CableKit] [BookLaw]
variable {y x : Wage D R} {d : Dial} {h : ℚ} {n : ℕ} {M N W : ℝ} {i : R.Pad mainU}

theorem broadcast
    (law : D.Law) (m : Market R D fuel)
    (radar : Radar (y.dues h) (x.dues h) b d a W)
    (t : a.Trim b) (pad : a.Pad b R i)
    {Q : Service g.setup L p.d.p}
    {r : Q.RHitch R} {tariff : Q.film.Tariff D}
    (ρ : Q.ROvation p.d r) (θ : Q.scope.theta = g.frob p.d.F)
    (l : Q.LagLodge tariff) (mr : Q.MatchesRange p.d r tariff x.o)
    (hh : 0 < h) (hn : 0 < n) (pos : 0 < N) (pos' : 0 < W)
    (xle : 2 * N ≤ M) (yle : W ≤ M)
    (pay : (R.hub D b.face i).Funds (fare b.face h n) N (a.toll b r tariff x.c i)) :
    Wage.Mandate y x b d h n M a i (a.gain • a.toll b r tariff x.c i) := by
  obtain ⟨u, budget, sig⟩ := radar.detects
  obtain ⟨⟨j,jst⟩,⟨k,kst⟩⟩ := radar.valid.stalls m pad
  have tide := Pilot.surge law radar.valid t jst ρ θ l mr x.c
  have w := m.breezy radar.valid.vista
  refine ⟨u,k,j,⟨radar.valid, radar.full, jst.plain, kst.plain, sig, ?_, ?_⟩, tide.symm⟩
  · rw [tide]
    exact inflate (bench law.toBasicLaw w jst.plain) (fare_ctube _ hh hn)
      pos a.gain_pos t.gain xle pay
  · have hy := budget n hn k kst.plain.paid
    have py := fare_ctube b.twin.face hh hn
    have raw := Payroll.funds_wide w law.toBasicLaw y.o kst.plain py hy
    exact raw.mono (bench law.toBasicLaw w kst.plain) py
      ((div_le_self pos'.le (one_le_pow₀ (by exact_mod_cast hn))).trans yle)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
