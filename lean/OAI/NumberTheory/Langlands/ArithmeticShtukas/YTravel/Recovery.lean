module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.MatchesRange
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive.DriverPay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SalaryThrough
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Recovering ordinary payroll at a full pole

Take a fixed vista. If the affordable lags at a donor pole already span
the state space, horizontal transport and refund determine the payroll at
that pole (not necessarily elsewhere), given that donor's receipt tariff.
Thus when we later use payroll from a particular cap print to read off the
XP yaw wage, that result applies regardless of choice.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Aero Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {D : Depot L} {R : RGov g K L}
    {p : Pole g K} {Ξ : Galaxy g K} {Q : Service g.setup L p.d.p}
    {r : Q.RHitch R} {a : Q.film.Tariff D} {v : Vista g K} {n : ℕ}
    {o w : Payroll D R Ξ} {x : Palette g.clock mainU} {i : R.Pad mainU}

lemma recover [Theme.GrowLaw] [StandardLaw] {f : Fuel} (drive : R.Drive D f)
    (ho : o.Fair) (hw : w.Fair)
    (co : Q.MatchesRange p.d r a o) (cw : Q.MatchesRange p.d r a w)
    (full : p.Full Ξ v) (hi : R.PaidAt v n x i) (m) :
    o.pay v m x i p.d p.good = w.pay v m x i p.d p.good := by
  apply LinearMap.ext_on (show Submodule.span ℂ ((p.z Ξ) '' {k | p.Site k v}) = ⊤ from full)
  rintro _ ⟨k,hk,rfl⟩
  change p.Site k v at hk
  rw [Pole.z_eq]
  obtain ⟨s,b⟩ := Spark.exists_short g n
  let u := Spark.mk n g.base s
  let y := (p.atLag k u).palette mainU
  have plan : (p.cut k v).Shows p.d k :=
    ⟨Or.inr List.mem_cons_self,hk.safe,hk.nonneg,hk.mono,p.fixes k⟩
  obtain ⟨j,hj⟩ := drive.salary_exists hk.ok
    (show ((p.cut k v).zone _).Pal n y from (hk.fits b).abs_pal)
  have look : FoldView p.d k y u.colors := by
    intro _ a _
    change g.clock.fold _ _ ((p.atLag k u).colors a) = u.colors a
    rw [Pole.atLag,Spark.atTurn_colors,Pole.lag, ← Lists.lag_highFold,g.clock.fold_shift]
  have hx : ∀ a ∈ y.shape, g.d.Range g.clock p.d.P (u.colors a) :=
    fun a _ => (b.short a).range.mono (Lists.half_le_log p.d.p.property.one_lt)
  rw [← ho.through_plain drive hi (drive.plain hj),
    ← hw.through_plain drive hi (drive.plain hj)]
  exact congrArg _ ((co plan hj m p.good look hx).trans (cw plan hj m p.good look hx).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
