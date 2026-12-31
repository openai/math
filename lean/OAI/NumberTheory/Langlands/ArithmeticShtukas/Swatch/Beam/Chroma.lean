module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet

/-!
# Pricing a beam

The launching ray has price a positive multiple of -1+ih
times a fixed rational vector in the open cone. We use a relit
beam in the larger palette, based on the *separate* spark, to
get the **same fares** at the price on that separate spark.
Needs a Bench and nominality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam

open LatticeModifications Supply Lab

variable {F : Type} [Field F] [NumberField F] {g : Config F} {b : Spark g}
    {x : Swatch g} (r : Beam b x)

/-- Price of a unit label at height h launched to scale n. -/
def unitRate (h : ℚ) (n : ℕ) : ℂ := n * (-1 + h * Complex.I)

/-- Price at a beam. -/
def rate (h : ℚ) (n : ℕ) : x.shape → ℂ :=
  unitRate h n • rc (qr r.vector)

lemma rate_apply (h n i) : r.rate h n i = unitRate h n * r.vector i := by
  simp [rate,smul_eq_mul]

lemma rate_one (h n) : (unit b).rate h n = fun _ => unitRate h n :=
  funext fun i => by simp [rate_apply,unit]

lemma ready {h n} (hh : 0 < h) (hn : 0 < n) :
    r.rate h n ∈ x.shape.cone.tube := by
  intro i
  change 0 < Complex.im (r.rate _ _ _)
  have := r.pos i
  simp [rate_apply,unitRate]
  positivity

variable {C : TriCat} {P : x.shape.cone.Chart C} {d : ℕ}

lemma fare (l : b.swatch ≤ x)
    (bench : P.Bench d) (nominal : P.Nominal x.polar)
    {h n} (hh : 0 < h) (hn : 0 < n) :
    P.fare (b.face.route x.shape ((unit b).rate h n)) = P.fare (r.rate h n) := by
  have src := (unit b).ready hh hn
  apply Chart.Quiet.fare _ bench
    ((Face.safe_route ..).maps_closed (Lab.tube_subset_ctube _ src))
    (Lab.tube_subset_ctube _ (r.ready hh hn))
  rw [Face.route_apply, rate, rate, map_smul,Face.extendTo_rc,← smul_sub,← map_sub]
  apply Chart.Quiet.smul
  apply nominal
  rw [map_sub,← Face.route_vec,Swatch.route l]
  exact sub_eq_zero.mpr (r.length.trans (unit b).length.symm)

lemma nominal_shifted (s : g.d.Leg → ℝ)
    (nominal : P.Nominal (g.clock.polar (fun i => g.clock.shift s (x.color i.val)))) :
    P.Nominal x.polar := by
  intro v ev
  apply nominal
  ext j
  rw [g.clock.polar_shift]
  change x.polar v j * _ = 0
  rw [ev,Pi.zero_apply,zero_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam
