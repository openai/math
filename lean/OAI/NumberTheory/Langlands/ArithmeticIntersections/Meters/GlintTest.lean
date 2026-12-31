module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Glint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.ObserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Regular
public import OAI.NumberTheory.Langlands.Study.StudyWittModule
public import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
# Informed digit tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint

open Template VerticalSystem
variable [VerticalSystem] [ObserveAPI]
variable {N : Type} [Nontrivial N]

lemma info (r : SensorRow D S V) (t : ℝ) (h : V ⊆ S.region)
    {c : LocalScene p N} {R : Reserve c.frame c.reader} (hc : Compatible c R)
    (a : Apt N) :
    R.Informed S V (fun z => (spark r t c a z).val) := by
  choose y reg k using fun i : D =>
    (r.reg (DA.ι p i)).lift (DA.ofCoeff_surjective p r.k)
  have he (z : Gr) : wire r z = Measurements.Reading.digit r.k (fun i => y i z) :=
    Digit.Row.reading_digit _ (fun i => k i z)
  let f (i : D × Fin r.k) (z : Gr) : Gr := ((y i.1 z).coeff i.2)
  apply Reserve.Testable.informed _ (Set.finite_range f)
  · rintro _ ⟨i,rfl⟩
    exact (reg i.1).wRegOn h _
  have hb := hc.testable_digit a 0 r.k (fun z i => y i z) (depth r t)
    (by simpa using! (integrable r t).pos_part)
    (allow := observations (Set.range f) id)
    (fun i j hj n => ⟨_, ⟨⟨i,⟨j,hj⟩⟩,rfl⟩, n,rfl⟩)
  simp only [spark,he]
  simpa only [Apt.site_zero] using! hb

end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
