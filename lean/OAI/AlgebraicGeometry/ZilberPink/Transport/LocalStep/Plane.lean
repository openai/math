module

import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Statement
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Algebra

/-!
# Elementary step over a Plane. Adapted Jet.Step, Slide
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

open PowerSeries

variable {R S U : Type} [CommRing R] [CommRing S] [Fintype U] [DecidableEq U]

def jet (x : F →+* R) (s : R) : F →+* R⟦X⟧ :=
  (rescale s).comp (Plane.slide x)

lemma jet_map (x : F →+* R) (s : R) (φ : R →+* S) (i : F) :
    map φ (jet x s i) = jet (φ.comp x) (φ s) i := by
  ext n
  simp [jet,coeff_rescale,Plane.slide_map]

lemma jet_zero (x : F →+* R) (i : F) : C (x i) = jet x 0 i := by
  ext n
  rw [jet,RingHom.comp_apply,coeff_rescale,coeff_C]
  cases n <;> simp [coeff_zero_eq_constantCoeff_apply,Plane.center_slide]

abbrev w := fun {E : IntermediateField ℚ ℂ} {P : Plane E}
  {G : Type} [Group G] (F : MarkedSystems.Torsor P.A G) => algebraMap P.A F P.w

variable [Fintype G]

structure PlaneStep (F : MarkedSystems.Torsor P.A G) where
  f : Jet.Parts G F
  sound : f.Sound id
  deck (g : G) : f.Deck g id (F.act g⁻¹)

lemma shoe [FiniteDimensional ℚ E] (F : MarkedSystems.Torsor P.A G) : Nonempty (PlaneStep F) := by
  have := Port.plainCountable P
  obtain ⟨d⟩ := Jet.DiagonalFrame.of_prerequisites.diag F
  have h := Jet.DiagonalFrame.of_prerequisites.laws d
  exact ⟨d.parts,h.sound,h.deck⟩

namespace PlaneStep

variable (o : PlaneStep F)

def toe (ρ : G →* Perm U) (d m : ℕ) (x y : F →+* R) :
    Matrix (U × Fin d) (U × Fin d) R :=
  Lift.gate d m 1
    (o.f.col ρ (jet x (y (w F) - x (w F))))
    (o.f.row ρ (jet y (y (w F) - x (w F))))

lemma toe_map (ρ : G →* Perm U) (d m : ℕ) (x y : F →+* R) (φ : R →+* S) :
    (o.toe ρ d m x y).map φ = o.toe ρ d m (φ.comp x) (φ.comp y) := by
  rw [toe, Jet.gate_map, o.f.col_map _ _ (jet_map _ _ _), o.f.row_map _ _ (jet_map _ _ _),
    map_one,map_sub]
  rfl

lemma toe_self (ρ : G →* Perm U) {d m} (h : d ≤ m) (x : F →+* R) :
    o.toe ρ d m x x = 1 := by
  have s : o.f.Sound x := o.sound.map x
  rw [toe,sub_self,← o.f.col_map ρ C (jet_zero x),← o.f.row_map ρ C (jet_zero x),
    Lift.gate_const h,Jet.keys.mul s]
  exact Matrix.one_kronecker_one

variable {L : TensorBand}

def page (ρ : G →* Token L) (l : ℕ → ℕ) (i : ℕ) : G →* Perm (L.area l i) where
  toFun g := AnnularComparison.pageBoth l (ρ g) i
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

-- cf. Jet.GridTimeBounds
lemma toe_hol (ρ : G →* Perm U) (d m) {x y : ℂ → Frame F} {a}
    (hx : ∀ t, AnalyticAt ℂ (fun z => x z t) a) (hy : ∀ t, AnalyticAt ℂ (fun z => y z t) a) :
    AnalyticAt ℂ (fun z => o.toe ρ d m (x z) (y z)) a := by
  let A := analyticAtSubalgebra a
  let X := (RingHom.pi x).codRestrict A hx
  let Y := (RingHom.pi y).codRestrict A hy
  refine OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr fun i j => ?_
  have e : (fun z => o.toe ρ d m (x z) (y z) i j) = (o.toe ρ d m X Y i j).val :=
    funext fun z => congrArg (fun T => T i j) (o.toe_map ρ d m X Y
      ((Pi.evalRingHom _ z).comp A.val.toRingHom)).symm
  rw [e]
  exact (o.toe ρ d m X Y i j).property

def pair (c₁ : ℕ) (ρ : G →* Token L) (x y : Frame F) : MatrixFamily L :=
  fun l i d => o.toe (page ρ l i) d (c₁*d) x y

end PlaneStep

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
