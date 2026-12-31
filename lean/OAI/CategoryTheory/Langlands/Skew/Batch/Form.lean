module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Spot

/-!
# Putting the packet limit together
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]
variable (B U)

def image (w : U.Spot B.μ) (X : B.cat U) := length w X

theorem continuous_image : Continuous (B.image U) :=
  continuous_pi fun X => (tame X).continuous

def Points : Type := Set.range (B.image U)

instance : TopologicalSpace (B.Points U) := by unfold Points; infer_instance
instance : T2Space (B.Points U) := (inferInstance : T2Space (Set.range (B.image U)))
instance : CompactSpace (B.Points U) :=
  isCompact_iff_compactSpace.mp (isCompact_range (B.continuous_image U))
instance : MeasurableSpace (B.Points U) := borel _
instance : BorelSpace (B.Points U) := ⟨rfl⟩

def q : U.Spot B.μ → B.Points U := Set.rangeFactorization (B.image U)

theorem surj : Function.Surjective (B.q U) := Set.rangeFactorization_surjective

theorem lawExists : ∃ ν, Measure.Regular ν ∧ IsFiniteMeasure ν ∧
    UFrame.RepresentsSpots (B.q U) ν :=
  UFrame.exists_representsSpots _ (B.thick U)

def ν := (B.lawExists U).choose
instance : (B.ν U).Regular := (B.lawExists U).choose_spec.1
instance : IsFiniteMeasure (B.ν U) := (B.lawExists U).choose_spec.2.1
theorem repLaw : UFrame.RepresentsSpots (B.q U) (B.ν U) :=
  (B.lawExists U).choose_spec.2.2

instance : IsProbabilityMeasure (B.ν U) := (B.repLaw U).prob

variable {B U}

def reader (e : B.Points U) := e.2.choose

theorem coordinate (e : B.Points U) (X : B.cat U) :
    length (reader e) X = e.1 X := congrFun e.2.choose_spec X

theorem test (X : B.cat U) :
    UFrame.SpotTest (B.q U) (fun e => length (reader e) X) (val X) := by
  simp_rw [coordinate]
  exact ⟨(continuous_apply X).comp continuous_subtype_val, tame X, fun w => reads w X⟩

theorem separates (x y : B.Points U)
    (h : ∀ X, length (reader x) X = length (reader y) X) : x = y := by
  simp_rw [coordinate] at h
  exact Subtype.ext (funext h)

variable (B U)

instance : (B.ν U).IsOpenPosMeasure :=
  (B.repLaw U).openPos (B.thick U) (B.surj U) (by
    intro x y ne
    obtain ⟨X,h⟩ := not_forall.mp (mt (separates x y) ne)
    exact ⟨_,_, test X, h⟩)

/-- Our concrete limit. -/
@[instance_reducible]
def limit : B.Limit U where
  P := B.plan U
  ok _ := .rfl
  data := {
    Ω := B.Points U
    μ := B.ν U
    ev e := length (reader e)
    continuous X := (test X).continuous
    mean X := tendsto_nhds_unique (B.repLaw U (test X)) (B.tendsto_mean U X)
    torsion := torsion
    balanced e := spot_balance (reader e)
    bound X := by
      obtain ⟨b,h⟩ := bound X
      exact ⟨b, fun e => h (reader e)⟩
    product e := product (reader e)
    I := B.unit U
    i_len e := unit_len (reader e)
    drop := B.drop U
    drop_seq := B.drop_seq U
    drop_epic := B.drop_epic U
    drop_ker := B.drop_ker U
    χ := χ
    χ_epic := χ_epic
    χ_ker := χ_ker
    χ_nat := χ_nat
    χ_triangle := χ_triangle
    χ_drop := χ_drop }
  subPi_D _ _ := rfl
  subPi_K _ _ := rfl
  tendsto_mean := B.tendsto_mean U
  read := reader
  tendsto_ev e := reads (reader e)
  tendsto_h e := tendsto_h (reader e)
  tendsto_profile e := tendsto_profile (reader e)

theorem limit_unit (d : ℝ) (i) (j) :
    ((B.limit U).data.I d).rep i j = (M i j).w.I d := rfl

theorem limit_drop {d b : ℝ} (h : d ≤ b) :
    (B.limit U).data.drop h =
      (B.limit U).P.mapPi _ _ (fun i j => (M i j).w.drop h) := rfl

theorem limit_χ (d : ℝ) (X : (B.limit U).P.cat) :
    (B.limit U).data.χ d X =
      (B.limit U).P.mapPi _ _ (fun i j => (M i j).w.χ d (X.rep i j)) := rfl

theorem limit_joint {A : Type*} [Finite A] (X : A → (B.limit U).P.cat)
    {f : (A → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ e, f (fun a => size ((X a).rep i) e) ∂B.μ i) U.f
      (𝓝 (∫ e, f (fun a => (B.limit U).data.ev e (X a)) ∂(B.limit U).data.μ)) :=
  B.repLaw U (.comp_pi (fun a => test (X a)) hf)

theorem limit_separates (x y : (B.limit U).data.Ω)
    (h : ∀ X, (B.limit U).data.ev x X = (B.limit U).data.ev y X) : x = y :=
  separates x y h

end OAI.CategoryTheory.Langlands.Skew.Batch
