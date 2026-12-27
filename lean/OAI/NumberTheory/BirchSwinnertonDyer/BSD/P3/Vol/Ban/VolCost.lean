module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Series


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable [P.Saturated]

namespace Ban

theorem linear {X Y : Ban ℝ P} (f : X.obj ⟶ Y.obj) :
    X.scalar.Inter Y.scalar f := by
  exact Impl.fReal_linear f

variable {X Y : Ban 𝕜 P}

theorem continuous (f : X.obj ⟶ Y.obj) :
    X.gauge.Cont Y.gauge.toBalls f := by
  exact Impl.ban_continuous f

/-- Supplies all the operator cost properties, notably completeness. -/
theorem exists_cost_structure :
    ∃ _ : CostCat (Ban 𝕜 P), CostLinear 𝕜 (Ban 𝕜 P) ∧
      ∀ {X Y : Ban 𝕜 P} (f : X ⟶ Y) (t : ℝ),
        ocost f t = h ((X.ball 1).image f.hom) (Y.ball (Real.exp t)) ∧
        ∀ r > 0,
          ocost f t = h ((X.ball r).image f.hom) (Y.ball (Real.exp t*r)) ∧
          ocost f t = h (X.ball r) ((Y.ball (Real.exp t*r)).preimage f.hom) ∧
          (ocost f t = 0 ↔ (X.ball r).image f.hom ≤ Y.ball (Real.exp t*r)) := by
  exact Impl.exists_cost_ban

instance : CostCat (Ban 𝕜 P) := exists_cost_structure.choose

instance : CostLinear 𝕜 (Ban 𝕜 P) := exists_cost_structure.choose_spec.1

theorem ocost_eq (f : X ⟶ Y) (t : ℝ) :
    ocost f t = h ((X.ball 1).image f.hom) (Y.ball (Real.exp t)) :=
  (exists_cost_structure.choose_spec.2 f t).1

theorem ocost_scaled (f : X ⟶ Y) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ocost f t = h ((X.ball r).image f.hom) (Y.ball (Real.exp t*r)) :=
  ((exists_cost_structure.choose_spec.2 f t).2 r hr).1

theorem ocost_scaled_preimage (f : X ⟶ Y) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ocost f t = h (X.ball r) ((Y.ball (Real.exp t*r)).preimage f.hom) :=
  ((exists_cost_structure.choose_spec.2 f t).2 r hr).2.1

theorem ocost_scaled_eq_zero_iff {f : X ⟶ Y} {t r : ℝ} (hr : 0 < r) :
    ocost f t = 0 ↔ (X.ball r).image f.hom ≤ Y.ball (Real.exp t*r) :=
  ((exists_cost_structure.choose_spec.2 f t).2 r hr).2.2

theorem ocost_preimage (f : X ⟶ Y) (t : ℝ) :
    ocost f t = h (X.ball 1) ((Y.ball (Real.exp t)).preimage f.hom) := by
  simpa using ocost_scaled_preimage f t zero_lt_one

theorem ocost_eq_zero_iff {f : X ⟶ Y} {t : ℝ} :
    ocost f t = 0 ↔ (X.ball 1).image f.hom ≤ Y.ball (Real.exp t) := by
  simpa using ocost_scaled_eq_zero_iff (f := f) (t := t) zero_lt_one

theorem ocost_eq_zero_iff_forall {f : X ⟶ Y} {t : ℝ} :
    ocost f t = 0 ↔ ∀ ⦃U⦄ (x : X.obj U), X.ball 1 x → Y.ball (Real.exp t) (f.hom x) := by
  rw [ocost_eq_zero_iff, Part.image_le_iff_le_preimage]
  exact ⟨fun h _ _ hx => h hx, fun h _ x => h x⟩

theorem send_of_ocost_eq_zero {f : X ⟶ Y} {t : ℝ} (h : ocost f t = 0)
    {U : P.C} {x : X.obj U} {r : ℝ} (hx : X.ball r x) :
    Y.ball (Real.exp t*r) (f.hom x) := by
  rcases le_or_gt r 0 with hr | hr
  · have e : x = 0 := by
      change X.gauge.ball r x at hx
      simpa only [X.gauge.ball_nonpos hr, Part.bot_apply] using hx
    simp [e]
  exact ((ocost_scaled_eq_zero_iff hr).mp h) (Part.mem_image _ hx)

theorem ocost_scaled_le_iff {f : X ⟶ Y} {t r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} :
    ocost f t ≤ c ↔ ∀ ⦃U⦄ (x : X.obj U), X.ball r x →
      (Y.ball (Real.exp t*r)).cost (f.hom x) ≤ c := by
  rw [ocost_scaled_preimage _ _ hr]
  simp [h, Part.cost]

theorem ocost_le_iff {f : X ⟶ Y} {t : ℝ} {c : ℝ≥0∞} :
    ocost f t ≤ c ↔ ∀ ⦃U⦄ (x : X.obj U), X.ball 1 x →
      (Y.ball (Real.exp t)).cost (f.hom x) ≤ c := by
  simpa using ocost_scaled_le_iff (f := f) (t := t) (c := c) zero_lt_one

theorem cost_le_ocost (f : X ⟶ Y) (t : ℝ) {U : P.C} {x : X.obj U} (hx : X.ball 1 x) :
    (Y.ball (Real.exp t)).cost (f.hom x) ≤ ocost f t :=
  ocost_le_iff.mp le_rfl x hx

theorem cost_le_ocost_scaled (f : X ⟶ Y) (t : ℝ) {r : ℝ} (hr : 0 < r)
    {U : P.C} {x : X.obj U} (hx : X.ball r x) :
    (Y.ball (Real.exp t*r)).cost (f.hom x) ≤ ocost f t :=
  (ocost_scaled_le_iff hr).mp le_rfl x hx

@[simp] theorem ocost_real (f : X ⟶ Y) (t : ℝ) : ocost f.real t = ocost f t := by
  rw [ocost_eq, ocost_eq]; rfl

instance : CostLinear ℝ (Ban 𝕜 P) where
  ocost_smul a f _ _ h := ocost_smul (𝕜 := 𝕜) (a : 𝕜) f (by simpa using h)

section Real

variable {S T : Ban ℝ P}

/-- Regard any morphism of the underlying reduced sheaves as a Banach morphism. -/
def homOf (f : S.obj ⟶ T.obj) : S ⟶ T := ⟨f, linear f⟩

instance : (forget ℝ P).Full where
  map_surjective f := ⟨homOf f, rfl⟩

@[simp] theorem homOf_hom (f : S.obj ⟶ T.obj) : (homOf f).hom = f := rfl
@[simp] theorem homOf_of_hom (f : S ⟶ T) : homOf f.hom = f := rfl

def isoOf (e : S.obj ≅ T.obj) : S ≅ T := isoMk e (linear _)

@[simp] theorem isoOf_hom (e : S.obj ≅ T.obj) : (isoOf e).hom = homOf e.hom := rfl
@[simp] theorem isoOf_inv (e : S.obj ≅ T.obj) : (isoOf e).inv = homOf e.inv := rfl

/-- The canonical iso between any two Banach structures on the same group. -/
def changeGauge {X : P.RAb} (B C : Banach ℝ X) : Ban.mk X B ≅ Ban.mk X C :=
  isoOf (Iso.refl _)

end Real

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
