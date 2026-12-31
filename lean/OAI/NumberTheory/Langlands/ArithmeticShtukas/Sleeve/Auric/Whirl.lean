module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Swings.Swing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Gait

/-!
# Swing desiderata

A Swing path with the stronger property of preserving widened
posts statically (vertex after transfer does not depend on width).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric

open LatticeModifications Supply Emission Reservoir UpperHalfPlane _root_.CategoryTheory DG
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
variable {x y z : Auric K S A U} {u v w : Width}

/-- Posts transfer statically. -/
def Hangs (π : (x.port u).C ⟶ (y.port v).C) : Prop :=
  ∀ {t a}, x.Post t a → ∃ b, y.Post t b ∧
    ∀ d ≤ u, Nonempty (π.obj (x.widen u d a) ≅ y.widen v d b)

namespace Inertial

variable {X : x.Inertial} {Y : y.Inertial} {Z : z.Inertial}

/-- Station transfer with a scale factor. -/
structure Whirl (F : (X.davit u).Act ⥤ (Y.davit v).Act)
    (π : (x.port u).C ⟶ (y.port v).C) (r : ℝ) : Prop where
  width : u ≤ v
  swings : Swings F π r
  hangs : Hangs π

lemma Whirl.comp {F : (X.davit u).Act ⥤ (Y.davit v).Act}
    {π : (x.port u).C ⟶ (y.port v).C} {r : ℝ}
    {G : (Y.davit v).Act ⥤ (Z.davit w).Act}
    {ρ : (y.port v).C ⟶ (z.port w).C} {s : ℝ}
    (h : Whirl F π r) (k : Whirl G ρ s) :
    Whirl (F ⋙ G) (π ≫ ρ) (r*s) where
  width := h.width.trans k.width
  swings := h.swings.trans k.swings
  hangs a := by
    obtain ⟨_, b, i⟩ := h.hangs a
    obtain ⟨_, c, j⟩ := k.hangs b
    exact ⟨_, c, fun d e => ⟨DMap.objComp .. ≪≫ ρ.h.mapIso (i d e).some ≪≫
      (j d (e.trans h.width)).some⟩⟩

def Whirls (X : x.Inertial) (Y : y.Inertial) (π : (x.port u).C ⟶ (y.port v).C)
    (r : ℝ) : Prop :=
  ∃ F : (X.davit u).Act ⥤ (Y.davit v).Act, Whirl F π r

lemma Whirls.make {π : (x.port u).C ⟶ (y.port v).C} {r : ℝ}
    (w : u ≤ v) (gait : Gait (X.davit u) (Y.davit v) π.h)
    (shows : (x.dial u).Shows (y.dial v) π r)
    (hangs : Hangs π)
    (fee : ∀ b, Y.fee v (π.obj b) = r * X.fee u b) :
    X.Whirls Y π r := by
  obtain ⟨F, f, p, s⟩ := gait
  refine ⟨F, w, ⟨f, s, shows, fee, ?_, p⟩, hangs⟩
  rintro t _ ⟨a, h, d, e, rfl⟩
  obtain ⟨b, k, z⟩ := hangs h
  exact ⟨_, ⟨b, k, d, e.trans w, rfl⟩, z d e⟩
