import OAI.Geometry.ExoticSphere.Pages.CornerData
import OAI.Geometry.ExoticSphere.Pages.SignedFunctions
import OAI.Geometry.Manifold.PlanarMulticurve.Transport

/-!
A multicurve on the punctured page determines a tangle, a generator and a stack of generators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve

structure MulticurveLabel (n : ℕ) where
  multiplicities : ClassMultiplicity
  genuine : CompatibleClasses n multiplicities
  vanishes_at_punctures : EvenAtPunctures n multiplicities

variable {n : ℕ} {γ : Set ℂ}

namespace MulticurveLabel

lemma ext {i j : MulticurveLabel n} (e : i.multiplicities = j.multiplicities) : i = j := by
  cases i; cases j; cases e; rfl

instance : Zero (MulticurveLabel n) := ⟨⟨0, CompatibleClasses.zero n, EvenAtPunctures.zero n⟩⟩

lemma zero_b : (0 : MulticurveLabel n).multiplicities = 0 := rfl

structure Below (i j : MulticurveLabel n) : Prop where
  le : i.multiplicities ≤ j.multiplicities
  parity (k) : i.multiplicities k ≡ j.multiplicities k [MOD 2]

def Realized (i : MulticurveLabel n) : Prop :=
  ∃ γ, EssentialMulticurve n γ ∧ label n γ = i.multiplicities

open Classical in
def supportCurves (i : MulticurveLabel n) : Set ℂ :=
  if i = 0 then ∅ else
    if h : i.Realized then h.choose else ∅

lemma zero_face : (0 : MulticurveLabel n).supportCurves = ∅ := ite_eq_left rfl

lemma face_clean (i : MulticurveLabel n) : EssentialMulticurve n i.supportCurves := by
  unfold supportCurves
  split
  · exact EssentialMulticurve.empty n
  split
  · rename_i h; exact h.choose_spec.1
  exact EssentialMulticurve.empty n

lemma face_eq {i : MulticurveLabel n} (h : i.Realized) :
    label n i.supportCurves = i.multiplicities := by
  by_cases e : i = 0
  · rw [e, zero_face, label_empty, zero_b]
  rw [supportCurves, ite_eq_right e, dite_eq_left h]
  exact h.choose_spec.2

lemma face_admitsPhase (i : MulticurveLabel n) : EvenAtPunctures n (label n i.supportCurves) := by
  by_cases h : i.Realized
  · rw [face_eq h]
    exact i.vanishes_at_punctures
  simp [supportCurves, h, label_empty]
  exact EvenAtPunctures.zero n

end MulticurveLabel

lemma nonnegative_iff (p : Multicurve n γ) (s : SignedFunction n γ) :
    s.PositiveAtPunctures ↔ EvenAtPunctures n (label n γ) := by
  rw [s.positiveAtPunctures_iff_locallyOne, p.evenAtPunctures_iff]
  exact ⟨fun h _ ⟨i, e⟩ => e ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩

abbrev phasedPage (n : ℕ) := nil .lifted (slab n)

def phasedWire (p : Multicurve n γ) (q : EvenAtPunctures n (label n γ)) :
    PhasedTangle (phasedPage n) :=
  (signedFunctionOfCurve p).wire ((nonnegative_iff p _).mpr q)

lemma phasedWire_empty (p : Multicurve n ∅) (q : EvenAtPunctures n (label n ∅)) :
    phasedWire p q = emptyTangle := by
  unfold phasedWire
  simp only [signedFunctionOfCurve_empty]
  exact DefiningFunction.blank_wire n

def generatorWire (i : MulticurveLabel n) : PhasedTangle (phasedPage n) :=
  phasedWire i.face_clean.toMulticurve i.face_admitsPhase

lemma generatorWire_zero : generatorWire (0 : MulticurveLabel n) = emptyTangle := by
  unfold generatorWire
  simp only [MulticurveLabel.zero_face]
  exact phasedWire_empty _ _

lemma generatorWire_mem (i : MulticurveLabel n) (x : PageCylinder n) :
    x ∈ Skein.TangleCategory.support (generatorWire i).tangle.w ↔ x.1.val ∈ i.supportCurves ∧ x.2 =
      0 :=
  ((signedFunctionOfCurve i.face_clean.toMulticurve).frame_mem x).trans
    (DefiningFunction.definingPair_zero _ _)

variable (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories)

abbrev pageHull (n : ℕ) := H.hull (R.C (phasedPage n))

abbrev pageCategory (n : ℕ) := (pageHull H R n).category

abbrev liftWire (x : PhasedTangle (phasedPage n)) : pageCategory H R n :=
  (pageHull H R n).includeObj x

abbrev generator (i : MulticurveLabel n) := liftWire H R (generatorWire i)

abbrev stack (b : CylinderOps) (i j : MulticurveLabel n) :=
  liftWire H R ((AnnularWords.stackingOperation b (page n) .lifted).obj (generatorWire i)
      (generatorWire j))

abbrev crossings (i j : MulticurveLabel n) : ℕ :=
  intersectionNumber n i.multiplicities j.multiplicities

variable {H R}

def sheet (top : MulticurveLabel n → pageCategory H R n) : Pages.Page H R where
  surface := page n
  Label := MulticurveLabel n
  tangle := generatorWire
  at_zero i x h := ((generatorWire_mem i x).mp h).2
  empty := 0
  empty_eq_vacuum := generatorWire_zero
  crossings := crossings
  simple := top

variable (H R)

structure PageSummands (n : ℕ) where
  top : MulticurveLabel n → pageCategory H R n
  base : (sheet top).GeneratorLaws
  split (i : MulticurveLabel n) : ∃ (k : ℕ) (j : Fin k → MulticurveLabel n), (∀ t, (j t).Below i) ∧
    Nonempty ((pageCategory H R n).Biproduct (top ∘ j) (generator H R i))
  retract {i j : MulticurveLabel n} : i.Below j →
    Nonempty ((pageCategory H R n).Retract (generator H R i) (generator H R j))

abbrev PageFamily := ∀ {n : ℕ}, TwoOrThree n → PageSummands H R n

variable {H R}

abbrev PageSummands.page (L : PageSummands H R n) := sheet L.top

abbrev holes : Pages.BoundaryCount → ℕ
  | .three => 2
  | .four => 3

lemma holes_short (s) : TwoOrThree (holes s) := by cases s <;> constructor <;> decide

def PageFamily.pageCategories (T : PageFamily H R) : Pages.PageFamily H R :=
  fun s => ⟨(T (holes_short s)).page, (T (holes_short s)).base⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere
