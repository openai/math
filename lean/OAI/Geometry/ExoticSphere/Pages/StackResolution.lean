import OAI.Geometry.ExoticSphere.Diagram.CrossingPatch
import OAI.Geometry.ExoticSphere.Pages.CornerData
import OAI.Geometry.ExoticSphere.Pages.ReducingSmoothing
import OAI.Geometry.Skein.ResolutionCube

/-!
Stacked links in a page cylinder admit a cube of resolutions. Bounds on the leaves control
generation of the stack and the error term of a through smoothing.
-/

/-! ## Resolution input on plane pages -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.StackResolution
open Set Function
open Skein.FramedFamily Manifold.PlanarIsotopy PlanarCurves Skein.FramedCurve Diagram
  Manifold.PlanarMulticurve
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing AnnularWords
  Pages

variable {n : ℕ}

abbrev SpatialLink := Ribbon (ComplexPlane.prod Skein.FramedFamily.R)

abbrev pageCylinder (n : ℕ) := puncturedPlane n ×ˢ (univ : Set ℝ)

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X := inferInstanceAs (T2Space (ℂ × ℝ))

lemma loopSet {γ : Set ℂ} (g : Multicurve n γ) : ClosedCurve ComplexPlane γ :=
  ⟨g.compact, g.mid⟩

def layer {γ : Set ℂ} (g : Multicurve n γ) (z : ℝ) : SpatialLink :=
  (loopSet g).layer z

lemma support_layer {γ : Set ℂ} (g : Multicurve n γ) (z : ℝ) :
    (layer g z).s = γ ×ˢ {z} := rfl

lemma disjoint_layers {γ η : Set ℂ} (g : Multicurve n γ) (h : Multicurve n η) :
    Disjoint (layer g (-1)).s (layer h 1).s := by
  rw [disjoint_left, support_layer, support_layer]
  exact fun p a b => (by norm_num : (-1 : ℝ) ≠ 1)
    ((show p.2 = (-1 : ℝ) from a.2).symm.trans b.2)

def stackLink {γ η : Set ℂ} (g : Multicurve n γ) (h : Multicurve n η) : SpatialLink :=
  (layer g (-1)).union (layer h 1) (disjoint_layers g h)

variable {H : Morita.PerfectHulls} {R : PhasedCategories}

structure ResolutionData (n : ℕ) (s : Page H R) (b : CylinderOps)
    (lab : s.Label → ClassMultiplicity) where
  gradedObjects : SpatialLink → Skein.ResolutionCube.GradedFamily s.category
  crossing {a : Fin 3 → SpatialLink} : CrossingIn (productOrientation Manifold.Orientation.complexOrientation) (pageCylinder n) a →
    Skein.ResolutionCube.CrossingTriangle (gradedObjects (a 0)) (gradedObjects (a 1)) (gradedObjects (a 2))
  isotopy_invariance {a a' : SpatialLink} : MotionIn (pageCylinder n) a a' → gradedObjects a = gradedObjects a'
  stack {γ η} (g : EssentialMulticurve n γ) (h : EssentialMulticurve n η) (i j : s.Label)
    (hi : label n γ = lab i) (hj : label n η = lab j) :
    gradedObjects (stackLink g.toMulticurve h.toMulticurve) 0 (s.stack b i j)
  layer {θ} (g : Multicurve n θ) {k : ℤ} {x : s.category} : gradedObjects (layer g 0) k x →
    ∃ i : s.Label, label n θ = lab i ∧ s.category.Thick ({s.generator i} : Set s.category) x ∧
      (EssentialMulticurve n θ → ∃ d : ℤ, k = 2*d ∧ Nonempty (s.category.ShiftedIso (s.generator i) x (writheShift d)))
  builds_generator (i) : s.category.GeneratedInDegrees s.simple (fun j d => lab j ≤ lab i ∧ d = 0) (s.generator i)

end Pages.StackResolution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.StackResolution
open Set Function Filter _root_.Topology
open Skein.FramedFamily Manifold.PlanarIsotopy PlanarCurves Skein.FramedCurve Diagram
  Manifold.PlanarMulticurve
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing AnnularWords
  Pages

variable {n : ℕ} {H : Morita.PerfectHulls} {R : PhasedCategories} {s : Page H R}
  {b : CylinderOps} {lab : s.Label → ClassMultiplicity}

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X := inferInstanceAs (T2Space (ℂ × ℝ))

namespace ResolutionData

variable {ι : Type} {ov un : Set ℂ} {pos : ι → Bool} {chart : ι → Base → ℂ}
  {i j : s.Label}

structure ResolutionCube [DecidableEq ι] (n : ℕ) (ov un : Set ℂ) (pos : ι → Bool)
    (chart : ι → Base → ℂ) (r : ℝ)
    (b : CylinderOps) (lab : s.Label → ClassMultiplicity) (i j : s.Label)
    (D : (ι → Fin 3) → Skein.ResolutionCube.GradedFamily s.category) : Prop where
  cube : Skein.ResolutionCube.Cube D
  center : D 1 0 (s.stack b i j)
  resolved {p : ι → Fin 3} : (∀ i, p i ≠ 1) →
    ∀ {k : ℤ} {x : s.category}, D p k x →
    ∃ d θ, Smoothing n ov un pos chart r d p θ ∧
      ∃ t : s.Label, label n θ = lab t ∧ s.category.Thick ({s.generator t} : Set s.category) x ∧
       (EssentialMulticurve n θ → ∃ v : ℤ, k = 2*v ∧ Nonempty (s.category.ShiftedIso (s.generator t) x (writheShift v)))

lemma eventually_exists_resolutionCube [Finite ι] [DecidableEq ι] (P : ResolutionData n s b lab)
    (hu : EssentialMulticurve n un) (ho : EssentialMulticurve n ov)
    (hi : label n un = lab i) (hj : label n ov = lab j)
    (eyes : CrossingCharts Manifold.Orientation.complexOrientation ov un pos chart) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ D, ResolutionCube n ov un pos chart r b lab i j D := by
  let : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  filter_upwards [drawCrossings.draw eyes (loopSet ho.toMulticurve) (loopSet hu.toMulticurve)
    (open_puncturedPlane _) isOpen_univ ordConnected_univ ho.sub hu.sub
    (show (-1:ℝ) < 1 by norm_num) (mem_univ _) (mem_univ _)]
  rintro r ⟨d, a, T⟩
  refine ⟨fun p => P.gradedObjects (a p), ⟨fun p i => P.crossing (T.cut p i), ?_, ?_⟩⟩
  · have eq : a 1 = stackLink hu.toMulticurve ho.toMulticurve :=
      T.stack_link (loopSet ho.toMulticurve) (loopSet hu.toMulticurve) _
    rw [eq]
    exact P.stack hu ho i j hi hj
  intro p last k x hx
  have plate := multicurve_mk (T.leaf p last).compact (T.leaf p last).interiorPoint (T.print_sub p)
  refine ⟨_, _, ⟨plate, last, T.pos_radius, T.smoothedAbs, T.square_positive, T.outside p,
        T.inside p⟩,
    P.layer plate ?_⟩
  have eq : P.gradedObjects (a p) = P.gradedObjects (StackResolution.layer plate 0) :=
    P.isotopy_invariance (T.flat p last 0 (mem_univ _))
  exact eq ▸ hx

lemma builds_of_thick (P : ResolutionData n s b lab)
    {allow : s.Label → Degree → Prop} {x : s.category} (h : s.category.Thick ({s.generator i} :
          Set s.category) x)
    (cheap : ∀ j, lab j ≤ lab i → ∀ e, allow j e) :
    s.category.GeneratedInDegrees s.simple allow x := by
  have k : s.category.Thick (range fun _ : Unit => s.generator i) x := by simpa using h
  let shift := s.hull.perfect.shift.some
  exact (k.build shift).of_generators shift fun _ _ _ =>
    (P.builds_generator i).monotone fun j _ m => cheap j m.1 _

theorem builds_stack (P : ResolutionData n s b lab)
    (counts : ∀ a b, s.crossings a b = intersectionNumber n (lab a) (lab b))
    (mono : ∀ a j k, lab j ≤ lab k → s.crossings a j ≤ s.crossings a k)
    {i j : s.Label} (melt : HasReducingResolution n (lab i) (lab j)) :
    s.category.GeneratedInDegrees s.simple (fun t e => totalDegree e = 0 ∨ s.crossings i t <
        s.crossings i j)
      (s.stack b i j) := by
  classical
  obtain ⟨_, _, hu, ho, hi, hj, ι, _, _, _, eyes, m⟩ := melt
  let := Fintype.ofFinite ι
  obtain ⟨_, ⟨_, T⟩, drop⟩ := ((P.eventually_exists_resolutionCube hu ho hi hj eyes).and m).exists
  refine T.cube.center_subset (E := s.category.GeneratedInDegrees s.simple _)
    (fun t => Morita.BundledCategory.GeneratedInDegrees.ext t) ?_ T.center
  intro p last x hx
  obtain ⟨_, θ, f, t, label', thick, top⟩ := T.resolved last hx
  by_cases c : EssentialMulticurve n θ
  · obtain ⟨v, -, ⟨ch⟩⟩ := top c
    refine (P.builds_generator t).shift s.hull.perfect.shift.some ?_ ch
    rintro k _ ⟨-, rfl⟩
    left; rw [add_zero]; simp [totalDegree, writheShift]
  have lt : s.crossings i t < s.crossings i j := by
    rw [counts, counts, ←label', ←hi, ←hj]
    exact drop f c
  exact P.builds_of_thick thick fun k hk _ => Or.inr ((mono _ _ _ hk).trans_lt lt)

theorem through_triangle (P : ResolutionData n s b lab)
    [Finite ι] [Nonempty ι]
    {rich : ClassMultiplicity → Prop} {cheap : s.Label → Prop} {plus : Bool}
    (hu : EssentialMulticurve n un) (ho : EssentialMulticurve n ov)
    (hi : label n un = lab i) (hj : label n ov = lab j)
    (eyes : CrossingCharts Manifold.Orientation.complexOrientation ov un (fun _ => plus) chart)
    (spot : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {d p θ}, Smoothing n ov un (fun _ => plus) chart r d p θ →
      ((∀ i, p i = smoothingIndex plus) → EssentialMulticurve n θ ∧ rich (label n θ)) ∧
      ((∃ i, p i ≠ smoothingIndex plus) → ∀ t, lab t ≤ label n θ → cheap t)) :
    ∃ t : s.Label, rich (lab t) ∧ ∃ v : ℤ, Nat.card ι = 2*v ∧
      ∃ x, s.category.GeneratedInDegrees s.simple (fun k _ => cheap k) x ∧
        if plus then s.category.FormsTriangle (s.hull.shift (writheShift v) (s.generator t))
          (s.stack b i j) x
        else s.category.FormsTriangle x (s.stack b i j) (s.hull.shift (writheShift (-v))
            (s.generator t)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨_, ⟨D, T⟩, face⟩ := ((P.eventually_exists_resolutionCube hu ho hi hj eyes).and spot).exists
  let E : Set s.category := s.category.GeneratedInDegrees s.simple (fun k _ => cheap k)
  have add : Skein.ResolutionCube.ExtensionClosed E :=
    fun t => Morita.BundledCategory.GeneratedInDegrees.ext t
  have cheapLeaf (p) (last : ∀ i, p i ≠ 1) (sw : ∃ i, p i ≠ smoothingIndex plus) :
      Skein.ResolutionCube.shiftedFiber D 0 p ⊆ E := by
    intro x hx
    obtain ⟨_, _, f, t, id, thick, -⟩ := T.resolved last hx
    exact P.builds_of_thick thick fun _ hk _ => (face f).2 sw _ (hk.trans_eq id.symm)
  have richLeaf (p) (all : ∀ i, p i = smoothingIndex plus) {k : ℤ} {y} (hy : D p k y) :
      ∃ t : s.Label, rich (lab t) ∧ ∃ v, k = 2*v ∧
        s.category.Isomorphic y (s.hull.shift (writheShift v) (s.generator t)) := by
    have last (i) : p i ≠ 1 := by rw [all]; cases plus <;> decide
    obtain ⟨_, _, f, t, id, -, top⟩ := T.resolved last hy
    obtain ⟨c, h⟩ := (face f).1 all
    obtain ⟨v, eq, ⟨ch⟩⟩ := top c
    exact ⟨_, id ▸ h, _, eq, ⟨ch.compare (s.hull.perfect.shift.some.iso _ _)⟩⟩
  rw [Nat.card_eq_fintype_card]
  cases plus
  · obtain ⟨_, hy, x, c, m⟩ := (T.cube.fiberIn s.hull.perfect add fun p l ⟨i, w⟩ =>
      cheapLeaf p l ⟨i,w ▸ (by decide : (0:Fin 3) ≠ smoothingIndex false)⟩).forward T.center
    obtain ⟨t, h, v, e, g⟩ := richLeaf _ (fun _ => rfl) hy
    refine ⟨t, h, -v, by omega, x, c, ?_⟩
    simpa only [neg_neg, Bool.false_eq_true,↓reduceIte] using
      m.isomorphic (.refl ..) (.refl ..) g
  · obtain ⟨_, hy, x, c, m⟩ := (T.cube.coneIn s.hull.perfect add fun p l ⟨i, w⟩ =>
      cheapLeaf p l ⟨i,w ▸ (by decide : (2:Fin 3) ≠ smoothingIndex true)⟩).backward T.center
    obtain ⟨t, h, v, e, g⟩ := richLeaf _ (fun _ => rfl) hy
    refine ⟨t, h, v, by omega, x, c, ?_⟩
    rw [ite_eq_left rfl]; exact m.isomorphic g (.refl ..) (.refl ..)

end ResolutionData
end Pages.StackResolution

end

end OAI.Geometry.ExoticSphere
