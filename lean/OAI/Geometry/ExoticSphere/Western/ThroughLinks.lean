import OAI.Geometry.Skein.FramedFamily.AngularVelocity

/-!
A split through link in the torus collar consists of capped strands and optional node hoops.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Manifold.PlanarIsotopy (spin_zero spin_half spin_add spin_ne)

abbrev Torus := Circle × Circle

abbrev NodeCoordinates := Torus × ℝ

abbrev node : OpenManifold 3 := (smoothCircle.prod smoothCircle).prod R

abbrev Cylinder : OpenManifold 2 := smoothCircle.prod R

def nodeOrientation : Orientation.Field node :=
  Manifold.Orientation.rightFirst Manifold.Orientation.torusOrientation
    Manifold.Orientation.realOrientation

def slab : Set NodeCoordinates := {p | p.2 ∈ Icc (-1) 1}

def core : Set NodeCoordinates := {p | p.2 ∈ Ioo (-1) 1}

def xProj (p : NodeCoordinates) := p.1.1

def yProj (p : NodeCoordinates) := p.1.2

def multiplicity (c : Bool) : ℕ := if c then 1 else 2

def orbitAngle (c : Bool) (p : NodeCoordinates) := p.1.1 / p.1.2 ^ multiplicity c

def endpoint (c : Bool) : ℝ := if c then 1/2 else 3/4

def p₀ : Torus := (1, 1)

def p₁ (c : Bool) : Torus := (1, spin (endpoint c))

def verticalStrands (c : Bool) : Set NodeCoordinates := {p | p.1 = p₀ ∨ p.1 = p₁ c}

def axis (p : NodeCoordinates) : ModelSpace node :=
  ((angularVelocity p.1.1, 0), 0)

/-- Q vertical. -/
def vertical (c : Bool) (p : NodeCoordinates) : ModelSpace node :=
  (((multiplicity c : ℝ) • angularVelocity p.1.1, angularVelocity p.1.2), 0)

def mix (c : Bool) (r : ℝ) (p : NodeCoordinates) : ModelSpace node :=
  (1-r) • axis p + r • vertical c p

/-- Framing cutoff function, transition .85 to .95. -/
def taper (s : ℝ) := Real.smoothTransition (10*s - 8.5)

def collarFraming (c : Bool) (p : NodeCoordinates) : ModelSpace node :=
  mix c (taper p.2) p

structure ThroughLink (c : Bool) (W : Manifold.Collars.OrientedManifold 3) where
  chart : NodeCoordinates → W.X
  positive : ∀ p ∈ slab, Manifold.Orientation.PreservesOrientationAt nodeOrientation W.orientation chart p
  inj : InjOn chart slab
  link : Ribbon W.toOpenManifold
  through : ∀ p ∈ slab, chart p ∈ link.s ↔ p ∈ verticalStrands c
  frame : ∀ p ∈ slab, p ∈ verticalStrands c →
    link.v (chart p) = derivAt node W.toOpenManifold chart p (collarFraming c p)

/-! ## Caps -/

def AngularChange (f : ℝ → Circle) (r : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ContinuousOn u seg ∧ EqOn (spin ∘ u) f seg ∧ u 1 - u 0 = r

def projection (angle : NodeCoordinates → Circle) (p : NodeCoordinates) : Circle × ℝ :=
  (angle p, p.2)

structure Cap (c : Bool) (endpt : ℝ) (angle : NodeCoordinates → Circle) where
  arc : ℝ → NodeCoordinates
  smooth : ∀ t ∈ seg, SmoothAt R node arc t
  left : ∃ v : ℝ, 0 < v ∧ arc =ᶠ[𝓝 0] fun t => (p₀, endpt - endpt * v * t)
  right : ∃ v : ℝ, 0 < v ∧ arc =ᶠ[𝓝 1] fun t => (p₁ c, endpt - endpt * v * (1-t))
  inside : MapsTo arc (Ioo 0 1) core
  simple : EmbeddedArc ThroughLinks.Cylinder .edge (projection angle ∘ arc)
  short : ∃ r, |r| < 1 ∧ AngularChange (angle ∘ arc) r

structure ProjectedCircle (angle : NodeCoordinates → Circle) where
  arc : ℝ → NodeCoordinates
  smooth : ∀ t ∈ seg, SmoothAt R node arc t
  seam : arc =ᶠ[𝓝 0] fun t => arc (t+1)
  inside : MapsTo arc seg core
  projection_immersed : ImmersedArc ThroughLinks.Cylinder (projection angle ∘ arc)
  inj : InjOn (projection angle ∘ arc) (Ioc 0 1)
  angularChange : AngularChange (angle ∘ arc) 1

structure CappedSide (c : Bool) (endpt : ℝ) (angle : NodeCoordinates → Circle) where
  cap : Cap c endpt angle
  extra : Set NodeCoordinates
  state : extra = ∅ ∨ ∃ h : ProjectedCircle angle, extra = h.arc '' seg
  separate : ∀ p ∈ extra, ∀ t ∈ seg, endpt * p.2 < endpt * (cap.arc t).2

def CappedSide.trace {c e angle} (b : CappedSide c e angle) :=
  b.cap.arc '' seg ∪ b.extra

variable {c : Bool} {W : Manifold.Collars.OrientedManifold 3}

def ThroughLink.Framing (g : ThroughLink c W) (L : Ribbon W.toOpenManifold)
    (s : Set NodeCoordinates)
    (v : NodeCoordinates → ModelSpace node) : Prop :=
  ∀ p ∈ s, L.v (g.chart p) = derivAt node W.toOpenManifold g.chart p (v p)

structure SeparatedResolution (g : ThroughLink c W) (L : Ribbon W.toOpenManifold)
    (angle : NodeCoordinates → Circle) where
  lowerSide : CappedSide c (-1) yProj
  upperSide : CappedSide c 1 angle
  level : ℝ
  bound : |level| ≤ 1/2
  lower : ∀ p ∈ lowerSide.trace, p.2 < level
  upper : ∀ p ∈ upperSide.trace, level < p.2
  window : ∀ p ∈ slab, g.chart p ∈ L.s ↔ p ∈ lowerSide.trace ∨ p ∈ upperSide.trace
  outside : ∀ x ∉ g.chart '' core, (x ∈ L.s ↔ x ∈ g.link.s) ∧ L.v x = g.link.v x
  lowerFrame : g.Framing L lowerSide.trace axis

def ThroughLink.LowResolution (g : ThroughLink c W) (L : Ribbon W.toOpenManifold) : Prop :=
  ∃ o : SeparatedResolution g L yProj,
    (∀ p ∈ o.lowerSide.trace ∪ o.upperSide.trace, xProj p = 1) ∧
    g.Framing L o.upperSide.trace (collarFraming c) ∧ o.upperSide.extra = ∅

def ThroughLink.InitialSwitch (g : ThroughLink c W) (L : Ribbon W.toOpenManifold) : Prop :=
  ∃ o : SeparatedResolution g L (orbitAngle c), AngularChange (orbitAngle c ∘ o.upperSide.cap.arc)
    (if c then 1/2 else -1/2) ∧ o.upperSide.extra = ∅

def ThroughLink.HighResolution (g : ThroughLink c W) (L : Ribbon W.toOpenManifold) : Prop :=
  ∃ o : SeparatedResolution g L (orbitAngle c), g.Framing L o.upperSide.trace (vertical c) ∧
    (AngularChange (orbitAngle c ∘ o.upperSide.cap.arc) (1/2) ∨
      (AngularChange (orbitAngle c ∘ o.upperSide.cap.arc) (-1/2) ∧ AngularChange
          (xProj ∘ o.upperSide.cap.arc) (-1)
        ∧ o.upperSide.extra = ∅))

lemma slab_compact : IsCompact slab := by
  rw [show slab = univ ×ˢ Icc (-1 : ℝ) 1 from
    Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩]
  exact isCompact_univ.prod isCompact_Icc

lemma core_slab : core ⊆ slab := fun _ h => Ioo_subset_Icc_self h

lemma core_open : IsOpen core := isOpen_Ioo.preimage continuous_snd

lemma endpoint_mem (c) : endpoint c ∈ Ioo (0 : ℝ) 1 := by
  cases c <;> norm_num [endpoint]

lemma points_ne (c) : p₀ ≠ p₁ c := by
  intro h
  have := congrArg Prod.snd h
  exact spin_ne (endpoint_mem c).1 (by simpa using (endpoint_mem c).2) (spin_zero.trans this)

lemma orbitAngle_head (c s) : orbitAngle c (p₁ c, s) = -1 := by
  cases c
  · rw [orbitAngle, p₁]
    change (1 : Circle) / spin (3/4) ^ 2 = -1
    rw [sq, ← spin_add, show (3 : ℝ)/4+3/4 = 1/2+1 by norm_num, spin_period, spin_half]
    simp
  · simp [orbitAngle, p₁, multiplicity, endpoint, spin_half, -one_div]
    simp

lemma smoothAt_x (p) : SmoothAt node smoothCircle xProj p := smoothAt_fst.fst

lemma smoothAt_y (p) : SmoothAt node smoothCircle yProj p := smoothAt_fst.snd

lemma taper_low {s} (h : s ≤ 0.85) : taper s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma taper_high {s} (h : 0.95 ≤ s) : taper s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma taper_seg (s) : taper s ∈ seg :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma mix_zero (c p) : mix c 0 p = axis p := by simp [mix]

lemma mix_one (c p) : mix c 1 p = vertical c p := by simp [mix]

lemma collarFraming_low {p} (h : p.2 ≤ 0.85) : collarFraming c p = axis p := by
  rw [collarFraming, taper_low h, mix_zero]

lemma collarFraming_high {p} (h : 0.95 ≤ p.2) : collarFraming c p = vertical c p := by
  rw [collarFraming, taper_high h, mix_one]

section
variable {k : ℕ} {A : OpenManifold k} {z : A.X} {s : Set A.X} {f : A.X → NodeCoordinates}
  {r : A.X → ℝ}

lemma along_vertical (c) (h : SmoothGermWithin A node f s z) (hz : z ∈ s) :
    VelocityAlong A node f (vertical c ∘ f) s z :=
  (((h.fst.fst.angularVelocity hz).smul (smoothAt_const _).smoothGermWithin hz).pair
      (h.fst.snd.angularVelocity hz)).pair
    (.zero h.snd)

end

namespace ThroughLink

variable (g : ThroughLink c W)

lemma localDiffeo {p} (hp : p ∈ slab) :
    LocalDiffeoAt node W.toOpenManifold g.chart p := (g.positive p hp).regular

lemma smoothAt {p} (hp : p ∈ slab) : SmoothAt node W.toOpenManifold g.chart p :=
  (g.localDiffeo hp).smoothAt

lemma continuous : ContinuousOn g.chart slab :=
  fun _ hp => (g.smoothAt hp).continuous.continuousWithinAt

end ThroughLink

variable {angle : NodeCoordinates → Circle} {e : ℝ}

namespace Cap
variable (a : Cap c e angle)

lemma start : a.arc 0 = (p₀, e) := by
  simpa using a.left.choose_spec.2.eq_of_nhds

lemma finish : a.arc 1 = (p₁ c, e) := by
  simpa using a.right.choose_spec.2.eq_of_nhds

lemma maps (he : e ∈ Icc (-1 : ℝ) 1) : MapsTo a.arc seg slab := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|lt
  · rw [a.start]; exact he
  rcases ht.2.eq_or_lt with rfl|gt
  · rw [a.finish]; exact he
  exact core_slab (a.inside ⟨lt, gt⟩)

end Cap

namespace CappedSide
variable (b : CappedSide c e angle)

lemma extra_core : b.extra ⊆ core := by
  rcases b.state with E|⟨a,E⟩
  · rw [E]; exact empty_subset _
  rw [E]; exact a.inside.image_subset

lemma sub_slab (he : e ∈ Icc (-1 : ℝ) 1) : b.trace ⊆ slab :=
  union_subset (b.cap.maps he).image_subset (b.extra_core.trans core_slab)

end CappedSide

namespace SeparatedResolution
variable {g : ThroughLink c W} {L : Ribbon W.toOpenManifold} (o : SeparatedResolution g L angle)

lemma lowerSide_slab : o.lowerSide.trace ⊆ slab := o.lowerSide.sub_slab (by norm_num)

lemma upperSide_slab : o.upperSide.trace ⊆ slab := o.upperSide.sub_slab (by norm_num)

lemma lowerSide_collarFraming : g.Framing L o.lowerSide.trace (collarFraming c) := by
  intro p hp
  rw [o.lowerFrame p hp, collarFraming_low]
  exact ((o.lower p hp).le.trans (abs_le.mp o.bound).2).trans (by norm_num)

lemma set_eq : L.s = (g.link.s \ g.chart '' core) ∪
    (g.chart '' o.lowerSide.trace ∪ g.chart '' o.upperSide.trace) := by
  rw [← image_union]
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ g.chart '' core
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inr ⟨p, (o.window p (core_slab hp)).mp hx, rfl⟩
    exact Or.inl ⟨(o.outside x h).1.mp hx, h⟩
  rintro (⟨hx,h⟩|⟨p,hp,rfl⟩)
  · exact (o.outside x h).1.mpr hx
  exact (o.window p (union_subset o.lowerSide_slab o.upperSide_slab hp)).mpr hp

end SeparatedResolution

end Western.ThroughLinks

end

end OAI.Geometry.ExoticSphere
