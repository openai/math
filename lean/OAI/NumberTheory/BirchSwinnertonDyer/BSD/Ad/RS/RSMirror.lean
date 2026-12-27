module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Mirror surfaces

`Mirror X` type synonym. Same points/sets, topology, distance, measurable sets.
Opposite analytic orientation. `toMirror` and `ofMirror` identify points in the two versions.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open scoped ComplexConjugate

lemma analyticAt_conj_conj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
  simpa using hw.conj_conj

def Mirror (X : Type) := X

variable {X Y : Type}

-- Use distinctive names.
def toMirror (x : X) : Mirror X := x
def ofMirror (x : Mirror X) : X := x

@[simp] lemma to_ofMirror (x : Mirror X) : toMirror (ofMirror x) = x := rfl
@[simp] lemma of_toMirror (x : X) : ofMirror (toMirror x) = x := rfl

namespace Mirror

instance [TopologicalSpace X] : TopologicalSpace (Mirror X) :=
  show TopologicalSpace X from inferInstance
instance [MetricSpace X] : MetricSpace (Mirror X) := show MetricSpace X from inferInstance
instance [MeasurableSpace X] : MeasurableSpace (Mirror X) :=
  show MeasurableSpace X from inferInstance

@[simp] lemma dist_to [MetricSpace X] (x y : X) :
    dist (toMirror x) (toMirror y) = dist x y := rfl
@[simp] lemma dist_of [MetricSpace X] (x y : Mirror X) :
    dist (ofMirror x) (ofMirror y) = dist x y := rfl

variable [TopologicalSpace X]

instance [h : CompactSpace X] : CompactSpace (Mirror X) := h
instance [h : ConnectedSpace X] : ConnectedSpace (Mirror X) := h
instance [h : T2Space X] : T2Space (Mirror X) := h
instance [h : SecondCountableTopology X] : SecondCountableTopology (Mirror X) := h
instance [MeasurableSpace X] [h : BorelSpace X] : BorelSpace (Mirror X) := h

variable [Surface X]

def mirrorOpen (c : Chart X) : OpenPartialHomeomorph ℂ (Mirror X) :=
  Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph.trans c.toOpen

instance : Surface (Mirror X) where
  atlas := range mirrorOpen
  cover x := by
    obtain ⟨c,hx⟩ := exists_chart (ofMirror x)
    exact ⟨_, mem_range_self c, hx, trivial⟩
  compat := by
    rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ z hz ht
    exact analyticAt_conj_conj (f:=d.symm ∘ c)
      (holAt_complex.mp ((d.symm.holAt (x:=c (conj z)) ht.1).comp (c.holAt hz.2)))

end Mirror


section
variable [TopologicalSpace X] [Surface X]

namespace Patch
variable (c : Chart X)

def mirror : Chart (Mirror X) :=
  Surface.patch (c:=Mirror.mirrorOpen c) ⟨c,rfl⟩

@[simp] lemma mirror_apply (z : ℂ) : c.mirror z = toMirror (c (conj z)) := rfl
@[simp] lemma mirror_symm_apply (x : Mirror X) : c.mirror.symm x = conj (c.symm (ofMirror x)) := rfl

@[simp] lemma mirror_source : c.mirror.source = conj ⁻¹' c.source :=
  ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial,h⟩⟩
@[simp] lemma mirror_target : c.mirror.target = ofMirror ⁻¹' c.target :=
  ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h,trivial⟩⟩

@[simp] lemma mirror_disk (r : ℝ) :
    c.mirror '' closedBall 0 r = ofMirror ⁻¹' (c '' closedBall 0 r) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨conj z, by simpa using hz, rfl⟩
  · rintro ⟨z,hz,hx⟩
    exact ⟨conj z, by simpa using hz, by simp [hx]⟩

end Patch


variable [TopologicalSpace Y] [Surface Y]

lemma HolAt.bothMirror {f : X → Y} {x : X} (h : HolAt f x) :
    HolAt (toMirror ∘ f ∘ ofMirror) (toMirror x) := by
  refine ⟨h.continuousAt, ?_⟩
  rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ z hz he ht
  have he' : c (conj z) = x := he
  subst x
  exact analyticAt_conj_conj (f:=d.symm ∘ f ∘ c) (holAt_complex.mp <|
    ((d.symm.holAt (x:=f (c (conj z))) ht.1).comp h).comp (c.holAt hz.2))

def Patch.bothMirror (p : Patch X Y) : Patch (Mirror X) (Mirror Y) :=
  ⟨p.toOpen, fun x hx ↦ (p.holAt (x:=ofMirror x) hx).bothMirror,
    fun y hy ↦ (p.symm.holAt (x:=ofMirror y) hy).bothMirror⟩

lemma niceAt_ofMirror {M : Type*} [PseudoMetricSpace M] (f : X → M) (x : Mirror X) :
    NiceAt (f ∘ ofMirror) x ↔ NiceAt f (ofMirror x) := by
  obtain ⟨c,hx⟩ := exists_chart (ofMirror x)
  have hx' : x ∈ c.mirror.target := by simpa using hx
  rw [niceAt_chart_symm c.mirror hx', niceAt_chart_symm c hx, c.mirror_symm_apply x]
  have hc (z : ℂ) : LipAt (conj : ℂ → ℂ) z := Complex.conjLIE.isometry.lipschitzWith.lipAt
  refine ⟨fun h ↦ (h.comp (hc _)).congr (Eventually.of_forall fun z ↦ by simp),
    fun h ↦ h.comp_of_eq (hc _) (by simp)⟩


namespace Hole
variable (u : Hole X)

def mirror : Hole (Mirror X) :=
  ⟨u.map.mirror, by
    rw [Patch.mirror_source]
    intro z hz
    exact u.domain (by simpa using hz)⟩

@[simp] lemma mirror_map : u.mirror.map = u.map.mirror := rfl
@[simp] lemma mirror_center : u.mirror.center = toMirror u.center := by simp [center]
@[simp] lemma mirror_disk : u.mirror.disk = ofMirror ⁻¹' u.disk := u.map.mirror_disk 1

@[simp] lemma mirror_inside : u.mirror.inside = ofMirror ⁻¹' u.inside := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨conj z, by simpa using hz, rfl⟩
  · rintro ⟨z,hz,hx⟩
    exact ⟨conj z, by simpa using hz, by simp [hx]⟩

@[simp] lemma mirror_edge : u.mirror.edge = ofMirror ⁻¹' u.edge := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨conj z, by simpa using hz, rfl⟩
  · rintro ⟨z,hz,hx⟩
    exact ⟨conj z, by simpa using hz, by simp [hx]⟩

@[simp] lemma mirror_ring (t θ : ℝ) : u.mirror.ring t θ = toMirror (u.ring t (-θ)) := by
  simp [ring, circleMap, ← Complex.exp_conj]

end Hole

namespace Config
variable {ι : Type} (H : Config X ι)

def mirror : Config (Mirror X) ι :=
  ⟨fun i ↦ (H.hole i).mirror, fun _ _ hij ↦ by
    simp only [Hole.mirror_disk]
    exact (H.disjoint hij).preimage _⟩

@[simp] lemma mirror_hole (i : ι) : H.mirror.hole i = (H.hole i).mirror := rfl
@[simp] lemma mirror_free : H.mirror.free = ofMirror ⁻¹' H.free := by ext; simp [mem_free]
@[simp] lemma mirror_outside : H.mirror.outside = ofMirror ⁻¹' H.outside := by ext; simp [mem_outside]

lemma Room.mirror {H : Config X ι} {r : ℝ} (h : H.Room r) : H.mirror.Room r where
  domain i := by
    simp only [mirror_hole,Hole.mirror_map,Patch.mirror_source]
    intro z hz
    exact h.domain i (by simpa using hz)
  disjoint := by
    intro i j hij
    simp only [mirror_hole,Hole.mirror_map,Patch.mirror_disk]
    exact (h.disjoint hij).preimage _

end Config
end

instance [MetricSpace X] [Surface X] [GoodMetric X] : GoodMetric (Mirror X) := by
  have hc (z : ℂ) : LipAt (conj : ℂ → ℂ) z := Complex.conjLIE.isometry.lipschitzWith.lipAt
  refine goodMetric_of_cover fun x ↦ ?_
  obtain ⟨c,hx⟩ := exists_chart (ofMirror x)
  refine ⟨c.mirror, by simpa using hx, (hc _).comp (c.symm.lipAt hx), ?_⟩
  exact (c.lipAt (c.map_target hx)).comp_of_eq (hc (c.mirror.symm x)) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
