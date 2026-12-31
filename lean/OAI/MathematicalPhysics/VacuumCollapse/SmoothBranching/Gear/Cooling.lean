module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Vortex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Cooling laws: chamber geometry to renewal

Contracts supplying geometric hypotheses of the energy renewal estimates
(He), including for the actual detuned equation. The hypotheses are
deliberately phrased on chambers and rays; in particular they impose no
PDE or gauge constraints on the profile.

* `TurnAPI`: passing through the chamber and the trapping test on the
  torus, and cold bounds. Applies also outside the renewal chamber.
* `CoolingAPI`: cold and renewal in the chamber of a warm profile;
  also scalar and local variants.

Time-periodic reference coefficients `w` are on the torus (represented on
its cover); `inflate` gives sky points over the chamber. `Rotates` asks
that the principal symbol be correct there, and `Realizes` asks that the
principal symbol and next order match the chamber wave coefficients. Use
`Rated` to input sharp segment bounds on transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open He Ultra WJ
open Micro hiding ray

local notation "Fields " I:arg => ℝ → WC 3 I
local notation "Coeffs " I:arg => Ground (LC I ℝ)

section

variable {I : Type}

def topPart (w : Fields I) (z : V 4) : Mat 4 4 := (w (z 0)).a (sp z)

def backdrop (w : Fields I) : Met := fun z => (topPart w z)⁻¹

/-- Agreement through transport order. The undifferentiated case on a
whole region leads to the jet version on its interior. -/
structure JetPair (w : Fields I) (l : Coeffs I) (z : V 4) : Prop where
  value : topPart w z = (l.uncurry z).a
  jet : fderiv ℝ (topPart w) z = fderiv ℝ (fun x => (l.uncurry x).a) z
  lower : (w (z 0)).b (sp z) = (l.uncurry z).toComplex.b

variable [Fintype I]

/-- Periodic regular torus coefficients. -/
structure Reel (P : ℝ) (w : Fields I) : Prop where
  region : WC.Region univ 200000 w
  period : Function.Periodic w P

structure Rotates (P : ℝ) (K : Set (V 3)) (g : Met) (w : Fields I)
    : Prop extends Reel P w where
  principal (z : V 4) : sp z ∈ K → topPart w z = symbol (g z)

structure Realizes (P : ℝ) (K : Set (V 3)) (l : Coeffs I) (w : Fields I)
    : Prop extends Reel P w where
  value (z : V 4) : sp z ∈ K → topPart w z = (l.uncurry z).a
  lower (z : V 4) : sp z ∈ K → (w (z 0)).b (sp z) = (l.uncurry z).toComplex.b

variable {P : ℝ} {w : Fields I} {g : Met} {K : Set (V 3)} {l : Coeffs I}

lemma Reel.regular (h : Reel P w) : He.Regular P w :=
  .of_region h.region (subset_univ _)

lemma Realizes.rotates [DecidableEq I] {v : ℝ}
    (h : Realizes P K l w) (hr : Rated P K g l v) :
    Rotates P K g w :=
  ⟨h.toReel, fun z hz => (h.value z hz).trans (hr.principal z hz)⟩

lemma Realizes.jet (h : Realizes P K l w) {z : V 4} (hz : sp z ∈ interior K) :
    JetPair w l z := by
  refine ⟨h.value z (interior_subset hz), ?_, h.lower z (interior_subset hz)⟩
  apply Filter.EventuallyEq.fderiv_eq
  exact mem_of_superset (continuous_sp.continuousAt (mem_interior_iff_mem_nhds.mp hz))
    (fun y hy => h.value y hy)

end

/-- Complete chamber-trapped ray in the ordinary spatial chart (no
wrapping torus), over `E` at seams. -/
structure Captive (P : ℝ) (g : Met) (K : Set (V 3)) (E : Set Sky) (z : Phase) : Prop where
  through (t : ℝ) : Through g (sp ⁻¹' interior K) 0 z t
  seam (n : ℤ) : sky (ray g 0 z (n * P)) ∈ E

/-- Torus trapped rays lift to chamber-trapped rays. -/
def Lifts {I : Type} (P : ℝ) (w : Fields I) (g : Met) (K : Set (V 3)) : Prop :=
  ∀ ⦃E : Set Sky⦄, E ⊆ inflate K → ∀ ⦃z⦄, Trapped P (ham w) E z →
    ∃ y, rad y.2 = 1 ∧ sky z = sky y ∧ Captive P g K E y ∧
      ∀ n : ℕ, sky ((hop P (ham w))^[n] z) = sky (ray g 0 y (n * P))

theorem Lifts.cold {I : Type} [Fintype I] [DecidableEq I]
    {P : ℝ} {w : Fields I} {g : Met} {K : Set (V 3)} (h : Lifts P w g K)
    {E : Set Sky} (hc : IsCompact E) (hs : E ⊆ inflate K)
    (none : ∀ z : Phase, rad z.2 = 1 → ¬ Captive P g K E z)
    (j α : ℝ) : Cold P w j E α := by
  refine ⟨hc, fun hz => ?_⟩
  obtain ⟨y, hy, -, he, -⟩ := h hs hz
  exact (none y hy he).elim

lemma Rotates.conformal {I : Type} [Fintype I] {w : Fields I}
    {P ν : ℝ} {K : Set (V 3)} {g : Met}
    (hw : Rotates P K g w) (hg : Zephyr P ν g K)
    (z : V 4) (hz : sp z ∈ K) :
    ∃ r : ℝ, 0 < r ∧ backdrop w z = r • g z := by
  unfold backdrop
  rw [hw.principal z hz]
  exact symbol_inv (hg.reg z hz).sliced

lemma Rotates.basin {I : Type} [Fintype I] {w : Fields I}
    {P ν : ℝ} {K : Set (V 3)} {g : Met}
    (hw : Rotates P K g w) (hg : Zephyr P ν g K) :
    Basin (backdrop w) K :=
  hg.basin.conformal (hw.conformal hg)

/-- Turn from chamber dynamics to the cosphere; basic cold estimate. -/
class TurnAPI : Prop where
  backdrop_lifts {I : Type} [Fintype I]
      {P : ℝ} {K : Set (V 3)} {w : Fields I} (hw : Reel P w)
      (hp : 0 < P) (hK : Basin (backdrop w) K) :
    Lifts P w (backdrop w) K
  lifts {I : Type} [Fintype I]
      {P ν : ℝ} {K : Set (V 3)} {w : Fields I} {g : Met}
      (hw : Rotates P K g w) (hg : Zephyr P ν g K) :
    Lifts P w g K
  ray_eq {I : Type} [Fintype I]
      {P ν : ℝ} {K : Set (V 3)} {w : Fields I} {g : Met}
      (hw : Rotates P K g w) (hg : Zephyr P ν g K)
      {s t : ℝ} {z : Phase} (hz : Through g (sp ⁻¹' K) s z t) :
    Micro.ray (ham w) s z t = ray g s z t
  stays {I : Type} [Fintype I]
      {P ν : ℝ} {K : Set (V 3)} {w : Fields I} {g : Met}
      (hw : Rotates P K g w) (hg : Zephyr P ν g K)
      {s t : ℝ} {z : Phase} (hn : z.2 ≠ 0) (hz : z.1 ∈ K)
      (ht : sky (Micro.ray (ham w) s z t) ∈ inflate K) :
    Through g (sp ⁻¹' K) s z t
  cold {I : Type} [Fintype I] [DecidableEq I]
      {P ν : ℝ} {K : Set (V 3)} {w : Fields I} {g : Met}
      (hg : Zephyr P ν g K)
      {l : Coeffs I} {v : ℝ} (hr : Rated P K g l v)
      (hw : Realizes P K l w)
      {j α : ℝ} (ha : v + ν * |j - 1/2| < α) :
    Cold P w j (inflate K) α
  loop_rate {I : Type} [Fintype I] [DecidableEq I]
      {P ν k : ℝ} {w : Fields I} {g : Met} {z : Phase}
      (hz : Loop P g z k) (hg : Zephyr P ν g disk)
      {l : Coeffs I} {v : ℝ} (hr : Rated P disk g l v)
      (hw : Reel P w)
      (hj : ∀ t : ℝ, JetPair w l (tx t (ray g 0 z t).1))
      {j α : ℝ} (ha : v - k * (j - 1/2) < α) :
    Rate P (ham w) (rate w j) α z
  eta_nonneg {I : Type} [Fintype I] {θ : Turf} {P : ℝ}
      {g : Met} {w : Fields I} {r : Rack} {d : Damp}
      (hb : r.Baffled θ P g d) (hw : Rotates P disk g w) :
    ∀ t ∈ Icc 0 P, ∀ z : Phase, z.2 ≠ 0 → 0 ≤ d.eta w t z

namespace Reel
export TurnAPI (backdrop_lifts)
end Reel
namespace Rotates
export TurnAPI (lifts ray_eq stays)
end Rotates
namespace Zephyr
export TurnAPI (cold)
end Zephyr
namespace Loop
export TurnAPI (loop_rate)
end Loop
namespace Rack.Baffled
export TurnAPI (eta_nonneg)

lemma law [TurnAPI] {I : Type} [Fintype I] {θ : Turf} {P : ℝ}
    {g : Met} {w : Fields I} {r : Rack} {d : Damp}
    (hb : r.Baffled θ P g d) (hw : Rotates P disk g w)
    {k : Hy ℝ} (hk : Ev (1 ≤ k)) : Law P w d k :=
  ⟨hb.good, Or.inr ⟨hk, hb.eta_nonneg hw⟩⟩

end Rack.Baffled

/-- Climate cooling and renewal. -/
class CoolingAPI [Climate] : Prop where
  /-- Trim the realization: in the cold criterion it is enough to have
  agreement of jets **only along the trapped rays** of the torus model. -/
  trim {I : Type} [Fintype I] [DecidableEq I] {θ : Turf} {P κ : ℝ} {src : Phase}
      {r : Rack} {g : Met} (hg : Warm θ P κ src g r)
      {l : Coeffs I} {v : ℝ} (hr : Rated P disk g l v)
      {w : Fields I} (hw : Reel P w) (hb : Basin (backdrop w) disk)
      {E : Set Sky} (hc : IsCompact E) (hs : E ⊆ inflate disk)
      (he : ∀ z, Captive P (backdrop w) disk E z →
        ∀ t, JetPair w l (tx t (ray (backdrop w) 0 z t).1))
      {j α : ℝ} (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α)
      (hgap : v < α ∨ ∀ z ∈ r.bridges g, sky z ∉ E) :
    Captured P (ham w) (rate w j) E α

  spiral {I : Type} [Fintype I] {θ : Turf} {P κ : ℝ} {src : Phase}
      {r : Rack} {g : Met} (hg : Warm θ P κ src g r)
      {e : Enclosure} (he : e.OK θ P κ src g r)
      {w : Fields I} (hw : Rotates P disk g w) :
    Spiral P (ham w) g r src e.sink

  renew {I : Type} [Fintype I] [DecidableEq I] {θ : Turf} {P κ : ℝ} {src : Phase}
      {r : Rack} {g : Met} {k : Hy ℝ} {g' : Hy Met}
      (h : Weather θ P κ src g r k g')
      {l : Coeffs I} {v : ℝ} (hr : Rated P disk g l v) (hv : v ≤ 1)
      {w : Fields I} (hw : Realizes P disk l w)
      {w' : Hy (Fields I)} (hw' : Ev (WC.Region univ 200000 w'))
      (he : Ev (∀ z ∈ r.keep, topPart w' z = symbol (g' z)))
      {j α : ℝ} (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α)
      {d : Damp} (hd : d.Good P)
      (hk : Ev (k = 0) ∨ Ev (1 ≤ k) ∧ r.Baffled θ P g d) :
    Law P w d k ∧ Renew P w j (inflate disk) α d k w'

  /-- The exact, stationary criterion with arbitrary generator. -/
  stationary {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
      {θ : Turf} {P κ : ℝ} {src : Phase} {r : Rack} {g : Met}
      (hg : Warm θ P κ src g r)
      {e : Enclosure} (he : e.OK θ P κ src g r)
      {w : Fields I} (hw : Rotates P disk g w)
      {f : ℝ → Phase → Matrix J J ℂ} {α : ℝ}
      (hi : Rate P (ham w) f α src)
      (hj : Rate P (ham w) f α e.sink)
      (hb : ∀ z ∈ r.bridges g, Rate P (ham w) f (3/2) z) :
    ∃ R c a, Channel P (ham w) f (inflate disk) R (r.bridges g) c α ∧
      Aligned P (ham w) (r.bridges g) c θ.Λ 0 (ham w) a

  /-- A local bridge estimate, requiring no wall error control. -/
  single {I : Type} [Fintype I] [DecidableEq I] {θ : Turf} {P κ : ℝ} {src : Phase}
      {r : Rack} {g : Met} (hg : Warm θ P κ src g r)
      {z : Phase} (hz : z ∈ r.bridges g)
      {l : Coeffs I} {v : ℝ} (hr : Rated P disk g l v) (hv : v ≤ 1)
      {w : Fields I} (hw : Reel P w)
      (hj : ∀ t : ℝ, JetPair w l (tx t (ray g 0 z t).1))
      {w' : Hy (Fields I)} (hw' : Ev (WC.Region univ 200000 w'))
      {U : Set (V 4)} (ho : IsOpen U)
      (hu : Through g U 0 z P)
      (he : ∀ x ∈ U, topPart w x = symbol (g x))
      (ht : TendsCOn 200000 uf (fun i => topPart (@w' i)) (topPart w) U)
      (j α : ℝ) (d : Damp) (k : Hy ℝ) :
    Renew P w j {sky z} α d k w'

namespace Weather
export CoolingAPI (renew)
end Weather

namespace Climate.Warm
export CoolingAPI (trim spiral stationary single)

variable [Climate] [ClimateAPI] [CoolingAPI] {I : Type} [Fintype I] [DecidableEq I]
    {θ : Turf} {P κ : ℝ} {src : Phase}
    {r : Rack} {g : Met} (hg : Warm θ P κ src g r)
    {l : Coeffs I} {v : ℝ}
    {w : Fields I}
    {j α : ℝ}
include hg

lemma captured
    (hr : Rated P disk g l v) (hw : Realizes P disk l w)
    {E : Set Sky} (hc : IsCompact E) (hs : E ⊆ inflate disk)
    (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α)
    (hgap : v < α ∨ ∀ z ∈ r.bridges g, sky z ∉ E) :
    Captured P (ham w) (rate w j) E α := by
  refine hg.trim hr hw.toReel ((hw.rotates hr).basin hg.zephyr) hc hs ?_ hj ha hgap
  exact fun z hz t => hw.jet ((hz.through t).mem t right_mem_uIcc)

variable [RenewalAPI]

lemma cold (hr : Rated P disk g l v) (hw : Realizes P disk l w)
    (hj : 1/2 ≤ j) (ha : v < α) :
    Cold P w j (inflate disk) α :=
  RenewalAPI.cold_of_captured hg.zephyr.one hw.toReel.regular
    (hg.captured hr hw (compact_inflate compact_disk) (Subset.refl _) hj
      ((sub_le_self v (mul_nonneg hg.laws.positive.le (sub_nonneg.mpr hj))).trans_lt ha)
      (.inl ha))

lemma gap (hr : Rated P disk g l v) (hw : Realizes P disk l w)
    {E : Set Sky} (hc : IsCompact E) (hs : E ⊆ inflate disk)
    (hgap : ∀ z ∈ r.bridges g, sky z ∉ E)
    (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α) :
    Cold P w j E α :=
  RenewalAPI.cold_of_captured hg.zephyr.one hw.toReel.regular
    (hg.captured hr hw hc hs hj ha (.inr hgap))

end Climate.Warm

theorem Basin.not_inflate {g : Met} {K : Set (V 3)} (h : Basin g K)
    {D : Set (V 3)} (hs : D ⊆ K) {z : Phase} (hz : z.1 ∈ K) (hne : z.1 ∉ D) :
    sky z ∉ inflate D := by
  rintro ⟨y, ⟨hy, -⟩, he⟩
  refine hne (fst_eq_of_sky_eq he ?_ ▸ hy)
  exact (dist_le_norm_add_norm _ _).trans_lt
    ((add_lt_add (h.norm_lt (hs hy)) (h.norm_lt hz)).trans_eq (add_halves _))

theorem Loop.start {g : Met} {P k : ℝ} {z : Phase} (hz : Loop P g z k) :
    z.1 ∈ disk := by
  apply interior_subset
  simpa using (hz.through 0).mem 0 left_mem_uIcc

namespace Climate.Warm
variable [Climate] [ClimateAPI] [EnclosureAPI]
    {θ : Turf} {P κ : ℝ} {src : Phase}
    {r : Rack} {g : Met} (hg : Warm θ P κ src g r)
include hg

lemma source : Loop P g src κ :=
  hg.enclosure.choose_spec.laws.source_loop

lemma bridge {z : Phase} (hz : z ∈ r.bridges g) : Loop P g z 0 :=
  hg.enclosure.choose_spec.laws.bridge_loop z hz

lemma sky_gap {D : Set (V 3)} (hs : D ⊆ disk)
    (hgap : ∀ z ∈ r.bridges g, z.1 ∉ D) :
    ∀ z ∈ r.bridges g, sky z ∉ inflate D :=
  fun z hz => hg.zephyr.basin.not_inflate hs (hg.bridge hz).start (hgap z hz)

lemma tip_cold [CoolingAPI] [RenewalAPI] {I : Type} [Fintype I] [DecidableEq I]
    {l : Coeffs I} {v : ℝ} (hr : Rated P disk g l v)
    {w : Fields I} (hw : Realizes P disk l w)
    {j α : ℝ} (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α) :
    Cold P w j (inflate {src.1}) α := by
  have hs := singleton_subset_iff.mpr hg.source.start
  exact hg.gap hr hw (compact_inflate isCompact_singleton) (inflate_mono hs)
    (hg.sky_gap hs fun z hz => (hg.enclosure.choose_spec.laws.disjoint z hz).1) hj ha

end Climate.Warm

/-! ## Reducing an inflation to a period box -/

lemma inflate_cut {K : Set (V 3)}
    (hp : ∀ x (k : Λ 3), x + grid k ∈ K ↔ x ∈ K) :
    inflate K = inflate (K ∩ {x | ‖x‖ ≤ 1/2}) := by
  refine Subset.antisymm (fun y hy => ?_) (inflate_mono inter_subset_left)
  have yl := inflate_subset_live hy
  rw [← sky_image_reps 0 zero_lt_one] at yl
  obtain ⟨z, hz, rfl⟩ := yl
  obtain ⟨hn,k,hk⟩ := sky_mem_inflate_iff.mp hy
  refine sky_mem_inflate hn ⟨(hp _ k).mp hk, ?_⟩
  simpa using hz.1

lemma compact_inflate_of_periodic {K : Set (V 3)} (hc : IsClosed K)
    (hp : ∀ x (k : Λ 3), x + grid k ∈ K ↔ x ∈ K) :
    IsCompact (inflate K) := by
  rw [inflate_cut hp]
  apply compact_inflate
  simpa only [Metric.closedBall, dist_zero_right] using (isCompact_closedBall 0 (1/2)).inter_left hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
