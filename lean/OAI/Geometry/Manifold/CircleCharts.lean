import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Manifold.MulticurveEndpoints
import OAI.Geometry.Manifold.RegularCurves

/-!
Polar coordinates give local charts for matching planar arcs near the unit circle.
-/

/-! Unit disk and polar coordinates. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

def disk : Set ℂ := {z | ‖z‖ ≤ 1}

def openUnitDisk : Set ℂ := {z | ‖z‖ < 1}

def unitCircle : Set ℂ := {z | ‖z‖ = 1}

lemma disk_eq : disk = Metric.closedBall 0 1 :=
 Set.ext fun _ => mem_closedBall_zero_iff.symm

lemma openUnitDisk_eq : openUnitDisk = Metric.ball 0 1 :=
 Set.ext fun _ => mem_ball_zero_iff.symm

lemma unitCircle_eq : unitCircle = Metric.sphere 0 1 :=
 Set.ext fun _ => mem_sphere_zero_iff_norm.symm

lemma isOpen_unitDisk : IsOpen openUnitDisk := openUnitDisk_eq ▸ Metric.isOpen_ball

lemma unitCircle_smoothJordanCurve : SmoothJordanCurve unitCircle :=
  unitCircle_eq ▸ unit_smoothJordanCurve

lemma unitCircle_disk : unitCircle ⊆ disk := fun _ h => le_of_eq h

lemma openUnitDisk_not {z} (h : z ∈ openUnitDisk) : z ∉ unitCircle := (ne_of_lt h)

lemma unitCircle_not {z} (h : z ∈ unitCircle) : z ∉ openUnitDisk := fun g => openUnitDisk_not g h

def polarPoint (x : Circle) (r : ℝ) : ℂ := r • (x : ℂ)

lemma polarPoint_norm (x) {r} (h : 0 ≤ r) : ‖polarPoint x r‖ = r := by
 simp [polarPoint, Real.norm_of_nonneg h]

lemma polarPoint_one (x) : polarPoint x 1 = (x : ℂ) := one_smul ..

open Classical in
def polarAngle (z : ℂ) : Circle :=
 if h : z ≠ 0 then ⟨‖z‖⁻¹ • z, by
   change _ ∈ Metric.sphere 0 1
   rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
     inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩ else 1

lemma polarPoint_polarAngle (z) : polarPoint (polarAngle z) ‖z‖ = z := by
 by_cases h : z ≠ 0
 · rw [polarAngle, dite_eq_left h]
   exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z
 · simp [not_ne_iff.mp h, polarPoint]

lemma polarAngle_polarPoint (x) {r} (h : 0 < r) : polarAngle (polarPoint x r) = x := by
 have k := polarPoint_polarAngle (polarPoint x r)
 rw [polarPoint_norm x h.le] at k
 exact Subtype.ext (smul_right_injective ℂ h.ne' k)

private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
 ⟨Complex.finrank_real_complex⟩

lemma smoothAt_val (x : Circle) :
    SmoothAt Surface.smoothCircle ComplexPlane (fun x : Circle => (x : ℂ)) x :=
 smoothAt_of_global (A := Surface.smoothCircle) (B := ComplexPlane) (f := fun x : Circle => (x : ℂ))
    (contMDiff_coe_sphere (E := ℂ) (n := 1)) x

lemma smoothAt_polarPoint (z) :
    SmoothAt (Surface.smoothCircle.prod R) ComplexPlane (uncurry polarPoint) z :=
 smoothAt_snd.smul (smoothAt_fst.postSmoothAt (smoothAt_val _))

lemma smoothAt_norm {z : ℂ} (hz : z ≠ 0) : SmoothAt ComplexPlane R (fun z : ℂ => ‖z‖) z :=
 (smoothAt_self_iff ..).mpr ((eventually_ne_nhds hz).mono fun _ h =>
    contDiffAt_id.norm ℝ h)

lemma smoothAt_polarAngle {z} (hz : z ≠ 0) :
    SmoothAt ComplexPlane Surface.smoothCircle polarAngle z := by
 let u : TopologicalSpace.Opens ComplexPlane.X :=
   ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
 have coe :
     (ComplexPlane.restrict u).atlas.SmoothMap ComplexPlane.atlas (fun x :
         u => (polarAngle x.val : ℂ)) := by
   intro x
   have norm := (localDiffeoAt_val u x).smoothAt.postSmoothAt (smoothAt_norm x.property)
   apply SmoothAt.atPoint
   refine ((norm.inv ((norm_ne_zero_iff (E := ℂ)).mpr x.property)).smul
      (localDiffeoAt_val u x).smoothAt).congr (Eventually.of_forall fun y => ?_)
   have hy : (y.val : ℂ) ≠ 0 := y.property
   change _ = (polarAngle y.val : ℂ)
   rw [polarAngle, dite_eq_left hy]
 have sm :
     (ComplexPlane.restrict u).atlas.SmoothMap Surface.smoothCircle.atlas (polarAngle ∘
         Subtype.val) :=
   ContMDiff.codRestrict_sphere (n := 1) (E := ℂ) coe (fun x => (polarAngle x.val).property)
 let k := localDiffeoAt_val u ⟨z, hz⟩
 apply (k.localDiffeoAt_inv.smoothAt.postSmoothAt (smoothAt_of_global (A := ComplexPlane.restrict u)
       (B := Surface.smoothCircle) sm _)).congr
 filter_upwards [k.right] with y hy using congrArg polarAngle hy

lemma polarPoint_ne (x) {r} (h : 0 < r) : polarPoint x r ≠ 0 :=
 norm_ne_zero_iff.mp (by rw [polarPoint_norm x h.le]; exact h.ne')

def polar : PartialDiffeo (Surface.smoothCircle.prod R) ComplexPlane where
 toFun := uncurry polarPoint
 invFun := fun z : ℂ => (polarAngle z, ‖z‖)
 source := (Prod.snd ⁻¹' Ioi 0 : Set (Circle × ℝ))
 target := ({0}ᶜ : Set ℂ)
 map_source' x h := polarPoint_ne x.1 h
 map_target' _ h := (norm_pos_iff (E := ℂ)).mpr h
 left_inv' x h := Prod.ext (polarAngle_polarPoint x.1 h) (polarPoint_norm x.1 (le_of_lt h))
 right_inv' z _ := polarPoint_polarAngle z
 open_source := (isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd
 open_target := isClosed_singleton.isOpen_compl
 contMDiffOn_toFun x _ := (smoothAt_polarPoint x).atPoint.contMDiffWithinAt
 contMDiffOn_invFun _ hz :=
    ((smoothAt_polarAngle hz).pair (smoothAt_norm hz)).atPoint.contMDiffWithinAt

lemma localDiffeoAt_polarPoint (x : Circle) {r : ℝ} (h : 0 < r) :
    Skein.FramedFamily.LocalDiffeoAt (Surface.smoothCircle.prod R) ComplexPlane (uncurry polarPoint)
      (x, r) :=
 @localDiffeoAt_partialDiffeo _ _ (Surface.smoothCircle.prod R) ComplexPlane (x, r) polar h

lemma near_unitCircle {P : ℂ → Prop} :
    (∀ᶠ z in 𝓝ˢ unitCircle, P z) ↔ ∀ᶠ r in 𝓝 1, ∀ x, P (polarPoint x r) := by
 constructor
 · intro h
   have c : Continuous (uncurry polarPoint) :=
      continuous_iff_continuousAt.mpr fun z => (smoothAt_polarPoint z).continuous
   have s : unitCircle ⊆ interior {z | P z} := subset_interior_iff_mem_nhdsSet.mpr h
   obtain ⟨_, v, _, vo, a, b, e⟩ := generalized_tube_lemma isCompact_univ
     (isCompact_singleton (x := (1 : ℝ))) (isOpen_interior.preimage c)
     (by rintro ⟨x, _⟩ ⟨_, rfl⟩; exact s (polarPoint_norm x zero_le_one))
   filter_upwards [vo.mem_nhds (b rfl)] with r hr x using
     interior_subset (e (a := (x, r)) ⟨a trivial, hr⟩)
 · intro h
   rw [eventually_nhdsSet_iff_forall]
   intro z hz
   have t : Tendsto (‖·‖) (𝓝 z) (𝓝 (1 : ℝ)) := by
     rw [← show ‖z‖ = 1 from hz]
     exact continuous_norm.continuousAt
   filter_upwards [t.eventually h] with y hy using polarPoint_polarAngle y ▸ hy _

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

/-- Closed disk. -/
abbrev closedDisk (r : ℝ) := Metric.closedBall (0 : ℂ) r
/-- Open disk. -/
abbrev openDisk (r : ℝ) := Metric.ball (0 : ℂ) r
/-- Boundary circle. -/
abbrev boundaryCircle (r : ℝ) := Metric.sphere (0 : ℂ) r

lemma mem_closedDisk {z} : z ∈ closedDisk r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff

lemma mem_openDisk {z} : z ∈ openDisk r ↔ ‖z‖ < r := mem_ball_zero_iff

lemma mem_boundaryCircle {z} : z ∈ boundaryCircle r ↔ ‖z‖ = r := mem_sphere_zero_iff_norm

lemma openDisk_closedDisk : openDisk r ⊆ closedDisk r := Metric.ball_subset_closedBall

lemma boundaryCircle_closedDisk : boundaryCircle r ⊆ closedDisk r := Metric.sphere_subset_closedBall

lemma boundaryCircle_not {z} (h : z ∈ boundaryCircle r) : z ∉ openDisk r :=
  mt mem_openDisk.mp (mem_boundaryCircle.mp h).ge.not_gt

lemma openDisk_boundedDomain (hr : 0 < r) : BoundedDomain (openDisk r) := by
 rw [openDisk, ← sphere_innerRegion 0 hr]
 exact (sphere_smoothJordanCurve 0 hr).boundedDomain

lemma polarPoint_boundaryCircle (x) (hr : 0 < r) : polarPoint x r ∈ boundaryCircle r :=
  mem_boundaryCircle.mpr (polarPoint_norm x hr.le)

lemma of_mem_boundaryCircle {z} (h : z ∈ boundaryCircle r) : ∃ x, polarPoint x r = z :=
 ⟨_, mem_boundaryCircle.mp h ▸ polarPoint_polarAngle z⟩

lemma near_boundaryCircle (hr : 0 < r) {P : ℂ → Prop} :
    (∀ᶠ z in 𝓝ˢ (boundaryCircle r), P z) ↔ ∀ᶠ t in 𝓝 r, ∀ x, P (polarPoint x t) := by
 constructor
 · intro h
   have c : Continuous (uncurry polarPoint) :=
      continuous_iff_continuousAt.mpr fun z => (smoothAt_polarPoint z).continuous
   have s : boundaryCircle r ⊆ interior {z | P z} := subset_interior_iff_mem_nhdsSet.mpr h
   obtain ⟨_, v, _, vo, a, b, e⟩ := generalized_tube_lemma isCompact_univ
     (isCompact_singleton (x := r)) (isOpen_interior.preimage c)
     (by
       rintro ⟨x, y⟩ ⟨-, hy⟩; change y = r at hy; rw [hy]; exact s (polarPoint_boundaryCircle x hr))
   filter_upwards [vo.mem_nhds (b rfl)] with t ht x using
     interior_subset (e (a := (x, t)) ⟨a trivial, ht⟩)
 · intro h
   rw [eventually_nhdsSet_iff_forall]
   intro z hz
   have t : Tendsto (‖·‖) (𝓝 z) (𝓝 r) := mem_boundaryCircle.mp hz ▸ continuous_norm.continuousAt
   filter_upwards [t.eventually h] with y hy using polarPoint_polarAngle y ▸ hy _

/-- Preserve the disk, with an angle formula on the collar. -/
structure RadialNearCircle (r : ℝ) (a : Topology.Schoenflies.PlaneDiffeomorph) (w : CircleLift) :
    Prop where
  pos : 0 < r
  collar : ∀ᶠ s in 𝓝 r, ∀ x, a (polarPoint x s) = polarPoint (w.act x) s

namespace RadialNearCircle
variable {a b : Topology.Schoenflies.PlaneDiffeomorph} {w v : CircleLift}

lemma val (h : RadialNearCircle r a w) (x) : a (polarPoint x r) = polarPoint (w.act x) r :=
 h.collar.self_of_nhds x

lemma trans (h : RadialNearCircle r a w) (k : RadialNearCircle r b v) :
    RadialNearCircle r (a.trans b) (w.trans v) := by
 refine ⟨h.pos, ?_⟩
 filter_upwards [h.collar, k.collar] with t hr kr x
 change b (a _) = _
 rw [hr, kr, CircleLift.act_trans]

lemma symm (h : RadialNearCircle r a w) : RadialNearCircle r a.symm w.symm := by
 refine ⟨h.pos, ?_⟩
 filter_upwards [h.collar] with t hr x
 apply (show Injective a from a.injective)
 rw [a.apply_symm_apply, hr, w.act_right]

lemma map_boundaryCircle (h : RadialNearCircle r a w) :
    MapsTo a (boundaryCircle r) (boundaryCircle r) := by
 intro z hz
 obtain ⟨x, rfl⟩ := of_mem_boundaryCircle hz
 rw [h.val]
 exact polarPoint_boundaryCircle _ h.pos

lemma image_boundaryCircle (h : RadialNearCircle r a w) :
    a '' boundaryCircle r = boundaryCircle r :=
 Subset.antisymm h.map_boundaryCircle.image_subset fun _ hz =>
   ⟨_, h.symm.map_boundaryCircle hz, a.apply_symm_apply _⟩

lemma image_closedDisk (h : RadialNearCircle r a w) : a '' closedDisk r = closedDisk r := by
 rw [show closedDisk r = closedRegion (boundaryCircle r) from (sphere_closedRegion 0 h.pos).symm,
     diffeo_closedRegion, h.image_boundaryCircle]

lemma image_openDisk (h : RadialNearCircle r a w) : a '' openDisk r = openDisk r := by
 rw [show openDisk r = innerRegion (boundaryCircle r) from (sphere_innerRegion 0 h.pos).symm,
     diffeo_innerRegion, h.image_boundaryCircle]

lemma closedDisk_iff (h : RadialNearCircle r a w) {z} : a z ∈ closedDisk r ↔ z ∈ closedDisk r := by
 nth_rw 1 [← h.image_closedDisk]
 exact (a.injective.mem_set_image)

lemma openDisk_iff (h : RadialNearCircle r a w) {z} : a z ∈ openDisk r ↔ z ∈ openDisk r := by
 nth_rw 1 [← h.image_openDisk]
 exact a.injective.mem_set_image

end RadialNearCircle

structure RadialIsotopy (ρ : ℝ) (p : CompactIsotopy ComplexPlane) (w : ℝ → CircleLift) :
    Prop extends SmoothIsotopy w where
 pos : 0 < ρ
 collar : ∀ᶠ r in 𝓝 ρ, ∀ t x, p.f t (polarPoint x r) = polarPoint ((w t).act x) r

variable {ρ : ℝ} {w v : ℝ → CircleLift} {p q : CompactIsotopy ComplexPlane}

lemma RadialIsotopy.radialNearCircle (h : RadialIsotopy ρ p w) (t) :
    RadialNearCircle ρ (p.f t) (w t) :=
 ⟨h.pos, h.collar.mono fun _ k => k t⟩

lemma RadialIsotopy.trans (h : RadialIsotopy ρ p w) (k : RadialIsotopy ρ q v) :
    RadialIsotopy ρ (p.trans q) (fun t => (w t).trans (v t)) := by
 refine ⟨⟨fun t => (h.smoothFamilyAt t).trans (k.smoothFamilyAt t), by rw [h.start, k.start]; rfl⟩, h.pos, ?_⟩
 filter_upwards [h.collar, k.collar] with r hr kr t x
 change q.f t (p.f t _) = _
 rw [hr, kr, CircleLift.act_trans]

lemma RadialIsotopy.symm (h : RadialIsotopy ρ p w) :
    RadialIsotopy ρ p.symm (fun t => (w t).symm) := by
 refine ⟨⟨fun t => (h.smoothFamilyAt t).symm, ?_⟩, h.pos, ?_⟩
 · rw [h.start]; ext x; exact CircleLift.refl.left x
 filter_upwards [h.collar] with r hr t x
 apply (show Injective (p.f t) from (p.f t).injective)
 change p.f t ((p.f t).symm _) = _
 rw [(p.f t).apply_symm_apply, hr, CircleLift.act_right]

lemma RadialIsotopy.of_within (hr : 0 < ρ) (h : p.Within (openDisk ρ)) :
    RadialIsotopy ρ p (fun _ => .refl) := by
 refine ⟨⟨fun _ => .const _, rfl⟩, hr, ?_⟩
 have e : (𝓝ˢ (boundaryCircle ρ)) ≤ 𝓝ˢ (openDisk ρ)ᶜ :=
   nhdsSet_mono (fun _ x => boundaryCircle_not x)
 filter_upwards [(near_boundaryCircle hr).mp (h.near.filter_mono e)] with r hr t x
 rw [CircleLift.act_refl]
 exact hr x t

theorem SmoothIsotopy.radialIsotopy (hr : 0 < ρ) (h : SmoothIsotopy w)
    {u} (m : u ∈ 𝓝ˢ (boundaryCircle ρ)) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within u ∧ RadialIsotopy ρ p w := by
 let i : ℝ × Circle → ℂ := fun z => polarPoint z.2 z.1
 let D := Ioi (0 : ℝ) ×ˢ (univ : Set Circle)
 have loc :
     ∀ z ∈ D, Skein.FramedFamily.LocalDiffeoAt (R.prod Surface.smoothCircle) ComplexPlane i z := by
   intro z hz
   let t : Diffeo (R.prod Surface.smoothCircle) (Surface.smoothCircle.prod R) :=
     Diffeomorph.prodComm R.atlas.I Surface.smoothCircle.atlas.I R.X Surface.smoothCircle.X ∞
   exact LocalDiffeoAt.comp (f := t) (C := ComplexPlane) (g := uncurry polarPoint)
     (localDiffeoAt_polarPoint z.2 hz.1) (localDiffeoAt_diffeo t z)
 have inj : InjOn i D :=
    polar.toPartialEquiv.injOn.comp (Prod.swap_injective.injOn)
       (fun _ hz => hz.1)
 let s := {r | 0 < r ∧ ∀ x, polarPoint x r ∈ u}
 obtain ⟨p, k, e⟩ := h.liftFamily
   (show s ∈ 𝓝 ρ from (eventually_gt_nhds hr).and
     ((near_boundaryCircle hr).mp (eventually_mem_set.mpr m))) isCompact_univ
   (fun _ _ hy => (hy trivial).elim)
 have o : IsOpen D := isOpen_Ioi.prod isOpen_univ
 obtain ⟨q, g, l⟩ := k.through (B := ComplexPlane) o
     (fun _ hz => ⟨hz.1.1, trivial⟩) loc inj
 refine ⟨q, g.mono ?_, ⟨h, hr, ?_⟩⟩
 · rintro _ ⟨z, hz, rfl⟩
   exact hz.1.2 _
 filter_upwards [eventually_gt_nhds hr, e] with r hr er t x
 exact (l t (r, x) ⟨hr, trivial⟩).trans (congrArg i (er t x))

end

end OAI.Geometry.Manifold.PlanarIsotopy

/-! Chords and returns on round disks. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

/-- Collection of curves in radius r disk with boundary at sphere and literally radial on some
collar. Includes loops and empty. -/
structure RadialCurve (r : ℝ) (s : Set ℂ) :
    Prop extends ProperCurve ComplexPlane ((Metric.ball (0 : ℂ) r) : Set ℂ) s where
  pos : 0 < r
  sub : s ⊆ Metric.closedBall 0 r
  radial : ∀ᶠ t in 𝓝[≤] r, ∀ x, polarPoint x t ∈ s ↔ polarPoint x r ∈ s

structure DiskArc (r : ℝ) (s : Set ℂ) : Prop extends RadialCurve r s where
  connected : IsConnected s
  tipped : (s \ Metric.ball 0 r).Nonempty

/-- A chord separating x,y in disk interior. -/
structure DiskArc.Separates (r : ℝ) (s : Set ℂ) (x y : ℂ) : Prop extends DiskArc r s where
  first : x ∈ Metric.ball 0 r \ s
  second : y ∈ Metric.ball 0 r \ s
  notMem_component : y ∉ connectedComponentIn (Metric.ball 0 r \ s) x

/-- Essential return in disk punctured at ±1. -/
abbrev SeparatesPoles (r : ℝ) (s : Set ℂ) := DiskArc.Separates r s 1 (-1)

structure ComponentsSeparatePoles (r : ℝ) (s : Set ℂ) : Prop extends RadialCurve r s where
  separatesPoles_arc : ∀ c ∈ connectedComponentIn s '' s, SeparatesPoles r c

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

variable {s t : Set ℂ}

namespace RadialCurve
variable (h : RadialCurve r s)
include h

lemma ends_boundaryCircle {z} (m : z ∈ s \ openDisk r) : z ∈ boundaryCircle r :=
 mem_boundaryCircle.mpr ((mem_closedDisk.mp (h.sub m.1)).eq_or_lt.resolve_right
     (mt mem_openDisk.mpr m.2))

lemma tips_eq : endpoints ComplexPlane s = s ∩ boundaryCircle r :=
 h.ends.trans (Subset.antisymm (fun _ m => ⟨m.1, h.ends_boundaryCircle m⟩)
    (fun _ m => ⟨m.1, boundaryCircle_not m.2⟩))

lemma radial_full : ∀ᶠ t in 𝓝 r, ∀ x, polarPoint x t ∈ s ↔ t ≤ r ∧ polarPoint x r ∈ s := by
 filter_upwards [eventually_nhdsWithin_iff.mp h.radial, eventually_gt_nhds h.pos] with t ht pt x
 refine ⟨fun m => ?_, fun k => (ht k.1 _).mpr k.2⟩
 have l : t ≤ r := by simpa only [polarPoint_norm _ pt.le] using mem_closedDisk.mp (h.sub m)
 exact ⟨l, (ht l _).mp m⟩

lemma component {z} (m : z ∈ s) : RadialCurve r (connectedComponentIn s z) := by
 refine ⟨h.toProperCurve.component m, h.pos, (connectedComponentIn_subset _ _).trans h.sub, ?_⟩
 obtain ⟨l, ll, d⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp h.radial
 refine eventually_of_mem (Ioc_mem_nhdsLE ll) ?_
 intro t ht x
 have ct : Continuous (polarPoint x) := continuous_id.smul continuous_const
 have step {a b} (ha : a ∈ Ioc l r) (hb : b ∈ Ioc l r)
     (m : polarPoint x a ∈ connectedComponentIn s z) : polarPoint x b ∈ connectedComponentIn s z := by
   have y := (d ha x).mp (connectedComponentIn_subset s z m)
   rw [connectedComponentIn_eq m]
   apply (isPreconnected_Ioc.image _ ct.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
   rintro _ ⟨c, hc, rfl⟩
   exact (d hc x).mpr y
 exact ⟨step ht ⟨ll, le_rfl⟩, step ⟨ll, le_rfl⟩ ht⟩

lemma image {a w} (g : RadialNearCircle r a w) : RadialCurve r (a '' s) := by
 refine ⟨h.toProperCurve.image (fun x _ => (localDiffeoAt_diffeo (A := ComplexPlane)
         (B := ComplexPlane) a x).immersionAt) a.injective.injOn
   (fun _ _ => g.openDisk_iff), h.pos, (image_mono h.sub).trans g.image_closedDisk.subset, ?_⟩

 filter_upwards [h.radial, g.collar.filter_mono nhdsWithin_le_nhds] with t ht e x
 obtain ⟨y, rfl⟩ := w.act_surj x
 rw [← e, ← g.val, (show Injective a from a.injective).mem_set_image,
     (show Injective a from a.injective).mem_set_image]
 exact ht _

lemma germ (g : RadialCurve r t) (eq : s \ openDisk r = t \ openDisk r) :
    s =ᶠ[𝓝ˢ (openDisk r)ᶜ] t := by
 have l : ∀ᶠ z in 𝓝ˢ (boundaryCircle r), z ∈ s ↔ z ∈ t := by
   apply (near_boundaryCircle h.pos).mpr
   filter_upwards [h.radial_full, g.radial_full] with q a b x
   rw [a, b, and_congr_right_iff]
   intro _
   have n := boundaryCircle_not (polarPoint_boundaryCircle x h.pos)
   simpa [n] using Set.ext_iff.mp eq (polarPoint x r)
 apply eventually_nhdsSet_iff_forall.mpr
 intro z hz
 by_cases i : z ∈ closedDisk r
 · have m : z ∈ boundaryCircle r :=
     mem_boundaryCircle.mpr ((mem_closedDisk.mp i).eq_or_lt.resolve_right (mt mem_openDisk.mpr hz))
   exact (eventually_nhdsSet_iff_forall.mp l _ m).mono fun _ e => propext e
 exact eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds i)
   (fun _ n => propext (iff_of_false (fun m => n (h.sub m)) (fun m => n (g.sub m))))

end RadialCurve

namespace DiskArc
variable (h : DiskArc r s)
include h

lemma properArc : ∃ f, ProperArc ComplexPlane (openDisk r) f ∧ f '' seg = s := by
 obtain ⟨_, m⟩ := h.tipped
 obtain ⟨f, c, -, e⟩ := h.toProperCurve.properArc_of_conn h.connected m
 exact ⟨_, c, e⟩

lemma ends_angles : ∃ x y, x ≠ y ∧ s \ openDisk r = {polarPoint x r, polarPoint y r} := by
 obtain ⟨f, c, rfl⟩ := h.properArc
 obtain ⟨x, ex⟩ :=
   of_mem_boundaryCircle (h.ends_boundaryCircle ⟨mem_image_of_mem _ seg_zero, c.left⟩)
 obtain ⟨y, ey⟩ :=
   of_mem_boundaryCircle (h.ends_boundaryCircle ⟨mem_image_of_mem _ seg_one, c.right⟩)
 refine ⟨x, y, ?_, by rw [ex, ey, c.ends_eq]⟩
 rintro rfl
 exact c.distinct (ex.symm.trans ey)

lemma image {a w} (g : RadialNearCircle r a w) : DiskArc r (a '' s) :=
 let ⟨_, m, n⟩ := h.tipped
 ⟨h.toRadialCurve.image g, h.connected.image _ a.continuous.continuousOn,
   ⟨_, mem_image_of_mem _ m, mt g.openDisk_iff.mp n⟩⟩

end DiskArc

lemma DiskArc.Separates.symm {x y} (h : DiskArc.Separates r s x y) : DiskArc.Separates r s y x := by
 refine ⟨h.toDiskArc,h.second,h.first,fun m => h.notMem_component ?_⟩
 rw [← connectedComponentIn_eq m]; exact mem_connectedComponentIn h.second

lemma DiskArc.Separates.image {x y} (h : DiskArc.Separates r s x y)
    {a w} (g : RadialNearCircle r a w) : DiskArc.Separates r (a '' s) (a x) (a y) := by
 have i : Injective a := a.injective
 refine ⟨h.toDiskArc.image g, ⟨g.openDisk_iff.mpr h.first.1,mt i.mem_set_image.mp h.first.2⟩,
    ⟨g.openDisk_iff.mpr h.second.1, mt i.mem_set_image.mp h.second.2⟩, fun m => h.notMem_component ?_⟩
 apply i.mem_set_image.mp
 have e : a '' connectedComponentIn (openDisk r \ s) x =
     connectedComponentIn (a '' (openDisk r \ s)) (a x) :=
   a.toHomeomorph.image_connectedComponentIn h.first
 rw [image_sdiff i, g.image_openDisk] at e
 exact e.symm.subset m

lemma ComponentsSeparatePoles.meetsBoundary (h : ComponentsSeparatePoles r s) :
    MeetsBoundary (openDisk r) s :=
 fun _ m => (h.separatesPoles_arc _ (mem_image_of_mem _ m)).tipped

lemma ProperCurve.ncard_ends {n} {M : OpenManifold n} [T2Space M.X] {u s : Set M.X}
    (h : ProperCurve M u s) (g : MeetsBoundary u s) :
    (s \ u).ncard = 2 * (connectedComponentIn s '' s).ncard := by
 have count (t : Set (Set M.X)) (fin : t.Finite) (sub : t ⊆ connectedComponentIn s '' s) :
     (⋃ c ∈ t, c \ u).Finite ∧
     (⋃ c ∈ t, c \ u).ncard = 2 * t.ncard := by
   induction t, fin using Set.Finite.induction_on with
   | empty => simp
   | @insert a t ha fin ih =>
     obtain ⟨ft, eq⟩ := ih ((subset_insert ..).trans sub)
     have m := sub (mem_insert ..)
     have d : Disjoint (a \ u) (⋃ c ∈ t, c \ u) := by
       apply disjoint_left.mpr
       intro x mx y
       obtain ⟨c, hc, xc⟩ := mem_iUnion₂.mp y
       obtain ⟨_, _, rfl⟩ := sub (mem_insert_of_mem a hc)
       obtain ⟨_, _, rfl⟩ := m
       rw [connectedComponentIn_eq xc.1, ← connectedComponentIn_eq mx.1] at hc
       exact ha hc
     obtain ⟨f, r, rfl⟩ := h.meetsBoundary_piece g m
     have fa : (f '' seg \ u).Finite := r.ends_eq.symm ▸ (finite_singleton _).insert _
     rw [biUnion_insert, ncard_insert_of_notMem ha fin, ncard_union_eq d fa ft]
     refine ⟨fa.union ft, ?_⟩
     rw [eq, r.ends_eq, ncard_pair r.distinct]; omega

 have eq : (⋃ c ∈ connectedComponentIn s '' s, c \ u) = s \ u := by
   ext x
   rw [mem_iUnion₂]
   constructor
   · rintro ⟨_, ⟨_, _, rfl⟩, m, n⟩
     exact ⟨connectedComponentIn_subset _ _ m, n⟩
   · exact fun y => ⟨_, mem_image_of_mem _ y.1, mem_connectedComponentIn y.1, y.2⟩
 exact eq ▸ (count _ h.finite Subset.rfl).2

lemma ComponentsSeparatePoles.ncard (h : ComponentsSeparatePoles r s) :
    (s ∩ boundaryCircle r).ncard = 2 * (connectedComponentIn s '' s).ncard := by
 rw [← h.tips_eq, h.ends]
 exact h.ncard_ends h.meetsBoundary

lemma ComponentsSeparatePoles.of_sub (h : ComponentsSeparatePoles r s) (g : RadialCurve r t)
    (l : t ⊆ s) :
    ComponentsSeparatePoles r t := by
 refine ⟨g, ?_⟩
 rintro _ ⟨x, m, rfl⟩
 have e := h.eq_component ((g.component m).toProperCurve) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn m) ((connectedComponentIn_subset ..).trans l)
 rw [e]
 exact h.separatesPoles_arc _ (mem_image_of_mem _ (l m))

lemma RadialCurve.iUnion (hr : 0 < r) {ι : Type} [Finite ι] {f : ι → Set ℂ}
    (g : ∀ i, RadialCurve r (f i)) (sep : Pairwise (Function.onFun Disjoint f)) :
    RadialCurve r (⋃ i, f i) := by
 refine ⟨ProperCurve.iUnion (fun i => (g i).toProperCurve) sep, hr,
   iUnion_subset (fun i => (g i).sub), ?_⟩
 filter_upwards [eventually_all.mpr (fun i => (g i).radial)] with t e x
 simp only [mem_iUnion, e]

lemma RadialCurve.sUnion (h : RadialCurve r s) {T : Set (Set ℂ)}
    (l : T ⊆ connectedComponentIn s '' s) :
    RadialCurve r (⋃₀ T) := by
 have : Finite T := (h.finite.subset l).to_subtype
 rw [sUnion_eq_iUnion]
 apply iUnion h.pos

 · rintro ⟨_, m⟩; obtain ⟨_, x, rfl⟩ := l m; exact h.component x
 · rintro ⟨_, m⟩ ⟨_, n⟩ ne
   obtain ⟨_, _, rfl⟩ := l m
   obtain ⟨_, _, rfl⟩ := l n
   exact disjoint_left.mpr fun _ i j =>
     ne (Subtype.ext ((connectedComponentIn_eq i).trans (connectedComponentIn_eq j).symm))

lemma ComponentsSeparatePoles.sUnion (h : ComponentsSeparatePoles r s) {T : Set (Set ℂ)}
    (l : T ⊆ connectedComponentIn s '' s) :
    ComponentsSeparatePoles r (⋃₀ T) := by
 apply h.of_sub (h.toRadialCurve.sUnion l)
 rintro _ ⟨_, m, x⟩
 obtain ⟨_, _, rfl⟩ := l m
 exact connectedComponentIn_subset _ _ x

lemma ComponentsSeparatePoles.sdiff (h : ComponentsSeparatePoles r s) {c}
    (m : c ∈ connectedComponentIn s '' s) :
    ComponentsSeparatePoles r (s \ c) := by
 obtain ⟨y, _, rfl⟩ := m
 have e : ⋃₀ (connectedComponentIn s '' (s \ connectedComponentIn s y)) =
     s \ connectedComponentIn s y := by
   refine Subset.antisymm ?_ (fun _ m => ⟨_, mem_image_of_mem _ m, mem_connectedComponentIn m.1⟩)
   rintro x ⟨_, ⟨z, ⟨m, n⟩, rfl⟩, p⟩
   refine ⟨connectedComponentIn_subset _ _ p, fun q => n ?_⟩
   rw [connectedComponentIn_eq q, ← connectedComponentIn_eq p]
   exact mem_connectedComponentIn m
 rw [← e]
 exact h.sUnion (image_mono sdiff_subset)

end

end OAI.Geometry.Manifold.PlanarIsotopy
