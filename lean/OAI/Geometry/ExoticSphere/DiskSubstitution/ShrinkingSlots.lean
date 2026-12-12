import OAI.Geometry.ExoticSphere.DiskSubstitution.LayoutIsotopy
import OAI.Geometry.ExoticSphere.DiskSubstitution.SubstitutionCriterion

/-!
Shrinking slots to small rectangles reduces substitution to separated layouts.
-/

/-! ## Tiny rectangles with exits -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

/-- Smooth interpolation between unit and slot scale. -/
structure ScaleInterpolation (u v : CylinderReparam.Interval) where
  profile : ℝ → CylinderReparam.Interval
  center_smooth (s) : SmoothAt R R (fun t => (profile t).c) s
  radius_smooth (s) : SmoothAt R R (fun t => (profile t).r) s
  outer : profile =ᶠ[𝓝ˢ (Ioo (-1) 1)ᶜ] fun _ => 1
  inner : profile =ᶠ[𝓝ˢ u.closedBall] fun _ => v

namespace ScaleInterpolation

variable {u v : CylinderReparam.Interval}

lemma exists_scaleInterpolation (h : Small u) : Nonempty (ScaleInterpolation u v) := by
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  have d : Disjoint (Ioo (-1) 1)ᶜ (Icc u.lo u.hi) :=
    disjoint_left.mpr fun _ n s => n ⟨h.1.trans_le s.1, s.2.trans_lt h.2⟩
  have d₁ : IsClosed (Ioo (-1 : ℝ) 1)ᶜ := isOpen_Ioo.isClosed_compl
  have d₂ : IsClosed (Icc u.lo u.hi) := isClosed_Icc
  obtain ⟨f, a, b, m, n⟩ := bump R d₁ d₂ d
  let g := fun t => Interval.slide 1 v (f t)
  have w : Cylinder.HeightFamily R univ g :=
    Interval.slide_family (.const _) (.const _) (fun _ _ => (a _).smoothGermWithin) (fun _ _ => b _)
  exact ⟨⟨g, fun s => (w s trivial).c.smoothAt univ_mem,
    fun s => (w s trivial).r.smoothAt univ_mem,
    m.mono fun _ e => (congrArg (Interval.slide 1 v) e).trans (Interval.slide_zero ..),
    by rw [u.closedBall_real]; exact n.mono fun _ e => (congrArg (Interval.slide 1 v) e).trans (Interval.slide_one ..)⟩⟩

variable (m : ScaleInterpolation u v) {x : Solid}

def put (x : Solid) : Solid :=
  rescaleTransverse (m.profile (u.f (axisCoord x))).toHomothety (rescaleMap u.toHomothety x)

def get (x : Solid) : Solid :=
  rescaleMap u.toHomothety⁻¹ (rescaleTransverse (m.profile (axisCoord x)).toHomothety⁻¹ x)

lemma axle_put (x) : axisCoord (m.put x) = u.f (axisCoord x) := rfl

lemma axle_get (x) : axisCoord (m.get x) = u.toHomothety⁻¹.f (axisCoord x) := rfl

lemma put_get (x) : m.put (m.get x) = x := by
  rw [put, axle_get, Homothety.f_inv, get, rescaleMap_inv, rescaleTransverse_inv]

lemma get_put (x) : m.get (m.put x) = x := by
  rw [get, axle_put, put, inv_rescaleTransverse, inv_rescaleMap]

lemma smooth_put (x) : SmoothAt ambientSpace ambientSpace m.put x :=
  let l := (pos_rescaleMap u.toHomothety).pointwise x
  let p := LocalDiffeoAt.smoothAt l.regular
  let a := p.fst.fst
  let c := (m.center_smooth _).comp a
  let r := (m.radius_smooth _).comp a
  (a.pair (c.add (r.mul p.fst.snd))).pair (r.mul p.snd)

lemma smooth_get (x) : SmoothAt ambientSpace ambientSpace m.get x := by
  let a := smoothAt_axisCoord x
  let c := (m.center_smooth _).comp a
  let r := ((m.radius_smooth _).comp a).inv (m.profile (axisCoord x)).pos.ne'
  refine (LocalDiffeoAt.smoothAt ((pos_rescaleMap _).regular _)).comp ?_
  exact (a.pair ((r.mul c.neg).add (r.mul smoothAt_fst.snd))).pair (r.mul smoothAt_snd)

lemma here_get (x) : LocalDiffeoAt ambientSpace ambientSpace m.get x := by
  have e := (m.smooth_put _).d_comp (m.smooth_get x)
  rw [show m.put ∘ m.get = id from funext m.put_get, d_id] at e
  have i : LeftInverse (derivAt ambientSpace ambientSpace m.put (m.get x))
      (derivAt ambientSpace ambientSpace m.get x) := fun t => DFunLike.congr_fun e.symm t
  exact (m.smooth_get x).localDiffeoAt_inj i.injective rfl

lemma here_put (x) : LocalDiffeoAt ambientSpace ambientSpace m.put x := by
  simpa only [get_put] using (m.here_get (m.put x)).of_left (g := m.put)
    (Eventually.of_forall m.put_get)

lemma put_rect (x) :
    m.put x = (rect u (m.profile (u.f (axisCoord x)))).f x := rfl

lemma germ (b : x ∈ barrel) : m.put =ᶠ[𝓝 x] (rect u v).f := by
  have a : u.f (axisCoord x) ∈ u.closedBall := (u.closedBall_f _).mpr b.1
  have e := m.inner.filter_mono (nhds_le_nhdsSet a)
  have t := continuous_axisCoord.continuousAt.comp (m.here_put x).continuous
  filter_upwards [t.eventually e] with y (h : m.profile (u.f (axisCoord y)) = v)
  rw [m.put_rect, h]

lemma put_yz (d : ‖normalCoords x‖ < 1) : ‖normalCoords (m.put x)‖ < 1 :=
  (diskOfInterval _).fits_openBall ((stripEmbedding_core ..).mpr d)

lemma slot_iff {y} : y ∈ (rect u v).slot ↔ m.get y ∈ bore := by
  constructor
  · rintro ⟨x, b, rfl⟩
    rwa [← (m.germ (bore_subset b)).eq_of_nhds, m.get_put]
  · exact fun b => ⟨_, b, (m.germ (bore_subset b)).eq_of_nhds.symm.trans (m.put_get _)⟩

lemma outside {x} (b : axisCoord x ∉ Ioo (-1) 1) :
    m.get =ᶠ[𝓝 x] rescaleMap u.toHomothety⁻¹ := by
  filter_upwards [continuous_axisCoord.continuousAt.eventually
    (m.outer.filter_mono (nhds_le_nhdsSet b))] with y (e : m.profile (axisCoord y) = 1)
  rw [get, e, show ((1 : CylinderReparam.Interval).toHomothety) = 1 from rfl, inv_one,
      rescaleTransverse_one]

lemma upward_eq {f h : Solid → Solid} (a : SmoothAt ambientSpace ambientSpace f x)
    (b : SmoothAt ambientSpace ambientSpace h x)
    (e : ∀ t, f (x.1, t) = h (x.1, t)) :
    derivAt ambientSpace ambientSpace f x vertical = derivAt ambientSpace ambientSpace h x
      vertical := by
  have d := (smoothAt_const (A := R) (B := floorPlane) (x := x.2) x.1)
  have c := d.pair (smoothAt_id (A := R))
  apply DFunLike.congr_fun
    (show (derivAt ambientSpace ambientSpace f x).comp (.prod 0 (.id ℝ ℝ)) =
      (derivAt ambientSpace ambientSpace h x).comp (.prod 0 (.id ℝ ℝ)) from ?_) (1 : ℝ)
  have e' : f ∘ (fun t => (x.1, id t)) = h ∘ (fun t => (x.1, id t)) := funext e
  have p := (a.d_comp c).symm.trans ((congrArg (fun k => derivAt R ambientSpace k x.2) e').trans
    (b.d_comp c))
  rwa [d.d_pair smoothAt_id, d_const, d_id] at p

lemma rect_upward (u v : CylinderReparam.Interval) (x) :
    derivAt ambientSpace ambientSpace (rect u v).f x vertical = v.r • vertical := by
  have p :=
    DFunLike.congr_fun ((rescaleTransverse_smooth v.toHomothety _).d_comp
        (smoothAt_rescaleMap u.toHomothety x)) vertical
  erw [ContinuousLinearMap.comp_apply, rescaleMap_vertical, rescaleTransverse_upward] at p
  exact p

lemma rect_clear (u v : CylinderReparam.Interval) : (rect u v).Planar :=
  fun _ _ e => ⟨mul_eq_zero.mpr (.inr e), _, v.pos, rect_upward ..⟩

lemma put_upward (x) :
    derivAt ambientSpace ambientSpace m.put x vertical = (m.profile (u.f (axisCoord x))).r •
      vertical := by
  rw [← rect_upward u _ x]
  exact upward_eq (m.smooth_put x) ((rescaleTransverse_smooth _ _).comp (smoothAt_rescaleMap _ x))
    (fun _ => rfl)

def frame (p : Ends) : BarrelFrame :=
  pullFrame ambientSpace m.get p.piecewiseFrame (B := ambientSpace)

variable (p : Ends)

lemma read :
    pullFrame ambientSpace m.put (m.frame p) (B := ambientSpace) = p.piecewiseFrame := by
  funext y
  refine ((m.smooth_put y).pullFrame_comp (m.smooth_get _) p.piecewiseFrame).trans ?_
  rw [show m.get ∘ m.put = id from funext m.get_put, pullFrame_id]

lemma back_line (k : Disk.Barrel.Boundary) (a : axisCoord x ∉ Ioo (-1) 1)
    (e : p.piecewiseFrame =ᶠ[𝓝 (m.get x)] k.line) :
    m.frame p =ᶠ[𝓝 x] k.line := by
  have t := ((m.here_get x).cancel_near.mpr e).trans (pullFrame_congr _ (m.outside a))
  rwa [rescaleMap_line] at t

lemma hem : BoundaryGerm p (m.frame p) := by
  refine mem_nhdsSet_iff_forall.mpr fun x b => ?_
  by_cases l : axisCoord x ≤ -1
  · have n : axisCoord x ∉ Ioo (-1) 1 := fun e => e.1.not_ge l
    have a : axisCoord (m.get x) ≤ -1 := (u.low _).mpr (l.trans u.neg_one_le_lo)
    exact (m.back_line p _ n (p.lining_left (a.trans_lt (by norm_num)))).trans
      (p.lining_left (l.trans_lt (by norm_num))).symm
  by_cases r : 1 ≤ axisCoord x
  · have n : axisCoord x ∉ Ioo (-1) 1 := fun e => e.2.not_ge r
    have a : 1 ≤ axisCoord (m.get x) := (u.high _).mpr (u.hi_le_one.trans r)
    exact (m.back_line p _ n (p.lining_right (zero_lt_one.trans_le a))).trans
      (p.lining_right (zero_lt_one.trans_le r)).symm
  have n : ¬ ‖normalCoords x‖ < 1 :=
    fun h => b.2 ⟨abs_lt.mpr ⟨not_le.mp l, not_le.mp r⟩, h⟩
  have a : 1 ≤ ‖normalCoords (m.get x)‖ :=
    le_of_not_gt fun h => n (by rw [← m.put_get x]; exact m.put_yz h)
  exact ((m.here_get x).cancel_near.mpr (p.lining_zero a)).trans
    (p.lining_zero (le_of_not_gt n)).symm

abbrev slots (u v : CylinderReparam.Interval) (_ : Unit) := rect u v

lemma outside_slot : x ∈ exterior (slots u v) ↔ m.get x ∉ bore := by
  rw [exterior_iff, ← m.slot_iff]
  exact ⟨fun a => a (), fun a _ => a⟩

lemma partialDiagram :
    PartialDiagram (fun _ => p) p (slots u v) (m.frame p) where
  hem := m.hem p
  regularFrame x k := (m.here_get x).pull (p.lining_regular (m.outside_slot.mp k.2))
  maps _ := rect_maps ..
  inside _ := rect_inside ..
  disjoint _ _ n := (n (Subsingleton.elim ..)).elim
  hems _ := mem_nhdsSet_iff_forall.mpr fun _ b => by
    have t := pullFrame_congr (m.frame p) (B := ambientSpace) (A := ambientSpace) (m.germ b.1).symm
    rw [read] at t
    exact t

end ScaleInterpolation
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

namespace ScaleInterpolation

variable {p : Ends} {x : Solid}

def clamp (t : ℝ) := max (-1) (min 1 t)

abbrev interiorInterval := reparametrize clamp

lemma sliceFrame_ct : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma sliceFrame_mono : Monotone clamp :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

lemma sliceFrame_le (t) : |clamp t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

lemma sliceFrame_eq {t} (h : |t| ≤ 1) : clamp t = t := by
  rw [clamp, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

lemma sliceFrame_lt (t) : |clamp t| < 1 ↔ |t| < 1 := by
  rw [abs_lt, abs_lt, clamp, lt_max_iff, lt_min_iff, max_lt_iff, min_lt_iff]
  norm_num

lemma interiorInterval_eq (h : x ∈ barrel) : interiorInterval x = x :=
  Prod.ext (Prod.ext (sliceFrame_eq h.1) rfl) rfl

lemma interiorInterval_bore : interiorInterval x ∈ bore ↔ x ∈ bore :=
  and_congr (sliceFrame_lt _) Iff.rfl

lemma line_interiorInterval (g : Disk.Barrel.Boundary) (x) :
    g.line (interiorInterval x) = g.line x := by
  apply DFunLike.ext
  intro z
  rw [Boundary.line_apply, Boundary.line_apply]
  rfl

lemma lining_interiorInterval (p : Ends) (x) :
    p.piecewiseFrame (interiorInterval x) = p.piecewiseFrame x := by
  have l : axisCoord (interiorInterval x) < 0 ↔ axisCoord x < 0 := by
    change clamp (axisCoord x) < 0 ↔ _
    rw [clamp, max_lt_iff, min_lt_iff]
    norm_num
  simp only [Ends.piecewiseFrame, l, line_interiorInterval]

lemma interiorInterval_face :
    interiorInterval x ∈ rim ∩ TangleCategory.support p.piecewiseFrame ↔ x ∉ bore ∧ x ∈
      TangleCategory.support p.piecewiseFrame := by
  have e : interiorInterval x ∈ TangleCategory.support p.piecewiseFrame ↔ x ∈ TangleCategory.support p.piecewiseFrame :=
    not_congr (congrArg (· = 0) (lining_interiorInterval p x)).to_iff
  rw [mem_inter_iff, e]
  refine ⟨fun ⟨r, m⟩ => ⟨mt interiorInterval_bore.mpr r.2, m⟩, ?_⟩
  rintro ⟨b, m⟩
  have d : ‖normalCoords x‖ < 1 :=
    lt_of_not_ge fun h => m (p.lining_zero h).eq_of_nhds
  exact ⟨⟨⟨sliceFrame_le _, d.le⟩, mt interiorInterval_bore.mp b⟩, m⟩

abbrev One (p : Ends) (t) :=
  SlotDiagram (fun _ : Unit => p) p (fun _ => SlotDiagram.whole) t

lemma exteriorSupport_one {t} (k : One p t) :
    k.exteriorSupport = rim ∩ TangleCategory.support p.piecewiseFrame := by
  ext y
  have m (r : y ∈ rim) : y ∈ TangleCategory.support t ↔ y ∈ TangleCategory.support p.piecewiseFrame :=
    not_congr (congrArg (· = 0) (k.boundaryGerm.eventuallyEq_on_rim r).eq_of_nhds).to_iff
  constructor
  · rintro ⟨⟨b, n⟩, s⟩
    have r := (k.image_exterior () b).mp s
    exact ⟨r, (m r).mp n⟩
  · rintro ⟨r, n⟩
    exact ⟨⟨r.1, (m r).mpr n⟩, k.boundary_exterior r⟩

variable {u v : CylinderReparam.Interval} {m : ScaleInterpolation u v}
variable {w t : BarrelFrame}

abbrev Thin (p : Ends) (u v : CylinderReparam.Interval) (w) :=
  SlotDiagram (fun _ : Unit => p) p (slots u v) w

variable (h : Thin p u v w)
variable (a : EqOn w (m.frame p) (exterior (slots u v)))

def span (u : CylinderReparam.Interval) :=
  Icc (u.toHomothety⁻¹.f (-1)) (u.toHomothety⁻¹.f 1)

lemma span_iff (u : CylinderReparam.Interval) {s} :
    s ∈ span u ↔ |u.f s| ≤ 1 := by
  rw [span, mem_Icc, ← u.mono.le_iff_le, Homothety.f_inv, abs_le]
  exact and_congr_right (fun _ => by rw [← u.mono.le_iff_le, Homothety.f_inv])

lemma exterior_put (m : ScaleInterpolation u v) :
    m.put x ∈ exterior (slots u v) ↔ x ∉ bore := by
  rw [m.outside_slot, get_put]

include a

lemma read_put (b : x ∉ bore) :
    pullFrame ambientSpace m.put w (B := ambientSpace) x = p.piecewiseFrame x :=
  (pullFrame_mono (a ((exterior_put m).mpr b))).trans (congrFun (m.read p) x)

lemma exteriorSupport_put :
    m.put x ∈ h.exteriorSupport ↔ axisCoord x ∈ span u ∧ interiorInterval x ∈ rim ∩
      TangleCategory.support p.piecewiseFrame := by
  have rw' (b : x ∉ bore) := (m.here_put x).same (read_put a b)
  rw [interiorInterval_face, span_iff]
  constructor
  · rintro ⟨⟨i, j⟩, k⟩
    have b := (exterior_put m).mp k
    exact ⟨i.1, b, (rw' b).mpr j⟩
  · rintro ⟨s, b, n⟩
    have d : ‖normalCoords x‖ < 1 :=
      lt_of_not_ge fun g => n (p.lining_zero g).eq_of_nhds
    exact ⟨⟨⟨s, (m.put_yz d).le⟩, (rw' b).mp n⟩, (exterior_put m).mpr b⟩

lemma planar : h.Planar True := by
  refine ⟨fun _ => rect_clear u v, ?_⟩
  intro y d
  obtain ⟨x, rfl⟩ : ∃ x, m.put x = y := ⟨_, m.put_get y⟩
  obtain ⟨_, r, n⟩ := (exteriorSupport_put h a).mp d
  have b := (interiorInterval_face.mp ⟨r, n⟩).1
  obtain ⟨s, i, e⟩ := p.of_lining r n
  have l : x.2 = 0 := by
    change (interiorInterval x).2 = 0
    rw [← e]
    rfl
  refine ⟨mul_eq_zero.mpr (.inr l), fun _ => ?_⟩
  have f : 0 < pullFrame ambientSpace m.put w (B := ambientSpace) x vertical 0 := by
    rw [read_put a b, ← lining_interiorInterval p x, ← e, (p.lining_endpoint s i).eq_of_nhds]
    exact ((p.side s).line_vertical ((p.side s).endpoint_line s i)).1
  change 0 < w (m.put x) (derivAt ambientSpace ambientSpace m.put x vertical) 0 at f
  erw [put_upward, map_smul] at f
  exact pos_of_mul_pos_right f (m.profile _).pos.le

lemma reduce (k : One p t) : h.ColorContraction k (interiorInterval ∘ m.get) where
  ct := ((reparametrize.continuous sliceFrame_ct).comp
    (continuous_iff_continuousAt.mpr fun _ => (m.here_get _).continuous)).continuousOn
  maps := by
    rw [exteriorSupport_one]
    intro x i
    exact ((exteriorSupport_put h a).mp (by rwa [put_get])).2
  surj := by
    rw [exteriorSupport_one]
    rintro x ⟨r, n⟩
    refine ⟨m.put x, (exteriorSupport_put h a).mpr
        ?_, by rw [comp_apply, get_put, interiorInterval_eq r.1]⟩
    rw [interiorInterval_eq r.1, span_iff]
    exact ⟨u.fits_closedBall ((u.closedBall_f _).mpr r.1.1), r, n⟩
  seals s i := by
    have d : axisCoord (p.endpoint s i) ∉ Ioo (-1) 1 := by
      change (if s then (1 : ℝ) else -1) ∉ _
      cases s <;> simp
    rw [comp_apply, (m.outside d).eq_of_nhds]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change clamp (u.toHomothety⁻¹.f (if s then 1 else -1)) = if s then 1 else -1
    cases s
    · exact max_eq_left (le_trans (min_le_right ..) ((u.low _).mpr u.neg_one_le_lo))
    · change clamp (u.toHomothety⁻¹.f 1) = 1
      rw [clamp, min_eq_left ((u.high _).mpr u.hi_le_one), max_eq_right (by norm_num)]
  maps_endpoints _ s i := by
    have b := (p.endpoint_rim s i).1
    change interiorInterval (m.get ((rect u v).f _)) = p.endpoint s i
    rw [← (m.germ b).eq_of_nhds, get_put, interiorInterval_eq b]
  solid c x i y j e := by
    rw [← m.put_get x, ← m.put_get y]
    exact reparametrize.solid
      (continuous_iff_continuousAt.mpr fun _ => (m.here_put _).continuous)
      sliceFrame_mono (fun _ => exteriorSupport_put h a) c (by rwa [put_get]) (by rwa [put_get]) e

lemma preservesColors : PreservesColors h := by
  have k : One p w := SlotDiagram.one () h.toTangle
  intro I b len
  exact (((reduce h a k).similar (fun _ => b)).reindex _).trans
    (SlotDiagram.palette_one () k (fun _ => len))

end ScaleInterpolation

theorem narrow : AdmitsSmallSlots := by
  intro p w jig u v d _
  obtain ⟨m⟩ := ScaleInterpolation.exists_scaleInterpolation (v := v) d
  obtain ⟨t, h, e, _⟩ := (m.partialDiagram p).refill (fun _ => w) (fun _ => jig)
  have a : EqOn t (m.frame p) (exterior (ScaleInterpolation.slots u v)) :=
    fun _ b => (e.filter_mono (nhds_le_nhdsSet b)).eq_of_nhds
  exact ⟨_, h, ScaleInterpolation.planar h a, ScaleInterpolation.preservesColors h a⟩

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
