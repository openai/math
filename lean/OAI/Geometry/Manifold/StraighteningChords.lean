import OAI.Geometry.Manifold.CircleCharts
import OAI.Geometry.Manifold.CurveTransport

/-!
A change of disk coordinates straightens a chord to the vertical diameter and parametrizes its two
sides.
-/

/-! The vertical diameter chord and its two sides. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

def verticalDiameter (r : ℝ) : Set ℂ := {z | ‖z‖ ≤ r ∧ z.re = 0}

lemma verticalDiameter_sub : verticalDiameter r ⊆ closedDisk r := fun _ m => mem_closedDisk.mpr m.1

lemma polarPoint_verticalDiameter {t} (x : Circle) (ht : 0 < t) (h : t ≤ r) :
    polarPoint x t ∈ verticalDiameter r ↔ (x : ℂ).re = 0 := by
 simp [verticalDiameter, polarPoint_norm x ht.le, h]
 simp [polarPoint, ht.ne']

lemma verticalDiameter_neg (z : ℂ) : -z ∈ verticalDiameter r ↔ z ∈ verticalDiameter r := by
  simp [verticalDiameter]

def verticalDiameterLeg (r x : ℝ) : ℂ := (2*r*x - r) • Complex.I

lemma verticalDiameterLeg_im (r x) : (verticalDiameterLeg r x).im = 2*r*x - r := by
  simp [verticalDiameterLeg]

lemma verticalDiameterLeg_re (r x) : (verticalDiameterLeg r x).re = 0 := by
  simp [verticalDiameterLeg]

lemma verticalDiameterLeg_norm (r x) : ‖verticalDiameterLeg r x‖ = |2*r*x-r| := by
 rw [verticalDiameterLeg, norm_smul]; simp

lemma verticalDiameterLeg_zero (r) : verticalDiameterLeg r 0 = -(r • Complex.I) := by
  simp [verticalDiameterLeg]

lemma verticalDiameterLeg_one (r) : verticalDiameterLeg r 1 = r • Complex.I := by
 rw [verticalDiameterLeg, show 2*r*1-r = r by ring]

lemma smoothAt_im (z) : SmoothAt ComplexPlane R Complex.im z :=
 (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => Complex.imCLM.contDiff.contDiffAt)

lemma verticalDiameterLeg_properArc (hr : 0 < r) :
    ProperArc ComplexPlane (openDisk r) (verticalDiameterLeg r) := by
 let g (z : ℂ) := (z.im + r) * (2*r)⁻¹
 have e : g ∘ verticalDiameterLeg r = id := by
   ext x
   change ((verticalDiameterLeg r x).im + r) * (2*r)⁻¹ = x
   rw [verticalDiameterLeg_im, sub_add_cancel]
   field_simp
 refine ⟨⟨?_, (LeftInverse.injective (show LeftInverse g (verticalDiameterLeg r) from congrFun
         e)).injOn⟩, ?_, ?_, ?_⟩
 · intro x _
   have f : SmoothAt R ComplexPlane (verticalDiameterLeg r) x :=
     ((((smoothAt_const (2*r)).mul smoothAt_id).sub (smoothAt_const r))).smul (smoothAt_const Complex.I)
   exact ImmersionAt.of_comp (A := R) (C := R) (B := ComplexPlane) (g := g)
      (localDiffeoAt_id.immersionAt.congr (Eventually.of_forall (congrFun e.symm))) f
      (((smoothAt_im (verticalDiameterLeg r x)).add (smoothAt_const r)).mul (smoothAt_const (B := R) ((2*r)⁻¹ : ℝ)))
 · exact mt mem_openDisk.mp (by rw [verticalDiameterLeg_zero, norm_neg, norm_smul]; simp [abs_of_pos hr])
 · exact mt mem_openDisk.mp (by rw [verticalDiameterLeg_one, norm_smul]; simp [abs_of_pos hr])
 · rintro x ⟨l, u⟩; rw [mem_openDisk, verticalDiameterLeg_norm, abs_lt]; constructor <;> nlinarith

lemma verticalDiameter_image (hr : 0 < r) : verticalDiameterLeg r '' seg = verticalDiameter r := by
 apply Subset.antisymm
 · rintro _ ⟨x, ⟨l, u⟩, rfl⟩
   refine ⟨?_, verticalDiameterLeg_re ..⟩
   rw [verticalDiameterLeg_norm, abs_le]
   constructor <;> nlinarith
 rintro z ⟨m, e⟩
 obtain ⟨l, u⟩ := abs_le.mp ((Complex.abs_im_le_norm z).trans m)
 have p : 0 < 2*r := by positivity
 refine ⟨(z.im+r)/(2*r), ⟨(le_div_iff₀ p).mpr (by linarith),
   (div_le_iff₀ p).mpr (by linarith)⟩,
   Complex.ext ((verticalDiameterLeg_re ..).trans e.symm) ?_⟩
 rw [verticalDiameterLeg_im, mul_div_cancel₀ _ p.ne', add_sub_cancel_right]

lemma verticalDiameter_diskArc (hr : 0 < r) : DiskArc r (verticalDiameter r) := by
 let h := verticalDiameterLeg_properArc hr
 refine ⟨⟨verticalDiameter_image hr ▸ h.properCurve, hr, verticalDiameter_sub, ?_⟩,
     verticalDiameter_image hr ▸ h.embeddedArc.connected, ?_⟩
 · filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t p l x
   rw [polarPoint_verticalDiameter x p l, polarPoint_verticalDiameter x hr le_rfl]
 rw [← verticalDiameter_image hr]
 exact ⟨_, mem_image_of_mem _ seg_zero, h.left⟩

def east (r : ℝ) := openDisk r ∩ {z | 0 < z.re}

def west (r : ℝ) := openDisk r ∩ {z | z.re < 0}

lemma east_convex : Convex ℝ (east r) :=
 (convex_ball ..).inter (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _)

lemma west_convex : Convex ℝ (west r) :=
 (convex_ball ..).inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _)

lemma east_open : IsOpen (east r) :=
 Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)

lemma west_open : IsOpen (west r) :=
 Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)

lemma east_sub : east r ⊆ openDisk r \ verticalDiameter r :=
 fun z h => ⟨h.1, fun m => ne_of_gt (show 0 < z.re from h.2) m.2⟩

lemma west_sub : west r ⊆ openDisk r \ verticalDiameter r :=
 fun z h => ⟨h.1, fun m => ne_of_lt (show z.re < 0 from h.2) m.2⟩

lemma east_west : Disjoint (east r) (west r) :=
 disjoint_left.mpr fun z h m => (show 0 < z.re from h.2).not_gt m.2

lemma east_union_west : east r ∪ west r = openDisk r \ verticalDiameter r := by
 refine Subset.antisymm (union_subset east_sub west_sub) ?_
 rintro z ⟨m, n⟩
 rcases lt_trichotomy 0 z.re with l|e|g
 · exact Or.inl ⟨m, l⟩
 · exact (n ⟨(mem_openDisk.mp m).le, e.symm⟩).elim
 · exact Or.inr ⟨m, g⟩

variable {x y : ℂ}

lemma side_cases (m : x ∈ openDisk r \ verticalDiameter r) : x ∈ east r ∨ x ∈ west r :=
 east_union_west.symm.subset m

lemma east_component (h : x ∈ east r) :
    connectedComponentIn (openDisk r \ verticalDiameter r) x = east r := by
 refine Subset.antisymm ?_
   (east_convex.isPreconnected.subset_connectedComponentIn h east_sub)
 exact (isPreconnected_connectedComponentIn.subset_or_subset east_open west_open east_west
    ((connectedComponentIn_subset _ _).trans east_union_west.symm.subset)).resolve_right
      (fun l => disjoint_left.mp east_west h (l (mem_connectedComponentIn (east_sub h))))

lemma west_component (h : x ∈ west r) :
    connectedComponentIn (openDisk r \ verticalDiameter r) x = west r := by
 refine Subset.antisymm ?_
   (west_convex.isPreconnected.subset_connectedComponentIn h west_sub)
 exact (isPreconnected_connectedComponentIn.subset_or_subset east_open west_open east_west
    ((connectedComponentIn_subset _ _).trans east_union_west.symm.subset)).resolve_left
      (fun l => disjoint_left.mp east_west.symm h (l (mem_connectedComponentIn (west_sub h))))

lemma east_sep (hr : 0 < r) (h : x ∈ east r) (g : y ∈ west r) :
    DiskArc.Separates r (verticalDiameter r) x y := by
 refine ⟨verticalDiameter_diskArc hr, east_sub h, west_sub g, ?_⟩
 change y ∉ connectedComponentIn (openDisk r \ verticalDiameter r) x
 rw [east_component h]
 exact disjoint_left.mp east_west.symm g

lemma verticalDiameter_separated (h : DiskArc.Separates r (verticalDiameter r) x y)
    (m : x ∈ east r) :
    y ∈ west r :=
 (side_cases h.second).resolve_left (fun n => h.notMem_component ((east_component m).symm.subset n))

lemma neg_east (h : x ∈ east r) : -x ∈ west r := by
 refine ⟨mem_openDisk.mpr (by rw [norm_neg]; exact mem_openDisk.mp h.1), ?_⟩
 show (-x).re < 0
 rw [Complex.neg_re]; exact neg_lt_zero.mpr h.2

lemma neg_west (h : x ∈ west r) : -x ∈ east r := by
 refine ⟨mem_openDisk.mpr (by rw [norm_neg]; exact mem_openDisk.mp h.1), ?_⟩
 show 0 < (-x).re
 rw [Complex.neg_re]; exact neg_pos.mpr h.2

lemma one_east (hr : 1 < r) : 1 ∈ east r :=
 ⟨mem_openDisk.mpr (by simpa using hr), show 0 < (1 : ℂ).re by simp⟩

lemma verticalDiameter_separatesPoles (hr : 1 < r) : SeparatesPoles r (verticalDiameter r) :=
 east_sep (zero_lt_one.trans hr) (one_east hr) (neg_east (one_east hr))

end

end OAI.Geometry.Manifold.PlanarIsotopy

/-! Straightening a chord in the disk. -/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

lemma smoothAt_cmul {k} {P : OpenManifold k} {p : P.X} {f g : P.X → ℂ}
    (hf : SmoothAt P ComplexPlane f p) (hg : SmoothAt P ComplexPlane g p) :
    SmoothAt P ComplexPlane (fun q => f q * g q) p :=
 (hf.prodVec hg).post (fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)
    Complex.finrank_real_complex

lemma radialIsotopy_rotate (hr : 0 < r) {a : ℝ → ℝ}
    (sm : ∀ t, SmoothAt R R a t) (st : a 0 = 0) :
    ∃ p, RadialIsotopy r p (CircleLift.translate ∘ a) ∧
      ∀ t, ∀ z ∈ closedDisk r, p.f t z = z * (spin (a t) : ℂ) := by

 let b : ContDiffBump (0 : ℝ) := ⟨r+1, r+2, by linarith, by linarith⟩
 have one {z} (m : z ∈ closedDisk (r+1)) : b ‖z‖ = 1 :=
   b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
     rw [Real.norm_of_nonneg (norm_nonneg z)]
     exact mem_closedDisk.mp m))
 have gate (z : ℂ) : SmoothAt ComplexPlane R (fun z : ℂ => b ‖z‖) z := by
   by_cases h : z = 0
   · subst z
     exact (smoothAt_const (1 : ℝ)).congr (eventually_of_mem
         ((show closedDisk (r+1) ∈ 𝓝 (0 : ℂ) from Metric.closedBall_mem_nhds _
       (show 0 < r+1 by linarith))) fun _ m => (one m).symm)
   exact (smoothAt_norm h).post b b.contDiff _
 let g (s : ℝ) (z : ℂ) := z * (spin (s * b ‖z‖) : ℂ)
 have loc (x) : SmoothAt (R.prod ComplexPlane) ComplexPlane (uncurry g) x :=
   smoothAt_cmul smoothAt_snd (((smoothAt_fst.mul (smoothAt_snd.postSmoothAt (gate _)))
      |>.postSmoothAt (spin_here _).smoothAt).postSmoothAt (smoothAt_val _))
 have left (s) : LeftInverse (g (-s)) (g s) := by
   intro z; simp [g, spin_neg, mul_assoc]

 have here (s : ℝ) (z : ℂ) :
     Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (g s) z := by
   apply ImmersionAt.localDiffeoAt _ rfl
   exact ImmersionAt.of_comp (A := ComplexPlane) (B := ComplexPlane) (C := ComplexPlane)
     (g := g (-s))
     (localDiffeoAt_id.immersionAt.congr (Eventually.of_forall fun y => (left s y).symm))
     (loc (s, z)).slice (loc (-s, _)).slice
 have bij (s) : Bijective (g s) :=
   ⟨(left s).injective, fun z => ⟨g (-s) z, by simpa using left (-s) z⟩⟩
 have fixed (t) : EqOn (g (a t)) id (closedDisk (r+2))ᶜ := by
   intro z hz
   have e : b ‖z‖ = 0 :=
     b.zero_of_le_dist (by
       rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
       exact (lt_of_not_ge (mt mem_closedDisk.mpr hz)).le)
   simp [g, e, spin_zero]
 obtain ⟨p, _, eq⟩ := make_compactIsotopy (M := ComplexPlane) (g ∘ a)
   (fun x => ((smoothAt_fst.postSmoothAt (sm _)).pair smoothAt_snd).postSmoothAt (loc _))
   (fun _ => here _) (fun _ => bij _) (by simp [st, g, spin_zero])
   (show IsCompact (closedDisk (r+2)) from isCompact_closedBall ..) fixed

 have form (t) {z} (h : z ∈ closedDisk (r+1)) :
     p.f t z = z * (spin (a t) : ℂ) :=
   (eq ..).trans (by simp only [comp_apply, g, one h, mul_one])
 refine ⟨p, ⟨⟨fun t => SmoothFamilyAt.translate (sm t), ?_⟩, hr, ?_⟩,
    fun t _ h => form t (Metric.closedBall_subset_closedBall (by linarith) h)⟩
 · ext x; change x + a 0 = x; rw [st, add_zero]
 filter_upwards [eventually_gt_nhds hr, eventually_lt_nhds (show r < r+1 by linarith)]
   with s ps l t x
 rw [form _ (mem_closedDisk.mpr ((polarPoint_norm x ps.le).le.trans l.le)), comp_apply,
     CircleLift.act_translate]
 simp [polarPoint, mul_assoc]

/-- The slice as `PlaneDiffeomorph` (so domain/codomain exactly ℂ). -/
abbrev atTime (p : CompactIsotopy ComplexPlane) (t : ℝ) : Topology.Schoenflies.PlaneDiffeomorph := p.f t

lemma radialIsotopy_half (hr : 0 < r) :
    ∃ p w, RadialIsotopy r p w ∧ (∀ z ∈ closedDisk r, atTime p 1 z = -z) ∧
      atTime p 1 '' verticalDiameter r = verticalDiameter r := by
 obtain ⟨p, h, e⟩ := radialIsotopy_rotate hr (a := fun t => t*(1/2))
   (fun _ => smoothAt_id.mul (smoothAt_const ((1 : ℝ)/2))) (by simp)
 have k : ∀ z ∈ closedDisk r, atTime p 1 z = -z := by
   intro z hz; refine (e 1 z hz).trans ?_; rw [one_mul, spin_half]; simp
 refine ⟨p, _, h, k, ?_⟩
 ext z; constructor
 · rintro ⟨x, m, rfl⟩
   rw [k x (verticalDiameter_sub m), verticalDiameter_neg]; exact m
 intro m; have y := (verticalDiameter_neg z).mpr m
 exact ⟨_, y, (k _ (verticalDiameter_sub y)).trans (neg_neg (z : ℂ))⟩

variable {s t : Set ℂ}

lemma DiskArc.match_inside (h : DiskArc r s) (g : DiskArc r t)
    (e : s \ openDisk r = t \ openDisk r) :
    IsotopicWithin ComplexPlane (openDisk r) s t := by
 have m := h.germ g.toRadialCurve e
 obtain ⟨_, a, rfl⟩ := h.properArc
 obtain ⟨_, b, rfl⟩ := g.properArc
 exact match_properArc (openDisk_boundedDomain h.pos) a b m

lemma DiskArc.radialIsotopy (h : DiskArc r s) (g : DiskArc r t) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = t := by
 obtain ⟨x, y, n, e⟩ := h.ends_angles
 obtain ⟨a, b, m, f⟩ := g.ends_angles
 obtain ⟨z, l, r'⟩ := CircleLift.two n m

 obtain ⟨w, wf, rfl⟩ := SmoothIsotopy.exists_end z
 obtain ⟨p, -, k⟩ := wf.radialIsotopy h.pos univ_mem
 have v : RadialNearCircle r (atTime p 1) (w 1) := k.radialNearCircle 1
 have eq : atTime p 1 '' s \ openDisk r = t \ openDisk r := by
   rw [f, ← v.image_openDisk, ← image_sdiff, e, image_pair, v.val, v.val, l, r']
   exact (atTime p 1).injective
 obtain ⟨q, bq, eq⟩ := (h.image v).match_inside g eq
 exact ⟨_, _, k.trans (RadialIsotopy.of_within h.pos bq),
   (image_comp (q.f 1) (atTime p 1) s).trans eq⟩

theorem DiskArc.straighten (h : DiskArc r s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r :=
 h.radialIsotopy (verticalDiameter_diskArc h.pos)

lemma RadialIsotopy.atTime_radialNearCircle {p w} (k : RadialIsotopy r p w) (t) :
    RadialNearCircle r (atTime p t) (w t) := k.radialNearCircle t

lemma atTime_image (p q : CompactIsotopy ComplexPlane) (t) (s) :
    atTime (p.trans q) t '' s = atTime q t '' (atTime p t '' s) :=
 image_comp (atTime q t) (atTime p t) s

variable {x y : ℂ}

lemma RadialNearCircle.away {a w} (k : RadialNearCircle r a w) (e : a '' s = t)
    (m : x ∈ openDisk r \ s) : a x ∈ openDisk r \ t :=
 ⟨k.openDisk_iff.mpr m.1, e ▸ mt (show Injective a from a.injective).mem_set_image.mp m.2⟩

theorem DiskArc.straighten_east (h : DiskArc r s) (m : x ∈ openDisk r \ s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧ atTime p 1 x ∈ east r := by
 obtain ⟨p, w, k, e⟩ := h.straighten
 rcases side_cases ((k.atTime_radialNearCircle 1).away e m) with a|a
 · exact ⟨_, _, k, e, a⟩
 obtain ⟨q, v, l, neg, f⟩ := radialIsotopy_half h.pos
 refine ⟨_, _, k.trans l, by rw [atTime_image, e, f], ?_⟩
 change atTime q 1 (atTime p 1 x) ∈ east r
 rw [neg _ (openDisk_closedDisk a.1)]; exact neg_west a

theorem DiskArc.straighten_west (h : DiskArc r s) (m : x ∈ openDisk r \ s) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧ atTime p 1 x ∈ west r := by
 obtain ⟨p, w, k, e, a⟩ := h.straighten_east m
 obtain ⟨q, v, l, neg, f⟩ := radialIsotopy_half h.pos
 refine ⟨_, _, k.trans l, by rw [atTime_image, e, f], ?_⟩
 change atTime q 1 (atTime p 1 x) ∈ west r
 rw [neg _ (openDisk_closedDisk a.1)]; exact neg_east a

lemma sep_image_iff {a w} (g : RadialNearCircle r a w) (e : a '' s = t) :
    DiskArc.Separates r t (a x) (a y) ↔ DiskArc.Separates r s x y := by
 subst t
 refine ⟨fun h => ?_, fun h => h.image g⟩
 have i : a.symm ∘ a = id := funext a.symm_apply_apply
 have k := h.image g.symm
 rwa [a.symm_apply_apply, a.symm_apply_apply, ← image_comp, i, image_id] at k

theorem DiskArc.Separates.straighten_apart (h : DiskArc.Separates r s x y) :
    ∃ p w, RadialIsotopy r p w ∧ atTime p 1 '' s = verticalDiameter r ∧
      atTime p 1 x ∈ east r ∧ atTime p 1 y ∈ west r := by
 obtain ⟨p,w,k,e,m⟩ := h.straighten_east h.first
 exact ⟨_, _, k, e, m, verticalDiameter_separated
     ((sep_image_iff (k.atTime_radialNearCircle 1) e).mpr h) m⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {r : ℝ}

namespace RadialIsotopy

variable {p : CompactIsotopy ComplexPlane} {w : ℝ → CircleLift} {z : ℂ}
variable (k : RadialIsotopy r p w)

def radialExtension (_ : RadialIsotopy r p w) (t : ℝ) (z : ℂ) : ℂ :=
 if ‖z‖ ≤ r then atTime p t z else polarPoint ((w t).act (polarAngle z)) ‖z‖

lemma agrees_on_disk (t) (h : z ∈ closedDisk r) : k.radialExtension t z = atTime p t z :=
 ite_eq_left (mem_closedDisk.mp h)

lemma zero : k.radialExtension 0 = id := by
 funext x; unfold radialExtension
 split
 · exact congrFun p.start x
 · rw [k.start, CircleLift.act_refl, polarPoint_polarAngle]; rfl

lemma far (t) (h : r < ‖z‖) :
    k.radialExtension t z = polarPoint ((w t).act (polarAngle z)) ‖z‖ :=
 ite_eq_right h.not_ge

lemma radialExtension_apply {s} (hs : r ≤ s) (t x) :
    k.radialExtension t (polarPoint x s) = polarPoint ((w t).act x) s := by
 rcases hs.lt_or_eq with l|rfl
 · have h := k.pos.trans l
   rw [k.far _ (by rwa [polarPoint_norm x h.le]), polarAngle_polarPoint x h, polarPoint_norm x h.le]
 rw [k.agrees_on_disk _ (boundaryCircle_closedDisk (polarPoint_boundaryCircle x k.pos)),
     (k.atTime_radialNearCircle t).val]

lemma radialExtensionApply_near {s} (hs : r ≤ s) :
    ∀ᶠ a in 𝓝 s, ∀ t x, k.radialExtension t (polarPoint x a) = polarPoint ((w t).act x) a := by
 rcases hs.lt_or_eq with l|rfl
 · exact (eventually_gt_nhds l).mono fun _ h => k.radialExtension_apply h.le
 filter_upwards [k.collar, eventually_gt_nhds k.pos] with a ha pos
 rcases le_total r a with m | m
 · exact k.radialExtension_apply m
 intro t x
 rw [k.agrees_on_disk _ (mem_closedDisk.mpr ((polarPoint_norm x pos.le).le.trans m))]
 exact ha t x

lemma left (t) : LeftInverse (k.symm.radialExtension t) (k.radialExtension t) := by
 intro z; rcases lt_or_ge r ‖z‖ with h|h
 · rw [k.far t h, k.symm.radialExtension_apply h.le]
   rw [(w t).act_left, polarPoint_polarAngle]
 have m := mem_closedDisk.mpr h
 rw [k.agrees_on_disk t m, k.symm.agrees_on_disk t ((k.atTime_radialNearCircle t).closedDisk_iff.mpr
       m)]
 exact (atTime p t).symm_apply_apply _

lemma smoothAt_radialExtension (z : ℝ × ℂ) :
    SmoothAt (R.prod ComplexPlane) ComplexPlane (uncurry k.radialExtension) z := by
 have T : Tendsto (fun z : ℝ × ℂ => ‖z.2‖) (𝓝 z) (𝓝 ‖z.2‖) :=
   continuous_snd.norm.continuousAt
 rcases lt_or_ge ‖z.2‖ r with h|h
 · apply (p.smoothAt _).congr
   filter_upwards [T (gt_mem_nhds h)] with y hy
   exact (k.agrees_on_disk _ (mem_closedDisk.mpr (le_of_lt hy))).symm
 have ne : z.2 ≠ 0 := norm_pos_iff.mp (k.pos.trans_le h)

 have act :
     SmoothAt (R.prod ComplexPlane) Surface.smoothCircle (fun z => (w z.1).act (polarAngle z.2))
       z :=
   ((k.smoothFamilyAt _).pull smoothAt_fst).act (smoothAt_snd.postSmoothAt (smoothAt_polarAngle ne))
 apply ((act.pair (smoothAt_snd.postSmoothAt (smoothAt_norm ne))).postSmoothAt
     (smoothAt_polarPoint _)).congr
 filter_upwards [T.eventually (k.radialExtensionApply_near h)] with y hy
 exact (hy y.1 (polarAngle y.2)).symm.trans (congrArg _ (polarPoint_polarAngle y.2))

lemma localDiffeoAt_radialExtension (t z) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (k.radialExtension t) z :=
 (ImmersionAt.of_comp
    (localDiffeoAt_id.immersionAt.congr (Eventually.of_forall fun _ => (k.left t _).symm))
    (k.smoothAt_radialExtension (t, z)).slice (k.symm.smoothAt_radialExtension (t, _)).slice).localDiffeoAt rfl

end RadialIsotopy

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function

variable {s γ : Set ℂ} {r : ℝ} {x y z : ℂ}

lemma DiskArc.Separates.one_or_other (h : DiskArc.Separates r s x y) (hz : z ∈ openDisk r \ s) :
    z ∈ connectedComponentIn (openDisk r \ s) x ∨ z ∈ connectedComponentIn (openDisk r \ s) y := by
  obtain ⟨p, w, k, e, ex, wy⟩ := h.straighten_apart
  have a := k.atTime_radialNearCircle 1
  rcases side_cases (a.away e hz) with m|m
  · left
    by_contra n
    have b := (sep_image_iff a e).mpr ⟨h.toDiskArc,h.first,hz,n⟩
    exact b.notMem_component ((east_component ex).symm.subset m)
  · right
    by_contra n
    have b := (sep_image_iff a e).mpr ⟨h.toDiskArc, h.second, hz, n⟩
    exact b.notMem_component ((west_component wy).symm.subset m)

theorem DiskArc.Separates.innerRegion_iff (h : DiskArc.Separates r s x y) (g : SmoothJordanCurve γ)
    (eq : γ ∩ openDisk r = s ∩ openDisk r) : x ∈ innerRegion γ ↔ y ∉ innerRegion γ := by
  obtain ⟨t, u, m⟩ : (γ ∩ openDisk r).Nonempty := by
    rw [eq]
    by_contra n
    exact h.notMem_component ((convex_ball (0:ℂ) r).isPreconnected.subset_connectedComponentIn h.first.1
      (show openDisk r ⊆ openDisk r \ s from fun _ k => ⟨k, fun c => n ⟨_, c, k⟩⟩) h.second.1)
  have same {a b} (m : a ∈ openDisk r \ s) (n : b ∈ connectedComponentIn (openDisk r \ s) a) :
      a ∈ innerRegion γ ↔ b ∈ innerRegion γ := by
    have sub : connectedComponentIn (openDisk r \ s) a ⊆ γᶜ := by
      intro i j k
      have r := connectedComponentIn_subset _ _ j
      exact r.2 (eq.subset ⟨k, r.1⟩).1
    rcases g.innerRegion_or_outerRegion isPreconnected_connectedComponentIn sub with l|d
    · exact iff_of_true (l (mem_connectedComponentIn m)) (l n)
    exact iff_of_false (fun he => d (mem_connectedComponentIn m) he.1) (fun he => d n he.1)
  have off {i} (c : i ∉ γ) (d : i ∈ openDisk r) : i ∈ openDisk r \ s :=
    ⟨d, fun b => c (eq.symm.subset ⟨b, d⟩).1⟩
  constructor
  · obtain ⟨i, d, w⟩ := mem_closure_iff.mp (g.subset_closure_outerRegion u) _ Metric.isOpen_ball m
    rcases h.one_or_other (off (g.avoids w) d) with c|c
    · exact fun l _ => w ((same h.first c).mp l).1
    exact fun _ l => w ((same h.second c).mp l).1
  · have tcl : t ∈ closure (innerRegion γ) := by
      rw [g.closure_innerRegion]
      exact g.subset_closedRegion u
    obtain ⟨i, d, w⟩ := mem_closure_iff.mp tcl _ Metric.isOpen_ball m
    rcases h.one_or_other (off w.2 d) with c|c
    · exact fun _ => (same h.first c).mpr w
    exact fun n => (n ((same h.second c).mpr w)).elim

end

end OAI.Geometry.Manifold.PlanarIsotopy
