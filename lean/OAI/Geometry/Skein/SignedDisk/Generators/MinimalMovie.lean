import OAI.Geometry.Skein.SignedDisk.Generators.Capping

/-!
Capping and folding two planar tangles gives a relative movie attaining the degree bound from the
circle count.
-/

/-! Flatten a pair of flat rods and their through seam to a planar link. Cap. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

structure PairedPlanarTangles (p q : Boundary) where
  tangle : Bool → MovieMap.BasedTangle p q
  empty : p.boundary.n = 0
  planarFramed : ∀ b, PlanarFramed (tangle b).toTangle
  fold : FoldingMap
  right_collar : ∀ b x, fold.bar ≤ x → IsProductAt (tangle b).field x q.ends.field

lemma pairedPlanarTangles (X : Bool → MovieMap.BasedTangle p q)
    (h : p.boundary.n = 0) (k : ∀ b, PlanarFramed (X b).toTangle) :
    ∃ e : PairedPlanarTangles p q, e.tangle = X := by
  obtain ⟨d, l, r⟩ := eventually_orderedSlices.mp (eventually_all.mpr fun b => taper_rod (X b) true)
  obtain ⟨c, j, u⟩ := exists_between (max_lt (show (-1 : ℝ) < 1 by norm_num) l)
  obtain ⟨a, v⟩ := max_lt_iff.mp j
  exact ⟨⟨X, h, k, ⟨c, a, u⟩, fun b x m => r x (show d < 1*x by linarith) b⟩, rfl⟩

lemma vacant_mark (h : p.boundary.n = 0) :
    MovieMap.support p.ends.field = ∅ := by
  rw [p.ends.marked]
  refine eq_empty_iff_forall_notMem.mpr fun v m => ?_
  obtain ⟨i, _⟩ := m
  have := i.isLt
  omega

lemma rod_left {X : MovieMap.BasedTangle p q} (h : p.boundary.n = 0)
    {x v} (m : (x, v) ∈ MovieMap.support X.field) : -1 < x := by
  obtain ⟨d, l, r⟩ := eventually_orderedSlices.mp (taper_rod X false)
  by_contra! n
  have : v ∈ MovieMap.support p.ends.field :=
    (r x (show d < -1*x by linarith)).mem.mp m
  rwa [vacant_mark h] at this

namespace PairedPlanarTangles

variable (e : PairedPlanarTangles p q)

def shiftToCenter (b : Bool) (w : ℝ) := 2 - endpt b * w

def shiftFromCenter (b : Bool) (x : ℝ) := endpt b * (2-x)

lemma shiftToCenter_shiftFromCenter (b : Bool) (x) : shiftToCenter b (shiftFromCenter b x) = x := by
  cases b <;> simp [shiftToCenter, shiftFromCenter, endpt]

lemma shiftFromCenter_shiftToCenter (b : Bool) (w) : shiftFromCenter b (shiftToCenter b w) = w := by
  cases b <;> simp [shiftToCenter, shiftFromCenter, endpt]

def insertHalf (b : Bool) (v : Space) : Space := (shiftToCenter b v.1, v.2)

def insertDerivative (b : Bool) : Space →L[ℝ] Space :=
  ((-endpt b) • ContinuousLinearMap.fst ℝ ℝ TransversePlane).prod
    (ContinuousLinearMap.snd ℝ ℝ TransversePlane)

lemma insertHalf_add (b) : insertHalf b = fun x => ((2, 0) : Space) + insertDerivative b x := by
  ext1 v
  change (2-endpt b * v.1, v.2) = (2 + -endpt b * v.1, 0 + v.2)
  simp [sub_eq_add_neg]

lemma insertHalf_cd (b) : ContDiff ℝ ∞ (insertHalf b) := by
  rw [insertHalf_add]; fun_prop

lemma insertHalf_der (b v) : HasFDerivAt (insertHalf b) (insertDerivative b) v := by
  rw [insertHalf_add]
  exact (insertDerivative b).hasFDerivAt.const_add _

lemma insertDerivative_onto (b) : Surjective (insertDerivative b) := by
  rintro ⟨x, v⟩
  refine ⟨(-endpt b * x, v), Prod.ext ?_ rfl⟩
  change -endpt b * (-endpt b * x) = x
  cases b <;> simp [endpt]

def half (b : Bool) : ConormalField Space := fun v =>
  (e.tangle b).field (insertHalf b v) ∘L insertDerivative b

lemma half_reg (b) : RegularField (e.half b) :=
  RegularFamily.submersion (e.tangle b).toTangle.regularFamily
    (fun _ => insertHalf b) (fun _ _ => insertDerivative b)
    ((insertHalf_cd b).comp contDiff_snd)
    (fun _ => insertHalf_der b) (fun _ _ => insertDerivative_onto b) (fun _ _ => rfl)

lemma half_mark (b v) :
    v ∈ MovieMap.support (e.half b) ↔ insertHalf b v ∈ MovieMap.support (e.tangle b).field :=
  ⟨follow_support rfl, fun m => surj_ne (((e.tangle b).toTangle.regularFamily.rank m).comp
        (insertDerivative_onto b))⟩

lemma half_plate (b : Bool) {w} (m : e.fold.bar ≤ shiftToCenter b w) :
    IsProductAt (e.half b) w q.ends.field := by
  intro v
  unfold half insertHalf
  rw [e.right_collar b _ m v]
  rfl

def link : ConormalField Space := fun v => e.half (sideSign v.1) v

lemma sideSign_abs (w) : endpt (sideSign w) * w = |w| := by
  by_cases p : 0 < w
  · simp [sideSign, p, endpt, abs_of_pos p]
  · simp [sideSign, p, endpt, abs_of_nonpos (le_of_not_gt p)]

lemma plate {w} (m : e.fold.bar ≤ 2 - |w|) :
    IsProductAt e.link w q.ends.field := by
  have h : e.fold.bar ≤ shiftToCenter (sideSign w) w := by rwa [shiftToCenter,sideSign_abs]
  exact fun v => e.half_plate _ h v

lemma hit (b) {w} (l : -1 < endpt b * w) (v) :
    e.link (w, v) = e.half b (w, v) := by
  by_cases p : b = sideSign w
  · subst b; rfl
  have eq : endpt b * w = -|w| := by
    rw [← sideSign_abs]
    generalize sideSign w = c at *
    cases b <;> cases c <;> first | contradiction | simp [endpt]
  rw [e.plate (by linarith [e.fold.hi]),
    e.half_plate b (by unfold shiftToCenter; linarith [e.fold.hi,abs_nonneg w])]

lemma link_reg : RegularField e.link := by
  intro r v
  refine RegularAt.congr (e.half_reg (sideSign v.1) r v) ?_
  have c : Continuous (fun z : ℝ × Space => endpt (sideSign v.1) * z.2.1) := by fun_prop
  have l : -1 < endpt (sideSign v.1) * v.1 := by rw [sideSign_abs]; linarith [abs_nonneg v.1]
  filter_upwards [c.continuousAt (x := (r, v)) |>.eventually (lt_mem_nhds l)] with z m
    using (e.hit _ m _).symm

lemma mark_link (v : Space) :
    v ∈ MovieMap.support e.link ↔ insertHalf (sideSign v.1) v ∈ MovieMap.support (e.tangle (sideSign v.1)).field :=
  e.half_mark _ _

def extendedRectangle : Set ℂ :=
  Complex.re ⁻¹' Ioo (-3) 3 ∩ Complex.im ⁻¹' Ioo (-1) 1

lemma basin_extendedRectangle : Manifold.PlanarIsotopy.BoundedDomain extendedRectangle := by
  refine Manifold.PlanarIsotopy.boundedDomain_convex
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)) ⟨0,by norm_num [extendedRectangle]⟩ ?_ ?_
  · exact ((convex_Ioo ..).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo ..).linear_preimage Complex.imCLM.toLinearMap)
  · have k := ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
        Complex.equivRealProdCLM.symm.continuous
    exact k.isBounded.subset fun z hz =>
      ⟨(z.re, z.im), ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩

lemma mem_openDisk_of_extendedRectangle {v : Space} (m : chart v ∈ extendedRectangle) (z : v.2.2 = 0) :
    v.2 ∈ openDisk := by
  obtain ⟨l, u⟩ : v.2.1 ∈ basin := m.2
  change v.2.1 ^ 2 + v.2.2 ^ 2 < 1
  rw [z]; nlinarith

lemma fill : ∃ t n, DiskFilling e.link extendedRectangle t n := by
  have z (v) (m : v ∈ MovieMap.support e.link) : v.2.2 = 0 :=
    (e.planarFramed _).1 (insertHalf (sideSign v.1) v) ((e.mark_link _).mp m)
  have w (v) (m : v ∈ MovieMap.support e.link) : chart v ∈ extendedRectangle := by

    have n := (e.mark_link v).mp m
    have l : -1 < shiftToCenter (sideSign v.1) v.1 := rod_left e.empty n
    rw [shiftToCenter, sideSign_abs] at l
    exact ⟨abs_lt.mp (show |v.1| < 3 by linarith),
      (openDisk_subset_square ((e.tangle _).inDisk n)).1⟩
  refine diskFilling e.link_reg ?_ z ?_ basin_extendedRectangle w
  · exact (basin_extendedRectangle.bounded.isCompact_closure.image
        inPlane_cd.continuous).of_isClosed_subset
      e.link_reg.closed (fun v m => ⟨_, subset_closure (w v m), inPlane_chart (z v m)⟩)
  · intro v m
    have n := (e.mark_link v).mp m
    unfold link half
    rw [ContinuousLinearMap.comp_apply,
      show insertDerivative _ (0,0,1) = (0,0,1) by simp [insertDerivative]]
    exact (e.planarFramed _).2 _ n

/-- Stretch a through collar for the half slot. -/
def stretch (x : ℝ) := x + e.fold.transition x

lemma stretch_ct : Continuous e.stretch :=
  continuous_id.add e.fold.transition_cd.continuous

lemma stretch_mono : StrictMono e.stretch :=
  fun _ _ h => add_lt_add_of_lt_of_le h (e.fold.transition_mono h.le)

lemma stretch_left : e.stretch (-1) = -1 := by
  rw [stretch, e.fold.transition_left e.fold.lo.le, add_zero]

lemma stretch_right : e.stretch 1 = 2 := by
  rw [stretch, e.fold.transition_one]; norm_num

lemma holds_stretch (b x v) :
    (e.tangle b).field (e.stretch x, v) = (e.tangle b).field (x, v) := by

  rcases le_total x e.fold.bar with l|l
  · rw [stretch, e.fold.transition_left l, add_zero]
  have k : e.fold.bar ≤ e.stretch x :=
    l.trans (le_add_of_nonneg_right (e.fold.transition_mem _).1)
  rw [e.right_collar b _ k, e.right_collar b _ l]

lemma stretch_sign (b) {x} (l : x ≤ 1) :
    0 ≤ endpt b * shiftFromCenter b (e.stretch x) := by
  have a := (e.stretch_mono.monotone l).trans_eq e.stretch_right
  cases b <;> simp [shiftFromCenter, endpt, a]

lemma shiftFromCenter_mark (b) {x} (l : x ≤ 1) (v) :
    (shiftFromCenter b (e.stretch x), v) ∈ MovieMap.support e.link ↔ (x, v) ∈
      MovieMap.support (e.tangle b).field := by
  rw [MovieMap.mem_support, e.hit b (by linarith [e.stretch_sign b l]), ← MovieMap.mem_support,
    half_mark, insertHalf]
  dsimp only
  rw [shiftToCenter_shiftFromCenter, MovieMap.mem_support, holds_stretch, MovieMap.mem_support]

def intoClosure (b) : C(TangleSupport (e.tangle b).toTangle, MovieMap.support e.link) where
  toFun v := ⟨(shiftFromCenter b (e.stretch v.val.1), v.val.2),
    (e.shiftFromCenter_mark b v.2.2.2 _).mpr v.2.1⟩
  continuous_toFun := by
    have := e.stretch_ct
    unfold shiftFromCenter
    fun_prop

lemma intoClosure_inj (b) : Injective (e.intoClosure b) := by
  intro v w h
  have k : shiftFromCenter b (e.stretch v.val.1) = shiftFromCenter b (e.stretch w.val.1) :=
    congrArg (fun z => z.val.1) h

  exact Subtype.ext (Prod.ext (e.stretch_mono.injective
    (LeftInverse.injective (shiftToCenter_shiftFromCenter b) k)) (congrArg (fun z => z.val.2) h))

lemma intoClosure_tip (b j) :
    (e.intoClosure b (rightEndpoint _ j)).val = (0, q.ends.pts j) := by
  change (shiftFromCenter b (e.stretch 1), (e.tangle b).toTangle.target.pts j) = _
  rw [stretch_right,
    show (e.tangle b).toTangle.target = q.ends from Ends.ext (e.tangle b).rhs]
  simp [shiftFromCenter]

lemma intoClosure_covers (v : MovieMap.support e.link) : ∃ b, v ∈ range (e.intoClosure b) := by
  rcases v with ⟨⟨w, v⟩, m⟩
  let b := sideSign w
  have lo : -1 < shiftToCenter b w := rod_left e.empty ((e.mark_link _).mp m)
  have hi : shiftToCenter b w ≤ 2 := by
    rw [shiftToCenter, show endpt b * w = _ from sideSign_abs w]
    linarith [abs_nonneg w]
  obtain ⟨x, l, j⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    e.stretch_ct.continuousOn (show shiftToCenter b w ∈ _ by
      rw [stretch_left, stretch_right]; exact ⟨lo.le, hi⟩)
  have k : shiftFromCenter b (e.stretch x) = w := by rw [j,shiftFromCenter_shiftToCenter]
  exact ⟨b, ⟨(x, v), (e.shiftFromCenter_mark b l.2 _).mp (by rwa [k]), l⟩,
    Subtype.ext (Prod.ext k rfl)⟩

lemma unionAlongBoundary :
    UnionAlongBoundary (e.intoClosure false) (e.intoClosure true) (rightEndpoint _)
      (rightEndpoint _) := by
  refine ⟨e.intoClosure_inj _, e.intoClosure_inj _, ?_, ?_⟩
  · intro v
    obtain ⟨_|_,m⟩ := e.intoClosure_covers v
    · exact .inl m
    · exact .inr m
  have w (j) : e.intoClosure false (rightEndpoint _ j) = e.intoClosure true (rightEndpoint _ j) :=
    Subtype.ext ((e.intoClosure_tip false j).trans (e.intoClosure_tip true j).symm)
  rintro ⟨⟨x, v⟩, m⟩ y
  constructor
  · intro eq
    have k : -(2-e.stretch x) = 2-e.stretch y.val.1 := by
      have : shiftFromCenter false (e.stretch x) = shiftFromCenter true (e.stretch y.val.1) :=
        congrArg (fun z => z.val.1) eq
      simpa [shiftFromCenter, endpt] using this
    have : x = 1 := e.stretch_mono.injective (by
      linarith [e.stretch_right, e.stretch_mono.monotone (show x ≤ 1 from m.2.2),
        e.stretch_mono.monotone y.2.2.2])
    subst x
    let f := (e.tangle false).toTangle.target
    have u : v ∈ range f.pts := f.marked ▸
      ((e.tangle false).tangleFamily.productEnds.end_hold true 0).mem.mp m.1
    obtain ⟨j, rfl⟩ := u
    exact ⟨j, rfl, e.intoClosure_inj true ((w j).symm.trans eq)⟩
  · rintro ⟨j, a, rfl⟩; rw [← a]; exact w j

end PairedPlanarTangles

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b : BoundaryDegree} {p q : Boundary}

lemma depth_nonneg {t x} (ht : t ∈ band) (hx : x ∈ band) :
    0 ≤ depth t x := by
  exact mul_nonneg (by linarith [hx.2]) (by nlinarith [ht.1, ht.2])

lemma depth_pos {t x} (ht : t ∈ basin) (hx : x < 1) :
    0 < depth t x := by
  exact mul_pos (by linarith) (by nlinarith [ht.1, ht.2])

namespace PairedPlanarTangles

variable (e : PairedPlanarTangles p q)

def foldingMap (z : SpaceTime) : SpaceTime :=
  let d := e.fold.fold (z.1, z.2.1)
  (d.1, d.2, z.2.2)

lemma foldingMap_cd : ContDiff ℝ ∞ e.foldingMap := by
  have c : ContDiff ℝ ∞ (fun z : SpaceTime => e.fold.fold (z.1, z.2.1)) :=
    e.fold.fold_cd.comp (by fun_prop)
  exact c.fst.prodMk (c.snd.prodMk contDiff_snd.snd)

lemma foldingMap_D (z u : SpaceTime) :
    fderiv ℝ e.foldingMap z u =
      let d := fderiv ℝ e.fold.fold (z.1, z.2.1) (u.1, u.2.1)
      (d.1, d.2, u.2.2) := by

  have a := hasFDerivAt_id (𝕜 := ℝ) z
  have d := ((e.fold.fold_cd.differentiable (by simp)) _).hasFDerivAt.comp z
    (a.fst.prodMk a.snd.fst)
  exact DFunLike.congr_fun (d.fst.prodMk (d.snd.prodMk a.snd.snd)).fderiv u

lemma foldingMap_rank {z : SpaceTime} (ht : z.1 ∈ basin) (hx : z.2.1 < 1) :
    Surjective (fderiv ℝ e.foldingMap z) := by
  rintro ⟨r, w, v⟩
  obtain ⟨⟨a, b⟩, k⟩ := e.fold.rank _ _ ht hx (r, w)
  exact ⟨(a, b, v), by rw [foldingMap_D]; dsimp only; rw [k]⟩

def pullback (s : ConormalField SpaceTime) := MovieMap.pullback e.foldingMap s

lemma pullback_maps {s : ConormalField SpaceTime} :
    MapsTo e.foldingMap (MovieMap.support (e.pullback s)) (MovieMap.support s) :=
  fun _ => follow_support rfl

variable {e} {s : ConormalField SpaceTime} {n : ℕ} (c : DiskFilling e.link extendedRectangle s n)

lemma pullback_locallyRegular (c : DiskFilling e.link extendedRectangle s n)
    {z : SpaceTime} (ht : z.1 ∈ basin) (hx : z.2.1 < 1) :
    Generators.RegularAt (e.pullback s) z := by
  intro i
  refine etch_regularAt (f := fun _ => e.foldingMap)
    (smoothNear_of_contDiff (e.foldingMap_cd.comp contDiff_snd)) (c.regular i (e.foldingMap z)) ?_
  filter_upwards [
    continuousAt_snd.fst.eventually (isOpen_Ioo.mem_nhds ht),
    continuousAt_snd.snd.fst.eventually (gt_mem_nhds hx)] with u ut ux
  exact ⟨rfl, fun m => (c.regular.rank m).comp (e.foldingMap_rank ut ux)⟩

def SupportPullsBack (e : PairedPlanarTangles p q) (s : ConormalField SpaceTime) (z : SpaceTime) :=
  e.foldingMap z ∈ MovieMap.support s → z ∈ MovieMap.support (e.pullback s)

lemma width_abs {t x} (ht : t ∈ band) (hx : x ≤ 1) :
    |e.fold.width t x| ≤ 2-x := by
  have l := e.fold.mono_t hx ht.1
  have r := e.fold.mono_t hx ht.2
  have a : e.fold.width (-1) x = x-2 := congrArg Prod.snd (e.fold.fold_bot x)
  have b : e.fold.width 1 x = 2-x := congrArg Prod.snd (e.fold.fold_top x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include c in
lemma right_hasLocalDefiningJet {t x} (ht : t ∈ band) (hx : x ≤ 1)
    (d : depth t x ≤ 1/8)
    (l : e.fold.bar ≤ x) (v : TransversePlane) :
    e.pullback s (t, x, v) = cornerFrame p q true (t, x, v) ∧
      e.SupportPullsBack s (t, x, v) := by
  let z := (t, x, v)
  have a := e.plate (w := e.fold.width t x)
    (by linarith [width_abs (e := e) ht hx])
  have eq (u : SpaceTime) :
      s (e.foldingMap z) u = q.ends.field v u.2.2 := by
    rw [c.collar (e.foldingMap z) d]
    change e.link (e.fold.width t x, v) _ = _
    rw [a]; rfl
  have k (u : SpaceTime) : e.pullback s z u = q.ends.field v u.2.2 := by
    change s (e.foldingMap z) (fderiv ℝ e.foldingMap z u) = _
    rw [eq, foldingMap_D]

  refine ⟨ContinuousLinearMap.ext k, ?_⟩
  intro m r
  exact m (ContinuousLinearMap.ext fun u =>
    (eq u).trans ((k u).symm.trans (DFunLike.congr_fun r u)))

lemma slot_coord {b : Bool} {z : SpaceTime}
    (l : 1/2 < endpt b * z.1) (h : z.2.1 < e.fold.bar) :
    (e.foldingMap z).2 = (shiftFromCenter b z.2.1, z.2.2) := by
  refine Prod.ext ?_ rfl
  change e.fold.width _ _ = shiftFromCenter _ _
  cases b
  · change 1/2 < -1*z.1 at l
    rw [e.fold.collar_bot h.le (by linarith)]
    simp [shiftFromCenter, endpt]
  · change 1/2 < 1*z.1 at l
    rw [e.fold.collar_top h.le (by linarith)]
    simp [shiftFromCenter, endpt]

lemma slot_undo {b : Bool} {z : SpaceTime}
    (l : 1/2 < endpt b * z.1) (h : z.2.1 < e.fold.bar) :
    insertHalf b (e.foldingMap z).2 = z.2 ∧
    ∀ u, insertDerivative b (fderiv ℝ e.foldingMap z u).2 = u.2 := by
  have eq : insertHalf b ∘ (fun z => (e.foldingMap z).2) =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [
      (continuousAt_const.mul continuousAt_fst).eventually (lt_mem_nhds l),
      continuousAt_snd.fst.eventually (gt_mem_nhds h)] with u m n

    rw [Function.comp_apply, slot_coord (b := b) m n, insertHalf]
    simp only [shiftToCenter_shiftFromCenter]
  refine ⟨eq.self_of_nhds, fun u => ?_⟩
  have j := (insertHalf_der b _).comp z
    (((e.foldingMap_cd.differentiable (by simp)) z).hasFDerivAt.snd)
  have snd := (hasFDerivAt_id (𝕜 := ℝ) z).snd
  exact DFunLike.congr_fun (j.unique (snd.congr_of_eventuallyEq eq)) u

include c

lemma hor_hasLocalDefiningJet {b : Bool} {t x} (ht : t ∈ band) (hx : x ≤ 1)
    (d : depth t x ≤ 1/8)
    (l : 1/2 < endpt b * t) (v : TransversePlane) :
    e.pullback s (t, x, v) = productRegion (e.tangle b).field (t, x, v) ∧
      e.SupportPullsBack s (t, x, v) := by
  rcases lt_or_ge x e.fold.bar with h|h
  swap
  · obtain ⟨j, k⟩ := right_hasLocalDefiningJet c ht hx d h v
    refine ⟨j.trans ?_, k⟩
    apply ContinuousLinearMap.ext; intro u; change _ = (e.tangle b).field (x, v) u.2
    rw [e.right_collar b x h]; rfl
  let z := (t, x, v)
  have w : -1 < endpt b * (e.foldingMap z).2.1 := by
    rw [slot_coord (b := b) (z := z) l h]
    change -1 < endpt b * shiftFromCenter b x
    cases b <;> simp [endpt, shiftFromCenter] <;> linarith
  obtain ⟨j, k⟩ := slot_undo (b := b) (z := z) l h

  have eq (u : SpaceTime) :
      s (e.foldingMap z) u = (e.tangle b).field z.2 (insertDerivative b u.2) := by
    rw [c.collar (e.foldingMap z) d]
    change e.link (e.foldingMap z).2 _ = _
    rw [show e.link (e.foldingMap z).2 = e.half b (e.foldingMap z).2 from e.hit b w _, half, j]
    rfl
  have r (u : SpaceTime) : e.pullback s z u = (e.tangle b).field z.2 u.2 := by
    change s (e.foldingMap z) (fderiv ℝ e.foldingMap z u) = _
    rw [eq, k]
  refine ⟨ContinuousLinearMap.ext r, ?_⟩
  intro m n
  exact m (ContinuousLinearMap.ext fun u => (eq u).trans
    ((r (0, insertDerivative b u.2)).symm.trans (DFunLike.congr_fun n (0, insertDerivative b u.2))))

lemma hasLocalDefiningJet {t x} (ht : t ∈ band) (hx : x ∈ band) (v : TransversePlane) :
    e.SupportPullsBack s (t, x, v) := by
  rcases hx.2.eq_or_lt with ex|lx
  · subst x
    exact (right_hasLocalDefiningJet c ht le_rfl (by norm_num [depth]) e.fold.hi.le v).2
  rcases ht.1.eq_or_lt with et|lt
  · subst t
    exact (hor_hasLocalDefiningJet (b := false) c ht hx.2 (by norm_num [depth])
      (by norm_num [endpt]) v).2
  rcases ht.2.eq_or_lt with et|ut
  · subst t
    exact (hor_hasLocalDefiningJet (b := true) c ht hx.2 (by norm_num [depth])
      (by norm_num [endpt]) v).2
  intro m
  exact surj_ne ((c.regular.rank m).comp (e.foldingMap_rank ⟨lt, ut⟩ lx))

def foldedSupport (e : PairedPlanarTangles p q) (s : ConormalField SpaceTime) :=
  closedBox ∩ e.foldingMap ⁻¹' CapSupport s

lemma foldedSupport_compact : IsCompact (e.foldedSupport s) := by
  let K := (fun z : SpaceTime => z.2.2) '' CapSupport s
  have k : IsCompact K := c.compact.image (by fun_prop)
  have p : IsClosed closedBox :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_Icc.preimage continuous_snd.fst)
  exact (isCompact_Icc.prod (isCompact_Icc.prod k)).of_isClosed_subset
    (p.inter (c.compact.isClosed.preimage e.foldingMap_cd.continuous))
    (fun z m => ⟨m.1.1, m.1.2, ⟨e.foldingMap z, m.2, rfl⟩⟩)

lemma foldedSupport_eq : e.foldedSupport s = MovieMap.support (e.pullback s) ∩ closedBox := by
  ext z
  exact ⟨fun m => ⟨hasLocalDefiningJet c m.1.1 m.1.2 _ m.2.1, m.1⟩,
    fun m => ⟨m.2, e.pullback_maps m.1, depth_nonneg m.2.1 m.2.2⟩⟩

lemma foldedSupport_left {t v} (m : (t, -1, v) ∈ e.foldedSupport s) : False := by
  obtain ⟨l, w, _⟩ := c.bound _ m.2.1
  have r : (e.fold.fold (t, -1)).1 ≤ 1 := l
  have u : (e.fold.fold (t, -1)).2 ∈ Ioo (-3) 3 := w.1
  rw [e.fold.fold_left] at r u
  change 2*(1-t^2) ≤ 1 at r
  change -3 < 3*clampTime t ∧ 3*clampTime t < 3 at u

  rcases le_or_gt (1/2) t with a|a
  · rw [clampTime_top a] at u; linarith
  rcases le_or_gt t (-1/2) with b|b
  · rw [clampTime_bot b] at u; linarith
  nlinarith

lemma foldedSupport_bij : BijOn e.foldingMap (e.foldedSupport s) (CapSupport s) := by
  refine ⟨fun _ m => m.2, ?_, ?_⟩
  · rintro ⟨t, x, v⟩ m ⟨t', x', v'⟩ m' j
    have k : e.fold.fold (t, x) = e.fold.fold (t', x') :=
      congrArg (fun z => (z.1, z.2.1)) j
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.fold.fold_inj m.1 m'.1 k)
    have : v = v' := congrArg (fun z => z.2.2) j
    rw [this]
  · rintro ⟨r, w, v⟩ m
    obtain ⟨l, b, _⟩ := c.bound _ m.1
    obtain ⟨⟨t, x⟩, a, d⟩ := e.fold.covers (r := r) ⟨m.2, l⟩ (w := w)
      (Ioo_subset_Icc_self b.1)
    have k : e.foldingMap (t,x,v) = (r,w,v) := by simp [foldingMap,d]
    exact ⟨(t, x, v), ⟨a, by rwa [mem_preimage, k]⟩, k⟩

lemma box : SpanningMovie (e.tangle false) (e.tangle true) (e.pullback s) := by
  refine ⟨fun _ t x => pullback_locallyRegular c t x.2, ?_, ?_, ?_⟩

  · intro z _ _ m
    obtain ⟨_, b, k⟩ := c.bound _ (e.pullback_maps m)
    exact mem_openDisk_of_extendedRectangle (v := (e.foldingMap z).2) b k
  · intro b
    have l : (1:ℝ)/2 < endpt b * endpt b := by cases b <;> norm_num [endpt]
    have d : (15:ℝ)/16 < endpt b ^ 2 := by cases b <;> norm_num [endpt]
    filter_upwards [
      (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds l),
      (continuousAt_id.pow 2).eventually (lt_mem_nhds d)] with t lt dt ht x hx v
    rw [show endTangle (e.tangle false) (e.tangle true) b = e.tangle b by cases b <;> rfl]
    exact (hor_hasLocalDefiningJet c ht hx.2 (by
      change 15/16 < t^2 at dt
      unfold depth; nlinarith [hx.1, hx.2]) lt v).1
  · rintro (_|_)
    · have n : -1 ∉ (fun z : SpaceTime => z.2.1) '' e.foldedSupport s := by
        rintro ⟨⟨t, x, v⟩, m, h⟩; change x = -1 at h
        subst x; exact foldedSupport_left c m
      filter_upwards [((foldedSupport_compact c).image (by fun_prop)).isClosed.isOpen_compl.mem_nhds
          n]
        with x nx hx t ht v
      have w : (t, x, v) ∉ MovieMap.support (e.pullback s) := fun m =>
        nx ⟨_, (show (t, x, v) ∈ e.foldedSupport s by rw [foldedSupport_eq c]; exact ⟨m, ht, hx⟩), rfl⟩
      rw [off_support.mp w]; symm
      have pv : v ∉ MovieMap.support p.ends.field := by rw [vacant_mark e.empty]; exact id

      apply ContinuousLinearMap.ext; intro u
      change p.ends.field v u.2.2 = 0
      rw [off_support.mp pv]; rfl
    · filter_upwards [lt_mem_nhds e.fold.hi, lt_mem_nhds (show (7 : ℝ)/8 < 1 by norm_num)]
        with x bx l hx t ht v
      change e.fold.bar < x at bx
      change 7/8 < x at l
      exact (right_hasLocalDefiningJet c ht hx.2 (by
        unfold depth; nlinarith [hx.2, sq_nonneg t,
          mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg t)]) bx.le v).1

end PairedPlanarTangles

/-- Every point connects to a face of the movie box. -/
def MeetsBoundary (S : Set SpaceTime) :=
  ∀ x ∈ S, ∃ K ⊆ S, IsPreconnected K ∧ x ∈ K ∧
    ∃ y ∈ K, y ∉ core (-1) 1 (-1) 1

lemma area_take {X Y : Tangle A B} (m : Movie X Y) :
    area m.wall full = MovieMap.support m.field ∩ closedBox := by
  ext
  exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

lemma boundaryDetermined_meetsBoundary {X Y : Tangle A B} {m : Movie X Y}
    (h : MeetsBoundary (MovieMap.support m.field ∩ closedBox)) : m.BoundaryDetermined := by
  unfold Movie.BoundaryDetermined BoundaryDetermined
  rw [area_take]
  intro f g df dg eq x mx
  obtain ⟨K, k, t, xk, y, yk, n⟩ := h x mx
  have step {f : SpaceTime → Bool} (d : ContinuousOn f (MovieMap.support m.field ∩ closedBox)) :
      f x = f y :=
    (t.image _ (d.mono k)).subsingleton ⟨_, xk, rfl⟩ ⟨_, yk, rfl⟩
  rw [step df, step dg]
  exact eq ⟨k yk, n⟩

lemma degree_counts {X Y : Tangle A B} {m : Movie X Y} {n : ℤ}
    (h : Topology.AlexanderSpanier.HasEuler (MovieMap.support m.field ∩ closedBox : Set SpaceTime) n) :
    m.degree = boundaryCard A B - n := by
  unfold Movie.degree degree; rw [area_take, h.2]

namespace PairedPlanarTangles

lemma foldedSupport_disc {e : PairedPlanarTangles p q} {s : ConormalField SpaceTime} {n : ℕ}
    (c : DiskFilling e.link extendedRectangle s n) :
    Topology.AlexanderSpanier.HasEuler (e.foldedSupport s) n ∧ MeetsBoundary
      (e.foldedSupport s) := by
  have := isCompact_iff_compactSpace.mp (foldedSupport_compact c)
  let f : e.foldedSupport s ≃ₜ CapSupport s :=
    Continuous.homeoOfEquivCompactToT2 (f := (foldedSupport_bij c).equiv _)
      ((e.foldingMap_cd.continuous.comp continuous_subtype_val).subtype_mk _)
  refine ⟨Topology.AlexanderSpanier.hasEuler_homeomorph f.symm c.counts, ?_⟩
  intro x mx
  obtain ⟨K, k, t, l, y, m, z⟩ := c.reach _ (f ⟨x, mx⟩).2
  let g := f.symm ∘ inclusion k
  have := isPreconnected_iff_preconnectedSpace.mp t
  refine ⟨range (Subtype.val ∘ g), range_subset_iff.mpr (fun a => (g a).2),
    isPreconnected_range (continuous_subtype_val.comp
      (f.symm.continuous.comp (continuous_inclusion k))),
    ⟨⟨_, l⟩, congrArg Subtype.val (f.left_inv ⟨x, mx⟩)⟩, _, ⟨⟨y, m⟩, rfl⟩, ?_⟩
  let u := (g ⟨y, m⟩).val
  change u ∉ _
  have j : e.foldingMap u = y := congrArg Subtype.val (f.right_inv ⟨y, k m⟩)
  have j0 : depth u.1 u.2.1 = 0 :=
    (congrArg Prod.fst j).trans z
  exact fun h => (depth_pos h.1 h.2.2).ne' j0

lemma disk (e : PairedPlanarTangles p q) :
    ∃ (m : BasedMovie (e.tangle false) (e.tangle true)) (n : ℕ), m.BoundaryDetermined ∧
      m.degree = boundaryCard p.boundary q.boundary - n ∧
      Nat.card C(MovieMap.support e.link, Bool) = 2 ^ n := by
  obtain ⟨s, n, c⟩ := e.fill
  obtain ⟨m, j⟩ := (box c).roll
  have k : MovieMap.support m.field ∩ closedBox = e.foldedSupport s := by
    rw [foldedSupport_eq c]
    ext z
    rw [mem_inter_iff, MovieMap.mem_support, mem_inter_iff, MovieMap.mem_support]
    by_cases p : z ∈ closedBox
    · rw [j p]
    · simp [p]
  obtain ⟨d, r⟩ := foldedSupport_disc c
  rw [← k] at d r
  exact ⟨m, n, boundaryDetermined_meetsBoundary r, degree_counts d, c.colors⟩

end PairedPlanarTangles

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam

lemma PairedPlanarTangles.drape (e : PairedPlanarTangles p q)
    {x y} (h : RepresentsColorings (e.tangle false).toTangle x)
    (k : RepresentsColorings (e.tangle true).toTangle y) :
    Nonempty (x.diagram.CompatiblePair y.diagram Bool ≃ C(MovieMap.support e.link, Bool)) := by
  obtain ⟨u, p₁⟩ := h
  obtain ⟨v, p₂⟩ := k
  have eq (i : x.BinaryColoring) (j : y.BinaryColoring) :
      SameEnds i j ↔ ∀ a, u i (rightEndpoint _ a) = v j (rightEndpoint _ a) := by
    rw [WebSector.aligned_iff, (p₁ i).1, (p₁ i).2, (p₂ j).1, (p₂ j).2,
      List.ofFn_injective.eq_iff, List.ofFn_injective.eq_iff]
    have : IsEmpty (Fin p.boundary.n) := e.empty.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    rw [and_iff_right (Subsingleton.elim ..), funext_iff]
  let := compact_tangleSupport (e.tangle false).toTangle
  let := compact_tangleSupport (e.tangle true).toTangle
  choose f l r using fun t : x.diagram.CompatiblePair y.diagram Bool =>
    e.unionAlongBoundary.sew (u t.source) (v t.target) ((eq ..).mp ⟨t.left_eq, t.right_eq⟩)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩

  · intro s t g
    exact CompatiblePair.ext_of_eq (u.injective (by rw [← l, ← l, g]))
      (v.injective (by rw [← r, ← r, g]))
  · intro g
    obtain ⟨i, a⟩ := u.surjective (g.comp (e.intoClosure false))
    obtain ⟨j, b⟩ := v.surjective (g.comp (e.intoClosure true))
    have w : SameEnds i j := (eq i j).mpr fun z => by
      rw [a, b, ContinuousMap.comp_apply, ContinuousMap.comp_apply, e.unionAlongBoundary.weld_eq]
    exact ⟨⟨i, j, w.1, w.2⟩, e.unionAlongBoundary.ext ((l _).trans a) ((r _).trans b)⟩

abbrev CircleBasis (x y : Web a b) (I : Type) := (x.diagram.pairSystem y.diagram).Coordinates I

def minDegree (a b : BoundaryDegree) (I : Type) [Fintype I] : ℤ :=
  Fintype.card (BoundaryEnds a b) - (Fintype.card I : ℤ)

lemma boundaryArity_eq_card (A B : OrientedBoundary) :
    boundaryCard A B = Fintype.card (BoundaryEnds (ResolutionCube.rowModel.degree A)
        (ResolutionCube.rowModel.degree B)) := by
  let f (m n) : ℤ := Fintype.card ((Diagram.boundary m).incoming ⊕ (Diagram.boundary n).outgoing)
  change f A.n B.n = f (ResolutionCube.rowModel.degree A).size
    (ResolutionCube.rowModel.degree B).size
  rw [boundary_size, boundary_size]

lemma circleBasis {X Y : MovieMap.BasedTangle p q}
    (l : p.boundary.n = 0)
    (a : PlanarFramed X.toTangle) (b : PlanarFramed Y.toTangle)
    {x y} (h : RepresentsColorings X.toTangle x) (k : RepresentsColorings Y.toTangle y)
    {I : Type} [Fintype I] (S : CircleBasis x y I) :
    ∃ m : BasedMovie X Y, m.BoundaryDetermined ∧
      m.degree = minDegree (ResolutionCube.rowModel.degree p.boundary)
        (ResolutionCube.rowModel.degree q.boundary) I := by

  obtain ⟨e,j⟩ := pairedPlanarTangles (endTangle X Y) l (by rintro (_|_); exact a; exact b)
  have r : e.tangle false = X := congrFun j false
  have t : e.tangle true = Y := congrFun j true
  subst X; subst Y
  obtain ⟨d⟩ := e.drape h k
  let w : (I → Bool) ≃ C(MovieMap.support e.link, Bool) :=
    Equiv.trans (S.equiv Bool) d
  obtain ⟨m, n, b, f, c⟩ := e.disk
  rw [← Nat.card_congr w, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card, Nat.pow_right_inj (by decide)] at c
  exact ⟨m, b, by rw [f, ← c, boundaryArity_eq_card]; rfl⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
