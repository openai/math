import OAI.Geometry.Manifold.Collars.SquareCoordinates
import OAI.Geometry.Skein.CouponArray.LittleDiskIsotopies

/-!
Axial placements and a positive frame give an isotopy of the horizontal unit.
-/

/-! Axial standard placements. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

abbrev HeightPartition := OrderedTuple (LittleDisk ℝ)

variable {n : ℕ}

def subdivisionPoint (j : Fin (n+1)) : ℝ := -1 + (2*j.val)/n

lemma tick_mono : StrictMono (subdivisionPoint (n := n)) := by
  cases n with
  | zero => exact fun _ _ h => (h.ne (Subsingleton.elim (α := Fin 1) ..)).elim
  | succ n =>
    intro i j h
    unfold subdivisionPoint
    have h' : (i.val : ℝ) < j.val := by exact_mod_cast h
    gcongr

lemma tick_zero (n : ℕ) : subdivisionPoint (0 : Fin (n+1)) = -1 := by simp [subdivisionPoint]

lemma tick_last (h : 0 < n) : subdivisionPoint (Fin.last n) = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold subdivisionPoint
  rw [Fin.val_last, mul_div_cancel_right₀ _ this]
  norm_num

def subdivisionInterval (i : Fin n) : LittleDisk ℝ :=
  LittleDisk.interval
    ((tick_zero n).symm.trans_le (tick_mono.monotone (Fin.zero_le i.castSucc)))
    ((tick_mono.monotone (Fin.le_last i.succ)).trans_eq (tick_last i.pos))
    (tick_mono (by simp))

lemma subdivisionInterval_lo (i : Fin n) :
    (subdivisionInterval i).lo = subdivisionPoint i.castSucc := LittleDisk.lo_interval ..

lemma subdivisionInterval_hi (i : Fin n) :
    (subdivisionInterval i).hi = subdivisionPoint i.succ := LittleDisk.hi_interval ..

def uniformPartition (n : ℕ) : HeightPartition n where
  get := subdivisionInterval
  ordered := by
    intro i j h
    change (subdivisionInterval i).hi ≤ (subdivisionInterval j).lo
    rw [subdivisionInterval_hi, subdivisionInterval_lo]
    exact tick_mono.monotone h

/-- Axial in y. -/
def OnAxis (a : Diagram.LittleDisks (Fin n)) :=
  (∀ i, (a.get i).c 1 = 0) ∧
    ∀ {i j}, i < j → ∀ x ∈ (a.get i).closedBall, ∀ y ∈ (a.get j).closedBall, x 0 < y 0

variable (v : HeightPartition n) (t : Ioo (0 : ℝ) 1)

lemma axial_lt {i j} (h : i < j)
    (x) (hx : x ∈ (Manifold.Collars.SquareCoordinates.disk (v.get i) t).closedBall)
    (y) (hy : y ∈ (Manifold.Collars.SquareCoordinates.disk (v.get j) t).closedBall) :
    x 0 < y 0 := by
  have l := Manifold.Collars.SquareCoordinates.disk_gap _ _ x hx
  have r := Manifold.Collars.SquareCoordinates.disk_gap _ _ y hy
  rw [Homothety.openBall_real] at l r
  have : 2*x 0 < 2*y 0 := lt_trans (l.2.trans_le (v.ordered h)) r.1
  linarith

def axialOf : Diagram.LittleDisks (Fin n) where
  get i := Manifold.Collars.SquareCoordinates.disk (v.get i) t
  separated := fun _ _ h => disjoint_left.mpr fun x l r =>
    h.lt_or_gt.elim (fun e => lt_irrefl _ (axial_lt v t e x l x r))
      (fun e => lt_irrefl _ (axial_lt v t e x r x l))

lemma axialOf_onAxis : OnAxis (axialOf v t) :=
  ⟨fun _ => Manifold.SupportedIsotopy.axes_symm_one _ _, axial_lt v t⟩

def axial (n : ℕ) : Diagram.LittleDisks (Fin n) :=
  axialOf (uniformPartition n) ⟨1/2, by constructor <;> norm_num⟩

lemma axial_onAxis (n : ℕ) : OnAxis (axial n) :=
  axialOf_onAxis ..

lemma DiskPlace.boxPlacement (d : LittleDisk Diagram.Plane) :
    SignedDisk.IsAffineDisk (DiskPlace.place d) :=
  ⟨_, _, d.pos, fun _ => rfl⟩

lemma DiskPlace.body (d : LittleDisk Diagram.Plane) (x : Manifold.Collars.planeDisk.X) :
    diskVal ((DiskPlace.place d).f x) ∈ d.closedBall :=
  openBall_subset_closedBall ((DiskPlace.mem d _).mp ⟨_, rfl⟩)

def OnAxis.axis {a : Diagram.LittleDisks (Fin 2)} (h : OnAxis a) : SignedDisk.OrderedPair where
  l := DiskPlace.place (a.get 0)
  r := DiskPlace.place (a.get 1)
  disjointRanges := (littleDiskPlacement a).disjointImages (by decide : (0 : Fin 2) ≠ 1)
  lo := DiskPlace.boxPlacement _
  hi := DiskPlace.boxPlacement _
  order x y := h.2 (by decide : (0 : Fin 2) < 1)
    _ (DiskPlace.body _ x) _ (DiskPlace.body _ y)

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

open _root_.OAI.Geometry.Skein.SignedDisk (vertical yc Ordered)

private lemma turn_vertical (v : Diagram.Plane) (hv : v ≠ 0) :
    ∃ f : Diagram.Plane →L[ℝ] Diagram.Plane, f vertical = v ∧ 0 < f.det := by
  let z : Matrix (Fin 2) (Fin 2) ℝ := !![v 1, v 0; -(v 0), v 1]
  refine ⟨(Matrix.toLpLin 2 2 z).toContinuousLinearMap, ?_, ?_⟩
  · change Matrix.toLpLin 2 2 z vertical = v
    rw [Matrix.toLpLin_apply]
    have : vertical.ofLp = Pi.single 1 (1 : ℝ) := rfl
    rw [this, Matrix.mulVec_single_one]
    ext i; fin_cases i <;> rfl
  · change 0 < LinearMap.det (Matrix.toLpLin 2 2 z)
    have e : LinearMap.det (Matrix.toLpLin 2 2 z) = z.det := by simp
    rw [e, Matrix.det_fin_two]
    have : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    change 0 < v 1 * v 1 - v 0 * -(v 0)
    nlinarith

namespace AxialIsotopy

lemma mem_support_iff (p : Configuration Manifold.Collars.planeDisk)
    (x : Manifold.Collars.planeDisk.X) :
    diskVal x ∈ support (asDiskConfig p).frame ↔ x ∈ p.sites := by
  change Diagram.extendFrame p (diskVal x) ≠ 0 ↔ x ∈ (p.sites : Set _)
  rw [show Diagram.extendFrame p (diskVal x) = p.w x from congrFun (extendFrame_val _) x,
      ← spot_support]
  rfl

variable (p : Configuration Manifold.Collars.planeDisk)

def twist (r : CompactIsotopy smoothPlane) (h : r.Within openUnitDisk) (t : ℝ) : DiskConfig where
  frame := pullFrame smoothPlane (B := smoothPlane) (r.f t) (asDiskConfig p).frame
  regular _ := (r.localDiffeoAt _ _).pull ((asDiskConfig p).regular _)
  inside x hx := by
    have k := (unitDisk_iff _).mpr ((asDiskConfig p).inside _
      ((r.localDiffeoAt _ x).supp_iff.mp hx))
    refine (unitDisk_iff _).mp (Classical.byContradiction fun e => e ?_)
    rwa [h.fixed t e] at k

lemma twist_valid (r : CompactIsotopy smoothPlane) (h : r.Within openUnitDisk) :
    DiskConfig.plot.IsPlot (fun t : Topology.Prism.interval => twist p r h t.val) :=
  Topology.AffinePlot.Admissible.isPlot (hs := Topology.Prism.interval.cell) (g := twist p r h)
    (fun z hz =>
    FiberwiseDiffeoAt.pull (P := vec ℝ) (A := smoothPlane) (B := smoothPlane)
      (F := fun z => r.f z.1 z.2) (z := z) (w := fun _ => (asDiskConfig p).frame)
      ⟨hz, (r.smoothAt _).smoothGermWithin, r.localDiffeoAt _ _⟩
      ((asDiskConfig p).regular _).family)

private def horizontalUnit : Plane := PiLp.single 2 0 1

private lemma exists_positiveFrame (x : p.sites) :
    ∃ f : Diagram.Plane →L[ℝ] Diagram.Plane,
      (asDiskConfig p).frame (diskVal x) (f vertical) = horizontalUnit ∧ 0 < f.det := by
  let e := p.atSite x x.prop
  obtain ⟨f, hf, pos⟩ := turn_vertical (e.symm horizontalUnit) (by
    rw [(map_ne_zero_iff _ e.symm.injective)]
    intro h
    exact one_ne_zero (α := ℝ) (by simpa [horizontalUnit] using congrArg (fun x => x 0) h))
  refine ⟨f, ?_, pos⟩
  have k : (asDiskConfig p).frame (diskVal x) = p.w x := congrFun (extendFrame_val _) x
  rw [k, hf, FramedPoints.w, dite_eq_left x.prop]
  exact e.apply_symm_apply _

lemma toKeys {n : ℕ} (e : Fin n ≃ p.sites)
    (b : Fin n → Manifold.Collars.planeDisk.X) (inc : StrictMono (yc ∘ b)) :
    ∃ x : VertexLabel Topology.Prism.interval, x.conf 0 = p ∧
      ∃ k : Ordered (x.conf 1), k.n = n ∧ ((x.conf 1).sites : Set _) = range b := by
  choose D hd pos using exists_positiveFrame p
  obtain ⟨r, h, g⟩ := unitDisk_move (diskVal ∘ b)
    (fun i => diskVal (e i))
    (Subtype.val_injective.comp (Injective.of_comp inc.injective))
    (Subtype.val_injective.comp (Subtype.val_injective.comp e.injective))
    (fun i => (unitDisk_iff _).mpr ((in_disk _).mp (b i).prop))
    (fun i => (unitDisk_iff _).mpr ((in_disk _).mp (e i).val.prop))
    (D ∘ e) (fun i => pos _)
  let x := VertexLabel.ofDiskConfig _ (twist_valid p r h)
  have mark (t) : (asDiskConfig (x.conf t)).frame =
      pullFrame smoothPlane (B := smoothPlane) (r.f t.val) (asDiskConfig p).frame :=
    congrArg DiskConfig.frame (VertexLabel.round _ (twist_valid p r h) t)
  have sites (y : Manifold.Collars.planeDisk.X) : y ∈ (x.conf 1).sites ↔ y ∈ range b := by
    erw [← mem_support_iff, mark, (r.localDiffeoAt ..).supp_iff]
    constructor
    · intro hy
      let z : Manifold.Collars.planeDisk.X := ⟨_, (in_disk _).mpr ((asDiskConfig p).inside _ hy)⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨z, (mem_support_iff p z).mp hy⟩
      exact ⟨i, Subtype.ext ((r.f 1).injective ((g i).1.trans (by rw [hi]; rfl)))⟩
    · rintro ⟨i, rfl⟩
      exact ((g i).1).symm ▸ (mem_support_iff p _).mpr (e i).prop
  refine ⟨x, ?_, ⟨⟨n, b, sites, inc, ?_⟩, rfl, Set.ext sites⟩⟩
  · apply asDiskConfig.injective; apply DiskConfig.ext
    rw [mark]
    change pullFrame smoothPlane (B := smoothPlane) (r.f 0) _ = _
    rw [r.start, pullFrame_id]
  · intro y hy
    obtain ⟨i, rfl⟩ := (sites y).mp hy
    have u : (x.conf 1).w (b i) vertical = horizontalUnit := by
      have k : (asDiskConfig (x.conf 1)).frame (diskVal (b i)) = _ :=
        congrFun (extendFrame_val (x.conf 1)) (b i)
      rw [← k, mark]
      change (asDiskConfig p).frame (r.f 1 ((diskVal ∘ b) i))
        (derivAt smoothPlane smoothPlane (r.f 1) ((diskVal ∘ b) i) vertical) = _
      rw [(g i).1, (g i).2]; exact hd _
    rw [FramedPoints.w, dite_eq_left hy] at u
    have z : ((x.conf 1).atSite (b i) hy) vertical = horizontalUnit := u
    simp [z, horizontalUnit]

end AxialIsotopy

lemma exists_axial_isotopy (p : Configuration Manifold.Collars.planeDisk) :
    ∃ x : VertexLabel Topology.Prism.interval, ∃ k : SignedDisk.OrderedConfig,
      x.conf 0 = p ∧ x.conf 1 = k.config ∧
      ∀ y ∈ k.config.sites, diskVal y 1 = 0 := by
  let n := Fintype.card p.sites
  let b (i : Fin n) : Manifold.Collars.planeDisk.X :=
    ⟨((axial n).get i).c, (in_disk _).mpr ((unitDisk_iff _).mp (center_mem_openUnitDisk _))⟩
  have inc : StrictMono (yc ∘ b) :=
    fun {_ _} h => (axial_onAxis n).2 h _ (Homothety.center _) _ (Homothety.center _)
  obtain ⟨x, l, k, _, r⟩ := AxialIsotopy.toKeys p (Fintype.equivFin p.sites).symm b inc
  refine ⟨x, ⟨_, k⟩, l, rfl, fun y h => ?_⟩
  obtain ⟨i, rfl⟩ := r.subset h
  exact (axial_onAxis n).1 i

end

end OAI.Geometry.Skein.CouponArray.Diagram
