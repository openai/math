import OAI.Geometry.ExoticSphere.PlanarTrace.PlanarReplacement

/-!
A paired strand with one local slot admits flat, crossing and twisted configurations beside an
optional through strand.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

abbrev SmallRadius (r : ℝ) := 0 < r ∧ r < 1/2

structure PairedLanes where
  auxiliaryDirection : Option Bool
  r : ℝ
  smallRadius : SmallRadius r

namespace PairedLanes

abbrev pair {r : ℝ} (h : SmallRadius r) : PairedLanes := ⟨none, r, h⟩

abbrev trio (p : Bool) {r : ℝ} (h : SmallRadius r) : PairedLanes := ⟨some p, r, h⟩

def centerY : Option Bool → Bool → ℝ
  | none,_ => 0
  | some _,false => -1/2
  | some _,true => 1/2

variable (c : PairedLanes)

abbrev y (s) := centerY c.auxiliaryDirection s

def laneCoord (s) (k : Fin 2) := c.y s + c.r * strandY k

lemma half (s) : |c.y s| ≤ 1/2 := by
  unfold y
  cases c.auxiliaryDirection <;> cases s <;> norm_num [centerY]

abbrev OptionalStrand := {p // c.auxiliaryDirection = some p}

abbrev StrandIndex := Fin 2 ⊕ c.OptionalStrand

def strandHeight : Bool → c.StrandIndex → ℝ := fun s => Sum.elim (c.laneCoord s) (fun _ => 0)

def size : PairedLanes → ℕ
  | ⟨none,_,_⟩ => 2
  | ⟨some _,_,_⟩ => 3

def ordering : (c : PairedLanes) → Bool → Fin c.size → c.StrandIndex
  | ⟨none,_,_⟩, _ => .inl
  | ⟨some p,_,_⟩, false => ![.inl 0, .inl 1, .inr ⟨p,rfl⟩]
  | ⟨some p,_,_⟩, true => ![.inr ⟨p,rfl⟩, .inl 0, .inl 1]

lemma ordering_surj (s) : Surjective (c.ordering s) := by
  rcases c with ⟨_|p,r,h⟩
  · rintro (k|⟨_,e⟩)
    · exact ⟨k, rfl⟩
    cases e
  cases s
  · rintro (k | ⟨_,e⟩)
    · fin_cases k; exact ⟨(0 : Fin 3), rfl⟩; exact ⟨(1 : Fin 3), rfl⟩
    cases e; exact ⟨(2 : Fin 3), rfl⟩
  · rintro (k | ⟨_,e⟩)
    · fin_cases k; exact ⟨(1 : Fin 3), rfl⟩; exact ⟨(2 : Fin 3), rfl⟩
    cases e; exact ⟨(0 : Fin 3), rfl⟩

lemma height_mono (s) : StrictMono (c.strandHeight s ∘ c.ordering s) := by
  rcases c with ⟨_|p,r,h⟩
  · change StrictMono (fun k : Fin 2 => _ + _ * _)
    exact fun _ _ i => add_lt_add_right (mul_lt_mul_of_pos_left (doubleBoundary.y_strict i) h.1) _
  cases s <;> intro i j n <;> change Fin 3 at i j <;> fin_cases i <;> fin_cases j <;>
    try contradiction
  all_goals
    simp [strandHeight, ordering, size, laneCoord, y, centerY, strandY]
    linarith [h.1, h.2]

lemma drop (s) (a : c.StrandIndex) : |c.strandHeight s a| < 1 := by
  rcases a with k|a
  · change |_ + _ * _| < _
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_of_pos c.smallRadius.1]
    linarith [c.half s,mul_lt_of_lt_one_right c.smallRadius.1 (show |strandY k| < 1 from doubleBoundary.abs_y k),
      c.smallRadius.2]
  norm_num [strandHeight]

lemma drop_inj (s) : Injective (c.strandHeight s) :=
  fun _ _ h => by
    rename_i i j
    obtain ⟨_, rfl⟩ := c.ordering_surj s i
    obtain ⟨_, rfl⟩ := c.ordering_surj s j
    exact congrArg _ ((c.height_mono s).injective h)

def direction : c.StrandIndex → Bool := Sum.elim (fun _ => true) Subtype.val

def endpointFrame : c.StrandIndex → Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  Sum.elim (fun _ => scaledAxis true (inv_pos.mpr c.smallRadius.1))
    (fun p => Boundary.signedFrame p.val)

lemma endpointFrame_vertical (a : c.StrandIndex) :
    0 < c.endpointFrame a SignedDisk.vertical 0 ∧ c.endpointFrame a SignedDisk.vertical 1 = 0 := by
  rcases a with k|p
  · exact batonScale_bb _ (inv_pos.mpr c.smallRadius.1)
  simp [endpointFrame, Boundary.signedFrame_vertical, firstUnit, zip2_fst, zip2_snd]

def boundary (s : Bool) : Boundary :=
  Boundary.make (c.strandHeight s ∘ c.ordering s) (fun _ => c.drop ..) (c.height_mono s)
    (c.endpointFrame ∘ c.ordering s) (fun _ => c.endpointFrame_vertical _)

lemma frame (s i) : (c.boundary s).frame i = c.endpointFrame (c.ordering s i) :=
  Boundary.make_frame ..

lemma sign (s i) : (c.boundary s).plus i = c.direction (c.ordering s i) := by
  have h := (c.boundary s).frame_dir i
  rw [frame] at h
  revert h
  generalize (c.boundary s).plus i = v, c.ordering s i = a
  rcases a with k|⟨p,_⟩
  · cases v <;> simp [direction, endpointFrame, scaledAxis_apply, Boundary.signedFrame_apply, firstUnit, zip2_fst, zip2_snd]
    exact c.smallRadius.1.le
  cases v <;> cases p <;>
    norm_num [direction, endpointFrame, Boundary.signedFrame_apply, firstUnit, zip2_fst, zip2_snd]

lemma signs (s) : (c.boundary s).signs = List.ofFn (c.direction ∘ c.ordering s) :=
  congrArg List.ofFn (funext (c.sign s))

abbrev boundaryOrder := c.boundary false

def port : Ends := ⟨c.boundaryOrder, c.boundary true⟩

variable {r : ℝ}

lemma pair_signs (h : SmallRadius r) : (pair h).boundaryOrder.signs = [true, true] :=
  (pair h).signs false

lemma trio_signs (p) (h : SmallRadius r) : (trio p h).boundaryOrder.signs = [true, true, p] :=
  (trio p h).signs false

lemma mem_boundary_iff (s) (x : Solid) :
    x ∈ TangleCategory.support (c.boundary s).line ↔ ∃ a, x.1.2 = c.strandHeight s a ∧ x.2 = 0 := by
  rw [Boundary.line_iff, (c.ordering_surj s).exists]
  rfl

lemma boundaryMatching {w : BarrelFrame}
    (n : ∀ x ∈ rim, RegularFrameAt ambientSpace w x)
    (covers : ∀ x ∈ rim, x ∈ TangleCategory.support w →
      ∃ s a, axisCoord x = PlanarTrace.sign s ∧ x.1.2 = c.strandHeight s a ∧ x.2 = 0)
    (frame : ∀ s a, ∀ᶠ t in 𝓝 (PlanarTrace.sign s), ∀ v : Solid,
      w ((t, c.strandHeight s a), 0) v = c.endpointFrame a (normalCoords v)) :
    BoundaryGerm c.port w := by
  refine boundaryMatching_of_endpoints n ?_ ?_
  · intro x i h
    obtain ⟨s, a, u, v, j⟩ := covers x i h
    obtain ⟨k, rfl⟩ := c.ordering_surj s a
    refine ⟨s, ?_⟩
    cases s <;> exact ⟨k, Prod.ext (Prod.ext u.symm v.symm) j.symm⟩
  have p (s i) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), ∀ v : Solid,
      w ((t, (c.boundary s).y i), 0) v = (c.boundary s).frame i (normalCoords v) := by
    rw [c.frame]
    exact frame ..
  rintro (_ | _)
  · exact p false
  exact p true

def inset : Inset where
  f x := ((axisCoord x/2, c.y false + c.r * x.1.2), c.r * x.2)
  pos := by
    have a :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun x => x/2) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simp)
    have b :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun x => c.y false + c.r * x) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simp [c.smallRadius.1])
    have d :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun x => c.r * x) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simp [c.smallRadius.1])
    intro x _
    rw [xyz_eq, xyWind_eq]
    exact ((a.leftProd b).leftProd d).pointwise x
  inj := by
    rintro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _
    intro h
    obtain ⟨i, j⟩ := Prod.mk.inj h
    obtain ⟨k, l⟩ := Prod.mk.inj i
    have mono : ∀ {x y : ℝ}, x/2 = y/2 → x = y := by intro x y e; linarith only [e]
    exact Prod.ext (Prod.ext (mono k)
      (mul_left_cancel₀ c.smallRadius.1.ne' (add_left_cancel l))) (mul_left_cancel₀ c.smallRadius.1.ne' j)

lemma inside : c.inset.area ⊆ bore := by
  rintro _ ⟨x, ⟨a, b⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · change |axisCoord x / 2| < _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [show normalCoords (c.inset.f x) = zip2 (c.y false, 0) + c.r • normalCoords x by
    simp [normalCoords, inset, ← map_smul, ← map_add]]
  refine (norm_add_le ..).trans_lt ?_
  rw [Boundary.norm_tip, norm_smul, Real.norm_of_nonneg c.smallRadius.1.le]
  linarith [c.half false, c.smallRadius.2, mul_le_of_le_one_right c.smallRadius.1.le b]

lemma clear : c.inset.Planar := by
  intro x m e
  refine ⟨by simp [inset,e], c.r, c.smallRadius.1,
    vertical_d_translateHeight (c.inset.regular m).smoothAt (Eventually.of_forall fun t => ?_)⟩
  exact Prod.ext rfl (mul_add ..)

abbrev straightLine (a : c.StrandIndex) (t : ℝ) : Solid := ((t, c.strandHeight false a), 0)

abbrev slotFamily : Unit → Inset := fun _ => c.inset

abbrev Pairing (w) := StationCase (.through c.boundaryOrder) c.slotFamily w

lemma pairedStrand_mem_exterior (t k) :
    c.straightLine (.inl k) t ∈ exterior c.slotFamily ↔ 1/2 ≤ |t| := by
  rw [exterior_iff]
  constructor
  · intro h
    by_contra! n
    apply h ()
    refine ⟨((2*t, strandY k), 0), ⟨?_, (Boundary.norm_tip _).trans_lt (doubleBoundary.abs_y k)⟩,
      Prod.ext (Prod.ext (by simp [slotFamily,inset,axisCoord]) rfl) (mul_zero c.r)⟩
    change |2*t| < 1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rintro m _ ⟨x, i, e⟩
  have d : axisCoord x / 2 = t := congrArg axisCoord e
  rw [← d, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at m
  linarith [i.1]

lemma optionalStrand_mem_exterior (t p) : c.straightLine (.inr p) t ∈ exterior c.slotFamily := by
  rw [exterior_iff]
  rintro _ ⟨x, i, e⟩
  have y : c.y false = -1/2 := by unfold PairedLanes.y; rw [p.property]; rfl
  have d : c.y false + c.r * x.1.2 = 0 :=
    congrArg (fun v : Solid => v.1.2) e
  have small : x.1.2 < 1 := (le_abs_self _).trans_lt (by
    simpa [normalCoords, zip2_fst] using (PiLp.norm_apply_le (normalCoords x) 0).trans_lt i.2)
  linarith [mul_lt_of_lt_one_right c.smallRadius.1 small, c.smallRadius.2]

abbrev Half := Bool ⊕ c.OptionalStrand

def index (a : c.Half) (k : Fin 2) : c.StrandIndex := a.map (fun _ => k) id

def parameterRegion : c.Half → Set ℝ
  | .inl false => Icc (-1) (-(1/2))
  | .inl true => Icc (1/2) 1
  | .inr _ => Icc (-1) 1

def halfSupport (a : c.Half) (k : Fin 2) : Set Solid :=
  c.straightLine (c.index a k) '' c.parameterRegion a

lemma straightLine_ct (a) : Continuous (c.straightLine a) := by unfold straightLine; fun_prop

lemma connectedBands {w} (h : c.Pairing w) (e : EqOn w c.boundaryOrder.line barrel) :
    ConnectedBands h (fun _ => .inl) c.halfSupport where
  compact a k := IsCompact.image (by unfold parameterRegion; split <;> exact isCompact_Icc)
    (c.straightLine_ct _)
  connected a k := IsPreconnected.image
    (by unfold parameterRegion; split <;> exact isPreconnected_Icc) _
    (c.straightLine_ct _).continuousOn
  inside a k := by
    rintro _ ⟨t, m, rfl⟩
    have i : c.straightLine (c.index a k) t ∈ barrel :=
      ⟨abs_le.mpr (by
        change -1 ≤ t ∧ t ≤ 1
        unfold parameterRegion at m; split at m <;> constructor <;> linarith [m.1, m.2]),
        (Boundary.norm_tip _).trans_le (c.drop _ _).le⟩
    refine ⟨⟨i, ?_⟩, ?_⟩
    · change w _ ≠ 0
      rw [e i]
      exact (c.mem_boundary_iff ..).mpr ⟨_, rfl, rfl⟩
    rcases a with (_|_)|p
    · exact (c.pairedStrand_mem_exterior t k).mpr (by linarith [m.2, neg_le_abs t])
    · exact (c.pairedStrand_mem_exterior t k).mpr (m.1.trans (le_abs_self t))
    exact c.optionalStrand_mem_exterior t p
  covers := by
    rintro ⟨⟨t, y⟩, z⟩ ⟨⟨i, j⟩, m⟩
    change w _ ≠ 0 at j
    rw [e i] at j
    obtain ⟨a, rfl, rfl⟩ := (c.mem_boundary_iff ..).mp j
    rcases a with k|p
    · rcases le_abs.mp ((c.pairedStrand_mem_exterior t k).mp m) with v|v
      · exact ⟨.inl true, k, t, ⟨v, (abs_le.mp i.1).2⟩, rfl⟩
      exact ⟨.inl false, k, t, ⟨(abs_le.mp i.1).1, by linarith⟩, rfl⟩
    exact ⟨.inr p, 0, t, abs_le.mp i.1, rfl⟩
  sep := by
    rintro _ a b k l ⟨t, m, rfl⟩ ⟨u, i, e⟩
    obtain rfl : u = t := congrArg axisCoord e
    have z : c.index a k = c.index b l :=
      c.drop_inj false (congrArg (fun x : Solid => x.1.2) e.symm)
    rcases a with (_|_)|p <;> rcases b with (_|_)|q
    all_goals first | rfl | contradiction | exact congrArg _ (Sum.inr.inj z) | linarith [m.1,m.2,i.1,i.2]
  endpointImage_mem i e k := by
    refine ⟨PlanarTrace.sign e/2, ?_, ?_⟩
    · cases e <;> norm_num [PlanarTrace.sign, parameterRegion]
    cases e <;> exact Prod.ext (Prod.ext rfl rfl) (mul_zero c.r).symm
  join := by
    rintro (a|p)
    · exact Or.inr ⟨(), a, rfl⟩
    have m : 0 ∈ c.parameterRegion (.inr p) := ⟨by norm_num, by norm_num⟩
    exact Or.inl ⟨_, ⟨0, m, rfl⟩, 0, m, rfl⟩

def halfIndex (s) (j : Fin ((Ends.through c.boundaryOrder).side s).n) : c.Half := by
  cases s
  · exact (c.ordering false j).map (fun _ => false) id
  exact (c.ordering false j).map (fun _ => true) id

lemma straightLine_mem (s) (a) :
    ∃ k, c.straightLine a (PlanarTrace.sign s) ∈ c.halfSupport (a.map (fun _ => s) id) k := by
  rcases a with k | p
  · refine ⟨k, PlanarTrace.sign s, ?_, rfl⟩
    cases s <;> norm_num [PlanarTrace.sign, parameterRegion]
  exact ⟨0, PlanarTrace.sign s, abs_le.mp (sign_abs s).le, rfl⟩

lemma halfIndex_seal (s j) :
    ∃ k, (Ends.through c.boundaryOrder).endpoint s j ∈ c.halfSupport (c.halfIndex s j) k := by
  cases s
  · exact c.straightLine_mem false (c.ordering _ j)
  exact c.straightLine_mem true (c.ordering _ j)

def laneColoring : PairedLanes → Coloring Unit
  | ⟨none,_,_⟩ => .capCup
  | ⟨some _,_,_⟩ => .capCupThrough false false

def colorsEquiv : (c : PairedLanes) → c.laneColoring.color ≃ (c.Half → Bool)
  | ⟨none,_,_⟩ =>
    { toFun := fun x => Sum.elim (fun s => switchBit s x) (fun _ => false)
      invFun := fun f => (f (.inl false), f (.inl true))
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; rcases i with (_|_) | ⟨_,i⟩; rfl; rfl; cases i }
  | ⟨some p,_,_⟩ =>
    { toFun := fun x => Sum.elim (fun s => switchBit s x.1) (fun _ => x.2)
      invFun := fun f => ((f (.inl false), f (.inl true)), f (.inr ⟨p, rfl⟩))
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; rcases i with (_|_) | ⟨_,i⟩; rfl; rfl; cases i; rfl }

lemma pairing_of_eqOn_boundaryLine {w} (h : c.Pairing w) (e : EqOn w c.boundaryOrder.line barrel) :
    h.Planar ∧ h.Vertical ∧ (slotEvaluation h).Same (markedMatching c.laneColoring) := by
  have i (x) (m : x ∈ h.support) : x ∈ TangleCategory.support c.boundaryOrder.line :=
    show c.boundaryOrder.line x ≠ 0 from (e m.1.1) ▸ m.1.2
  refine ⟨⟨fun _ => c.clear, fun x m =>
      ((c.boundaryOrder.line_iff x).mp (i x m)).choose_spec.2⟩,
    fun x m => ?_, ?_⟩
  · rw [e m.1.1]; exact (Boundary.line_vertical _ (i x m)).1
  let : Finite c.Half := by unfold PairedLanes.Half PairedLanes.OptionalStrand; infer_instance
  refine (c.connectedBands h e).same _ c.colorsEquiv (.refl _) ?_ c.halfIndex c.halfIndex_seal ?_ ?_
  all_goals rcases c with ⟨_|_,_,_⟩ <;> intros <;> rfl

end PairedLanes
end PlanarTrace

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.Projection.Braid Skein.CylinderReparam LittleDisks

variable {w : BarrelFrame} {q : Ends}

def nearBoundaryOrder : Filter Band := comap Subtype.val (𝓝 (-1 : ℝ))

lemma boundaryOrder_ne : nearBoundaryOrder.NeBot := by
  rw [nearBoundaryOrder, comap_neBot_iff_frequently]
  change ∃ᶠ x : ℝ in 𝓝 _, x ∈ range (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)
  rw [Subtype.range_val, ← mem_closure_iff_frequently]
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact left_mem_Icc.mpr (by norm_num)

lemma boundaryOrder : Tendsto (Subtype.val : Band → ℝ) nearBoundaryOrder (𝓝 (-1 : ℝ)) :=
  tendsto_comap

lemma smallBoundaryOrder {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (-1 : ℝ), P t) :
    ∀ᶠ c in nearBoundaryOrder, ∀ t ∈ Icc (-1 : ℝ) c.val, P t := by
  obtain ⟨a, b, i, m⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [boundaryOrder.eventually (eventually_lt_nhds i.2)] with c k t mt
  exact m ⟨i.1.trans_le mt.1, mt.2.trans_lt k⟩

abbrev leftInterval (c : Band) := (splitAt c).l

abbrev rightInterval (c : Band) := (splitAt c).r

lemma near_rightInterval_left (j : Disk.Barrel.Tangle q w) :
    ∀ᶠ c in nearBoundaryOrder, ∀ x ∈ barrel, axisCoord x ≤ c.val → w =ᶠ[𝓝 x] q.l.line := by
  refine boundaryOrder.eventually (eventually_uniform_on (a := (-1 : ℝ))
      (P := fun t x => axisCoord x ≤ t → w =ᶠ[𝓝 x] q.l.line)
    compact_barrel ?_)
  intro x m
  rcases (abs_le.mp m.1).1.eq_or_lt with e|e
  · have h : w =ᶠ[𝓝 x] q.l.line :=
      (j.boundaryGerm.filter_mono (nhds_le_nhdsSet (show x ∈ rim from
        ⟨m, fun n => (abs_lt.mp n.1).1.ne e⟩))).trans
        (q.lining_left (by rw [← e]; norm_num))
    filter_upwards [continuousAt_snd.eventually h.eventually_nhds] with _ i _ using i
  filter_upwards [continuousAt_fst.eventually_lt
    (continuous_axisCoord.comp continuous_snd).continuousAt e] with _ i k using (i.not_ge k).elim

lemma near_line (g : CylinderReparam.Interval) (m : Boundary) {x} (i : x ∈ barrel)
    (e : w =ᶠ[𝓝 ((Disk.Barrel.rescale g).f x)] m.line) :
    (Disk.Barrel.rescale g).read w =ᶠ[𝓝 x] m.line := by
  rw [← rescale_line g m]
  exact (((Disk.Barrel.rescale g).regular i).continuous.eventually e).mono fun _ h => pullFrame_mono
    h

structure SplitsThrough (q : Ends) (w : BarrelFrame) (c : Band) : Prop where
  left : (Disk.Barrel.rescale (leftInterval c)).read w =ᶠ[𝓝ˢ barrel] q.l.line
  right : Disk.Barrel.Tangle q ((Disk.Barrel.rescale (rightInterval c)).read w)
  grout : Stacking q.l q.l q.r (splitAt c) w

lemma restrictChart_left (j : Disk.Barrel.Tangle q w) :
    ∀ᶠ c in nearBoundaryOrder, SplitsThrough q w c := by
  filter_upwards [near_rightInterval_left j] with c L
  refine ⟨eventually_nhdsSet_iff_forall.mpr fun x i => ?_, ⟨?_, ?_⟩, ?_⟩
  · refine near_line _ _ i (L _ (maps_rescale _ i) ?_)
    exact ((leftInterval c).mono.monotone (abs_le.mp i.1).2).trans_eq (splitAt_l_hi _)
  · refine eventually_nhdsSet_iff_forall.mpr fun x i => ?_
    let g := rightInterval c
    let y := (Disk.Barrel.rescale g).f x
    have m : y ∈ barrel := maps_rescale g i.1
    by_cases a : axisCoord x = -1
    · have b : axisCoord y = c.val := (congrArg g.f a).trans (splitAt_r_lo _)
      exact (near_line _ _ i.1 (L _ m b.le)).trans
        (q.lining_left (by rw [a]; norm_num)).symm
    by_cases h : axisCoord x = 1
    · have k : axisCoord y = 1 := (congrArg g.f h).trans (splitAt_r_hi _)
      have b : y ∈ rim := ⟨m, fun n => (abs_lt.mp n.1).2.ne k⟩
      exact (near_line _ _ i.1 ((j.boundaryGerm.filter_mono
        (nhds_le_nhdsSet b)).trans (q.lining_right (by rw [k]; norm_num)))).trans
        (q.lining_right (by rw [h]; norm_num)).symm
    have n : |axisCoord x| < 1 := abs_lt.mpr
      ⟨(abs_le.mp i.1.1).1.lt_of_ne (Ne.symm a), (abs_le.mp i.1.1).2.lt_of_ne h⟩
    have b : 1 ≤ ‖normalCoords y‖ := le_of_not_gt (fun d => i.2 ⟨n, d⟩)
    have r : y ∈ rim := ⟨m, fun d => b.not_gt d.2⟩
    have e : w =ᶠ[𝓝 y] 0 :=
      (j.boundaryGerm.filter_mono (nhds_le_nhdsSet r)).trans (q.lining_zero b)
    refine EventuallyEq.trans ?_ (q.lining_zero (x := x) b).symm
    filter_upwards [((Disk.Barrel.rescale g).regular i.1).continuous.eventually e] with _ k
    rw [Chart.read, pullFrame_eq, k]; rfl
  · exact fun _ i => ((Disk.Barrel.rescale _).regular i).pull (j.regular _ (maps_rescale _ i))
  exact (stacking_splitAt ..).mpr fun _ i e => (L _ (bore_subset i) e.le).eq_of_nhds

lemma press_vertical (g : CylinderReparam.Interval) (x) :
    (Disk.Barrel.rescale g).read w x Diagram.vertical = w ((Disk.Barrel.rescale g).f x) vertical :=
  congrArg _ (rescaleMap_vertical g.toHomothety x)

lemma press_verticalFraming (g : CylinderReparam.Interval) (h : PositiveVertical w) :
    PositiveVertical ((Disk.Barrel.rescale g).read w) := by
  intro x m k
  rw [press_vertical]
  exact h _ (maps_rescale _ m) (((Disk.Barrel.rescale g).regular m).supp_iff.mp k)

/-- A `WindingTurn` lift, stationary near the left. -/
def Turning (w : BarrelFrame) (k : ℤ) :=
  ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧
    (∀ᶠ t in 𝓝 (-1 : ℝ), b t = 0) ∧ b 1 = -(k : ℝ) ∧
    ∀ x ∈ barrel ∩ TangleCategory.support w, SeparatingCut.Phases.unitDirection (w x Diagram.vertical) =
      spin (b (axisCoord x))

lemma hasDerivAt_interval (g : CylinderReparam.Interval) (x) : HasDerivAt g.f g.r x := by
  simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul g.r).const_add g.c

lemma mapsTo_closedInterval (g : CylinderReparam.Interval) : MapsTo g.f (Icc (-1) 1) (Icc (-1) 1) :=
  fun _ m => ⟨g.neg_one_le_lo.trans (g.mono.monotone m.1), (g.mono.monotone m.2).trans g.hi_le_one⟩

lemma mapsTo_openInterval (g : CylinderReparam.Interval) :
    MapsTo g.f strandInterval strandInterval :=
  fun _ m => ⟨g.neg_one_le_lo.trans_lt (g.mono m.1), (g.mono m.2).trans_le g.hi_le_one⟩

lemma Turning.restrictChart {k} (h : Turning w k) :
    ∀ᶠ c in nearBoundaryOrder, WindingTurn ((Disk.Barrel.rescale (rightInterval c)).read w) k := by
  obtain ⟨b, i, l, r, j⟩ := h
  filter_upwards [boundaryOrder.eventually l] with c e
  refine ⟨b ∘ (rightInterval c).f,
    i.comp (fun x _ => (hasDerivAt_interval _ x).continuousAt.continuousWithinAt) (mapsTo_closedInterval _),
    (congrArg b (splitAt_r_lo _)).trans e,
    (congrArg b (splitAt_r_hi _)).trans r, ?_⟩
  rintro x ⟨m, u⟩
  rw [press_vertical]
  exact j _ ⟨maps_rescale _ m, ((Disk.Barrel.rescale _).regular m).supp_iff.mp u⟩

section
variable {I : Type} {p : I → ℝ → ℝ × ℝ} {ds : List Crossing} (g : CylinderReparam.Interval)

def reparametrize (c : Crossing) := {c with x := g.toHomothety⁻¹.f c.x}

def slide (g : CylinderReparam.Interval) (p : I → ℝ → ℝ × ℝ) (i : I) := p i ∘ g.f

lemma slide_tie {x i j} :
    Tie (slide g p) x i j ↔ Tie p (g.f x) i j :=
  ⟨fun h => ⟨h.ne, h.eq⟩, fun h => ⟨h.ne, h.eq⟩⟩

lemma isCrossing_reparametrize (h : Disk.Barrel.Strands w p ds)
    (c : Crossing) (m : c.x ∈ strandInterval) {i j} (e : IsCrossing p c i j) :
    IsCrossing (slide g p) (reparametrize g c) i j := by
  have k : g.f (reparametrize g c).x = c.x := g.f_inv _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [slide_tie, k]
    exact e.tie
  · intro a b
    rw [slide_tie, k]
    exact e.unique
  · have d (i) : slopeY (slide g p) (reparametrize g c).x i = slopeY p c.x i * g.r := by
      rw [← k]
      exact (((h.differentiable i _ (k.symm ▸ m)).fst.hasDerivAt).comp _ (hasDerivAt_interval g _)).deriv
    rw [d, d]
    exact mul_lt_mul_of_pos_right e.slope_lt g.pos
  · simpa only [slide, comp_apply, k] using! e.card_left
  · simpa only [slide, comp_apply, k] using! e.under_eq

lemma slide_registry (h : Disk.Barrel.Strands w p ds)
    (ok : ∀ c ∈ ds, c.x ∈ Ioo g.lo g.hi) :
    Disk.Barrel.Strands ((Disk.Barrel.rescale g).read w) (slide g p)
      (ds.map (reparametrize g)) where
  differentiable i x m := (h.differentiable i _ (mapsTo_openInterval _ m)).comp x (hasDerivAt_interval g _).differentiableAt
  injective _ m := h.injective _ (mapsTo_openInterval _ m)
  sorted := List.pairwise_map.mpr (h.sorted.imp fun b => g.toHomothety⁻¹.mono b)
  crossings c n := by
    obtain ⟨c, m, rfl⟩ := List.mem_map.mp n
    obtain ⟨x, i, j, e⟩ := h.crossings c m
    have k : ‖g.toHomothety⁻¹.f c.x‖ < 1 :=
      show c.x ∈ g.openBall from g.openBall_real.symm ▸ ok c m
    exact ⟨abs_lt.mp k, i, j, isCrossing_reparametrize _ h _ x e⟩
  complete x m _ _ t := by
    obtain ⟨c, u, e⟩ := h.complete _ (mapsTo_openInterval _ m) ((slide_tie _).mp t)
    exact ⟨reparametrize g c, List.mem_map_of_mem u, (congrArg _ e).trans (g.inv_cancel x)⟩
  continuousOn i := (h.continuousOn i).comp
    (fun x _ => (hasDerivAt_interval _ x).continuousAt.continuousWithinAt) (mapsTo_closedInterval _)
  separate _ m := h.separate _ (mapsTo_closedInterval _ m)
  track x m t := by
    refine Iff.trans ?_ (h.track _ (mapsTo_closedInterval _ m) t)
    constructor
    · rintro ⟨b, k⟩
      exact ⟨maps_rescale g b, ((Disk.Barrel.rescale g).regular b).supp_iff.mp k⟩
    rintro ⟨b, k⟩
    have n : axisPoint x t ∈ barrel := ⟨abs_le.mpr m, b.2⟩
    exact ⟨n, ((Disk.Barrel.rescale g).regular n).supp_iff.mpr k⟩

end

lemma restrictChart_rates {ds} (h : CrossingData w ds) :
    ∀ᶠ c in nearBoundaryOrder, CrossingData ((Disk.Barrel.rescale (rightInterval c)).read w)
      ds := by
  obtain ⟨I, p, xs, j, rfl⟩ := h
  have k : ∀ᶠ c in nearBoundaryOrder, ∀ d ∈ xs, c.val < d.x :=
    (xs.finite_toSet.eventually_all).mpr fun d m =>
      boundaryOrder.eventually (eventually_lt_nhds (j.crossings d m).1.1)
  filter_upwards [k] with c m
  refine ⟨_, _, _, slide_registry (rightInterval c) j (fun d i => ?_), ?_⟩
  · rw [rightInterval, splitAt_r_lo, splitAt_r_hi]
    exact ⟨m d i, (j.crossings d i).1.2⟩
  rw [List.map_map]
  rfl

end PlanarTrace

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2}
  {K : Set M.X} {a : Chart o} {b : ℝ}

def standardNormal (b y : ℝ) (x : Solid) := b • zip2 (x.2, y - x.1.2)

def scaledPoint (r y t : ℝ) (p : Solid) : Solid := ((t, y+r*p.1.2), r*p.2)

def ExtendsOnTube (a : Chart o) (g : M.X → Skein.Euclidean 2) (K : Set M.X) (b r y t : ℝ) :=
  ∀ p ∈ barrel,
    a.f (scaledPoint r y t p) ∈ interior K ∧ g ∘ a.f =ᶠ[𝓝 (scaledPoint r y t p)] standardNormal b y

lemma extendsOnTube_here {t y}
    (h : ((t, y), (0 : ℝ)) ∈ barrel)
    (i : a.f ((t, y), 0) ∈ interior K)
    (z : g ∘ a.f =ᶠ[𝓝 ((t, y), 0)] standardNormal b y) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), ExtendsOnTube a g K b q.1 y q.2 := by
  refine eventually_uniform_on compact_barrel fun p _ => ?_
  have d : Tendsto (fun q : (ℝ × ℝ) × Solid => scaledPoint q.1.1 y q.1.2 q.2)
      (𝓝 ((0, t), p)) (𝓝 ((t, y), 0)) := by
    have c : Continuous (fun q : (ℝ × ℝ) × Solid => scaledPoint q.1.1 y q.1.2 q.2) := by
      unfold scaledPoint; fun_prop
    simpa [scaledPoint, ContinuousAt] using c.continuousAt (x := ((0, t), p))
  exact d.eventually (((a.regular h).continuous.eventually (isOpen_interior.eventually_mem i)).and
    z.eventually_nhds)

structure ConnectedExpansion (u : PairedLanes) (a : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) (b : ℝ) : Prop where
  red : IsConnected (TangleCategory.support m.red)
  spool : RegularRadius m g K (b*u.r)
  extendsOnTube : ∀ᶠ t in 𝓝 (-1 : ℝ), ExtendsOnTube a g K b u.r (u.y false) t
  boundaryMatching : a.boundaryGerm u.port (parallelFrame m g K (b*u.r))

namespace ConnectedExpansion

variable [T2Space M.X] {u : PairedLanes} (h : ConnectedExpansion u a m g K b)
include h

abbrev localDiagram (_h : ConnectedExpansion u a m g K b) := a.read (parallelFrame m g K (b*u.r))

lemma framed_band : Disk.Barrel.Tangle u.port h.localDiagram :=
  a.tangle h.boundaryMatching fun _ _ => h.spool.tidy.frameRegularity _

abbrev HasDegree (_h : ConnectedExpansion u a m g K b) (l : MarkedMatching) (n : Degree) :=
  Presentation m (singleSlot (parallelFrame m g K (b*u.r)) a u.port l) n

lemma color_eq (t : ℝ → ℝ) (s : Inset)
    (sp : s.f = fun p => scaledPoint u.r (u.y false) (t (axisCoord p)) p)
    (inset : s.area ⊆ bore)
    (space : ∀ p ∈ barrel, ExtendsOnTube a g K b u.r (u.y false) (t (axisCoord p))) :
    ∃ k : StationCase u.port (fun _ : Unit => s) h.localDiagram,
      ∀ {l l' : MarkedMatching} {n}, Replacement k (fun _ => markedMatching .capCup) l n →
        l.Same l' → h.HasDegree l' n := by
  let d := a.nest s (inset.trans bore_subset)
  have z (p) (m : p ∈ barrel) : d.f p ∈ interior K ∧
      g ∘ a.f =ᶠ[𝓝 (s.f p)] standardNormal b (u.y false) := by
    change a.f (s.f p) ∈ _ ∧ _
    rw [sp]
    exact space p m p m
  have stop : AlignedChart g K (b*u.r) d := by
    refine ⟨by rintro _ ⟨p,m,rfl⟩; exact (z p m).1,
      eventually_nhdsSet_iff_forall.mpr fun p m => ?_⟩
    filter_upwards [(s.regular m).continuous.eventually (z p m).2] with q k
    refine k.trans ?_
    rw [sp]
    simp [standardNormal, scaledPoint, radial, ← map_smul, mul_assoc]
  have term : CompletePresentation m (fun _ : Unit => d) (parallelFrame m g K (b*u.r)) :=
    SeparatedCharts.completePresentation ⟨h.spool, fun _ _ n => (n (Subsingleton.elim ..)).elim, fun _ => stop⟩
      (fun _ i => ⟨(), h.red.isPreconnected.subset_connectedComponentIn i Subset.rfl
        (stop.center h.spool.toTubularNeighborhood)⟩)
  exact ⟨case_group h.spool.tidy term.realizesFrame h.boundaryMatching (fun _ => inset)
      (fun _ => .rfl),
    fun price endgame => (Presentation.ofCompletePresentation term).regrade_of_equiv
      (ChangePresentation.replacement _ (fun _ => fun _ _ => rfl) price (.same endgame))⟩

lemma exists_coloredSlot :
    ∀ᶠ c in nearBoundaryOrder,
      ∃ s : Unit → Inset, ∃ k : StationCase u.port s h.localDiagram,
        Bar k (fun _ => markedMatching .capCup) (splitAt c) u.boundaryOrder
          (markedMatching u.laneColoring) ∧
        ∀ {l : MarkedMatching} {n}, Replacement k (fun _ => markedMatching .capCup) l n →
          h.HasDegree l n := by
  filter_upwards [smallBoundaryOrder h.extendsOnTube, restrictChart_left h.framed_band] with c e
    peel
  let g := leftInterval c
  let d := rescale g
  let s := d.nest u.inset (u.inside.trans bore_subset)
  have ins : s.area ⊆ bore := by
    rintro _ ⟨p, m, rfl⟩
    exact inside_rescale g (u.inside ⟨p, m, rfl⟩)
  obtain ⟨k, p⟩ := h.color_eq (fun x => g.f (x/2)) s rfl ins (by
    intro x m
    have a := abs_le.mp (u.inside ⟨x, m, rfl⟩).1.le
    exact e _ ⟨(splitAt_l_lo c).symm.trans_le (g.mono.monotone a.1),
      (g.mono.monotone a.2).trans_eq (splitAt_l_hi c)⟩)
  have hb : u.Pairing (d.read h.localDiagram) := by
    refine ⟨⟨fun _ _ n => (n (Subsingleton.elim ..)).elim, ?_⟩,
      ⟨(boundaryGerm_congr peel.left).mpr u.boundaryOrder.line_direct.boundaryGerm,
      fun _ i => (d.regular i).pull (h.framed_band.regular _ (maps_rescale g i))⟩,
      fun _ => u.inside⟩
    exact fun _ => (boundaryGerm_congr (u.inset.read_compare s d.f .rfl
      (fun _ i => d.pos _ (bore_subset (u.inside i))) .rfl)).mpr (k.hems ())
  exact ⟨_, k, ⟨peel.grout, peel.right, _, hb, fun _ _ _ => rfl,
      u.pairing_of_eqOn_boundaryLine hb (fun _ i => subset_of_mem_nhdsSet peel.left i)⟩,
    fun z => p z (.refl _)⟩

end ConnectedExpansion

namespace ConnectedExpansion
variable [T2Space M.X] {r : ℝ} {j : SmallRadius r}

lemma cross {p} (h : ConnectedExpansion (PairedLanes.trio p j) a m g K b) {e}
    (rates : CrossingData h.localDiagram (crossingOrder false e))
    (sky : PositiveVertical h.localDiagram) :
    h.HasDegree (markedMatching (.capCupThrough false true))
      (writheShift (-Disk.Matching.sign (if p then e else !e))) := by
  have := boundaryOrder_ne
  obtain ⟨c, r, s, k, l, q⟩ := ((restrictChart_rates rates).and h.exists_coloredSlot).exists
  exact q (.cross (u := false) (v := false) l (PairedLanes.trio_signs ..) r
      (press_verticalFraming _ sky))

lemma twirl (h : ConnectedExpansion (PairedLanes.pair j) a m g K b)
    (rates : CrossingData h.localDiagram [(0, true), (0, true)])
    (turning : Turning h.localDiagram 1) :
    h.HasDegree (markedMatching .capCup) (writheShift (-2)) := by
  have := boundaryOrder_ne
  obtain ⟨c, t, r, s, k, l, q⟩ :=
    (turning.restrictChart.and ((restrictChart_rates rates).and h.exists_coloredSlot)).exists
  exact q (.twistStrands l (PairedLanes.pair_signs ..) r t)

lemma flat (h : ConnectedExpansion (PairedLanes.pair j) a m g K b)
    (rich : ∀ t ∈ Icc (-1 : ℝ) 1, ExtendsOnTube a g K b r 0 t)
    (e : EqOn h.localDiagram (PairedLanes.pair j).boundaryOrder.line barrel) :
    h.HasDegree (markedMatching .capCup) 0 := by
  obtain ⟨k, p⟩ := h.color_eq (· / 2) _ rfl (PairedLanes.pair j).inside
    (fun _ m => rich _ (abs_le.mp ((PairedLanes.pair j).inside ⟨_, m, rfl⟩).1.le))
  obtain ⟨l, i, z⟩ := (PairedLanes.pair j).pairing_of_eqOn_boundaryLine k e
  exact p (.planar l i) z

end ConnectedExpansion

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
