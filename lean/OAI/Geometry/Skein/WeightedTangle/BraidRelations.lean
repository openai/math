import OAI.Geometry.FramedLink.StandardCrossing
import OAI.Geometry.Skein.WeightedTangle.Crossing.Stacking
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles

/-!
Stacks of one, two and three strands model braid permutations and the relations between their
crossing objects.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Crossing
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

def displacement : FramedLink.CrossingModel where
  curve := displacementProfile
  bump := Crossing.bump
  contour := displacementProfile_smooth
  smooth := bump_smooth
  center :=
    (continuous_abs.continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1/4 by norm_num))).mono fun _ h => displacementProfile_id h.le
  bump_zero := bump_one (by norm_num)
  points x h := by
    rcases lt_or_gt_of_ne h with n|p
    · have g := (displacementProfile_range (neg_pos.mpr n)).1
      rw [displacementProfile_neg] at g
      exact mul_pos_of_neg_of_neg (neg_pos.mp g) n
    · exact mul_pos (displacementProfile_range p).1 p
  bound x := (displacementProfile_abs x).trans (by norm_num)
  width x := by rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one x
  rest x h :=
    (continuous_abs.continuousAt (x := x) |>.eventually
      (lt_mem_nhds (show 1/4 < |x| by linarith))).mono fun _ i => bump_zero i.le
  δ := 1/4
  live := by norm_num
  low := le_rfl

variable {I : Type}

namespace Braid

def path (a : Braid I) (i : I) (x : ℝ) : Plane := ((a.strands i).framedPoint x).y

def coframe (a : Braid I) (i : I) (x : ℝ) := ((a.strands i).framedPoint x).frame

lemma jet_eq (a : Braid I) (i : I) (x : ℝ) (v : Plane × ℝ) :
    (a.strands i).jet x v = a.coframe i x (v.1 - v.2 • deriv (a.path i) x) := by
  change a.coframe i x (v.1 - (a.strands i).slope x v.2) = _
  rw [show deriv (a.path i) x = (a.strands i).slope x 1 from rfl, ← map_smul,
    smul_eq_mul, mul_one]

lemma Standard.coframe {a : Braid I} (b : a.Standard) :
    a.coframe = fun _ _ => FramedLink.clockwiseQuarterTurn :=
  funext fun i => funext fun x => b i x

lemma framedBraid (a : Braid I) (σ : I → I) (feet : I → Plane)
    (l : ∀ i, a.path i (-1) = feet i) (r : ∀ i, a.path i 1 = feet (σ i)) :
    FramedLink.Braid feet σ a.path where
  smooth i := (a.strands i).smooth_position
  bound i x := mem_ball_zero_iff.mp (((a.strands i).framedPoint x).inPlate)
  sep x _ _ e := a.sep x (Subtype.ext e)
  left i x h := by
    obtain ⟨d, g, s⟩ := (a.strands i).constantNearEnds
    have f : far d false x := h.trans_lt (neg_lt_neg g.2)
    exact f.nhds.mono fun y t => (congrArg FramedPoint.y (s _ _ t)).trans (l i)

  right i x h := by
    obtain ⟨d, g, s⟩ := (a.strands i).constantNearEnds
    have f : far d true x := g.2.trans_le h
    exact f.nhds.mono fun y t => (congrArg FramedPoint.y (s _ _ t)).trans (r i)

end Braid

lemma frame_eq (a : Braid I) {r : ℝ} {w : Frame FramedLink.smoothBox}
    (h : FramedLink.StrandFrame r w a.path a.coframe)
    (z : Manifold.Collars.DiskPoint × ℝ) (hz : ((z.1.val, z.2) : FramedLink.BoxCoord) ∈
        FramedLink.cube r) :
    w (z.1.val, z.2) = a.w z := by
  obtain ⟨y, x⟩ := z
  by_cases m : (y, x) ∈ TangleCategory.support a.w
  · obtain ⟨i, e⟩ := (a.support (y, x)).mp m
    change (a.strands i).position x = y at e
    subst y
    rw [a.eval i x]
    exact ContinuousLinearMap.ext fun v =>
      (h.through i x hz.2 v).trans (a.jet_eq i x v).symm
  rw [not_not.mp m]
  exact h.off _ hz fun i e => m ((a.support _).mpr ⟨i, Subtype.ext e.symm⟩)

lemma crossing_line (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    (crossing m e he).path = displacement.strands e.val := by
  funext i x
  cases i
  · change pair (-(displacementProfile x / 4), _) = pair (-(1/4) * displacementProfile x, _)
    rw [neg_mul, show 1/4 * displacementProfile x = displacementProfile x / 4 by ring]; rfl
  · change pair (displacementProfile x / 4, _) = pair (1/4 * displacementProfile x, _)
    rw [one_div, ← div_eq_inv_mul]

namespace SingleStrand

def endpoints : EndpointConfig Unit where
  points _ := ⟨0, mem_ball_zero_iff.mpr (by simp), standardFrame, by rw [standardFrame_det]; exact zero_lt_one⟩
  sep _ _ _ := Subsingleton.elim _ _

lemma inStandardPosition : SingleStrand.endpoints.InStandardPosition :=
  ⟨fun _ => rfl, fun _ _ _ => Subsingleton.elim _ _⟩

variable {f : ℝ → FrameMap} (t : FramedLink.FramingTwist f)
include t

lemma frame_tail : ∃ d, InteriorRadius d ∧ ∀ e x, far d e x → f x = standardFrame := by
  obtain ⟨a, ha, ga⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (t.level 1 (by norm_num)))
  obtain ⟨b, hb, gb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (t.level (-1) (by norm_num)))
  obtain ⟨d, m, g⟩ := exists_between (show max 0 (max a (-b)) < 1 by
    simp only [max_lt_iff]; exact ⟨zero_lt_one,ha,by linarith [show -1 < b from hb]⟩)
  simp only [max_lt_iff] at m
  refine ⟨d, ⟨m.1, g⟩, ?_⟩
  intro e x h
  by_cases l : 1 ≤ |x|
  · exact (t.level x l).self_of_nhds
  obtain ⟨i, j⟩ := abs_lt.mp (not_le.mp l)
  cases e
  · exact gb ⟨i, (show x < -d from h).trans (by linarith [m.2.2])⟩
  · exact ga ⟨m.2.1.trans h, j⟩

def framedAxis : Strand where
  framedPoint x := ⟨0, (SingleStrand.endpoints.points ()).inPlate, f x, t.pos x⟩
  smooth_position := contDiff_const
  smooth := t.smooth
  constantNearEnds := by
    obtain ⟨d, g, h⟩ := frame_tail t
    exact ⟨d, g, fun e x i =>
      FramedPoint.ext rfl ((h e x i).trans (h _ _ (g.far e)).symm)⟩

def twistedBraid : Braid Unit :=
  ⟨fun _ => framedAxis t, fun _ _ _ _ => Subsingleton.elim _ _⟩

lemma foot : (fun _ => SingleStrand.endpoints) = (twistedBraid t).endpoints := by
  obtain ⟨_, g, h⟩ := frame_tail t
  exact funext fun e => EndpointConfig.ext (funext fun _ => FramedPoint.ext rfl
      (h _ _ (g.far e)).symm)

def twistedTangle : DecoratedTangle (Crossing.boundary (fun _ => SingleStrand.endpoints)) :=
  (twistedBraid t).act _ (foot t)

lemma realizes : Realizes (twistedTangle t) (twistedBraid t) := .act _ _ _

end SingleStrand

end Crossing

namespace OrdinaryTheory
open Crossing

structure TwistRelation (A : OrdinaryTheory) : Prop where
  through : CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (A.tangleObj SingleStrand.endpoints.through)
  shiftedByTwist {f} (t : FramedLink.FramingTwist f) :
    ∃ q : ℤ, Nonempty ((A.tangleCategory SingleStrand.endpoints.through).ShiftedIso
      (A.tangleObj SingleStrand.endpoints.through) (A.tangleObj (SingleStrand.twistedTangle t)) (0, q))

end OrdinaryTheory

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Crossing
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open Cylinder CylinderReparam LittleDisks

variable {I : Type}

namespace Connects
variable [Finite I] {p : EndpointConfig I} {σ : Equiv.Perm I} {u : Braid I}
    (j : Connects u p p σ)

omit [Finite I] in
lemma connects_constantBraid : Connects p.constantBraid p p (.refl _) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def loopTangle : DecoratedTangle p.unitSite.boundary :=
  u.tangleAt (fun _ => p) (by
    intro t
    cases t
    · exact EndpointConfig.same_spots (.refl _) fun i => (j.left i).symm
    exact EndpointConfig.same_spots σ fun i => (j.right i).symm)

lemma realizes : Crossing.Realizes j.loopTangle u := Realizes.tangleAt _ _ _

end Connects

namespace EndpointConfig

variable [Finite I] (r : EndpointConfig I)

def join (x y : RegularTangle r.unitSite) : RegularTangle r.unitSite :=
  r.stacking.filled (PhasedTangle.both x y)

structure RealizesPermutation (r : EndpointConfig I) (x : RegularTangle r.unitSite)
    (σ : Equiv.Perm I) :
    Prop where
  supportedAt : SupportedAt 1 x.profile
  braid : ∃ u : Braid I, Crossing.Realizes x.all u ∧ Connects u r r σ ∧ u.Standard

variable {r} {σ τ : Equiv.Perm I}

lemma RealizesPermutation.negativeTangle {x : DecoratedTangle r.unitSite.boundary} {u : Braid I}
    (m : Crossing.Realizes x u) (j : Connects u r r σ) (b : u.Standard) :
    r.RealizesPermutation (RegularTangle.withWeight r.singleWeight x) σ :=
  ⟨RegularTangle.withWeight_supportedAt _ _, u, by rwa [RegularTangle.all_withWeight], j, b⟩

variable {x y : RegularTangle r.unitSite}

lemma RealizesPermutation.join (h : r.RealizesPermutation x σ) (k : r.RealizesPermutation y τ) :
    r.RealizesPermutation (r.join x y) (σ.trans τ) where
  supportedAt := RegularOp.supportedAt_filled r.stacking_supportedAt (fun | false => h.supportedAt | true => k.supportedAt)
  braid := by
    obtain ⟨u, l, j, a⟩ := h.braid
    obtain ⟨v, t, m, b⟩ := k.braid
    refine ⟨_, ?_, j.stack_connects m Stacking.stackIntervals,
        j.stack_standard m Stacking.stackIntervals a b⟩
    rw [EndpointConfig.join, ← RegularOp.pack_act, stacking_pack]
    exact mix_realizes (fun _ => r) j m l t _

end EndpointConfig

namespace ThreeStrands
open Projection.Braid

def c (k : Bool) : ℝ := cond k (1/8) (-1/8)

abbrev Three := Fin 3

def y (i : Three) : ℝ := ((i.val : ℝ)-1)/4

private lemma small {v w : ℝ} (a : |v| ≤ 1/4) (b : |w| ≤ 1/4) :
    FramedInsertion.pair (v, w) ∈ disk 2 := by
  have e := EuclideanSpace.norm_sq_eq (FramedInsertion.pair (v, w))
  rw [Fin.sum_univ_two, pair_fst, pair_snd, Real.norm_eq_abs, Real.norm_eq_abs] at e
  exact mem_ball_zero_iff.mpr (by nlinarith [abs_nonneg v, abs_nonneg w])

lemma sep : Injective y := by
  intro i j h
  unfold y at h
  exact Fin.ext (by exact_mod_cast show (i.val : ℝ) = j.val by linarith)

def endpoints : EndpointConfig Three where
  points i := ⟨FramedInsertion.pair (y i, 0), small (by fin_cases i <;> norm_num [y])
    (by norm_num), standardFrame, by rw [standardFrame_det];exact zero_lt_one⟩
  sep := fun _ _ e => sep (congrArg (fun p : Manifold.Collars.DiskPoint => p.val 0) e)

lemma inStandardPosition : ThreeStrands.endpoints.InStandardPosition :=
  ⟨fun _ => rfl, sep⟩

/-- Index of each crossing branch. -/
def pin (k : Bool) (b : Bool) : Three :=
  cond b (cond k 1 0) (cond k 2 1)

def side (k : Bool) : Three := cond k 0 2

def twist (k : Bool) : Equiv.Perm Three :=
  Equiv.swap (pin k true) (pin k false)

lemma choices (k : Bool) (i : Three) :
    i = pin k false ∨ i = pin k true ∨ i = side k := by
  cases k <;> fin_cases i <;> decide

variable (k : Bool) (e : Offset)

lemma pin_ne : pin k true ≠ pin k false := by cases k <;> decide

lemma side_ne (b) : side k ≠ pin k b := by cases k <;> cases b <;> decide

lemma side_diff (b x) :
    y (side k) ≠ (translatedPosition (c k) e.val b x).1 := by
  intro h
  have g := translatedPosition_close (c k) e.val b x
  rw [← h] at g
  cases k <;> norm_num [c, y, side] at g

lemma fits (b x) : FramedInsertion.pair (translatedPosition (c k) e.val b x) ∈ disk 2 := by
  apply small (v := (translatedPosition (c k) e.val b x).1)
    (w := (translatedPosition (c k) e.val b x).2)
  · have g := abs_le.mp (translatedPosition_close (c k) e.val b x)
    have t : |c k| ≤ 1/8 := by cases k <;> norm_num [c]
    rw [abs_le] at t ⊢
    constructor <;> linarith
  cases b
  · simp [translatedPosition, Crossing.pos]
    rw [abs_of_nonneg (bump_nonneg x), ← one_div]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one x)).trans e.prop
  · simp [translatedPosition, Crossing.pos]

def movingPoint (b : Bool) : Strand where
  framedPoint x := ⟨_, fits k e b x, standardFrame, by rw [standardFrame_det]; exact zero_lt_one⟩
  smooth_position := FramedInsertion.pair.contDiff.comp (contDiff_const.add (FramedInsertion.pair.symm.contDiff.comp
    ((pos_smooth b).comp (contDiff_const.prodMk contDiff_id))))
  smooth := contDiff_const
  constantNearEnds := ⟨_, interiorRadius_shape, fun t x h => FramedPoint.ext (by
    dsimp only [translatedPosition]; rw [pos_far _ _ _ _ h, pos_tip]) rfl⟩

def str (i : Three) : Strand :=
  if i = pin k false then movingPoint k e false
  else if i = pin k true then movingPoint k e true
  else (ThreeStrands.endpoints.points (side k)).strand

lemma str_pin (b) : str k e (pin k b) = movingPoint k e b := by
  cases b <;> simp [str, pin_ne]

lemma str_side :
    str k e (side k) = (ThreeStrands.endpoints.points (side k)).strand := by
  simp [str, side_ne]

lemma str_sep (he : e.val ≠ 0) (x) :
    Injective (fun i => (str k e i).position x) := by
  let P i := (str k e i).position x
  have d : P (pin k false) ≠ P (pin k true) := by
    dsimp only [P]
    rw [str_pin, str_pin]
    intro t
    have j := FramedInsertion.pair.injective (congrArg Subtype.val t)
    have h := FramedInsertion.pair.symm.injective (add_left_cancel j)
    exact he ((pos_collision ..).mp h).2
  have a (b) : P (side k) ≠ P (pin k b) := by
    dsimp only [P]
    rw [str_side, str_pin]
    intro t
    exact side_diff k e b x (congrArg (fun p : Manifold.Collars.DiskPoint => p.val 0) t)
  intro i j h
  rcases choices k i with rfl|rfl|rfl <;>
    rcases choices k j with rfl|rfl|rfl <;>
    first | rfl | exact (d h).elim | exact (d h.symm).elim |
      exact (a _ h).elim | exact (a _ h.symm).elim

variable (he : e.val ≠ 0)

def braid : Braid Three :=
  ⟨str k e, str_sep k e he⟩

lemma movingPoint_end (b : Bool) :
    (movingPoint k e b).framedPoint (-1) = ThreeStrands.endpoints.points (pin k b) ∧
    (movingPoint k e b).framedPoint 1 = ThreeStrands.endpoints.points (twist k (pin k b)) := by
  constructor
  · refine FramedPoint.ext ?_ rfl
    change FramedInsertion.pair (translatedPosition (c k) e.val b (tip false)) =
      FramedInsertion.pair (y (pin k b), 0)
    rw [translatedPosition, pos_tip]
    cases k <;> cases b <;> norm_num [footprint, c, y, pin]
  · have w : twist k (pin k b) = pin k (!b) := by
      cases b <;> simp [twist]
    rw [w]
    refine FramedPoint.ext ?_ rfl
    change FramedInsertion.pair (translatedPosition (c k) e.val b (tip true)) =
      FramedInsertion.pair (y (pin k _), 0)
    rw [translatedPosition, pos_tip]
    cases k <;> cases b <;> norm_num [footprint, c, y, pin]

lemma connects :
    Connects (braid k e he) ThreeStrands.endpoints ThreeStrands.endpoints (twist k) where
  left i := by
    change (str k e i).framedPoint _ = _
    rcases choices k i with rfl|rfl|rfl
    · rw [str_pin]; exact (movingPoint_end k e _).1
    · rw [str_pin]; exact (movingPoint_end k e _).1
    rw [str_side]; rfl
  right i := by
    change (str k e i).framedPoint _ = _
    rcases choices k i with rfl|rfl|rfl
    · rw [str_pin]; exact (movingPoint_end k e _).2
    · rw [str_pin]; exact (movingPoint_end k e _).2
    rw [str_side, twist, Equiv.swap_apply_of_ne_of_ne (side_ne k _) (side_ne k _)]
    rfl

lemma standard : (braid k e he).Standard := by
  intro i x
  change ((str k e i).framedPoint x).Standard
  rw [str]
  split_ifs <;> rfl

lemma plot_pin (b) :
    (braid k e he).plot (pin k b) = translatedPosition (c k) e.val b := by
  change (str k e _).proj = _
  rw [str_pin]
  exact funext fun _ => FramedInsertion.pair.symm_apply_apply _

lemma plot_side (x) :
    ((braid k e he).plot (side k) x).1 = y (side k) := by
  change ((str k e _).proj x).1 = _
  rw [str_side]
  rfl

lemma crossingList :
    Projection.Braid.Diagram (braid k e he).plot [⟨0, k.toNat, isPositive e.val⟩] := by
  refine Braid.crossingList_cross _ _ _ _ _ (pin_ne k) (plot_pin k e he _)
    (plot_pin k e he _) ?_ _ ?_
  · intro x i j t
    rcases choices k i with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    have E := t.eq
    rw [plot_side] at E
    rcases choices k j with rfl|rfl|rfl
    · rw [plot_pin] at E
      exact (side_diff k e _ x E).elim
    · rw [plot_pin] at E
      exact (side_diff k e _ x E).elim
    exact (t.ne rfl).elim
  have set : {i | ((braid k e he).plot i 0).1 < c k} =
      {i | i = side k ∧ k = true} := by
    ext i
    simp only [mem_ofPred_eq]
    rcases choices k i with rfl|rfl|rfl
    · rw [plot_pin, translatedPosition_y]
      simp [(side_ne _ _).symm]
    · rw [plot_pin, translatedPosition_y]
      simp [(side_ne _ _).symm]
    rw [plot_side]
    cases k <;> norm_num [side, y, c]
  rw [set]
  cases k <;> simp

abbrev site := ThreeStrands.endpoints.unitSite

abbrev stackingOp := ThreeStrands.endpoints.stacking

def cross : RegularTangle site :=
  RegularTangle.withWeight ThreeStrands.endpoints.singleWeight (connects k e he).loopTangle

lemma realizesPermutation_cross :
    ThreeStrands.endpoints.RealizesPermutation (cross k e he) (twist k) :=
  .negativeTangle (connects k e he).realizes (connects k e he) (standard k e he)

lemma hasCrossing : HasCrossing Three k.toNat (some (isPositive e.val)) (cross k e he).all := by
  rw [cross, RegularTangle.all_withWeight]
  exact ⟨_, (connects k e he).realizes, standard k e he, crossingList k e he⟩

def identityTangle : RegularTangle site :=
  RegularTangle.withWeight ThreeStrands.endpoints.singleWeight ThreeStrands.endpoints.through

lemma realizesPermutation_identityTangle :
    ThreeStrands.endpoints.RealizesPermutation identityTangle (.refl _) :=
  .negativeTangle (Realizes.through _) .connects_constantBraid (row_standard inStandardPosition)

abbrev neg (k) := cross k minus minus_neg.ne

abbrev pos (k) := cross k plus plus_pos.ne'

lemma crossingTriple :
    CrossingTriple Three k.toNat (neg k).all (ThreeStrands.pos k).all identityTangle.all where
  neg := by rw [← show isPositive minus.val = false from decide_eq_false minus_neg.not_gt]
            exact hasCrossing k minus _
  pos := by rw [← show isPositive plus.val = true from decide_eq_true plus_pos]
            exact hasCrossing k plus _
  nil := by rw [identityTangle,RegularTangle.all_withWeight]; exact .straight inStandardPosition _

def optionalCrossing (k b : Bool) : RegularTangle site :=
  cond b (ThreeStrands.pos k) identityTangle

def swap (k b : Bool) : Equiv.Perm Three :=
  cond b (twist k) (.refl _)

lemma realizesPermutation_optionalCrossing (k b : Bool) :
    ThreeStrands.endpoints.RealizesPermutation (optionalCrossing k b) (swap k b) := by
  cases b
  · exact realizesPermutation_identityTangle
  · exact realizesPermutation_cross _ _ _

def tripleStack (a b c : Bool) :=
  ThreeStrands.endpoints.join (ThreeStrands.endpoints.join (optionalCrossing false a)
      (optionalCrossing true b)) (optionalCrossing false c)

def shuffle (a b c : Bool) :=
  ((swap false a).trans (swap true b)).trans (swap false c)

lemma realizesPermutation_tripleStack (a b c : Bool) :
    ThreeStrands.endpoints.RealizesPermutation (tripleStack a b c) (shuffle a b c) :=
  .join (.join (realizesPermutation_optionalCrossing ..) (realizesPermutation_optionalCrossing ..))
    (realizesPermutation_optionalCrossing ..)

end ThreeStrands
end Crossing

namespace OrdinaryTheory
open Crossing.ThreeStrands

abbrev crossingCategory (A : OrdinaryTheory) := A.interpretation.category site.forgetWeights

abbrev crossingObj (A : OrdinaryTheory) (x : RegularTangle site) : A.crossingCategory :=
  A.interpretation.eval (ClosedTerm.of A.labels x.forgetWeights)

abbrev crossingCone (A : OrdinaryTheory) (k) (J : A.crossingCategory) :=
  A.crossingCategory.Crossing (A.crossingObj (neg k)) (A.crossingObj (pos k))
    (A.crossingObj identityTangle) J

lemma CrossingTriangles.crossingCone {A : OrdinaryTheory} (h : A.CrossingTriangles) (k) :
    ∃ J, Nonempty (A.crossingCone k J) :=
  h _ (fun _ => inStandardPosition) (crossingTriple k)

abbrev double (A : OrdinaryTheory) (X Y : A.crossingCategory) : A.crossingCategory :=
  (A.binary (.pure A.labels stackingOp.forgetWeights)).op.obj (X, Y)

structure CrossingRelations (A : OrdinaryTheory) : Prop where
  through {J} : A.crossingCone false J → A.crossingCategory.Isomorphic (A.double J (A.crossingObj identityTangle)) J
  triple {J L} : A.crossingCone false J → A.crossingCone true L →
    A.crossingCategory.Isomorphic (A.double (A.double J L) J) J

end OrdinaryTheory

end

end OAI.Geometry.Skein.WeightedTangle
