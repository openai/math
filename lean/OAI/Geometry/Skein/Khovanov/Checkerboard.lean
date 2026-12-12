import OAI.Geometry.Skein.Khovanov.Subdivision

/-!
Comparing the vertical order and slopes of strands in each column gives a parity coloring of arc
ends compatible with crossings.
-/

/-! ## The planar picture read by each column -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
variable {D : FramedCurve} (e : ColumnSubdivision D)

abbrev Node := e.toArcSubdivision.Vertex

abbrev successor := e.toArcSubdivision.next

abbrev abscissa (x : e.Node) := height e.direction (x : DiagramSpace)

abbrev strandArc (x : e.Node) := e.toArcSubdivision.arc x|>.arc
local notation "V" => e.toArcSubdivision
variable (x : e.Node)

lemma height_first : read e.direction V x (lo V x) = e.abscissa x :=
  congrArg (height e.direction) (e.start_eq x)

lemma bound_ne : e.abscissa x ≠ e.abscissa (e.successor x) :=
  fun h => (lo_lt_hi _ _).ne (read_inj e.direction V x e.containsCritical
      (left_mem_Icc.mpr (lo_lt_hi _ _).le) (right_mem_Icc.mpr (lo_lt_hi _ _).le)
      ((e.height_first x).trans h))

open Classical in
def head (x : e.Node) := if e.abscissa x < e.abscissa (e.successor x) then x else e.successor x

open Classical in
def tail (x : e.Node) := if e.abscissa x < e.abscissa (e.successor x) then e.successor x else x

lemma endpoints_of_east (t : e.abscissa x < e.abscissa (e.successor x)) :
    e.head x = x ∧ e.tail x = e.successor x :=
  ⟨ite_eq_left t, ite_eq_left t⟩

lemma endpoints_of_west (t : e.abscissa (e.successor x) < e.abscissa x) :
    e.head x = e.successor x ∧ e.tail x = x :=
  ⟨ite_eq_right t.not_gt, ite_eq_right t.not_gt⟩

def lowX := e.abscissa (e.head x)

def highX := e.abscissa (e.tail x)

abbrev xInterior := Ioo (lowX e x) (highX e x)

abbrev xInterval := Icc (lowX e x) (highX e x)

lemma bounded : lowX e x < highX e x := by
  unfold lowX highX; rcases lt_or_gt_of_ne (e.bound_ne x) with p|p;
  · rw [(e.endpoints_of_east _ p).1, (e.endpoints_of_east _ p).2]; exact p
  rw [(e.endpoints_of_west _ p).1, (e.endpoints_of_west _ p).2]; exact p

abbrev Eastward := e.abscissa x < e.abscissa (e.successor x)

lemma height_lt_of_west (n : ¬Eastward e x) : e.abscissa (e.successor x) < e.abscissa x :=
  lt_of_le_of_ne (le_of_not_gt n) (Ne.symm (e.bound_ne x))

lemma increasing_of_east (t : Eastward e x) : StrictMonoOn (read e.direction V x) (domain V x) :=
  (height_continuous e.direction V x).strictMonoOn_of_injOn_Icc (lo_lt_hi _ _).le
    ((e.height_first x).symm ▸ t.le) (read_inj e.direction V x e.containsCritical)

lemma decreasing_of_west (t : ¬Eastward e x) : StrictAntiOn (read e.direction V x) (domain V x) :=
  (height_continuous e.direction V x).strictAntiOn_of_injOn_Icc (lo_lt_hi _ _).le
    ((e.height_first x).symm ▸ (height_lt_of_west e x t).le)
    (read_inj e.direction V x e.containsCritical)

lemma range_xInterval : read e.direction V x '' domain V x = xInterval e x := by
  rcases lt_or_gt_of_ne (e.bound_ne x) with p|p
  · rw [xInterval, lowX, highX, (e.endpoints_of_east _ p).1, (e.endpoints_of_east _ p).2, ← e.height_first x]; exact (height_continuous e.direction V x).image_Icc_of_monotoneOn (lo_lt_hi _ _).le (e.increasing_of_east x p).monotoneOn
  rw [xInterval, lowX, highX, (e.endpoints_of_west _ p).1, (e.endpoints_of_west _ p).2, ← e.height_first x]; exact (height_continuous e.direction V x).image_Icc_of_antitoneOn (lo_lt_hi _ _).le (e.decreasing_of_west x p.not_gt).antitoneOn

lemma range_xInterior : read e.direction V x '' middle V x = xInterior e x := by
  rcases lt_or_gt_of_ne (e.bound_ne x) with p|p
  · rw [xInterior, lowX, highX, (e.endpoints_of_east _ p).1, (e.endpoints_of_east _ p).2, ← e.height_first x]; exact (height_continuous e.direction V x).image_Ioo_of_strictMonoOn (lo_lt_hi _ _).le (e.increasing_of_east x p)
  rw [xInterior, lowX, highX, (e.endpoints_of_west _ p).1, (e.endpoints_of_west _ p).2, ← e.height_first x]; exact (height_continuous e.direction V x).image_Ioo_of_strictAntiOn (lo_lt_hi _ _).le (e.decreasing_of_west x p.not_gt)

lemma image_height : height e.direction '' (e.strandArc x).traceSet = e.xInterval x := by
  rw [traceSet, image_image]; exact e.range_xInterval x

lemma image_height_open : height e.direction '' (e.strandArc x).openArc = e.xInterior x := by
  rw [openArc, image_image]; exact e.range_xInterior x

lemma height_injOn : InjOn (height e.direction) (e.strandArc x).traceSet := by
  rintro _ ⟨s, m, rfl⟩ _ ⟨r, k, rfl⟩ q; exact congrArg _ (read_inj e.direction V x e.containsCritical m k q)

private def heightHomeomorph : ((e.strandArc x).traceSet) ≃ₜ e.xInterval x := by
  let f (z : (e.strandArc x).traceSet) : e.xInterval x :=
    ⟨height e.direction z.val, e.image_height x ▸ mem_image_of_mem (height e.direction) z.prop⟩
  have m : Bijective f := by
    refine ⟨fun x y h => Subtype.ext (e.height_injOn _ x.prop y.prop (congrArg Subtype.val h)),
        fun t => ?_⟩
    obtain ⟨k, i, v⟩ := e.image_height x|>.symm.subset t.prop; exact ⟨⟨k, i⟩, Subtype.ext v⟩
  letI := isCompact_iff_compactSpace.mp ((isCompact_Icc.image_of_continuousOn (e.strandArc x).continuousOn) : IsCompact (e.strandArc x).traceSet)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f m)
    (Continuous.subtype_mk ((height e.direction).continuous.comp continuous_subtype_val) _)

open Classical in
def graph (t : ℝ) :=
  if h : t ∈ e.xInterval x then (e.heightHomeomorph x|>.symm ⟨t, h⟩).val else (0 : DiagramSpace)

variable {t : ℝ}

lemma graph_eq_inverse (p : t ∈ xInterval e x) :
    graph e x t = (heightHomeomorph e x|>.symm ⟨t, p⟩).val :=
  dite_eq_left p

lemma graph_mem_arc (m : t ∈ xInterval e x) : graph e x t ∈ (e.strandArc x).traceSet :=
  e.graph_eq_inverse x m|>.symm ▸ Subtype.prop _

lemma height_graph (m : t ∈ xInterval e x) : height e.direction (graph e x t) = t := by
  rw [e.graph_eq_inverse x m]; exact congrArg Subtype.val ((heightHomeomorph e x).apply_symm_apply (⟨t, m⟩ : e.xInterval x))

lemma graph_height {p : DiagramSpace} (v : p ∈ (e.strandArc x).traceSet) :
    graph e x (height e.direction p) = p := by
  have i : height e.direction p ∈ xInterval e x := e.image_height x ▸ mem_image_of_mem _ v
  exact e.height_injOn x (e.graph_mem_arc x i) v (e.height_graph x i)

lemma graph_mem_interior (m : t ∈ xInterior e x) : graph e x t ∈ (e.strandArc x).openArc := by
  obtain ⟨k, i, j⟩ := e.image_height_open x|>.symm.subset m
  rw [← j, graph_height e x ((e.strandArc x).openArc_traceSet i)]; exact i

lemma continuousOn_graph : ContinuousOn (graph e x) (xInterval e x) := by
  rw [continuousOn_iff_continuous_domRestrict]; exact ((continuous_subtype_val.comp (heightHomeomorph e x).symm.continuous).congr (fun x => (graph_eq_inverse _ _ x.prop).symm))

lemma first : graph e x (e.abscissa x)=x.val := e.graph_height x (e.start_eq x ▸ (e.strandArc x).start_mem_traceSet)

lemma last : graph e x (e.abscissa (e.successor x)) = (e.successor x).val :=
  e.graph_height x (e.strandArc x).end_mem_traceSet

lemma up_here : graph e x (lowX e x) = (head e x).val := by
  rcases lt_or_gt_of_ne (e.bound_ne x) with p|p; rw [lowX,(e.endpoints_of_east _ p).1,first]; rw [lowX,(e.endpoints_of_west _ p).1,last]

lemma down_here : graph e x (highX e x) = (tail e x).val := by
  rcases lt_or_gt_of_ne (e.bound_ne x) with p|p; rw [highX,(e.endpoints_of_east _ p).2,last]; rw [highX,(e.endpoints_of_west _ p).2,first]

lemma columnOut (y : e.Node) : e.abscissa y ∉ xInterior e x := by
  intro h; let r := graph e x (e.abscissa y)
  have i : r ∈ (e.strandArc x).openArc := graph_mem_interior e x h; let d := (e.strandArc x).trace_subset ((e.strandArc x).openArc_traceSet i)
  exact Set.disjoint_left.mp (e.interior_avoids_vertices x) i
    (e.fullColumn y ⟨d, e.height_graph x (Ioo_subset_Icc_self h)⟩)

abbrev SameInterval (y : e.Node) := e.lowX x = e.lowX y ∧ e.highX x = e.highX y

lemma sameInterval_of_overlap (y : e.Node) (i : t ∈ xInterior e x) (w : t ∈ xInterior e y) :
    e.SameInterval x y := by
  have t := e.columnOut x (head e y); have a := e.columnOut x (tail e y); have d := e.columnOut y (head e x); have b := e.columnOut y (tail e x)
  change _ ∉ _ at t
  unfold SameInterval xInterior lowX highX at *; grind

lemma meet_L (y : e.Node) (m : e.lowX x = e.lowX y) : e.SameInterval x y := by
  let s := min (highX e x) (highX e y)
  have p : lowX e x < s := lt_min (e.bounded x) (m ▸ e.bounded y)
  obtain ⟨r, h, t⟩ := exists_between p; exact sameInterval_of_overlap e x y ⟨h, t.trans_le (min_le_left ..)⟩ ⟨m ▸ h, t.trans_le (min_le_right ..)⟩

lemma meet_U (y : e.Node) (m : e.highX x = e.highX y) : e.SameInterval x y := by
  let s := max (lowX e x) (lowX e y)
  have p : s < highX e x := max_lt (e.bounded x) (m ▸ e.bounded y)
  obtain ⟨r, h, t⟩ := exists_between p; exact sameInterval_of_overlap e x y ⟨lt_of_le_of_lt (le_max_left ..) h, t⟩ ⟨lt_of_le_of_lt (le_max_right ..) h, m ▸ t⟩

abbrev verticalCoord := yCoord.comp XY

abbrev ypos := verticalCoord ∘ e.graph x

lemma continuousOn_ypos : ContinuousOn (e.ypos x) (e.xInterior x) :=
  verticalCoord.continuous.comp_continuousOn ((e.continuousOn_graph x).mono Ioo_subset_Icc_self)

lemma y_ne {x y : e.Node} (j : t ∈ xInterior e x) (k : t ∈ xInterior e y) (t' : x ≠ y) :
    e.ypos x t ≠ e.ypos y t := by
  intro r; have m := (shearedCoord_ext e.direction.shear (x := XY (e.graph x t)) (y := XY (e.graph y t))).2 ⟨(e.height_graph x (Ioo_subset_Icc_self j)).trans (e.height_graph y (Ioo_subset_Icc_self k)).symm, r⟩
  let z := e.graph x t; have v := e.graph_mem_interior x j; have w := e.graph_mem_interior y k; let H : DoublePoint (graph e x t) (graph e y t) (D := D) := ⟨⟨(e.strandArc x).trace_subset ((e.strandArc x).openArc_traceSet v), (e.strandArc y).trace_subset ((e.strandArc y).openArc_traceSet w), m⟩, fun h => Set.disjoint_left.mp (e.apart x y t') v (h.symm ▸ w)⟩
  exact Set.disjoint_left.mp (e.interior_avoids_vertices x) v (e.containsCrossings
      ⟨(z, e.graph y t), H, rfl⟩)

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
variable {D : FramedCurve} (e : ColumnSubdivision D)

abbrev Flag := e.Node × Bool

-- True end is going forward physically from vertex (outgoing, low t).
abbrev endP (x : e.Node) (b : Bool) := if b then x else e.successor x

def endpoint (x : e.Node) (b : Bool) := if b then e.head x else e.tail x

open Classical in
/-- Sign #1 means the starting end of the *arc* at this vertex. -/
def lowToX (x : e.Flag) : e.Flag := if e.Eastward x.1 then x else (x.1, !x.2)

lemma whenEast {x : e.Flag} (m : e.Eastward x.1) : e.lowToX x = x := by
  classical unfold lowToX; rw [ite_eq_left m]

lemma whenWest {x : e.Flag} (m : ¬ e.Eastward x.1) : e.lowToX x = (x.1, !x.2) := by
  classical unfold lowToX; rw [ite_eq_right m]

@[simp] lemma lowToX_x (x : e.Flag) : (e.lowToX x).1 = x.1 := by unfold lowToX; split_ifs <;> rfl

lemma reorder_involutive (x : e.Flag) : e.lowToX (e.lowToX x) = x := by
  by_cases m : e.Eastward x.1; rw [e.whenEast m, e.whenEast m]; rw [e.whenWest m, e.whenWest (x := (x.1, !x.2)) m]; simp

lemma endpoint_eq_reorder (x : e.Flag) :
    e.endP (e.lowToX x).1 (e.lowToX x).2 = e.endpoint x.1 x.2 := by
  rw [lowToX_x]; unfold endpoint; by_cases m : e.Eastward x.1
  · rw [e.whenEast m, e.endpoints_of_east x.1 m|>.1, e.endpoints_of_east _ m|>.2]
  rw [e.whenWest m, (e.endpoints_of_west x.1 (e.height_lt_of_west _ m)).1,
      (e.endpoints_of_west x.1 (e.height_lt_of_west _ m)).2]
  cases x with | mk x p => cases p <;> rfl

/-- End point v for each arc-side pair. -/
def incidentFlags : e.Flag ≃ e.Flag where
  toFun p := (e.endP p.1 p.2, p.2)
  invFun p := (if p.2 then p.1 else e.successor.symm p.1, p.2)
  left_inv p := by rcases p with ⟨p,q⟩; cases q <;> simp [endP]
  right_inv p := by rcases p with ⟨p,q⟩; cases q <;> simp [endP]

def vertexFlags : e.Flag ≃ e.Flag :=
  (Equiv.mk e.lowToX e.lowToX e.reorder_involutive e.reorder_involutive).trans e.incidentFlags

@[simp] lemma endpoint_eq (x : e.Flag) : (e.vertexFlags x).1 = e.endpoint x.1 x.2 :=
  e.endpoint_eq_reorder x

abbrev upFlag (p : e.Node) := e.vertexFlags.symm (p, true)

abbrev downFlag (p : e.Node) := e.vertexFlags.symm (p, false)

lemma endpoint_upFlag (p : e.Node) : e.endpoint (e.upFlag p).1 (e.upFlag p).2 = p := by
  rw [← e.endpoint_eq, upFlag, e.vertexFlags.apply_symm_apply]

lemma endpoint_downFlag (p : e.Node) : e.endpoint (e.downFlag p).1 (e.downFlag p).2 = p := by
  rw [← e.endpoint_eq, downFlag, e.vertexFlags.apply_symm_apply]

lemma upFlag_or_downFlag (p : e.Flag) :
    p = e.upFlag (e.endpoint p.1 p.2) ∨ p = e.downFlag (e.endpoint p.1 p.2) := by
  rw [← e.endpoint_eq]; generalize w : e.vertexFlags p = v; rcases v with ⟨v, q⟩; cases q; right; apply e.vertexFlags.injective; rw [w, downFlag, e.vertexFlags.apply_symm_apply]; left; apply e.vertexFlags.injective; rw [w, upFlag, e.vertexFlags.apply_symm_apply]

lemma pair_diff (p : e.Node) : e.upFlag p ≠ e.downFlag p :=
  e.vertexFlags.symm.injective.ne (by simp)
-- Stem point values, direction of flags.
namespace FlagPosition
variable (v : e.Flag)

abbrev point := e.endpoint v.1 v.2

abbrev abscissa := e.abscissa (point e v)

lemma abscissa_eq_lowX (m : v.2 = true) : FlagPosition.abscissa e v = e.lowX v.1 := by
  unfold FlagPosition.abscissa point; rw [m]; rfl

lemma abscissa_eq_highX (m : v.2 = false) : FlagPosition.abscissa e v = e.highX v.1 := by
  unfold FlagPosition.abscissa point; rw [m]; rfl

lemma at_point : e.graph v.1 (FlagPosition.abscissa e v) = (point e v).val := by
  rcases v with ⟨v, b⟩; cases b; exacts [e.down_here v, e.up_here v]

lemma at_xInterval : FlagPosition.abscissa e v ∈ e.xInterval v.1 := by
  rcases v with ⟨v, b⟩; cases b; exacts [right_mem_Icc.mpr (e.bounded v).le, left_mem_Icc.mpr (e.bounded v).le]

lemma upLow (p : e.Node) : (upFlag e p).2 = true ↔ e.Eastward p := by
  change (e.lowToX (p, true)).2 = true ↔ _; by_cases m : e.Eastward p; rw [e.whenEast m]; exact iff_of_true rfl m; rw [e.whenWest m]; exact iff_of_false (by simp) m

lemma downHigh (p : e.Node) : (downFlag e (e.successor p)).2 = false ↔ e.Eastward p := by
  change (e.lowToX (_, false)).2 = false ↔ _
  dsimp only
  simp only [ite_false, Bool.false_eq_true]
  rw [e.successor.symm_apply_apply]
  by_cases m : e.Eastward p; rw [e.whenEast m]; exact iff_of_true rfl m; rw [e.whenWest m]; exact iff_of_false (by simp) m

/-- Root flags lie on same exact border including y-coordinate. -/
def Coincide (x y : e.Node) := XY (x : DiagramSpace) = XY (y : DiagramSpace)

lemma coincide_iff (x y : e.Node) :
    Coincide e x y ↔ e.abscissa x = e.abscissa y ∧ verticalCoord (x : DiagramSpace) =
      verticalCoord (y : DiagramSpace) :=
  shearedCoord_ext ..

lemma sameInterval_of_flags {f g : e.Flag} (p : f.2 = g.2) (m : FlagPosition.abscissa e f =
      FlagPosition.abscissa e g) :
    e.SameInterval f.1 g.1 := by
  rcases f with ⟨x, r⟩; rcases g with ⟨y, u⟩; change r = u at p
  subst u; cases r; exacts [e.meet_U _ _ m, e.meet_L _ _ m]

lemma abscissa_eq (b : Bool) {x y : e.Node} (m : e.SameInterval x y) :
    FlagPosition.abscissa e (x, b) = FlagPosition.abscissa e (y, b) := by
  cases b; exacts [m.2, m.1]

end FlagPosition

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

/-! ## Orders at planar vertices (from a horizontal counting argument, not Jordan) -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition
variable {D : FramedCurve} (e : ColumnSubdivision D) (x : e.Node)
variable {t : ℝ} {v k y : e.Node} {f g : e.Flag}

structure Below (x y : e.Node) : Prop where
  sameInterval : e.SameInterval x y
  lt_on_interior : ∀ t ∈ e.xInterior x, e.ypos x t < e.ypos y t

namespace Below

lemma xInterior (i : Below e v y) : e.xInterior v = e.xInterior y :=
  congrArg₂ Ioo i.sameInterval.1 i.sameInterval.2

lemma of_lt_at_point (p : t ∈ e.xInterior v) (q : t ∈ e.xInterior y) (h : e.ypos v t < e.ypos y t) :
    Below e v y := by
  have m := e.sameInterval_of_overlap v y p q; have u : Ioo (lowX e v) (highX e v) = e.xInterior y := congrArg₂ Ioo m.1 m.2
  refine ⟨m, fun s v => ?_⟩
  by_contra! z
  obtain ⟨a, k, b⟩ :=
    isPreconnected_Ioo.intermediate_value₂ p v (e.continuousOn_ypos _)
      (u ▸ e.continuousOn_ypos y) h.le z
  exact e.y_ne k (u ▸ k) (fun f => h.ne (f ▸ rfl)) b

lemma lt_or (i : e.SameInterval v y) (h : v ≠ y) : Below e v y ∨ Below e y v := by
  obtain ⟨a, r, f⟩ := exists_between (e.bounded v)
  have p : a ∈ e.xInterior v := ⟨r, f⟩; have m : a ∈ e.xInterior y := (show e.xInterior v = e.xInterior y from congrArg₂ Ioo i.1 i.2) ▸ p
  rcases lt_or_gt_of_ne (e.y_ne p m h) with t|t; exacts [Or.inl (of_lt_at_point e p m t), Or.inr (of_lt_at_point e m p t)]

lemma asymm (i : Below e v y) : ¬Below e y v := by
  intro h; obtain ⟨u, m, v⟩ := exists_between (e.bounded v)
  exact lt_asymm (i.lt_on_interior _ (show u ∈ _ from ⟨m, v⟩)) (h.lt_on_interior u
      (i.xInterior e ▸ (show u ∈ _ from ⟨m, v⟩)))

lemma irrefl (i : e.Node) : ¬Below e i i := fun h => asymm e h h

lemma tails_low {x y : e.Node} (i : Below e x y) :
    verticalCoord (e.head x).val ≤ verticalCoord (e.head y).val := by
  let f (s : ℝ) := e.ypos x s; let g (s) := e.ypos y s
  have H : f (e.lowX x) = verticalCoord (e.head x).val := congrArg verticalCoord (e.up_here _); have G : g (e.lowX x) = verticalCoord (e.head y).val := (congrArg g i.sameInterval.1).trans (congrArg verticalCoord (e.up_here y))
  rw [← H, ← G];
  have t := (left_mem_Icc.mpr (e.bounded x).le); have d : e.xInterval x = e.xInterval y := congrArg₂ Icc i.sameInterval.1 i.sameInterval.2
  have v : e.xInterior x ∈𝓝[>] e.lowX x := Ioo_mem_nhdsGT (e.bounded x); let s := mem_of_superset v (Ioo_subset_Icc_self)
  exact le_of_tendsto_of_tendsto (f := f) (g := g) ((verticalCoord.continuous.comp_continuousOn
        (e.continuousOn_graph x) _ t).mono_of_mem_nhdsWithin s)
    ((verticalCoord.continuous.comp_continuousOn (e.continuousOn_graph y) _
        (d ▸ t)).mono_of_mem_nhdsWithin (d ▸ s)) (Filter.Eventually.mono v
      (fun s v => (i.lt_on_interior s v).le))

lemma tails_high {x y : e.Node} (i : Below e x y) :
    verticalCoord (e.tail x).val ≤ verticalCoord (e.tail y).val := by
  let f (s : ℝ) := e.ypos x s; let g (s) := e.ypos y s
  have H : f (e.highX x) = verticalCoord (e.tail x).val := congrArg verticalCoord (e.down_here _); have G : g (e.highX x) = verticalCoord (e.tail y).val := (congrArg g i.sameInterval.2).trans (congrArg verticalCoord (e.down_here y))
  rw [← H, ← G];
  have t := (right_mem_Icc.mpr (e.bounded x).le); have d : e.xInterval x = e.xInterval y := congrArg₂ Icc i.sameInterval.1 i.sameInterval.2
  have v : e.xInterior x ∈𝓝[<] e.highX x := Ioo_mem_nhdsLT (e.bounded x); let s := mem_of_superset v (Ioo_subset_Icc_self)
  exact le_of_tendsto_of_tendsto (f := f) (g := g) ((verticalCoord.continuous.comp_continuousOn
        (e.continuousOn_graph x) _ t).mono_of_mem_nhdsWithin s)
    ((verticalCoord.continuous.comp_continuousOn (e.continuousOn_graph y) _
        (d ▸ t)).mono_of_mem_nhdsWithin (d ▸ s)) (Filter.Eventually.mono v
      (fun s v => (i.lt_on_interior s v).le))

lemma ends {f g : e.Flag} (p : f.2 = g.2) (i : Below e f.1 g.1) :
    verticalCoord (point e f).val ≤ verticalCoord (point e g).val := by
  rcases f with ⟨x, v⟩; rcases g with ⟨y, u⟩; change v = u at p; subst u; cases v; exacts [i.tails_high e, i.tails_low e]

lemma along {f g : e.Flag} (p : f.2 = g.2) (h : FlagPosition.abscissa e f =
      FlagPosition.abscissa e g) (v : verticalCoord (point e f).val < verticalCoord
      (point e g).val) :
    Below e f.1 g.1 := by
  refine (lt_or e (sameInterval_of_flags e p h) (fun q => ?_)).resolve_right
    (fun k => not_lt.mpr (ends e p.symm k) v)
  exact ne_of_lt v (congrArg (fun u => verticalCoord (point e u).val) (Prod.ext q p))

end Below

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition
variable {D : FramedCurve} (e : ColumnSubdivision D) (x : e.Node)
variable {t : ℝ} {v k y : e.Node} {f g : e.Flag}

abbrev Parity := ZMod 2

lemma add_self (x : Parity) : x+x = 0 := by fin_cases x <;> decide

lemma eq_zero_or_one (x : Parity) : x = 0 ∨ x = 1 := by fin_cases x; left; rfl; right; rfl

lemma ne_add_one (x : Parity) : x ≠ x+1 :=
  fun e => zero_ne_one (add_left_cancel ((add_zero x).trans e))

open Classical in
def weight (p : Prop) : Parity := if p then 1 else 0

lemma weight_true {p : Prop} (h : p) : weight p = 1 := by classical simp [weight, h]

lemma weight_false {p : Prop} (h : ¬p) : weight p = 0 := by classical rw [weight, ite_eq_right h]

lemma weight_disjoint {p q : Prop} (n : ¬(p ∧ q)) : weight (p ∨ q) = weight p+weight q := by
  classical unfold weight; split_ifs <;> grind

abbrev sameColumn (x y : e.Node) := e.abscissa x = e.abscissa y

def counts (v : e.Node) (w : Bool) :=
  ∑ x : Flag e, weight (x.2 = w ∧ sameColumn e (point e x) v ∧ verticalCoord (point e x).val <
      verticalCoord v.val)

lemma counts_seq (p : Coincide e v k) (b : Bool) : counts e v b = counts e k b := by
  rcases (coincide_iff e v k).1 p with ⟨p, q⟩; unfold counts sameColumn; simp only [p, q]

lemma counts_balanced (v : e.Node) : counts e v true = counts e v false := by
  suffices h :
      counts e v true + counts e v false = 0 from add_left_cancel
        (h.trans (add_self (counts e v true)).symm) |>.symm
  let g (x : Flag e) : Prop :=
    sameColumn e (point e x) v ∧ verticalCoord (point e x).val < verticalCoord v.val
  let w (x : e.Node) := sameColumn e x v ∧ verticalCoord x.val < verticalCoord v.val
  unfold counts; rw [← Finset.sum_add_distrib]; change ∑ x : Flag e, (weight (x.2 = true ∧ g x) + weight (x.2 = false ∧ g x)) = _
  have z (x : e.Flag) :
      weight (x.2 = true ∧ g x)+weight (x.2 = false ∧ g x) = weight (w (point e x)) := by
    rw [← weight_disjoint (by grind)]; exact congrArg weight (propext (by
      change _ ↔ g x; cases k : x.2 <;> simp))
  simp_rw [z]; rw [← e.vertexFlags.symm.sum_comp (fun x => weight (w (point e x)))]
  simp_rw [point, ← e.endpoint_eq, Equiv.apply_symm_apply, Fintype.sum_prod_type, Fintype.sum_bool, add_self, Finset.sum_const_zero]

lemma counts_any (x : e.Node) (p q : Bool) : counts e x p = counts e x q := by
  cases p <;> cases q; rfl; exact (counts_balanced e x).symm; exact counts_balanced e x; rfl

def arcRank (v : e.Node) := ∑ x : e.Node, weight (Below e x v)

def tied (f g : e.Flag) := f.2 = g.2 ∧ Coincide e (point e f) (point e g) ∧ f ≠ g

lemma tied_symm {f g : e.Flag} (m : tied e f g) : tied e g f :=
  ⟨m.1.symm, Eq.symm m.2.1, m.2.2.symm⟩

lemma rank_eq_count_add (f : e.Flag) :
    arcRank e f.1 = counts e (point e f) f.2 + ∑ x : e.Flag,
      weight (tied e x f ∧ Below e x.1 f.1) := by
  let q (x : e.Flag) := x.2 = f.2
  let g x := Below e x f.1; let k (x : e.Flag) := x.2 = f.2 ∧ sameColumn e (point e x) (point e f) ∧ verticalCoord (point e x).val < verticalCoord (point e f).val
  have h (x : e.Flag) : weight (q x ∧ g x.1) = weight (k x)+ weight (tied e x f ∧ g x.1) := by
    have v : q x ∧ g x.1 ↔ k x ∨ tied e x f ∧ g x.1 := by
      refine ⟨fun ⟨h, a⟩ => ?_, fun v => ?_⟩
      · have j := Below.ends e (f := x) (g := f) h a; let m : FlagPosition.abscissa e x = FlagPosition.abscissa e f := by
          rcases f with ⟨f, t⟩; rcases x with ⟨x, u⟩; change u = t at h; subst t; exact abscissa_eq e u a.sameInterval
        rcases j.lt_or_eq with j|j
        · exact Or.inl ⟨h, m, j⟩
        exact Or.inr ⟨⟨h, (coincide_iff ..).2 ⟨m, j⟩, fun v => Below.irrefl _ _
              (by simpa only [v] using a)⟩, a⟩
      rcases v with v|⟨r,t⟩; exacts [⟨v.1, Below.along e (f:=x) (g:=f) v.1 v.2.1 v.2.2⟩,⟨r.1,t⟩]
    rw [v]; exact weight_disjoint fun m => m.1.2.2.ne ((coincide_iff ..).1 m.2.1.2.1).2
  unfold counts; rw [← Finset.sum_add_distrib]; change ∑ x : e.Node, weight (g x) = ∑ x : Flag e, (weight (k x)+weight (tied e x f ∧ g x.1)); simp_rw [← h]
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x t
  rw [Fintype.sum_bool]; unfold q; cases f.2 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, weight_false (not_false : ¬False), zero_add, add_zero]

lemma arcRank_of_untied (f : e.Flag) (h : ∀ x : e.Flag,¬ tied e x f) :
    arcRank e f.1 = counts e (point e f) f.2 := by
  rw [rank_eq_count_add e f, Finset.sum_eq_zero (fun t _ => weight_false (fun a => h t a.1)),
      add_zero]

lemma arcRank_of_unique_tie {f g : e.Flag} (p : tied e f g) (u : ∀ x : e.Flag, tied e x g→x = f) :
    arcRank e g.1 = counts e (point e g) g.2+ weight (Below e f.1 g.1) := by
  classical rw [rank_eq_count_add e g, Finset.sum_eq_single f]
  · simp only [p, true_and]
  · exact fun x _ t => weight_false (fun a => t (u x a.1))
  exact fun m => (m (Finset.mem_univ _)).elim

lemma sameInterval_of_tied {f g : e.Flag} (t : tied e f g) : e.SameInterval f.1 g.1 :=
  sameInterval_of_flags e t.1 ((coincide_iff ..).1 t.2.1).1

lemma arcRanks_ne {f g : e.Flag} (t : tied e f g) (p : ∀ x : e.Flag, tied e x g → x = f)
    (r : ∀ x : e.Flag, tied e x f → x = g) :
  arcRank e f.1 ≠ arcRank e g.1 := by
  rw [arcRank_of_unique_tie e t p, arcRank_of_unique_tie e (tied_symm e t) r, counts_seq e t.2.1,
      t.1]
  rcases Below.lt_or e (sameInterval_of_tied e t) (fun h=> t.2.2 (Prod.ext h t.1)) with i|i
  · rw [weight_true i, weight_false (i.asymm e), add_zero]; exact ne_add_one _
  rw [weight_true i, weight_false (i.asymm e), add_zero]; exact (ne_add_one _).symm

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile

/-! Slopes at occupied flags. -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Path

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition
variable {D : FramedCurve} {c : OrientedStrandChart D} (e : ColumnSubdivision D) (x : e.Node)
variable {t : ℝ} {v k y : e.Node} {f g : e.Flag}

def horizontalSpeed (v : e.Node) :=
  (height e.direction) (DoublePoints.positiveTangent D (v : DiagramSpace))

abbrev verticalSpeed (p : e.Node) :=
  verticalCoord (DoublePoints.positiveTangent D (p : DiagramSpace))

lemma horizontalSpeed_ne (p : (v : DiagramSpace) ∉ criticalSet D e.direction.shear) :
    horizontalSpeed e v ≠ 0 :=
  fun h => p ⟨e.mem _, h⟩

lemma arrow_speed {p : DiagramSpace} (i : p ∈ c.chart.source) (h : p ∈ D.support) :
    ∃ s : ℝ, s > 0 ∧ c.positiveTangent p = s • DoublePoints.positiveTangent D p := by
  obtain ⟨s, i, m⟩ := positiveTangent_proportional c h i; exact ⟨s⁻¹, inv_pos.mpr i, by rw [m, inv_smul_smul₀ i.ne']⟩

local notation "V" => e.toArcSubdivision

lemma derivative (p : t ∈ domain V x) {v : e.Node} (h : route V x t = (v : DiagramSpace)) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (read e.direction V x) (a * horizontalSpeed e v) t := by
  let c := e.chart x
  have m : c.parametrize t = v.val := (congrFun (e.strand_eq_chart x) t).symm.trans h
  let g := e.interval_subset x p
  obtain ⟨a, A, q⟩ :=
    arrow_speed (c := c) (c.parametrize_mem_source g) (c.parametrize_mem_support g)
  refine ⟨a, A, ?_⟩
  have w := (height e.direction).hasFDerivAt.comp_hasDerivAt t (c.hasDerivAt_parametrize g)
  rw [q, map_smul, m, smul_eq_mul] at w; unfold Height.read; rw [e.toArcSubdivision.strand_eq_chart]; exact w

private lemma incr_inv_l {f : ℝ → ℝ} {t l h : ℝ} (m : HasDerivAt f t l) (n : t ≠ 0) (i : l < h) :
    (StrictMonoOn f (Icc l h)→0 < t) ∧ (StrictAntiOn f (Icc l h)→t < 0) := by
  rcases lt_or_gt_of_ne n with v|v
  · obtain ⟨x, t, g⟩ :=
      Filter.Eventually.exists (inter_mem (Ioo_mem_nhdsGT i) (mem_nhdsWithin_of_mem_nhds
            (increasing m.neg (neg_pos.mpr v))))
    refine ⟨fun p => ?_, fun _ => v⟩; exact False.elim ((neg_lt_neg_iff.mp (g.1 t.1)).not_gt (p (left_mem_Icc.mpr i.le) (Ioo_subset_Icc_self t) t.1))
  obtain ⟨x, t, g⟩ := Filter.Eventually.exists (inter_mem (Ioo_mem_nhdsGT i) (mem_nhdsWithin_of_mem_nhds (increasing m v))); exact ⟨fun _ => v, fun p => False.elim ((g.1 t.1).not_gt (p (left_mem_Icc.mpr i.le) (Ioo_subset_Icc_self t) t.1))⟩

private lemma incr_inv_r {f : ℝ → ℝ} {t l h : ℝ} (m : HasDerivAt f t h) (n : t ≠ 0) (i : l < h) :
    (StrictMonoOn f (Icc l h)→0 < t) ∧ (StrictAntiOn f (Icc l h)→t < 0) := by
  rcases lt_or_gt_of_ne n with v|v
  · obtain ⟨x, t, g⟩ :=
      Filter.Eventually.exists (inter_mem (Ioo_mem_nhdsLT i) (mem_nhdsWithin_of_mem_nhds
            (increasing m.neg (neg_pos.mpr v))))
    refine ⟨fun p => ?_, fun _ => v⟩; exact False.elim ((neg_lt_neg_iff.mp (g.2 t.2)).not_gt (p (Ioo_subset_Icc_self t) (right_mem_Icc.mpr i.le) t.2))
  obtain ⟨x, t, g⟩ := Filter.Eventually.exists (inter_mem (Ioo_mem_nhdsLT i) (mem_nhdsWithin_of_mem_nhds (increasing m v))); exact ⟨fun _ => v, fun p => False.elim ((g.2 t.2).not_gt (p (Ioo_subset_Icc_self t) (right_mem_Icc.mpr i.le) t.2))⟩

private lemma eastward_iff_pos_start (t : horizontalSpeed e x ≠ 0) :
    e.Eastward x ↔ 0 < horizontalSpeed e x := by
  obtain ⟨s, p, q⟩ := derivative e x (left_mem_Icc.mpr (lo_lt_hi _ _).le) (h := e.start_eq x)
  have u := incr_inv_l q (mul_ne_zero p.ne' t) (lo_lt_hi e.toArcSubdivision x)
  exact ⟨fun T => pos_of_mul_pos_right (u.1 (e.increasing_of_east x T)) p.le,
      fun v => of_not_not (fun n => (u.2 (e.decreasing_of_west x n)).not_gt (mul_pos p v))⟩

private lemma eastward_iff_pos_end (t : horizontalSpeed e (e.successor x) ≠ 0) :
    e.Eastward x ↔ 0 < horizontalSpeed e (e.successor x) := by
  obtain ⟨s, p, q⟩ := derivative e x (right_mem_Icc.mpr (lo_lt_hi _ _).le) (h := e.end_eq_next x)
  have u := incr_inv_r q (mul_ne_zero p.ne' t) (lo_lt_hi e.toArcSubdivision x)
  exact ⟨fun T => pos_of_mul_pos_right (u.1 (e.increasing_of_east x T)) p.le,
      fun v => of_not_not (fun n => (u.2 (e.decreasing_of_west x n)).not_gt (mul_pos p v))⟩

lemma split_ends (t : horizontalSpeed e x ≠ 0) : (e.upFlag x).2 ≠ (e.downFlag x).2 := by
  have L := (upLow e x).trans (eastward_iff_pos_start e x t)
  have R : (e.downFlag x).2 = false ↔ 0 < horizontalSpeed e x := by
    have G :=
      (downHigh e (e.successor.symm x)).trans (eastward_iff_pos_end e (e.successor.symm x)
          (by rwa [Equiv.apply_symm_apply]))
    rwa [Equiv.apply_symm_apply] at G
  grind

abbrev ordinate (v : e.Node) : ℝ := verticalCoord (v : DiagramSpace)

def slope (x : e.Node) := verticalSpeed e x / horizontalSpeed e x

/-- A single local graph for all flags with root at x. -/
structure LocalGraph (v : e.Node) where
  y : ℝ→ℝ
  der : HasDerivAt y (slope e v) (e.abscissa v)
  self : y (e.abscissa v) = ordinate e v
  flags (f : e.Flag) (h : point e f = v) : y =ᶠ[𝓝[e.xInterval f.1] e.abscissa v] e.ypos f.1

lemma exists_graph (t : horizontalSpeed e x ≠ 0) : Nonempty (LocalGraph e x) := by
  obtain ⟨c, i⟩ := OrientedStrandChart.exists_chart (e.mem x)
  obtain ⟨a, p, w⟩ := arrow_speed (c := c) i (e.mem x)
  let L := height e.direction; let H := fun v => L (c.parametrize v); let s := c.parameter x.val
  have z : c.parametrize s = x.val := c.parametrize_parameter i (e.mem _); have m := c.parameter_mem i (e.mem x); have b : e.abscissa x = H s := congrArg L z.symm
  have h : HasDerivAt H (a*horizontalSpeed e x) s := by
    have h := L.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_parametrize (z := s) m); rw [z, w, map_smul] at h; exact h
  have holds_ (v : e.Flag) (p : point e v = x) : FlagPosition.abscissa e v = e.abscissa x :=
    congrArg (e.abscissa) p
  obtain ⟨P, J, F⟩ := trans_near rfl (G := H)
    ((c.domain_open.eventually_mem m).mono (fun y m => L.contDiff.contDiffAt.comp y (c.parametrize_td m))) h.hasFDerivAt (fun x q => (smul_eq_zero.mp q).resolve_right (mul_ne_zero p.ne' t))
  have u : P s = e.abscissa x := (F J).symm.trans b.symm
  let y (t : ℝ) := verticalCoord (c.parametrize (P.symm t)); have T : P.symm (e.abscissa x) = s := u ▸ P.symm_apply_apply J
  have H' : HasDerivAt P (a*horizontalSpeed e x) s :=
    h.congr_of_eventuallyEq ((P.open_source.eventually_mem J).mono fun _ i => (F i).symm)
  have P' : HasDerivAt P.symm (a*horizontalSpeed e x)⁻¹ (e.abscissa x) :=
    P.toOpenPartialHomeomorph.hasDerivAt_symm (a := e.abscissa x)
    (show e.abscissa x ∈ P.target from u ▸ P.mem_target J) (mul_ne_zero p.ne' t) (by change HasDerivAt P _ (P.symm (e.abscissa x)); rw [T]; exact H')
  have W : HasDerivAt (verticalCoord ∘ c.parametrize) (a • verticalSpeed e x) s := by
    have h := verticalCoord.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_parametrize (z := s) m); rw [z, w, map_smul] at h; exact h
  refine ⟨y, ?_, ?_, fun v j => ?_⟩
  · apply (W.scomp_of_eq _ P' T.symm).congr_deriv; unfold slope; simp only [smul_eq_mul]; field_simp
  · unfold y; rw [T, z]
  have a : graph e v.1 (e.abscissa x) = x.val :=
    ((holds_ v j) ▸ FlagPosition.at_point e v).trans (congrArg Subtype.val j)
  have I := holds_ v j ▸ FlagPosition.at_xInterval e v
  have m := e.continuousOn_graph v.1 (e.abscissa x) I
  filter_upwards [m.eventually (c.chart.open_source.eventually_mem (a.symm ▸ i)), m.eventually (
    (show ∀ᶠ t in 𝓝 (graph e v.1 (e.abscissa x)), c.parameter t ∈ P.source from a.symm ▸ (c.parameter_td i).continuousAt.eventually (P.open_source.eventually_mem J))), self_mem_nhdsWithin] with t e' i q
  change c.parameter (e.graph _ t) ∈ _ at i; let d := c.parametrize_parameter e' ((strandArc e v.1).trace_subset (e.graph_mem_arc _ q))
  have k : P (c.parameter (e.graph _ t)) = t :=
    (F i).symm.trans ((congrArg L (show _ from d)).trans (e.height_graph _ q))
  exact congrArg verticalCoord ((congrArg c.parametrize (show P.symm t =
          _ from (congrArg P.symm k.symm).trans (P.symm_apply_apply i))).trans d)

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Path

/-! Comparing orders at a crossing on both sides of a column. -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Path

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition
variable {D : FramedCurve} (e : ColumnSubdivision D) (x : e.Node)
variable {t : ℝ} {v k y : e.Node} {f g : e.Flag}

abbrev hits (p q : e.Node) := Coincide e p q ∧ p ≠ q

lemma hits_symm (t : hits e v y) : hits e y v := ⟨Eq.symm t.1, t.2.symm⟩

lemma isDoublePoint (t : hits e v y) : DoublePoint (v : DiagramSpace) (y : DiagramSpace) (D := D) :=
  ⟨⟨e.mem _, e.mem _, t.1⟩, fun h => t.2 (Subtype.ext h)⟩

lemma split_for (t : hits e v y) : horizontalSpeed e v ≠ 0 :=
  horizontalSpeed_ne e (e.direction.regular_crossings (isDoublePoint e t))

lemma slopes_ne (t : hits e v y) : slope e v ≠ slope e y := by
  unfold slope; let u := split_for e t; let w := split_for e (hits_symm e t)
  intro k; rw [div_eq_div_iff u w] at k
  apply tangent_det_ne_zero e.regular (isDoublePoint e t); unfold verticalSpeed horizontalSpeed verticalCoord yCoord at k; let i := (DoublePoints.positiveTangent D ((v : DiagramSpace))).1; let j := (DoublePoints.positiveTangent D ((y : DiagramSpace))).1
  change det i j = 0
  unfold det; change i.im * shearedX _ j = j.im * shearedX _ i at k
  rw [shearedX_apply, shearedX_apply] at k; linarith

private lemma side (n m : e.Flag) (d : n.2 = m.2) (h : hits e (point e n) (point e m)) :
    (if n.2 then slope e (point e n) < slope e (point e m) else slope e (point e m) <
        slope e (point e n)) → Below e n.1 m.1 := by
  let p := point e n; let q := point e m
  obtain ⟨a⟩ := exists_graph e p (split_for e h); obtain ⟨b⟩ := exists_graph e q (split_for e (hits_symm e h))
  have i := (coincide_iff ..).mp h.1
  have t : e.SameInterval n.1 m.1 := sameInterval_of_flags e d i.1
  have r : e.abscissa p = e.abscissa q := i.1; let s := e.abscissa p
  have Q : e.xInterval m.1 = e.xInterval n.1 := congrArg₂ Icc t.1.symm t.2.symm
  have H : e.xInterior n.1 = e.xInterior m.1 := congrArg₂ Ioo t.1 t.2
  have P : ∀ᶠ x in 𝓝[e.xInterval n.1] s, a.y x = e.ypos n.1 x ∧ b.y x = e.ypos m.1 x :=
    (a.flags n rfl).and (by
      rw [← Q, r]; exact b.flags m rfl)
  have z : (a.y-b.y) s = 0 := sub_eq_zero.mpr (by rw [show s = e.abscissa p from rfl, a.self, r, b.self]; exact i.2)
  have der : HasDerivAt (a.y-b.y) (slope e p-slope e q) s := a.der.sub (r ▸ b.der)
  intro n'
  split_ifs at n' with f
  · let k : s = e.lowX n.1 := abscissa_eq_lowX e n f
    let v : e.xInterior n.1∈𝓝[>] s := k ▸ Ioo_mem_nhdsGT (e.bounded _)
    have I := increasing der.neg (by simpa only [neg_pos, sub_neg] using n')
    rw [eventually_nhdsWithin_iff] at P
    obtain ⟨r, V, L, R⟩ := Eventually.exists (inter_mem v (mem_nhdsWithin_of_mem_nhds (I.and P)))
    have T := R (Ioo_subset_Icc_self V)
    apply Below.of_lt_at_point e V (H ▸ V)
    exact (T.1 ▸ T.2 ▸ sub_neg.mp ((show a.y r-b.y r < 0 from (neg_lt_neg_iff.mp
            (L.1 (show s < r from k ▸ V.1))).trans_eq z)))
  let k : s = e.highX n.1 := abscissa_eq_highX e n (by simpa using f)
  let v : e.xInterior n.1∈𝓝[<] s := k ▸ Ioo_mem_nhdsLT (e.bounded _)
  have I := increasing der (by simpa only [sub_pos] using n')
  rw [eventually_nhdsWithin_iff] at P
  obtain ⟨r, V, L, R⟩ := Eventually.exists (inter_mem v (mem_nhdsWithin_of_mem_nhds (I.and P)))
  have T := R (Ioo_subset_Icc_self V); apply Below.of_lt_at_point e V (H ▸ V)
  exact T.1 ▸ T.2 ▸ sub_neg.mp (show a.y r-b.y r < 0 from (L.2 (show r < s from k ▸ V.2)).trans_eq
      z)

lemma below_iff_slope (n m : e.Flag) (p : n.2 = m.2) (u : hits e (point e n) (point e m)) :
    Below e n.1 m.1 ↔
    (if n.2 then slope e (point e n) < slope e (point e m) else slope e (point e m) <
        slope e (point e n)) := by
  refine ⟨fun t => ?_, side e n m p u⟩
  by_contra! g; apply t.asymm e; apply side e m n p.symm (hits_symm e u)
  rw [p] at g; have i := slopes_ne e u; split_ifs with h <;> grind

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Path

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Shading

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition _root_.OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Path
variable {D : FramedCurve} (e : ColumnSubdivision D) (x : e.Node)
variable {t : ℝ} {v k y : e.Node} {f g : e.Flag}

lemma flag_cases {p : e.Flag} (h : point e p = x) : p = e.upFlag x ∨ p = e.downFlag x :=
  h ▸ e.upFlag_or_downFlag p

lemma unique_partner (p : hits e v k) (m : hits e v y) : k = y := by
  by_contra t
  exact e.regular.noTriple (e.mem v) (e.mem k) (e.mem y) ⟨fun h => p.2 (Subtype.ext h),
      fun h => m.2 (Subtype.ext h), fun h => t (Subtype.ext h)⟩ p.1 m.1

-- No crossing vertex.

def Uncrossed (v : e.Node) := ∀ x : e.Node, ¬hits e v x

lemma in_turn (p : Uncrossed e x) (j : point e f = x) (m : tied e f g) : point e g = x := by
  exact of_not_not fun t => p (point e g) ⟨j ▸ m.2.1, Ne.symm t⟩

def color (x : e.Flag) := arcRank e x.1+if x.2 then 0 else 1

lemma color_ne_oppositeEnd (x : e.Node) (v : Bool) : color e (x, v) ≠ color e (x, !v) := by
  cases v <;> simp only [color, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true, add_zero]; exacts [Ne.symm (ne_add_one _), ne_add_one _]

lemma unequal_colors_of_uncrossed (p : Uncrossed e x) :
    color e (e.upFlag x) ≠ color e (e.downFlag x) := by
  by_cases H : (upFlag e x).2 = (downFlag e x).2
  · let h : tied e (upFlag e x) (downFlag e x) := ⟨H, (show Coincide e (point e (upFlag e x)) (point e (downFlag e x)) from by rw [point, e.endpoint_upFlag, point, e.endpoint_downFlag]; rfl), e.pair_diff x⟩
    unfold color; rw [H, ne_eq, add_left_inj]; apply arcRanks_ne e h
    exact fun y w => ((flag_cases e x (in_turn e x p (e.endpoint_downFlag x)
            (tied_symm e w)))).resolve_right w.2.2
    exact fun y w => ((flag_cases e x (in_turn e x p (e.endpoint_upFlag x)
            (tied_symm e w)))).resolve_left w.2.2
  unfold color; rw [Profile.arcRank_of_untied e (upFlag e x) ?_, Profile.arcRank_of_untied e (downFlag e x) ?_, FlagPosition.point, FlagPosition.point, endpoint_upFlag, endpoint_downFlag]
  · rw [counts_any e x (e.upFlag x).2 (e.downFlag x).2, ne_eq, add_right_inj]; revert H; cases (e.upFlag x).2 <;> cases (e.downFlag x).2 <;> simp
  ·
    intro y w; have d := ((flag_cases e x (in_turn e x p (e.endpoint_downFlag x) (tied_symm e w)))).resolve_right w.2.2; exact H (d ▸ w.1)
  intro y w; have d := ((flag_cases e x (in_turn e x p (e.endpoint_upFlag x) (tied_symm e w)))).resolve_left w.2.2; exact H (d ▸ w.1.symm)

-- Find flag at point and side.
lemma exists_flag (t : hits e v k) (i : Bool) : ∃ g : Flag e, point e g = v ∧ g.2 = i := by
  have d := Path.split_ends e v (split_for e t)
  by_cases p : (upFlag e v).2 = i; exact ⟨_, e.endpoint_upFlag v, p⟩
  exact ⟨_, e.endpoint_downFlag v, (Bool.not_inj (((Bool.eq_not_of_ne d).symm).trans
          (Bool.eq_not_of_ne p)))⟩

lemma same (t : hits e v k) (h : point e f = v) (j : point e g = v) (i : f.2 = g.2) : f = g := by
  have d := Path.split_ends e v (split_for e t)
  cases flag_cases e v h with | _ p => rw [p] at i ⊢; cases flag_cases e v j with | _ q=> rw [q] at i ⊢ <;> tauto

lemma tie_else (n : hits e (point e f) y) : tied e f g ↔ f.2 = g.2 ∧ point e g = y := by
  constructor
  · intro i; refine ⟨i.1, unique_partner e ⟨i.2.1, ?_⟩ n⟩
    exact fun t => i.2.2 (same e n rfl t.symm i.1)
  intro t; exact ⟨t.1, t.2.symm ▸ n.1, fun k => n.2 ((congrArg (point e) k).trans t.2)⟩

lemma tied_flag_unique (n : hits e (point e f) (point e g)) (i : f.2 = g.2) (x : e.Flag)
    (t : tied e x g) :
    x = f :=
  same e n ((tie_else e (hits_symm e n)).1 (tied_symm e t)).2 rfl (t.1.trans i.symm)

lemma colors_ne (n : hits e (point e f) (point e g)) (i : f.2 = g.2) : color e f ≠ color e g := by
  unfold color; rw [i, ne_eq, add_left_inj]
  exact arcRanks_ne e ((tie_else e n).2 ⟨i, rfl⟩) (tied_flag_unique e n i)
    (tied_flag_unique e (hits_symm e n) i.symm)

lemma complement {f g r s : e.Flag} (n : hits e (point e f) (point e g))
    (i : f.2 = g.2) (j : f.2 = true) (k : r.2 = false) (l : r.2 = s.2) (p : point e f = point e r)
      (q : point e g = point e s) :
    Below e g.1 f.1 ↔ ¬Below e s.1 r.1 := by
  rw [Path.below_iff_slope e _ _ i.symm (hits_symm e n), Path.below_iff_slope e _ _ l.symm (q ▸ p ▸ hits_symm e n), ← i, j, ← l, k, ← p, ← q]; have m := Path.slopes_ne e n; simp; grind

lemma dualWeight (x y : Prop) (p : x ↔ ¬y) : weight x = weight y+1 := by
  by_cases m : x
  · rw [weight_true m, weight_false (p.mp m), zero_add]
  rw [weight_false m, weight_true (of_not_not (mt p.mpr m)), add_self]

lemma equal_colors_of_common_point (f g : e.Flag) (n : hits e (point e f) v)
    (i : point e f = point e g) (t : f.2 = true) (u : g.2 = false) :
    color e f = color e g := by
  obtain ⟨s, h, z⟩ := exists_flag e (hits_symm e n) f.2; obtain ⟨a, p, q⟩ := exists_flag e (hits_symm e n) g.2
  have m := tied_flag_unique e (h.symm ▸ n) z.symm
  have d := tied_flag_unique e (p.symm ▸ i ▸ n) q.symm
  unfold color; rw [arcRank_of_unique_tie e (tied_symm e (show tied e f s from (tie_else e n).2 ⟨z.symm, h⟩)) (tied_flag_unique e (h.symm ▸ hits_symm e n) z),
    arcRank_of_unique_tie e (tied_symm e (show tied e g a from (tie_else e (show hits e (point e g) v from i ▸ n)).2 ⟨q.symm, p⟩)) (tied_flag_unique e (p.symm ▸ i ▸ hits_symm e n) q),
    dualWeight _ _ (complement e (f := f) (r := g) (s := a) (h.symm ▸ n) z.symm t u q.symm i (h.trans p.symm)), i, t, u, counts_any e (point e g) true false]

  simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]; abel

lemma equal_colors_at_crossing (n : hits e v k) :
    color e (upFlag e v) = color e (downFlag e v) := by
  let x := upFlag e v; let y := downFlag e v
  have m : point e x = v := e.endpoint_upFlag v; have t : point e y = v := e.endpoint_downFlag _
  have p : x.2 ≠ y.2 := Path.split_ends e v (split_for e n)
  cases j : x.2
  · exact (equal_colors_of_common_point e y x (t.symm ▸ n) (t.trans m.symm) (by grind) j).symm
  exact equal_colors_of_common_point e x y (m.symm ▸ n) (m.trans t.symm) j (by grind)

lemma unequal_colors_across_crossing (n : hits e v k) :
    color e (upFlag e v) ≠ color e (upFlag e k) := by
  obtain ⟨f, i, g⟩ := exists_flag e n (upFlag e k).2
  have k := colors_ne e (f := f) (g := upFlag e k) (by rw [i, point, e.endpoint_upFlag]; exact n) g
  rcases flag_cases e v i with m|m; exact m ▸ k
  exact (equal_colors_at_crossing e n).symm ▸ m ▸ k

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Shading
