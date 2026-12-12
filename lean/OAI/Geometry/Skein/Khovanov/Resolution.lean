import OAI.Geometry.Skein.Khovanov.Checkerboard
import OAI.Geometry.Skein.Khovanov.Cube
import OAI.Topology.CircleLift

/-!
Smoothing the crossings permutes the selected arc ends. The resulting orbits index the circles of
the resolution, and lifted frame angles give the framing correction.
-/

/-! ## Wires for the standard resolved diagrams -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

namespace Resolution
open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition Profile Profile.Path Profile.Shading
variable {D : FramedCurve} (e : ColumnSubdivision D)

/-- Crossings in the picture. -/
abbrev Crossing := {v : e.Node × e.Node // hits e v.1 v.2 ∧ (v.2.val).2 < (v.1.val).2 }

namespace Crossing

instance : Fintype (Crossing e) := Fintype.ofFinite _

abbrev top (u : Crossing e) := u.val.1

abbrev bot (u : Crossing e) := u.val.2

variable {e} (u v : Crossing e)

lemma hits : Path.hits e (top e u) (bot e u) := u.prop.1

lemma vertices_ne : top e u ≠ bot e u := u.hits.2

lemma bot_lt_top : (bot e u).val.2 < (top e u).val.2 := u.prop.2

lemma top_injective (t : top e u = top e v) : u = v :=
  Subtype.ext (Prod.ext t (unique_partner e u.hits (t.symm ▸ v.hits)))

lemma bot_injective (t : bot e u = bot e v) : u = v := Subtype.ext
  (Prod.ext (unique_partner e (hits_symm e u.hits) (t.symm ▸ hits_symm e v.hits)) t)

lemma top_ne_bot : top e u ≠ bot e v := by
  intro h; have m : bot e u = top e v := unique_partner e (h ▸ u.hits) (hits_symm e v.hits)
  have t := u.bot_lt_top; rw [m, h] at t; exact lt_asymm t v.bot_lt_top

def OriginalPositive (u : Crossing e) : Prop :=
  0 < det (RegularProjection.XY (DoublePoints.positiveTangent D ((top e u) : DiagramSpace)))
    (RegularProjection.XY (DoublePoints.positiveTangent D ((bot e u) : DiagramSpace)))
/-- Crossing is positive **in mirror**. -/
def MirrorPositive (u : Crossing e) := ¬ u.OriginalPositive

end Crossing

abbrev crossingCount := Fintype.card (Crossing e)

def indexCrossing : Fin (crossingCount e) ≃ Crossing e := (Fintype.equivFin _).symm

open Classical in

def seifertSmoothing (R : Khovanov.Resolution (crossingCount e)) (u : Crossing e) : Bool :=
  if u.MirrorPositive then decide ((indexCrossing e).symm u ∉ R) else decide
    ((indexCrossing e).symm u ∈ R)

def Selected (p : Flag e) := color e (e.vertexFlags.symm p) = 0

abbrev SelectedFlag := {p : Flag e//Selected e p}

instance : Fintype (SelectedFlag e) := Fintype.ofFinite _

local instance : DecidableEq (e.Node) := Classical.decEq _
instance : DecidableEq (SelectedFlag e) := Classical.decEq _

def otherEnd (p : Flag e) : Flag e :=
  if p.2 then (e.successor p.1, false) else (e.successor.symm p.1, true)

lemma otherEnd_T (v) : otherEnd e (v, true) = (e.successor v, false) := rfl

lemma otherEnd_F (v) : otherEnd e (v, false) = (e.successor.symm v, true) := rfl

lemma otherEnd_involutive (p : Flag e) : otherEnd e (otherEnd e p) = p := by
  rcases p with ⟨p, b⟩; cases b <;> simp [otherEnd]

lemma shades_differ (x y : Parity) (p : x≠y) : x=0 ↔ y≠0 := by rcases eq_zero_or_one x with m|m <;> rcases eq_zero_or_one y with i|i <;> first | (exact (p (m.trans i.symm)).elim) | simp [m,i]

lemma otherEnd_selected_iff (p : Flag e) : Selected e (otherEnd e p) ↔ ¬Selected e p := by
  change color e (e.vertexFlags.symm _) = 0 ↔ _; apply shades_differ
  suffices F :
      ∀ x : e.Node, color e (e.vertexFlags.symm (x, true)) ≠
        color e (e.vertexFlags.symm (e.successor x, false)) by
    rcases p with ⟨p, b⟩; cases b
    · rw [otherEnd_F]; exact (by simpa only [Equiv.apply_symm_apply] using F (e.successor.symm p))
    rw [otherEnd_T]; exact (F p).symm
  intro x
  change color e (e.lowToX (x, true)) ≠ color e (e.lowToX (if false then _ else e.successor.symm
        (e.successor x), false))
  simp only [Bool.false_eq_true, ite_false, Equiv.symm_apply_apply]
  by_cases k : e.Eastward x
  · rw [e.whenEast k, e.whenEast k]; exact color_ne_oppositeEnd e x true
  rw [e.whenWest k, e.whenWest k]; exact color_ne_oppositeEnd e x false

-- Joining at vertices.
variable {e}
namespace Crossing

def Incident (u : Crossing e) (v : e.Node) := v = top e u ∨ v = bot e u

lemma Incident.unique {u v : Crossing e} {w} (i : u.Incident w) (k : v.Incident w) : u = v := by
  rcases i with p|p <;> rcases k with q|q
  exacts [top_injective _ _ (p.symm.trans q), (top_ne_bot u v (p.symm.trans q)).elim, (top_ne_bot v u (q.symm.trans p)).elim, bot_injective _ _ (p.symm.trans q)]

variable (e)

lemma exists_crossing (x y : DiagramSpace) (p : DoublePoint x y (D := D)) :
    ∃ c : Crossing e, (x = (top e c : DiagramSpace) ∧ y = (bot e c : DiagramSpace)) ∨
      (x = (bot e c : DiagramSpace) ∧ y = (top e c : DiagramSpace)) := by
  let a : e.Node := ⟨x, e.containsCrossings ⟨(x, y), p, rfl⟩⟩; let v : e.Node := ⟨y, e.containsCrossings ⟨(y, x), doublePoint_symm p, rfl⟩⟩
  have i : Path.hits e a v := ⟨p.1.2.2, fun h => p.2 (congrArg Subtype.val h)⟩
  rcases lt_or_gt_of_ne (show x.2≠y.2 from fun h=> p.2 (Prod.ext p.1.2.2 h)) with m|m
  · exact ⟨⟨(v, a), hits_symm e i, m⟩, Or.inr ⟨rfl, rfl⟩⟩
  exact ⟨⟨(a, v), i, m⟩, Or.inl ⟨rfl, rfl⟩⟩

variable {e}

lemma uncrossed {x : e.Node} (t : ¬∃ c : Crossing e, c.Incident x) : Uncrossed e x := by
  intro y m; obtain ⟨c,v|v⟩ := exists_crossing e _ _ (isDoublePoint e m); exacts [t ⟨c,Or.inl (Subtype.ext v.1)⟩,t ⟨c,Or.inr (Subtype.ext v.1)⟩]

end Crossing
open Classical Crossing
variable (e)

abbrev flipIf (s x : Bool) := if s then !x else x

def otherStrand (c : Crossing e) (x : e.Node) := if x = top e c then bot e c else top e c

def resolveFlag (R : Khovanov.Resolution (crossingCount e)) (u : Flag e) : Flag e :=
  if h : ∃ c : Crossing e, c.Incident u.1 then
    (otherStrand e h.choose u.1, flipIf (seifertSmoothing e R h.choose) u.2) else (u.1, !u.2)

lemma empty_resolveFlag (R) (p : Flag e) (a : ¬∃ c : Crossing e, c.Incident p.1) :
    resolveFlag e R p = (p.1, !p.2) :=
  dite_eq_right a

lemma resolveFlag_of_incident (R) (p : Flag e) (c : Crossing e) (h : Incident c p.1) :
    resolveFlag e R p = (otherStrand e c p.1, flipIf (seifertSmoothing e R c) p.2) := by
  have a : ∃ c : Crossing e, c.Incident p.1 := ⟨c, h⟩; rw [resolveFlag, dite_eq_left a, a.choose_spec.unique h]

lemma otherStrand_top (c : Crossing e) : otherStrand e c (top e c) = bot e c := ite_eq_left rfl

lemma otherStrand_bot (c : Crossing e) : otherStrand e c (bot e c) = top e c :=
  ite_eq_right c.vertices_ne.symm

lemma resolveFlag_top (R) (c : Crossing e) (i : Bool) :
    resolveFlag e R (top e c, i) = (bot e c, flipIf (seifertSmoothing e R c) i) := by
  rw [resolveFlag_of_incident e R (top e c, i) c (Or.inl rfl), otherStrand_top]

lemma resolveFlag_bot (R) (c : Crossing e) (i : Bool) :
    resolveFlag e R (bot e c, i) = (top e c, flipIf (seifertSmoothing e R c) i) := by
  rw [resolveFlag_of_incident e R (bot e c, i) c (Or.inr rfl), otherStrand_bot]

@[simp] lemma flipIf_involute (b x : Bool) : flipIf b (flipIf b x) = x := by
  cases b <;> cases x <;> rfl

lemma resolveFlag_involutive (R) (u : Flag e) : resolveFlag e R (resolveFlag e R u) = u := by
  rcases u with ⟨x, p⟩; by_cases k : ∃ c : Crossing e, c.Incident x
  · obtain ⟨c,rfl|rfl⟩ := k; rw [resolveFlag_top,resolveFlag_bot,flipIf_involute]; rw [resolveFlag_bot,resolveFlag_top,flipIf_involute]
  rw [empty_resolveFlag e R (x, p) k, empty_resolveFlag e R _ k]; simp only [Bool.not_not]

lemma at_cross (c : Crossing e) (g h : Bool) :
    Selected e (top e c, g) ↔ ¬ Selected e (bot e c, h) := by
  have w := equal_colors_at_crossing e c.hits; have s := equal_colors_at_crossing e (hits_symm e c.hits); have i := unequal_colors_across_crossing e c.hits; apply shades_differ; cases g <;> cases h
  exacts [show color e (downFlag e _) ≠ color e (downFlag e _) from w ▸ s ▸ i, w ▸ i, s ▸ i, i]

lemma resolveFlag_selected_iff (R) (u : Flag e) :
    Selected e (resolveFlag e R u) ↔ ¬Selected e u := by
  rcases u with ⟨x, p⟩; by_cases k : ∃ c : Crossing e, c.Incident x
  · obtain ⟨c,rfl|rfl⟩ := k; rw [resolveFlag_top]; have h := at_cross e c p (flipIf (seifertSmoothing e R c) p); tauto
    rw [resolveFlag_bot]; exact at_cross ..
  have u := unequal_colors_of_uncrossed e x (uncrossed k); rw [empty_resolveFlag e R _ k]; apply shades_differ; cases p; exacts [u, u.symm]

end Resolution

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Resolution

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition Profile Profile.Path Profile.Shading Crossing
variable {D : FramedCurve} (e : ColumnSubdivision D)
variable (R : Khovanov.Resolution (crossingCount e))

def resolutionPermutation : Equiv.Perm (SelectedFlag e) where
  toFun v := ⟨resolveFlag e R (otherEnd e v.val), (resolveFlag_selected_iff e R (otherEnd e v.val)).2 (fun g => (otherEnd_selected_iff e v.val).1 g v.prop)⟩
  invFun v := ⟨otherEnd e (resolveFlag e R v.val), (otherEnd_selected_iff e _).2 (fun g => (resolveFlag_selected_iff e R v.val).1 g v.prop)⟩
  left_inv v := Subtype.ext (by change otherEnd e (resolveFlag e R (resolveFlag e R _)) = _; rw [resolveFlag_involutive]; exact otherEnd_involutive ..)
  right_inv v := Subtype.ext (by change resolveFlag e R (otherEnd e (otherEnd e _)) = _; rw [otherEnd_involutive]; exact resolveFlag_involutive ..)

lemma smoothing_unchanged (j i : Fin (crossingCount e)) (h : i ≠ j) :
    seifertSmoothing e R (indexCrossing e j) = seifertSmoothing e (insert i R)
      (indexCrossing e j) := by
  classical unfold seifertSmoothing; split_ifs <;> simp [Ne.symm h]

lemma smoothing_flip {i} (h : i ∉ R) :
    seifertSmoothing e (insert i R) (indexCrossing e i) = !seifertSmoothing e R
      (indexCrossing e i) := by
  classical unfold seifertSmoothing; split_ifs <;> simp [h]

namespace Crossing
variable (v : Crossing e)
open Classical

def selectedVertex : e.Node := if Selected e (top e v, true) then top e v else bot e v

lemma selected_incident : Incident v (selectedVertex e v) := by
  unfold selectedVertex; split_ifs <;> simp [Incident]

lemma selected_iff (i : e.Node) (p : Incident v i) (b : Bool) :
    Selected e (i, b) ↔ i = selectedVertex e v := by
  have e' := (at_cross e v true b)
  have i' : Selected e (top e v, b) ↔ Selected e (top e v, true) := (at_cross e v b b).trans e'.symm
  rcases p with rfl|rfl <;> unfold selectedVertex <;> split_ifs with p
  · exact iff_of_true (i'.mpr p) rfl
  · exact iff_of_false (mt i'.mp p) v.vertices_ne
  · exact iff_of_false (e'.mp p) v.vertices_ne.symm
  apply iff_of_true ?_ rfl; tauto

def selectedFlag (b : Bool) : SelectedFlag e :=
  ⟨(selectedVertex e v, b), (v.selected_iff e (selectedVertex e v) (v.selected_incident e) b).mpr
      rfl⟩

lemma flags_ne : selectedFlag e v false ≠ selectedFlag e v true :=
  fun t => Bool.false_ne_true (congrArg (fun q : SelectedFlag e => q.val.2) t)

lemma resolveFlag_incident (p : Flag e) : v.Incident (resolveFlag e R p).1 ↔ v.Incident p.1 := by
  by_cases Q : ∃ u : Crossing e, u.Incident p.1
  · obtain ⟨u, H⟩ := Q
    rw [resolveFlag_of_incident e R p u H]; have g : u.Incident (otherStrand e u p.1) := by
      cases H with | inl m => exact Or.inr (by rw [m,otherStrand_top]) | inr m=> exact Or.inl (by rw [m,otherStrand_bot])
    exact ⟨fun q => q.unique g ▸ H, fun t => t.unique H ▸ g⟩
  rw [empty_resolveFlag e R p Q]

lemma swap_selectedFlags (x : SelectedFlag e) (p : v.Incident x.val.1) :
    Equiv.swap (selectedFlag e v true) (selectedFlag e v false) x =
      (selectedFlag e v (!(x.val).2)) := by
  have s := (selected_iff e v _ p _).1 x.prop
  have t : x = selectedFlag e v x.val.2 := Subtype.ext (Prod.ext s rfl)
  rw (occs := .pos [1]) [t]; cases x.val.2 <;> simp

end Crossing

open Equiv.Perm

lemma surgery_of_insert (i : Fin (crossingCount e)) (j : i ∉ R) :
    OrbitSurgery (resolutionPermutation e R) (resolutionPermutation e (insert i R))
    (selectedFlag e (indexCrossing e i) true) (selectedFlag e (indexCrossing e i) false) := by
  classical let v := indexCrossing e i
  refine ⟨Ne.symm (Crossing.flags_ne e _), Equiv.ext fun x => ?_⟩
  apply Subtype.ext
  let w := otherEnd e x.val
  let y := resolutionPermutation e R x; let t := resolutionPermutation e (insert i R) x
  have A : y.val = resolveFlag e R w := rfl; have B : t.val = resolveFlag e (insert i R) w := rfl
  change (Equiv.swap _ _ y).val = t.val
  by_cases h : v.Incident w.1
  · rw [Crossing.swap_selectedFlags e (v := v) (p := (show _ from A.symm ▸ ((v.resolveFlag_incident _ _ w).mpr h)))]; apply Prod.ext
    · exact ((selected_iff e v t.val.1 (B.symm ▸ (v.resolveFlag_incident _ _ w).mpr h) _).mp
          (t.prop)).symm
    rw [show ( (selectedFlag e v (!y.val.2)).val).2 = !y.val.2 from rfl, A, B]; rw [resolveFlag_of_incident e R w v h, resolveFlag_of_incident e _ w v h, smoothing_flip e R j]; cases seifertSmoothing e R (indexCrossing e i) <;> cases w.2 <;> rfl
  have p : (v.Incident y.val.1) → False := fun m => h ((v.resolveFlag_incident _ _ w).1 (A ▸ m))
  have q (b : Bool) : y ≠ selectedFlag e v b :=
    fun m => p (show _ from m.symm ▸ (show v.Incident
          (selectedFlag e v b).val.1 from selected_incident _ _))
  rw [Equiv.swap_apply_of_ne_of_ne (q true) (q false), A, B]
  by_cases g : ∃ c : Crossing e, c.Incident w.1
  · obtain ⟨v', k⟩ := g; obtain ⟨s, rfl⟩ := (indexCrossing e).surjective v'; rw [resolveFlag_of_incident e R w (indexCrossing e s) k, resolveFlag_of_incident e _ w (indexCrossing e s) k, smoothing_unchanged e R s i (fun t => h (show Incident (indexCrossing e i) w.1 from t ▸ k))]
  rw [empty_resolveFlag e R w g, empty_resolveFlag e _ w g]

def cube : Cube (SelectedFlag e) (crossingCount e) where
  permutation R := resolutionPermutation e R
  u i := selectedFlag e (indexCrossing e i) true
  v i := selectedFlag e (indexCrossing e i) false
  surgery i a := surgery_of_insert e a i

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Resolution

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

namespace Resolution
open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition Profile Profile.Path Profile.Shading Crossing
variable {D : FramedCurve} (e : ColumnSubdivision D)

/-- Thin convenience on cycles. -/
lemma orbits {G I : Type} [Fintype G] (g : Equiv.Perm G) (f : G→I) (i : ∀ x, f (g x) = f x)
    (x y : G) (h : orbit g x = orbit g y) :
    f x = f y := by
  obtain ⟨n, _, rfl⟩ := SameCycle.exists_pow_eq' ((on_cycle ..).1 h); suffices p : ∀ n : ℕ, f ((g^n) x) = f x from (p n).symm
  intro n; induction n with | zero=> simp | succ n ih=> rw [pow_succ', mul_apply,i,ih]

abbrev LinkComponent := Orbit e.successor

namespace LinkComponent

def componentSet (i : LinkComponent e) :=
  ⋃ x : {x : Node e // orbit e.successor x = i}, (e.strandArc x.val).traceSet

lemma exists_arc {x i} :
    x ∈ componentSet e i ↔ ∃ v, orbit e.successor v = i ∧ x ∈ (e.strandArc v).traceSet := by
  simp only [componentSet, mem_iUnion, Subtype.exists]; grind

lemma vertex_mem (x : Node e) : x.val ∈ componentSet e (orbit e.successor x) :=
  (exists_arc ..).2 ⟨x, rfl, by
  have u := (e.strandArc x).start_mem_traceSet; change startPoint (e.toArcSubdivision.arc x).arc ∈ _ at u; rw [e.start_eq x] at u; exact u⟩

lemma exists_component (x : DiagramSpace) (p : x ∈ D.support) :
    ∃ d : LinkComponent e, x ∈ componentSet e d := by
  obtain ⟨m, v⟩ := e.exists_arc p; exact ⟨_, (exists_arc ..).2 ⟨m, rfl, v⟩⟩

lemma componentSet_sub (i : LinkComponent e) : componentSet e i ⊆ D.support :=
  iUnion_subset fun x => (e.strandArc x.val).trace_subset

lemma ends_contact {x y : Node e} (h : ((x : DiagramSpace)) ∈ (e.strandArc y).traceSet) :
    x = y ∨ x = e.successor y := by
  rcases (e.strandArc y).traceSet_cases h with i|i|i
  · exact (disjoint_left.mp (e.interior_avoids_vertices y) i x.prop).elim
  · exact Or.inl (Subtype.ext (i.trans (e.start_eq y)))
  exact Or.inr (Subtype.ext (i.trans (e.end_eq_next y)))

lemma orbit_eq_of_contact {x y : Node e}
    (p : ((e.strandArc x).traceSet∩(e.strandArc y).traceSet).Nonempty) :
    orbit e.successor x = orbit e.successor y := by
  obtain ⟨v, i, j⟩ := p; classical by_cases m : v ∈ e.vertices
  · let g : Node e := ⟨v, m⟩
    have v (z : e.Node) (p : g.val∈ (e.strandArc z).traceSet) : orbit e.successor g=orbit e.successor z := by rcases ends_contact e p with p|p; rw [p]; rw [p,orbit_next]
    exact (v x i).symm.trans (v y j)
  have k (z : e.Node) (p : v ∈ (e.strandArc z).traceSet) : v ∈ (e.strandArc z).openArc :=
    ((e.strandArc z).traceSet_cases p).resolve_right (by
    rintro (p|p); exacts [m (p ▸ (e.arc z).first), m (p ▸ (e.arc z).last)])
  exact congrArg _ (of_not_not fun h => disjoint_left.mp (e.apart x y h) (k x i) (k y j))

lemma eq_of_intersection (x : DiagramSpace) {u v : LinkComponent e} (p : x ∈ componentSet e u)
    (q : x ∈ componentSet e v) :
    u = v := by
  obtain ⟨u, rfl, h⟩ := (exists_arc e).1 p; obtain ⟨v, rfl, k⟩ := (exists_arc e).1 q
  exact orbit_eq_of_contact e ⟨x, h, k⟩

lemma componentSet_compact (i : LinkComponent e) : IsCompact (componentSet e i) :=
  isCompact_iUnion fun x => isCompact_Icc.image_of_continuousOn (e.strandArc x.val).continuousOn

lemma componentSet_exists (i : LinkComponent e) : (componentSet e i).Nonempty := by
  obtain ⟨x, rfl⟩ := orbit_surjective e.successor i; exact ⟨x.val, vertex_mem e x⟩

abbrev sector (x : DiagramSpace) := connectedComponentIn D.support x

lemma sector_eq {x : Node e} (y : DiagramSpace) (h : y ∈ (e.strandArc x).traceSet) :
    sector (D := D) y = sector (x : DiagramSpace) (D := D) :=
  connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_Icc.image _ (e.strandArc x).continuousOn) h (e.strandArc x).trace_subset (by
  have u := (e.strandArc x).start_mem_traceSet; change startPoint (e.toArcSubdivision.arc x).arc ∈ _ at u; rw [e.start_eq x] at u; exact u))

lemma connectedComponentIn_eq_of_orbit_eq (x y : Node e) (p : orbit e.successor x =
      orbit e.successor y) :
    sector (D := D) (x : DiagramSpace) = sector (D := D) (y : DiagramSpace) :=
  orbits e.successor (fun x => sector (D := D) (x : DiagramSpace))
    (fun x => sector_eq e _ (e.strandArc x).end_mem_traceSet) x y p

lemma preconnected_subset (T : Set DiagramSpace) (p : T ⊆ D.support) (d : IsPreconnected T)
    (x : DiagramSpace) (xT : x ∈ T) {i : LinkComponent e} (h : x ∈ componentSet e i) :
    T ⊆ componentSet e i := by
  let V := ⋃ j : {j : LinkComponent e//j ≠ i}, componentSet e j
  have a : IsClosed V := isClosed_iUnion_of_finite fun x => (componentSet_compact e _).isClosed
  have u : ∀ x∈ T,x∉componentSet e i → x∈V := fun x h r=> by obtain ⟨j,m⟩ := exists_component e x (p h); exact mem_iUnion.mpr ⟨⟨j,fun n=> r (n ▸ m)⟩,m⟩
  have s : (componentSet e i)∩ V=∅ := eq_empty_iff_forall_notMem.mpr (by rintro x ⟨h, s⟩; obtain ⟨u, p⟩ := mem_iUnion.mp s; exact u.prop (eq_of_intersection e x p h))
  have i x (h : x ∈ T) (v : x ∈ componentSet e i) : componentSet e i∈𝓝[T] x := by
    have g : x ∉ V := fun t => s.subset (show _ ∈ _ from ⟨v, t⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.isOpen_compl.mem_nhds g), self_mem_nhdsWithin] with y j w; exact of_not_not (fun m => j (u _ w m))
  apply Topology.OrientedCurve.ArcCover.subset_of_preconnected _ _ h d i
    (fun x t v => mem_nhdsWithin_of_mem_nhds
      ((componentSet_compact ..).isClosed.isOpen_compl.mem_nhds v))
  assumption

lemma eq_connectedComponentIn {x : DiagramSpace} {j : LinkComponent e} (p : x ∈ componentSet e j) :
    componentSet e j = sector (D := D) x := by
  apply Subset.antisymm; intro y h; let c := componentSet_sub e j h
  · obtain ⟨v, i, k⟩ := (exists_arc e).1 p; obtain ⟨r, f, g⟩ := (exists_arc e).1 h; rw [sector_eq e x k, connectedComponentIn_eq_of_orbit_eq e _ _ (i.trans f.symm), ← sector_eq e y g]; exact mem_connectedComponentIn c
  exact preconnected_subset e _ (connectedComponentIn_subset ..) isPreconnected_connectedComponentIn
    x (mem_connectedComponentIn (componentSet_sub e j p)) p

lemma isPreconnected (p : LinkComponent e) : IsPreconnected (componentSet e p) := by
  obtain ⟨x, h⟩ := componentSet_exists e p; rw [eq_connectedComponentIn e h]; exact isPreconnected_connectedComponentIn

end LinkComponent

def arcStart (x : SelectedFlag e) := (e.incidentFlags.symm x.val).1

lemma arcStart_go (x) (p : Selected e (x, true)) : arcStart e ⟨(x, true), p⟩ = x := rfl

lemma arcStart_low (x) (p : Selected e (e.successor x, false)) :
    arcStart e ⟨(e.successor x, false), p⟩ = x :=
  e.successor.symm_apply_apply _

open Classical in
def selectFlag (x : e.Node) : SelectedFlag e :=
  if h : Selected e (x, true) then ⟨(x, true), h⟩ else ⟨(e.successor x, false),
      (otherEnd_selected_iff e (x, true)).2 h⟩

lemma arcStart_selectFlag (x : Node e) : arcStart e (selectFlag e x)=x := by unfold selectFlag; split_ifs <;> first | exact arcStart_go .. | exact arcStart_low ..

lemma selectFlag_go (x) (p : Selected e (x, true)) : selectFlag e x = ⟨(x, true), p⟩ :=
  dite_eq_left p

lemma selectFlag_low (x) (p : ¬Selected e (x, true)) :
    selectFlag e x = ⟨(e.successor x, false), (otherEnd_selected_iff e (x, true)).2 p⟩ :=
  dite_eq_right p

lemma over_case (x : SelectedFlag e) :
    x.val = (arcStart e x, true) ∨ x.val = (e.successor (arcStart e x), false) := by
  rcases x with ⟨⟨x, b⟩, h⟩; cases b
  · right; exact Prod.ext (e.successor.apply_symm_apply x).symm rfl
  left; rfl

lemma selectFlag_arcStart (x : SelectedFlag e) : selectFlag e (arcStart e x) = x := by
  let z := arcStart e x; rcases over_case e x with p|p; change _=(z,true) at p
  · rw [selectFlag_go e _ (p ▸ x.prop)]; exact Subtype.ext p.symm
  change _ = (e.successor z, false) at p
  rw [selectFlag_low e _ ((otherEnd_selected_iff e (z, true)).1 (show Selected e (e.successor z, false) from p ▸ x.prop))]; exact Subtype.ext p.symm

variable (Q : crossingCount e = 0) (R : Khovanov.Resolution (crossingCount e))
include Q
lemma resolveFlag_of_uncrossed (p : Flag e) : resolveFlag e R p = (p.1, !p.2) :=
  letI : IsEmpty (Crossing e) := Fintype.card_eq_zero_iff.mp Q
  empty_resolveFlag e R p (fun h => isEmptyElim h.choose)

lemma resolution_preserves_component (x : SelectedFlag e) :
    orbit e.successor (arcStart e (resolutionPermutation e R x)) = orbit e.successor
      (arcStart e x) := by
  let z := arcStart e x; change orbit e.successor _ = orbit e.successor z; rcases over_case e x with p|p
  · have h : arcStart e (resolutionPermutation e R x) = e.successor z := by
      change ((e.incidentFlags.symm (resolveFlag e R _)).1) = _
      rw [resolveFlag_of_uncrossed e Q R]
      change _ = (z, true) at p; rw [p]
      rfl
    rw [h, orbit_next]
  have h : arcStart e (resolutionPermutation e R x) = e.successor.symm z := by
    change ((e.incidentFlags.symm (resolveFlag e R _)).1) = _
    change _ = (e.successor z, false) at p
    rw [p, otherEnd_F, resolveFlag_of_uncrossed e Q R, e.successor.symm_apply_apply]; rfl
  exact (congrArg (orbit e.successor) h).trans ((on_cycle ..).2 (.symm_apply_left .rfl))

lemma successor_preserves_orbit (x : e.Node) :
    orbit (resolutionPermutation e R) (selectFlag e (e.successor x)) =
      orbit (resolutionPermutation e R) (selectFlag e x) := by
  classical
  rcases over_case e (selectFlag e x) with p|p
  · rw [arcStart_selectFlag] at p
    have h : (resolutionPermutation e R (selectFlag e x)).val = (e.successor x, true) := by
      change resolveFlag e R (otherEnd e _) = _; rw [p, resolveFlag_of_uncrossed e Q R]; rfl
    have m : arcStart e (resolutionPermutation e R (selectFlag e x))=e.successor x := by unfold arcStart; rw [h]; rfl
    rw [← m, selectFlag_arcStart, orbit_next]
  rw [arcStart_selectFlag] at p; let y := resolutionPermutation e R|>.symm (selectFlag e x)
  have m : arcStart e y = e.successor x := by
    change ((e.incidentFlags.symm (otherEnd e (resolveFlag e R _))).1) = _; rw [p, resolveFlag_of_uncrossed e Q R]
    exact e.successor.symm_apply_apply _
  rw [← m, selectFlag_arcStart]; exact (on_cycle ..).2 (.symm_apply_left .rfl)

def componentEquiv : Orbit ((cube e).permutation R) ≃ LinkComponent e where
  toFun := Quotient.lift (fun x => orbit e.successor (arcStart e x)) (fun x y t => orbits (resolutionPermutation e R) (fun x => orbit e.successor (arcStart e x)) (resolution_preserves_component e Q R) x y ((on_cycle ..).2 t))
  invFun := Quotient.lift (fun x => orbit (resolutionPermutation e R) (selectFlag e x)) (fun x y t => orbits e.successor (fun x => orbit (resolutionPermutation e R) (selectFlag e x)) (successor_preserves_orbit e Q R) x y ((on_cycle ..).2 t))
  left_inv x := by obtain ⟨x,rfl⟩ := orbit_surjective _ x; exact congrArg (orbit (resolutionPermutation e R)) (selectFlag_arcStart e x)
  right_inv x := by obtain ⟨x,rfl⟩ := orbit_surjective _ x; exact congrArg (orbit e.successor) (arcStart_selectFlag e x)

@[simp] lemma componentEquiv_port (x) :
    componentEquiv e Q R (orbit ((cube e).permutation R) (selectFlag e x)) = orbit e.successor x :=
  congrArg (orbit e.successor) (arcStart_selectFlag e x)

end Resolution

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision

/-! ## The framing correction in our fixed-diagram Khovanov label groups -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Resolution

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection Height
  FlagPosition Profile Profile.Path Profile.Shading Crossing
variable {D : FramedCurve} (e : ColumnSubdivision D)
variable (x : DiagramSpace)

def complexEquiv : Euclidean 2≃L[ℝ] ℂ := ProductCharts.axes.trans Complex.equivRealProdCLM.symm

namespace Framing
open OAI.Topology.CircleLift

abbrev verticalVector := ((0, 1) : DiagramSpace)

def frameVector (D : FramedCurve) (x : DiagramSpace) := complexEquiv (D.frame x verticalVector)

include e in
lemma frameVector_ne_zero (m : x ∈ D.support) : frameVector D x ≠ 0 := by
  refine complexEquiv.map_ne_zero_iff.mpr (fun v => ?_); apply e.regular.immersed m verticalVector ?_ v; rw [ContinuousLinearMap.fderiv]; rfl
  simp [verticalVector]

private def exp (x : ℂ) : Circle := by
  classical
  by_cases p : x = 0; exact 1; exact ⟨‖x‖⁻¹ • x, by change dist _ _ = (1 : ℝ); rw [dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr p)]⟩

private lemma exp_c {x : ℂ} (p : x ≠ 0) : ContinuousAt exp x := by
  classical
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (continuousAt_id.norm.inv₀ (by simp [p])|>.smul (continuousAt_id (x := x))).congr
  filter_upwards [isOpen_ne.mem_nhds p] with x p; change ‖x‖⁻¹ • x = (exp x : ℂ); simp [exp, p]

def phase (D : FramedCurve) := exp ∘ frameVector D
include e
omit e in
lemma continuousOn_frameVector (_e : ColumnSubdivision D) :
    ContinuousOn (frameVector D) D.support := by
  intro x p; obtain ⟨c, i⟩ := OrientedStrandChart.exists_chart p
  let f := fun x => complexEquiv (yz (c.chart.tangent x verticalVector))
  have v : ContinuousAt f x := by
    refine complexEquiv.continuousAt.comp (yz.continuous.continuousAt.comp ?_)
    simp_rw [tangent, mfderiv_eq_fderiv]; exact ((contMDiffAt_iff_contDiffAt.mp (c.chart.contMDiffAt i)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  refine v.continuousWithinAt.congr_of_eventuallyEq ?_ (by unfold f frameVector; rw [c.normal i p]; rfl)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (c.chart.open_source.mem_nhds i)] with x h t
  unfold frameVector f; rw [c.normal t h]; rfl

lemma continuousOn_phase : ContinuousOn (phase D) D.support :=
  fun x t => (exp_c (frameVector_ne_zero e x t)).comp_continuousWithinAt
    (continuousOn_frameVector e x t)

variable (x : e.Node)
local notation "V" => e.toArcSubdivision
local notation "A" => e.strandArc x
abbrev arcPhase := domain V x|>.domRestrict (phase D ∘ (e.strandArc x).strand)

def start : domain V x := ⟨lo V x, left_mem_Icc.mpr (lo_lt_hi V x).le⟩

def stop : domain V x := ⟨hi V x, right_mem_Icc.mpr (lo_lt_hi V x).le⟩

lemma continuous_arcPhase : Continuous (arcPhase e x) :=
  continuousOn_iff_continuous_domRestrict.mp ((continuousOn_phase e).comp (A).continuousOn
      (A).stays)

lemma arcPhase_start : arcPhase e x (start e x) = phase D x.val := congrArg _ (e.start_eq x)

lemma arcPhase_stop : arcPhase e x (stop e x) = phase D (e.successor x).val := rfl

-- Base angles at every vertex to start lifts.
def arg_of (v : DiagramSpace) := Complex.arg (phase D v : ℂ)

omit e in
lemma arg_exp (_e : ColumnSubdivision D) (v : DiagramSpace) :
    Circle.exp (arg_of (D := D) v) = phase D v :=
  Circle.exp_arg _

def unnormalizedLift :=
  (hasLift_of_convex (convex_Icc ..) (start e x) _ (continuous_arcPhase e x)).some

def argumentLift :=
  (unnormalizedLift e x).withValue (start e x) (arg_of (D := D) x.val)
    ((arg_exp e x).trans (arcPhase_start ..).symm)

lemma lift_start : (argumentLift e x).val (start e x) = arg_of (D := D) x.val :=
  (unnormalizedLift e x).withValue_apply ..

lemma exp_lift_stop :
    Circle.exp ((argumentLift e x).val (stop e x)) = Circle.exp (arg_of (D := D) (e.successor x)) :=
  ((argumentLift e x).exp_val _).trans ((arcPhase_stop e x).trans (arg_exp e _).symm)

lemma exists_turns :
    ∃ k : ℤ, (argumentLift e x).val (stop e x) = arg_of (D := D) (e.successor x)+ k * (2*Real.pi) :=
  Circle.exp_eq_exp.mp (exp_lift_stop ..)

/-- Angle number from given frame to the vertical vector (blackboard). -/
def turns := (exists_turns e x).choose

lemma turns_at :
    (argumentLift e x).val (stop e x) = arg_of (D := D) (e.successor x)+turns e x*(2*Real.pi) :=
  (exists_turns e x).choose_spec

def twistNumber : ℤ := -(∑ x : e.Node, turns e x)

lemma sum_change_arg (w : ∀ x, Lift (arcPhase e x)) :
    (∑ x, ((w x).val (stop e x)-(w x).val (start e x))) = -(twistNumber e : ℝ) * (2 * Real.pi) := by
  let g x := arg_of (D := D) (x : Node e).val
  have h (x) :
      (w x).val (stop e x)-(w x).val (start e x) = g (e.successor x)-g x +
        turns e x*(2*Real.pi) := by
    have : PreconnectedSpace (domain V x) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have t := Lift.sub_const (w x) (argumentLift e x) (start e x) (stop e x); rw [lift_start, turns_at] at t; unfold g; linarith
  simp_rw [h, Finset.sum_add_distrib, twistNumber]; rw [Finset.sum_sub_distrib, Equiv.sum_comp e.successor g, sub_self, zero_add]; push_cast; rw [← Finset.sum_mul, neg_neg]

/-- Used for planar tests. -/
def ComponentwiseConstantFrame (D : FramedCurve) : Prop :=
  ∀ T ⊆ D.support, IsPreconnected T→ ∀ x ∈ T, ∀ y ∈ T, frameVector D x = frameVector D y

lemma twistNumber_zero (p : ComponentwiseConstantFrame D) : twistNumber e = 0 := by
  have m (x : e.Node) (i j) : arcPhase e x i = arcPhase e x j :=
    congrArg exp (p _ (e.strandArc x).trace_subset
    (isPreconnected_Icc.image _ (e.strandArc x).continuousOn) _ (mem_image_of_mem _ i.prop) _ (mem_image_of_mem _ j.prop))
  let w x := (Lift.const (domain V x) (arcPhase e x (start e x))).congr (fun y => m x y (start e x))
  have t := sum_change_arg e w; simp [w, Lift.congr, Lift.const, Real.pi_ne_zero] at t; exact t

end Framing

open Classical Crossing in
def positiveCount := (Finset.univ.filter fun v : Crossing e => v.MirrorPositive).card

open Classical Crossing in
def negativeCount := (Finset.univ.filter fun v : Crossing e => ¬ v.MirrorPositive).card

lemma counts_sum : positiveCount e + negativeCount e = crossingCount e := by
  classical exact Finset.card_filter_add_card_filter_not Crossing.MirrorPositive

def framingShift : ℤ := (negativeCount e : ℤ) -(positiveCount e : ℤ) + Framing.twistNumber e

def normalizedCube : NormalizedCube (cube e) :=
  ⟨positiveCount e, negativeCount e, counts_sum e, framingShift e⟩

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram.ColumnSubdivision.Resolution

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection PlanarDiagram
  PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing

variable {K : FramedLink} (c : LinkChart K)

namespace LinkChart

lemma regular_of_injective (j : InjOn XY c.drawing.support)
    (l : ∀ x ∈ c.drawing.support, frameVector c.drawing x ≠ 0) : RegularXY c.drawing := by
  constructor
  · intro x i w t m P
    rw [ContinuousLinearMap.fderiv] at P; change w.1 = 0 at P
    have e : w = w.2 • verticalVector := Prod.ext (by simp only [Prod.smul_fst]; exact P.trans (smul_zero w.2).symm) (by simp [verticalVector])
    refine l x i ?_; unfold frameVector; apply complexEquiv.map_eq_zero_iff|>.mpr
    rw (occs := .pos [1]) [e, map_smul] at m
    exact (smul_eq_zero.mp m).resolve_left (fun p => t (Prod.ext P p))
  · intro x y i k t m; exact (t (j i k m)).elim
  intro x y z i k _ t m _; exact t.1 (j i k m)

structure TrivialDiagram (c : LinkChart K) : Prop where
  no_cross : InjOn XY c.drawing.support
  regular : RegularXY c.drawing
  untwisted : ComponentwiseConstantFrame c.drawing

namespace TrivialDiagram

lemma reversed (m : TrivialDiagram c) : TrivialDiagram c.reversed := by
  let D := c.drawing
  let J := ChartOrientation.reverse
  have A : c.reversed.drawing = D.pushforward (ofLinearEquiv J) := c.changeCoordinates_wire _
  have u (x : DiagramSpace) : x∈c.reversed.drawing.support ↔ J x∈c.drawing.support := by rw [A]; exact D.mem_pushforward _ (by trivial)
  constructor
  · intro x p y q h; apply J.injective; exact m.no_cross (u x|>.mp p) (u y|>.mp q) h
  · rw [A]; exact m.regular.alter ChartOrientation.reverse.toDiffeomorph rfl XY.differentiable
  have v (x : DiagramSpace) :
      frameVector c.reversed.drawing x = -(frameVector c.drawing (J x)) := by
    unfold frameVector; rw [← map_neg]; apply congrArg complexEquiv; rw [A, FramedSubmanifold.pushforward_frame D _ (by trivial)]; erw [ContinuousLinearMap.comp_apply, show tangent (ofLinearEquiv J).symm x = J.toContinuousLinearMap from tangent_ofLinearEquiv J.symm x,
      show J.toContinuousLinearMap verticalVector = -verticalVector from ?_, map_neg]; rfl
    apply Prod.ext; dsimp [verticalVector, J, ChartOrientation.reverse]; simp; rfl
  exact fun T i h x p y t => (v x).trans
    ((congrArg Neg.neg (m.untwisted _ (image_subset_iff.mpr (fun x q => (u x).mp (i q)))
          (h.image J J.continuous.continuousOn)
    (J x) (mem_image_of_mem J p) (J y) (mem_image_of_mem J t))).trans (v y).symm)

end TrivialDiagram
end LinkChart

structure Diagram (K : FramedLink) where
  chart : LinkChart K
  positive : chart.Positive
  projection : ColumnSubdivision chart.drawing

  prefersTrivialDiagram : ∀ c : LinkChart K, c.TrivialDiagram → chart.TrivialDiagram

namespace Diagram

lemma choose (K : FramedLink) : Nonempty (Khovanov.Diagram K) := by
  by_cases i : ∃ c : LinkChart K, c.TrivialDiagram
  · obtain ⟨d, j⟩ : ∃ d : LinkChart K, d.Positive ∧ d.TrivialDiagram := by
      obtain ⟨d, p⟩ := i; by_cases e : d.Positive; exact ⟨_, e, p⟩; exact ⟨_, d.back_iff.mpr e, LinkChart.TrivialDiagram.reversed d p⟩
    obtain ⟨p⟩ := exists_genericDirection j.2.regular d.drawing_compact; obtain ⟨e, _⟩ := ColumnSubdivision.exists_subdivision p j.2.regular d.drawing_compact
    exact ⟨d, j.1, e, fun _ _ => j.2⟩
  obtain ⟨d, b, v⟩ := RegularProjection.exists_regular_chart (K := K); obtain ⟨p⟩ := exists_genericDirection v d.drawing_compact; obtain ⟨e, _⟩ := ColumnSubdivision.exists_subdivision p v d.drawing_compact; exact ⟨d, b, e, fun c t => (i ⟨c, t⟩).elim⟩

def chooseDiagram (K : FramedLink) := (choose K).some

variable (k : Khovanov.Diagram K) (p : k.chart.TrivialDiagram)

abbrev normalizedCube := Resolution.normalizedCube k.projection
include p
lemma crossingCount_zero : crossingCount k.projection = 0 :=
  Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp (by
  rintro ⟨x⟩; let v := Profile.Path.isDoublePoint k.projection x.hits; exact v.2 (p.no_cross v.1.1 v.1.2.1 v.1.2.2)))

lemma framingShift_zero : k.normalizedCube.framingShift = 0 := by
  have h := k.crossingCount_zero p; have i := counts_sum k.projection
  rw [h] at i; unfold Diagram.normalizedCube; change framingShift k.projection = 0; rw [framingShift, show positiveCount k.projection = 0 by omega, show negativeCount k.projection = 0 by omega, twistNumber_zero k.projection p.untwisted]; simp only [Nat.cast_zero, add_zero, sub_self]

end Diagram

end

end OAI.Geometry.Skein.Khovanov
