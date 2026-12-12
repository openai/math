import OAI.Geometry.Skein.Projection.ClosedReading
import OAI.Geometry.Skein.SignedMovie.CubeComparison
import OAI.Geometry.Skein.SignedMovie.Projection

/-!
Colors on the arcs between successive nodes describe the continuous colorings of a resolution and
identify the complex of a generic sweep with the cube complex.
-/

namespace OAI.Geometry.Skein.SignedMovie.ArcDiagram

noncomputable section

open Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing

variable {D : FramedCurve} {e : ColumnSubdivision D}

abbrev ArcColoring (e : ColumnSubdivision D) := e.Node → Bool

/-- Assign a color to the germ out (true) or in (false) at v. -/
abbrev endColor (a : ArcColoring e) (v : e.Node) (b : Bool) : Bool :=
  a (e.incidentFlags.symm (v, b)).1

abbrev portColor (a : ArcColoring e) (p : Flag e) : Bool := a (e.incidentFlags.symm p).1

variable (r : Khovanov.Resolution (crossingCount e))

def AgreesAtRegularNodes (a : ArcColoring e) : Prop :=
  ∀ v, (¬∃ c : Crossing e, c.Incident v) → endColor a v true = endColor a v false

def RespectsResolution (a : ArcColoring e) : Prop :=
  AgreesAtRegularNodes a ∧ ∀ c b, endColor a (bot e c) b =
    endColor a (top e c) (flipIf (seifertSmoothing e r c) b)

lemma respectsResolution_iff (a : ArcColoring e) :
    RespectsResolution r a ↔ ∀ p, portColor a p = portColor a (resolveFlag e r p) := by
  constructor
  · rintro ⟨g, h⟩ ⟨v, b⟩
    by_cases n : ∃ c : Crossing e, c.Incident v
    · obtain ⟨c,k|k⟩ := n

      · rw [k, resolveFlag_top]; specialize h c (flipIf (seifertSmoothing e r c) b); rw [flipIf_involute] at h; exact h.symm
      rw [k, resolveFlag_bot];exact h c b
    rw [empty_resolveFlag e _ _ n]; cases b
    exacts [(g v n).symm, g v n]
  intro h
  exact ⟨fun v n=>by simpa only [empty_resolveFlag e r (v,true) n, Bool.not_true] using h (v,true),fun c b=>by
    simpa only [resolveFlag_bot] using h (bot e c, b)⟩

lemma portColor_mate (a : ArcColoring e) (p : Flag e) :
    portColor a (otherEnd e p) = portColor a p := by
  rcases p with ⟨v,_|_⟩
  · rfl
  exact congrArg a (e.successor.symm_apply_apply _)

def stateColoring {r : Khovanov.Resolution (crossingCount e)} (x : (cube e).StateLabel r) :
    ArcColoring e :=
  fun v => liftLabel _ x (selectFlag e v)

lemma portColor_stateColoring (x : (cube e).StateLabel r) (u : SelectedFlag e) :
    portColor (stateColoring x) u.val = liftLabel _ x u :=
  congrArg (liftLabel _ x) (selectFlag_arcStart e u)

lemma stateColoring_eq_iff {s} (x : (cube e).StateLabel r) (y : (cube e).StateLabel s) :
    stateColoring x = stateColoring y ↔ liftLabel _ x = liftLabel _ y := by
  constructor
  · intro h; funext u; rw [← portColor_stateColoring, ← portColor_stateColoring, h]
  intro h;funext v; exact congrFun h _

lemma respectsResolution_stateColoring (x : (cube e).StateLabel r) :
    RespectsResolution r (stateColoring x) := by
  rw [respectsResolution_iff]
  have chk (p : Flag e) (h : ¬Selected e p) :
      portColor (stateColoring x) p = portColor (stateColoring x) (resolveFlag e r p) := by
    let u : SelectedFlag e := ⟨_, (otherEnd_selected_iff e p).mpr h⟩
    let w := resolutionPermutation e r u
    have d : w.val = resolveFlag e r p := congrArg (resolveFlag e r) (otherEnd_involutive e p)
    have z := congrArg x (orbit_next ((cube e).permutation r) u)
    rw [← portColor_mate (p := p), ← d]
    change portColor _ u.val = _
    rw [portColor_stateColoring, portColor_stateColoring]; exact z.symm
  intro p
  by_cases d : Selected e p
  · have h := chk _ (fun i => (resolveFlag_selected_iff e r p).mp i d)
    rw [resolveFlag_involutive] at h; exact h.symm
  exact chk _ d

lemma exists_state (a : ArcColoring e) (h : RespectsResolution r a) :
    ∃ x : (cube e).StateLabel r, stateColoring x = a := by
  let f := fun u : SelectedFlag e => portColor a u.val
  have g (u) : f ((cube e).permutation r u) = f u :=
      ((respectsResolution_iff ..).1 h (otherEnd e u.val)).symm.trans (portColor_mate ..)
  let x : (cube e).StateLabel r := Quotient.lift f (fun x y d =>
    orbits _ f g _ _ ((on_cycle ..).2 d))
  exact ⟨x, funext fun v => congrArg a (arcStart_selectFlag ..)⟩

lemma stateColoring_lower {s i} (t : Cube.Step s r i)
   (x : (cube e).StateLabel r) (y : (cube e).StateLabel s)
   (h : liftLabel _ x = liftLabel _ y) :
    stateColoring x (bot e (indexCrossing e i)) = liftLabel _ x ((cube e).u i) := by
  let c := indexCrossing e i
  have h₁ := (respectsResolution_stateColoring r x).2 c true
  have h₂ := (respectsResolution_stateColoring s y).2 c true
  rw [←(stateColoring_eq_iff _ x y).2 h, t.2, smoothing_flip _ _ t.1] at h₂
  have u :
      endColor (stateColoring x) (bot e c) true = endColor (stateColoring x) (top e c) true := by
    generalize seifertSmoothing e r c = b at h₁ h₂
    cases b <;> first | exact h₁ | exact h₂
  exact (show endColor (stateColoring x) (bot e c) true = endColor (stateColoring x)
      (selectedVertex e c) true from
       (selected_incident e c).elim (fun p => p.symm ▸ u) (fun p => p ▸ rfl)).trans
    (portColor_stateColoring r x ((cube e).u i))

end

end OAI.Geometry.Skein.SignedMovie.ArcDiagram

namespace OAI.Geometry.Skein.SignedMovie.ArcDiagram

noncomputable section
open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
open Projection Function Set Filter
open scoped _root_.Topology Classical

variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)

open Khovanov.PlanarDiagram.Height

private lemma map_nhdsWithin_arc {f : ℝ→Space} {l r a} (i : InjOn f (Icc l r))
    (c : ContinuousOn f (Icc l r))
    (ha : a ∈ Icc l r) :
    map f (𝓝[Ioo l r] a) = 𝓝[f '' Ioo l r] (f a) := by
  let u : Icc l r := ⟨a, ha⟩
  let g := Set.domRestrict (Icc l r) f
  let t := (Subtype.val : (Icc l r)→ℝ) ⁻¹' (Ioo l r)
  have h : Subtype.val '' t = Ioo l r :=
    ext fun x => ⟨by rintro ⟨_, v, rfl⟩; exact v, fun v => ⟨⟨x, Ioo_subset_Icc_self v⟩, v, rfl⟩⟩
  rw [←h, ←image_comp]
  change map f (𝓝[Subtype.val '' t] (Subtype.val u)) =
    𝓝[g '' t] (g u)
  rw [← Topology.IsInducing.subtypeVal.map_nhdsWithin_eq, Filter.map_map]
  exact ((continuousOn_iff_continuous_domRestrict.mp c).isClosedEmbedding
      i.injective).isEmbedding.map_nhdsWithin_eq t u

def nodePoint (x : e.Node) := realCoords x.val

lemma nodePoint_injective : Injective (nodePoint e) :=
  realCoords.injective.comp Subtype.val_injective

lemma nodePoint_mem (x : e.Node) : nodePoint e x ∈ (curve D).support :=
  (realCoords_mem_curve D).2 (e.mem x)

def crossingPair (c : Crossing e) : PointPair := (nodePoint e (bot e c), nodePoint e (top e c))

lemma crossingPair_injective : Injective (crossingPair e) :=
  fun c u h => bot_injective c u (nodePoint_injective e (congrArg Prod.fst h))

def path (x : e.Node) := realCoords ∘ route e.toArcSubdivision x

def openArc (x : e.Node) := realCoords '' (e.strandArc x).openArc

def closedArc (x : e.Node) := realCoords '' (e.strandArc x).traceSet

lemma openArc_subset (x : e.Node) : openArc e x ⊆ closedArc e x :=
  image_mono (e.strandArc x).openArc_traceSet

lemma isClosed_arc (x : e.Node) : IsClosed (closedArc e x) :=
  ((isCompact_Icc.image_of_continuousOn (e.strandArc x).continuousOn).image
      realCoords.continuous).isClosed

lemma mem_openArc_or_endpoint {v : Space} {x} (h : v ∈ closedArc e x) :
   v ∈ openArc e x ∨ v = nodePoint e x ∨ v = nodePoint e (e.successor x) := by
  obtain ⟨_, u, rfl⟩ := h
  rcases (e.strandArc x).traceSet_cases u with j|j|j
  · exact Or.inl ⟨_, j, rfl⟩
  · exact Or.inr (.inl (congrArg realCoords (j.trans (e.start_eq x))))
  exact Or.inr (.inr (congrArg realCoords j))

lemma exists_arc {v} (h : v ∈ (curve D).support) : ∃ x, v ∈ closedArc e x :=
  Exists.imp (fun _ p => ⟨_, p, realCoords.apply_symm_apply v⟩) (e.exists_arc h)

lemma nodePoint_notMem_openArc {x y} : nodePoint e x ∉ openArc e y := by
  rintro ⟨p, m, u⟩
  exact disjoint_left.mp (e.interior_avoids_vertices y) (realCoords.injective u ▸ m) x.prop

lemma nodePoint_mem_only_adjacent {x y} (h : nodePoint e x ∈ closedArc e y) :
    y = x ∨ y = e.successor.symm x := by

  rcases (mem_openArc_or_endpoint e h).resolve_left (nodePoint_notMem_openArc e) with i|i
  · exact Or.inl (nodePoint_injective e i.symm)
  exact Or.inr (e.successor.eq_symm_apply.mpr (nodePoint_injective e i.symm))

lemma closedArc_subset (x) : closedArc e x ⊆ (curve D).support := by
  rintro _ ⟨_, i, rfl⟩
  exact (realCoords_mem_curve D).2 ((e.strandArc x).trace_subset i)

lemma openArc_unique {v : Space} {x y} (m : v ∈ openArc e x) (j : v ∈ openArc e y) : x = y := by
  obtain ⟨_, i, rfl⟩ := m
  obtain ⟨_, h, u⟩ := j
  exact not_not.mp fun n => disjoint_left.mp (e.apart x y n) i (realCoords.injective u ▸ h)

/-- Arm- and sign-marked reference. No shear or ordering yet. -/
def diagram : CrossingDiagram where
  support := (curve D).support
  compact := (regular_curve D e.compact).1
  crossings := Set.toFinset (Set.range (crossingPair e))
  crossingSign j := @decide (0 < DoublePoints.det (RegularProjection.XY (DoublePoints.positiveTangent D (realCoords.symm j.2)))
      (RegularProjection.XY (DoublePoints.positiveTangent D (realCoords.symm j.1)))) _
  branchSide v w := decide (∃ x, v = nodePoint e x ∧ w ∈ openArc e x)

lemma mem_crossings_iff {i} : i ∈ (diagram e).crossings ↔ ∃ c : Crossing e, i = crossingPair e c :=
  (Set.mem_toFinset).trans (Iff.intro
    (by rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩)
    (by rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩))

lemma outgoing_eq {w x} : (diagram e).branchSide (nodePoint e x) w = decide (w ∈ openArc e x) := by
  change decide (∃ y, _ ∧ _) = _
  rw [decide_eq_decide]
  exact ⟨by rintro ⟨y, d, i⟩; exact nodePoint_injective e d ▸ i, fun i => ⟨_, rfl, i⟩⟩

def IsCrossingNode (x : e.Node) : Prop := ∃ c : Crossing e, c.Incident x

lemma upper_isCrossingNode (c : Crossing e) : IsCrossingNode e (top e c) := ⟨c, .inl rfl⟩

lemma lower_isCrossingNode (c : Crossing e) : IsCrossingNode e (bot e c) := ⟨c, .inr rfl⟩

lemma mem_regularPart {p} :
   p ∈ (diagram e).offCrossings ↔ p ∈ (curve D).support ∧ ¬∃ x, IsCrossingNode e x ∧ p =
     nodePoint e x := by
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro (⟨j,h,rfl⟩ | ⟨j,h,rfl⟩) <;> obtain ⟨_,rfl⟩ := (mem_crossings_iff e).mp h
    · exact ⟨_, lower_isCrossingNode e _, rfl⟩
    exact ⟨_, upper_isCrossingNode e _, rfl⟩

  rintro ⟨x,⟨c,i|i⟩,rfl⟩ <;> cases i
  · exact Or.inr ⟨crossingPair e c, (mem_crossings_iff e).mpr ⟨_, rfl⟩, rfl⟩
  exact Or.inl ⟨crossingPair e c, (mem_crossings_iff e).mpr ⟨_, rfl⟩, rfl⟩

lemma openArc_subset_regularPart (x) : openArc e x ⊆ (diagram e).offCrossings := by
  intro v t
  exact (mem_regularPart e).mpr ⟨closedArc_subset e x (openArc_subset e x t), by rintro ⟨_, _, rfl⟩; exact nodePoint_notMem_openArc e t⟩

lemma nodePoint_mem_regularPart (x) :
    nodePoint e x ∈ (diagram e).offCrossings ↔ ¬IsCrossingNode e x := by
  rw [mem_regularPart, and_iff_right (nodePoint_mem e x)]
  simp [(nodePoint_injective e).eq_iff]

lemma ne_predecessor (x) : x ≠ e.successor.symm x :=
  fun j => e.ne_next x (e.successor.eq_symm_apply.mp j).symm

lemma incomingArc_germ {x} (u : IsCrossingNode e x) :
   openArc e (e.successor.symm x) =ᶠ[𝓝 (nodePoint e x)] (diagram e).offCrossings \ openArc e x := by
  have h :
      ∀ᶠp in 𝓝 (nodePoint e x), ∀ v : e.Node, p ∈ closedArc e v→ nodePoint e x ∈ closedArc e v :=
    eventually_all.mpr fun v => if g : nodePoint e x ∈ closedArc e v then
     .of_forall (fun _ _ => g)
      else ((isClosed_arc e v).isOpen_compl.eventually_mem g).mono fun _ y t => False.elim (y t)

  have g : ∀ᶠp in 𝓝 (nodePoint e x), ∀v : e.Node, p = nodePoint e v→ x = v :=
     eventually_all.mpr fun v => if j : x = v then .of_forall (fun _ _ => j) else
       (eventually_ne_nhds ((nodePoint_injective e).ne j)).mono fun _ w z => False.elim (w z)
  filter_upwards [h, g] with p h j
  exact propext ⟨fun w => ⟨openArc_subset_regularPart e _ w,
    fun k=>ne_predecessor e x (openArc_unique e k w)⟩,fun ⟨t,n⟩=> by
    obtain ⟨v, k⟩ := exists_arc e t.1
    have o : ∀v : e.Node, p ≠ nodePoint e v :=
      fun v l => (nodePoint_mem_regularPart e x).mp ((l.trans ((congrArg (nodePoint e) (j _ l)).symm)) ▸ t) u
    have q := ((mem_openArc_or_endpoint e k).resolve_right (not_or.mpr ⟨o _, o _⟩))
    exact ((nodePoint_mem_only_adjacent e (h _ k)).resolve_left (fun r => n (r ▸ q))) ▸ q⟩

lemma outgoing_germ (x) :
    (diagram e).branchFilter (nodePoint e x) true = 𝓝[openArc e x] nodePoint e x := by
  unfold CrossingDiagram.branchFilter
  congr 1; ext1; simp only [mem_ofPred_eq, outgoing_eq]
  rw [decide_eq_true_eq, and_iff_right_of_imp (fun h => openArc_subset_regularPart e _ h)]

lemma incoming_germ {x} (u : IsCrossingNode e x) :
    (diagram e).branchFilter (nodePoint e x) false = 𝓝[openArc e (e.successor.symm x)] nodePoint e
      x := by
  unfold CrossingDiagram.branchFilter
  rw [(nhdsWithin_eq_iff_eventuallyEqSet.mpr (incomingArc_germ e u))]
  congr 1; ext1; simp only [mem_ofPred_eq, outgoing_eq, decide_eq_false_iff_not]
  rfl

lemma openArc_eq_image (x : e.Node) : openArc e x = path e x '' middle _ x := by
  rw [path, image_comp]; rfl

lemma path_left (x : e.Node) : path e x (lo _ x) = nodePoint e x :=
  congrArg realCoords (e.start_eq x)

lemma path_right (x : e.Node) : path e x (hi _ x) = nodePoint e (e.successor x) := rfl

lemma injOn_path (x) : InjOn (path e x) (domain _ x) :=
   realCoords.injective.injOn.comp (e.strandArc x).inj (e.strandArc x).stays

lemma continuousOn_path (x) : ContinuousOn (path e x) (domain _ x) :=
  realCoords.continuous.comp_continuousOn (e.strandArc x).continuousOn

lemma outgoing_eq_map (x) :
    (diagram e).branchFilter (nodePoint e x) true = map (path e x) (𝓝[>] lo _ x) := by
  rw [outgoing_germ, openArc_eq_image, ←nhdsWithin_Ioo_eq_nhdsGT
      (lo_lt_hi (V := e.toArcSubdivision) x),
      ←path_left e x, map_nhdsWithin_arc (injOn_path e x) (continuousOn_path e x) (left_mem_Icc.mpr (lo_lt_hi _ x).le)]

lemma incoming_eq_map (x) (u : IsCrossingNode e (e.successor x)) :
    (diagram e).branchFilter (nodePoint e (e.successor x)) false = map (path e x)
      (𝓝[<] hi _ x) := by
  rw [incoming_germ e u, Equiv.symm_apply_apply, openArc_eq_image, ←nhdsWithin_Ioo_eq_nhdsLT
      (lo_lt_hi (V := e.toArcSubdivision) x),
      ←path_right e x, map_nhdsWithin_arc (injOn_path e x) (continuousOn_path e x) (right_mem_Icc.mpr (lo_lt_hi _ x).le)]

lemma branch_neBot {x} (u : IsCrossingNode e x) (w) :
    ((diagram e).branchFilter (nodePoint e x) w).NeBot := by
  cases w
  · let y := e.successor.symm x; have v : x = e.successor y := (e.successor.apply_symm_apply _).symm
    rw [v, incoming_eq_map _ _ (v ▸ u)]
    infer_instance
  rw [outgoing_eq_map]; infer_instance

end

end OAI.Geometry.Skein.SignedMovie.ArcDiagram

namespace OAI.Geometry.Skein.SignedMovie.ArcDiagram

noncomputable section
open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
open Projection Function Set Filter
open scoped _root_.Topology Classical

variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)

open Khovanov.PlanarDiagram.Height

lemma closedArc_subset_closure (x : e.Node) : closedArc e x ⊆ closure (openArc e x) := by
  have c : closure (middle _ x) = domain e.toArcSubdivision x :=
    closure_Ioo (lo_lt_hi _ x).ne
  rw [closedArc, Topology.OrientedCurve.Arc.traceSet, ←image_comp]
  change path e x '' domain _ x ⊆ _
  rw [openArc_eq_image, ←c]
  exact ((mapsTo_image ..).closure_of_continuousOn (c ▸ continuousOn_path e x)).image_subset

def regularArc (x : e.Node) := (diagram e).offCrossings ∩ closedArc e x

lemma openArc_subset_regularArc (x) : openArc e x ⊆ regularArc e x :=
   fun _ h => ⟨openArc_subset_regularPart e x h, openArc_subset e x h⟩

lemma isConnected_regularArc (x) : IsConnected (regularArc e x) :=
  have a : IsConnected (openArc e x) := openArc_eq_image e x ▸
    (isConnected_Ioo (lo_lt_hi _ x)).image _ ((continuousOn_path e x).mono Ioo_subset_Icc_self)
  ⟨a.nonempty.mono (openArc_subset_regularArc ..),
     a.isPreconnected.subset_closure (openArc_subset_regularArc ..)
       (inter_subset_right.trans (closedArc_subset_closure ..))⟩

lemma nodePoint_mem_arc (x) : nodePoint e x ∈ closedArc e x :=
  ⟨(e.strandArc x).startPoint, (e.strandArc x).start_mem_traceSet, congrArg realCoords
      (e.start_eq x)⟩

lemma nodePoint_mem_previous (x) : nodePoint e x ∈ closedArc e (e.successor.symm x) :=
  ⟨(e.strandArc _).endPoint, (e.strandArc _).end_mem_traceSet,
    congrArg realCoords (congrArg Subtype.val (e.successor.apply_symm_apply x))⟩

def AgreesOnArcs (a : ArcColoring e) (f : StrandColoring) := ∀x, ∀p ∈ regularArc e x, f p = a x

variable {e} {a b : ArcColoring e} {f g : StrandColoring}

lemma agreesAtRegularNodes (p : AgreesOnArcs e a f) : AgreesAtRegularNodes a :=
  fun x u => ((p x _ ⟨(nodePoint_mem_regularPart e x).mpr u, nodePoint_mem_arc e x⟩).symm.trans
      (p _ _ ⟨(nodePoint_mem_regularPart e x).mpr u, nodePoint_mem_previous e x⟩))

lemma eq_on_overlap (h : AgreesAtRegularNodes a) {x v w} (p : x ∈ regularArc e v)
    (j : x ∈ regularArc e w) :
    a v = a w := by
  by_cases s : ∃ u, x = nodePoint e u
  · obtain ⟨u, rfl⟩ := s
    have i := h u ((nodePoint_mem_regularPart e u).mp p.1)
    rcases nodePoint_mem_only_adjacent e p.2 with y|y <;> rcases nodePoint_mem_only_adjacent e j.2 with z|z <;>
      rw [y, z]
    exacts [i, i.symm]
  have u {y} (h : x ∈ closedArc e y) : x ∈ openArc e y :=
    (mem_openArc_or_endpoint e h).resolve_right (not_or.mpr
      ⟨fun d => s ⟨_, d⟩, fun d => s ⟨_, d⟩⟩)
  exact congrArg a (openArc_unique e (u p.2) (u j.2))

def extendColoring (a : ArcColoring e) : StrandColoring :=
  fun v => if t : v ∈ (diagram e).offCrossings then a ((exists_arc e t.1).choose) else false

lemma agreesOnArcs_extendColoring (p : AgreesAtRegularNodes a) :
    AgreesOnArcs e a (extendColoring a) := by
  intro x v t
  unfold extendColoring;rw [dite_eq_left t.1]
  exact eq_on_overlap p ⟨t.1, (exists_arc _ t.1.1).choose_spec⟩ t

lemma extendColoring_inf (a b : ArcColoring e) :
    extendColoring (a⊓b) = extendColoring a ⊓ extendColoring b := by
  funext v; unfold extendColoring
  by_cases h : v ∈ (diagram e).offCrossings
  · simp only [h, dite_eq_left, Pi.inf_apply]
  simp [h]

lemma eqOn_iff_eq (p : AgreesOnArcs e a f) (q : AgreesOnArcs e b g) :
    EqOn f g (diagram e).offCrossings ↔ a = b := by
  refine ⟨fun h => funext fun v => ?_, ?_⟩
  · obtain ⟨t, y⟩ := (isConnected_regularArc e v).nonempty
    rw [←p _ _ y, ←q _ _ y, h y.1]
  rintro rfl v d; obtain ⟨x, t⟩ := exists_arc e d.1
  rw [p x v ⟨d, t⟩, q x v ⟨d, t⟩]

lemma continuousOn_regularPart (p : AgreesOnArcs e a f) :
    ContinuousOn f (diagram e).offCrossings := by
  intro v t
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (Eq.refl (f v))
  have h : ∀ᶠy in 𝓝 v, ∀ u : e.Node, y ∈ closedArc e u→v ∈ closedArc e u :=
    eventually_all.mpr fun u => if i : v ∈ closedArc e u then .of_forall fun _ _ => i
        else ((isClosed_arc e u).isOpen_compl.eventually_mem i).mono
          fun _ e j => (e j).elim
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y m n
  obtain ⟨_, i⟩ := exists_arc e n.1
  exact (p _ _ ⟨n, i⟩).trans (p _ _ ⟨t, m _ i⟩).symm

lemma exists_arcColoring (p : ContinuousOn f (diagram e).offCrossings) :
    ∃a, AgreesOnArcs e a f := by
  refine ⟨fun x => f (isConnected_regularArc e x).nonempty.some, fun x _ h =>
    (((isConnected_regularArc e x).isPreconnected.image _ (p.mono (t := regularArc e x) inter_subset_left)).subsingleton
      (mem_image_of_mem _ h)
      (mem_image_of_mem _ (isConnected_regularArc e x).nonempty.some_mem))⟩

lemma branchColor_eq (p : AgreesOnArcs e a f) {v} (h : IsCrossingNode e v) (w) :
   (diagram e).HasBranchColor f (nodePoint e v) w ∧
   (diagram e).branchColor f (nodePoint e v) w = endColor a v w := by
  have s : ∀ᶠy in (diagram e).branchFilter (nodePoint e v) w, f y = endColor a v w := by
    cases w
    · rw [incoming_germ _ h]
      filter_upwards [self_mem_nhdsWithin] with y j
      exact p _ _ (openArc_subset_regularArc e _ j)
    rw [outgoing_germ]
    filter_upwards [self_mem_nhdsWithin] with y j
    exact p _ _ (openArc_subset_regularArc e _ j)
  have t : (diagram e).branchColor f (nodePoint e v) w = endColor a v w := by
    unfold CrossingDiagram.branchColor; rw [Bool.eq_iff_iff, decide_eq_true_eq]
    have := branch_neBot _ h w
    exact ⟨fun u => let ⟨_, v, z⟩ := (s.and u).exists;v.symm.trans z,
        fun i => i ▸ s⟩
  exact ⟨s.mono fun _ y => y.trans t.symm, t⟩

end

end OAI.Geometry.Skein.SignedMovie.ArcDiagram

namespace OAI.Geometry.Skein.SignedMovie.ArcDiagram

noncomputable section
open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
open Projection Function Set Filter
open scoped _root_.Topology Classical

variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)

def crossingOrder : CrossingOrder (crossingData (diagram e)) (crossingCount e) where
  crossing i := crossingPair e (indexCrossing e i)
  injective := (crossingPair_injective e).comp (indexCrossing e).injective
  mem_iff l := by
    rw [show (crossingData _).crossings = (diagram e).crossings from rfl, mem_crossings_iff]
    exact ⟨fun ⟨c, h⟩ => ⟨(indexCrossing e).symm c,
      ((congrArg _ ((indexCrossing e).apply_symm_apply _)).trans h.symm)⟩,
      by rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩⟩

lemma crossingSign_eq (c : Crossing e) :
    (diagram e).crossingSign (crossingPair e c) = decide (¬c.MirrorPositive) := by
  simp only [diagram, crossingPair, nodePoint, ContinuousLinearEquiv.symm_apply_apply,
      decide_eq_decide,
    MirrorPositive, Classical.not_not]
  rfl

lemma orientedResolution_iff (r c) :
    ((crossingOrder e).resolution r (crossingPair e c) = (diagram e).crossingSign
        (crossingPair e c)) ↔ seifertSmoothing e r c = true := by
  obtain ⟨i, rfl⟩ := (indexCrossing e).surjective c
  rw [crossingSign_eq, show crossingPair e (indexCrossing e i) =
      (crossingOrder e).crossing i from rfl,
    (crossingOrder e).resolution_apply]
  simp only [seifertSmoothing, Equiv.symm_apply_apply, decide_eq_decide];by_cases v : (indexCrossing e i).MirrorPositive
  · simp [v]
  simp [v]

lemma negativeCount_eq : (crossingOrder e).negativeCount = (normalizedCube e).negative := by
  change (∑ i, if (diagram e).crossingSign (crossingPair e (indexCrossing e i)) then
      (1 : ℤ) else 0) =
     ↑(Finset.univ.filter fun v : Crossing e => ¬v.MirrorPositive).card
  simp only [crossingSign_eq, decide_eq_true_eq]
  rw [←Finset.sum_boole]
  exact Equiv.sum_comp (indexCrossing e) (fun c => if ¬c.MirrorPositive then (1 : ℤ) else 0)

variable {e}

lemma follows_iff_endColor {r} {a : ArcColoring e} {f} (p : AgreesOnArcs e a f) (c : Crossing e) :
   (diagram e).RespectsResolution f ((crossingOrder e).resolution r) (crossingPair e c) ↔
      ∀w, endColor a (bot e c) w = endColor a (top e c) (flipIf (seifertSmoothing e r c) w) := by
  have u := branchColor_eq p (lower_isCrossingNode e c)
  have v := branchColor_eq p (upper_isCrossingNode e c)
  unfold CrossingDiagram.RespectsResolution
  refine forall_congr' fun w => ?_
  change
    ( (diagram e).HasBranchColor f (nodePoint e _) _ ∧ (diagram e).HasBranchColor f (nodePoint e _) _ ∧
      (diagram e).branchColor f (nodePoint e _) _ = (diagram e).branchColor f (nodePoint e _) _) ↔ _
  rw [and_iff_right (u w).1, and_iff_right (v w).1,
    (u _).2, (v _).2]
  simp only [orientedResolution_iff, flipIf]

lemma isResolutionColoring_iff {r} {a : ArcColoring e} {f} (p : AgreesOnArcs e a f) :
   IsResolutionColoring (diagram e) ((crossingOrder e).resolution r) f ↔
     RespectsResolution r a := by
  constructor
  · exact fun v => ⟨agreesAtRegularNodes p, fun c =>
      (follows_iff_endColor p c).mp (v.follows _ ((mem_crossings_iff _).2 ⟨_, rfl⟩))⟩

  intro w; refine ⟨continuousOn_regularPart p, fun i h => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_crossings_iff e).1 h
  exact (follows_iff_endColor p c).mpr (w.2 c)

lemma state_agrees {r} (x : (Resolution.cube e).StateLabel r) :
    AgreesOnArcs e (stateColoring x) (extendColoring (stateColoring x)) :=
  agreesOnArcs_extendColoring (respectsResolution_stateColoring _ x).1

variable (e)

def coloredDiagram : ColoredDiagram (diagram e) (normalizedCube e) where
  toCrossingOrder := crossingOrder e
  negativeCount_eq := negativeCount_eq e
  coloring _ x := extendColoring (stateColoring x)
  coloring_inf x y := extendColoring_inf (stateColoring x) (stateColoring y)
  coloring_eqOn_iff x y := (eqOn_iff_eq (state_agrees x) (state_agrees y)).trans (stateColoring_eq_iff _ x y)
  edgeWeight_eq {r s i} h x y hh :=
    ((branchColor_eq (state_agrees x) (lower_isCrossingNode e (indexCrossing e i)) true).2).trans
       (stateColoring_lower r h x y hh)
  colors_resolution _ x := (isResolutionColoring_iff (state_agrees x)).mpr (respectsResolution_stateColoring _ x)
  represents_coloring {b f} w := by
    let r := (crossingOrder e).vertex b
    have m := ((crossingOrder e).resolution_vertex b).symm
    obtain ⟨a, t⟩ := exists_arcColoring w.continuousOn
    have h : RespectsResolution r a := (isResolutionColoring_iff t).mp ⟨w.continuousOn,
      fun i h => CrossingDiagram.transport _ (f := f) (w.follows _ h) (m h)
        (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)⟩
    obtain ⟨x, rfl⟩ := exists_state r a h
    exact ⟨r, x, m, (eqOn_iff_eq t (state_agrees x)).2 rfl⟩

end

end OAI.Geometry.Skein.SignedMovie.ArcDiagram

namespace OAI.Geometry.Skein.SignedMovie.ArcDiagram

noncomputable section
open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
open Projection Function Set Filter
open scoped _root_.Topology Classical

variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)

open Khovanov.DoublePoints Khovanov.RegularProjection

lemma mem_crossings_iff_pair (x y : DiagramSpace) :
   (realCoords x, realCoords y) ∈ (diagram e).crossings ↔
     DoublePoint (D := D) x y ∧ x.2 < y.2 := by
  rw [mem_crossings_iff]; constructor
  · rintro ⟨c, h⟩
    have p : DoublePoint (D := D) (top e c) (bot e c) :=
      ⟨⟨e.mem _, e.mem _, c.hits.1⟩, fun h => c.hits.2 (Subtype.ext h)⟩
    rw [show x = (bot e c) from realCoords.injective (congrArg Prod.fst h),
       show y = (top e c) from realCoords.injective (congrArg Prod.snd h)]
    exact ⟨doublePoint_symm p, c.bot_lt_top⟩
  rintro ⟨i, t⟩
  obtain ⟨c,j|j⟩ := Crossing.exists_crossing e x y i
  · exact (t.asymm (j.1 ▸ j.2 ▸ c.bot_lt_top)).elim
  exact ⟨c, by simp only [j]; rfl⟩

def shearProjection (a : ℝ) : (diagram e).Realization where
  toCurve := Projection.shear a
  curve := (shearedCurve D a).curve
  fromCurve := (Projection.shear a).symm
  continuousOn_toCurve := (Projection.shear a).continuous.continuousOn
  continuousOn_fromCurve := (Projection.shear a).symm.continuous.continuousOn
  mapsTo_curve v h := by
    change (Projection.shear a).symm _ ∈ (diagram e).support
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  mapsTo_support := fun _ h => h
  invOn := ⟨fun _ _ => (Projection.shear a).symm_apply_apply _, fun _ _ => ContinuousLinearEquiv.apply_symm_apply ..⟩
  crossing_iff {v w} := by
    obtain ⟨v, rfl⟩ := realCoords.surjective v
    obtain ⟨w, rfl⟩ := realCoords.surjective w
    rw [mem_crossings_iff_pair]
    show _ ↔ realCoords v ∈ (curve D).support ∧ realCoords w ∈ (curve D).support ∧
      shearedX a v.1 = shearedX a w.1 ∧ yCoord v.1 = yCoord w.1 ∧ v.2 < w.2
    rw [realCoords_mem_curve, realCoords_mem_curve, ←and_assoc (c := v.2 < w.2), ←shearedCoord_ext]
    refine ⟨fun p => ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.2⟩, ?_⟩

    rintro ⟨m, n, t, y⟩
    exact ⟨⟨⟨m, n, t⟩, fun i => y.ne (congrArg Prod.snd i)⟩, y⟩

variable (a : ℝ)

lemma crossing_velocity_ne_zero {x y} (d : (x, y) ∈ (diagram e).crossings)
    (n : (shearedCurve D a).generic) :
    vx ((shearedCurve D a).conormal (Projection.shear a x)) ≠ 0 ∧
      vx ((shearedCurve D a).conormal (Projection.shear a y)) ≠ 0 := by
  obtain ⟨h, k, g, u, b⟩ := (shearProjection e a).crossing_iff.mp d
  have i := (shearProjection e a).mapsTo_curve h
  have j := (shearProjection e a).mapsTo_curve k
  change (Projection.shear a) _ ∈ _ at i j
  change (Projection.shear a _).fst = (Projection.shear a _).fst at g
  change (Projection.shear a x).2.1 = (Projection.shear a y).2.1 at u
  change (Projection.shear a x).2.2 < (Projection.shear a y).2.2 at b
  generalize Projection.shear a x = v, Projection.shear a y = w at *
  rcases v with ⟨l, v⟩; rcases w with ⟨r, w⟩
  cases g
  suffices ¬(shearedCurve D a).separated l from
     ⟨fun p => this ((n _).fold _ i p).2.2.2,
      fun p => this ((n _).fold _ j p).2.2.2⟩
  exact fun h => b.ne (congrArg Prod.snd (h i j u))

lemma node_velocity_ne_zero {x} (h : IsCrossingNode e x) (n : (shearedCurve D a).generic) :
    vx ((shearedCurve D a).conormal (Projection.shear a (nodePoint e x))) ≠ 0 := by
  obtain ⟨c,i|i⟩:=h <;> cases i
  · exact (crossing_velocity_ne_zero e a ((mem_crossings_iff e).2
      (show ∃d, crossingPair e c = crossingPair e d from ⟨_, rfl⟩)) n).2
  exact (crossing_velocity_ne_zero e a ((mem_crossings_iff e).2 ⟨c, rfl⟩) n).1

open Khovanov.PlanarDiagram.Height

lemma hasDerivAt_shearedPath {x t} (i : t ∈ domain e.toArcSubdivision x) :
   ∃ c m : ℝ, 0 < c ∧
    HasDerivAt (fun t => (Projection.shear a (path e x t)).1) m t ∧
    vx ((shearedCurve D a).conormal (Projection.shear a (path e x t))) = c*m := by
  let g := e.chart x
  have h : t ∈ g.ParameterDomain := e.interval_subset x i
  change ∃c m, 0 < c ∧ HasDerivAt (Prod.fst ∘ (shearedCoords a) ∘ (e.arc x).arc.strand) m t ∧
    vx ((shearedCurve D a).conormal ((shearedCoords a) ((e.arc x).arc.strand t))) = c*m
  rw [e.strand_eq_chart]
  exact ⟨_, _, g.positive_det (g.parametrize_mem_source h),
    ((shearedCoords a).hasFDerivAt.comp_hasDerivAt _ (g.hasDerivAt_parametrize h)).fst,
    congrArg Prod.fst (tangent_shearedCurve a g (g.parametrize_mem_source h) (g.parametrize_mem_support h))⟩

lemma branch_direction {x} (k : IsCrossingNode e x) (w : Bool) (n : (shearedCurve D a).generic) :
  if w = decide (0 < vx ((shearedCurve D a).conormal (Projection.shear a (nodePoint e x)))) then
     ∀ᶠp in (diagram e).branchFilter (nodePoint e x) w, (Projection.shear a (nodePoint e x)).1 <
       (Projection.shear a p).1
  else ∀ᶠp in (diagram e).branchFilter (nodePoint e x) w, (Projection.shear a p).1 <
    (Projection.shear a (nodePoint e x)).1 := by

  have u := node_velocity_ne_zero e a k n
  cases w
  · obtain ⟨y, rfl⟩ := e.successor.surjective x
    obtain ⟨c, m, q, d, r⟩ := hasDerivAt_shearedPath e a (right_mem_Icc.mpr (lo_lt_hi _ y).le)
    rw [path_right] at r
    rw [incoming_eq_map _ _ k, r]
    have s : m ≠ 0 := right_ne_zero_of_mul ((r ▸ u))
    rcases lt_or_gt_of_ne s with s|s
    · rw [ite_eq_left (decide_eq_false ((mul_neg_of_pos_of_neg q s).not_gt)).symm]
      rw [Filter.eventually_map, ←path_right]
      exact eventually_nhdsWithin_iff.mpr ((increasing d.neg (neg_pos.mpr s)).mono
        fun _ p h => neg_lt_neg_iff.mp (p.2 h))
    rw [ite_eq_right (by rw [decide_eq_true (mul_pos q s)]; exact Bool.false_ne_true)]
    rw [Filter.eventually_map, ←path_right]
    exact eventually_nhdsWithin_iff.mpr ((increasing d s).mono fun _ p => p.2)
  obtain ⟨c, m, q, d, r⟩ := hasDerivAt_shearedPath e a (left_mem_Icc.mpr (lo_lt_hi _ x).le)
  rw [path_left] at r
  rw [outgoing_eq_map, r]
  have s : m ≠ 0 := right_ne_zero_of_mul (r ▸ u)
  rcases lt_or_gt_of_ne s with s|s
  · rw [ite_eq_right (by rw [decide_eq_false ((mul_neg_of_pos_of_neg q s).not_gt)]; exact Ne.symm Bool.false_ne_true)]
    rw [Filter.eventually_map, ←path_left]
    exact eventually_nhdsWithin_iff.mpr ((increasing d.neg (neg_pos.mpr s)).mono
        fun _ p h => neg_lt_neg_iff.mp (p.1 h))

  rw [ite_eq_left (decide_eq_true (mul_pos q s)).symm, Filter.eventually_map, ←path_left]
  exact eventually_nhdsWithin_iff.mpr ((increasing d s).mono fun _ p => p.1)

lemma compatible_shearProjection (n : (shearedCurve D a).generic) :
    CrossingDiagram.Realization.CompatibleFraming (diagram e) (shearProjection e a)
      (shearedCurve D a) where
  surface := rfl
  branch_eq i j w := by
    obtain ⟨x, k, rfl⟩ :=
      not_not.mp ((not_iff_not.mpr (mem_regularPart e |>.trans (and_iff_right i))).mp j)
    exact ⟨branch_neBot _ k _, ArcDiagram.branch_direction e a k w n⟩
  crossingSign_eq j h := by
    obtain ⟨x, rfl⟩ := (mem_crossings_iff _).mp h
    exact (crossingSign_eq e x).trans ((decide_eq_decide.mpr
     (show ¬x.MirrorPositive ↔ x.OriginalPositive from Classical.not_not)).trans
      (crossingSign_shear a (e.mem _) (e.mem _)).symm)

lemma generic_constant_family {L : Projection.FramedCurve} (t : L.regular) (n : L.generic) (x) :
    GenericFiberAt (fun _ : ℝ => L) 0 x where
  upperCompact := by
    have h {S : Set Space} (i : IsClosed S) :
        IsCompact (L.support ∩ S) := t.1.inter_right i
    refine ⟨?_, ?_⟩
    · apply IsCompact.of_isClosed_subset (s := Prod.snd '' L.support) (t.1.image continuous_snd)
      · exact t.1.isClosed.preimage (continuous_const.prodMk continuous_id)
      exact fun y e => ⟨_, e, rfl⟩
    intro U j w
    have k : IsCompact (L.support∩ (Prod.snd ⁻¹' Uᶜ)) :=
      h (j.isClosed_compl.preimage continuous_snd)
    have i : x ∉ Prod.fst '' (L.support ∩ Prod.snd ⁻¹' Uᶜ) := by
      rintro ⟨⟨x, y⟩, ⟨p, t⟩, rfl⟩
      exact t (w p)
    exact ((continuousAt_snd (p := ((0 : ℝ), x))).eventually
        ((k.image continuous_fst).isClosed.isOpen_compl.eventually_mem i)).mono fun _ y _ h =>
      not_not.mp fun u => y ⟨_, ⟨h, u⟩, rfl⟩
  generic := n x
  locallyImplicit _ i := (t.2 _).form i

variable (n : (shearedCurve D a).generic)

include e n in
lemma exists_sweep : ∃l r, ContainsDiagram (shearProjection e a) l r ∧
    (shearProjection e a).StateCorrespondence l r (closedWord (shearedCurve D a)) := by
  have t := regular_shearedCurve D a e.compact
  let M : GenericLink := ⟨_, zeroOffSupport_shearedCurve D a, t, n⟩
  obtain ⟨l, r, h, u⟩ := BallEvaluation.closedReading M
  exact ⟨l, r, fun _ i => Ioo_subset_Icc_self (h _ i),
    CrossingDiagram.Realization.correspondence_step (σ := fun _ : ℝ => shearedCurve D a) (p := 0) (compatible_shearProjection e a n) u (generic_constant_family t n)⟩

open Lee.Khovanov.ClosedTangles

/-- Exposure used for the chain comparison. Can equivalently work on any full, calibrated frame. -/
structure Sweep where
  left : ℝ
  right : ℝ
  contains : ContainsDiagram (shearProjection e a) left right
  correspondence : (shearProjection e a).StateCorrespondence left right (closedWord (shearedCurve D a))

def sweep (n : (shearedCurve D a).generic) : Sweep e a where
  left := (exists_sweep e a n).choose
  right := (exists_sweep e a n).choose_spec.choose
  contains := (exists_sweep e a n).choose_spec.choose_spec.1
  correspondence := (exists_sweep e a n).choose_spec.choose_spec.2

namespace Sweep
variable {a e} (s : Sweep e a)

abbrev closedPath (D : Khovanov.FramedCurve) (a : ℝ) := (closedWord (shearedCurve D a)).basedComplex

abbrev complex (D : Khovanov.FramedCurve) (a : ℝ) := (closedPath D a).complex

def cubeComparison : CubeComparison (normalizedCube e) (complex D a) :=
  s.contains.comparison (coloredDiagram e) s.correspondence

def presentation : RealizedComplex (normalizedCube e).reesComplex :=
  ⟨_, s.cubeComparison.chainEquiv⟩

lemma phase_initial :
    s.cubeComparison.phase (s.cubeComparison.vertexEquiv (closedPath D a).baseState.val.1) = 1 :=
  (s.contains.complete (coloredDiagram e) s.correspondence).phase_initial

end Sweep

end

end OAI.Geometry.Skein.SignedMovie.ArcDiagram
