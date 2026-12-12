import OAI.Geometry.ExoticSphere.BigradedTrace.LegsAndTurns
import OAI.Geometry.ExoticSphere.CollarSlots.SlotWindows
import OAI.Geometry.ExoticSphere.Holonomy.BasedVanKampen
import OAI.Geometry.ExoticSphere.Holonomy.FreeLoopCoordinates
import OAI.Geometry.ExoticSphere.Holonomy.PeripheralLoops
import OAI.Geometry.ExoticSphere.VertexCharge.Models
import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.WeightedSamples

/-!
Rotation-equivariant seam data give coefficients on regular collar windows and their restrictions.
-/

/-! World frames in the unsigned `HandleColors` colors are regular circle bundles. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Charge.CollarCoefficients
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Set Function Incidence
open Decomposition BigradedTrace CollarSlots Holonomy SlotAction JetCharts
variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

/-! Intrinsic rotations, criterion for `DirectEmbedding` via equivariance. -/

section
variable {F G : ProductChart}

def rotate (F : ProductChart) (t : Circle) (x : F.cylinder.inside.X) : F.cylinder.inside.X :=
  F.chart.f (t * (F.rev.f x).1, (F.rev.f x).2)

lemma rotate_frame (F : ProductChart) (t : Circle) (a b) :
    rotate F t (F.chart.f (a, b)) = F.chart.f (t*a, b) := by
  rw [rotate, F.rev_frame]

lemma rotate_cancel (F : ProductChart) (t : Circle) (x) :
    rotate F t⁻¹ (rotate F t x) = x := by
  obtain ⟨⟨_, _⟩, rfl⟩ := F.surjective x
  rw [rotate_frame, rotate_frame, inv_mul_cancel_left]

def RotationEquivariant (F G : ProductChart) (j : Manifold.Collars.OrientedEmbedding
      F.cylinder.inside G.cylinder.inside) :
    Prop :=
  ∀ t x, j.f (rotate F t x) = rotate G t (j.f x)

abbrev reframe (F G : ProductChart) (j : Manifold.Collars.OrientedEmbedding F.cylinder.inside
      G.cylinder.inside) :=
  (F.chart.comp j).comp G.rev

lemma rotation_formula {j} (h : RotationEquivariant F G j) (t x : Circle) (y) :
    (reframe F G j).f (t*x, y) =
      (t * ((reframe F G j).f (x, y)).1, ((reframe F G j).f (x, y)).2) := by
  change G.rev.f (j.f (F.chart.f _)) = _
  rw [← rotate_frame, h, rotate, G.rev_frame]
  rfl

def RotationEquivariant.run {j} (h : RotationEquivariant F G j) : DirectEmbedding F G where
  flip := false
  base y := ((reframe F G j).f (1, y)).2
  place := reframe F G j
  base_eq x y := by simpa using congrArg Prod.snd (rotation_formula h x 1 y)

  equivariant x z y := congrArg Prod.fst (rotation_formula h x z y)
  direct := rfl

lemma recover (F : ProductChart) (x) :
    F.chart.f (F.rev.f x) = x := by
  obtain ⟨_, rfl⟩ := F.surjective x
  rw [F.rev_frame]

lemma RotationEquivariant.toCylinderPlacement {j} (h : RotationEquivariant F G j) :
    h.run.toCylinderPlacement = j := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  exact (recover G _).trans (congrArg j.f (recover F x))

end

/-- Scale lift. -/
abbrev inc : HandleColors → SignedColor := VertexColor.lift (by decide) (subset_univ _)

abbrev code (c : HandleColors) := (inc c).color

abbrev chamberBoundary (c : HandleColors) := (inc c).slotTurn

abbrev ChosenSeams : Set Seam := {i | i.val < 6}

lemma not_cable_of_chosen : ∀ i ∈ ChosenSeams, VertexCharge.cable i = false := by
  change ∀ i : Seam, i.val < 6 → VertexCharge.cable i = false
  decide

structure SeamCoefficients (O : WestComplement p) where
  part (i : Seam) : VertexCharge.SeamModel p i

def base : HandleColors → Manifold.Collars.OrientedManifold 2
 | .band => Annulus
 | .vertex .. => Pages.PlanarCurves.page 2

def shape : HandleColors → Surface
 | .band => .annulus
 | .vertex .. => .pants

def legEquiv : PeripheralLoops.Tip ≃ Legs .pants where
  toFun j := j.elim 2 (fun i => ![0, 1] i)
  invFun := ![some 0, some 1, none]
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

namespace SeamCoefficients
variable (P : SeamCoefficients O)

def frame :
    (c : HandleColors) → Manifold.Collars.OrientedEmbedding (total (base c)) (chamberSpace O (code c))
 | .band => torusFrame
 | .vertex i _ => (P.part i).base

lemma onto (c : HandleColors) : Surjective (P.frame c).f := by
  cases c with
  | band => exact torus.surjective
  | vertex i hi => exact (P.part i).prod_surj (not_cable_of_chosen i hi)

/-- Surface in native positive Y orientations. -/
def surface (c : HandleColors) : ProductChart :=
  ⟨base c, chamber O (code c), P.frame c, P.onto c⟩

lemma regularAtlas (c : HandleColors) : (P.surface c).Decomposable := by
  cases c with
  | band => exact ⟨annulusHeightDecomposition⟩
  | vertex _ _ => exact ⟨pageTwoHeightDecomposition⟩

def rotationAction : (c : HandleColors) → LoopBasis (P.surface c) (shape c)
 | .band => annularLoopBasis
 | .vertex i hi =>
   { basepoint := PeripheralLoops.mark
     generators := PeripheralLoops.gen
     free := PeripheralLoops.free.freely_generates
     paths := LoopBasis.paths_of_decomposable (P.regularAtlas (.vertex i hi)) _ }

def legs (i : Seam) (hi : i ∈ ChosenSeams) : BigradedTrace.IncidentSlots i ≃ Legs .pants where
  toFun l := legEquiv ((P.part i).freeBoundaries l).val
  invFun j := (P.part i).freeBoundaries.symm ⟨legEquiv.symm j, fun _ => not_cable_of_chosen i hi⟩
  left_inv l := by simp
  right_inv j := by simp

lemma branch_eq_leg (i : Seam) (hi : i ∈ ChosenSeams) (j : PeripheralLoops.Tip) :
    (P.rotationAction (.vertex i hi)).mappedGenerator (legEquiv j) =
      PeripheralLoops.boundaryLoop j := by
  rcases j with _|j
  · rfl
  · fin_cases j <;> rfl

/-- Check a leg by the negative meridian. -/
lemma along {i : Seam} {hi : i ∈ ChosenSeams} (l : BigradedTrace.IncidentSlots i)

    (f : DirectEmbedding torus (P.surface (.vertex i hi)))
    (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 8)
    (hr : ∀ y : Circle, f.base (y, 0) =
      Pages.PlanarCurves.cuff ((P.part i).freeBoundaries l).val (y⁻¹, d)) :
    annularLoopBasis.Along (P.rotationAction (.vertex i hi)) f (P.legs i hi l) := by
  let q : Path annularLoopBasis.basepoint annularLoopBasis.basepoint := {
    toFun t := (Circle.exp (-(2 * Real.pi * t)), 0)
    continuous_toFun := by fun_prop
    source' := by simp [annularLoopBasis]
    target' := by simp [annularLoopBasis] }
  have hz : windingNumber ⟦q⟧ = 1 := by
    apply windingNumber_eq _ _ (fun t => -(2 * Real.pi * t)) (by fun_prop) (fun _ => rfl) <;>
      simp [annularLoopBasis, azimuth, angleAt]
  let j := ((P.part i).freeBoundaries l).val
  refine annularLoopBasis_along _ _ (legEquiv j) q hz (PeripheralLoops.cuffLoop j d hd) ?_
    (PeripheralLoops.approach j d hd) ?_
  · intro t
    refine (hr _).trans ?_
    rw [Circle.exp_neg, inv_inv]
    rfl
  · rw [branch_eq_leg]
    exact PeripheralLoops.conjugacy ..

abbrev Windows (c : HandleColors) := SlotAction.slots (code c)

abbrev center : Windows .band := ⟨0, rfl⟩

lemma chamberBoundary_square (c : HandleColors) (s) :
    chamberBoundary c s * chamberBoundary c s = 1 := by
  cases c with
  | band => rfl
  | vertex i _ => exact bridge_square i s

lemma chamberBoundary_twice (c : HandleColors) (s) (z) :
    (chamberBoundary c s).act ((chamberBoundary c s).act z) = z := by
  rw [← TorusMatrix.mul_act, chamberBoundary_square, TorusMatrix.one_act]

def pattern {c : HandleColors} (s : Windows c) (z : Angles) :=
  boundaryPoint s ((chamberBoundary c s).act z)

variable (W : SlotAtlas O)

def slot {c : HandleColors} (s : Windows c) (z : Angles) (u : Band) :
    (chamberSpace O (code c)).X :=
  W.frame _ (pattern s z, u)

lemma center_inclusion (z u) : slot W center z u = (z, u) := by
  apply W.pointLabel_inj
  change W.pointLabel _ (W.frame _ (boundaryPoint center ((1 : TorusMatrix).act z), u)) = _
  rw [TorusMatrix.one_act, W.pointLabel_frame]
  exact (W.torusCylinder_name z u).symm

lemma slot_inclusion (s : Windows .band) (z u) : slot W s z u = (z, u) := by
  have e : s = center := Subtype.ext s.prop
  rw [e]
  exact center_inclusion W z u

open CollarSlots.Leg

def level {i : Seam} {hi : i ∈ ChosenSeams} (l : Windows (.vertex i hi)) (u : Band) : OpenUnit :=
  ⟨-toJoint i l (collarHeight (.vertex i) l u), by
    obtain ⟨_, _⟩ := (leg_to ..).mpr (located (.vertex i) l u)

    constructor <;> linarith⟩

lemma slot_vertex {i : Seam} {hi : i ∈ ChosenSeams}
    (l : Windows (.vertex i hi)) (z u) :
    slot W l z u = cuff p l z (level l u) := by
  apply W.pointLabel_inj
  rw [slot, pattern, W.pointLabel_frame]
  have hh : (level l u).val < 3/4 :=
    neg_lt.mp ((leg_to ..).mpr (located (.vertex i) l u)).1
  erw [pointLabel_cuff W _ _ _ hh]
  rw [show -(level l u).val = _ from neg_neg _, from_to]
  rfl

lemma slot_base {i : Seam} {hi : i ∈ ChosenSeams}
    (l : Windows (.vertex i hi)) (x y : Circle) (u) :
    slot W l (x, y) u = (P.surface (.vertex i hi)).chart.f
      (x * y ^ (P.part i).height l,
        Pages.PlanarCurves.cuff ((P.part i).freeBoundaries l).val (y⁻¹, (level l u).val)) :=
  (slot_vertex W l _ u).trans ((P.part i).cuff l x y (level l u))

lemma rotate_slot (t : Circle) {c : HandleColors}
    (s : Windows c) (x y : Circle) (u) :
    rotate (P.surface c) t (slot W s (x, y) u) = slot W s (t*x, y) u := by
  cases c with
  | band =>
    rw [slot_inclusion, slot_inclusion]
    exact rotate_frame (P.surface .band) t x (y, u)
  | vertex i hi =>
    rw [slot_base P, slot_base P, rotate_frame, mul_assoc]

lemma slot_or {c : HandleColors} (a : (chamberSpace O (code c)).X) :
    (∃ s : Windows c, ∃ x y u, slot W s (x, y) u = a) ∨
    a ∈ (W.window (code c)).core := by
  by_cases h : a ∈ range (W.window (code c)).slot

  · obtain ⟨⟨⟨s, z⟩, u⟩, rfl⟩ := h
    obtain ⟨x, y, e⟩ : ∃ x y, (chamberBoundary c s).act (x, y) = z :=
      ⟨_, _, chamberBoundary_twice c s z⟩
    exact Or.inl ⟨s, x, y, u, by rw [slot, pattern, e]; rfl⟩
  exact Or.inr h

lemma rotate_core (t : Circle) {c : HandleColors} {a}
    (ha : a ∈ (W.window (code c)).core) :
    rotate (P.surface c) t a ∈ (W.window (code c)).core := by
  rcases slot_or W (c := c) (rotate (P.surface c) t a)
    with ⟨s,x,y,u,h⟩ | h
  · have e : slot W s (t⁻¹ * x, y) u = a := by
      rw [← rotate_slot P, h, rotate_cancel]
    exact (ha ⟨_, e⟩).elim
  exact h

/-! Reading arbitrary erasure layouts. The vertical slide is independent of angle, by finiteness
and connectedness. -/

variable {W} {c d : HandleColors}

abbrev WindowMap (W : SlotAtlas O) (c d : HandleColors) :=
  Skein.Collar.Embedding (W.window (code c)) (W.window (code d))

def RespectsWindow (p : WindowMap W c d) (s : Windows c) (r : Windows d) : Prop :=
  ∀ z, p.base (pattern s z) = pattern r z

structure Regular (p : WindowMap W c d) : Prop where
  respectsWindow (s : Windows c) : ∃ r, RespectsWindow p s r
  fixed : ∀ x ∈ (W.window (code c)).core, W.pointLabel (code d) (p.ambient.f x) = W.pointLabel (code c) x

lemma slide_indep (p : WindowMap W c d) (s : Windows c) (z z' : Angles) :
    p.profile (pattern s z) = p.profile (pattern s z') := by
  have hs : IsLocallyConstant (fun a : Angles => p.profile (boundaryPoint s a)) := by
    intro U
    refine isOpen_iff_mem_nhds.mpr (fun a ha => ?_)
    filter_upwards [((here_boundaryPoint s a).continuous.eventually (p.frozen _))]
      with y hy
    exact show p.profile (boundaryPoint s y) ∈ U by rw [hy]; exact ha
  exact hs.apply_eq_of_preconnectedSpace ..

lemma RespectsWindow.run {p : WindowMap W c d} {s r} (h : RespectsWindow p s r) (z : Angles) (u) :
    p.ambient.f (slot W s z u) = slot W r z ((p.profile (pattern s 1)).mapBand u) := by
  refine (p.slot (pattern s z) u).trans ?_
  rw [slide_indep p s z 1, h z]
  rfl

private lemma owns_unique {i} (hc : i ∈ vertices (code c)) (hd : i ∈ vertices (code d)) :

    c = d := by
  cases c with
  | band => exact False.elim hc
  | vertex j _ =>
    cases d with
    | band => exact False.elim hd
    | vertex k _ =>
      cases (show i = j from hc)
      cases (show i = k from hd)
      rfl

lemma Regular.rotationEquivariant {p : WindowMap W c d} (h : Regular p) :
    RotationEquivariant (P.surface c) (P.surface d) p.ambient := by
  intro t a
  rcases slot_or W (c := c) a with ⟨s,x,y,u,rfl⟩ | ha
  · obtain ⟨r, h⟩ := h.respectsWindow s
    rw [rotate_slot, h.run, h.run, rotate_slot]
  obtain ⟨i, y, e⟩ := W.core_window.mp ha
  have hc := W.pointLabel_valid (code c) a
  have hd := W.pointLabel_valid (code d) (p.ambient.f a)
  rw [h.fixed a ha, e] at hd
  rw [e] at hc
  obtain rfl : c = d := owns_unique hc.1 hd.1
  rw [W.pointLabel_inj _ (h.fixed a ha)]
  exact W.pointLabel_inj _ (h.fixed _ (rotate_core P W t ha))

theorem along_slot {i} {hi : i ∈ ChosenSeams}
    {p : WindowMap W .band (.vertex i hi)}
    (l : Windows (.vertex i hi)) (k : RespectsWindow p center l)
    (f : DirectEmbedding torus (P.surface (.vertex i hi))) (e : f.toCylinderPlacement = p.ambient) :
    annularLoopBasis.Along (P.rotationAction (.vertex i hi)) f (P.legs i hi l) := by
  let u := (p.profile (pattern center 1)).mapBand 0
  have hu : (level l u).val ∈ Ioc (0 : ℝ) 8 :=
    ⟨(level l u).prop.1, (level l u).prop.2.le.trans (by norm_num)⟩

  apply P.along l f _ hu
  intro y
  have eq : (P.surface (.vertex i hi)).chart.f (f.place.f (1, (y, 0))) =
      p.ambient.f (slot W center (1, y) 0) := by
    rw [center_inclusion, ← e]
    exact (into_frame torus _ f.toFiberEmbedding _).symm
  rw [k.run, slot_base P] at eq
  exact (f.base_eq 1 _).symm.trans (congrArg Prod.snd ((P.surface _).chart.inj eq))

variable {I : Type} {a : I → HandleColors} {b : HandleColors}

abbrev reindexSeams (q : VertexOperation a b) : SlotOperation (code ∘ a) (code b) :=
  (q.lift (σ' := true) (by decide) (subset_univ _)).includeColors

lemma mem_slotWord_of_mem_bandWord (q : VertexOperation a b) {i s} (h : (i, 1) ∈ q.bandWord s) :
    ∃ t, (i, t) ∈ (reindexSeams q).slotWord s := by
  let q' := q.lift (σ' := true) (by decide) (subset_univ _)
  exact ⟨_, q'.mem_markedWord.mpr
    ⟨(q'.band h).2.1, .inr ⟨1, h, rfl⟩⟩⟩

lemma angle (q : VertexOperation a b) {i r t} (h : (i, t) ∈ (reindexSeams q).slotWord r) :
    t * chamberBoundary (a i) (port (code (a i)) r) = chamberBoundary b r := by
  let q' := q.lift (σ' := true) (by decide) (subset_univ _)
  rcases (q'.mem_markedWord.mp h).2 with ⟨g,rfl⟩ | ⟨u,k,rfl⟩
  · rw [(q.core g).1, port_eq ((reindexSeams q).dest h), TorusMatrix.left_one]
  · rw [(q.band k).2.2 rfl, (q.band k).1, show chamberBoundary .band _ = 1 from rfl,
      TorusMatrix.right_one, TorusMatrix.right_one]

open Skein.EnhancedSewing
open Skein.Collar hiding Leg ActivePlacement
open CollarSlots.SlotAtlas

variable {q : VertexOperation a b} {e : SlotPlacements O (reindexSeams q)} {h : PhaseMode}

def Raw (W : SlotAtlas O) (h : PhaseMode) (q : VertexOperation a b)
    (t : Placement (W.collarInput h ∘ code ∘ a) (W.collarInput h (code b))) : Prop :=

  ∀ i (hi : i ∈ t.used),
    Regular (c := a i) (d := b) (W := W) (t.leg hi) ∧
    ∀ (s : Windows (a i)) (r : Windows b),
      (i, 1) ∈ q.bandWord r → RespectsWindow (W := W) (t.leg hi) s r

lemma torusMap_pattern {i} (hi : i ∈ (reindexSeams q).used) (s : Windows (a i)) (z) :
    torusMap hi (pattern s z) = pattern (c := b) (route hi s).slot z := by
  let k := route hi s
  have eq : k.turn * chamberBoundary (a i) s = chamberBoundary b k.slot :=
    k.port_eq ▸ angle q k.mem
  change boundaryPoint _ (k.turn.act ((chamberBoundary (a i) s).act _)) = _
  rw [← TorusMatrix.mul_act, eq]
  rfl

lemma raw_of_same (v : W.OrderedPlacements (reindexSeams q) e)
    {t : Placement (W.collarInput h ∘ code ∘ a) (W.collarInput h (code b))}
    (u : t.used = (v.insertion h).used)
    (same : ∀ i hi hi', (t.leg (i := i) hi).Equivalent ((v.insertion h).leg hi')) :
    Raw W h q t := by
  intro i hi
  have hi' : i ∈ (reindexSeams q).used := show i ∈ (v.insertion h).used from u ▸ hi
  have rolls (s) : RespectsWindow (W := W) (c := a i) (d := b) (t.leg hi) s (route hi' s).slot :=
    fun z => (congrFun (same i hi hi').f _).trans (torusMap_pattern hi' s z)
  refine ⟨⟨fun s => ⟨_, rolls s⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [(same i hi hi').core hx]
    obtain ⟨_, _, g⟩ := W.core_window.mp hx
    exact (v.core hi' g).trans g.symm

  · intro s r g
    obtain ⟨_, m⟩ := mem_slotWord_of_mem_bandWord q g
    have k : code (a i) = .band := congrArg code (q.band g).1
    rw [show r = (route hi' s).slot from
      Subtype.ext ((reindexSeams q).band k m (route hi' s).mem)]
    exact rolls s

theorem exists_raw [Finite I]
    (f : Skein.Collar.Expression (W.collarInput h ∘ code ∘ a) (W.collarInput h (code b)))
    (ef : W.operation h (reindexSeams q) = f.erase) :
    ∃ t, f = Skein.Collar.Placement.expression t ∧ Raw W h q t := by
  let v := (W.exists_orderedPlacements (reindexSeams q)).choose_spec
  have eq : (v.insertion h).expression.Equivalent f :=
    Expression.erase_eq.mp ((v.erase_insertion h).trans ef)
  obtain ⟨t, rfl, st⟩ := Expression.Equivalent.matching eq
  exact ⟨⟨(v.insertion h).used, t⟩, rfl, raw_of_same v rfl (fun i hi _ => (st.g ⟨i, hi⟩).symm)⟩

end SeamCoefficients

end Charge.CollarCoefficients

/-! The projection of any `HandleColors` layout into `Skein.SpatialAlgebra` factors through
`AtlasContexts`. -/

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Charge.CollarCoefficients
open _root_.CategoryTheory Category Opposite Function Set
open Decomposition BigradedTrace CollarSlots Holonomy SlotAction OAI.CategoryTheory.DG Skein.Collar
  Skein.EnhancedSewing Skein.PhasedTangle
variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

variable (W : SlotAtlas O) (P : SeamCoefficients O)

def chamberRename : SubstitutionMap (W.collarInput .lifted ∘ code) :=
  ((VertexColor.rename _ _ : SubstitutionMap inc).comp (includeColors _ _)).comp
    (W.rename _)

abbrev SeamContexts := TotalContext (PullbackColor (chamberRename W))

abbrev SeamCoefficients.atlas : Atlas := ⟨HandleColors, P.surface⟩

lemma SeamCoefficients.atlas_regularAtlas : P.atlas.Decomposable := P.regularAtlas

abbrev SeamCoefficients.atlasCategory := AtlasContexts P.atlas.withDisk

section Reflect
open Skein.SpatialAlgebra

variable {I : Type} {Q : Topology.Prism} {A : I → ProductChart} {B : ProductChart}

abbrev PhasedColor (Q : Topology.Prism) (F : ProductChart) := F.color .lifted Q

variable (n : Operation (PhasedColor Q ∘ A) (PhasedColor Q B))
  (h : ∀ z : Q, ∀ i (hi : i ∈ n.used), RotationEquivariant (A i) B (n.placement z hi))

def sheet : DisjointFamily Q false A B where
  support := n.used
  atVar i hi := {
    embedding z := (h z i hi).run.toFiberEmbedding
    smooth := (((Skein.Cylinder.PlacementPiecewiseSmooth.const (A i).chart).thenP
      (n.operationFamily.pp.slot ⟨i, hi⟩)).thenP (.const B.rev))
    bit _ := rfl }
  disjointImages := by
    intro i j ne hi hj z
    apply disjoint_left.mpr
    intro y u v
    have i1 := (im_into (A i) B (h z i hi).run.toFiberEmbedding 1 _).mpr u
    have i2 := (im_into (A j) B (h z j hj).run.toFiberEmbedding 1 _).mpr v
    change _ ∈ range (h z i hi).run.toCylinderPlacement.f at i1
    change _ ∈ range (h z j hj).run.toCylinderPlacement.f at i2
    erw [(h z i hi).toCylinderPlacement] at i1
    erw [(h z j hj).toCylinderPlacement] at i2
    exact disjoint_left.mp ((n.op z).disjoint_ranges (show (⟨i, hi⟩ : n.used) ≠ ⟨j, hj⟩
      from fun e => ne (congrArg Subtype.val e))) i1 i2
  ok _ _ _ := rfl

variable [Finite I]

lemma sheet_operation (e : n.evaluate (fun _ => vacuumLabel ..) = vacuumLabel _ _ B.cylinder) :
    (sheet n h).inducedOperation .lifted = n :=
  vacuumOperation_ext rfl ((sheet n h).inducedOperation_vacuumLabel.trans e.symm)
    (fun z i _ hi => (h z i hi).toCylinderPlacement)

lemma operation_injective :
    Injective (fun s : DisjointFamily Q false A B => s.inducedOperation .lifted) := by
  intro s t e

  refine DisjointFamily.ext (fun i => Set.ext_iff.mp (congrArg Operation.used e) i) ?_
  intro i hs ht
  apply EmbeddingFamily.ext
  intro z
  apply FiberEmbedding.ext
  · rw [(s.atVar _ hs).bit, (t.atVar _ ht).bit,
      s.ok i hs rfl, t.ok i ht rfl]
  · have bridge {u v : Operation (PhasedColor Q ∘ A) (PhasedColor Q B)}
        (e : u = v) (hs : i ∈ u.used) (ht : i ∈ v.used) :
        u.placement z hs = v.placement z ht := by cases e; rfl
    have eq : into _ _ ((s.atVar i hs).embedding z) = into _ _ ((t.atVar i ht).embedding z) :=
      bridge e hs ht
    funext x
    apply B.chart.inj
    rw [← into_frame, ← into_frame, eq]

end Reflect

section Echo
open SeamCoefficients
variable {W} {Q : Topology.Prism} {x y : TermContext HandleColors} {c : HandleColors}
  (t : LiftedExpression (chamberRename W) Q x c)

lemma raw (z : Q) :
    ∃ v, t.realization.expressionAt z = Placement.expression v ∧ Raw W .lifted t.term v :=
  exists_raw _ (t.realizes.trans (t.realization.erase_at z).symm)

lemma actOnField_zero
    (v : Placement (W.collarInput .lifted ∘ code ∘ x.color) (W.collarInput .lifted (code c))) :
    v.expression.actOnField (fun _ => 0) = 0 := by
  let a : Fin 0 → BoundaryColor .lifted := Fin.elim0
  let f : ∀ i, Expression a (W.collarInput .lifted (code (x.color i))) :=
    fun _ => (Placement.vac a _ rfl).expression
  have hf : Expression.disjointUses f := by
    intro i j k
    exact Fin.elim0 k
  have e := Expression.sub_actOnField v.expression f hf (fun i => Fin.elim0 i)

  have U {c : HandleColors} :
      (Placement.vac a (W.collarInput .lifted (code c)) rfl).expression.actOnField
        (fun i => Fin.elim0 i) = 0 := by
    rw [Expression.expression_actOnField, Placement.vac_actOnField]
    exact CollaredRegion.baseline_zero ..
  rw [show v.expression.sub f hf = (Placement.vac a _ rfl).expression from
      v.expression_sub_vac (fun _ => rfl) _,
      U] at e
  simp_rw [f, U] at e
  exact e.symm

lemma operation_vacuum :
    t.realization.operation.evaluate (fun _ => vacuumLabel ..) =
      vacuumLabel _ _ (chamber O (code c)) := by
  apply Skein.SpatialAlgebra.ObjectFamily.ext
  intro z
  apply DecoratedTangle.ext
  obtain ⟨v, e, _⟩ := raw t z
  exact ((t.realization.realizesFamily z).act (fun _ => 0) _ (fun _ => rfl)).symm.trans
    (e.symm ▸ actOnField_zero v)

lemma exists_regular_windowMap (z : Q) (i : x.Pos) (hi : i ∈ t.realization.used) :
    ∃ g : WindowMap W (x.color i) c, t.realization.operation.placement z hi = g.ambient ∧
      SeamCoefficients.Regular g ∧
      ∀ (s : Windows (x.color i)) (r : Windows c),
        (i, 1) ∈ t.term.bandWord r → RespectsWindow g s r := by
  obtain ⟨v, e, k⟩ := raw t z
  have h : i ∈ v.used := by
    rw [← v.used_expression, ← e, t.realization.used_at]
    exact hi
  exact ⟨v.leg h, (t.realization.realizesFamily z).leg ⟨i, hi⟩ _ (e.symm ▸ v.has h), k i h⟩

def atlasOperation : DisjointFamily Q false (P.surface ∘ x.color) (P.surface c) :=
  sheet t.realization.operation (fun z i hi =>
    let ⟨_, e, k, _⟩ := exists_regular_windowMap t z i hi

    e.symm ▸ k.rotationEquivariant P)

lemma atlasOperation_operation : (atlasOperation P t).inducedOperation .lifted = t.realization.operation :=
  sheet_operation _ _ (operation_vacuum t)

lemma atlasOperation_used :
    (atlasOperation P t).support = SubstitutionSystem.used t.term :=
  t.used_eq

lemma atlasOperation_v (i : x.Pos) :
    atlasOperation P (LiftedExpression.var (d := chamberRename W) (P := Q) x i) =
      DisjointFamily.var (P.surface ∘ x.color) i := by
  apply operation_injective
  dsimp only
  rw [atlasOperation_operation, DisjointFamily.inducedOperation_var]
  exact ExpressionFamily.operation_var ..

lemma atlasOperation_bind (g : ∀ i, LiftedExpression (chamberRename W) Q y (x.color i)) (h k) :
    atlasOperation P (t.bind g h) = (atlasOperation P t).sub (fun i => atlasOperation P (g i))
      k := by
  apply operation_injective
  dsimp only
  rw [atlasOperation_operation, DisjointFamily.inducedOperation_sub, atlasOperation_operation]
  refine (ExpressionFamily.operation_sub t.realization (fun i => (g i).realization)
      (LiftedExpression.disjointUses_played h)).trans ?_
  congr 1
  exact funext fun i => (atlasOperation_operation P (g i)).symm

end Echo

def toAtlas :
    IndexedSubstitution.Map (PullbackColor (chamberRename W)) (AtlasLabels P.atlas.withDisk false)
      (𝟭 _) where
  send _ b := P.atlas.send b.c
  map pr := {
    term := atlasOperation P
    support := atlasOperation_used P
    variable_eq x i := atlasOperation_v P (W := W) (x := x.post PullbackColor.c) (Q := pr.unop) i
    substitution := atlasOperation_bind P }
  nat _ := rfl

abbrev atlasFunctor : SeamContexts W ⥤ P.atlasCategory :=
  (toAtlas W P).totalMap

lemma tight_atlasFunctor : PreservesSlots (atlasFunctor W P) :=
  (toAtlas W P).strictOnSlots.preservesSlots

lemma projection_square :
    (PullbackColor.realizeSubstitutionMap (chamberRename W)).totalMap ⋙ project .lifted =
    atlasFunctor W P ⋙ AtlasContexts.surfaceDiagram P.atlas.withDisk .lifted := by
  rw [project, atlasFunctor, AtlasContexts.surfaceDiagram, ← IndexedSubstitution.Map.totalMap_comp,
      ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ _ => rfl)
    (fun _ _ _ t => heq_of_eq (atlasOperation_operation P t).symm)

/-- Layout erasure (normalized). -/
abbrev forget : SeamContexts W ⥤ TermContext HandleColors :=
  PullbackColor.liftInterpretation (chamberRename W) ⋙ TermContext.normalization

lemma tight_forget : PreservesSlots (CollarCoefficients.forget W) :=
  (PullbackColor.tight_liftInterpretation (chamberRename W)).comp
    TermContext.normalization_preservesSlots

abbrev singletonSite (c : HandleColors) : SeamContexts W :=
  ⟨op Topology.Prism.unit, 1, fun _ => ⟨c⟩⟩

def RepresentedBy {c d : HandleColors} (f : singletonSite W c ⟶ singletonSite W d)
    (u : ctx⟦c⟧ ⟶ ctx⟦d⟧) (run : DirectEmbedding (P.surface c) (P.surface d)) : Prop :=
  (CollarCoefficients.forget W).map f = u ∧
  AtlasContexts.path ((atlasFunctor W P).map f) = 𝟙 _ ∧
  ∀ n : Fin 1, ∃ h : AtlasContexts.hits ((atlasFunctor W P).map f) n n,
    AtlasContexts.embeddingFamily ((atlasFunctor W P).map f) h = EmbeddingFamily.fix _ run

abbrev singletonContext (c : HandleColors) : TermContext HandleColors := ⟨1, fun _ => c⟩

abbrev UnaryOperation (c d : HandleColors) :=
  LiftedExpression (chamberRename W) Topology.Prism.unit (singletonContext c) d

variable {W} {c d : HandleColors}

def unaryInclusion (t : UnaryOperation W c d) : singletonSite W c ⟶ singletonSite W d :=
  ⟨𝟙 _, fun _ => t, fun _ _ _ _ _ => @Subsingleton.elim (Fin 1) _ _ _⟩

def unaryMap (t : UnaryOperation W c d) : singletonContext c ⟶ singletonContext d :=
  ⟨fun _ => t.term, fun _ _ _ _ _ => @Subsingleton.elim (Fin 1) _ _ _⟩

lemma unaryMap_surj : Surjective (unaryMap (W := W) (c := c) (d := d)) := by
  let a : Fin 1 := 0
  intro u
  let e := (chamberRename W).term (u.term a)
  refine ⟨⟨u.term a, ExpressionFamily.const Topology.Prism.unit e.chosenPlacement,
        (PlacementClass.erase_raw e).symm⟩, ?_⟩
  apply TermContext.hom_ext
  intro m
  obtain rfl : m = a := @Subsingleton.elim (Fin 1) _ _ _
  rfl

private lemma conj_leaf (a b a' b' : Fin 1 → HandleColors)
    (f : (⟨1, a⟩ : TermContext HandleColors) ⟶ ⟨1, b⟩)
    (l : a' = a) (r : b = b') (m) :
    let f' : (⟨1, a'⟩ : TermContext HandleColors) ⟶ ⟨1, b'⟩ :=
      eqToHom (by rw [l]) ≫ f ≫ eqToHom (by rw [r])
    (f'.term m).bandWord = (f.term m).bandWord := by
  subst a' b'
  simp

lemma exists_unaryInclusion (W : SlotAtlas O) (u : ctx⟦c⟧ ⟶ ctx⟦d⟧) :
    ∃ t : UnaryOperation W c d, (CollarCoefficients.forget W).map (unaryInclusion t) = u ∧
      ∀ m, t.term.bandWord = (u.term m).bandWord := by
  obtain ⟨t, h⟩ := unaryMap_surj (W := W)
    (c := c) (d := d)
    (eqToHom (singletonContext c).normalize_eq.symm ≫ u ≫ eqToHom (singletonContext d).normalize_eq)
  refine ⟨t, ?_, fun m => ?_⟩
  · change TermContext.normalization.map (unaryMap t) = _
    simp [h, TermContext.fromNormalized_eq, TermContext.toNormalized_eq]

  · change ((unaryMap t).term m).bandWord = _
    rw [h]
    exact conj_leaf _ _ (singletonContext c).color (singletonContext d).color u
      (TermContext.etaFin_eq ..).symm (TermContext.etaFin_eq _ (singletonContext d).color) m

lemma representedBy_unaryInclusion (t : UnaryOperation W c d)
    (n : Fin 1) (h : n ∈ (atlasOperation P t).support)
    (run : DirectEmbedding (P.surface c) (P.surface d))
    (hr : (atlasOperation P t).atVar n h = EmbeddingFamily.fix Topology.Prism.unit run) :
    RepresentedBy W P (unaryInclusion t) ((CollarCoefficients.forget W).map (unaryInclusion t))
      run := by
  refine ⟨rfl, rfl, fun m => ?_⟩
  obtain rfl : m = n := Subsingleton.elim ..
  exact ⟨h, hr⟩

lemma atlasOperation_run
    (t : UnaryOperation W c d)
    (n : Fin 1) (h : n ∈ t.realization.used) :
    ∃ run : DirectEmbedding (P.surface c) (P.surface d),
      (atlasOperation P t).atVar n h = EmbeddingFamily.fix Topology.Prism.unit run ∧
      run.toCylinderPlacement = t.realization.operation.placement Topology.Prism.unit.point h := by
  let b := (atlasOperation P t).atVar n h
  refine ⟨b.directEmbedding ((atlasOperation P t).ok n h rfl) Topology.Prism.unit.point, ?_, ?_⟩
  · apply EmbeddingFamily.ext
    intro z
    rw [Topology.Prism.unit_eq z Topology.Prism.unit.point]
    rfl
  · have bridge {a b : Skein.SpatialAlgebra.Operation ((singletonContext c).post
          (fun k => PhasedColor Topology.Prism.unit (P.surface k))).color (PhasedColor Topology.Prism.unit (P.surface d))}
          (e : a = b) (h : n ∈ a.used) (h' : n ∈ b.used) :
          a.placement Topology.Prism.unit.point h = b.placement Topology.Prism.unit.point h' := by cases e; rfl
    exact bridge (atlasOperation_operation P t) h h

open Incidence in

theorem exists_seam_leg_embedding
    (W : SlotAtlas O) (P : SeamCoefficients O) (i : Incidence.Seam) (hi : i ∈ ChosenSeams)
      (l : BigradedTrace.IncidentSlots i) :
    ∃ (f : singletonSite W .band ⟶ singletonSite W (.vertex i hi))
      (run : DirectEmbedding torus (P.surface (.vertex i hi))),
      RepresentedBy W P f (legOp false ChosenSeams i hi l) run ∧
      annularLoopBasis.Along (P.rotationAction (.vertex i hi)) run (P.legs i hi l) := by
  obtain ⟨t, e, tleaf⟩ := exists_unaryInclusion W (legOp false ChosenSeams i hi l)
  let n : Fin 1 := 0
  have m : (n, 1) ∈ t.term.bandWord l.val := by
    rw [tleaf n]
    change _ ∈ if l.val = l.val then _ else _
    rw [ite_eq_left rfl]
    exact List.mem_singleton.mpr rfl
  have h : n ∈ t.realization.used := by
    rw [t.used_eq]
    exact t.term.used_bandWord m
  obtain ⟨run, hr, u⟩ := atlasOperation_run P t n h
  refine ⟨unaryInclusion t, run, ?_, ?_⟩
  · rw [← e]
    exact representedBy_unaryInclusion P t n h run hr
  · obtain ⟨g, eqg, _, k⟩ := exists_regular_windowMap t Topology.Prism.unit.point n h
    exact SeamCoefficients.along_slot P l (k SeamCoefficients.center l m) run (u.trans eqg)

end Charge.CollarCoefficients

end

end OAI.Geometry.ExoticSphere
