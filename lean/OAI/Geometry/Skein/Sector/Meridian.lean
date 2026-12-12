import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OAI.Geometry.Skein.Sector.Region

/-!
Identify slab fillings with relative fillings and use angular coordinates to describe cuts in a
framed tube.
-/

/-!
## Identify the cylinder presentation on slabs

Build linear maps in both directions. They can be used with reach/height invariance on
`Ambient`. In particular no assumption that the ambient action factors through local graphs
without bounding heights.
-/

namespace OAI.Geometry.Skein.Sector

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient} {a b c : Boundary S}
namespace Region

structure Slab (S : Ambient) where
  low : Boundary S
  hi : Boundary S
  positive : low.time < hi.time
  left : PhasedBoundary low
  right : PhasedBoundary hi

namespace Slab
variable (A : Slab S)

open Classical in
def piece : Region S where
  carrier := S.slab A.low.time A.hi.time
  freeRegion := S.gap A.low.time A.hi.time
  closed := S.slab_closed
  freeRegion_open := S.gap_open
  freeRegion_subset := S.gap_subset_slab
  boundaryFrame x := if S.height x = A.low.time then A.low.frame else A.hi.frame
  boundaryPhase x := if S.height x = A.low.time then A.left.toCollar else A.right.toCollar

lemma edge (x : S.X) : x ∈ A.piece.edge ↔ S.height x = A.low.time ∨ S.height x = A.hi.time := by
  change ((_ ≤ _ ∧ _ ≤ _) ∧ ¬ (_ < _ ∧ _ < _)) ↔ _; have h := A.positive; grind

lemma edge_lo {x} (h : S.height x = A.low.time) :
    A.piece.boundaryFrame x = A.low.frame ∧ A.piece.boundaryPhase x = A.left.toCollar := by
  classical simp [piece, h]

lemma edge_hi {x} (h : S.height x = A.hi.time) :
    A.piece.boundaryFrame x = A.hi.frame ∧ A.piece.boundaryPhase x = A.right.toCollar := by
  classical
  have := A.positive.ne
  simp [piece, h, this.symm]

def filling (x : RelativeFilling A.low A.hi) : A.piece.Filling where
  slots := x.slots
  sheet := x.sheet
  apart := x.valid.apart
  bodies := x.valid.bodies_subset
  matchSlots := x.valid.matchSlots
  bound := x.valid.bounded
  collar p e := ((A.edge p).mp e).elim
    (fun p => ((A.edge_lo p).1 ▸ x.valid.floor _ p)) (fun p => ((A.edge_hi p).1 ▸ x.valid.ceiling _ p))

def phasedFilling (x : SeparatingCut.PhasedFilling A.left A.right) : A.piece.PhasedFilling where
  underlying := A.filling x.rep
  phaseFn := x.u
  phase := x.phase
  boundary_eq p e := ((A.edge p).mp e).elim
    (fun p => ((A.edge_lo p).2 ▸ x.low _ p)) (fun p => ((A.edge_hi p).2 ▸ x.high _ p))

def representative (x : A.piece.Filling) : RelativeFilling A.low A.hi :=
  ⟨x.slots, x.sheet, {
    lt := A.positive
    apart := x.apart
    fits := fun _ s => x.slots_in s
    matchSlots := x.matchSlots
    bounded := x.bound
    floor := fun y e => (A.edge_lo e).1 ▸ x.collar y ((A.edge y).2 (Or.inl e))
    ceiling := fun y e => (A.edge_hi e).1 ▸ x.collar y ((A.edge y).2 (Or.inr e)) }⟩

def phasedRepresentative (x : A.piece.PhasedFilling) :
    SeparatingCut.PhasedFilling A.left A.right where
  rep := A.representative x.underlying
  u := x.phaseFn
  phase := x.phase
  low y h := (A.edge_lo h).2 ▸ x.boundary_eq y ((A.edge y).2 (Or.inl h))
  high y h := (A.edge_hi h).2 ▸ x.boundary_eq y ((A.edge y).2 (Or.inr h))

private def phaseChange {x y : A.piece.PhasedFilling} (p : x.PhaseChange y) :
    SeparatingCut.PhasedFilling.PhaseChange (A.phasedRepresentative x) (A.phasedRepresentative y) :=
  ⟨congrArg A.representative p.same, p.θ, p.regular,
    (fun x e => p.zeroNearBoundary x ((A.edge x).2 (Or.inl e))),
    (fun x e => p.zeroNearBoundary x ((A.edge x).2 (Or.inr e))), p.eq⟩

theorem respects_phasedRepresentative :
    Region.PhasedFilling.Respects (fun x => (A.phasedRepresentative x).cls) := by
  constructor
  · intro r s x y z p t w; exact PhasedFilling.cls_linear (F := A.phasedRepresentative x) (G := A.phasedRepresentative y) (K := A.phasedRepresentative z)
      ⟨p.prefixSlots, p.suffixSlots, p.port, p.link, p.deg, p.x, p.y, p.combined_slots, p.left_slots, p.right_slots, p.left_frame, p.right_frame⟩ t w
  · intro x y p t; exact PhasedFilling.cls_swap (F := A.phasedRepresentative x) (G := A.phasedRepresentative y)
      ⟨p.prefixSlots, p.suffixSlots, p.firstSlot, p.secondSlot, p.slots_eq, p.slots_swapped, p.frame_eq⟩ t
  · intro x y p t; exact PhasedFilling.cls_reparam (F := A.phasedRepresentative x) (G := A.phasedRepresentative y) ⟨p.slots, p.frame⟩ t
  · intro x y p t; exact PhasedFilling.cls_plug (F := A.phasedRepresentative x) (G := A.phasedRepresentative y) ⟨p.prefixSlots, p.suffixSlots, p.substitution, p.parent_slots, p.child_slots, p.away, p.body⟩ t
  · intro x m h; exact PhasedFilling.cls_move (A.phasedRepresentative x) m h
  · intro x y p; exact PhasedFilling.cls_phaseChange (A.phaseChange p)

def enter : A.piece.PhasedModule →ₗ[ℂ] SeparatingCut.PhasedModule A.left A.right :=
  Region.PhasedModule.lift A.respects_phasedRepresentative

@[simp] lemma enter_cls (x : A.piece.PhasedFilling) :
    A.enter x.cls = (A.phasedRepresentative x).cls :=
  Region.PhasedModule.lift_cls ..

end Slab

end Region

end

end OAI.Geometry.Skein.Sector

/-! Use the product framing and literal collar in X. -/

namespace OAI.Geometry.Skein.Sector

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
open Retiming
variable {S : Ambient} {P Q : Region S}

namespace Region

/-- Empty background piece (may be so only in germs). -/
structure TrivialBoundary (P : Region S) : Prop where
  frame x : x ∈ P.edge → P.boundaryFrame x =ᶠ[𝓝 x] 0
  color x : x ∈ P.edge → P.boundaryPhase x =ᶠ[𝓝 x] 1

namespace TrivialBoundary
variable (h : P.TrivialBoundary)

lemma idle {V U : Set S.X} {h p v} : (withEmptyBoundary V U h p v).TrivialBoundary :=
  ⟨fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl⟩

def empty : P.PhasedFilling where
  underlying := ⟨[], emptySheet S, List.Pairwise.nil, by simp, by simp, by simp [emptySheet, FramedSubmanifold.empty], fun x p => (h.frame x p).symm⟩
  phaseFn := 1
  phase := fun _ _ => .bare id continuousWithinAt_const
  boundary_eq := fun x p => (h.color x p).symm

end TrivialBoundary

variable (P Q) in
def complement : Region S :=
  Region.withEmptyBoundary (P.carrier \ Q.freeRegion) (P.freeRegion \ Q.carrier)
  (P.closed.sdiff Q.freeRegion_open) (P.freeRegion_open.sdiff Q.closed)
    (sdiff_subset_sdiff P.freeRegion_subset Q.freeRegion_subset)

/-- Any interior support with vacuum around it. -/
theorem gluing_with_complement (e : P.TrivialBoundary) (u : Q.TrivialBoundary)
    (k : P.carrier ⊆ Q.freeRegion) :
    P.Gluing (Q.complement P) Q := by
  classical
  let A := Q.complement P
  have h : A.carrier = Q.carrier \ P.freeRegion := rfl
  have v : A.freeRegion = Q.freeRegion \ P.carrier := rfl
  have t : P.carrier ⊆ Q.carrier := k.trans Q.freeRegion_subset
  have a : P.carrier ∩ A.carrier ⊆ A.edge := fun _ u => ⟨u.2, fun p => p.2 u.1⟩
  have b : P.carrier ∩ A.carrier ⊆ P.edge := fun _ u => ⟨u.1, u.2.2⟩
  refine {
    cover := ?_
    left_free_subset := P.freeRegion_subset.trans k
    right_free_subset := fun _ g => g.1
    overlap_left := b
    overlap_right := a
    overlap_frame := fun x h => e.frame x (b h)
    overlap_phase := fun x h => e.color x (b h)
    boundary_frame := fun x => ⟨fun p => (p.1.2 (k p.2)).elim, fun h => u.frame x h.1⟩
    boundary_phase := fun x => ⟨fun p => (p.1.2 (k p.2)).elim, fun h => u.color x h.1⟩ }
  change _ = P.carrier ∪ (Q.carrier \ P.freeRegion)
  exact Subset.antisymm (fun x h => if p : x ∈ P.freeRegion then Or.inl
      (P.freeRegion_subset p) else Or.inr ⟨h, p⟩) (union_subset t sdiff_subset)

abbrev includeFilling (e : P.TrivialBoundary) (u : Q.TrivialBoundary)
    (k : P.carrier ⊆ Q.freeRegion) :
    P.PhasedModule →ₗ[ℂ] Q.PhasedModule :=
  (gluing_with_complement e u k).sew.flip (Region.PhasedFilling.cls
      (TrivialBoundary.empty (P := Q.complement P) .idle))

lemma includeFilling_cls (e : P.TrivialBoundary) (u : Q.TrivialBoundary)
    (k : P.carrier ⊆ Q.freeRegion) (F : P.PhasedFilling) (G : Q.PhasedFilling)
    (a : G.underlying.slots = F.underlying.slots)
    (p : EqOn F.frame G.frame P.carrier) (q : EqOn F.phaseFn G.phaseFn P.carrier)
    (f : EqOn (0 : S.X → AmbientSpace →L[ℝ] Euclidean 2) G.frame (Q.complement P).carrier)
      (j : EqOn (1 : S.X → Circle) G.phaseFn (Q.complement P).carrier) :
    includeFilling e u k F.cls = G.cls := by
  let H : Gluing .. := gluing_with_complement e u k
  let I := Region.PhasedFilling.cls (TrivialBoundary.empty (P := Q.complement P) .idle)
  change H.sew F.cls I = G.cls
  unfold I; rw [Gluing.sew_cls]
  refine (Region.PhasedFilling.respects _).reparametrization (F := H.gluePhasedFilling _ _) (.of_agree (by change F.underlying.slots ++ [] = G.underlying.slots; rw [List.append_nil, a]) (fun x t => ?_)) (fun x t => ?_)
  · rcases H.cover ▸ t with d|d
    · exact ((H.glueFilling_left _ _ x d).self_of_nhds).trans (p d)
    exact ((H.glueFilling_right _ _ x d).self_of_nhds).trans (f d)
  rcases (H.cover ▸ t.1 : x∈ _∪_) with d|d
  · exact ((H.gluePhasedFilling_left _ _ x d).self_of_nhds).trans (q d)
  exact ((H.gluePhasedFilling_right _ _ x d).self_of_nhds).trans (j d)

@[simp] lemma includeFilling_vacuum (e : P.TrivialBoundary) (u : Q.TrivialBoundary)
    (k : P.carrier ⊆ Q.freeRegion) :
    includeFilling e u k e.empty.cls = u.empty.cls :=
  includeFilling_cls e u k _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

end Region
namespace Meridian
open Region Retiming Retiming.Fixed

def ambientSlab (S : Ambient) (J : Band) : Slab S :=
  ⟨(J.early S).face, (J.late S).face, J.lt, J.α S, J.β S⟩

lemma trivialBoundary_ambientSlab (S : Ambient) (J : Band) :
    (ambientSlab S J).piece.TrivialBoundary := by
  let Q := ambientSlab S J
  constructor
  · intro x h; rcases (Q.edge _).mp h with t|t
    · change Q.piece.boundaryFrame x =ᶠ[𝓝 x] _; rw [(Q.edge_lo t).1]; exact EventuallyEq.rfl
    change Q.piece.boundaryFrame x =ᶠ[𝓝 x] _; rw [(Q.edge_hi t).1]; exact EventuallyEq.rfl
  intro x h; rcases (Q.edge _).mp h with t|t
  · change Q.piece.boundaryPhase x =ᶠ[𝓝 x] _; rw [(Q.edge_lo t).2]; exact EventuallyEq.rfl
  change Q.piece.boundaryPhase x =ᶠ[𝓝 x] _; rw [(Q.edge_hi t).2]; exact EventuallyEq.rfl

def closedProduct (R : ℝ) : Set TorusTube := univ ×ˢ Metric.closedBall (0 : Euclidean 2) R

def openProduct (R : ℝ) : Set TorusTube := univ ×ˢ Metric.ball (0 : Euclidean 2) R

lemma mem_openProduct {x : TorusTube} {r R} (w : r < R) (h : x ∈ closedProduct r) :
    x ∈ openProduct R :=
  ⟨trivial, lt_of_le_of_lt h.2 w⟩

lemma openProduct_subset (r : ℝ) : openProduct r ⊆ closedProduct r :=
  fun _ h => ⟨trivial, Metric.ball_subset_closedBall h.2⟩

variable (T : FramedTube S.X)

def closedRegion (R : ℝ) := T.chart '' closedProduct R

def openRegion (R : ℝ) := T.chart '' openProduct R

variable (R : ℝ) (h : R < 1)

include h in
lemma closedProduct_subset_source : closedProduct R ⊆ T.chart.source :=
  fun _ h' => T.source_contains (mem_openProduct h h')

include h in
lemma mem_chart_target (x : S.X) (u : x ∈ closedRegion T R) : x ∈ T.chart.target := by
  obtain ⟨x, d, rfl⟩ := u; exact T.chart.mem_target (closedProduct_subset_source T R h d)

lemma openRegion_subset : openRegion T R ⊆ closedRegion T R := image_mono (openProduct_subset R)
include h
lemma openRegion_open : IsOpen (openRegion T R) :=
  T.chart.isOpen_image (isOpen_univ.prod Metric.isOpen_ball) ((openProduct_subset R).trans
      (closedProduct_subset_source T R h))

lemma compact_closedRegion : IsCompact (closedRegion T R) :=
  (isCompact_univ.prod (isCompact_closedBall ..)).image_of_continuousOn
    ((continuousOn T.chart).mono (closedProduct_subset_source T R h))

def tubeRegion : Region S :=
  withEmptyBoundary (closedRegion T R) (openRegion T R) (compact_closedRegion T R h).isClosed
    (openRegion_open T R h) (openRegion_subset T R)

variable {T R} (J : Band) {h} (i : closedRegion T R ⊆ S.gap J.lo J.hi)

abbrev insertIntoSlab :
    (tubeRegion T R h).PhasedModule →ₗ[ℂ] SeparatingCut.PhasedModule (J.α S) (J.β S) :=
  (ambientSlab S J).enter ∘ₗ includeFilling TrivialBoundary.idle (trivialBoundary_ambientSlab _ _) i

end Meridian

end

end OAI.Geometry.Skein.Sector

/-! ## Spatial coordinates of the meridian cut -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
open scoped Real
variable {S : Ambient}

namespace Arc

def angleDomain (u : ℝ) : Set ℝ := Ioo (u-Real.pi) (u+Real.pi)

def argNear (u : ℝ) (z : Circle) : ℝ := u+Complex.arg ((z/(Circle.exp u) : Circle) : ℂ)

lemma argNear_exp (u : ℝ) (s : ℝ) (h : s ∈ angleDomain u) : argNear u (Circle.exp s) = s := by
  unfold argNear
  rw [← Circle.exp_sub, Circle.arg_exp]; linarith; linarith [h.1]; linarith [h.2]

lemma isOpenMap_exp : IsOpenMap Circle.exp := isLocalHomeomorph_circleExp.isOpenMap

def chart (u : ℝ) : Manifold.SmoothPartialEquiv ℝ (Euclidean 1) ℝ Circle := {
  toFun := Circle.exp
  invFun := argNear u
  source := angleDomain u
  target := Circle.exp '' angleDomain u
  map_source' _ h := mem_image_of_mem _ h
  map_target' _ := by rintro ⟨x,h,rfl⟩; rwa [argNear_exp u x h]
  left_inv' x h := argNear_exp u x h
  right_inv' := fun y h => by rcases h with ⟨x,h,rfl⟩; rw [argNear_exp u x h];
  open_source := isOpen_Ioo
  open_target := isOpenMap_exp _ isOpen_Ioo
  contMDiffOn_toFun := contMDiff_circleExp.contMDiffOn
  contMDiffOn_invFun := by
    rintro z ⟨x, h, rfl⟩
    let q := Circle.exp u
    have := finrank_real_complex_fact'
    let t : Circle → Circle := (· / q)
    have i : ContMDiff (𝓡 1) (𝓡 1) ∞ t := contMDiff_id.div contMDiff_const
    have s : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun x : Circle => (t x : ℂ)) :=
      contMDiff_coe_sphere.comp i
    let y := Circle.exp x
    suffices g : (t y : ℂ) ∈ Complex.slitPlane by
      have r : ContDiffAt ℝ ∞ Complex.log (t y : ℂ) :=
        Complex.contDiffAt_log g |>.restrict_scalars ℝ
      let d : Circle → ℂ := fun x => t x
      have l : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.log (d y) := contMDiffAt_iff_contDiffAt.mpr r
      have p := l.comp (f := d) y (s y)
      let k : Circle → ℝ := Complex.imCLM ∘ (Complex.log ∘ d)
      have j : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => u + k z) y := contMDiffAt_const.add
        (Complex.imCLM.contMDiff.contMDiffAt.comp y p)
      unfold argNear; simp_rw [← Complex.log_im]; exact j.contMDiffWithinAt
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, Circle.coe_ne_zero _⟩
    intro e
    have r := argNear_exp u x h; change u + _ = x at r
    change ((t y : ℂ)).arg = Real.pi at e
    exact h.2.ne (r.symm.trans (congrArg (u+·) e)) }

end Arc

structure Arc where
  lo : ℝ
  hi : ℝ
  pos : lo < hi
  short : hi-lo < 2*Real.pi

abbrev OpenSolidTorus := Circle × Euclidean 2

abbrev SolidTorusModel := Euclidean 1 × Euclidean 2

abbrev torusProduct := Circle × OpenSolidTorus

abbrev torusProductModel := Euclidean 1 × SolidTorusModel

scoped instance : ChartedSpace SolidTorusModel OpenSolidTorus := prodChartedSpace _ Circle _ _
scoped instance : IsManifold 𝓘(ℝ,SolidTorusModel) ∞ OpenSolidTorus := by
  rw [modelWithCornersSelf_prod]; exact (inferInstanceAs (IsManifold ((𝓡 1).prod 𝓘(ℝ, Euclidean 2)) ∞ (Circle × Euclidean 2)))
scoped instance : ChartedSpace torusProductModel torusProduct := prodChartedSpace _ Circle SolidTorusModel OpenSolidTorus
scoped instance : IsManifold 𝓘(ℝ,torusProductModel) ∞ torusProduct := by
  rw [modelWithCornersSelf_prod]; exact inferInstanceAs (IsManifold ((𝓡 1).prod 𝓘(ℝ, SolidTorusModel)) ∞ (Circle × OpenSolidTorus))

private def reassociate : torusProduct ≃ₘ⟮𝓘(ℝ, torusProductModel), 𝓘(ℝ, TubeModel)⟯ TorusTube where
  toEquiv := (Equiv.prodAssoc Circle Circle (Euclidean 2)).symm
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, modelWithCornersSelf_prod,
        modelWithCornersSelf_prod]
    exact (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, modelWithCornersSelf_prod,
        modelWithCornersSelf_prod]
    exact (contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_snd.comp contMDiff_fst).prodMk
        contMDiff_snd)

def tubeAssoc : Manifold.SmoothPartialEquiv torusProductModel TubeModel torusProduct TorusTube :=
  reassociate.toPartialDiffeomorph

set_option backward.isDefEq.respectTransparency false in
lemma tubeAssoc_tangent (x : torusProduct) (v : torusProductModel) :
    tubeAssoc.tangent x v = ((v.1, v.2.1), v.2.2) := by

  have m : ((x : torusProduct) → ((Circle × Circle) × (Euclidean 2))) := tubeAssoc.toFun
  let fst : torusProduct → Torus := fun x => (x.1, x.2.1)
  let snd : torusProduct → Euclidean 2 := fun x => x.2.2
  have h : tubeAssoc.tangent x = _ := rfl
  suffices e :
      mfderiv ((𝓡 1).prod ((𝓡 1).prod (𝓡 2))) (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (fun p : Circle × Circle × Euclidean 2 => (fst p, snd p)) x =
       (ContinuousLinearEquiv.prodAssoc ℝ (Euclidean 1) (Euclidean 1) (Euclidean 2)).symm.toContinuousLinearMap by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
        ← modelWithCornersSelf_prod] at e
    exact DFunLike.congr_fun e v
  let t := ((𝓡 1).prod ((𝓡 1).prod (𝓡 2)))
  have k : MDifferentiableAt t ((𝓡 1).prod (𝓡 2)) Prod.snd x := mdifferentiableAt_snd
  have h : MDifferentiableAt t ((𝓡 1).prod (𝓡 1)) fst x :=
    mdifferentiableAt_fst.prodMk (mdifferentiableAt_fst.comp _ k)
  have r : MDifferentiableAt t (𝓡 2) (Prod.snd (α := Circle) ∘ Prod.snd) x :=
    mdifferentiableAt_snd.comp _ k
  rw (transparency := .default) [mfderiv_prodMk h r, mfderiv_comp x mdifferentiableAt_snd k,
    mfderiv_prodMk mdifferentiableAt_fst (mdifferentiableAt_fst.comp _ k), mfderiv_comp x mdifferentiableAt_fst k, mfderiv_snd, mfderiv_fst, mfderiv_fst, mfderiv_snd]; rfl

namespace Arc
variable (a : Arc)

def mid := (a.hi+a.lo)/2

lemma extent_subset_angleDomain : Icc a.lo a.hi ⊆ angleDomain a.mid := by
  intro x h; have e := a.short; have q := a.pos
  refine ⟨?_, ?_⟩ <;> unfold mid <;> linarith [h.1, h.2]
scoped instance : ChartedSpace (ℝ × SolidTorusModel) (ℝ × OpenSolidTorus) := prodChartedSpace ℝ ℝ SolidTorusModel OpenSolidTorus
variable (T : FramedTube S.X)

def standard : Manifold.SmoothPartialEquiv torusProductModel AmbientSpace torusProduct S.X :=
  tubeAssoc.trans T.chart

open _root_.OAI.Geometry.Skein.ProductCharts (prod tangent_prod)

def path :
    Manifold.SmoothPartialEquiv (ℝ × SolidTorusModel) AmbientSpace (ℝ × OpenSolidTorus) S.X :=
  (prod (chart a.mid) (refl SolidTorusModel OpenSolidTorus)).trans (standard T)

lemma standard_source {x : torusProduct} : x ∈ (standard T).source ↔ tubeAssoc x ∈ T.chart.source :=
  and_iff_right trivial

end Arc

end

end OAI.Geometry.Skein.Sector.Meridian

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
open scoped Arc
open Arc (standard)
variable {S : Ambient} {T : FramedTube S.X}

def closedTube (R : ℝ) : Set OpenSolidTorus := Prod.snd ⁻¹' Metric.closedBall (0 : Euclidean 2) R

def openTube (R : ℝ) : Set OpenSolidTorus := Prod.snd ⁻¹' Metric.ball (0 : Euclidean 2) R

lemma openTube_subset_closedTube (R : ℝ) : openTube R ⊆ closedTube R :=
  preimage_mono Metric.ball_subset_closedBall

lemma compact_closedTube (R : ℝ) : IsCompact (closedTube R) := by
  rw [show closedTube R = univ ×ˢ Metric.closedBall (0 : Euclidean 2) R from Set.ext fun x => (and_iff_right (mem_univ _)).symm]; exact isCompact_univ.prod (isCompact_closedBall ..)

lemma isOpen_openTube (R : ℝ) : IsOpen (openTube R) := Metric.isOpen_ball.preimage continuous_snd

variable (T)

lemma closedRegion_eq_image (R : ℝ) : closedRegion T R = standard T '' (univ ×ˢ closedTube R) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨t, s⟩, k⟩, ⟨_, h⟩, rfl⟩; exact ⟨(t, s, k), ⟨trivial, h⟩, rfl⟩
  rintro ⟨⟨t, s, k⟩, ⟨_, h⟩, rfl⟩; exact ⟨((t, s), k), ⟨trivial, h⟩, rfl⟩

lemma openRegion_eq_image (R : ℝ) : openRegion T R = standard T '' (univ ×ˢ openTube R) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨t, s⟩, k⟩, ⟨_, h⟩, rfl⟩; exact ⟨(t, s, k), ⟨trivial, h⟩, rfl⟩
  rintro ⟨⟨t, s, k⟩, ⟨_, h⟩, rfl⟩; exact ⟨((t, s), k), ⟨trivial, h⟩, rfl⟩

lemma product_subset_source {R : ℝ} (h : R < 1) : univ ×ˢ closedTube R ⊆ (standard T).source :=
  fun _ u => (Arc.standard_source T).mpr (closedProduct_subset_source T R h ⟨trivial, u.2⟩)

lemma closedRegion_subset_target {R} (h : R < 1) : closedRegion T R ⊆ (standard T).target := by
  rw [closedRegion_eq_image]; rintro x ⟨y, p, rfl⟩; exact (standard T).mem_target (product_subset_source _ h p)

lemma mem_closedRegion_iff {R} (h : R < 1) {p} (q : p ∈ (standard T).source) :
    standard T p ∈ closedRegion T R ↔ p.2 ∈ closedTube R := by
  rw [closedRegion_eq_image, (standard T).injOn_source.mem_image_iff (product_subset_source _ h) q]; exact and_iff_right trivial

lemma mem_openRegion_iff {R} (h : R < 1) {p} (q : p ∈ (standard T).source) :
    standard T p ∈ openRegion T R ↔ p.2 ∈ openTube R := by
  rw [openRegion_eq_image, (standard T).injOn_source.mem_image_iff
      ((Set.prod_mono Subset.rfl (openTube_subset_closedTube R)).trans (product_subset_source _ h))
      q]
  exact and_iff_right trivial

variable {T}
namespace Shape

private def reassociate : (Euclidean 1 × SliceModel 1) ≃L[ℝ] SliceModel 2 :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Euclidean 1) (Euclidean 1) (Euclidean 2)).symm.trans
  ((ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean]) : (Euclidean 1 × Euclidean 1) ≃L[ℝ]
        Euclidean 2).prodCongr (ContinuousLinearEquiv.refl ℝ _))

open Manifold.SupportedIsotopy (fullProduct)

private def productChart (a : Manifold.SmoothChart (Euclidean 1) Circle)
    (b : Manifold.SmoothChart SolidTorusModel OpenSolidTorus) :
    Manifold.SmoothPartialEquiv torusProductModel (SliceModel 2) torusProduct (SliceModel 2) :=
      (fullProduct a b).trans (ofLinearEquiv Shape.reassociate)

private def sndMap : torusProductModel →L[ℝ] SolidTorusModel :=
  ContinuousLinearMap.snd ℝ (Euclidean 1) _

lemma snd_smooth :
    ContMDiff 𝓘(ℝ, torusProductModel) 𝓘(ℝ, SolidTorusModel) ∞ (Prod.snd : torusProduct →
        OpenSolidTorus) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

private lemma snd_deriv (x : torusProduct) :
    mfderiv 𝓘(ℝ, torusProductModel) 𝓘(ℝ, SolidTorusModel) (Prod.snd : torusProduct →
        OpenSolidTorus) x = sndMap := by
  have h := mfderiv_snd (I := 𝓘(ℝ, Euclidean 1)) (I' := 𝓘(ℝ, SolidTorusModel)) (x := x)
  rw [← modelWithCornersSelf_prod] at h; exact h
-- Compute projection part of derivative only.
private lemma normal (a : Manifold.SmoothChart (Euclidean 1) Circle)
    (b : Manifold.SmoothChart SolidTorusModel OpenSolidTorus) {x : torusProduct}
    (hx : x ∈ (productChart a b).source) : ((Skein.normalProjection 2).comp
        ((productChart a b).tangent x)) = ((Skein.normalProjection 1).comp (b.tangent x.2)).comp
      sndMap := by
  let f := productChart a b
  have Hb : MDifferentiableAt 𝓘(ℝ, SolidTorusModel) 𝓘(ℝ, SliceModel 1) b x.2 :=
    b.mdifferentiableAt (by simp) hx.1.2
  have H :
      mfderiv 𝓘(ℝ, torusProductModel) (𝓡 2) ((Skein.normalProjection 2 : SliceModel 2 →
            Euclidean 2) ∘ (f : torusProduct → SliceModel 2)) x =
           mfderiv 𝓘(ℝ, torusProductModel) (𝓡 2) ((Skein.normalProjection 1 : SliceModel 1 → Euclidean 2) ∘ ((b : OpenSolidTorus → SliceModel 1) ∘ Prod.snd)) x := rfl
  rw [mfderiv_comp _ ((Skein.normalProjection 2).contMDiff.mdifferentiable (n:=∞) (by simp) _)
      (f.mdifferentiableAt (by simp) hx), mfderiv_comp _ ((Skein.normalProjection 1).contMDiff.mdifferentiable
        (n:=∞) (by simp) _)
    (Hb.comp _ (Shape.snd_smooth.mdifferentiable (by simp) x)), mfderiv_comp x Hb (Shape.snd_smooth.mdifferentiable (by simp) x),snd_deriv,mfderiv_eq_fderiv,(Skein.normalProjection 2).hasFDerivAt.fderiv,mfderiv_eq_fderiv,(Skein.normalProjection 1).hasFDerivAt.fderiv] at H; exact H

def productLink (w : FramedSubmanifold SolidTorusModel OpenSolidTorus 1) :
    FramedSubmanifold torusProductModel torusProduct 2 where
  support := Prod.snd ⁻¹' w.support
  frame x := (w.frame x.2).comp sndMap
  frame_zero_off_support x h := by rw [w.frame_zero_off_support x.2 h,ContinuousLinearMap.zero_comp]
  exists_flattening_chart x h := by
    obtain ⟨c, hc, j⟩ := w.exists_flattening_chart x.2 h
    let Q := ofChartAt (Euclidean 1) Circle x.1
    exact ⟨productChart Q c, ⟨⟨mem_ofChartAt_source .., hc⟩, by trivial⟩, fun y hy =>
      ⟨(j _ hy.1.2).1,fun t => by rw [normal Q c hy,(j _ hy.1.2).2 t]⟩⟩

lemma roll_frame (w : FramedSubmanifold SolidTorusModel OpenSolidTorus 1) (p : torusProduct)
    (v : torusProductModel) :
    (productLink w).frame p v = w.frame p.2 v.2 := rfl

end Shape

structure PhasedBoundaryLink (R : ℝ) where
  link : FramedSubmanifold SolidTorusModel OpenSolidTorus 1
  phaseFn : OpenSolidTorus → Circle
  support_subset : link.support ⊆ openTube R
  closed : IsClosed link.support
  phase : PhaseOn link univ phaseFn
  phase_off_support x : x ∉ openTube R → phaseFn =ᶠ[𝓝 x] 1

namespace PhasedBoundaryLink
variable {R : ℝ} (E : PhasedBoundaryLink R) (T : FramedTube S.X)

lemma compact : IsCompact E.link.support :=
  (compact_closedTube _).of_isClosed_subset E.closed (E.support_subset.trans
      (openTube_subset_closedTube R))

def torusSheet := (Shape.productLink E.link).pushforward (standard T)

def torusPhase (x : S.X) := E.phaseFn ((standard T).symm x).2

lemma read_frame {v : torusProduct} (h : v ∈ (standard T).source) (p : torusProductModel) :
    (E.torusSheet T).frame (standard T v) ((standard T).tangent v p) = E.link.frame v.2 p.2 :=
    ((Shape.productLink E.link).pushforward_frame_apply _ h p).trans (Shape.roll_frame ..)

lemma read_angle (U : Arc) {v : ℝ × OpenSolidTorus} (h : v ∈ (U.path T).source)
    (p : ℝ × SolidTorusModel) :
    (E.torusSheet T).frame (U.path T v) ((U.path T).tangent v p) = E.link.frame v.2 p.2 := by
  conv_rhs => skip
  let c := ProductCharts.prod (Arc.chart U.mid) (refl SolidTorusModel OpenSolidTorus)
  change (E.torusSheet T).frame ( standard T (c v) ) _ = _
  rw [Arc.path, tangent_trans _ _ h, ContinuousLinearMap.comp_apply]; change (E.torusSheet T).frame (standard T (c v)) ((standard T).tangent _ (c.tangent v p)) = _
  rw [E.read_frame]; swap; exact h.2
  unfold c; rw [ProductCharts.tangent_prod _ _ h.1, tangent_refl]; rfl

lemma read_member {v : torusProduct} (h : v ∈ (standard T).source) :
    standard T v ∈ (E.torusSheet T).support ↔ v.2 ∈ E.link.support :=
  (Shape.productLink E.link).mem_pushforward_apply _ h

lemma trivial_outside (h : R < 1) (x : S.X) (p : x ∈ closedRegion T R) (t : x ∉ openRegion T R) :
    (E.torusSheet T).frame =ᶠ[𝓝 x] 0 ∧ E.torusPhase T =ᶠ[𝓝 x] 1 := by
  have f := closedRegion_subset_target T h p
  let a := (standard T).symm x
  have i : a.2∉openTube R := by intro u; apply t; rw [← (standard T).apply_symm_apply f]; exact (mem_openRegion_iff T h ((standard T).mem_source f)).2 u
  have c := ((standard T).symm.continuousAt f).snd
  refine ⟨?_, c.eventually (E.phase_off_support _ i)⟩
  filter_upwards [(standard T).open_target.mem_nhds f, c.eventually (E.closed.isOpen_compl.mem_nhds
    (show a.2 ∈ E.link.supportᶜ from mt (fun u => E.support_subset u) i))] with y hy h
  exact (E.torusSheet T).frame_zero_off_support _
    (mt ((Shape.productLink E.link).mem_pushforward _ hy).1 h)

lemma read_phase (h : R < 1) : PhaseOn (E.torusSheet T) (closedRegion T R) (E.torusPhase T) := by
  have t (x : torusProduct) : PullsBackFrame (Shape.productLink E.link) E.link Prod.snd x := by
    refine { smooth := Shape.snd_smooth.contMDiffAt
             mem := .of_forall fun _ => Iff.rfl
             frame := ?_ }
    rw [Shape.snd_deriv]; rfl
  have p0 := E.phase.pull (fun x (_ : x ∈ univ) => t x) (mapsTo_univ Prod.snd univ)
  have p (x : S.X) (s : x ∈ (standard T).target) :
      PullsBackFrame (E.torusSheet T) (Shape.productLink E.link) (standard T).symm x := {
    smooth := (standard T).symm.contMDiffAt s
    mem := ((standard T).open_target.eventually_mem s).mono fun y t => (Shape.productLink E.link).mem_pushforward _ t
    frame := (Shape.productLink E.link).pushforward_frame _ s }
  exact p0.pull (fun x u => p x (closedRegion_subset_target T h u)) (mapsTo_univ ..)

end PhasedBoundaryLink

end

end OAI.Geometry.Skein.Sector.Meridian
