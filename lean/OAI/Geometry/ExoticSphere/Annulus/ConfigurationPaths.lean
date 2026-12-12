import OAI.Geometry.ExoticSphere.Annulus.FramedPoints

/-!
Construct transport along paths of framed configurations and prove compatibility with concatenation
and homotopy.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

variable {w : SignedWords} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
  {S : PhasedCategories}

lemma transportWire_congr (m : WireTransport S h) {p q : I → ClosedWires h M}
    (e : ∀ i, p i = q i) {sp sq x y}
    {l : p 0 = x} {r : p 1 = y} {l' : q 0 = x} {r' : q 1 = y} :
    transportWire m p sp l r = transportWire m q sq l' r' := by
  obtain rfl : p = q := funext e
  rfl

lemma cell : Topology.AffinePlot.Cell I :=
  ⟨nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc _ _⟩

section Prism
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {m : WireTransport S h}

/-- Along a segment. -/
def line (hs : Topology.AffinePlot.Cell s) (a b : s) (t : I) : s :=
  ⟨(1-t.val) • a.val + t.val • b.val, hs.convex a.prop b.prop
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)⟩

lemma line_linear (hs : Topology.AffinePlot.Cell s) (a b : s) :
    Topology.AffinePlot.IsPLMap (FramedConfigurations.line hs a b) :=
  Topology.AffinePlot.IsPLMap.affine cell (AffineMap.lineMap a.val b.val) (fun t => by
    rw [AffineMap.lineMap_apply_module]
    rfl)

lemma line_left (hs : Topology.AffinePlot.Cell s) (a b : s) :
    FramedConfigurations.line hs a b 0 = a :=
  Subtype.ext (by simp [FramedConfigurations.line])

lemma line_right (hs : Topology.AffinePlot.Cell s) (a b : s) :
    FramedConfigurations.line hs a b 1 = b :=
  Subtype.ext (by simp [FramedConfigurations.line])

variable [FiniteDimensional ℝ E] (hs : Topology.AffinePlot.Cell s)
  (X : s → ClosedWires h M) (hx : DecoratedTanglePlot (fun i => decoratedTangle (X i)))
  {x y z : ClosedWires h M} {a b c : s}

def pathComparison (m : WireTransport S h) (a b : s) (xa : X a = x) (yb : X b = y) :
    (S.emptyBoundaryCategory h M).cohomHom x y :=
  (transportWire m (X ∘ FramedConfigurations.line hs a b) (hx.reindex (line_linear hs a b))
    ((congrArg X (line_left hs a b)).trans xa)
    ((congrArg X (line_right hs a b)).trans yb)).val

include hs in
private lemma triangle (l : FunctorialTransport m) (p q r : I → s)
    (hp : Topology.AffinePlot.IsPLMap p) (hq : Topology.AffinePlot.IsPLMap q)
      (hr : Topology.AffinePlot.IsPLMap r)
    (sa : p 0 = r 0) (sp : q 0 = p 1) (sb : q 1 = r 1)
    {xa : X (r 0) = x} {yb : X (p 1) = y} {zc : X (r 1) = z}
    {px : X (p 0) = x} {qy : X (q 0) = y} {qz : X (q 1) = z} :
    (transportWire m (X ∘ q) (hx.reindex hq) qy qz).val ⋄
      (transportWire m (X ∘ p) (hx.reindex hp) px yb).val =
      (transportWire m (X ∘ r) (hx.reindex hr) xa zc).val := by
  cases xa; cases yb; cases zc
  exact l.prism hs X hx p q r hp hq hr sa sp sb

lemma pathComparison_add (l : FunctorialTransport m) (xa : X a = x) (yb : X b = y) (zc : X c = z) :
    pathComparison hs X hx m b c yb zc ⋄ pathComparison hs X hx m a b xa yb =
      pathComparison hs X hx m a c xa zc :=
  triangle hs X hx l _ _ _ (line_linear ..) (line_linear ..) (line_linear ..)
    ((line_left ..).trans (line_left ..).symm)
    ((line_left ..).trans (line_right ..).symm)
    ((line_right ..).trans (line_right ..).symm)

lemma pathComparison_self (l : FunctorialTransport m) (xa : X a = x) (yb : X b = x)
    (e : ∀ t, X (FramedConfigurations.line hs a b t) = x) :
    pathComparison hs X hx m a b xa yb = (S.emptyBoundaryCategory h M).one x := by
  unfold pathComparison
  rw [transportWire_congr m (p := X ∘ FramedConfigurations.line hs a b) (q := fun _ => x) (sq := .const _)
      (l' := rfl) (r' := rfl) e]
  exact l.stationary _

end Prism

variable {a b c : FramedConfigurations.FramedPoints w}

namespace FramedPath

lemma wire_smoothMotion (p : FramedPath a b) : SmoothMotion (fun t => (p.curve t).wire) :=
  let h : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id :=
    ⟨mapsTo_id _, fun _ _ => (smoothAt_of_global contMDiff_id _).smoothGermWithin⟩
  ((p.smoothFrames.wide cell.compact).reparam h).family.plot

variable (m : WireTransport S .bare)

abbrev plateCategory (S : PhasedCategories) := S.emptyBoundaryCategory .bare unitDisk.cylinder

def pathTransport (p : FramedPath a b) : Morita.CohomologyIso (plateCategory S) a.wire b.wire :=
  transportWire m _ p.wire_smoothMotion (congrArg FramedPoints.wire p.left)
    (congrArg FramedPoints.wire p.right)

private opaque chosenTransport :
    {f : FramedPath a b → (plateCategory S).cohomHom a.wire b.wire //
      f = fun p => (p.pathTransport m).val} := ⟨_, rfl⟩

def transport (p : FramedPath a b) := (chosenTransport m).val p

lemma transport_eq (p : FramedPath a b) : p.transport m = (p.pathTransport m).val :=
  congrFun (chosenTransport m).property p

variable {m}

lemma transport_const (l : FunctorialTransport m) (a : FramedConfigurations.FramedPoints w) :
    (const a).transport m = (plateCategory S).one a.wire := by
  rw [transport_eq]; exact l.stationary _

lemma pathComparison_transport (m : WireTransport S .bare)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Topology.AffinePlot.Cell s)
    (X : s → ClosedWires .bare unitDisk.cylinder) (hx : DecoratedTanglePlot
        (fun i => decoratedTangle (X i)))
    {i j : s} (l : X i = a.wire) (r : X j = b.wire) (p : FramedPath a b)
    (e : ∀ t, X (FramedConfigurations.line hs i j t) = (p.curve t).wire) :
    pathComparison hs X hx m i j l r = p.transport m := by
  rw [transport_eq]; exact congrArg Morita.CohomologyIso.val (transportWire_congr m e)

theorem match_square (l : FunctorialTransport m) (p q : FramedPath a b)
    {H : ℝ × ℝ → FramedConfigurations.FramedPoints w} (wax : SmoothFrames
        (R.prod R) unitSquareSet H)
    (f : ∀ t ∈ unitIntervalSet, H (t, 0) = p.curve t)
    (g : ∀ t ∈ unitIntervalSet, H (t, 1) = q.curve t)
    (ll : ∀ t ∈ unitIntervalSet, H (0, t) = a)
    (rr : ∀ t ∈ unitIntervalSet, H (1, t) = b) :
    p.transport m = q.transport m := by
  have c := cell.prod cell
  let X (i : unitSquareSet) : ClosedWires .bare unitDisk.cylinder := (H i.val).wire
  have v (x) : SmoothAt (vec (ℝ × ℝ)) (R.prod R) id x :=
    let u : SmoothAt (vec (ℝ × ℝ)) R Prod.fst x :=
      smoothAt_of_global (show ContDiff ℝ _ (@Prod.fst ℝ ℝ) from contDiff_fst).contMDiff _
    let y : SmoothAt (vec (ℝ × ℝ)) R Prod.snd x :=
      smoothAt_of_global (show ContDiff ℝ _ (@Prod.snd ℝ ℝ) from contDiff_snd).contMDiff _
    u.pair y
  have hx : DecoratedTanglePlot (fun i => decoratedTangle (X i)) :=
    ((wax.wide c.compact).reparam (P := vec (ℝ × ℝ)) (Q := R.prod R) (r := id)
      ⟨mapsTo_id _, fun x _ => (v x).smoothGermWithin⟩).family.plot
  let i (x y : I) : unitSquareSet := ⟨(x, y), x.prop, y.prop⟩
  have xa (y) : X (i 0 y) = a.wire := congrArg FramedPoints.wire (ll _ y.prop)
  have xb (y) : X (i 1 y) = b.wire := congrArg FramedPoints.wire (rr _ y.prop)
  have side (x t : I) : FramedConfigurations.line c (i x 0) (i x 1) t = i x t := by
    apply Subtype.ext; apply Prod.ext <;> simp [FramedConfigurations.line, i]
    ring
  have row (y t : I) : FramedConfigurations.line c (i 0 y) (i 1 y) t = i t y := by
    apply Subtype.ext; apply Prod.ext <;> simp [FramedConfigurations.line, i]
    ring
  have e := (pathComparison_add c X hx l (xa 0) (xb 0) (xb 1)).trans
    (pathComparison_add c X hx l (xa 0) (xa 1) (xb 1)).symm
  rw [pathComparison_self c X hx l (xb 0) (xb 1) (fun t => by rw [side]; exact xb t),
    pathComparison_self c X hx l (xa 0) (xa 1) (fun t => by rw [side]; exact xa t),
    Morita.id_cohomComp, Morita.cohomComp_id,
    pathComparison_transport m c X hx _ _ p (fun t => by rw [row]; exact congrArg FramedPoints.wire (f _ t.prop)),
    pathComparison_transport m c X hx _ _ q (fun t => by rw [row]; exact congrArg FramedPoints.wire (g _ t.prop))]
    at e
  exact e

lemma reparam (l : FunctorialTransport m) (p q : FramedPath a b) {r : ℝ → ℝ}
    (hr : Tweens R unitIntervalSet r) (h0 : r 0 = 0) (h1 : r 1 = 1)
    (e : ∀ t ∈ unitIntervalSet, p.curve (r t) = q.curve t) :
    p.transport m = q.transport m := by
  refine match_square l p q
    (p.smoothFrames.change (lerp_mem_unitInterval second first (hr.comp first))) ?_ ?_ ?_ ?_
  · simp [lerp]
  · simpa [lerp] using e
  · simp [lerp, h0, p.left]
  · simp [lerp, h1, p.right]

def reparametrize (p : FramedPath a b) : FramedPath a b :=
  ⟨p.curve ∘ CylinderMovie.transition, by simp [transition_zero,p.left], by simp [transition_one,p.right],
    p.smoothFrames.change transition_change⟩

lemma transport_reparametrize (l : FunctorialTransport m) (p : FramedPath a b) :
    p.reparametrize.transport m = p.transport m :=
  (reparam l p p.reparametrize transition_change transition_zero transition_one
      (fun _ _ => rfl)).symm

private def wirePath (p : FramedPath a b) (t : I) := (p.curve t).wire

private lemma wirePath_zero (p : FramedPath a b) : p.wirePath 0 = a.wire :=
  congrArg FramedPoints.wire p.left

private lemma wirePath_one (p : FramedPath a b) : p.wirePath 1 = b.wire :=
  congrArg FramedPoints.wire p.right

lemma unit_line (t : I) : FramedConfigurations.line cell 0 1 t = t :=
  Subtype.ext (by simp [FramedConfigurations.line])

private lemma transport_pathComparison (m : WireTransport S .bare) (p : FramedPath a b) :
    pathComparison cell p.wirePath p.wire_smoothMotion m 0 1 p.wirePath_zero p.wirePath_one = p.transport m :=
  pathComparison_transport m cell _ _ _ _ p (fun t => by rw [unit_line]; rfl)

lemma transport_cat (l : FunctorialTransport m) (p : FramedPath a b) (q : FramedPath b c) :
    (p.cat q).transport m = q.transport m ⋄ p.transport m := by
  let r := p.cat q
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have e : r.wirePath t = b.wire :=
    congrArg FramedPoints.wire ((p.cat_left q 1 one01).trans (by rw [transition_one, p.right]))
  rw [← transport_pathComparison m r, ← pathComparison_add cell _ _ l _ e,
      ← transport_reparametrize l p, ← transport_reparametrize l q]
  refine congrArg₂ (fun x y => x ⋄ y) ?_ ?_
  · apply pathComparison_transport
    intro x
    unfold wirePath
    rw [show (FramedConfigurations.line cell t 1 x).val = (x.val+1)/2 by simp [t, FramedConfigurations.line]; ring]
    exact congrArg FramedPoints.wire (p.cat_right q _ x.prop)
  · apply pathComparison_transport
    intro x
    unfold wirePath
    rw [show (FramedConfigurations.line cell 0 t x).val = x.val/2 by simp [t, FramedConfigurations.line]; ring]
    exact congrArg FramedPoints.wire (p.cat_left q _ x.prop)

private lemma pathComparison_rev (m : WireTransport S .bare) (p : FramedPath a b) :
    pathComparison cell p.wirePath p.wire_smoothMotion m 1 0 p.wirePath_one p.wirePath_zero =
      p.reverse.transport m := by
  apply pathComparison_transport
  intro x
  unfold wirePath
  rw [show (FramedConfigurations.line cell 1 0 x).val = 1-x.val by simp [FramedConfigurations.line]]
  rfl

lemma rev_transport (l : FunctorialTransport m) (p : FramedPath a b) :
    p.reverse.transport m ⋄ p.transport m = (plateCategory S).one a.wire := by
  rw [← transport_pathComparison m p, ← pathComparison_rev, pathComparison_add _ _ _ l]
  apply pathComparison_self _ _ _ l
  intro x
  rw [show FramedConfigurations.line cell 0 0 x = 0 from Subtype.ext
      (by simp [FramedConfigurations.line])]
  exact p.wirePath_zero

lemma transport_rev (l : FunctorialTransport m) (p : FramedPath a b) :
    p.transport m ⋄ p.reverse.transport m = (plateCategory S).one b.wire := by
  rw [← transport_pathComparison m p, ← pathComparison_rev, pathComparison_add _ _ _ l]
  apply pathComparison_self _ _ _ l
  intro x
  rw [show FramedConfigurations.line cell 1 1 x = 1 from Subtype.ext
      (by simp [FramedConfigurations.line])]
  exact p.wirePath_one

end FramedPath

lemma preconnected_relation {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (Q : X → X → Prop)
    (trans : ∀ a b c, Q a b → Q b c → Q a c)
    (loc : ∀ x, ∀ᶠ y in 𝓝 x, Q x y ∧ Q y x)
    (x y : X) : Q x y := by
  have o : IsClopen {z | Q x z} := by
    have a : IsOpen {z | Q x z} :=
      isOpen_iff_mem_nhds.mpr fun z h => (loc z).mono fun _ hg => trans _ _ _ h hg.1
    have b : IsOpen {z | Q x z}ᶜ :=
      isOpen_iff_mem_nhds.mpr fun z h =>
        (loc z).mono fun _ hg k => h (trans _ _ _ k hg.2)
    exact ⟨isOpen_compl_iff.mp b, a⟩
  exact (o.eq_univ ⟨x, (loc x).self_of_nhds.1⟩).symm.subset (mem_univ y)

section Smoothen

private lemma extend_family (f : I → FramedConfigurations.FramedPoints w) (le : f 0 = a)
    (ri : f 1 = b)
    (cp : ∀ i, Continuous (fun t => (f t).pt i))
    (h : DecoratedTangleFamily (vec ℝ) (fun t => decoratedTangle (f t).wire)) :
    ∃ p : FramedPath a b, ∀ i : I, p.curve i = f i := by
  obtain ⟨r, hr⟩ := exists_retract cell.nonempty
  have agr (t : I) : (f ∘ r) t.val = f t := congrArg f (hr t)
  refine ⟨⟨f ∘ r, (agr 0).trans le, (agr 1).trans ri, SmoothFrames.of_wide ?_ ?_⟩, agr⟩
  · have e : SmoothChangeOn R (vec ℝ) unitIntervalSet unitIntervalSet id :=
      ⟨mapsTo_id _, fun _ _ => (smoothAt_of_global contMDiff_id _).smoothGermWithin⟩
    exact (h r hr).reparam e
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cp i).congr (fun t => congrArg (fun a => a.pt i) (agr t).symm)

private lemma spokes {Q : Topology.AffinePlot.Piece I → Prop} {s : Set ℝ}
    (h : Topology.AffinePlot.Covered Q s) (i : ℝ) :
    ∀ᶠ j in 𝓝 i, j ∈ s → ∃ p, Q p ∧ i ∈ p.v ∧ j ∈ p.v := by
  induction h with
  | empty => simp
  | one p hp =>
    by_cases hi : i ∈ p.v
    · exact .of_forall fun _ hj => ⟨p, hp _ Subset.rfl, hi, hj⟩
    exact (p.cell.compact.isClosed.isOpen_compl.eventually_mem hi).mono fun _ hj k => (hj k).elim
  | union _ _ h k =>
    filter_upwards [h, k] with _ h k
    exact fun hj => Or.elim hj h k

theorem smoothen {m : WireTransport S .bare} (l : FunctorialTransport m)
    (f : I → FramedConfigurations.FramedPoints w) (cp : ∀ i, Continuous (fun t => (f t).pt i))
    (hx : SmoothMotion (fun t => (f t).wire)) :
    ∃ p : FramedPath (f 0) (f 1),
      (m (fun t => (f t).wire) hx).val = p.transport m := by
  let X t := (f t).wire
  let Q (a b : I) : Prop :=
    ∃ p : FramedPath (f a) (f b),
      pathComparison cell X hx m a b rfl rfl = p.transport m
  have link (p : Topology.AffinePlot.Piece I)
      (hp : DecoratedTangleFamily (vec ℝ) (fun i => decoratedTangle (X (p.i i))))
      (a b : I) (ha : a.val ∈ p.v) (hb : b.val ∈ p.v) : Q a b := by
    let sel := FramedConfigurations.line p.cell ⟨a.val, ha⟩ ⟨b.val, hb⟩
    let g := FramedConfigurations.line cell a b
    have hsel : Reparam (vec ℝ) (vec ℝ) sel :=
      reparam_of_affine (AffineMap.lineMap a.val b.val)
        (fun x => by rw [AffineMap.lineMap_apply_module]; rfl)
    have cg : Continuous g := by unfold g FramedConfigurations.line; fun_prop
    let k (r : I → I) := DecoratedTangleFamily (vec ℝ) (fun t => decoratedTangle (f (r t)).wire)
    have ready : k g := (show p.i ∘ sel = g from rfl) ▸
      (show k (p.i ∘ sel) from hp.reparam hsel)
    obtain ⟨p, e⟩ := extend_family (f ∘ g)
      (congrArg f (line_left ..)) (congrArg f (line_right ..))
      (fun i => (cp i).comp cg) ready
    exact ⟨p, FramedPath.pathComparison_transport m cell X hx _ _ _
      (fun t => congrArg FramedPoints.wire (e t).symm)⟩
  obtain ⟨p, e⟩ : Q 0 1 := by
    apply preconnected_relation
    · rintro i j k ⟨p, h⟩ ⟨q, g⟩
      exact ⟨p.cat q, by rw [FramedPath.transport_cat l, ← h, ← g, pathComparison_add _ _ _ l]⟩
    intro x
    have e := continuous_subtype_val.continuousAt (x := x)
    have cover := Topology.AffinePlot.cover_iff.mp hx cell.piece
    filter_upwards [e.eventually (spokes cover x.val)] with t h
    obtain ⟨p, hp, a, b⟩ := h t.prop
    exact ⟨link p hp x t a b, link p hp t x b a⟩
  refine ⟨p, Eq.trans ?_ e⟩
  change (transportWire m X hx rfl rfl).val = _
  exact congrArg Morita.CohomologyIso.val (transportWire_congr m (fun i => congrArg X
        (FramedPath.unit_line i).symm))

end Smoothen

open FramedPath

def inside (U : Set (Fin w.n → V)) (x : FramedConfigurations.FramedPoints w) : Prop :=
  x.pos ∈ U

def DenseGenericPoints (w : SignedWords) : Prop :=
  ∀ x : FramedConfigurations.FramedPoints w, ∀ U ∈ 𝓝 x.pos,
    ∃ (y : FramedConfigurations.FramedPoints w) (_ : SortedChart y) (p : FramedPath x y),
      p.Stays (inside U)

structure PathRule (S : PhasedCategories) (w : SignedWords) where
  good {a b : FramedConfigurations.FramedPoints w} : SortedChart a → SortedChart b → (plateCategory S).cohomHom a.wire b.wire → Prop
  trans {a b c : FramedConfigurations.FramedPoints w} {A : SortedChart a} {B : SortedChart b} {C : SortedChart c}
    {f g} : good A B f → good B C g → good A C (g ⋄ f)

namespace PathRule

variable (t : PathRule S w) {m : WireTransport S .bare}

def Pass (m : WireTransport S .bare) (U : Set (Fin w.n → V)) : Prop :=
  ∀ {x y} (A : SortedChart x) (B : SortedChart y) (p : FramedPath x y),
    p.Stays (inside U) → t.good A B (p.transport m)

def Local (m : WireTransport S .bare) : Prop :=
  ∀ x : FramedConfigurations.FramedPoints w, ∃ U ∈ 𝓝 x.pos, t.Pass m U

private def Grows (m : WireTransport S .bare) (A : SortedChart a)
    (b : FramedConfigurations.FramedPoints w)
    (f : (plateCategory S).cohomHom a.wire b.wire) : Prop :=
  ∃ U ∈ 𝓝 b.pos, ∀ {c : FramedConfigurations.FramedPoints w} (C : SortedChart c)
    (p : FramedPath b c),
    p.Stays (inside U) → t.good A C (p.transport m ⋄ f)

variable {A : SortedChart a} {f : (plateCategory S).cohomHom a.wire b.wire} {U : Set (Fin w.n → V)}

private lemma around (fr : DenseGenericPoints w) (l : FunctorialTransport m)
    (h : t.Grows m A b f) (nb : U ∈ 𝓝 b.pos) (pass : t.Pass m U)
    (C : SortedChart c) (p : FramedPath b c) (hp : p.Stays (inside U)) :
    t.good A C (p.transport m ⋄ f) := by
  obtain ⟨U', nb', h⟩ := h
  obtain ⟨x, X, q, hq⟩ := fr b (U ∩ U') (inter_mem nb nb')
  have hq₁ : q.Stays (inside U) := fun t ht => (hq t ht).1
  have e := t.trans (h X q (fun t ht => (hq t ht).2))
    (pass X C (q.reverse.cat p) (hq₁.reverse.cat hp))
  rwa [transport_cat l, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (q.reverse.transport m),
    rev_transport l, Morita.id_cohomComp] at e

private lemma extendsAlong (fr : DenseGenericPoints w) (l : FunctorialTransport m)
    (h : t.Grows m A b f) (pass : t.Pass m U)
    (nb : U ∈ 𝓝 b.pos) (nc : U ∈ 𝓝 c.pos)
    (p : FramedPath b c) (hp : p.Stays (inside U)) :
    t.Grows m A c (p.transport m ⋄ f) := by
  refine ⟨U, nc, fun X q hq => ?_⟩
  have e := t.around fr l h nb pass X (p.cat q) (hp.cat hq)
  rwa [transport_cat l, Morita.cohomComp_assoc] at e

private lemma begin_growth (loc : t.Local m) (A : SortedChart a) :
    t.Grows m A a ((plateCategory S).one a.wire) := by
  obtain ⟨U, h, p⟩ := loc a
  exact ⟨_, h, fun C q hq => by rw [Morita.cohomComp_id]; exact p A C q hq⟩

private lemma pick (l : FunctorialTransport m) (h : t.Grows m A b f) (B : SortedChart b) :
    t.good A B f := by
  obtain ⟨_, nb, h⟩ := h
  have e := h B (const b) (fun _ _ => mem_of_mem_nhds nb)
  rwa [transport_const l, Morita.id_cohomComp] at e

private def Grown (m : WireTransport S .bare) (A : SortedChart a) (p : FramedPath a b) (i : I) :=
  t.Grows m A (p.curve i) (pathComparison cell p.wirePath p.wire_smoothMotion m 0 i p.wirePath_zero rfl)

private lemma extends_over_segment (fr : DenseGenericPoints w) (l : FunctorialTransport m)
    (p : FramedPath a b) (pass : t.Pass m U)
    (i j : I)
    (seg : ∀ x : I, U ∈ 𝓝 (p.curve (FramedConfigurations.line cell i j x)).pos)
    (h : t.Grown m A p i) : t.Grown m A p j := by
  unfold Grown
  rw [← pathComparison_add _ _ _ l _ (b := i) rfl,
    pathComparison_transport m _ _ _ _ _ (p.sub i.prop j.prop) (fun _ => rfl)]
  exact t.extendsAlong fr l h pass (line_left cell i j ▸ seg 0)
    (line_right cell i j ▸ seg 1) _ (fun _ hx => mem_of_mem_nhds (seg ⟨_, hx⟩))

private lemma connect (fr : DenseGenericPoints w) (l : FunctorialTransport m)
    (loc : t.Local m) (A : SortedChart a) (p : FramedPath a b) :
    t.Grown m A p 0 → t.Grown m A p 1 := by
  refine preconnected_relation
    (fun i j => t.Grown m A p i → t.Grown m A p j) (fun _ _ _ h g e => g (h e)) ?_ 0 1
  intro x
  obtain ⟨U, n, pass⟩ := loc (p.curve x)
  have ct : Continuous (fun y : I => (p.curve y).pos) :=
    continuous_pi fun i =>
      have h : ContinuousOn (fun y => (p.curve y).pos i) unitIntervalSet :=
        fun y hy => (p.smoothFrames.pos i y hy).continuous hy
      h.domRestrict
  obtain ⟨r, rpos, s⟩ := Metric.mem_nhds_iff.mp
    (ct.continuousAt (x := x) (eventually_eventually_nhds.mpr n))
  have e (i j : I) (hi : i ∈ Metric.ball x r) (hj : j ∈ Metric.ball x r) :
      t.Grown m A p i → t.Grown m A p j :=
    t.extends_over_segment fr l p pass i j (fun y =>
      s (show FramedConfigurations.line cell i j y ∈ Metric.ball x r from convex_ball x.val r hi hj
        (sub_nonneg.mpr y.prop.2) y.prop.1 (sub_add_cancel _ _)))
  filter_upwards [Metric.ball_mem_nhds x rpos] with y hy
  exact ⟨e x y (Metric.mem_ball_self rpos) hy, e y x hy (Metric.mem_ball_self rpos)⟩

theorem all (fr : DenseGenericPoints w) (l : FunctorialTransport m) (loc : t.Local m)
    (A : SortedChart a) (B : SortedChart b) (p : FramedPath a b) :
    t.good A B (p.transport m) := by
  rcases p with ⟨f, rfl, rfl, h⟩
  let p : FramedPath (f 0) (f 1) := ⟨f, rfl, rfl, h⟩
  rw [← transport_pathComparison m p]
  refine t.pick l (t.connect fr l loc A p ?_) B
  unfold Grown
  rw [pathComparison_self _ _ _ l p.wirePath_zero p.wirePath_zero (fun i => by
    rw [show FramedConfigurations.line cell 0 0 i = 0 from Subtype.ext (by simp [FramedConfigurations.line])]; exact p.wirePath_zero)]
  exact t.begin_growth loc A

end PathRule

end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
