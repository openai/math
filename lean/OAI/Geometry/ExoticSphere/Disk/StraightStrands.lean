import OAI.Geometry.ExoticSphere.Disk.AxialRescaling
import OAI.Geometry.ExoticSphere.Disk.MarkedMatchings

/-!
An inset row of slots gives a straight planar tangle with prescribed strand colors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

abbrev doubleEndsBig := Ends.through doubleBoundaryBig

namespace Cluster

variable {I : Type}

abbrev InsetRow (p : I → AxialRescaling) := fun i => (p i).inset

abbrev StraightConfiguration (p : I → AxialRescaling) :=
  Barrel.Configuration (fun _ => doubleEnds) doubleEndsBig (InsetRow p)

def outerStrand (i : Fin 2) (x : ℝ) : Solid := ((x, doubleBoundaryBig.y i), 0)

lemma continuous_outerStrand (i) : Continuous (outerStrand i) := by unfold outerStrand; fun_prop

lemma y_big (i) : doubleBoundaryBig.y i = doubleBoundary.y i / 2 := rfl

def innerStrand (i : Fin 2) (x : ℝ) : Solid := ((x, doubleBoundary.y i), 0)

lemma yz (m : Boundary) (i) (x : ℝ) : ‖normalCoords ((x, m.y i), 0)‖ < 1 :=
  m.pointFrame_disk ((m.line_pointFrame _).mp ((m.line_iff _).mpr ⟨i, rfl, rfl⟩))

lemma inset_innerStrand (p : AxialRescaling) (i x) :
    p.inset.f (innerStrand i x) = outerStrand i (p.a + p.t * x) := by
  change rescaling .. = _
  simp only [rescaling, innerStrand, outerStrand, y_big, mul_zero]
  congr 2
  ring

lemma outerStrand_mem_slot (p : AxialRescaling) (i x) :
    outerStrand i x ∈ p.inset.slot ↔ p.low < x ∧ x < p.high := by
  unfold AxialRescaling.low AxialRescaling.high
  constructor
  · rintro ⟨v, h, e⟩
    have e' : p.a + p.t * axisCoord v = x := congrArg axisCoord e
    have q := abs_lt.mp h.1
    constructor <;> nlinarith [p.pos, q.1, q.2]
  rintro ⟨a, b⟩
  refine ⟨innerStrand i ((x-p.a)/p.t), ⟨?_, yz ..⟩, ?_⟩
  · change |(x-p.a)/p.t| < 1
    rw [abs_div, abs_of_pos p.pos, div_lt_one p.pos, abs_lt]
    constructor <;> linarith
  rw [inset_innerStrand, mul_div_cancel₀ _ p.pos.ne', add_sub_cancel]

def span (p : I → AxialRescaling) :=
  Icc (-1 : ℝ) 1 ∩ {x | ∀ i, x ≤ (p i).low ∨ (p i).high ≤ x}

variable {p : I → AxialRescaling} {w : BarrelFrame}

abbrev Straight (w : BarrelFrame) := EqOn w doubleBoundaryBig.line barrel

lemma mem_support_iff (s : Cluster.Straight w) (k : StraightConfiguration p w) (v) :
    v ∈ k.support ↔ ∃ x ∈ span p, ∃ i, v = outerStrand i x := by
  constructor
  · rintro ⟨⟨a, b⟩, t⟩
    obtain ⟨i, u, h⟩ := (doubleBoundaryBig.line_iff v).mp
      (show doubleBoundaryBig.line v ≠ 0 from fun e => b ((s a).trans e))
    have e : v = outerStrand i (axisCoord v) := Prod.ext (Prod.ext rfl u) h
    refine ⟨axisCoord v, ⟨abs_le.mp a.1, fun j => ?_⟩, i, e⟩
    by_contra! b
    rw [e] at t
    exact exterior_iff.mp t j ((outerStrand_mem_slot (p j) _ _).mpr b)
  rintro ⟨x, ⟨a, b⟩, i, rfl⟩
  have v : outerStrand i x ∈ barrel := ⟨abs_le.mpr a, (yz ..).le⟩
  refine ⟨⟨v, fun n => (doubleBoundaryBig.line_iff _).mpr ⟨i, rfl, rfl⟩
    ((s v).symm.trans n)⟩, exterior_iff.mpr (fun j t => ?_)⟩
  obtain ⟨l, r⟩ := (outerStrand_mem_slot (p j) _ _).mp t
  exact (b j).elim l.not_ge r.not_ge

abbrev Coloring (k : StraightConfiguration p w) := k.Coloring fun _ => .capCup

abbrev matching (k : StraightConfiguration p w) := k.matching fun _ => .capCup

lemma twice (b : Bool) : [b, b] = List.ofFn (fun _ : Fin 2 => b) := rfl

lemma low (p : AxialRescaling) (i) :
    p.inset.f (doubleBoundary.endpoint false i) = outerStrand i p.low := by
  simpa [innerStrand, Boundary.endpoint, AxialRescaling.low, sub_eq_add_neg] using inset_innerStrand p i
    (-1)

lemma high (p : AxialRescaling) (i) :
    p.inset.f (doubleBoundary.endpoint true i) = outerStrand i p.high := by
  simpa [innerStrand, Boundary.endpoint, AxialRescaling.high] using inset_innerStrand p i 1

variable {k : StraightConfiguration p w}

lemma west (a : Cluster.Coloring k) (j i) :
    a.color (outerStrand i (p j).low) = (a.colors j).1 := by
  have e := (a.west j).symm.trans (twice _)
  rw [← low]
  exact congrFun (List.ofFn_injective e) i

lemma east (a : Cluster.Coloring k) (j i) :
    a.color (outerStrand i (p j).high) = (a.colors j).2 := by
  have e := (a.east j).symm.trans (twice _)
  rw [← high]
  exact congrFun (List.ofFn_injective e) i

lemma color_constant (s : Cluster.Straight w) (a : Cluster.Coloring k)
    {l r x y : ℝ} (u : Icc l r ⊆ span p) (m : x ∈ Icc l r) (n : y ∈ Icc l r) (i) :
    a.color (outerStrand i x) = a.color (outerStrand i y) :=
  isPreconnected_Icc.constant (a.continuousOn.comp (continuous_outerStrand i).continuousOn
    (fun _ h => (mem_support_iff s k _).mpr ⟨_, u h, i, rfl⟩)) m n

lemma prescribe (s : Cluster.Straight w) (k : StraightConfiguration p w) {f : ℝ → Bool}
    (ct : ContinuousOn f (span p)) :
    ∃ a : Cluster.Coloring k, ∀ j, a.colors j = (f (p j).low, f (p j).high) := by
  have maps : MapsTo axisCoord k.support (span p) := by
    intro v h; obtain ⟨x, u, i, rfl⟩ := (mem_support_iff s k v).mp h; exact u
  have cp := ct.comp continuous_axisCoord.continuousOn maps

  refine ⟨⟨LocallyConstantColor.make cp, fun j => (f (p j).low, f (p j).high), ?_, ?_⟩,
      fun _ => rfl⟩
  · intro j
    refine (twice (f (p j).low)).trans (congrArg List.ofFn (funext (fun i => ?_)))
    exact ((LocallyConstantColor.make_eq cp (k.marked_mem j false i)).trans
      (congrArg (f ∘ axisCoord) (low (p j) i))).symm
  · intro j
    refine (twice (f (p j).high)).trans (congrArg List.ofFn (funext (fun i => ?_)))
    exact ((LocallyConstantColor.make_eq cp (k.marked_mem j true i)).trans
      (congrArg (f ∘ axisCoord) (high (p j) i))).symm

lemma continuousOn_patch {f g : ℝ → Bool}
    (cf : ContinuousOn f (span p)) (cg : ContinuousOn g (span p)) (j : I) :
    ContinuousOn (fun x => if x ≤ (p j).low then f x else g x) (span p) := by
  intro x m
  by_cases h : x ≤ (p j).low
  · refine (cf _ m).congr_of_eventuallyEq ?_ (ite_eq_left h)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (h.trans_lt (p j).span.2.1))]
      with y n q
    exact ite_eq_left ((n.2 j).resolve_right (not_le.mpr q))
  refine (cg _ m).congr_of_eventuallyEq ?_ (ite_eq_right h)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (lt_of_not_ge h))]
    with y q using ite_eq_right (not_le.mpr q)

variable {j : I}

abbrev Left (p : I → AxialRescaling) (j : I) :=
  ∀ k, (p j).low ≤ (p k).low

abbrev Right (p : I → AxialRescaling) (j : I) :=
  ∀ k, (p k).high ≤ (p j).high

lemma before (s : Cluster.Straight w) (a : Cluster.Coloring k)
    (d : Left p j) {x} (m : -1 ≤ x) (n : x ≤ (p j).low) (i) :
    a.color (outerStrand i x) = (a.colors j).1 := by
  have end_ := (p j).span
  refine (color_constant s a ?_ ⟨m, n⟩ ⟨end_.1.le, le_rfl⟩ i).trans (west ..)
  intro y h
  exact ⟨⟨h.1, h.2.trans (end_.2.1.trans end_.2.2).le⟩, fun k => .inl (h.2.trans (d k))⟩

lemma after (s : Cluster.Straight w) (a : Cluster.Coloring k)
    (d : Right p j) {x} (m : x ≤ 1) (n : (p j).high ≤ x) (i) :
    a.color (outerStrand i x) = (a.colors j).2 := by
  have end_ := (p j).span
  refine (color_constant s a ?_ ⟨n, m⟩ ⟨le_rfl, end_.2.2.le⟩ i).trans (east ..)
  intro y h
  exact ⟨⟨(end_.1.trans end_.2.1).le.trans h.1, h.2⟩, fun k => .inr ((d k).trans h.1)⟩

lemma west_edge (s : Cluster.Straight w) (a : Cluster.Coloring k) (d : Left p j) :
    (matching k).west a = [(a.colors j).1, (a.colors j).1] :=
  (congrArg List.ofFn (funext fun i =>
    before s a d le_rfl (p j).span.1.le i)).trans (twice _).symm

lemma east_edge (s : Cluster.Straight w) (a : Cluster.Coloring k) (d : Right p j) :
    (matching k).east a = [(a.colors j).2, (a.colors j).2] :=
  (congrArg List.ofFn (funext fun i =>
    after s a d le_rfl (p j).span.2.2.le i)).trans (twice _).symm

abbrev one : (Σ _ : Unit, Unit) ≃ Unit :=
  ⟨fun _ => (), fun _ => ⟨(), ()⟩, fun _ => rfl, fun _ => rfl⟩

lemma single (s : Cluster.Straight w) {p : Unit → AxialRescaling} (k : StraightConfiguration p w) :
    (matching k).Similar (Coloring.capCup.reindex one) := by
  have left : Left p () := fun | () => le_rfl
  have right : Right p () := fun | () => le_rfl
  suffices bij : Bijective (fun a : Cluster.Coloring k => a.colors ()) from
    ⟨⟨Equiv.ofBijective _ bij,
      fun a => (west_edge s a left).symm,
      fun a => (east_edge s a right).symm,
      fun | ⟨(),()⟩, _ => rfl⟩⟩
  constructor
  · intro a b e
    refine Configuration.Coloring.ext ?_ (fun | () => e)
    intro v h
    dsimp only at e
    obtain ⟨x, m, i, rfl⟩ := (mem_support_iff s k _).mp h
    rcases m.2 () with l|r

    · rw [before s a left m.1.1 l, before s b left m.1.1 l, e]
    · rw [after s a right m.1.2 r, after s b right m.1.2 r, e]
  · rintro ⟨l, r⟩
    obtain ⟨a, e⟩ := prescribe s k (continuousOn_patch (continuousOn_const (c := l))
      (continuousOn_const (c := r)) ())
    exact ⟨a, by dsimp only; rw [e, ite_eq_left le_rfl, ite_eq_right (p ()).span.2.1.not_ge]⟩

abbrev two : (Σ _ : Bool, Unit) ≃ Option Unit :=
  ⟨(fun | ⟨true,_⟩ => none | ⟨false,_⟩ => some ()),
   (fun | none => ⟨true,()⟩ | some _ => ⟨false,()⟩),
   by rintro ⟨(_|_),⟨⟩⟩ <;> rfl, by rintro (_|_) <;> rfl⟩

lemma pair (s : Cluster.Straight w) {p : Bool → AxialRescaling}
    (o : OrderedAxialRescaling p) (k : StraightConfiguration p w) :
    (matching k).Similar (Coloring.capCup.addCircle.reindex two) := by
  have a := (p false).span
  have b := (p true).span
  have lo := a.2.1.trans o
  have hi := o.trans b.2.1
  have left : Left p false := fun | false => le_rfl | true => lo.le
  have right : Right p true := fun | false => hi.le | true => le_rfl
  let read := fun x : Cluster.Coloring k =>
    (((x.colors false).1, (x.colors true).2), (x.colors true).1)
  suffices bij : Bijective read from
    ⟨⟨Equiv.ofBijective _ bij,
      fun a => (west_edge s a left).symm,
      fun a => (east_edge s a right).symm,
      fun | ⟨false,_⟩, _ => rfl | ⟨true,_⟩, _ => rfl⟩⟩
  constructor
  · have mid (x : Cluster.Coloring k) {t : ℝ}
        (m : t ∈ Icc (p false).high (p true).low) (i) :
        x.color (outerStrand i t) = (x.colors true).1 :=
      (color_constant s x (fun _ h =>
        ⟨⟨(a.1.trans a.2.1).le.trans h.1, h.2.trans (b.2.1.trans b.2.2).le⟩,
          fun | false => .inr h.1 | true => .inl h.2⟩)
        m ⟨o.le, le_rfl⟩ i).trans (west ..)
    have connect (x : Cluster.Coloring k) :
        (x.colors false).2 = (x.colors true).1 :=

      (east x false 0).symm.trans (mid x ⟨le_rfl, o.le⟩ _)
    intro x y e
    simp only [read, Prod.mk.injEq] at e
    refine Configuration.Coloring.ext ?_ (fun
      | true => Prod.ext e.2 e.1.2
      | false => Prod.ext e.1.1 ((connect x).trans (e.2.trans (connect y).symm)))
    intro v h
    obtain ⟨t, m, i, rfl⟩ := (mem_support_iff s k _).mp h
    rcases m.2 false with l|l
    · rw [before s x left m.1.1 l, before s y left m.1.1 l, e.1.1]
    rcases m.2 true with r|r
    · rw [mid x ⟨l, r⟩, mid y ⟨l, r⟩, e.2]
    · rw [after s x right m.1.2 r, after s y right m.1.2 r, e.1.2]
  · rintro ⟨⟨l, r⟩, bub⟩
    obtain ⟨x, e⟩ := prescribe s k (continuousOn_patch (continuousOn_const (c := l))
      (continuousOn_patch (continuousOn_const (c := bub)) (continuousOn_const (c := r)) true) false)
    refine ⟨x, ?_⟩
    simp only [read, e, ite_eq_right lo.not_ge,
      ite_eq_right (lo.trans b.2.1).not_ge, ite_eq_right b.2.1.not_ge, ite_eq_left le_rfl]

private lemma rescaling_vertical (a t s : ℝ) (x : Solid) (pt : 0 < t) (ps : 0 < s) :
    derivAt ambientSpace ambientSpace (rescaling a t s) x Diagram.vertical = s • Diagram.vertical := by
  let l : ℝ → Solid := fun z => (x.1, z)
  have idd : SmoothAt R R id x.2 := smoothAt_id
  have sl : SmoothAt R ambientSpace l x.2 :=
    (smoothAt_const (B := R.prod R) _).pair idd
  have col (q : ℝ × ℝ) (s : ℝ) :
      derivAt R ambientSpace (fun z : ℝ => (q, s*z)) x.2 (1 : ℝ) = s • Diagram.vertical := by
    erw [(smoothAt_const (B := R.prod R) q).d_pair ((smoothAt_const (B := R) s).smul idd), d_const,
      (smoothAt_const (B := R) s).d_smul idd, d_const, d_id]
    simp
    change ((0, 0), s*1) = ((s*0, s*0), s*1)
    simp
  have e : derivAt R ambientSpace l x.2 (1 : ℝ) = Diagram.vertical := by
    simpa only [one_mul, one_smul] using col x.1 1
  have result := DFunLike.congr_fun
    ((LocalDiffeoAt.smoothAt ((rescaling_pos (a := a) pt ps).regular (l x.2))).d_comp sl).symm (1 : ℝ)
  erw [ContinuousLinearMap.comp_apply, e] at result
  exact result.trans (col (rescaling a t s x).1 s)

lemma planar (s : Cluster.Straight w) (k : StraightConfiguration p w) : k.Planar where
  slots j := fun x _ h => ⟨by
    change (1/2 : ℝ) * x.2 = 0
    rw [h, mul_zero], _, (p j).rescaling.radial_pos,
      rescaling_vertical _ _ _ x (p j).rescaling.axial_pos (p j).rescaling.radial_pos⟩
  level x h := by obtain ⟨_,_,_,rfl⟩ := (mem_support_iff s k _).mp h; rfl

lemma upright (s : Cluster.Straight w) (k : StraightConfiguration p w) : k.Vertical := by
  rintro x ⟨⟨a, b⟩, _⟩
  rw [s a]
  exact (doubleBoundaryBig.line_vertical (fun h => b ((s a).trans h))).1

variable {M : OpenManifold 3} {o : Orientation.Field M}
variable {J : Type} {c : Chart o} {tail : J → Chart o} {v : Frame M}

lemma straight (d : DistinguishedSlot c tail v) : Cluster.Straight (c.read v) :=
  fun _ h => subset_of_mem_nhdsSet d.read h

lemma straight_configuration (d : DistinguishedSlot c tail v)
    (h : MarkedFrame (subcharts c tail p) v) :
    StraightConfiguration p (c.read v) := by
  have l : DisjointSlots (fun _ => doubleEnds) ((subcharts c tail p) ∘ Sum.inl) v :=
    ⟨fun _ _ n => h.germ_eq.apart ((Sum.inl_injective).ne n),
      fun i => h.germ_eq.hems (.inl i)⟩
  exact case_group h.tidy l
    ((boundaryGerm_congr d.read).mpr doubleBoundaryBig.line_direct.boundaryGerm)
    (fun i => (p i).bore)
    (fun _ => .rfl)

end Cluster

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere
