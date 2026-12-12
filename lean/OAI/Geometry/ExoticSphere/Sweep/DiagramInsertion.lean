import OAI.Geometry.ExoticSphere.Sweep.DiagramSupport
import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Characterize when adding a diagram with separated support preserves realizability of the underlying
framed diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace Sweep

open Function hiding support
open Manifold.Gluing Set Filter _root_.Topology Skein.PhasedTangle Skein.FramedFamily
  Skein.WeightedTangle
open Skein.TangleCategory (Frame support pullFrame)
open Skein.Cylinder (PlacementPiecewiseSmooth)

open Skein.FramedCurve (pushFrame PushesFrame zero_of_off supp_join)

lemma eventuallyEq_of_agree_on_support {n} {A : OpenManifold n} {w v : Frame A} {x}
    (h : RegularFrameAt A v x) (g : RegularFrameAt A w x)
    (eq : ∀ y, y ∈ Skein.TangleCategory.support v → v y = w y)
    (hx : x ∈ Skein.TangleCategory.support v) : v =ᶠ[𝓝 x] w := by
  have incl : Skein.TangleCategory.support v ⊆ Skein.TangleCategory.support w :=
    fun _ e z => e ((eq _ e).trans z)
  obtain ⟨f, sf, rf⟩ := h
  obtain ⟨k, sk, rk⟩ := g
  obtain ⟨sur, df⟩ := rf.self_of_nhds.2 hx
  obtain ⟨-, dk⟩ := rk.self_of_nhds.2 (incl hx)
  obtain ⟨p, u⟩ := sf.split (df.symm ▸ sur)
  have sp : SmoothAt A (Skein.TangleCategory.Euclidean (n-2)) p x := smoothAt_fst.comp u.smoothAt
  have b := u.bij
  rw [sp.d_pair sf, df, eq x hx] at b
  have t := (sp.pair sk).localDiffeoAt (by rwa [sp.d_pair sk, dk])
  have ct : Tendsto (fun y => (p y, (0 : Plane))) (𝓝 x) (𝓝 (p x, f x)) := by
    rw [rf.self_of_nhds.1.mpr hx]
    exact (sp.continuous.tendsto.prodMk_nhds tendsto_const_nhds)

  obtain ⟨S, o, i⟩ := t.inj
  have ctr := u.tendsto_inv.comp ct
  filter_upwards [rk, o, ctr.eventually ((rf.and rk).and (eventually_mem_set.mpr o)),
      ct.eventually u.right] with y ky yS ⟨⟨fz, kz⟩, zS⟩ ez
  by_cases hy : y ∈ Skein.TangleCategory.support w
  · have hz := fz.1.mp (congrArg Prod.snd ez)
    have ep := congrArg Prod.fst ez
    have e := i zS yS (Prod.ext ep
      ((kz.1.mpr (incl hz)).trans (ky.1.mpr hy).symm))
    exact eq y (e ▸ hz)
  exact (zero_of_off (fun h => hy (incl h))).trans (zero_of_off hy).symm

lemma regularAt_of_sum {n} {A : OpenManifold n} {w v : Frame A} {x}
    (d : Disjoint (Skein.TangleCategory.support w) (Skein.TangleCategory.support v)) (h : RegularFrameAt A (w+v) x)
    (k : RegularFrameAt A v x) : RegularFrameAt A w x := by
  by_cases hx : x ∈ Skein.TangleCategory.support v
  · have eq y (e : y ∈ Skein.TangleCategory.support v) : v y = (w+v) y := by
      rw [Pi.add_apply, zero_of_off (disjoint_right.mp d e), zero_add]
    exact regularFrameAt_zero.congr ((eventuallyEq_of_agree_on_support k h eq hx).mono fun _ e =>
      add_right_cancel ((zero_add _).trans e))
  exact h.congr ((k.off hx).mono fun _ e => by rw [Pi.add_apply, zero_of_off e, add_zero])

variable {I J K : Type} {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}

def liftWire {s : Skein.WeightedTangle.Boundary M} (a : DecoratedTangle s)
    (b : DecoratedTangle (emptyBoundary M)) (w : FrameField M)
    (e : frame a = w + frame b) (d : Disjoint (Skein.TangleCategory.support w) (Skein.TangleCategory.support (frame b))) :
      DecoratedTangle s :=
  unphasedDecoratedTangle s (ofRegularFrameAt (w := w)
    (fun x => regularAt_of_sum d (e ▸ regularFrameAt_tangle a.tangle x)
        (regularFrameAt_tangle b.tangle x))
    (by
      obtain ⟨u, r⟩ := a.tangle.collar
      obtain ⟨v, k⟩ := b.tangle.collar
      refine ⟨min u v, fun x i => ?_⟩
      have h := k x (lt_min_iff.mp i).2
      change Skein.TangleCategory.pullFrame (CollarDomain M) M.body.innerCollar (frame b) x =
        Skein.TangleCategory.pullFrame (CollarDomain M) Prod.fst (BoundaryFrame (emptyBoundary M)) x at h
      rw [emptyTangle_boundaryFrame, pullFrame_zero] at h
      have y := r x (lt_min_iff.mp i).1
      change Skein.TangleCategory.pullFrame _ _ (frame a) _ = _ at y
      rw [e] at y
      change pullFrame (CollarDomain M) M.body.innerCollar w x +
        pullFrame (CollarDomain M) M.body.innerCollar (frame b) x = _ at y
      exact (by simpa only [h, Pi.zero_apply, add_zero] using y))
    (by
      have k := a.tangle.relCompact.2
      change IsCompact (closure (M.interiorInclusion '' Skein.TangleCategory.support (frame a))) at k
      rw [e, supp_join d] at k
      exact ⟨_, k, (image_mono subset_union_left).trans subset_closure⟩))

def RealizableWire (s : Skein.WeightedTangle.Site M) (w : Profile M) :=
  ∃ a : ColoredTangle s, a.profile = w

def vacuumWire (v : ColoredTangle (vac M)) (c : ℝ) : DecoratedTangle (emptyBoundary M) :=
  changeBoundary (v.fiber c) (congrArg BoundaryFrame (vac_cl _ _))

def ColorwiseDisjoint (w v : Profile M) : Prop :=
  ∀ c, Disjoint (Skein.TangleCategory.support (w c)) (Skein.TangleCategory.support (v c))

def mergeWires {s : Skein.WeightedTangle.Site M} (a : ColoredTangle s) (b : ColoredTangle (vac M))
    (sep : ColorwiseDisjoint a.profile b.profile) :
    ColoredTangle s where
  fiber c := BinaryFunctor.join (a.fiber c) (vacuumWire b c) (sep c)
  finiteWeights := by
    change ∀ᶠ c in cofinite, a.profile c + b.profile c = 0
    filter_upwards [eventually_zero a.finiteWeights, eventually_zero b.finiteWeights] with c h g
    change a.profile c = 0 at h
    change b.profile c = 0 at g
    rw [h, g, add_zero]

lemma mergeWires_smoothFamily {s : P → Skein.WeightedTangle.Site M} {a : ∀ p, ColoredTangle (s p)}
    {b : P → ColoredTangle (vac M)}
    (A : ColoredTanglePlot a) (B : ColoredTanglePlot b) (sep : ∀ p, ColorwiseDisjoint (a p).profile
        (b p).profile) :
    ColoredTanglePlot (fun p => mergeWires (a p) (b p) (sep p)) := by
  refine ⟨fun c => BinaryFunctor.join_plot (b := fun p => vacuumWire (b p) c) (fun p => sep p c)
      (A.1 c) (changeBoundary_plot (B.1 c) (fun _ => congrArg BoundaryFrame (vac_cl _ c))), ?_⟩
  change ∀ᶠ c in cofinite, (fun p => (a p).profile c + (b p).profile c) = 0
  filter_upwards [A.2.zero, B.2.zero] with c h g
  funext p
  rw [h p, g p, add_zero]; rfl

lemma realizableWire_merge {s : Skein.WeightedTangle.Site M} {w v : Profile M}
    (h : RealizableWire (vac M) v)
    (sep : ColorwiseDisjoint w v) : RealizableWire s (w+v) ↔ RealizableWire s w := by
  obtain ⟨b, rfl⟩ := h

  constructor
  · rintro ⟨c, e⟩
    refine ⟨⟨fun i => liftWire (c.fiber i) (vacuumWire b i) (w i) (congrFun e i) (sep i), ?_⟩, rfl⟩
    change ∀ᶠ i in cofinite, w i = 0
    filter_upwards [eventually_zero c.finiteWeights, eventually_zero b.finiteWeights] with i g f
    change c.profile i = 0 at g
    change b.profile i = 0 at f
    rwa [e, Pi.add_apply, f, add_zero] at g
  · rintro ⟨a, rfl⟩
    exact ⟨mergeWires a b sep, rfl⟩

structure Partition (i : I → K) (j : J → K) : Prop where
  left : Injective i
  right : Injective j
  disjoint (x y) : i x ≠ j y
  cover (k) : k ∈ range i ∨ k ∈ range j

variable {i : I → K} {j : J → K}

lemma Partition.symm (h : Partition i j) : Partition j i :=
  ⟨h.right, h.left, fun _ _ => (h.disjoint _ _).symm, fun k => (h.cover k).symm⟩

lemma Partition.bijective (h : Partition i j) : Bijective (Sum.elim i j) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (h.left e)
    · exact (h.disjoint _ _ e).elim
    · exact (h.disjoint _ _ e.symm).elim

    · exact congrArg Sum.inr (h.right e)
  · intro k
    rcases h.cover k with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr x, rfl⟩

lemma Partition.finsum {V} [AddCommMonoid V] [Finite K] (h : Partition i j) (f : K → V) :
    ∑ᶠ k, f k = ∑ᶠ x, f (i x) + ∑ᶠ y, f (j y) := by
  let := Fintype.ofFinite K
  let := Fintype.ofInjective i h.left
  let := Fintype.ofInjective j h.right
  simp only [finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h.bijective), Fintype.sum_sum_type]
  rfl

variable {L : K → Manifold.Collars.CollaredPiece 2}

structure RawDiagram (L : K → Manifold.Collars.CollaredPiece 2)
    (M : Manifold.Collars.CollaredPiece 2) where
  e : Slots L M
  w : Profile M

namespace RawDiagram
variable {a : RawDiagram L M}

lemma ext {b : RawDiagram L M} (h : a.e = b.e) (g : a.w = b.w) : a = b := by
  cases a; cases b; cases h; cases g; rfl

def framedSupport (a : RawDiagram L M) : FramedSupport M := ⟨slotImages a.e, a.w⟩

lemma hole (a : RawDiagram L M) (k) (x) : (a.e k).f x ∈ a.framedSupport.hole :=
  mem_iUnion.mpr ⟨_, _, rfl⟩

structure Clean (a : RawDiagram L M) : Prop where
  apart : Pairwise fun k l => Disjoint (range (a.e k).f) (range (a.e l).f)
  erased (c k x) : a.w c ((a.e k).f x) = 0
  big : NondegenerateInputs L M

def fill (a : RawDiagram L M) (z : ∀ k, Profile (L k)) : Profile M :=
  fun c => a.w c + ∑ᶠ k, pushFrame (a.e k) (z k c)

variable {t : ∀ k, Skein.WeightedTangle.Site (L k)} {s : Skein.WeightedTangle.Site M}
variable [Finite K]

lemma fill_ext (a : RawDiagram L M) (z) (c) {y} (h : y ∉ a.framedSupport.hole) :
    a.fill z c y = a.w c y := by
  let := Fintype.ofFinite K
  have hv (k) := (PushesFrame.canonical (a.e k) (z k c)).off y
    (fun r => h (mem_iUnion.mpr ⟨k, r⟩))
  simp [fill, finsum_eq_sum_of_fintype, Finset.sum_apply, hv]

lemma fill_reducedSupport (a : RawDiagram L M) (z) :
    (RawSupport.reducedSupport (⟨∅, a.fill z⟩ : FramedSupport M)) ≤
      a.framedSupport.reducedSupport := by
  refine ⟨?_, ?_⟩
  · rintro y (r|⟨c,k,r⟩)
    · exact (show False from r).elim
    by_cases h : y ∈ a.framedSupport.hole
    · exact .inl h
    exact .inr ⟨_, k, fun e => r ((a.fill_ext z c h).trans e)⟩
  · rintro y (r|⟨-,r⟩)
    · by_cases h : y ∈ a.framedSupport.hole
      · exact RawSupport.hole_reducedSupport h
      exact .inl fun e => r ((a.fill_ext z 0 h).trans e)
    change y ∈ closure ∅ at r
    rw [closure_empty] at r
    exact r.elim

lemma fill_separated {L' : I → Manifold.Collars.CollaredPiece 2} [Finite I] {b : RawDiagram L' M}
    (h : Separated a.framedSupport.reducedSupport b.framedSupport.reducedSupport) (x y) :
    ColorwiseDisjoint (a.fill x) (b.fill y) :=
  fun c => disjoint_left.mpr fun _ r e =>
    e ((h.mono (a.fill_reducedSupport _) (b.fill_reducedSupport _)).hit (c := c) r)

lemma Clean.fill_at (h : Clean a) (z) (c k x) :
    a.fill z c ((a.e k).f x) = pushFrame (a.e k) (z k c) ((a.e k).f x) := by
  let := Fintype.ofFinite K
  rw [fill, Pi.add_apply, h.erased, zero_add, finsum_eq_sum_of_fintype, Finset.sum_apply,
    Finset.sum_eq_single k]
  · intro l _ n
    exact (PushesFrame.canonical ..).off _ (disjoint_right.mp (h.apart n) ⟨_, rfl⟩)
  · simp

lemma Clean.fill_read (h : Clean a) (z) (c k) :
    Skein.TangleCategory.pullFrame _ (a.e k).f (a.fill z c) = z k c := by
  refine .trans ?_ (PushesFrame.canonical (a.e k) _).back'
  funext x
  unfold Skein.TangleCategory.pullFrame
  rw [h.fill_at]

end RawDiagram

variable {t : ∀ k, Skein.WeightedTangle.Site (L k)} {s : Skein.WeightedTangle.Site M}

def rawDiagram (a : ColoredOp t s) : RawDiagram L M := ⟨a.placements, a.profile⟩

lemma clean (a : ColoredOp t s) : (rawDiagram a).Clean where
  apart := by simpa only [ColoredOp.placements_eq,rawDiagram] using (a.fiber 0).disjoint_ranges
  erased c _ _ := a.erased c (a.occupy _ _)
  big := a.nondegenerateInputs

lemma fill_motion [Finite K] (a : ColoredOp t s) (z : ∀ k, ColoredTangle (t k)) :
    (rawDiagram a).fill (fun k => (z k).profile) = (a.regularOp z).profile := by
  funext c y
  rcases a.orOuter y with r|⟨k,x,rfl⟩
  · exact ((rawDiagram a).fill_ext _ c r).trans (a.exterior z c r).symm
  exact (a.localDiffeoAt k x).cancel.mp (congrFun (((clean a).fill_read _ c k).trans
    (a.see k z c).symm) x)

def Realizable (t : ∀ k, Skein.WeightedTangle.Site (L k)) (s : Skein.WeightedTangle.Site M)
    (a : RawDiagram L M) :=
  ∃ d : ColoredOp t s, rawDiagram d = a

lemma realizable_iff [Finite K] {a : RawDiagram L M} (x : ∀ k, ColoredTangle (t k)) :
    Realizable t s a ↔ a.Clean ∧ RealizableWire s (a.fill (fun k => (x k).profile)) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨clean d, d.regularOp x, (fill_motion _ _).symm⟩
  rintro ⟨h, z, e⟩
  let g : Sample t s := ⟨a.e, h.apart, h.big, x, z,
    fun k c => by rw [e,h.fill_read]⟩
  refine ⟨g.coloredOp, RawDiagram.ext rfl ?_⟩
  funext c y
  change (Exterior a.e).indicator (z.profile c) y = _
  rw [e]
  by_cases r : y ∈ Exterior a.e
  · exact (indicator_of_mem r _).trans (a.fill_ext _ c r)
  rw [indicator_of_notMem r]
  obtain ⟨k, _, rfl⟩ := mem_iUnion.mp (not_not.mp r)
  exact (h.erased ..).symm

structure Decomposition (i : I → K) (j : J → K) (a : RawDiagram (L ∘ i) M)
    (b : RawDiagram (L ∘ j) M) (c : RawDiagram L M) : Prop where
  partition : Partition i j
  left (x) : c.e (i x) = a.e x
  right (y) : c.e (j y) = b.e y
  sum : c.w = a.w + b.w

namespace Decomposition

variable {a : RawDiagram (L ∘ i) M} {b : RawDiagram (L ∘ j) M} {c : RawDiagram L M}
  (p : Decomposition i j a b c)
include p

lemma symm : Decomposition j i b a c :=
  ⟨p.partition.symm, p.right, p.left, p.sum.trans (add_comm ..)⟩

lemma sub : a.framedSupport.hole ⊆ c.framedSupport.hole := by
  rintro y hy
  obtain ⟨x, z, rfl⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨i x, z, by rw [p.left]⟩

lemma framedSupport : c.framedSupport = a.framedSupport + b.framedSupport := by
  refine RawSupport.ext (Subset.antisymm ?_ (union_subset p.sub p.symm.sub)) p.sum
  intro y hy
  obtain ⟨k, z, rfl⟩ := mem_iUnion.mp hy
  rcases p.partition.cover k with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [p.left]
    exact .inl (a.hole _ _)
  rw [p.right]
  exact .inr (b.hole _ _)

lemma fill [Finite K] (z : ∀ k, Profile (L k)) :
    c.fill z = a.fill (fun x => z (i x)) + b.fill (fun y => z (j y)) := by
  funext h
  simp_rw [Pi.add_apply, RawDiagram.fill, p.sum, Pi.add_apply]
  rw [p.partition.finsum, add_add_add_comm]
  simp_rw [p.left, p.right]

variable (sep : Separated a.framedSupport.reducedSupport b.framedSupport.reducedSupport)
include sep

lemma unchanged (d) (y) (hy : y ∈ a.framedSupport.hole) : c.w d y = a.w d y := by
  have r : b.w d y = 0 := RawSupport.miss (sep.hole hy) _
  rw [p.sum, Pi.add_apply, Pi.add_apply, r, add_zero]

variable (ne : Nonempty M.inside.X)
include ne

lemma part_clean (h : c.Clean) : a.Clean where
  apart := by
    intro x y n
    simpa only [p.left] using h.apart (p.partition.left.ne n)
  erased d k x := by
    rw [← p.unchanged sep d _ (a.hole _ _)]
    simpa only [p.left] using h.erased d (i k) x
  big x := .inl ((h.big (i x)).resolve_right fun r => r.1.false ne.some)

lemma whole_clean (h : a.Clean) (g : b.Clean) : c.Clean := by
  have d : Disjoint a.framedSupport.hole b.framedSupport.hole :=
    sep.high.mono RawSupport.hole_nonblackSupport RawSupport.hole_nonblackSupport
  have d' (x y) : Disjoint (range (c.e (i x)).f) (range (c.e (j y)).f) := by
    rw [p.left, p.right]
    exact d.mono (fun _ r => mem_iUnion.mpr ⟨x, r⟩) (fun _ r => mem_iUnion.mpr ⟨y, r⟩)
  constructor
  · intro k l u
    rcases p.partition.cover k with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases p.partition.cover l with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [p.left, p.left]
      exact h.apart (ne_of_apply_ne _ u)
    · exact d' x y
    · exact (d' y x).symm
    · rw [p.right, p.right]
      exact g.apart (ne_of_apply_ne _ u)
  · intro e k z
    rcases p.partition.cover k with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [p.left, p.unchanged sep _ _ (a.hole _ _)]
      exact h.erased e x z

    · rw [p.right, p.symm.unchanged sep.symm _ _ (b.hole _ _)]
      exact g.erased e x z
  · intro k
    rcases p.partition.cover k with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ((h.big x).resolve_right fun r => r.1.false ne.some)
    exact .inl ((g.big x).resolve_right fun r => r.1.false ne.some)

lemma realizable [Finite I] [Finite J] [Finite K]
    (good : Realizable (fun y => t (j y)) (vac M) b) :
    Realizable t s c ↔ Realizable (fun x => t (i x)) s a := by
  let g k := (t k).exists_regularTangle.some.toColoredTangle
  obtain ⟨gb, h⟩ := (realizable_iff (fun y => g (j y))).mp good
  rw [realizable_iff g, realizable_iff (fun x => g (i x)), p.fill,
    realizableWire_merge h (RawDiagram.fill_separated sep _ _)]
  exact and_congr_left' ⟨p.part_clean sep ne, fun u => p.whole_clean sep ne u gb⟩

end Decomposition

end Sweep

end

end OAI.Geometry.ExoticSphere
