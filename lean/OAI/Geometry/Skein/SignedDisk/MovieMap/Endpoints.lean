import OAI.Geometry.Skein.SignedDisk.MovieMap.Rescaling

/-!
Ordered planar ends and collars describe the boundary of a tangle in the disk.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

def openDisk : Set TransversePlane := {p | p.1^2 + p.2^2 < 1}

lemma openDisk_open : IsOpen openDisk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

def Blackboard (f : TransversePlane →L[ℝ] TransversePlane) := 0 < (f (0, 1)).1 ∧ (f (0, 1)).2 = 0

structure Boundary where
  boundary : OrientedBoundary
  ends : Ends boundary
  hasBlackboardEnds : ∀ v ∈ support ends.field, Blackboard (ends.field v)
  inDisk : support ends.field ⊆ openDisk

@[ext] structure BasedTangle (p q : Boundary) extends Tangle p.boundary q.boundary where
  lhs : toTangle.leftEnd = p.ends.field
  rhs : toTangle.rightEnd = q.ends.field
  inDisk : MapsTo Prod.snd (support field) openDisk

variable {p q : Boundary}

@[ext] structure BasedMovie (X Y : BasedTangle p q) extends Movie X.toTangle Y.toTangle where
  lhs : toMovie.leftEdge = productRegion p.ends.field
  rhs : toMovie.rightEdge = productRegion q.ends.field
  inDisk : MapsTo (fun p => p.2.2) (support field) openDisk

@[ext] structure BasedIsotopy (X Y : BasedTangle p q) extends BasedMovie X Y where
  transverseSlices : TransverseSlices field

variable {X Y : BasedTangle p q}

def BasedIsotopy.isotopy (m : BasedIsotopy X Y) : Isotopy X.toTangle Y.toTangle :=
  ⟨m.toMovie, m.transverseSlices⟩

abbrev BasedTangle.plot (p' : J → BasedTangle p q) :=
  Tangle.IsFamily (fun i => (p' i).toTangle)

/-- Connected by motion. -/
def Isotopic (X Y : BasedTangle p q) := Nonempty (BasedIsotopy X Y)

@[ext] structure DiskPlacement extends PlanarRescaling where
  scales : y.radius = z.radius
  inDisk : MapsTo toPlanarRescaling.atQ openDisk openDisk

@[ext] structure OrderedPlacements where
  low : DiskPlacement
  high : DiskPlacement
  apart : ∀ u ∈ openDisk, ∀ v ∈ openDisk, (low.atQ u).1 < (high.atQ v).1

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

namespace Ends

variable (x : Ends A)

lemma injective : Injective x.pts := fun _ _ e =>
  x.increasing.injective (congrArg Prod.fst e)

def frameAt (i : Fin A.n) := x.field (x.pts i)

lemma identify {p : Fin A.n → TransversePlane}
    (h : StrictMono (fun i => (p i).1)) (m : ∀ i, p i ∈ support x.field) :
    x.pts = p := by
  have k : Injective p := fun _ _ e => h.injective (congrArg Prod.fst e)
  have e : range p = range x.pts :=
    eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => x.marked ▸ m i)
      (by rw [ncard_range_of_injective x.injective, ncard_range_of_injective k])
      (finite_range _)
  apply List.ofFn_injective
  refine List.Perm.eq_of_pairwise (le := fun a b : TransversePlane => a.1 < b.1)
    (fun _ _ _ _ a b => (lt_asymm a b).elim)
    (List.pairwise_ofFn.mpr x.increasing) (List.pairwise_ofFn.mpr h) ?_
  exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr x.injective)
    (List.nodup_ofFn.mpr k)).mpr (by
      intro i; rw [List.mem_ofFn, List.mem_ofFn]; exact Set.ext_iff.mp e.symm i)

lemma via_frameAt {x y : Ends A} (p : x.pts = y.pts) (q : x.frameAt = y.frameAt) : x = y := by
  apply Ends.ext; funext v
  by_cases m : v ∈ range x.pts
  · obtain ⟨i, rfl⟩ := m
    calc x.field _ = y.field (y.pts i) := congrFun q i
         _ = _ := by rw [p]

  · rw [off_support.mp (show v ∉ support x.field by rw [x.marked]; exact m), off_support.mp (show v ∉ support y.field by rw [y.marked, ←p]; exact m)]

namespace plot

variable [CompleteSpace J] {u : J → Ends A}

lemma regularAtBranch (h : plot u) (j : J) (v : TransversePlane) (m : v ∈ support (u j).field) :
    ∃ p : J → TransversePlane, p j = v ∧ ContDiffAt ℝ ∞ p j ∧ ∀ᶠ i in 𝓝 j, p i ∈
      support (u i).field := by
  obtain ⟨f, d, z, e⟩ := (h.regularFamily j v).form m
  have a := d.self_of_nhds
  have H : (fderiv ℝ f (j, v) ∘L .inr ℝ J TransversePlane).IsInvertible := by
    rw [← fiberDeriv_eq (a.differentiableAt (by simp)), e.self_of_nhds m]
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr ((u j).ker m))
      (LinearMap.range_eq_top.mpr ((u j).edge.rank m)), rfl⟩
  let p := a.implicitFunction (by simp) H
  have b : p j = v := a.implicitFunction_apply_self (by simp) H
  have c : ContDiffAt ℝ ∞ p j := a.contDiffAt_implicitFunction (by simp) H
  have w : Tendsto (fun i => (i, p i)) (𝓝 j) (𝓝 (j, v)) := by
    rw [← b]
    exact tendsto_id.prodMk_nhds c.continuousAt
  exact ⟨p, b, c, (w.eventually (z.and
    (a.eventually_apply_eq_iff_implicitFunction (by simp) H))).mono fun _ l =>
      l.1.mpr ((l.2.mpr rfl).trans (z.self_of_nhds.mp m))⟩

lemma pts (h : plot u) (k) : ContDiff ℝ ∞ (fun j => (u j).pts k) := by
  apply contDiff_iff_contDiffAt.mpr; intro j
  choose p q d m using fun k => regularAtBranch h j _ ((u j).support_pt k)
  have r : ∀ᶠ i in 𝓝 j, ∀ a b, a < b → (p a i).1 < (p b i).1 := by
    simp only [eventually_all]
    intro a b lt
    exact (d a).continuousAt.fst.eventually_lt (d b).continuousAt.fst
      (by rw [q, q]; exact (u j).increasing lt)
  apply (d k).congr_of_eventuallyEq
  filter_upwards [eventually_all.mpr m, r] with i h₁ h₂
  exact congrFun ((u i).identify (p := fun l => p l i) (fun _ _ => h₂ _ _) h₁) k

lemma frameAt (h : plot u) (k) : ContDiff ℝ ∞ (fun j => (u j).frameAt k) := by
  apply contDiff_iff_contDiffAt.mpr; intro j
  obtain ⟨f, d, z, e⟩ := (h.regularFamily j ((u j).pts k)).form ((u j).support_pt k)
  apply (ContDiffAt.fderiv (f := fun j x => f (j, x))
    d.self_of_nhds (plot.pts h k).contDiffAt (by simp)).congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds
    (show Tendsto (fun l => (u l).pts k) (𝓝 j) _ from (plot.pts h k).continuous.continuousAt)).eventually e]
    with i hi
  exact (hi ((u i).support_pt k)).symm

end plot

end Ends

lemma HasBoundary.unique {s : ConormalField TransversePlane} (h : HasBoundary s A)
    (k : HasBoundary s B) :
    A = B := by
  let x : Ends A := ⟨s, h⟩
  let y : Ends B := ⟨s, k⟩
  have e : A.n = B.n := by
    have l : range x.pts = range y.pts := x.marked.symm.trans y.marked
    simpa [ncard_range_of_injective x.injective, ncard_range_of_injective y.injective]
      using congrArg Set.ncard l
  obtain ⟨n, a⟩ := A
  obtain ⟨m, b⟩ := B
  change n = m at e; subst m
  congr
  funext i
  have c := x.identify y.increasing y.support_pt
  have u := x.char i; have v := y.char i
  rw [c] at u
  change if a i then 0 < (s (y.pts i)).toLinearMap.det else (s (y.pts i)).toLinearMap.det < 0 at u
  change if b i then 0 < (s (y.pts i)).toLinearMap.det else (s (y.pts i)).toLinearMap.det < 0 at v
  split at u <;> split at v
  · simp_all
  · exact (lt_asymm u v).elim
  · exact (lt_asymm u v).elim
  · simp_all

namespace Boundary

abbrev s (p : Boundary) := p.ends.field

variable {p q : Boundary}

@[ext] lemma ext (h : p.s = q.s) : p = q := by
  have g : p.boundary = q.boundary :=
    HasBoundary.unique p.ends.edge (show HasBoundary p.s q.boundary from h.symm ▸ q.ends.edge)
  cases p; cases q
  dsimp at g; cases g
  congr
  exact Ends.ext h

abbrev row (p : Boundary) := List.ofFn p.boundary.directions

lemma row_eq : p.row = q.row ↔ p.boundary = q.boundary := by
  refine ⟨?_, congrArg (fun a : OrientedBoundary => List.ofFn a.directions)⟩
  revert p q
  rintro ⟨⟨n, a⟩, _⟩ ⟨⟨m, b⟩, _⟩ e
  change List.ofFn a = List.ofFn b at e
  obtain rfl : n = m := by simpa using congrArg List.length e
  obtain rfl := List.ofFn_injective e; rfl

def empty : Boundary :=
  ⟨nil, .empty, fun _ m => (m rfl).elim, fun _ m => (m rfl).elim⟩

def endsOfBoundaryEq (p : Boundary) (e : p.boundary = A) : Ends A :=
  ⟨p.s, e ▸ p.ends.edge⟩

abbrev plot (p : J → Boundary) := BoundedFamily id (fun i => (p i).s)

end Boundary

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open MovieMap

variable {A B : OrientedBoundary} {p q : Boundary}

def EquivalentFrame (X Y : Tangle A B) : Prop :=
  MovieMap.support X.field = MovieMap.support Y.field ∧ ∀ p ∈ MovieMap.support X.field,
    ∃ L : TransversePlane →ₗ[ℝ] TransversePlane, 0 < L.det ∧ ∀ v, Y.field p v = L (X.field p v)

def InjectiveProjection (X : Tangle A B) : Prop :=
  InjOn (fun p : Space => (p.1, p.2.1)) (MovieMap.support X.field) ∧
    ∀ p ∈ MovieMap.support X.field, X.field p (0, 0, 1) ≠ 0

def Blackboard (X : Tangle A B) : Prop :=
  ∀ p ∈ MovieMap.support X.field, 0 < (X.field p (0, 0, 1)).1 ∧ (X.field p (0, 0, 1)).2 = 0

def PlanarFramed (X : Tangle A B) : Prop :=
  (∀ p ∈ MovieMap.support X.field, p.2.2 = 0) ∧ Generators.Blackboard X

lemma PlanarFramed.injectiveProjection {X : Tangle A B} (h : PlanarFramed X) :
    InjectiveProjection X := by
  refine ⟨?_, fun p hp e => ?_⟩
  · intro x hx y hy he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁
      (Prod.ext h₂ ((h.1 x hx).trans (h.1 y hy).symm))
  · have := (h.2 p hp).1; simp [e] at this

def PlanarFeet (p : Boundary) : Prop :=
  ∀ v ∈ MovieMap.support p.ends.field, v.2 = 0

/-- Compact strand system in the closed box. -/
def TangleSupport (X : Tangle A B) : Set Space :=
  MovieMap.support X.field ∩ Prod.fst ⁻¹' Icc (-1) 1

def leftEndpoint (X : Tangle A B) (i : Fin A.n) : TangleSupport X :=
  ⟨(-1, X.source.pts i),
    (X.tangleFamily.productEnds.end_hold false 0).mem.mpr (X.source.support_pt i),
    show (-1:ℝ) ∈ Icc (-1) 1 from left_mem_Icc.mpr (by norm_num)⟩

def rightEndpoint (X : Tangle A B) (i : Fin B.n) : TangleSupport X :=
  ⟨(1, X.target.pts i),
    (X.tangleFamily.productEnds.end_hold true 0).mem.mpr (X.target.support_pt i),
    show (1:ℝ) ∈ Icc (-1) 1 from right_mem_Icc.mpr (by norm_num)⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
