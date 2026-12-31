module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Retain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Through a microscope

Charts (`Objective`) for comparing an ultrasequence of scenes as we approach birth.
The charts will be centered along the would-be Cauchy horizon. They need not work in a
uniform two-sided box: we specify their `cell`, the pre footprint, and ask for convergence
of geometry there. We also support charts ending or starting on a seam, to handle the
several coordinate systems along the way.

The argument will follow a weakly trapped set `K` to arbitrarily deep places.
We track its accumulation points through the objective. The visibility part of the
proof says that `K` can't chronologically hit any **winning generator**. These generators
will serve to check the `Clear` criterion.

Throughout:

* `ℕ` indexes an arbitrary sequence restricted further by a fixed nonprincipal ultrafilter.
* When using an anchor (for the macroscopic comparisons), index 0 supplies the limiting
  geometry. We may use empty `K` there.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching

abbrev lens : Ultrafilter ℕ := hyperfilter ℕ
abbrev beam : Filter ℕ := lens

/-- Through the chart, we see points limiting along the ultrafilter.
In particular limit specks (`trace o.speck`) are `K`-cluster points,
not necessarily coming from `K` of any anchor geometry. -/
abbrev trace (s : ℕ → Set (V 4)) : Set (V 4) :=
  Barrier.cluster lens s

set_option genSizeOf false
set_option genInjectivity false

structure Film where
  S : ℕ → Scene
  K : (i : ℕ) → Set (S i).N

/-- Facts about a sequence of hypothetical weak traps, and a solution at birth. -/
structure Film.Valid (F : Film) : Prop where
  retain (i) : (F.S i).Retain
  sub (i) : F.K i ⊆ (F.S i).R
  compact (i) : IsCompact (F.K i)
  weak (i) : Barrier.Weak (F.S i).g (F.K i)

def Film.Spoiled (F : Film) (i : ℕ) : Set (F.S i).N :=
  (F.S i).h.chronFuture (F.S i).A (F.K i)

structure Objective (F : Film) where
  cell : ℕ → Set (V 4)
  e : (i : ℕ) → V 4 → (F.S i).N

/-- Cone convergence and metric jet convergence at moving points. -/
def Tracks (G : ℕ → Lor (flat 4)) (y : ℕ → V 4) (g : Lor (flat 4)) (x : V 4) : Prop :=
  Tendsto (fun i => (G i).cone (y i)) beam (𝓝 (g.cone x)) ∧
    TendsJet 1 beam (fun i => (G i).mat) y g.mat x

namespace Objective
variable {F : Film} (o : Objective F)

def pre (i : ℕ) : Set (V 4) := o.cell i ∩ o.e i ⁻¹' (F.S i).R
def mark (i : ℕ) : Set (V 4) := o.cell i \ o.e i ⁻¹' (F.S i).R
def speck (i : ℕ) : Set (V 4) := o.cell i ∩ o.e i ⁻¹' F.K i
def stain (i : ℕ) : Set (V 4) := o.mark i ∩ o.e i ⁻¹' F.Spoiled i
def clean (i : ℕ) : Set (V 4) := o.mark i \ o.e i ⁻¹' F.Spoiled i

def met (i : ℕ) : Lor (flat 4) := (F.S i).g.pullback (flat 4) (o.e i)

/-- Local geometry of the chart at each point of the footprint, including edge points. -/
structure Good (side : Set (V 4)) (i : ℕ) (x : V 4) : Prop where
  here : x ∈ o.cell i
  side_mem : x ∈ side
  dense : x ∈ closure (o.pre i)
  nbd : o.e i x ∈ (F.S i).R → o.cell i ∈ 𝓝[side] x
  maps : o.e i x ∈ (F.S i).A ∩ (F.S i).W
  cd : CdAt (flat 4) (F.S i).N 2 (o.e i) x
  det : (jac (flat 4) (F.S i).N (o.e i) x).det ≠ 0

/-- Even for moving points of the cell closure; this gives us
uniform local closedness. The side is fixed in chart coordinates. -/
def Fits (x : V 4) (side : Set (V 4)) : Prop :=
  ∀ y, Tendsto y beam (𝓝 x) →
    (∀ᶠ i in beam, y i ∈ closure (o.cell i)) →
    ∀ᶠ i in beam, o.Good side i (y i)

/-- Convergence towards the anchor along the cells. -/
def Converges (x : V 4) : Prop :=
  ∀ y, Tendsto y beam (𝓝 x) → (∀ᶠ i in beam, y i ∈ o.cell i) →
    Tracks o.met y (o.met 0) x

/-- Every limit of markers is also a limit of markers clean of chronological influence.
This is a statement on a neighborhood, not just at the center. -/
def Clear (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ trace o.mark → y ∈ trace o.clean

/-- The condition we check along macroscopic pieces of the horizon. -/
structure Focused (x : V 4) (side : Set (V 4)) : Prop where
  fits : o.Fits x side
  center : x ∈ trace o.mark
  anchor : o.Good side 0 x
  zero : x ∈ o.mark 0
  conv : o.Converges x
  clear : o.Clear x

end Objective

/-!
## Diagonalizing in the observation index
-/

variable {X : Type*}

/-- Choose witnesses along the ultrafilter. -/
lemma select {P : ℕ → X → Prop} (h : ∀ᶠ i in beam, ∃ x, P i x) :
    ∃ y : ℕ → X, ∀ᶠ i in beam, P i (y i) := by
  obtain ⟨_, x, _⟩ := h.exists
  have : Nonempty X := ⟨x⟩
  choose! y hy using (show ∀ i, (∃ x, P i x) → ∃ x, P i x from fun _ => id)
  exact ⟨y, h.mono hy⟩

private lemma beam_eventually {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ i in beam, p i := Nat.hyperfilter_le_atTop h

private lemma blend {Q : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in beam, Q i n) :
    ∃ m : ℕ → ℕ, Tendsto m beam atTop ∧ ∀ᶠ i in beam, Q i (m i) := by
  classical
  refine ⟨fun i => Nat.findGreatest (Q i) i, tendsto_atTop.2 fun n => ?_, ?_⟩
  · exact ((beam_eventually (eventually_ge_atTop n)).and (h n)).mono fun _ ⟨le, hn⟩ =>
      Nat.le_findGreatest le hn
  · exact (h 0).mono fun _ => Nat.findGreatest_spec (Nat.zero_le _)

/-- Witness approximations suffice along the ultrafilter. -/
lemma select_near {l : Filter X} [l.IsCountablyGenerated] {P : ℕ → X → Prop}
    (h : ∀ U ∈ l, ∀ᶠ i in beam, ∃ x ∈ U, P i x) :
    ∃ y : ℕ → X, Tendsto y beam l ∧ ∀ᶠ i in beam, P i (y i) := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  obtain ⟨m, hm, hs⟩ := blend (fun n => h (U n) (hU.mem n))
  obtain ⟨y, hy⟩ := select hs
  refine ⟨y, fun _ hV => ?_, hy.mono fun _ => And.right⟩
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
  exact ((hm.eventually (eventually_ge_atTop n)).and hy).mono fun _ ⟨le, hy⟩ =>
    hn (hU.antitone le hy.1)

/-- Uniformize assertions tested along moving points. -/
lemma uniform {l : Filter X} [l.IsCountablyGenerated] {P : ℕ → X → Prop}
    (h : ∀ y, Tendsto y beam l → ∀ᶠ i in beam, P i (y i)) :
    ∃ U ∈ l, ∀ᶠ i in beam, ∀ x ∈ U, P i x := by
  by_contra! hn
  obtain ⟨y, hy, hny⟩ := select_near (P := fun i x => ¬ P i x) hn
  obtain ⟨_, hno, hyes⟩ := (hny.and (h y hy)).exists
  exact hno hyes

lemma isClosed_trace (s : ℕ → Set (V 4)) : IsClosed (trace s) := by
  refine isClosed_iff_frequently.mpr fun x hx => select_near fun U hU => ?_
  obtain ⟨_, ⟨y, hy, hym⟩, hyU⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hU)).exists
  exact ((hy.eventually hyU).and hym).mono fun i h => ⟨y i, h⟩

lemma beam_limit [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {u : ℕ → X} (hu : ∀ᶠ i in beam, u i ∈ K) :
    ∃ x ∈ K, Tendsto u beam (𝓝 x) :=
  hk.ultrafilter_le_nhds' (lens.map u) hu

/-!
## Varying angle

For the clean-marker criterion it's convenient to spell out
that the direction sphere has no isolated points. We use connectedness.
-/

lemma frequently_angle {m : V 3} (hm : rad m = 1) :
    ∃ᶠ n in 𝓝 m, n ≠ m ∧ rad n = 1 := by
  have ne {n : V 3} (h : rad n = 1) : n ≠ 0 := rad_pos_iff.mp (h.symm ▸ one_pos)
  let A := {n : V 3 | rad n = 1}
  have img : dir '' {0}ᶜ = A :=
    Subset.antisymm (image_subset_iff.mpr (fun _ h => rad_dir h))
      (fun n h => ⟨n, ne h, dir_eq h⟩)
  have hr : 1 < Module.rank ℝ (V 3) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Module.finrank_fin_fun]; decide)
  have conn : IsPreconnected A :=
    img ▸ (isConnected_compl_singleton_of_one_lt_rank hr 0).isPreconnected.image _
      (fun _ h => (differentiableAt_dir h).continuousAt.continuousWithinAt)
  have nt : A.Nontrivial :=
    ⟨-m, (rad_neg _).trans hm, m, hm, neg_ne_self.mpr (ne hm)⟩
  exact accPt_iff_frequently.mp (conn.preperfect_of_nontrivial nt m hm)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
