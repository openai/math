module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Normalize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.TrialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls.MarkerArgument
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jets

/-!
# Theorem: Smooth futures

See the manuscript ("Smooth futures"). This file
states the theorem in full, independently of how one obtained the
horizon crossing. We need no development, topology or Cauchy assumptions
beyond the explicit `Scene.Good`; we also generalize to a cosmological term.
`Future.Statement` has just what's needed for the principal theorems.
Here:

* `Simultaneous`: Hilbert cube and a common open full-measure set of launch
  parameters, scalar observation conclusions for every such observer.
* `Prescribes`: realization of records of curvature jets along any one observer.
* `Distinction` (see `Comparison`), used in both: countability, nonimmersion,
  chronology, maximal enlargement and selection conclusions, even across records.
* `Window`, also used in both: the observation assertions hold as well in any
  smooth enlargement, by `persists`.

## Input data statements

The theorem `SmoothFutures` works for *any* class of local Cauchy
experiments as in `TrialAPI` satisfying `Supplies`. For the local input
data conclusions in particular, **use the theorem for
`Zone.Experiment.concreteSet`**, which lays out exactly how our
observations are produced, as follows.

* Each patch is made independently by a local Cauchy experiment.
  `BoxLab`: normalize a box of the given extension via smooth chart
  and constant scaling, with M facing the negative depth side.
  Work in normalized coordinates.
* `Used`: per label we specify a local control; the final family metric
  restricted to this patch for this label is produced *exactly* by the
  solution for this control (undoing the normalization). One experiment
  per patch, fixed across labels. The patch used for gluing is typically
  much smaller than the box, and `Used` itself asserts
  no relation to observations. In `Simultaneous`, the patches cover
  the whole added region (thus all observations from each crossing
  to the end of its window). In `Prescribes` the assertion is on
  the prescription patch.
* `Used.continuous` gives continuous dependence of the control on the label
  (see `Controls.Space.tendsto_iff`: product topology in labels,
  smooth topology in control); we assert also affine dependence for the cube.
* `BoxLab.cert` for `concreteSet`: see `Trial`, `Experiment.Concrete`,
  `Stage.Run`. Pre-correction data are mother data plus the control
  (in our data variables; using a periodic extension—mother data
  are those of the given solution across the box; control is supported
  strictly inside that spatial box up to periodicity, on the nonnegative
  depth side). After a fixed constraint correction this gives the initial
  data of the solution, evolved in generalized harmonic gauge.
  The result is vacuum on the box. All of this concerns the local
  experiment; e.g. the final spacetime needn't include the input slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Along an observer -/

variable {N : Mfd 4}

/-- Parallel transport along the geodesic, as a matrix. -/
def Lor.haul (g : Lor N) (U : Set N) (p : Tangent N) : ℝ → Mat 4 4 :=
  Classical.epsilon fun b =>
    b 0 = 1 ∧ ∀ a, N.ParallelOn g.mat (g.pos U p) (fun t => b t *ᵥ a) (g.life U p)

namespace Future

/-- Orthonormal tetrad adapted to velocity p (columns). -/
def Tetrad (g : Lor N) (p : Tangent N) (b : Mat 4 4) : Prop :=
  pull (g.mat p.base) b = eta 4 ∧ b.col 0 = p.vec

/-- A ride has canonical parallel transport, on the full geodesic. -/
structure Carriage (g : Lor N) (U : Set N) (p : Tangent N) : Prop where
  init : g.haul U p 0 = 1
  parallel (v) : N.ParallelOn g.mat (g.pos U p) (fun t => g.haul U p t *ᵥ v) (g.life U p)
  frame {b} : Tetrad g p b → ∀ t ∈ g.life U p, Tetrad g (g.flow U p t) (g.haul U p t * b)
  rest {v} : Rest g p v → Axis ⟨N, g, U⟩ p (fun t => g.haul U p t *ᵥ v)
  unique {v} : N.ParallelOn g.mat (g.pos U p) v (g.life U p) →
    ∀ t ∈ g.life U p, v t = g.haul U p t *ᵥ v 0

/-- The tidal reading with initial axis v. Time runs from launch.
In vacuum with Λ this uses Riemann, differing from Weyl tidal reading on a unit
rest axis only by a fixed constant. -/
def tide (X : Region) (p : Tangent X.M) (v : V 4) : ℝ → ℝ :=
  reading X p (fun t => X.g.haul X.U p t *ᵥ v)

/-- Curvature jet readings in parallel frame (initial tetrad b). -/
def observe (m : ℕ) (X : Region) (p : Tangent X.M) (b : Mat 4 4)
    (t : ℝ) : Readings m :=
  curvatureJet m X.g (X.g.pos X.U p t) (X.g.haul X.U p t * b)

/-! ## Common setting for simultaneous and record conclusions -/

/-- Input. M open in reference extension P, H the part of the horizon
of interest (`H_*` of the manuscript), all on a common ambient manifold N.
-/
structure Scene where
  N : Mfd 4
  M : Set N
  P : Set N
  H : Set N
  g : Lor N
  Λ : ℝ

variable (S : Scene)

structure Scene.Basic : Prop where
  isOpen : IsOpen S.M
  subset : S.M ⊆ S.P
  horizon : S.H ⊆ S.P
  panels : S.g.Panels S.M S.H
  einstein : S.g.Einstein S.Λ ∞ S.P

structure Scene.Good : Prop extends S.Basic where
  connected : IsConnected S.M
  strong : S.g.StronglyCausal S.P
  witness : ∃ x ∈ S.M, S.g.kretsch x ≠ 8 * S.Λ ^ 2 / 3

def Scene.ref : Region := ⟨S.N, S.g, S.P⟩

/-- Observer crossing at T: unit timelike geodesic reaching H from M.
Only need the geodesic from *some* time inside M before crossing;
we always use such a launch. -/
structure Scene.Cross (p : Tangent S.N) (T : ℝ) : Prop where
  unit : S.g.UnitTime p
  pos : 0 < T
  lives : S.g.Lives S.P p T
  before : ∀ t ∈ Ico 0 T, S.g.pos S.P p t ∈ S.M
  atH : S.g.pos S.P p T ∈ S.H

/-- The extensions, on a common open set D. -/
structure Family (α : Type) where
  D : Set S.N
  g : α → Lor S.N

variable {S} {α : Type} (F : Family S α)

def Family.face : Set S.N := F.D ∩ frontier S.M

def Family.region (i : α) : Region := ⟨S.N, F.g i, F.D⟩

structure Family.Good : Prop where
  proper : S.M ⊂ F.D
  subset : F.D ⊆ S.P
  connected : IsConnected F.D
  nonempty : F.face.Nonempty
  sub : F.face ⊆ S.H
  einstein : ∀ i, (F.g i).Einstein S.Λ ∞ F.D
  agree : ∀ i, EqOn (F.g i).cone S.g.cone (S.M ∪ F.face)
  panels : ∀ i, (F.g i).Panels S.M F.face
  strong : ∀ i, (F.g i).StronglyCausal F.D
  past : ∀ i, (F.g i).PastSet F.D S.M
  horizon_eq : ∀ i A, S.g.Cauchy S.M A → (F.g i).horizon F.D A = F.face

/-- Persistence through one enlargement. The embedding f on D also marks the image
of M. There is no global no-return assertion; the post-crossing interval is spent
outside even the closure of the marked image. -/
structure Retains (p : Tangent S.N) (T δ : ℝ) (i : α)
    (X : Region) (f : S.N → X.M) : Prop where
  isoEmb : S.g.IsoEmb X.g ∞ S.M X.U f
  proper : f '' S.M ≠ X.U
  crossing : Crossing S.g S.M p T δ X f (tangentMap S.N X.M f p)
  tide_eq : ∀ v t, t ∈ Icc 0 (T + δ) →
    tide X (tangentMap S.N X.M f p) (jac S.N X.M f p.base *ᵥ v) t =
      tide (F.region i) p v t
  observe_eq : ∀ m b t, Tetrad S.g p b → t ∈ Icc 0 (T + δ) →
    observe m X (tangentMap S.N X.M f p) (jac S.N X.M f p.base * b) t =
      observe m (F.region i) p b t
  frame : ∀ b, Tetrad S.g p b → Tetrad X.g (tangentMap S.N X.M f p)
    (jac S.N X.M f p.base * b)
  rest : ∀ v, Rest S.g p v → Rest X.g (tangentMap S.N X.M f p)
    (jac S.N X.M f p.base *ᵥ v)

/-- In all family members, the observer crosses, with δ time for observations;
in all enlargements this still happens, with identical readings.
Thus together with `Distinction`, all observer distinctions and records below
apply also after selecting maximal enlargements. -/
structure Window (p : Tangent S.N) (T δ : ℝ) : Prop where
  pos : 0 < δ
  cross : S.Cross p T
  at_face : S.g.pos S.P p T ∈ F.face
  end_time : sSup (S.g.life S.M p) = T
  life : Ico 0 T ⊆ S.g.life S.M p
  exits : T ∉ S.g.life S.M p
  crossing : ∀ i, Crossing S.g S.M p T δ (F.region i) id p
  common : ∀ i, (F.g i).flow F.D p T = S.g.flow S.P p T ∧
    (F.g i).haul F.D p T = S.g.haul S.P p T
  persists : ∀ i X f, X.Regular ∞ → (F.region i).IsoEmb X ∞ f → Retains F p T δ i X f

/-! ## Exhibiting the Cauchy inputs -/

open Zone

variable (R : TrialSet)

/-- The trial solutions in the wider local box satisfy the Einstein equation.
The cone speed bound ensures the patch is in range of the local initial slice. -/
structure Runs (τ Λ : ℝ) (m g : V 4 → Mat 4 4) : Prop where
  einstein : (Lor.ofSlice g).Einstein Λ ∞ (box 100 τ)
  speed : ∀ p ∈ box 100 τ, ∀ v, (Lor.ofSlice g).causal p v → ‖v‖ ≤ 2 * (v 0)
  pre : ∀ p ∈ box 100 τ, 0 ≤ p 0 → depth p ≤ 0 → g p = m p

/-- A local experiment, in normalized coordinates, certified to belong to
the given class of trial solutions. -/
structure BoxLab (S : Scene) where
  x : S.N
  τ : ℝ
  r : ℝ
  m : V 4 → Mat 4 4
  e : OpenPartialHomeomorph S.N (V 4)
  pos : 0 < τ
  tiny : τ < 1 / 2000
  zoom : Zoom S.g S.P S.M S.H x τ m e r
  mother : Mother τ (S.Λ * r ^ 2) m
  prop : (V 4 → Mat 4 4) → Prop
  trial : Trial τ (S.Λ * r ^ 2) m prop
  cert : trial ∈ R τ (S.Λ * r ^ 2) m prop
  runs : ∀ v, trial.u.Small v → Runs τ (S.Λ * r ^ 2) m (trial.a.g v)

variable {R} in
def BoxLab.foot (s : BoxLab R S) : Set S.N :=
  s.e.source ∩ s.e ⁻¹' patch s.τ

variable {R} in
def BoxLab.metric (s : BoxLab R S) (v : s.trial.u.Space) : Lor S.N :=
  back s.e s.r (s.trial.a.g v.val)

/-- On open patch O these controls produce exactly the family solutions. -/
structure Used [TopologicalSpace α] (O : Set S.N) where
  lab : BoxLab R S
  v : α → lab.trial.u.Space
  continuous : Continuous v
  open_patch : IsOpen O
  subset : O ⊆ F.D ∩ lab.foot
  small : ∀ i, lab.trial.u.Small (v i).val
  realizes : ∀ i, EqOn (F.g i).cone (lab.metric (v i)).cone O

/-! ## Simultaneous family -/

/-- Observer conclusions for the simultaneous family. -/
structure Detects (F : Family S Cube) (p : Tangent S.N) (T δ : ℝ) : Prop
    extends Window F p T δ where
  finite : ∀ i j, i ≠ j → ∀ v w, Rest S.g p v → Rest S.g p w →
    ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t,
      tide (F.region i) p v s ≠ tide (F.region j) p w s
  embedding : ∀ v, Rest S.g p v → ∀ t ∈ Ioo T (T + δ),
    IsEmbedding fun i n => iteratedDeriv n (tide (F.region i) p v) t

/-- On the diagonal segment, finitely many coincidences on prescribed samples.
Use Z (proper times counted from the crossing) containing any given sequence
of distinct positive times tending to zero; then for each comparison, all but
finitely many sample indices witness distinction (in the observation window). -/
def Sampled (Z : Set ℝ) (F : Family S Cube) (p : Tangent S.N) (T δ : ℝ) : Prop :=
  ∀ s u : unitInterval, s ≠ u → ∀ v w, Rest S.g p v → Rest S.g p w →
    {t ∈ Z ∩ Ioo 0 δ |
      tide (F.region fun _ => s) p v (T + t) = tide (F.region fun _ => u) p w (T + t)}.Finite

/-- Open and conull in launch parameters. One can take e.g. the smooth volume
class on the launch bundle. -/
def Full {L : Type} [TopologicalSpace L] [MeasurableSpace L]
    (μ : Measure L) (U : Set L) : Prop :=
  IsOpen U ∧ ∀ᵐ l ∂μ, l ∈ U

variable (S)

/-- Simultaneous conclusions for launches in the parameter set A.
Use A open conull with crossings in P. -/
def Simultaneous {L : Type} [TopologicalSpace L] [MeasurableSpace L]
    (μ : Measure L) (A : Set L) (p : L → Tangent S.N) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∃ F : Family S Cube,
    F.Good ∧ Distinction S.Λ F.region (fun _ => ()) ∧
    -- local inputs before correction are affine continuous
    (∃ O : ℕ → Set S.N, F.D = S.M ∪ (⋃ n, O n) ∧
      Pairwise (Function.onFun Disjoint O) ∧
      ∀ n, ∃ u : Used F R (O n), CubeAffine u.v) ∧
    -- attached horizon points exclude homothety
    (∀ i j B f c, B ⊆ F.D → (B ∩ F.face).Nonempty →
      Homothety S.N S.N (F.g i).mat (F.g j).mat B F.D f c → i = j) ∧
    ∃ U ⊆ A, Full μ U ∧ ∀ l ∈ U, ∃ T δ, Detects F (p l) T δ ∧ Sampled Z F (p l) T δ

/-! ## Records -/

/-- Requested times t (clock always runs from launch). -/
def Schedule (T δ : ℝ) (t : ℕ → ℝ) : Prop :=
  Function.Injective t ∧ (∀ j, t j ∈ Ioo T (T + δ)) ∧ Tendsto t atTop (𝓝 T)

/-- Records in a product of closed balls about the readings
of the reference extension. -/
abbrev Records (p : Tangent S.N) (b : Mat 4 4)
    (t : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ → ℝ) :=
  ∀ j, Metric.closedBall (observe (m j) S.ref p b (t j)) (r j)

/-- Realizing the prescribed records along one observer; at every record, the
additional parameter is distinguishable arbitrarily soon on every axis. -/
structure Fits (p : Tangent S.N) (T δ : ℝ) (b : Mat 4 4)
    (t : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ → ℝ)
    (F : Family S (Records S p b t m r × unitInterval)) : Prop extends Window F p T δ where
  reads : ∀ i j, observe (m j) (F.region i) p b (t j) = (i.1 j).val
  distinct : ∀ y s s', s ≠ s' → ∀ v, Rest S.g p v →
    ∃ᶠ u in 𝓝[>] T, tide (F.region (y, s)) p v u ≠ tide (F.region (y, s')) p v u

/-- Prescription conclusion (for every crossing observer and frame). -/
def Prescribes : Prop :=
  ∀ p T b, S.Cross p T → Tetrad S.g p b →
    ∃ δ > 0, S.g.Lives S.P p (T + δ) ∧
      ∀ (t : ℕ → ℝ), Schedule T δ t → ∀ (m : ℕ → ℕ),
        ∃ (r : ℕ → ℝ) (F : Family S (Records S p b t m r × unitInterval)),
          (∀ n, 0 < r n) ∧ F.Good ∧
          Distinction S.Λ F.region Prod.fst ∧
          Fits S p T δ b t m r F ∧
          ∃ O, Nonempty (Used F R O) ∧ ∀ i, MapsTo ((F.g i).pos F.D p) (Icc T (T + δ)) O

/-- Smooth futures theorem for input experiments of type R. -/
structure SmoothFutures (R : TrialSet) : Prop where
  simultaneous {S : Scene} {L : Type} [TopologicalSpace L] [MeasurableSpace L]
      [OpensMeasurableSpace L] {μ : Measure L} [NeZero μ] [SFinite μ]
      {A : Set L} {p : L → Tangent S.N} :
    S.Good → Full μ A → ContinuousOn p A →
    (∀ l ∈ A, ∃ T, S.Cross (p l) T) →
    Simultaneous S R μ A p
  prescribes {S : Scene} : S.Good → Prescribes S R
  carriage {N : Mfd 4} {g : Lor N} {U : Set N} {p : Tangent N} :
    g.Regular ∞ U → p.base ∈ U → Carriage g U p
  smooth {X : Region} : X.Regular ∞ → ∀ p v, ContDiffOn ℝ ∞ (tide X p v) (X.g.life X.U p)
  tetrad {N : Mfd 4} {g : Lor N} {p : Tangent N} :
    (g.cone p.base).Good → g.UnitTime p → ∃ b, Tetrad g p b
  through {S : Scene} : S.Good → ∀ q : Tangent S.N, q.base ∈ S.H → S.g.UnitTime q →
    ∃ p T, S.Cross p T ∧ S.g.flow S.P p T = q
  faithful : Jet.Faithful

/-- Smooth futures theorem interface. -/
class SmoothAPI : Prop where
  result : ∀ {R}, Supplies R → SmoothFutures R

variable {S R}

/-- Corollary: prescribing with maximal extensions. At every record we get a continuum
of maximal extensions with this record along this observer; even across records,
the extensions are pairwise conformally inequivalent. -/
theorem Prescribes.maximal (h : Prescribes S R)
    {p T b} (hp : S.Cross p T) (hb : Tetrad S.g p b) :
    ∃ δ > 0, S.g.Lives S.P p (T + δ) ∧
      ∀ (t : ℕ → ℝ), Schedule T δ t → ∀ (m : ℕ → ℕ),
        ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
        ∃ Y : Records S p b t m r × ℝ → Region,
          Pairwise (fun i j => ¬ Mutual (Y i) (Y j)) ∧
          ∀ i, let A := Y i
            A.Einstein S.Λ ∞ ∧ IsConnected A.U ∧ A.IsMaximalΛ S.Λ ∧
            ∃ f, S.g.IsoEmb A.g ∞ S.M A.U f ∧ f '' S.M ≠ A.U ∧
              let q := tangentMap S.N A.M f p
              let b' := jac S.N A.M f p.base * b
              Crossing S.g S.M p T δ A f q ∧ Tetrad A.g q b' ∧
              ∀ j, observe (m j) A q b' (t j) = (i.1 j).val := by
  obtain ⟨δ, hδ, lives, make⟩ := h p T b hp hb
  refine ⟨δ, hδ, lives, fun t ht m => ?_⟩
  obtain ⟨r, F, hr, _, dist, fits, _⟩ := make t ht m
  obtain ⟨e, Y, he, enlarges, pairwise, _⟩ := dist.exists_maximal
  refine ⟨r, hr, Y, pairwise, fun i => ?_⟩
  obtain ⟨f, emb, ein, conn, hmax⟩ := enlarges i
  have a := fits.persists _ _ _ ein.toRegular emb
  refine ⟨ein, conn, hmax, f, a.isoEmb, a.proper, a.crossing, a.frame b hb, fun j => ?_⟩
  have hwin : t j ∈ Icc 0 (T + δ) := ⟨(hp.pos.trans (ht.2.1 j).1).le, (ht.2.1 j).2.le⟩
  refine (a.observe_eq _ b _ hb hwin).trans ?_
  rw [fits.reads, he]

/-- For the simultaneous family, continuum selection of maximal enlargements
also works along the sampling segment, hence retaining the sampling distinctions
as well (`Sampled` and `Window.persists`). -/
theorem Distinction.diagonal {Λ : ℝ} {X : Cube → Region}
    (h : Distinction Λ X (fun _ => ())) :
    ∃ (e : unitInterval ↪ unitInterval) (Y : unitInterval → Region),
      (∀ s, ∃ f, MaximalEnlargement Λ (X (fun _ => e s)) (Y s) f) ∧
      (Pairwise fun s t => ¬ Mutual (Y s) (Y t)) ∧ Sparse Y := by
  obtain ⟨Y, hY⟩ := h.maximal
  have hy (i) : ∃ f, (X i).IsoEmb (Y i) ∞ f := (hY i).imp (fun _ => And.left)
  let d (s : unitInterval) : Cube := fun _ => s
  have hd : Function.Injective d := fun _ _ he => congrFun he 0
  have hs : Sparse (Y ∘ d) := fun N g V => (h.enlarge Y hy N g V).preimage hd
  have : Uncountable unitInterval :=
    Cardinal.aleph0_lt_mk_iff.mp
      (Cardinal.aleph0_lt_continuum.trans_eq (Cardinal.mk_Icc_real zero_lt_one).symm)
  obtain ⟨e, hp⟩ := thin
    (fun s t => Immerses (Y (d s)) (Y (d t)).M (Y (d t)).g.mat (Y (d t)).U)
    (fun t => hs.mfd _ _ _)
  exact ⟨e, Y ∘ d ∘ e, fun _ => hY _, hp, fun N g V => (hs N g V).preimage e.injective⟩

end Future

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
