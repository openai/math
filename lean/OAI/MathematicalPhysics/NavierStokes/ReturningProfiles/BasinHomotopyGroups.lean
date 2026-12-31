module


public import OAI.AlgebraicTopology.Homotopy.MappingSpaces
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTopology
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose

/-!
# Corollary 17.3: homotopy groups by evaluation

See `Schedule.UniformClass.components`, `model`, `groups`. Also the multi-class
versions in `Schedule.Partition`.

The finite-partition argument needs a continuous interpolation near the diagonal;
here we supply this directly from the pose charts.
-/

open OAI.AlgebraicTopology.Homotopy
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open scoped _root_.ContinuousMap Topology unitInterval

namespace ProfileClass

open PoseGeometry

variable [PoseGeometry]

lemma hasConnector (P : ProfileClass) : Nonempty (Connector P.poses) := by
  obtain ⟨r, hr, -, h, hc⟩ := charts P
  let U : Set (P.poses × P.poses) := {p | dist p.1 p.2 < r}
  let v : C(U, P.Model) :=
    ⟨fun p ↦ P.coord p.val.1 p.val.2,
      hc.comp_continuous
        (continuous_subtype_val.fst.subtype_val.prodMk continuous_subtype_val.snd.subtype_val)
        (fun p ↦ ⟨⟨p.val.1.prop, p.val.2.prop⟩, p.prop⟩)⟩
  let run : C(U × I, P.poses) := {
    toFun p := ⟨_, orbit_mem p.1.val.1.prop ((p.2 : ℝ) • v p.1)⟩
    continuous_toFun := Continuous.subtype_mk ((continuous_orbit P).comp_continuous
      (show Continuous (fun p : U × I ↦ (p.1.val.1.val, (p.2 : ℝ) • v p.1)) by fun_prop)
      (fun p ↦ ⟨p.1.val.1.prop, trivial⟩)) _ }
  refine ⟨{
    U := U
    op := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    diag := fun x ↦ (dist_self x).trans_lt hr
    run := run
    start p := Subtype.ext ?_
    stop p := Subtype.ext ?_
    fixed x t := Subtype.ext ?_ }⟩
  · change P.orbit p.val.1 ((0 : ℝ) • v p) = _
    rw [zero_smul]
    exact orbit_zero p.val.1.prop
  · change P.orbit p.val.1 ((1 : ℝ) • v p) = _
    rw [one_smul]
    exact h _ p.val.1.prop _ p.val.2.prop p.prop
  · change P.orbit x ((t : ℝ) • P.coord x x) = _
    rw [coord_self x.prop, smul_zero]
    exact orbit_zero x.prop

/-- Interpolation on poses. -/
def connector (P : ProfileClass) : Connector P.poses := P.hasConnector.some

/-- Any connected component of the pose set. -/
abbrev component (P : ProfileClass) (y : P.poses) := connectedComponent y

end ProfileClass

namespace Schedule

lemma onLine (s : Schedule) : OnLine s.K :=
  ⟨⟨_, continuous_subtype_val⟩, Subtype.val_injective⟩

/-- The assignment is constant and its value stable. -/
structure UniformClass (s : Schedule) (P : ProfileClass) : Prop where
  const : ∀ k, s.assign k = P
  stable : P.Stable

namespace UniformClass

variable {s : Schedule} {P : ProfileClass} (h : s.UniformClass P)

include h

lemma good : s.Good :=
  ⟨by rw [show s.assign = _ from funext h.const]; exact (LocallyConstant.const _ P).isLocallyConstant,
   fun k ↦ (h.const k).symm ▸ h.stable⟩

variable [BasinTopology]

/-- The fitted pose map (Theorem 1.8). -/
def fit : s.B ≃ₕ C(s.K, P.poses) :=
  (BasinTopology.single_class h.good h.const).choose

lemma fit_apply (x : s.B) (k : s.K) : (h.fit x k).val = (s.map x k).2.2 :=
  (BasinTopology.single_class h.good h.const).choose_spec x k

variable [PoseGeometry]

/-- Corollary 17.3: path components by evaluation. -/
def components : ZerothHomotopy s.B ≃ LocallyConstant s.K (ZerothHomotopy P.poses) :=
  (ZerothHomotopy.congr h.fit).trans (P.connector.eval₀ s.onLine)

lemma components_mk (x : s.B) (k : s.K) :
    h.components (.mk x) k = .mk (h.fit x k) := rfl

variable (y : P.poses)

/-- Pullback of the corresponding component of the curve space. -/
def model : ComponentModel s.B C(s.K, P.component y) :=
  (P.connector.part s.onLine y).pull h.fit

/-- Launches with all poses in the component of y. -/
abbrev B₀ : Set s.B := (h.model y).S

lemma mem_B₀ (x : s.B) : x ∈ h.B₀ y ↔ ∀ k, h.fit x k ∈ P.component y := Iff.rfl

/-- Corollary 17.3: this is a single path component. -/
lemma is_pathComponent : ∃ x, h.B₀ y = pathComponent x :=
  (h.model y).exact_component

/-- The restriction to the component is again a homotopy equivalence. -/
abbrev fit₀ : h.B₀ y ≃ₕ C(s.K, P.component y) := (h.model y).equiv

lemma fit₀_apply (x : h.B₀ y) (k : s.K) :
    (h.fit₀ y x k).val = h.fit x.val k := rfl

variable {y} {n : ℕ} [NeZero n]

/-- Corollary 17.3: homotopy groups by evaluation.

As usual when working via an equivalence we change to a convenient base point
(the constant curve) before evaluating. -/
def groups (x : h.B₀ y) (y₀ : P.component y) :
    π_ n (h.B₀ y) x ≃* LocallyConstant s.K (π_ n (P.component y) y₀) :=
  ((h.model y).transfer x (.const _ y₀)).trans ((P.connector.component y).eval s.onLine)

lemma groups_apply {x : h.B₀ y} (y₀ : P.component y) (a : π_ n _ x) (k : s.K) :
    h.groups x y₀ a k = HomotopyGroup.map (y := y₀) (ContinuousMap.evalPoint k) rfl
      ((h.model y).transfer x (.const _ y₀) a) :=
  (P.connector.component y).eval_apply s.onLine _ _

end UniformClass

/-! Several classes: take products. -/

namespace Partition

variable {s : Schedule} {ι : Type} (d : s.Partition ι)

lemma onLine (i : ι) : OnLine (d.piece i) :=
  ⟨⟨_, continuous_subtype_val.comp continuous_subtype_val⟩,
   Subtype.val_injective.comp Subtype.val_injective⟩

variable [Fintype ι] [BasinTopology] (h : s.Good)

/-- The fitted pose map on pieces. -/
def fit : s.B ≃ₕ ∀ i, C(d.piece i, (d.profile i).poses) :=
  (BasinTopology.poses h d).choose

lemma fit_apply (x : s.B) (i : ι) (k : d.piece i) :
    (d.fit h x i k).val = (s.map x k).2.2 := (BasinTopology.poses h d).choose_spec x i k

variable [PoseGeometry]

/-- Corollary 17.3, product version. -/
def components : ZerothHomotopy s.B ≃
    ∀ i, LocallyConstant (d.piece i) (ZerothHomotopy (d.profile i).poses) :=
  (ZerothHomotopy.congr (d.fit h)).trans <| ZerothHomotopy.pi.trans <|
    Equiv.piCongrRight fun i ↦ (d.profile i).connector.eval₀ (d.onLine i)

lemma components_mk (x : s.B) (i : ι) (k : d.piece i) :
    d.components h (.mk x) i k = .mk (d.fit h x i k) := rfl

variable (y : ∀ i, (d.profile i).poses)

/-- Component determined by connected-component choices. -/
def model : ComponentModel s.B (∀ i, C(d.piece i, (d.profile i).component (y i))) :=
  (ComponentModel.pi fun i ↦
    (d.profile i).connector.part (d.onLine i) (y i)).pull (d.fit h)

/-- Launches with given component choices. -/
abbrev B₀ : Set s.B := (d.model h y).S

lemma mem_B₀ (x : s.B) : x ∈ d.B₀ h y ↔
    ∀ i k, d.fit h x i k ∈ (d.profile i).component (y i) := Iff.rfl

lemma is_pathComponent : ∃ x, d.B₀ h y = pathComponent x :=
  (d.model h y).exact_component

/-- Restricted fit map. -/
abbrev fit₀ : d.B₀ h y ≃ₕ ∀ i, C(d.piece i, (d.profile i).component (y i)) :=
  (d.model h y).equiv

lemma fit₀_apply (x : d.B₀ h y) (i : ι) (k : d.piece i) :
    (d.fit₀ h y x i k).val = d.fit h x.val i k := rfl

variable {y} {n : ℕ} [NeZero n]

/-- Corollary 17.3, product version. -/
def groups (x : d.B₀ h y) (y₀ : ∀ i, (d.profile i).component (y i)) :
    π_ n (d.B₀ h y) x ≃*
      ∀ i, LocallyConstant (d.piece i) (π_ n ((d.profile i).component (y i)) (y₀ i)) :=
  ((d.model h y).transfer x (fun i ↦ .const _ (y₀ i))).trans <|
    HomotopyGroup.pi.trans <| MulEquiv.piCongrRight fun i ↦
      ((d.profile i).connector.component (y i)).eval (d.onLine i)

lemma groups_apply {x : d.B₀ h y} (y₀ : ∀ i, (d.profile i).component (y i))
    (a : π_ n _ x) (i : ι) (k : d.piece i) :
    d.groups h x y₀ a i k = HomotopyGroup.map (y := y₀ i) (ContinuousMap.evalPoint k) rfl
      (HomotopyGroup.pi ((d.model h y).transfer x (fun i ↦ .const _ (y₀ i)) a) i) :=
  ((d.profile i).connector.component (y i)).eval_apply (d.onLine i) _ _

end Partition
end Schedule
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
