import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
A smooth structure records the dimension and boundaryless model of an atlas. Compatible open patches
induce such a structure even when their models differ.
-/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff

noncomputable section

structure SmoothStructure (X : Type) [TopologicalSpace X] (n : ℕ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E = n
  H : Type
  [top : TopologicalSpace H]
  I : ModelWithCorners ℝ E H
  [boundaryless : I.Boundaryless]
  [charts : ChartedSpace H X]
  [smooth : IsManifold I ∞ X]

attribute [instance] SmoothStructure.normed SmoothStructure.normedSpace SmoothStructure.finite
  SmoothStructure.top SmoothStructure.boundaryless SmoothStructure.charts SmoothStructure.smooth

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
variable {n m d : ℕ} (S : SmoothStructure X n)
namespace SmoothStructure

def prod (T : SmoothStructure Y m) : SmoothStructure (X × Y) (n+m) where
  E := S.E × T.E
  dim := by rw [Module.finrank_prod,S.dim,T.dim]
  H := ModelProd S.H T.H
  I := S.I.prod T.I

def restrict (U : Opens X) : SmoothStructure U n where
  E := S.E
  dim := S.dim
  H := S.H
  I := S.I

def castDim (h : n = d) : SmoothStructure X d := { S with dim := S.dim.trans h }

def self (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = d) : SmoothStructure E d where
  E := E
  dim := h
  H := E
  I := modelWithCornersSelf ℝ E

def toModel : Diffeomorph S.I (modelWithCornersSelf ℝ S.E) S.H S.E ∞ where
  toEquiv := S.I.toHomeomorph
  contMDiff_toFun := ModelWithCorners.contMDiff S.I
  contMDiff_invFun := by
    change ContMDiff (modelWithCornersSelf ℝ S.E) S.I ∞ S.I.symm
    rw [← contMDiffOn_univ]
    rw [← ModelWithCorners.Boundaryless.range_eq_univ (I := S.I)]
    exact S.I.contMDiffOn_symm

def toEuclidean : Diffeomorph S.I (modelWithCornersSelf ℝ (Euclidean n)) S.H (Euclidean n) ∞ :=
  S.toModel.trans ((ContinuousLinearEquiv.ofFinrankEq (S.dim.trans (finrank_euclideanSpace_fin
          (n := n) (𝕜 := ℝ)).symm)).toDiffeomorph)

instance : Nonempty S.H := ⟨S.I.symm 0⟩

abbrev SmoothMap (T : SmoothStructure Y d) (f : X → Y) := ContMDiff S.I T.I ∞ f

abbrev LocalDiffeo (T : SmoothStructure Y d) (f : X → Y) := IsLocalDiffeomorph S.I T.I ∞ f

abbrev LocalDiffeoAt (T : SmoothStructure Y d) (f : X → Y) (p : X) :=
  IsLocalDiffeomorphAt S.I T.I ∞ f p

abbrev PartialDiffeo (T : SmoothStructure Y d) := PartialDiffeomorph S.I T.I X Y ∞

abbrev Diffeo (T : SmoothStructure Y d) := Diffeomorph S.I T.I X Y ∞

lemma id_local : S.LocalDiffeo S id := (Diffeomorph.refl ..).isLocalDiffeomorph

end SmoothStructure

structure OpenManifold (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  atlas : SmoothStructure X n

attribute [instance] OpenManifold.top

namespace OpenManifold

def prod (A : OpenManifold n) (B : OpenManifold m) : OpenManifold (n+m) :=
  ⟨A.X × B.X, A.atlas.prod B.atlas⟩

def restrict (A : OpenManifold n) (U : Opens A.X) : OpenManifold n := ⟨U, A.atlas.restrict U⟩

def castDim (A : OpenManifold n) (h : n = d) : OpenManifold d := ⟨A.X, A.atlas.castDim h⟩

def self (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = d) : OpenManifold d := ⟨E, SmoothStructure.self E h⟩

end OpenManifold

end

end OAI.Geometry.Manifold.Gluing

/-! Smooth local diffeomorphism lemmas for patching. -/

namespace OAI.Geometry.Manifold.Gluing.SmoothStructure

open Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff Filter

variable {X Y X' Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace Z] {a b c d e : ℕ}
variable {A : SmoothStructure X a} {B : SmoothStructure Y b} {C : SmoothStructure Z c}
  {A' : SmoothStructure X' d} {B' : SmoothStructure Y' e}
  {f : X → Y} {x : X}
noncomputable section

def restrictPartial (w : A.PartialDiffeo B) (U : Set X) (h : IsOpen U) : A.PartialDiffeo B where
  __ := w.toOpenPartialHomeomorph.restrOpen U h
  contMDiffOn_toFun := w.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := w.symm.contMDiffOn.mono inter_subset_left

theorem LocalDiffeoAt.congr_of_eventuallyEq (p : A.LocalDiffeoAt B f x) {f' : X → Y}
    (h : f =ᶠ[𝓝 x] f') :
    A.LocalDiffeoAt B f' x := by
  obtain ⟨arc, hx, W⟩ := p
  obtain ⟨U, sg, u, Hu⟩ := mem_nhds_iff.mp h
  refine ⟨restrictPartial arc U u, ⟨hx, Hu⟩, fun z hz => ?_⟩
  exact (show f z = f' z from sg hz.2).symm.trans (W hz.1)

lemma LocalDiffeoAt.comp (L : A.LocalDiffeoAt B f x) {g : Y → Z} (h : B.LocalDiffeoAt C g (f x)) :
    A.LocalDiffeoAt C (g ∘ f) x :=
  IsLocalDiffeomorphAt.comp _ _ L h

lemma LocalDiffeo.comp (L : A.LocalDiffeo B f) {g : Y → Z} (h : B.LocalDiffeo C g) :
    A.LocalDiffeo C (g ∘ f) :=
  fun x => LocalDiffeoAt.comp (L x) (h _)

lemma LocalDiffeo.isOpenEmbedding (L : A.LocalDiffeo B f) (inj : Function.Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap (IsLocalDiffeomorph.contMDiff L).continuous inj
    (IsLocalDiffeomorph.isOpenMap L)

lemma localDiffeoAt_of_partial (w : A.PartialDiffeo B) {x} (h : x ∈ w.source) :
    A.LocalDiffeoAt B w x :=
  ⟨w, h, fun _ _ => rfl⟩

theorem LocalDiffeoAt.cancel_right (L : A.LocalDiffeoAt B f x) {g : Y → Z}
    (h : A.LocalDiffeoAt C (g ∘ f) x) :
    B.LocalDiffeoAt C g (f x) := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hfx : f x ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  have hx : q (f x) = x :=
    IsLocalDiffeomorphAt.localInverse_left_inv L (IsLocalDiffeomorphAt.localInverse_mem_target L)
  refine LocalDiffeoAt.congr_of_eventuallyEq (LocalDiffeoAt.comp (localDiffeoAt_of_partial q hfx)
      (show A.LocalDiffeoAt C (g ∘ f) (q (f x)) from hx.symm ▸ h)) ?_
  filter_upwards [q.open_source.mem_nhds hfx] with y hy
  exact congrArg g (IsLocalDiffeomorphAt.localInverse_right_inv L hy)

theorem LocalDiffeoAt.contMDiffAt_cancel_right (L : A.LocalDiffeoAt B f x) {g : Y → Z}
    (h : ContMDiffAt A.I C.I ∞ (g ∘ f) x) :
    ContMDiffAt B.I C.I ∞ g (f x) := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hfx : f x ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  have hx : q (f x) = x :=
    IsLocalDiffeomorphAt.localInverse_left_inv L (IsLocalDiffeomorphAt.localInverse_mem_target L)
  rw [← hx] at h

  apply (h.comp (f x) (IsLocalDiffeomorphAt.contMDiffAt
        (localDiffeoAt_of_partial q hfx))).congr_of_eventuallyEq
  filter_upwards [q.open_source.mem_nhds hfx] with y hy
  exact congrArg g (IsLocalDiffeomorphAt.localInverse_right_inv L hy).symm

lemma localDiffeoAt_inclusion (u : Opens X) :
    (A.restrict u).LocalDiffeo A (Subtype.val : u → X) := by
  intro p
  let f := u.openPartialHomeomorphSubtypeCoe ⟨p⟩
  have k : ContMDiffOn A.I A.I ∞ f.symm f.target := by
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff u _ _ _).mp
      ((show ContMDiffWithinAt A.I A.I ∞ id f.target x from contMDiffWithinAt_id).congr
        (show EqOn _ _ _ from fun _ h => f.right_inv h) (f.right_inv hx))
  let w : (A.restrict u).PartialDiffeo A :=
    { __ := f
      contMDiffOn_toFun := (show ContMDiff A.I A.I ∞ (Subtype.val : u → X) from contMDiff_subtype_val).contMDiffOn
      contMDiffOn_invFun := k }
  exact ⟨w, mem_univ _, fun _ _ => rfl⟩

/- `LocalDiffeoAt` after composing with an injective local diffeomorphism. -/
theorem cancel_left {g : Y → Z} (L : B.LocalDiffeoAt C g (f x)) (I : Function.Injective g)
    (h : A.LocalDiffeoAt C (g ∘ f) x) : A.LocalDiffeoAt B f x := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hx : g (f x) ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  refine LocalDiffeoAt.congr_of_eventuallyEq (LocalDiffeoAt.comp h (localDiffeoAt_of_partial q hx))
    ?_
  filter_upwards [(IsLocalDiffeomorphAt.contMDiffAt h).continuousAt
      (q.open_source.mem_nhds hx)] with y hy
  exact I (IsLocalDiffeomorphAt.localInverse_right_inv L hy)

theorem contMDiffAt_cancel_left {g : Y → Z} (L : B.LocalDiffeoAt C g (f x))
    (I : Function.Injective g)
    (h : ContMDiffAt A.I C.I ∞ (g ∘ f) x) : ContMDiffAt A.I B.I ∞ f x := by
  let q := IsLocalDiffeomorphAt.localInverse L
  have hx : g (f x) ∈ q.source := IsLocalDiffeomorphAt.localInverse_mem_source L
  refine ((IsLocalDiffeomorphAt.contMDiffAt (localDiffeoAt_of_partial q hx)).comp x
      h).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt (q.open_source.mem_nhds hx)] with y hy
  exact I (IsLocalDiffeomorphAt.localInverse_right_inv L hy).symm

theorem LocalDiffeoAt.of_smooth_inverse {w : OpenPartialHomeomorph X Y} (hx : x ∈ w.source)
    (hd : ContMDiffOn A.I B.I ∞ w w.source) (hk : ContMDiffOn B.I A.I ∞ w.symm w.target) :
    A.LocalDiffeoAt B w x :=
  ⟨{ __ := w, contMDiffOn_toFun := hd, contMDiffOn_invFun := hk }, hx, fun _ _ => rfl⟩

def prodPartial (u : A.PartialDiffeo B) (v : A'.PartialDiffeo B') :
    (A.prod A').PartialDiffeo (B.prod B') where
  __ := u.toOpenPartialHomeomorph.prod v.toOpenPartialHomeomorph
  contMDiffOn_toFun := u.contMDiffOn.prodMap v.contMDiffOn
  contMDiffOn_invFun := u.symm.contMDiffOn.prodMap v.symm.contMDiffOn

lemma LocalDiffeoAt.prod {g : X' → Y'} {z} (L : A.LocalDiffeoAt B f x)
    (K : A'.LocalDiffeoAt B' g z) :
    (A.prod A').LocalDiffeoAt (B.prod B') (Prod.map f g) (x, z) := by
  obtain ⟨u, X, hu⟩ := L; obtain ⟨v, Z, hv⟩ := K
  exact ⟨prodPartial u v, ⟨X, Z⟩, fun _ h => Prod.ext (hu h.1) (hv h.2)⟩

lemma LocalDiffeo.prod {g : X' → Y'} (L : A.LocalDiffeo B f) (K : A'.LocalDiffeo B' g) :
    (A.prod A').LocalDiffeo (B.prod B') (Prod.map f g) := fun w => LocalDiffeoAt.prod (L w.1)
      (K w.2)

end

end OAI.Geometry.Manifold.Gluing.SmoothStructure

namespace OAI.Geometry.Manifold.Gluing

open Function Set Filter _root_.Topology TopologicalSpace _root_.Manifold OpenPartialHomeomorph
open scoped ContDiff
variable {n m d : ℕ}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
noncomputable section

abbrev euclideanModel (n : ℕ) := modelWithCornersSelf ℝ (Euclidean n)

abbrev euclidean (n : ℕ) :=
  SmoothStructure.self (Euclidean n) (finrank_euclideanSpace_fin (n := n) (𝕜 := ℝ))

lemma SmoothStructure.exists_euclidean_chart (B : SmoothStructure X n) (x : X) :
    ∃ e : B.PartialDiffeo (euclidean n), x ∈ e.source := by
  let φ : PartialDiffeomorph B.I B.I X B.H ∞ := {
    __ := chartAt B.H x
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) }
  exact ⟨φ.trans B.toEuclidean.toPartialDiffeomorph, mem_chart_source B.H x, mem_univ _⟩

structure Patch (X : Type) [TopologicalSpace X] (n : ℕ) where
  domain : OpenManifold n
  f : domain.X → X
  open_emb : IsOpenEmbedding f

-- Convenience of local checking without atlas used throughout.
namespace Patch
variable (P Q : Patch X n)

def CompatibleAt (x : P.domain.X) (y : Q.domain.X) : Prop :=
  ∃ arc : P.domain.atlas.PartialDiffeo Q.domain.atlas,
    x ∈ arc.source ∧ y = arc x ∧ ∀ z ∈ arc.source, P.f z = Q.f (arc z)

def Compatible := ∀ x y, P.f x = Q.f y → P.CompatibleAt Q x y

def chart (e : P.domain.atlas.PartialDiffeo (euclidean n)) :=
  e.toOpenPartialHomeomorph.lift_openEmbedding P.open_emb

lemma compatibleAt_self (x : P.domain.X) : P.CompatibleAt P x x :=
  ⟨(Diffeomorph.refl ..).toPartialDiffeomorph, mem_univ _, rfl, fun _ _ => rfl⟩

lemma compatible_self : P.Compatible P :=
  fun _ _ h => P.open_emb.injective h ▸ P.compatibleAt_self _

variable {P Q} {x : P.domain.X} {y : Q.domain.X}

lemma CompatibleAt.rev (h : P.CompatibleAt Q x y) : Q.CompatibleAt P y x := by
  obtain ⟨e, h, rfl, H⟩ := h
  refine ⟨e.symm, e.map_source h, (e.left_inv h).symm, fun z hz => ?_⟩
  exact ((H (e.symm z) (e.map_target hz)).trans (congrArg Q.f (e.right_inv hz))).symm

lemma Compatible.rev (h : P.Compatible Q) : Q.Compatible P := fun x y e => (h y x e.symm).rev

theorem common (K : SmoothStructure Y m) {s : Y → P.domain.X} {t : Y → Q.domain.X} {z : Y}
    (l : K.LocalDiffeoAt P.domain.atlas s z) (r : K.LocalDiffeoAt Q.domain.atlas t z)
    (h : ∀ w, P.f (s w) = Q.f (t w)) : P.CompatibleAt Q (s z) (t z) := by
  obtain ⟨a, x, U⟩ := l; obtain ⟨b, y, V⟩ := r
  rw [U x, V y]
  have e : a.symm (a z) = z := a.left_inv x
  refine ⟨a.symm.trans b, ⟨a.map_source x, by change a.symm (a z) ∈ b.source; rw [e]; exact y⟩, congrArg _ e.symm, ?_⟩
  rintro q ⟨i, j⟩
  change P.f q = Q.f (b (a.symm q))
  exact calc
    P.f q = P.f (a (a.symm q)) := congrArg P.f (a.right_inv i).symm
    _ = P.f (s (a.symm q)) := congrArg P.f (U (a.map_target i)).symm
    _ = Q.f (t (a.symm q)) := h _
    _ = _ := congrArg _ (V j)

end Patch

/-- Gives a smooth atlas from an open cover by patches of the same dimension. -/
structure PatchAtlas (X : Type) [TopologicalSpace X] (n : ℕ) (ι : Type) where
  patch : ι → Patch X n
  onto : ∀ x, ∃ i, x ∈ range (patch i).f
  agrees : ∀ i j, (patch i).Compatible (patch j)

namespace PatchAtlas
variable {ι : Type} (D : PatchAtlas X n ι)

def charts : Set (OpenPartialHomeomorph X (Euclidean n)) :=
  {e | ∃ (i : ι), ∃ c, e = (D.patch i).chart c}

lemma chart_mem (i) (c) : (D.patch i).chart c ∈ D.charts := ⟨i, c, rfl⟩

lemma charts_cover (x : X) : ∃ e ∈ D.charts, x ∈ e.source := by
  obtain ⟨i, y, rfl⟩ := D.onto x; obtain ⟨arc, hx⟩ := (D.patch i).domain.atlas.exists_euclidean_chart y
  exact ⟨_, D.chart_mem _ arc, show _ ∈ Set.image (D.patch i).f arc.source from ⟨y, hx, rfl⟩⟩

@[implicit_reducible]
def charted : ChartedSpace (Euclidean n) X := {
  atlas := D.charts
  chartAt x := (D.charts_cover x).choose
  chart_mem_atlas x := (D.charts_cover x).choose_spec.1
  mem_chart_source x := (D.charts_cover x).choose_spec.2 }

lemma compatible {i j} (A : (D.patch i).domain.atlas.PartialDiffeo (euclidean n))
    (B : (D.patch j).domain.atlas.PartialDiffeo (euclidean n)) :
    let e := ((D.patch i).chart A).symm.trans ((D.patch j).chart B)
    ContMDiffOn (euclideanModel n) (euclideanModel n) ∞ e e.source := by
  intro e x hx
  change x ∈ A.target ∩ ((D.patch i).f ∘ A.symm ⁻¹' ((D.patch j).f '' B.source)) at hx
  obtain ⟨y, hy, hy'⟩ := hx.2
  obtain ⟨φ, hm, e', F⟩ := D.agrees i j (A.symm x) y hy'.symm
  subst y
  have L : ContMDiffAt (euclideanModel n) (D.patch i).domain.atlas.I ∞ A.symm x :=
    A.symm.contMDiffOn.contMDiffAt (A.open_target.mem_nhds hx.1)
  have M := φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hm)
  have R : ContMDiffAt (D.patch j).domain.atlas.I (euclideanModel n) ∞ B ((φ ∘ A.symm) x) :=
    B.contMDiffOn.contMDiffAt (B.open_source.mem_nhds hy)
  refine ((R.comp x (M.comp x L)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [L.continuousAt (φ.open_source.mem_nhds hm)] with t ht
  change (B.toOpenPartialHomeomorph.lift_openEmbedding (D.patch j).open_emb)
    ((D.patch i).f (A.symm t)) = B (φ (A.symm t))
  rw [F _ ht, lift_openEmbedding_apply]; rfl

theorem smooth : letI := D.charted; IsManifold (euclideanModel n) ∞ X := by
  let := D.charted
  refine isManifold_of_contDiffOn (euclideanModel n) ∞ X ?_
  rintro e e' ⟨i, c, rfl⟩ ⟨j, d, rfl⟩
  intro x hx
  change ContDiffWithinAt ℝ ∞ (⇑(((D.patch i).chart c).symm.trans ((D.patch j).chart d))) _ x
  exact ((D.compatible c d).contDiffOn.mono inter_subset_left) x hx

def atlas : SmoothStructure X n where
  E := Euclidean n
  dim := finrank_euclideanSpace_fin
  H := Euclidean n
  I := modelWithCornersSelf ℝ _
  charts := D.charted
  smooth := D.smooth

/-- Each of the embedded patches has exactly its given smooth structure. -/
theorem localDiffeo (i : ι) : (D.patch i).domain.atlas.LocalDiffeo D.atlas (D.patch i).f := by
  let := D.charted; let := D.smooth
  intro x; obtain ⟨c, hx⟩ := (D.patch i).domain.atlas.exists_euclidean_chart x
  let p := (D.patch i).chart c
  have hp : p ∈ IsManifold.maximalAtlas (euclideanModel n) ∞ X :=
    IsManifold.subset_maximalAtlas (D.chart_mem _ _)
  let ψ : PartialDiffeomorph (euclideanModel n) (euclideanModel n) X (Euclidean n) ∞ := {
    __ := p
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hp
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hp }
  change IsLocalDiffeomorphAt (D.patch i).domain.atlas.I (euclideanModel n) ∞ (D.patch i).f x
  refine ⟨c.trans ψ.symm, ⟨hx, c.map_source hx⟩, fun z hz => ?_⟩
  exact congrArg (D.patch i).f (c.left_inv hz.1).symm

end PatchAtlas
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Metric Function Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
 [TopologicalSpace X] {n : ℕ} (d : Module.finrank ℝ E = n) (A : SmoothStructure X n)
namespace SmoothStructure

def modelAtlas : SmoothStructure H n := {
  E := E, normedSpace := inferInstance, H := H, I := I, dim := d }

def remodeledAtlas : Set (OpenPartialHomeomorph X H) :=
  range (fun v : A.PartialDiffeo (modelAtlas I d) => v.toOpenPartialHomeomorph)

lemma remodeledAtlas_covers (x : X) : ∃ e ∈ remodeledAtlas I d A, x ∈ e.source := by
  let v := (modelAtlas I d).toEuclidean; obtain ⟨p, h⟩ := A.exists_euclidean_chart x
  exact ⟨_, mem_range_self (p.trans v.symm.toPartialDiffeomorph), h, mem_univ _⟩

@[implicit_reducible]
def remodeled : ChartedSpace H X where
  atlas := remodeledAtlas I d A
  chartAt x := (remodeledAtlas_covers I d A x).choose
  chart_mem_atlas x := (remodeledAtlas_covers I d A x).choose_spec.1
  mem_chart_source x := (remodeledAtlas_covers I d A x).choose_spec.2

lemma remodeled_manifold : letI := remodeled I d A; IsManifold I ∞ X := by
  let := remodeled I d A
  refine isManifold_of_contDiffOn I ∞ X ?_
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  let v := i.symm.trans j
  have k : ContMDiffOn I I ∞ v v.source := v.contMDiffOn
  change ContDiffOn ℝ ∞ (I ∘ v ∘ I.symm) (I.symm ⁻¹' v.source ∩ range I)
  exact (ContMDiffOn.comp (f := v ∘ I.symm) (g := I) (show ContMDiffOn I
        (modelWithCornersSelf ℝ E) ∞ I univ from I.contMDiff.contMDiffOn)
    (ContMDiffOn.comp k (I.contMDiffOn_symm.mono inter_subset_right) fun x q => q.1)
    (fun _ _ => mem_univ _)).contDiffOn

def changeModel : SmoothStructure X n := { modelAtlas I d with H := H, I := I, charts := remodeled I d A, smooth := remodeled_manifold I d A }

lemma localDiffeo_changeModel : A.LocalDiffeo (changeModel I d A) id := by
  let := remodeled I d A; let := remodeled_manifold I d A
  intro x; obtain ⟨_, ⟨u, rfl⟩, h⟩ := remodeledAtlas_covers I d A x
  have k : u.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas I ∞ X :=
    IsManifold.subset_maximalAtlas (show u.toOpenPartialHomeomorph ∈ atlas H X from mem_range_self u)
  let f : PartialDiffeomorph I I X H ∞ := {
    __ := u.toOpenPartialHomeomorph
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas k
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas k }
  exact ⟨u.trans f.symm, ⟨h, u.map_source h⟩, fun y hy => (u.left_inv hy.1).symm⟩

def changeModelDiffeo : A.Diffeo (changeModel I d A) :=
  IsLocalDiffeomorph.diffeomorphOfBijective (localDiffeo_changeModel I d A) bijective_id

lemma secondCountable [CompactSpace X] (A : SmoothStructure X n) : SecondCountableTopology X := by
  have := A.toModel.toHomeomorph.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact A.H X

end SmoothStructure
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Metric Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped _root_.Topology ContDiff _root_.Manifold

noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ} {B : SmoothStructure X n}
  {A : SmoothStructure Y m} {x : X}

private lemma localDiffeoAt_euclidean {g : Euclidean n → Euclidean m} {x}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) (r : (fderiv ℝ g x).IsInvertible) :
      (euclidean n).LocalDiffeoAt (euclidean m) g x := by
 have W := h.self_of_nhds
 obtain ⟨e, j⟩ := r
 let H : HasFDerivAt g (e : (Euclidean n)→L[ℝ](Euclidean m)) x :=
   j ▸ ((W.differentiableAt (by simp)).hasFDerivAt)
 let f := W.toOpenPartialHomeomorph g H (by decide)
 have idM : x ∈ f.source := W.mem_toOpenPartialHomeomorph_source H (by decide)
 have k : ∀ᶠ z in 𝓝 x, (fderiv ℝ g z).IsInvertible :=
   (W.continuousAt_fderiv (by decide)).eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, j⟩)
 obtain ⟨u, Q, o, l⟩ := _root_.mem_nhds_iff.mp (inter_mem h k)
 let F := f.restrOpen u o
 have E (y : Euclidean n) : F y = g y := rfl
 apply (SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
     (SmoothStructure.LocalDiffeoAt.of_smooth_inverse (w := F) (A := euclidean n) (B := euclidean m)
       ⟨idM, l⟩ ?_ ?_) (Eventually.of_forall E))
 · intro z s; exact (show ContDiffAt ℝ ∞ g z from (Q s.2).1).contMDiffAt.contMDiffWithinAt
 intro z s
 have p := F.map_target s
 have S : F.symm z ∈ u := p.2
 obtain ⟨e, h⟩ := (Q S).2
 have L : ContDiffAt ℝ ∞ g (F.symm z) := (Q S).1
 have y : HasFDerivAt g (e : Euclidean n →L[ℝ] Euclidean m) (F.symm z) :=
   h ▸ (L.differentiableAt (by simp)).hasFDerivAt
 exact ((F.contDiffAt_symm s (show HasFDerivAt (F : Euclidean n→ Euclidean m) _ _ from y)
       (show ContDiffAt ℝ ∞ (F : Euclidean n→Euclidean m) _ from L)).contMDiffAt).contMDiffWithinAt

namespace SmoothStructure

private lemma LocalDiffeoAt.mfderiv_isInvertible {A : SmoothStructure X n} {B : SmoothStructure Y m}
    {g : X→Y} {x} (h : A.LocalDiffeoAt B g x) :
    (mfderiv A.I B.I g x).IsInvertible := by
 refine ⟨h.mfderivToContinuousLinearEquiv (by simp), rfl⟩

variable {g : X→Y}

set_option backward.isDefEq.respectTransparency false in
lemma localDiffeoAt_of_mfderiv (h : ∀ᶠ y in 𝓝 x, ContMDiffAt B.I A.I ∞ g y)
    (J : (mfderiv B.I A.I g x).IsInvertible) : B.LocalDiffeoAt A g x := by
 obtain ⟨c, u⟩ := B.exists_euclidean_chart x
 obtain ⟨d, v⟩ := A.exists_euclidean_chart (g x)
 let f : Euclidean n → Euclidean m := d ∘ (g ∘ c.symm)
 have w : c x ∈ c.symm.source := c.map_source u
 have l : c.symm (c x) = x := c.left_inv u
 have C := localDiffeoAt_of_partial c.symm w
 have D := localDiffeoAt_of_partial d v
 have N : ∀ᶠ y in 𝓝 (c x), ContMDiffAt (euclidean n).I (euclidean m).I ∞ f y := by
   have L := C.contMDiffAt.continuousAt
   have K1 := h.self_of_nhds.continuousAt
   have K : ContinuousAt (g ∘ c.symm) (c x) :=
     ContinuousAt.comp (show ContinuousAt g (c.symm (c x)) from by rwa[l]) L

   filter_upwards [c.symm.open_source.mem_nhds w, L.eventually
       (p := fun y => ContMDiffAt B.I A.I ∞ g y)
     (by simpa only [l] using h), K.preimage_mem_nhds (d.open_source.mem_nhds
      (x:= (g ∘ c.symm) (c x)) (by change g (c.symm (c x)) ∈ _; rwa[l]))] with y y0 H H'
   exact ((localDiffeoAt_of_partial d H').contMDiffAt).comp y
     (H.comp y (localDiffeoAt_of_partial c.symm y0).contMDiffAt)
 have D1 : A.LocalDiffeoAt (euclidean m) d ((g ∘ c.symm) (c x)) := by change _root_.IsLocalDiffeomorphAt A.I _ _ d (g (c.symm _)); rw[l]; exact D
 have HH : ContMDiffAt B.I A.I ∞ g (c.symm (c x)) := by rw[l]; exact h.self_of_nhds
 let a1 := HH.mdifferentiableAt (by simp)
 have j1 : (mfderiv B.I A.I g (c.symm (c x))).IsInvertible := by rwa[l]
 have P : (euclidean n).LocalDiffeoAt (euclidean m) f (c x) := localDiffeoAt_euclidean (by
   filter_upwards [N] with y q using q.contDiffAt) (by
     rw (transparency := .default) [← mfderiv_eq_fderiv]
     change (mfderiv (euclidean n).I (euclidean m).I (⇑d ∘ _) _).IsInvertible
     rw (transparency:=.default) [mfderiv_comp _ (D1.mdifferentiableAt (by simp)) (a1.comp _ (C.mdifferentiableAt (by simp))),mfderiv_comp (I:= (euclidean n).I) _ a1 (C.mdifferentiableAt (by simp))]; exact D1.mfderiv_isInvertible.comp (j1.comp C.mfderiv_isInvertible))

 have wdc : f (c x) ∈ d.symm.source := by change d (g (c.symm _)) ∈ _; rw [l]; exact d.map_source v
 refine LocalDiffeoAt.congr_of_eventuallyEq (LocalDiffeoAt.comp (LocalDiffeoAt.comp
       (localDiffeoAt_of_partial c u) P) (localDiffeoAt_of_partial d.symm wdc)) ?_
 filter_upwards [c.open_source.mem_nhds u, h.self_of_nhds.continuousAt
     (d.open_source.mem_nhds v)] with y y1 y2
 change d.symm (d (g (c.symm (c y)))) = _; rw (transparency := .default) [c.left_inv y1, d.left_inv y2]

end SmoothStructure

end

end OAI.Geometry.Manifold.Gluing
