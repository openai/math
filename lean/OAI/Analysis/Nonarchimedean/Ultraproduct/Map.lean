module

public import OAI.Analysis.Nonarchimedean.ContractiveHom
public import OAI.Analysis.Nonarchimedean.Ultraproduct.Basic
public import OAI.Analysis.Nonarchimedean.Ultrametric.Units

/-!
# Morphisms into metric ultraproducts

A family of contractions with fixed source induces a contraction into the
ultraproduct. In particular the diagonal into an ultrapower is an isometry.
Componentwise contractions also induce maps between ultraproducts.

In complete ultrametric rings a representative of a unit consists eventually
of units whose inverses are bounded in norm. Conversely, these two conditions
give a representative of the inverse.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Ring

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

variable {ι : Type*} {A : Type*} {R S T : ι → Type*}

section Map

variable [SeminormedRing A] [∀ i, SeminormedCommRing (R i)]
  [∀ i, SeminormedCommRing (S i)] [∀ i, SeminormedCommRing (T i)]

variable {U : Ultrafilter ι}

lemma EventuallyNormBounded.ofFamily (f : ∀ i, A →+*₁ R i) (x : A) :
    EventuallyNormBounded U (fun i => f i x) :=
  ⟨_, Eventually.of_forall fun i => (f i).norm_le x⟩

lemma EventuallyNormBounded.map {x : ∀ i, R i} (hx : EventuallyNormBounded U x) (f : ∀ i, R i →+*₁ S i) :
    EventuallyNormBounded U (fun i => f i (x i)) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i hi => ((f i).norm_le _).trans hi⟩

variable [∀ i, NormOneLeOne (R i)] [∀ i, NormOneLeOne (S i)] [∀ i, NormOneLeOne (T i)]

variable (U)

/-- Family of contractions assembling to one with target the ultraproduct. -/
def ofFamily (f : ∀ i, A →+*₁ R i) : A →+*₁ Ultraproduct U R where
  toRingHom := mk.comp ((RingHom.pi fun i => (f i).toRingHom).codRestrict
    (boundedSubring U R) (fun x => EventuallyNormBounded.ofFamily f x))
  norm_le' x := (Represents.mk _).norm_le (Eventually.of_forall fun i => (f i).norm_le x)

lemma ofFamily_represents (f : ∀ i, A →+*₁ R i) (x : A) :
    Represents (fun i => f i x) (ofFamily U f x) :=
  Represents.mk ⟨_, EventuallyNormBounded.ofFamily f x⟩

lemma ofFamily_isometry (f : ∀ i, A →+*₁ R i) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (ofFamily U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((ofFamily_represents U f x).dist (ofFamily_represents U f y))
      (tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.dist_eq x y).symm))

section Diagonal

variable (B : Type*) [SeminormedCommRing B] [NormOneLeOne B]

/-- Constant-sequence map into the metric ultrapower. -/
def diagonal : B →+*₁ Ultraproduct U (fun _ => B) := ofFamily U (fun _ => .id B)

lemma diagonal_isometry : Isometry (diagonal U B) :=
  ofFamily_isometry U (fun _ => .id B) (Eventually.of_forall fun _ => isometry_id)

variable {B}

lemma diagonal_represents (x : B) : Represents (fun _ => x) (diagonal U B x) :=
  ofFamily_represents U (fun _ => .id B) x

@[simp] lemma norm_diagonal (x : B) : ‖diagonal U B x‖ = ‖x‖ :=
  tendsto_nhds_unique (diagonal_represents U x).norm tendsto_const_nhds

lemma diagonal_represents_iff (x : B) (y : ι → B) :
    Represents y (diagonal U B x) ↔ Tendsto y U (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero, (diagonal_represents U x).iff_dist_tendsto]
  simp_rw [dist_comm x]

end Diagonal

lemma exists_map (f : ∀ i, R i →+*₁ S i) (a : Ultraproduct U R) :
    ∃ b : Ultraproduct U S, ∀ x, Represents x a → Represents (fun i => f i (x i)) b := by
  obtain ⟨b, hb⟩ := (a.represents.bounded.map f).exists_rep
  exact ⟨b, fun x hx => hb.iff_dist_tendsto.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (f i).dist_le _ _)
      (a.represents.iff_dist_tendsto.mp hx))⟩

/-- Componentwise map on the metric ultraproduct. -/
def map (f : ∀ i, R i →+*₁ S i) : Ultraproduct U R →+*₁ Ultraproduct U S := by
  choose g hg using exists_map U f
  have hg' (a : Ultraproduct U R) := hg a _ a.represents
  exact
    { toFun := g
      map_zero' := (hg _ _ .zero).eq .zero (Eventually.of_forall fun i => (f i).map_zero)
      map_one' := (hg _ _ .one).eq .one (Eventually.of_forall fun i => (f i).map_one)
      map_add' := fun a b =>
        (hg _ _ (a.represents.add b.represents)).eq ((hg' a).add (hg' b))
          (Eventually.of_forall fun i => (f i).map_add _ _)
      map_mul' := fun a b =>
        (hg _ _ (a.represents.mul b.represents)).eq ((hg' a).mul (hg' b))
          (Eventually.of_forall fun i => (f i).map_mul _ _)
      norm_le' := fun a => le_of_tendsto_of_tendsto' (hg' a).norm a.represents.norm
        (fun i => (f i).norm_le _) }

lemma Represents.map {U} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (f : ∀ i, R i →+*₁ S i) :
    Represents (fun i => f i (x i)) (Ultraproduct.map U f a) :=
  (Ultraproduct.exists_map U f a).choose_spec x hx

lemma map_isometry (f : ∀ i, R i →+*₁ S i) (h : ∀ᶠ i in U, Isometry (f i)) :
    Isometry (map U f) :=
  isometry_iff_dist_eq.mpr fun x y =>
    tendsto_nhds_unique ((x.represents.map f).dist (y.represents.map f))
      ((x.represents.dist y.represents).congr' (h.mono fun _ hi => (hi.dist_eq _ _).symm))

lemma map_id : map U (fun i => .id (R i)) = ContractiveHom.id (Ultraproduct U R) :=
  ContractiveHom.ext fun x => (x.represents.map fun i => .id (R i)).unique x.represents

lemma map_comp (f : ∀ i, R i →+*₁ S i) (g : ∀ i, S i →+*₁ T i) :
    map U (fun i => (g i).comp (f i)) = (map U g).comp (map U f) :=
  ContractiveHom.ext fun x =>
    (x.represents.map fun i => (g i).comp (f i)).unique ((x.represents.map f).map g)

lemma ofFamily_comp (f : ∀ i, A →+*₁ R i) (g : ∀ i, R i →+*₁ S i) :
    ofFamily U (fun i => (g i).comp (f i)) = (map U g).comp (ofFamily U f) :=
  ContractiveHom.ext fun x =>
    (ofFamily_represents U (fun i => (g i).comp (f i)) x).unique ((ofFamily_represents U f x).map g)

lemma map_congr (f g : ∀ i, R i →+*₁ S i) (h : ∀ᶠ i in U, f i = g i) :
    map U f = map U g :=
  ContractiveHom.ext fun x =>
    (x.represents.map f).eq (x.represents.map g) (h.mono fun _ hi => DFunLike.congr_fun hi _)

end Map

namespace Represents

lemma isUnit [∀ i, SeminormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
    {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}
    (hx : Represents x a) (hu : ∀ᶠ i in U, IsUnit (x i)) (hi : EventuallyNormBounded U fun i => (x i)⁻¹ʳ) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := hi.exists_rep
  exact .of_mul_eq_one b ((hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _))

variable [∀ i, NormedCommRing (R i)] [∀ i, NormOneLeOne (R i)]
  [∀ i, IsUltrametricDist (R i)] [∀ i, HasSummableGeomSeries (R i)]
  {U : Ultrafilter ι} {x : ∀ i, R i} {a : Ultraproduct U R}

lemma isUnit_iff (hx : Represents x a) :
    IsUnit a ↔ (∀ᶠ i in U, IsUnit (x i)) ∧ EventuallyNormBounded U (fun i => (x i)⁻¹ʳ) := by
  refine ⟨fun ha => ?_, fun h => hx.isUnit h.1 h.2⟩
  have h := ((hx.mul a⁻¹ʳ.represents).sub .one).eventually_norm_lt (r := 1) (by
    rw [Ring.mul_inverse_cancel _ ha, sub_self, norm_zero]
    exact zero_lt_one)
  refine ⟨h.mono fun _ hi => (Ultrametric.isUnit_of_approx_right_inverse hi).1, ?_⟩
  obtain ⟨C, hC⟩ := a⁻¹ʳ.represents.bounded
  exact ⟨C, (h.and hC).mono fun _ hi =>
    (Ultrametric.isUnit_of_approx_right_inverse hi.1).2.le.trans hi.2⟩

lemma eventually_isUnit (hx : Represents x a) (ha : IsUnit a) : ∀ᶠ i in U, IsUnit (x i) :=
  (hx.isUnit_iff.mp ha).1

lemma inverse (hx : Represents x a) (ha : IsUnit a) : Represents (fun i => (x i)⁻¹ʳ) a⁻¹ʳ := by
  obtain ⟨hu, hi⟩ := hx.isUnit_iff.mp ha
  obtain ⟨b, hb⟩ := hi.exists_rep
  have h := (hx.mul hb).eq .one (hu.mono fun _ => Ring.mul_inverse_cancel _)
  rwa [← mul_one a⁻¹ʳ, ← h, Ring.inverse_mul_cancel_left _ _ ha]

end Represents

end OAI.Analysis.Nonarchimedean.Ultraproduct
