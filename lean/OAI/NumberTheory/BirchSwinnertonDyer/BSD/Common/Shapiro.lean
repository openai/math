module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import Mathlib.Algebra.Homology.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism

/-!
# Shapiro for continuous cochains

First evaluate coinduced coefficients at the identity while keeping ambient tuples
unchanged: this is already an isomorphism on cochains. To compare tuples one then
uses the usual prism homotopy. In particular, this works without passing to a limit
even for nondiscrete coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Topology

variable {R H G : Type} [CommRing R] [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)

include hφ in
-- Variant of Cohom.Slice.exists_slice
lemma exists_slice_open :
    ∃ r : C(G, H), ∀ g h, r (g * φ h) = r g * h := by
  let s : G ⧸ φ.range → G := Quotient.out
  have : DiscreteTopology (G ⧸ φ.range) := QuotientGroup.discreteTopology hφ.isOpen_range
  have hs : Continuous s := continuous_of_discreteTopology
  have hm (g : G) : (s ↑g)⁻¹ * g ∈ φ.range :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  choose r hr using hm
  have rc : Continuous r := by
    rw [hφ.isInducing.continuous_iff]
    exact (((hs.comp (QuotientGroup.isQuotientMap_mk _).continuous).inv).mul
      continuous_id').congr (fun x => (hr x).symm)
  change ∀ g, φ (r g) = _ at hr
  refine ⟨⟨r, rc⟩, fun g h => hφ.injective ?_⟩
  change φ (r _) = φ (r g * h)
  rw [map_mul, hr, hr, QuotientGroup.mk_mul_of_mem _ (show φ h ∈ φ.range from ⟨_, rfl⟩),
    mul_assoc]

namespace CRep

variable (M : CRep R H)
variable {X Y : Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]

section Ambient
variable {ι : G →ₜ* X} {j : H →ₜ* Y}
    (u : C(Y, X)) (hu : ∀ y h, u (y * j h) = u y * ι (φ h))

/-- Shapiro with ambient tuples. -/
def ambientShapiro :
    (M.coind φ hφ).ambient ι ⟶ M.ambient j :=
  ambientMap φ (coindEval φ hφ M) u hu

theorem ambientShapiro_apply (n : ℕ) (f : (M.coind φ hφ).Amb ι n) (y) :
    (((ambientShapiro φ hφ M u hu).f n f : M.Amb j n).1 y) = (f.1 (u ∘ y)).1 1 := rfl

variable [IsTopologicalGroup X]

private def unshapiro {n : ℕ} (f : M.Amb (ι.comp φ) n) :
    (M.coind φ hφ).Amb ι n :=
  let a (x : Fin (n+1) → X) : M.coind φ hφ :=
    ⟨fun g => f.1 (fun i => x i * ι (g⁻¹)), by
      intro h g
      have e := f.equivariance (fun i => x i * ι (g⁻¹)) h⁻¹
      simpa [mul_assoc] using e⟩
  ⟨⟨a, (continuous_induced_rng (f := Subtype.val)).mpr
        (continuous_pi fun _ => f.1.continuous.comp <|
          continuous_pi fun i => (continuous_apply i).mul continuous_const)⟩, by
    intro x g
    ext g'
    change f.1 (fun i => x i * ι g * ι g'⁻¹) = f.1 (fun i => x i * ι (g' * g⁻¹)⁻¹)
    simp [mul_assoc]⟩

theorem ambientShapiro_id_isIso :
    IsIso (ambientShapiro (ι := ι) (j := ι.comp φ) φ hφ M (.id _) (fun _ _ => rfl)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  rintro (n|n)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.mpr ⟨unshapiro φ hφ M, ?_, ?_⟩
    · intro f
      ext x g
      change ((f : (M.coind φ hφ).Amb ι n).1 (fun i => x i * ι (g⁻¹))).1 1 = _
      rw [Amb.equivariance, inv_inv]
      change ((f : (M.coind φ hφ).Amb ι n).1 x).1 (1 * g) = _
      rw [one_mul]
    · intro f
      ext x
      change (f : M.Amb (ι.comp φ) n).1 (fun i => x i * ι 1⁻¹) = _
      simp
  · exact Limits.IsZero.isIso (Nonneg.isZero_neg (by omega))
      (Nonneg.isZero_neg (by omega)) _

/-- Comparison using prism homotopy: enough to be able to move vertices
equivariantly the other way as well. -/
theorem ambientShapiro_quasiIso (v : C(X, Y))
    (hv : ∀ x h, v (x * ι (φ h)) = v x * j h) :
    QuasiIso (ambientShapiro φ hφ M u hu) := by
  let a := ambientShapiro (ι := ι) (j := ι.comp φ) φ hφ M (.id _) (fun _ _ => rfl)
  let b := ambientPull (ι := ι.comp φ) (j := j) M u hu
  have : IsIso a := ambientShapiro_id_isIso φ hφ M
  have : QuasiIso b := ambientPull_quasiIso _ _ _ v hv
  have e : ambientShapiro φ hφ M u hu = a ≫ b :=
    Nonneg.hom_ext Nonneg.isZero_neg fun _ => rfl
  rw [e]
  infer_instance

end Ambient

variable [IsTopologicalGroup H]

/-- Shapiro on ordinary cochains: restrict and evaluate at 1. -/
def shapiro : (M.coind φ hφ).cochains ⟶ M.cochains :=
  map φ (coindEval φ hφ M)

/-- Homogeneous version. -/
abbrev homogeneousShapiro :
    (M.coind φ hφ).ambient (ContinuousMonoidHom.id G) ⟶
      M.ambient (ContinuousMonoidHom.id H) :=
  ambientShapiro φ hφ M ⟨φ, φ.continuous⟩ φ.map_mul

omit [IsTopologicalGroup H] in
theorem homogeneousShapiro_quasiIso :
    QuasiIso (homogeneousShapiro φ hφ M) := by
  obtain ⟨v, hv⟩ := exists_slice_open φ hφ
  exact ambientShapiro_quasiIso _ _ _ _ _ v hv

@[reassoc]
theorem shapiro_homogeneousIso :
    shapiro φ hφ M ≫ M.homogeneousIso.hom =
      (M.coind φ hφ).homogeneousIso.hom ≫ homogeneousShapiro φ hφ M := by
  refine Nonneg.hom_ext Nonneg.isZero_neg fun n => ?_
  refine ConcreteCategory.hom_ext _ _ fun f => ?_
  exact homogenize_map φ (coindEval φ hφ M) f

instance shapiro_quasiIso : QuasiIso (shapiro φ hφ M) := by
  have := homogeneousShapiro_quasiIso φ hφ M
  rw [← Category.comp_id (shapiro φ hφ M), ← M.homogeneousIso.hom_inv_id,
    ← Category.assoc, shapiro_homogeneousIso]
  infer_instance

variable {M} {N : CRep R H}

@[reassoc]
theorem shapiro_naturality (f : M ⟶ N) :
    (f.coind φ hφ).cochains ≫ shapiro φ hφ N = shapiro φ hφ M ≫ f.cochains :=
  Nonneg.hom_ext Nonneg.isZero_neg fun _ => rfl

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
