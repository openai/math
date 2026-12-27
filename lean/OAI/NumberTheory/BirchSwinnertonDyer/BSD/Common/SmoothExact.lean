module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Smooth exact sequences and Tate modules
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
namespace BSD.Common

namespace CRep

/-- A SES with module topologies and projective last term is automatically
strict, since the underlying sequence of modules splits. -/
lemma StrictSES.of_moduleTopology_projective
    {R D : Type} [CommRing R] [Group D] [TopologicalSpace D]
    [TopologicalSpace R]
    {X Y Z : CRep R D} [IsModuleTopology R X] [IsModuleTopology R Y]
    [IsModuleTopology R Z] [Module.Projective R Z]
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Injective f) (hex : Function.Exact f g) (hg : Surjective g) :
    StrictSES f g := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g.hom LinearMap.id hg
  obtain ⟨t,ht⟩ := ((hex.split_tfae hf hg).out 1 2 rfl rfl).mp ⟨s,hs⟩
  have h : LeftInverse t f := LinearMap.congr_fun ht
  exact ⟨hf, hex,
    (h.isEmbedding (IsModuleTopology.continuous_of_linearMap t) f.cont).isInducing,
    ⟨⟨s, IsModuleTopology.continuous_of_linearMap s⟩, LinearMap.congr_fun hs⟩⟩

end CRep

namespace ntors

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma map_injective_of_injective (n : ℕ) (f : A →+ B) (hf : Injective f) :
    Injective (map n f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma map_exact_of_injective (n : ℕ) (f : A →+ B) (g : B →+ C)
    (hf : Injective f) (h : Function.Exact f g) :
    Function.Exact (map n f) (map n g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (h y.val).mp (congrArg Subtype.val hy)
    refine ⟨⟨x, mem_iff.mpr (hf ?_)⟩, Subtype.ext hx⟩
    rw [map_nsmul, hx, smul_val, map_zero]
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero x.val)

lemma map_surjective_of_divisible (n : ℕ) (f : A →+ B) (g : B →+ C)
    (h : Function.Exact f g) (hg : Surjective g)
    (hn : Surjective (fun x : A => n • x)) :
    Surjective (map n g) := by
  intro z
  obtain ⟨y,hy⟩ := hg z.val
  obtain ⟨x,hx⟩ := (h (n • y)).mp (by rw [map_nsmul, hy, smul_val])
  obtain ⟨t,rfl⟩ := hn x
  have e : g (y - f t) = z.val := by rw [map_sub, h.apply_apply_eq_zero, sub_zero, hy]
  exact ⟨⟨y - f t, mem_iff.mpr (by rw [smul_sub, ← map_nsmul, hx, sub_self])⟩, Subtype.ext e⟩

end ntors

namespace GS.SmoothExact

variable {K : Type} [Field K] {X Y Z : GS K} {i : X ⟶ Y} {j : Y ⟶ Z}
  (h : SmoothExact i j) (p : Nat.Primes)
include h

lemma injective_onTp : Injective (i.onTp p) :=
  Tate.map_injective _ (h.injective _)

lemma exact_onTp : Function.Exact (i.onTp p) (j.onTp p) :=
  Tate.map_exact _ _ (h.injective _) (h.exact _)

lemma injective_onVp : Injective (i.onVp p) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (h.injective_onTp p)

lemma exact_onVp : Function.Exact (i.onVp p) (j.onVp p) :=
  Module.Flat.lTensor_exact _ (h.exact_onTp p)

lemma injective_onVpC [Algebra ℚ_[p] ℂ] : Injective (i.onVpC p) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (h.injective_onVp p)

lemma exact_onVpC [Algebra ℚ_[p] ℂ] :
    Function.Exact (i.onVpC p) (j.onVpC p) :=
  Module.Flat.lTensor_exact _ (h.exact_onVp p)

lemma strictSES_onGalPts [X.LocallyFiniteType] [Y.LocallyFiniteType] [Z.LocallyFiniteType] :
    CRep.StrictSES i.onGalPts j.onGalPts :=
  .of_discrete (h.injective _) (h.exact _) (h.surjective_app _)

variable [X.FiniteType] [X.GeomConnected]

lemma strictSES_ctors [Y.LocallyFiniteType] [Z.LocallyFiniteType] (n : ℕ) [NeZero (n : K)] :
    CRep.StrictSES (i.onGalPts.ctors n) (j.onGalPts.ctors n) :=
  have := h.isSmooth
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) n
  .of_discrete
    (ntors.map_injective_of_injective _ _ (h.injective _))
    (ntors.map_exact_of_injective _ _ _ (h.injective _) (h.exact _))
    (ntors.map_surjective_of_divisible _ _ _ (h.exact _) (h.surjective_app _)
      (X.surjective_nsmul _ _))

variable [NeZero (p.val : K)]

lemma strictSES_ctorsP [Y.LocallyFiniteType] [Z.LocallyFiniteType] (n : ℕ) :
    CRep.StrictSES (i.onGalPts.ctorsP p n) (j.onGalPts.ctorsP p n) :=
  have : NeZero ((p.val ^ n : ℕ) : K) := by rw [Nat.cast_pow]; infer_instance
  have a := h.strictSES_ctors (p.val ^ n)
  .of_discrete a.injective a.exact a.surjective

lemma surjective_onTp : Surjective (j.onTp p) :=
  have := h.isSmooth
  Tate.map_surjective _ _ (h.surjective_app _) (h.exact _) (X.surjective_nsmul_ac p)

lemma surjective_onVp : Surjective (j.onVp p) :=
  LinearMap.lTensor_surjective _ (h.surjective_onTp p)

lemma surjective_onVpC [Algebra ℚ_[p] ℂ] : Surjective (j.onVpC p) :=
  LinearMap.lTensor_surjective _ (h.surjective_onVp p)

variable [Y.FiniteType] [Z.FiniteType] [Y.IsSmooth] [Z.IsSmooth]

lemma strictSES_onTpRep : CRep.StrictSES (i.onTpRep p) (j.onTpRep p) :=
  have := h.isSmooth
  .of_moduleTopology_projective (h.injective_onTp p) (h.exact_onTp p) (h.surjective_onTp p)

open scoped BSD.ModuleTop in
lemma strictSES_onVpRep [X.IsSmooth] : CRep.StrictSES (i.onVpRep p) (j.onVpRep p) :=
  .of_moduleTopology_projective (h.injective_onVp p) (h.exact_onVp p) (h.surjective_onVp p)

end GS.SmoothExact
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
