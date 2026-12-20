module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomDual
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
Lifting maps from a vector bundle through a SES.
-/

@[expose] public section

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M N P E : X.Mod}
  {f : M.Hom N} {g : N.Hom P}

lemma _root_.Function.Exact.postcomp_projective
    {R : Type*} [CommRing R] {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (D : Type*) [AddCommGroup D] [Module R D] [Module.Projective R D]
    {u : A →ₗ[R] B} {v : B →ₗ[R] C} (h : Exact u v) :
    Exact (fun f : D →ₗ[R] A => u ∘ₗ f) (fun g => v ∘ₗ g) := by
  intro g
  constructor
  · intro hg
    let g' := g.codRestrict u.range (fun x => (h _).mp (DFunLike.congr_fun hg x))
    obtain ⟨f,hf⟩ := Module.projective_lifting_property u.rangeRestrict g'
      (LinearMap.range_eq_top.mp u.range_rangeRestrict)
    exact ⟨f, LinearMap.ext (fun x => congrArg Subtype.val (DFunLike.congr_fun hf x))⟩
  · rintro ⟨f,rfl⟩
    dsimp only
    rw [← LinearMap.comp_assoc, h.linearMap_comp_eq_zero, LinearMap.zero_comp]

lemma ShortExact.postcomp (s : ShortExact f g) (h : E.VB) :
    ShortExact (h.fp.postcomp f) (h.fp.postcomp g) where
  inj x := by
    intro a b hab
    exact LinearMap.ext fun v => s.inj x (DFunLike.congr_fun hab v)
  exact x := by
    have := (h x).free
    exact (s.exact x).postcomp_projective (E x)
  surj x := by
    have := (h x).free
    intro q
    exact Module.projective_lifting_property (g x) q (s.surj x)

lemma VB.lift (h : E.VB) (s : ShortExact f g) (vanish : (E.dual.tensor M).Acyclic)
    (φ : E.Hom P) :
    ∃ ψ : E.Hom N, g.comp ψ = φ := by
  have h' := (acyclic_iff_of_bijective (h.dualTensorEquiv M).toHom
    (fun x => (h.dualTensorEquiv M x).bijective)).mp vanish
  obtain ⟨v,hv⟩ := (s.postcomp h).surjective_sections h' ((h.fp.ihomSections P).symm φ)
  exact ⟨h.fp.ihomSections N v, (h.fp.ihomSections P).eq_symm_apply.mp hv⟩

end OAI.NumberTheory.Transcendence.ModSh
