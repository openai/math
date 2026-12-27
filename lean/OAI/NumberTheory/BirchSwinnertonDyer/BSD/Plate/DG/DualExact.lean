module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.DualInjective

/-!
# Dual exactness

Contravariant in the complex. Target an injective module; alternatively
short exact sequences with splitting after forgetting the differential.
For strict triangles, whenever also a triangle on dualizing, the connecting
morphisms are adjoint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {A B C D A' B' C' : DG} {i j k : ℤ} {R S : Type} [CommRing R] [CommRing S]
variable [Module R A] [Module R B] [Module R C] [A.Linear R] [B.Linear R] [C.Linear R]
    (M : Type) [AddCommGroup M] [Module R M]

namespace Hom

variable {f : A.Hom B i} {g : B.Hom C j}

theorem dual_exact_of_surjective (hf : f.Linear R) (hg : g.Linear R)
    (e : Exact f g) (s : Surjective g) :
    Exact (g.dualMapOver M hg) (f.dualMapOver M hf) := by
  intro φ
  constructor
  · intro h
    obtain ⟨ψ,k⟩ := g.dual_exists_desc hg s φ (fun x hx => by
      obtain ⟨x,rfl⟩ := (e x).mp hx
      exact DFunLike.congr_fun h x)
    exact ⟨ψ,dualOver.ext k⟩
  · rintro ⟨ψ,rfl⟩
    ext
    simp [e.apply_apply_eq_zero]

theorem dual_bijective (hf : f.Linear R) (h : Bijective f) :
    Bijective (f.dualMapOver M hf) := by
  refine bijective_iff_has_inverse.mpr ⟨(f.inverse h).dualMapOver M (Linear.inverse hf h),?_,?_⟩
    <;> intro <;> ext <;> simp

theorem QI.dualMapOver_of_evalH (h : f.QI) (hf : f.Linear R)
    (a : Bijective (A.evalH R M)) (b : Bijective (B.evalH R M)) :
    (f.dualMapOver M hf).QI := by
  have e : A.evalH R M ∘ (f.dualMapOver M hf).H =
      f.H.dualMapOver M hf.H ∘ B.evalH R M :=
    funext fun φ => dualOver.ext (f.evalH_dualMapOver hf φ)
  rw [QI,← a.of_comp_iff',e]
  exact (dual_bijective M hf.H h.bijective).comp b

variable [Module.Injective R M]

theorem QI.dualMapOver_inj (h : f.QI) (hf : f.Linear R) : (f.dualMapOver M hf).QI :=
  h.dualMapOver_of_evalH M hf (bijective_evalH_of_injective ..) (bijective_evalH_of_injective ..)

theorem dual_exact (hf : f.Linear R) (hg : g.Linear R) (e : Exact f g) :
    Exact (g.dualMapOver M hg) (f.dualMapOver M hf) := by
  let := hg.linear_range
  have lg : g.rangeRestrict.Linear R := hg.codRestrict _ _
  have e' : Exact f g.rangeRestrict := fun x => by rw [Subtype.ext_iff]; exact e x
  intro φ
  rw [dual_exact_of_surjective M hf lg e' g.rangeRestrict_surjective]
  constructor
  · rintro ⟨ψ,rfl⟩
    obtain ⟨ψ,rfl⟩ := g.range.ι.dual_surjective M (g.range.ι_linear R) g.range.injective_ι ψ
    exact ⟨ψ,dualOver.ext fun _ => rfl⟩
  · rintro ⟨ψ,rfl⟩
    exact ⟨g.range.ι.dualMapOver M (g.range.ι_linear R) ψ,dualOver.ext fun _ => rfl⟩

end Hom

variable {f : A.Hom B} {g : B.Hom C}

namespace SES

variable (s : SES f g)
include s

theorem dual_inj [Module.Injective R M] (hf : f.Linear R) (hg : g.Linear R) :
    SES (g.dualMapOver M hg) (f.dualMapOver M hf) :=
  ⟨g.dual_injective M hg s.surjective,Hom.dual_exact M hf hg s.exact,
    f.dual_surjective M hf s.injective⟩

theorem dual_split (hf : f.Linear R) (hg : g.Linear R)
    (p : B →ₗ[R] A) (hp : B.Graded A p) (e : LeftInverse p f) :
    SES (g.dualMapOver M hg) (f.dualMapOver M hf) :=
  ⟨g.dual_injective M hg s.surjective,Hom.dual_exact_of_surjective M hf hg s.exact s.surjective,
    fun φ => ⟨dualOver.pre M p (ofDeg_zero.mpr hp) φ,
      dualOver.ext fun x => congrArg φ (e x)⟩⟩

omit [A.Linear R] in
theorem graded_retraction [Module.Projective R C] (hf : f.Linear R) (hg : g.Linear R) :
    ∃ p : B →ₗ[R] A, B.Graded A p ∧ LeftInverse p f := by
  obtain ⟨q,dq,e⟩ := g.linear_section hg s.surjective
  let v := LinearMap.id - q.comp hg.map
  have ve (x) : v x = x - q (g x) := rfl
  choose p k using fun x => (s.exact (v x)).mp (by simp [ve,e])
  let p' : B →ₗ[R] A := {
    toFun := p
    map_add' := fun x y => s.injective (by simp [k])
    map_smul' := fun r x => s.injective (by simp [k,hf.map_smul])
  }
  refine ⟨p',?_,?_⟩
  · intro i x hx
    change A.Deg i (p x)
    apply f.deg_of₀ s.injective
    rw [k,ve]; exact hx.sub (ofDeg_zero.mp dq (g.deg₀ hx))
  · intro x
    change p (f x) = x
    apply s.injective
    simp [k,ve,s.zero]

theorem dual_proj [Module.Projective R C] (hf : f.Linear R) (hg : g.Linear R) :
    SES (g.dualMapOver M hg) (f.dualMapOver M hf) := by
  obtain ⟨p,d,e⟩ := s.graded_retraction hf hg
  exact s.dual_split M hf hg p d e

end SES

namespace Triangle

variable (hf : f.Linear R) (hg : g.Linear R)

theorem dual_zero (e : ∀ x, g (f x) = 0) (φ) :
    f.dualMapOver M hf (g.dualMapOver M hg φ) = 0 := by
  ext; simp [e]

theorem dual_iff [f.Cone.Linear R] (e : ∀ x, g (f x) = 0) :
    Triangle (g.dualMapOver M hg) (f.dualMapOver M hf) ↔
      ((f.coneDesc g e).dualMapOver M (f.coneDesc_semilinear hg e)).QI := by
  have q := (f.toDualConeOver M hf).qi_of_bijective (f.toDualConeOver_bijective M hf)
  rw [iff_lift (dual_zero M hf hg e),← q.comp_left_iff]
  apply iff_of_eq
  congr 1
  ext
  simp

theorem dual_inj [Module.Injective R M] (s : Triangle f g) :
    Triangle (g.dualMapOver M hg) (f.dualMapOver M hf) := by
  let := hf.cone
  exact (dual_iff M hf hg s.zero).mpr (s.descQI.dualMapOver_inj M _)

/-- The connecting morphism on a dual triangle is adjoint to
the original connecting morphism, with no sign. -/
theorem dual_δ (s : Triangle f g) (t : Triangle (g.dualMapOver M hg) (f.dualMapOver M hf))
    (φ c) :
    C.evalH R M (t.δ φ) c = A.evalH R M φ (s.δ c) := by
  obtain ⟨x,y,hx,hz,e,rfl,k⟩ := s.representatives c
  obtain ⟨ζ,ψ,hζ,hφ,e',rfl,k'⟩ := t.representatives φ
  rw [← k,← k',evalH_cl,evalH_cl,Hom.dualMapOver_apply,e]
  exact DFunLike.congr_fun e' y

end Triangle

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
