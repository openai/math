module

public import OAI.NumberTheory.Transcendence.Geo.An.PrincipalFlat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.FlatThick
public import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import Mathlib.RingTheory.Smooth.Fiber

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Scheme.Hom

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {i : T ⟶ S} {j : Y ⟶ X} {g : Y ⟶ T}

private lemma map_hyp {p} (h : i.IsHypersurface p) (x : T) (s) (e : i x = s) :
    Function.Surjective (i.mapOs' x s e) ∧
      (∀ a, i.mapOs' x s e a = 0 → p s ∣ a) := by
  subst s
  have := h.closed
  exact ⟨SurjectiveOnStalks.stalkMap_surjective i x, fun a => (h.mapOs_zero_iff x a).mp⟩

private lemma square {p} (h : i.IsHypersurface p) (sq : IsPullback j g f i)
    (x : Y) :
    ∃ u, (g.mapOs x).comp u = (j.mapOs x).comp (f.mapOs (j x)) ∧
      Function.Surjective u ∧ ∀ a, u a = 0 → p (f (j x)) ∣ a := by
  have e : i (g x) = f (j x) := congr($(sq.w.symm) x)
  refine ⟨_,?_,map_hyp h _ _ e⟩
  exact (comp_mapOs' g i x _ _ rfl e).symm.trans
    (by generalize_proofs; simp only [← sq.w]; exact comp_mapOs' j f x _ _ rfl rfl)

variable {p : S.Raw}

lemma flat_of_principal [IsLocallyNoetherian S] [IsLocallyNoetherian X]
    (h : i.IsHypersurface p) (sq : IsPullback j g f i) [Flat g] (x : Y)
    (reg : IsRegular (f.rawMap p (j x))) : (f.mapOs (j x)).Flat := by
  obtain ⟨_,e,hp,kp⟩ := square h sq x
  obtain ⟨hq,kq⟩ := map_hyp (h.pull sq.flip) x _ rfl
  refine .of_principal (p (f (j x))) _ _ hp hq e.symm
    (fun _ a => Ideal.mem_span_singleton.mpr (kp _ a))
    (fun _ a => Ideal.mem_span_singleton.mpr (kq _ a)) reg.1 ?_ (Flat.stalkMap ..)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact (h.pull sq.flip).nonunit x

open IsLocalRing TensorProduct

private lemma smooth_aux {R A : Type} [CommRing R] [CommRing A]
    [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing R]
    (f : R →+* A) [IsLocalHom f] (hf : f.EssFiniteType) (fl : f.Flat)
    {t} (ht : ¬ IsUnit t) (surj : ∀ y, ∃ x, f t ∣ y - f x) : f.FormallySmooth := by
  let k := ResidueField R
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := hf
  have : Module.Flat R A := fl
  have : IsLocalHom (algebraMap R A) := ‹IsLocalHom f›
  have : Algebra.FormallySmooth k (k ⊗[R] A) := by
    rw [← RingHom.formallySmooth_algebraMap]
    refine .of_bijective ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨y,rfl⟩ := mk_surjective R A k residue_surjective y
    obtain ⟨x,a,ha⟩ := surj y
    use x • (1 : k)
    have h : t • (1 : k) = 0 := by
      rw [Algebra.smul_def,mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    have : y = t • a + x • (1 : A) := by
      rw [Algebra.smul_def,Algebra.smul_def,mul_one]; exact sub_eq_iff_eq_add.mp ha
    change (x • (1 : k)) ⊗ₜ[R] (1 : A) = (1 : k) ⊗ₜ[R] y
    rw [this,tmul_add, ← smul_tmul t,h,zero_tmul,zero_add, smul_tmul]
  obtain ⟨P,M,fp,_⟩ := (Algebra.essFiniteType_iff_exists_subalgebra (R := R) (S := A)).mp inferInstance
  have := Algebra.FinitePresentation.of_finiteType.mp fp
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M

lemma etaleAt_of_principal [IsLocallyNoetherian S] [IsLocallyNoetherian X]
    [LocallyOfFinitePresentation f]
    (h : i.IsHypersurface p) (sq : IsPullback j g f i) [IsIso g] (x : Y)
    (reg : IsRegular (f.rawMap p (j x))) : f.EtaleAt (j x) := by
  have hj := h.pull sq.flip
  have t : ¬ IsUnit (p (f (j x))) := fun he => hj.nonunit x (he.map (f.mapOs _))
  have sm : f.SmoothAt (j x) := by
    refine ⟨fpAt _ _, smooth_aux _ (fpAt f _).essFiniteType
      (flat_of_principal h sq x reg) t (fun b => ?_)⟩
    obtain ⟨u,e,hp,_⟩ := square h sq x
    have sur : Function.Surjective ((g.mapOs x).comp u) :=
      (show Function.Surjective (g.mapOs x) from
        SurjectiveOnStalks.stalkMap_surjective g x).comp hp
    rw [e] at sur
    obtain ⟨a,ha⟩ := sur (j.mapOs x b)
    exact ⟨a,(hj.mapOs_zero_iff x _).mp (by rw [map_sub]; exact sub_eq_zero.mpr ha.symm)⟩
  exact sm.etaleAt ((sm.rdim_baseChange sq).symm.trans (g.etaleAt x).rdim)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
