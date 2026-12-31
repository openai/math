module

public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve
public import Mathlib.RingTheory.RingHom.Flat

public import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBCExact

/-! # Acyclic bounded complexes of flat modules are universally acyclic

Dimension shift: to kill cohomology in degree i after tensor by M,
it's enough to kill degree i+1 after tensor by a syzygy module.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.BComplex

open _root_.OAI.Algebra Algebra.Langlands

open TensorProduct Function

variable {R : Type} [CommRing R] {P : BComplex R}

private lemma exchange {A B M : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M) (f : A →ₗ[R] B) (x : A ⊗[R] M) :
    f.rTensor M (d.lTensor A x) = d.lTensor B (f.rTensor M x) := by
  induction x with
  | tmul => rfl
  | add _ _ a b => simp [a,b]

private def Kills (P : BComplex R) (i : ℤ) :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (x : M ⊗[R] P.M),
    P.d.lTensor M x = 0 → ∃ y, P.d.lTensor M y = (P.p i).lTensor M x

private lemma shift_kills (h : P.Acyclic) [Module.Flat R P.M] (i)
    (ih : Kills P (i+1)) : Kills P i := by
  intro M _ _ x hx
  obtain ⟨F,_,_,_,f,hf⟩ : ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F)
      (_ : Module.Free R F) (f : F →ₗ[R] M), Surjective f := by
    exact ⟨_,_,_,inferInstance,_,Finsupp.linearCombination_id_surjective R M⟩
  obtain ⟨y,rfl⟩ := LinearMap.rTensor_surjective P.M hf x
  have e := rTensor_exact P.M f.exact_subtype_ker_map hf
  obtain ⟨z,hz⟩ := (e (P.d.lTensor F y)).mp ((exchange ..).trans hx)
  have ef := Module.Flat.lTensor_exact F
    (show Exact P.d P.d from fun t => ⟨h.exact _, by rintro ⟨_,rfl⟩; simp⟩)
  have dz : P.d.lTensor f.ker z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := P.M) _ f.ker.subtype_injective
    rw [map_zero, exchange, hz]
    exact (ef _).mpr ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := ih _ z dz
  have pd (y : F ⊗[R] P.M) :
      (P.p (i+1)).lTensor F (P.d.lTensor F y) = P.d.lTensor F ((P.p i).lTensor F y) := by
    induction y with
    | tmul => simp
    | add _ _ a b => simp [a,b]
  obtain ⟨t,ht⟩ := (ef ((P.p i).lTensor F y - f.ker.subtype.rTensor P.M w)).mp
    (by rw [map_sub, ← exchange, hw, exchange, hz, pd, sub_self])
  refine ⟨f.rTensor _ t, ?_⟩
  rw [← exchange, ht, map_sub, (e _).mpr ⟨_,rfl⟩, exchange, sub_zero]

lemma tensor_exact (h : P.Acyclic) [Module.Flat R P.M] (M : Type)
    [AddCommGroup M] [Module R M] :
    Exact (P.d.lTensor M) (P.d.lTensor M) := by
  obtain ⟨_,u,b⟩ := P.bound
  have kills (n : ℕ) (i) (hi : u < i+n) : Kills P i := by
    induction n generalizing i with
    | zero =>
      intro N _ _ x _
      have p : P.p i = 0 := LinearMap.ext (b i (.inr (by omega)))
      exact ⟨0, by simp [p]⟩
    | succ _ ih => exact shift_kills h i (ih _ (by omega))
  intro x
  constructor
  · intro hx
    choose y e using fun i => kills (u-i+1).toNat i (by omega) M x hx
    refine ⟨∑ i ∈ P.grades, y i, ?_⟩
    simp_rw [map_sum, e]
    clear e y hx
    induction x with
    | tmul => simp [← tmul_sum, sum_p]
    | add _ _ a b => simp [Finset.sum_add_distrib, a,b]
  · rintro ⟨y,rfl⟩
    induction y with
    | tmul => simp
    | add _ _ a b => simp [a,b]

lemma exact_after {S : Type} [CommRing S] (σ : R →+* S)
    (h : P.Acyclic) [Module.Flat R P.M]
    {M : Type} [AddCommGroup M] [Module S M]
    (d : M →ₗ[S] M) (f : P.M →ₛₗ[σ] M) (hf : IsBC f)
    (comm : ∀ x, f (P.d x) = d (f x)) :
    Exact d d := by
  obtain ⟨_,rfl⟩ : ∃ _ : Algebra R S, algebraMap R S = σ := ⟨σ.toAlgebra,rfl⟩
  have nat := hf.fromTensor_natural hf comm
  intro x
  obtain ⟨x,rfl⟩ := hf.fromTensor.surjective x
  rw [← nat, map_eq_zero_iff _ hf.fromTensor.injective, tensor_exact h S x]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,(nat y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := hf.fromTensor.surjective y
    exact ⟨y,hf.fromTensor.injective ((nat y).trans hy)⟩

open CategoryTheory
variable {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

private def restrictEnd {M : Type} [AddCommGroup M] [Module B M] (f : A ⟶ B) (u : M →ₗ[B] M) :
    Langlands.Res f.hom M →ₗ[A] Langlands.Res f.hom M :=
  Res.map (M := M) (N := M) (i := RingHom.id _) (f := f.hom) (j := f.hom) rfl u

private def restrict (P : BComplex B) (f : A ⟶ B) : BComplex A where
  M := ModuleCat.of _ (Langlands.Res f.hom P.M)
  p n := (restrictEnd f (P.p n) : _)
  d := (restrictEnd f P.d : _)
  p_p := P.p_p
  bound := P.bound
  sep := P.sep
  p_d := P.p_d
  d_d := P.d_d

lemma acyclic_square (sq : IsPushout f g i j)
    {P : BComplex B} {Q : BComplex D} (a : Map i.hom P Q) (bc : IsBC a.m)
    (h : P.Acyclic) (flat : Module.Flat A (Langlands.Res f.hom P.M)) :
    Q.Acyclic := by
  have hr : (restrict P f).Acyclic := by
    apply acyclic_of_exact
    change Exact P.d P.d
    exact fun _ => ⟨h.exact _, by rintro ⟨_,rfl⟩; simp⟩
  have : Module.Flat A (restrict P f).M := flat
  apply acyclic_of_exact
  refine exact_after g.hom hr (restrictEnd j Q.d : _) _ (bc.res sq : _) ?_
  exact fun _ => (a.d_m _).symm

private lemma prod_flat (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (m : Module.Flat R M) (n : Module.Flat R N) :
    Module.Flat R (M × N) := by
  let F (i : Fin 2) := if i = 0 then ModuleCat.of R M else ModuleCat.of R N
  have : ∀ i, Module.Flat R (F i) := Fin.forall_fin_two.mpr ⟨m,n⟩
  exact (Module.Flat.of_linearEquiv
    ((DirectSum.linearEquivFunOnFintype R _ (fun i => F i)).trans
      (LinearEquiv.piFinTwo R _)).symm : _)

/-- A perfect resolution of a complex termwise flat over the base,
over an algebra flat over that base, stays a resolution after
base change (even if comparing via homotopy-cartesian lifts). -/
lemma qi_square (sq : IsPushout f g i j) (hf : f.hom.Flat)
    {P Q : BComplex B} {P' Q' : BComplex D}
    {a : Map i.hom P P'} {b : Map i.hom Q Q'} {u : Hom P Q} {v : Hom P' Q'}
    (e : b.comp u ≈ₕ v.comp a) (ca : a.IsCart) (cb : IsBC b.m)
    (perf : P.IsPerf) (flat : Module.Flat A (Langlands.Res f.hom Q.M)) (qi : u.QI) :
    v.QI := by
  have pflat : Module.Flat A (Langlands.Res f.hom P.M) := by
    let := f.hom.toAlgebra
    have : Module.Flat A B := hf
    let := Module.compHom P.M f.hom
    have : IsScalarTower A B P.M := .of_algebraMap_smul fun _ _ => rfl
    have := perf.projective
    exact Module.Flat.trans A B P.M
  have both : Module.Flat A (Langlands.Res f.hom (cone u).M) :=
    (prod_flat _ _ flat pflat : _)
  obtain ⟨_,a₀,t,bc,eqv,h⟩ := ca
  obtain ⟨v₀,d⟩ := bc_lift bc (RingHom.id _) (b.comp u)
  have r : v₀ ≈ₕ v.comp t := bc_ext bc <|
    (Rel.of d).trans (e.trans (h.symm.post v))
  have q : v₀.QI := qi_iff.mpr (acyclic_square sq _
    (bc_coneMap d.symm bc cb) (qi_iff.mp qi) both)
  intro n
  apply (Bijective.of_comp_iff _ (eqv.qi n)).mp
  rw [show v.H n ∘ t.H n = ⇑((v.comp t).H n) from funext fun _ => (comp_H ..).symm]
  exact q.congr r n

end OAI.NumberTheory.Langlands.AG.BComplex
