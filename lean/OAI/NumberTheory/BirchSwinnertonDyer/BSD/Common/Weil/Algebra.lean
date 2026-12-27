module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Algebraic restriction of scalars

For A finite free over R and B a finitely presented A-algebra, we construct
a finitely presented R-algebra C and a universal A-algebra map B → A ⊗[R] C.
Smoothness is preserved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Weil

variable {R A S T : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [CommRing T]

namespace BC

variable {f : R →+* S} {g : R →+* T}

/-- Left algebra structure (not instance - collisions with right). -/
@[instance_reducible]
def leftAlg (A : Type) [CommRing A] [Algebra R A] (f : R →+* S) :
    Algebra A (BC A f) :=
  (left A f).toAlgebra

/-- Right algebra structure. -/
@[instance_reducible]
def rightAlg (A : Type) [CommRing A] [Algebra R A] (f : R →+* S) :
    Algebra S (BC A f) :=
  (right A f).toAlgebra

section
attribute [local instance] rightAlg

open Module
variable {ι : Type} (b : Basis ι R A)

lemma exists_basis (f : R →+* S) :
    ∃ c : Basis ι S (BC A f), ∀ i, c i = left A f (b i) := by
  let := leftAlg A f
  let := f.toAlgebra
  let := ((right A f).comp f).toAlgebra
  have : IsScalarTower R A (BC A f) := .of_algebraMap_eq' (push A f).comm.symm
  have : IsScalarTower R S (BC A f) := .of_algebraMap_eq' rfl
  have : Algebra.IsPushout R S A (BC A f) :=
    (RingPushout.iff_algebra ..).mp (push A f).flip
  refine ⟨(b.baseChange S).map (Algebra.IsPushout.equiv R S A (BC A f)).toLinearEquiv, fun i => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, AlgEquiv.toLinearEquiv_apply,
      Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

def basis (f : R →+* S) : Basis ι S (BC A f) :=
  (exists_basis b f).choose

lemma basis_apply (f : R →+* S) (i : ι) : basis b f i = left A f (b i) :=
  (exists_basis b f).choose_spec i

variable [Fintype ι]

def coeff (f : R →+* S) : BC A f ≃+ (ι → S) :=
  (basis b f).equivFun.toAddEquiv

lemma coeff_symm_apply (v : ι → S) :
    (coeff b f).symm v = ∑ i, right A f (v i) * left A f (b i) := by
  simp [coeff, Basis.equivFun_symm_apply, Algebra.smul_def, basis_apply]
  rfl

lemma coeff_map (i : S →+* T) (h : i.comp f = g) (x : BC A f) (j : ι) :
    coeff b g (map A i h x) j = i (coeff b f x j) := by
  obtain ⟨v,rfl⟩ := (coeff b f).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  suffices map A i h ((coeff b f).symm v) = (coeff b g).symm (i ∘ v) by
    rw [this, AddEquiv.apply_symm_apply]
    rfl
  rw [coeff_symm_apply, coeff_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← RingHom.comp_apply, map_right, ← RingHom.comp_apply (map ..), map_left]
  rfl

end

attribute [local instance] leftAlg

variable [Algebra R S] [Algebra R T]

abbrev Over (R A S : Type) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] :=
  BC A (algebraMap R S)

variable (A)

@[instance_reducible]
def mapAlg (i : S →ₐ[R] T) : Over R A S →ₐ[A] Over R A T where
  __ := map A i.toRingHom i.comp_algebraMap
  commutes' := DFunLike.congr_fun (map_left A)

lemma mapAlg_apply (i : S →ₐ[R] T) (x : Over R A S) :
    mapAlg A i x = map A i.toRingHom i.comp_algebraMap x := rfl

lemma mapAlg_comp {U : Type} [CommRing U] [Algebra R U] (i : S →ₐ[R] T) (j : T →ₐ[R] U) :
    mapAlg A (j.comp i) = (mapAlg A j).comp (mapAlg A i) := by
  apply AlgHom.coe_ringHom_injective
  refine (push A _).ext ?_ ?_
  · exact ((mapAlg A (j.comp i)).comp_algebraMap).trans
      ((mapAlg A j).comp (mapAlg A i)).comp_algebraMap.symm
  · change (map _ _ (j.comp i).comp_algebraMap).comp _ =
      ((map _ _ j.comp_algebraMap).comp (map _ _ i.comp_algebraMap)).comp _
    rw [RingHom.comp_assoc, map_right, map_right, ← RingHom.comp_assoc, map_right]
    rfl

lemma mapAlg_coeff {ι : Type} [Fintype ι] (b : Module.Basis ι R A)
    (i : S →ₐ[R] T) (x : Over R A S) (j : ι) :
    coeff b _ (mapAlg A i x) j = i (coeff b _ x j) :=
  coeff_map b _ i.comp_algebraMap x j

end BC

open BC MvPolynomial
attribute [local instance] leftAlg

variable {B C : Type} [CommRing B] [CommRing C] [Algebra A B] [Algebra R C]

def Factors (u : B →ₐ[A] Over R A C) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra R S],
    Function.Bijective (fun i : C →ₐ[R] S => (mapAlg A i).comp u)

/-- Restriction is representable by the spectrum of a finitely presented R-algebra. -/
def HasAlgRes (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra A B] : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (u : B →ₐ[A] Over R A C),
    Algebra.FinitePresentation R C ∧ Factors u

section

variable {ι : Type} [Fintype ι] (b : Module.Basis ι R A)

include b

lemma hasAlgRes_poly (σ : Type) [Finite σ] :
    HasAlgRes R A (MvPolynomial σ A) := by
  let D := MvPolynomial (σ × ι) R
  let y (s : σ) : Over R A D := (coeff b _).symm (fun i => X (s,i))
  refine ⟨D, inferInstance, inferInstance, aeval y, inferInstance, ?_⟩
  intro S _ _
  have hy (f : D →ₐ[R] S) (s : σ) (i : ι) :
      coeff b _ (((mapAlg A f).comp (aeval y)) (X s)) i = f (X (s,i)) := by
    simp only [AlgHom.comp_apply, aeval_X, mapAlg_coeff, y, AddEquiv.apply_symm_apply]
  constructor
  · intro f g h
    apply algHom_ext
    rintro ⟨s,i⟩
    rw [← hy, ← hy]
    exact congr(coeff b _ ($h (X s)) i)
  · intro g
    refine ⟨aeval (fun v => coeff b _ (g (X v.1)) v.2), algHom_ext fun s => ?_⟩
    apply (coeff b _).injective
    funext i
    rw [hy]
    exact aeval_X ..

lemma HasAlgRes.quotient {B' : Type} [CommRing B'] [Algebra A B']
    (h : HasAlgRes R A B') (q : B' →ₐ[A] B) (hq : Function.Surjective q)
    (fg : (RingHom.ker q.toRingHom).FG) : HasAlgRes R A B := by
  obtain ⟨C,_,_,u,_,hu⟩ := h
  obtain ⟨s,hs⟩ := fg
  let F (v : s × ι) := coeff b _ (u v.1) v.2
  let J := Ideal.span (Set.range F)
  have cond {S} [CommRing S] [Algebra R S] (i : C →ₐ[R] S) :
      J ≤ RingHom.ker i.toRingHom ↔ RingHom.ker q.toRingHom ≤
        RingHom.ker (((mapAlg A i).comp u).toRingHom) := by
    rw [← hs]
    change Ideal.span _ ≤ _ ↔ Ideal.span _ ≤ _
    rw [Ideal.span_le, Ideal.span_le]
    constructor
    · intro h x hx
      change mapAlg A i (u x) = 0
      apply (coeff b _).injective
      rw [map_zero]
      funext j
      rw [mapAlg_coeff]
      exact h (Set.mem_range_self (f := F) (⟨x,hx⟩,j))
    · rintro h _ ⟨⟨⟨x,hx⟩,j⟩,rfl⟩
      have hx' : mapAlg A i (u x) = 0 := h hx
      change i (coeff b _ (u x) j) = 0
      rw [← mapAlg_coeff, hx', map_zero]
      rfl
  let p := Ideal.Quotient.mkₐ R J
  let v := q.liftOfSurjective hq _ ((cond p).mp (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx))
  have hv : v.comp q = (mapAlg A p).comp u := q.liftOfSurjective_comp ..
  refine ⟨_, inferInstance, inferInstance, v,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _)), ?_⟩
  intro S _ _
  have hv' (i : (C ⧸ J) →ₐ[R] S) :
      (mapAlg A (i.comp p)).comp u = ((mapAlg A i).comp v).comp q := by
    rw [mapAlg_comp, AlgHom.comp_assoc, AlgHom.comp_assoc, hv]
  constructor
  · intro i j h
    change (mapAlg A i).comp v = (mapAlg A j).comp v at h
    apply (AlgHom.cancel_right (f := p) (Ideal.Quotient.mk_surjective)).mp
    refine (hu S).injective ?_
    simp only [hv', h]
  · intro w
    obtain ⟨i, hi⟩ := (hu S).surjective (w.comp q)
    change (mapAlg A i).comp u = w.comp q at hi
    have hi' : J ≤ RingHom.ker i.toRingHom := by
      rw [cond, hi]
      intro x hx
      change w (q x) = 0
      rw [show q x = 0 from hx, map_zero]
    let j := Ideal.Quotient.liftₐ J i (fun _ hx => hi' hx)
    refine ⟨j,(AlgHom.cancel_right hq).mp ?_⟩
    rw [← hv']
    exact hi

end

lemma hasAlgRes [Module.Free R A] [Module.Finite R A] [Algebra.FinitePresentation A B] :
    HasAlgRes R A B := by
  obtain ⟨n,q,hq,fg⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  let b := Module.Free.chooseBasis R A
  exact (hasAlgRes_poly b _).quotient b q hq fg

section Smooth

variable [Module.Free R A] [Module.Finite R A]

lemma BC.squareZero [Algebra R S] (I : Ideal S) (h : I ^ 2 = ⊥) :
    Function.Surjective (mapAlg A (Ideal.Quotient.mkₐ R I)) ∧
      (RingHom.ker (mapAlg A (Ideal.Quotient.mkₐ R I)).toRingHom) ^ 2 = ⊥ := by
  let b := Module.Free.chooseBasis R A
  constructor
  · intro x
    choose y hy using fun j => Ideal.Quotient.mk_surjective (coeff b _ x j)
    refine ⟨(coeff b _).symm y, (coeff b _).injective ?_⟩
    funext j
    rw [mapAlg_coeff, AddEquiv.apply_symm_apply]
    exact hy j
  · apply bot_unique
    apply le_trans _ (show I.map (right A (algebraMap R S)) ^ 2 ≤ ⊥ by rw [← Ideal.map_pow, h, Ideal.map_bot])
    apply pow_le_pow_left'
    intro x hx
    change (mapAlg A (Ideal.Quotient.mkₐ R I)) x = 0 at hx
    obtain ⟨y,rfl⟩ := (coeff b _).symm.surjective x
    rw [coeff_symm_apply]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have h' := mapAlg_coeff A b (Ideal.Quotient.mkₐ R I) ((coeff b _).symm y) j
    rw [hx, map_zero, AddEquiv.apply_symm_apply] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp h'.symm

lemma Factors.formallySmooth {u : B →ₐ[A] Over R A C} (h : Factors u)
    [Algebra.FormallySmooth A B] : Algebra.FormallySmooth R C := by
  refine Algebra.FormallySmooth.of_comp_surjective ?_
  intro S _ _ I hI i
  obtain ⟨hs, hk⟩ := BC.squareZero (R := R) (A := A) I hI
  let w := Algebra.FormallySmooth.liftOfSurjective ((mapAlg A i).comp u) _ hs ⟨2,hk⟩
  obtain ⟨j,hj⟩ := (h S).surjective w
  change (mapAlg A j).comp u = w at hj
  refine ⟨j,(h (S ⧸ I)).injective ?_⟩
  change (mapAlg A (AlgHom.comp _ _)).comp _ = _
  rw [mapAlg_comp, AlgHom.comp_assoc, hj]
  exact Algebra.FormallySmooth.comp_liftOfSurjective _ _ hs ⟨2,hk⟩

end Smooth

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Weil
