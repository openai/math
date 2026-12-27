module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothen.Parameters
public import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.RingHom.StandardSmooth

/-! # Lifting and coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

variable {R B C P W A T : Type} [CommRing R] [CommRing B] [CommRing C]
    [CommRing P] [CommRing W] [CommRing A] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R P] [Algebra R W] [Algebra R A] [Algebra R T]
    {n : ℕ}

open TrivSqZeroExt
open scoped TensorProduct

structure Tiny (q : A →ₐ[R] T) : Prop where
  surj : Function.Surjective q
  sq : RingHom.ker q ^ 2 = ⊥

abbrev FS (f : B →ₐ[R] C) : Prop := f.toRingHom.FormallySmooth
abbrev FE (f : B →ₐ[R] C) : Prop := f.toRingHom.FormallyEtale

lemma FE.fs {f : B →ₐ[R] C} (hf : FE f) : FS f := by
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallyEtale B C := hf
  exact inferInstanceAs (Algebra.FormallySmooth B C)

lemma fe_loc (M : Submonoid B) [Algebra B C] [IsScalarTower R B C]
    [IsLocalization M C] : FE (alg R B C) :=
  RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization M)

lemma FS.lift {f : B →ₐ[R] C} (hf : FS f) {q : A →ₐ[R] T} (hq : Tiny q)
    {u : C →ₐ[R] T} {v : B →ₐ[R] A} (h : q.comp v = u.comp f) :
    ∃ g : C →ₐ[R] A, q.comp g = u ∧ g.comp f = v := by
  let := f.toRingHom.toAlgebra
  let := v.toRingHom.toAlgebra
  let := (q.comp v).toRingHom.toAlgebra
  have : Algebra.FormallySmooth B C := hf
  let u' : C →ₐ[B] T := { u with commutes' := DFunLike.congr_fun h.symm }
  let q' : A →ₐ[B] T := { q with commutes' := fun _ => rfl }
  have : IsScalarTower R B A := .of_algebraMap_eq (fun r => (v.commutes r).symm)
  have : IsScalarTower R B C := .of_algebraMap_eq (fun r => (f.commutes r).symm)
  let g := Algebra.FormallySmooth.liftOfSurjective u' q' hq.surj ⟨2,hq.sq⟩
  exact ⟨g.restrictScalars R,AlgHom.ext
    (Algebra.FormallySmooth.liftOfSurjective_apply u' q' _ _),AlgHom.ext g.commutes⟩

lemma FE.ext {f : B →ₐ[R] C} (hf : FE f) {q : A →ₐ[R] T} (hq : Tiny q)
    {u v : C →ₐ[R] A} (h : q.comp u = q.comp v) (he : u.comp f = v.comp f) :
    u = v := by
  let := f.toRingHom.toAlgebra
  let := (v.comp f).toRingHom.toAlgebra
  have : Algebra.FormallyEtale B C := hf
  let u' : C →ₐ[B] A := { u with commutes' := DFunLike.congr_fun he }
  let v' : C →ₐ[B] A := { v with commutes' := fun _ => rfl }
  have : u' = v' := Algebra.FormallyUnramified.ext' q.toRingHom ⟨2,hq.sq⟩ _ _
    (DFunLike.congr_fun h)
  have he' := DFunLike.congr_fun this
  exact AlgHom.ext he'


lemma tiny_mk (I : Ideal A) (h : I^2 = ⊥) : Tiny (Ideal.Quotient.mkₐ R I) :=
  ⟨Ideal.Quotient.mk_surjective, by change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = _; simpa⟩

lemma fs_of {f : B →ₐ[R] C}
    (h : ∀ {A : Type} [CommRing A] [Algebra R A] (I : Ideal A), I^2 = ⊥ →
      ∀ (u : C →ₐ[R] A ⧸ I) (v : B →ₐ[R] A), (Ideal.Quotient.mkₐ R I).comp v = u.comp f →
        ∃ g : C →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp g = u ∧ g.comp f = v) :
    FS f := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R B C := .of_algebraMap_eq (fun r => (f.commutes r).symm)
  apply Algebra.FormallySmooth.of_comp_surjective
  intro A _ _ I sq u
  let := ((algebraMap B A).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B A := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨g,hg,he⟩ := h I sq (u.restrictScalars R) (alg R B A)
    (AlgHom.ext (fun x => (u.commutes x).symm))
  refine ⟨{ g with commutes' := DFunLike.congr_fun he },?_⟩
  have hv := DFunLike.congr_fun hg
  exact AlgHom.ext hv

lemma FS.flat [Module.Flat R C] [IsNoetherianRing R]
    [Algebra.EssFiniteType R B] [Algebra.EssFiniteType R C]
    {f : B →ₐ[R] C} (hf : FS f) : f.toRingHom.Flat := by
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallySmooth B C := hf
  let g : B ⊗[R] C →ₐ[B] C :=
    { (pair f (.id _ _)) with commutes' := DFunLike.congr_fun (pair_fst ..) }
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing R B
  have := Algebra.EssFiniteType.isNoetherianRing B (B ⊗[R] C)
  exact Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing g (fun x =>
    ⟨snd R B C x,DFunLike.congr_fun (pair_snd f (.id _ _)) x⟩)

abbrev Twin (a : B →ₐ[R] C) (b : W →ₐ[R] C) : Prop := FS (pair a b)

lemma twin_of {a : B →ₐ[R] C} {b : W →ₐ[R] C}
    (h : ∀ {A : Type} [CommRing A] [Algebra R A] (I : Ideal A), I^2 = ⊥ →
      ∀ (u : C →ₐ[R] A ⧸ I) (v : B →ₐ[R] A) (w : W →ₐ[R] A),
        (Ideal.Quotient.mkₐ R I).comp v = u.comp a →
        (Ideal.Quotient.mkₐ R I).comp w = u.comp b →
        ∃ g : C →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp g = u ∧
          g.comp a = v ∧ g.comp b = w) :
    Twin a b := by
  apply fs_of
  intro A _ _ I sq u t ht
  obtain ⟨g,hg,ha,hb⟩ := h I sq u (t.comp (fst ..)) (t.comp (snd ..))
    (by rw [← AlgHom.comp_assoc,ht,AlgHom.comp_assoc,pair_fst])
    (by rw [← AlgHom.comp_assoc,ht,AlgHom.comp_assoc,pair_snd])
  exact ⟨g,hg,tensor_ext (by rw [AlgHom.comp_assoc,pair_fst,ha])
    (by rw [AlgHom.comp_assoc,pair_snd,hb])⟩

lemma Twin.lift {a : B →ₐ[R] C} {b : W →ₐ[R] C} (h : Twin a b)
    {q : A →ₐ[R] T} (hq : Tiny q) {u : C →ₐ[R] T} {v : B →ₐ[R] A} {w : W →ₐ[R] A}
    (hv : q.comp v = u.comp a) (hw : q.comp w = u.comp b) :
    ∃ g : C →ₐ[R] A, q.comp g = u ∧ g.comp a = v ∧ g.comp b = w := by
  have : q.comp (pair v w) = u.comp (pair a b) := by
    rw [comp_pair,comp_pair,hv,hw]
  obtain ⟨g,hg,he⟩ := FS.lift h hq this
  exact ⟨g,hg,by rw [← pair_fst a b,← AlgHom.comp_assoc,he,pair_fst],
    by rw [← pair_snd a b,← AlgHom.comp_assoc,he,pair_snd]⟩

lemma twin_loc (M : Submonoid (B ⊗[R] W))
    [Algebra (B ⊗[R] W) C] [IsScalarTower R (B ⊗[R] W) C] [IsLocalization M C] :
    Twin ((alg R _ C).comp (fst R B W)) ((alg R _ C).comp (snd R B W)) := by
  have he : pair _ _ = alg R (B ⊗[R] W) C := tensor_ext (pair_fst _ _) (pair_snd _ _)
  rw [Twin,he]
  exact (fe_loc M).fs

lemma twin_scalar (b : W →ₐ[R] C) (hb : FS b) : Twin (alg R R C) b := by
  apply twin_of
  intro A _ _ I sq u v w _ hw
  obtain ⟨g,hg,he⟩ := hb.lift (tiny_mk I sq) hw
  exact ⟨g,hg,Subsingleton.elim _ _,he⟩

lemma twin_transfer (a : B →ₐ[R] C) (b : W →ₐ[R] C)
    {s : P →ₐ[R] W} (hs : FE s) : Twin a (b.comp s) ↔ Twin a b := by
  constructor
  · intro h
    apply twin_of
    intro A _ _ I sq u v w hv hw
    obtain ⟨g,hg,ha,he⟩ := h.lift (tiny_mk I sq) hv (w := w.comp s)
      (by rw [← AlgHom.comp_assoc,hw,AlgHom.comp_assoc])
    exact ⟨g,hg,ha,hs.ext (tiny_mk I sq) (by rw [← AlgHom.comp_assoc,hg,hw]) he⟩
  · intro h
    apply twin_of
    intro A _ _ I sq u v w hv hw
    obtain ⟨w,h',rfl⟩ := hs.fs.lift (tiny_mk I sq) (u := u.comp b) hw
    obtain ⟨g,hg,ha,he⟩ := h.lift (tiny_mk I sq) hv h'
    exact ⟨g,hg,ha,by rw [← AlgHom.comp_assoc,he]⟩

open MvPolynomial

def Axis (R : Type) [CommRing R] [Algebra R P] (z : Fin n → P) : Prop :=
  FE (aeval (R := R) z)

namespace Axis

variable {z : Fin n → P}

lemma extend (h : Axis R z) {i : P →ₐ[R] A} (hi : FE i) : Axis R (i ∘ z) := by
  have he : aeval (i ∘ z) = i.comp (aeval z) := MvPolynomial.algHom_ext (by simp)
  rw [Axis,he]
  exact RingHom.FormallyEtale.comp h hi

variable (R P) in
lemma exists_axis [Algebra.IsStandardSmooth R P] : ∃ (n : ℕ) (z : Fin n → P), Axis R z := by
  have : (algebraMap R P).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨n,g,hg,he⟩ := this.exists_etale_mvPolynomial
  let i : MvPolynomial (Fin n) R →ₐ[R] P := { g with commutes' := DFunLike.congr_fun hg }
  have heq : aeval (fun j => g (X j)) = i :=
    MvPolynomial.algHom_ext (fun _ => aeval_X _ _)
  refine ⟨n,fun j => g (X j), ?_⟩
  rw [Axis,heq]
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) P := he
  exact this.formallyEtale

lemma lift (h : Axis R z) {q : A →ₐ[R] T} (hq : Tiny q)
    (u : P →ₐ[R] T) (v : Fin n → A) (hv : ∀ j, q (v j) = u (z j)) :
    ∃ g : P →ₐ[R] A, q.comp g = u ∧ ∀ j, g (z j) = v j := by
  have : q.comp (aeval v) = u.comp (aeval z) :=
    MvPolynomial.algHom_ext (by simp [hv])
  obtain ⟨g,hg,he⟩ := (FE.fs h).lift hq this
  exact ⟨g,hg,fun j => by simpa using DFunLike.congr_fun he (X j)⟩

lemma ext (h : Axis R z) {q : A →ₐ[R] T} (hq : Tiny q)
    {u v : P →ₐ[R] A} (he : q.comp u = q.comp v) (hz : ∀ j, u (z j) = v (z j)) :
    u = v :=
  FE.ext h hq he (MvPolynomial.algHom_ext (by simp [hz]))

lemma twin [Algebra B C] [IsScalarTower R B C] [Algebra.FormallySmooth B C]
    (h : Axis R z) (b : P →ₐ[R] C) (d : Fin n → Derivation B C C)
    (hd : ∀ i j, d i (b (z j)) = if i = j then 1 else 0) :
    Twin (alg R B C) b := by
  apply twin_of
  intro A _ _ I sq u v w hv hw
  let := v.toRingHom.toAlgebra
  have : IsScalarTower R B A := .of_algebraMap_eq (fun r => (v.commutes r).symm)
  let u' : C →ₐ[B] A ⧸ I := { u with commutes' := DFunLike.congr_fun hv.symm }
  obtain ⟨g,hg,he⟩ := Smoothen.lift_coord d hd I sq (w ∘ z) u'
    (by simp) (fun j => DFunLike.congr_fun hw.symm (z j))
  have hg' : (Ideal.Quotient.mkₐ R I).comp (g.restrictScalars R) = u := by
    have hv' := DFunLike.congr_fun hg
    exact AlgHom.ext hv'
  refine ⟨_,hg',AlgHom.ext g.commutes,h.ext (tiny_mk I sq) ?_ he⟩
  rw [← AlgHom.comp_assoc,hg',hw]

lemma twin_matrix [Algebra B C] [IsScalarTower R B C] [Algebra.FormallySmooth B C]
    (h : Axis R z) (b : P →ₐ[R] C) (d : Fin n → Derivation B C C)
    (D : Matrix (Fin n) (Fin n) C) (hd : ∀ i j, D i j = d j (b (z i))) (hD : IsUnit D.det) :
    Twin (alg R B C) b := by
  refine h.twin b (fun i => ∑ j, D⁻¹ j i • d j) ?_
  intro i j
  simp only [Smoothen.deriv_sum_apply, Derivation.smul_apply, smul_eq_mul, ← hd]
  calc
    _ = (D * D⁻¹) j i := by simp only [Matrix.mul_apply, mul_comm]
    _ = _ := by simp only [Matrix.mul_nonsing_inv _ hD,Matrix.one_apply,eq_comm (a := j)]

end Axis

section

variable (R A) (M : Type) [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

lemma tiny_fst : Tiny (fstHom R A M) := by
  refine ⟨fun a => ⟨⟨a,0⟩,rfl⟩, ?_⟩
  rw [sq]
  refine bot_unique (Ideal.mul_le.mpr (fun x (hx : x.fst = 0) y (hy : y.fst = 0) => ?_))
  show x*y = 0
  ext <;> simp [hx,hy]

end

namespace Axis

variable {z : Fin n → P}

lemma dual (h : Axis R z) (b : P →ₐ[R] C) (v : Fin n → C) :
    ∃ D : P →ₐ[R] DualNumber C, (fstHom R C C).comp D = b ∧
      ∀ i, (D (z i)).snd = v i := by
  obtain ⟨D,hD,he⟩ := h.lift (tiny_fst R C C) b
    (fun i => ⟨b (z i),v i⟩) (fun _ => rfl)
  exact ⟨D,hD,fun i => by rw [he]; rfl⟩



lemma dual_ext (h : Axis R z) {u v : P →ₐ[R] DualNumber C}
    (he : (fstHom R C C).comp u = (fstHom R C C).comp v)
    (hz : ∀ i, (u (z i)).snd = (v (z i)).snd) :
    u = v :=
  h.ext (tiny_fst R C C) he (fun i =>
    TrivSqZeroExt.ext (DFunLike.congr_fun he _) (hz i))

lemma dual_data [Algebra B C] [IsScalarTower R B C]
    (h : Axis R z) {b : P →ₐ[R] C} (hb : Twin (alg R B C) b)
    (v : Fin n → C) :
    ∃ (D : C →ₐ[R] DualNumber C) (d : Derivation B C C),
      (fstHom R C C).comp D = .id _ _ ∧
      D.comp (alg R B C) = (inlAlgHom R C C).comp (alg R B C) ∧
      (∀ x, (D x).snd = d x) ∧ (∀ i, d (b (z i)) = v i) := by
  obtain ⟨u,hu,hv⟩ := h.dual b v
  obtain ⟨D,hD,hc,he⟩ := hb.lift (tiny_fst R C C) (u := .id R C)
    (v := (inlAlgHom R C C).comp (alg R B C)) rfl hu
  have hf x : (D x).fst = x := DFunLike.congr_fun hD x
  let d : C →ₗ[B] C := {
    toFun := fun x => (D x).snd
    map_add' := by simp
    map_smul' := by
      intro r x
      have : D (algebraMap B C r) = inl (algebraMap B C r) :=
        DFunLike.congr_fun hc r
      simp [Algebra.smul_def,this] }
  have hd x y : d (x*y) = x • d y + y • d x := by
    simp [d,hf,mul_comm]
  refine ⟨D,.mk' d hd,hD,hc,fun _ => rfl,fun i => ?_⟩
  change (D.comp b (z i)).snd = _
  rw [he,hv]

end Axis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
