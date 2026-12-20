module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Point

/-!
# Relative isomorphisms

A space presented over a different base. Properties may be checked there.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X : Space A} {Y : Space B} {φ : A →+* B}

namespace Space

def Hom.relComap (f : Y ⟶ X.base φ) : X.Fn →+* Y.Fn :=
  f.comap.toRingHom.comp (X.extend φ)

def Hom.relReg (f : Y ⟶ X.base φ) : X.Reg →+* Y.Reg :=
  f.reg.toRingHom.comp (X.extendReg φ)

@[simp] lemma Hom.relReg_val (f : Y ⟶ X.base φ) (s : X.Reg) :
    (f.relReg s).val = f.relComap s.val := rfl

variable {f : Y ⟶ X.base φ}

/-- A lift on points lifts tests without any extra compatibility. -/
lemma sigmaTest_surjective (h : Surjective (sigmaPts f)) : Surjective (sigmaTest f) := by
  rintro ⟨S, @⟨ι, R, g, x⟩⟩
  let P (p : ι → Σ R, X R) := ∀ S' (g' : Grid (fun i => (p i).1) S'),
    ∃ t, sigmaTest f t = ⟨S', g', fun i => (p i).2⟩
  suffices ∀ p, P p from this (fun i => ⟨R i, x i⟩) S g
  intro p
  choose y hy using fun i => h (p i)
  rw [← funext hy]
  intro T u
  induction T, u using Grid.induction_ringHom with
  | step T u =>
    exact ⟨⟨_, Grid.ofRingHom (fun i => (y i).1) u, fun i => (y i).2⟩, rfl⟩

lemma isRelIso_iff : IsRelIso f ↔ Bijective (sigmaPts f) :=
  ⟨fun h => h.pts, fun h => ⟨h, sigmaTest_surjective h.2⟩⟩

namespace IsRelIso

lemma comp {ψ : B →+* C} {Z : Space C} {g : Z ⟶ Y.base ψ}
    (hg : IsRelIso g) (hf : IsRelIso f) :
    IsRelIso (X := X) (φ := ψ.comp φ) (g ≫ f.base ψ) :=
  isRelIso_iff.mpr (hf.pts.comp hg.pts)

lemma iso {X' : Space A} (e : X' ≅ X) :
    IsRelIso (X := X) (φ := .id A) e.hom :=
  isRelIso_iff.mpr (Equiv.sigmaCongrRight fun R =>
    Equiv.ofBijective _ (bijective_hom e R)).bijective

lemma post (hf : IsRelIso f) {X' : Space A} (e : X ≅ X') :
    IsRelIso (f ≫ e.hom.base φ) :=
  hf.comp (iso e)

lemma pre (hf : IsRelIso f) {Y' : Space B} (e : Y' ≅ Y) :
    IsRelIso (e.hom ≫ f) :=
  (iso e).comp hf

lemma relComap_bijective (hf : IsRelIso f) : Bijective f.relComap :=
  ((Equiv.piCurry fun R (_ : X R) => R).symm.trans
    ((Equiv.piCongrLeft' (fun p => (p.1 : LR A)) (Equiv.ofBijective _ hf.pts).symm).trans
    (Equiv.piCurry fun R (_ : Y R) => R))).bijective

@[elab_as_elim]
lemma induction_pts (hf : IsRelIso f) {motive : ∀ R, X R → Prop}
    (step : ∀ S (y : Y S), motive (S.restrict φ) (f y))
    (R) (x : X R) : motive R x := by
  obtain ⟨⟨S,y⟩, h⟩ := hf.pts.2 ⟨R,x⟩
  exact Eq.mp (congrArg (fun p => motive p.1 p.2) h) (step S y)

@[elab_as_elim]
lemma induction_test (hf : IsRelIso f) {motive : ∀ R, X.Test R → Prop}
    (step : ∀ S (t : Y.Test S), motive (S.restrict φ) (t.post f).restrict)
    (R) (t : X.Test R) : motive R t := by
  obtain ⟨⟨S,u⟩, h⟩ := hf.tests ⟨R,t⟩
  exact Eq.mp (congrArg (fun p => motive p.1 p.2) h) (step S u)

lemma reg_iff (hf : IsRelIso f) {s : X.Fn} :
    f.relComap s ∈ Y.Reg ↔ s ∈ X.Reg := by
  constructor
  · intro h R t
    induction R, t using hf.induction_test with
    | step S u =>
      exact (u.tgt_post f (X.extend φ s)).trans (h u)
  · intro h
    exact f.comap_reg (extend_reg φ h)

lemma relReg_bijective (hf : IsRelIso f) : Bijective f.relReg :=
  ((Equiv.ofBijective _ hf.relComap_bijective).subtypeEquiv
    fun _ => hf.reg_iff.symm).bijective

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {V : Bundle X m} {W : Bundle X n}

lemma hom_iff (hf : IsRelIso f) {s : Matrix n m X.Fn} :
    s.map f.relComap ∈ ((V.base φ).pull f).hom ((W.base φ).pull f) ↔ s ∈ V.hom W := by
  constructor
  · intro h R t
    induction R, t using hf.induction_test with
    | step S u =>
      have e : s.map (u.post f).restrict.tgt = (s.map f.relComap).map u.tgt :=
        Matrix.ext fun i j => u.tgt_post f (X.extend φ (s i j))
      rw [e]
      exact h u
  · intro h
    exact Bundle.comap_mem f (Bundle.extend_mem φ h)

lemma sects_iff (hf : IsRelIso f) {s : Matrix m Unit X.Fn} :
    s.map f.relComap ∈ ((V.base φ).pull f).sects ↔ s ∈ V.sects :=
  hf.hom_iff (V := Bundle.free X Unit)

lemma line_iff (hf : IsRelIso f) {s : X.Fn} {L : Line X} :
    f.relComap s ∈ ((L.base φ).pull f).sects ↔ s ∈ L.sects :=
  (Line.mem_bundle_sects ((L.base φ).pull f) (s := (Matrix.of fun _ _ => s).map f.relComap)).symm.trans
    ((hf.sects_iff (s := Matrix.of fun _ _ => s) (V := L.bundle)).trans
    (Line.mem_bundle_sects _))

lemma hom_bijective (hf : IsRelIso f) (V : Bundle X m) (W : Bundle X n) :
    Bijective (fun s => (V.base φ).homPull (W.base φ) f (V.homBase W φ s)) := by
  let e : Matrix n m X.Fn ≃ Matrix n m Y.Fn :=
    Equiv.piCongrRight (fun _ => Equiv.piCongrRight
      (fun _ => Equiv.ofBijective _ hf.relComap_bijective))
  exact (e.subtypeEquiv fun _ => hf.hom_iff.symm).bijective

lemma Γ_bijective (hf : IsRelIso f) (V : Bundle X m) :
    Bijective (fun s => (V.base φ).Γpull f (V.Γbase φ s)) :=
  hf.hom_bijective (Bundle.free X Unit) V

private def subEquiv (U : X.Sub) :
    (Σ R, U.space R) ≃ {p : Σ R, X R // U p.2} where
  toFun p := ⟨⟨p.1,p.2.1⟩,p.2.2⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma pullHom (hf : IsRelIso f) (U : X.Sub) :
    IsRelIso (X := U.space) (φ := φ) ((U.base φ).pullHom f) := by
  let d := Equiv.ofBijective _ hf.pts
  exact isRelIso_iff.mpr ((subEquiv ((U.base φ).pull f)).trans
    ((d.subtypeEquiv fun _ => Iff.rfl).trans (subEquiv U).symm)).bijective

private def prodEquiv (X T : Space A) :
    (Σ R, X.prod T R) ≃ Σ p : Σ R, X R, T p.1 where
  toFun p := ⟨⟨p.1,p.2.1⟩,p.2.2⟩
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma prod (hf : IsRelIso f) (T : Space A) :
    IsRelIso (X := X.prod T) (φ := φ) (f.prod (𝟙 (T.base φ))) := by
  let d := Equiv.ofBijective _ hf.pts
  exact isRelIso_iff.mpr ((prodEquiv Y (T.base φ)).trans
    ((Equiv.sigmaCongrLeft (β := fun (p : Σ R, X R) => T p.1) d).trans (prodEquiv X T).symm)).bijective

lemma pair {p : pt B ⟶ X.base φ} (hp : IsRelIso p) (T : Space A) :
    IsRelIso (X := X.prod T) (φ := φ) ((toPt (T.base φ) ≫ p).pair (𝟙 _)) := by
  let e : T.base φ ≅ (pt B).prod (T.base φ) := {
    hom := (toPt _).pair (𝟙 _)
    inv := snd _ _
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  exact (hp.prod T).pre e

end IsRelIso

/-! To express affineness after forgetting the base, we use an equivalent
formulation with plain ring homomorphisms to local rings. -/

private structure Bare where
  carrier : Type
  [ring : CommRing carrier]
  [loc : IsLocalRing carrier]

attribute [local instance] Bare.ring Bare.loc

private def bare (R : LR A) : Bare := ⟨R⟩

private def bareEquiv (A : Type) (D : Type*) [CommRing A] [CommRing D] [Algebra A D] :
    (Σ R : LR A, D →ₐ[A] R) ≃ Σ R : Bare, D →+* R.carrier where
  toFun p := ⟨bare p.1, p.2.toRingHom⟩
  invFun p := ⟨(LR.self p.1.carrier).restrict (p.2.comp (algebraMap A D)),
    p.2, fun _ => rfl⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨R,g⟩
    induction R using LR.induction_self with
    | step R ψ =>
      suffices ∀ (u : D →+* R) (h : ∀ a, u (algebraMap A D a) = ψ a),
          (⟨(LR.self R).restrict (u.comp (algebraMap A D)), u, fun _ => rfl⟩ :
            Σ R : LR A, D →ₐ[A] R) =
          ⟨(LR.self R).restrict ψ, u, h⟩ from this g.toRingHom g.commutes
      intro u h
      have e : ψ = u.comp (algebraMap A D) := RingHom.ext fun a => (h a).symm
      subst ψ
      rfl

private def bareEval (X : Space A) : (Σ R, X R) → Σ R : Bare, X.Reg →+* R.carrier :=
  fun p => ⟨bare p.1, (evalReg p.2).toRingHom⟩

private lemma sigmaBij {I : Type*} {P Q : I → Type*} (g : ∀ i, P i → Q i) :
    Bijective (fun p : Σ i, P i => (⟨p.1,g p.1 p.2⟩ : Σ i, Q i)) ↔ ∀ i, Bijective (g i) := by
  constructor
  · intro h i
    constructor
    · intro x y e
      have r := h.1 (a₁ := ⟨i,x⟩) (a₂ := ⟨i,y⟩) (congrArg (Sigma.mk i) e)
      cases r
      rfl
    · intro y
      obtain ⟨⟨j,x⟩,e⟩ := h.2 ⟨i,y⟩
      cases e
      exact ⟨_, rfl⟩
  · intro h
    exact (Equiv.sigmaCongrRight (fun i => Equiv.ofBijective _ (h i))).bijective

private lemma isAffine_bare :
    X.IsAffine ↔ Small.{0} X.Reg ∧ Bijective (bareEval X) := by
  rw [isAffine_iff, ← sigmaBij]
  exact and_congr Iff.rfl ((bareEquiv A X.Reg).bijective.of_comp_iff' _).symm

private def precomp {D E : Type*} [CommRing D] [CommRing E] (e : D ≃+* E) (R : Bare) :
    (E →+* R.carrier) ≃ (D →+* R.carrier) where
  toFun h := h.comp e.toRingHom
  invFun h := h.comp e.symm.toRingHom
  left_inv h := RingHom.ext fun x => congrArg h (e.apply_symm_apply x)
  right_inv h := RingHom.ext fun x => congrArg h (e.symm_apply_apply x)

lemma IsRelIso.isAffine_iff (hf : IsRelIso f) : X.IsAffine ↔ Y.IsAffine := by
  rw [isAffine_bare, isAffine_bare]
  let d := RingEquiv.ofBijective _ hf.relReg_bijective
  apply and_congr (small_congr d.toEquiv)
  exact (hf.pts.of_comp_iff (bareEval X)).symm.trans
    ((Equiv.sigmaCongrRight (precomp d)).bijective.of_comp_iff' (bareEval Y))

lemma isRelIso_of_reg (hx : X.IsAffine) (hy : Y.IsAffine) (hf : Bijective f.relReg) :
    IsRelIso f := by
  let d := RingEquiv.ofBijective _ hf
  exact isRelIso_iff.mpr (((isAffine_bare.mp hx).2.of_comp_iff' (sigmaPts f)).mp
    ((Equiv.sigmaCongrRight (precomp d)).bijective.comp (isAffine_bare.mp hy).2))

lemma IsRelIso.taut (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    IsRelIso (Spec.taut A B) := by
  apply isRelIso_of_reg (.spec A B) (.pt B)
  exact ((Spec.reg_bijective A B).of_comp_iff _).mp (pt_reg_bijective B)

lemma IsRelIso.specPair (B : Type) [CommRing B] [Algebra A B] (X : Space A) :
    IsRelIso (Spec.pair B X) :=
  (IsRelIso.taut A B).pair X

lemma IsAffine.exists_relIso (hx : X.IsAffine) :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B) (p : Space.pt B ⟶ X.base φ), IsRelIso p := by
  obtain ⟨B,_,_,⟨e⟩⟩ := hx
  exact ⟨_, _, _, _, (IsRelIso.taut A B).post e.symm⟩

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
