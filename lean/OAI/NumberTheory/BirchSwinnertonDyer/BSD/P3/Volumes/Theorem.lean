module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm.Defect.Defect

/-!
# Standalone theorem on realizations and product formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex SharedCat ConeDet
open scoped ENNReal

open BSDSpec.Volumes hiding Place
open BSDSpec.Volumes renaming Place → Slot
open Vol (Form QForm)

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated] {S : P.Stone}

private lemma LCSES_map (v : Slot) {X Y Z : (context S).Q}
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) :
    LCSES (((context S).B v).map f) (((context S).B v).map g) :=
  ⟨lc_realize v X, lc_realize v Y, lc_realize v Z,
    ses_iff.mpr (s.map (QForm.realizeFunctor P (place v)))⟩

variable {I : Type} [AddCommGroup I] [One I]
variable {K L : CochainComplex (context S).Q I}

private abbrev inputs : Family K ≃ QForm.Defect.Family K where
  toFun x i := model (x i)
  invFun x i := model.symm (x i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma lift_eq {A : CochainComplex (context S).A I}
    (a : (ratComplex (context S) I).obj A ≅ K) :
    inputs (liftModels a) = QForm.Defect.liftModels a :=
  rfl

private lemma κ_eq (v : Slot) (K : CochainComplex (context S).Q I) (i) :
    κ v K i = QForm.Defect.kappa (place v) K i := by
  simp only [κ, haar_defect]
  rfl

section
variable (f : K ⟶ L) (x : Family K) (y : Family L)

private lemma contribution_eq (v : Slot) :
    contribution v f x y = QForm.Defect.fee (place v) f (inputs x) (inputs y) := by
  funext i
  rw [contribution, μ_eq, μ_eq, κ_eq, κ_eq, haar_logDet]
  rfl

private lemma delta_eq (ε : I → ℝ) (v : Slot) :
    delta ε v f x y = QForm.Defect.change ε (place v) f (inputs x) (inputs y) := by
  rw [delta, contribution_eq]
  rfl

private lemma tsum_delta (ε : I → ℝ) :
    ∑' v, delta ε v f x y = ∑' w, QForm.Defect.change ε w f (inputs x) (inputs y) := by
  simp only [delta_eq]
  exact place.tsum_eq (fun w => QForm.Defect.change ε w f (inputs x) (inputs y))

variable [DecidableEq I]

private lemma coneLength_eq :
    coneLength f = QForm.Defect.length (homotopyCofiber f) := by
  funext i
  rw [coneLength, entropy_eq]
  rfl

private lemma coneOrigin_eq (v : Slot) :
    coneOrigin v f x y =
      QForm.Defect.base (place v) (.ofCone f) (inputs x) (inputs y) := by
  funext i
  rw [coneOrigin, μ_eq, μ_eq, haar_defect]
  rfl

end

variable [DecidableEq I] {ε : I → ℝ}

open Vol.QForm.Defect hiding Family LocalQuasi liftModels

private lemma spec_formula (he : Signs ε)
    {f : K ⟶ L} {x : Family K} {y : Family L}
    (hx : BoundedModels (inputs x)) (hy : BoundedModels (inputs y))
    {w} (h : QForm.Defect.LocalQuasi w f) :
    Formula ε f x y where
  everywhere v := h.everywhere (place v)
  realized_H v := (localQuasi_iff _).mp (h.everywhere (place v))
  cone_rank := (localQuasi_cone w).mp h
  finite_length := by
    rw [coneLength_eq]
    exact finite_length ((Cof.ofCone f).bounded hx.bounded hy.bounded)
  finite v := by
    rw [contribution_eq]
    exact finite_fee _ hx hy (h.everywhere _)
  sum := by
    simp only [delta_eq, coneLength_eq]
    have k := place.hasSum_iff.mpr (formula he hx hy h)
    exact k
  torsion_finite v := by
    simp only [coneOrigin_eq, κ_eq]
    exact finite_torsion (place v) (.ofCone f) (locus _) hx hy
  torsion v := by
    simp only [delta_eq, coneOrigin_eq, κ_eq]
    exact local_formula (place v) (.ofCone f) (locus _) he hx hy (h.everywhere _)
  vanishing q := by
    rw [tsum_delta]
    exact vanishing he hx hy q
  parity c hc := by
    rw [tsum_delta]
    exact parity he hx hy h c hc
  lattice_source i hi a b h₁ := by
    rw [tsum_delta]
    obtain ⟨m, hm⟩ := h₁
    exact lattice_source he hx hy a b h hi ⟨model m, hm⟩
  single i v a b := by
    have k := h.everywhere (place v)
    refine ⟨(local_single he a b).mp k, fun hxy => ?_⟩
    rw [delta_eq, changeOf_eq]
    exact change_single he a b k hxy

private lemma spec_integral (he : Signs ε)
    {f : K ⟶ L} {A B : CochainComplex (context S).A I}
    {g : A ⟶ B}
    (a : (ratComplex (context S) I).obj A ≅ K)
    (b : (ratComplex (context S) I).obj B ≅ L)
    (ha : Bounded A) (hb : Bounded B) {w} (h : QForm.Defect.LocalQuasi w f)
    (comm : a.hom ≫ f = (ratComplex (context S) I).map g ≫ b.hom) :
    IntegralFormula ε f g a b where
  finite i := by
    rw [entropy_eq]
    exact integral_finite a b comm h i
  arch := by
    simp only [delta_eq, lift_eq, entropy_eq]
    exact integral_arch a b comm h he ha hb default
  adic p := by
    refine ⟨fun i => Vol.primaryGroup p (coneGroup g i), fun i => ?_, ?_⟩
    · have d := primary (coneGroup g i) p (integral_finite a b comm h i)
      exact ⟨d.1, d.2.1⟩
    simp only [delta_eq, lift_eq, entropy_eq]
    exact integral_prime a b comm h he ha hb p

theorem defectAt (S : P.Stone) (he : Signs ε) : DefectAt (context S) ε where
  cycles v K i := ⟨LCSES_map v (ses_outer K i), LCSES_map v (ses_inner K i)⟩
  cone v _ _ f i := LCSES_map v (ses_cone f i)
  models K h := by
    obtain ⟨x,hx⟩ := exists_models h
    exact ⟨inputs.symm x, hx⟩
  quasi v _ _ f hf := localQuasi (place v) hf
  single v _ _ f i a b := local_single he a b
  formula f m n _ _ hx hy h := by
    obtain ⟨v,h⟩ := h
    exact spec_formula he hx hy (w := place v) h
  integral f _ _ g a b ha hb h := by
    obtain ⟨v,h⟩ := h
    exact spec_integral he a b ha hb (w := place v) h

theorem defect (S : P.Stone) : Defect (context S) where
  toProductFormula := product S
  any _ _ _ _ _ he := defectAt S he

theorem statement : BSDSpec.Volumes.Statement := by
  intro T
  obtain ⟨P, sat, S, rfl⟩ := Spec.fromSite T
  exact ⟨display S, haar S, context S, defect S⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes
