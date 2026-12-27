module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Basic.Real.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RingPushout.TensorMore


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Module

namespace BSD.P5

open Common
local notation "Ω" => AlgebraicClosure ℚ

variable {K L : Type} [Field K] [Field L]

public structure GeoWeight (w : AV K → ℝ) : Prop where
  congr : ∀ {A B : AV K}, A.toGS.GeomIsogenous B.toGS → w A = w B
  pi : ∀ {I : Type} [Fintype I] (A : I → AV K), w (AV.pi A) = ∑ i, w (A i)

public structure OverWeight (w : AV ℚ → ℝ) (v : AV Ω → ℝ) : Prop extends GeoWeight v where
  gal (A : AV Ω) (s : Ω →+* Ω) : v (A.bc s) = v A
  extends_rat (A : AV ℚ) (i : ℚ →+* Ω) : v (A.bc i) = w A

namespace GeoWeight

variable {I J : Type}

section
open GS

public noncomputable def piTwo (A : Fin 2 → GS K) :
    GS.pi A ≅ (A 0).prod (A 1) :=
  isoOfBijective (prodLift (piπ A 0) (piπ A 1)) fun f =>
    (piFinTwoEquiv fun i => (A i).pt f).bijective

public noncomputable def piUnique [Unique I] (A : I → GS K) :
    GS.pi A ≅ A default :=
  isoOfBijective (piπ A default) fun f =>
    (Equiv.piUnique fun i => (A i).pt f).bijective

public noncomputable def piCurry [Finite I] {S : I → Type} [∀ i, Finite (S i)]
    (A : ∀ i, S i → GS K) :
    (GS.pi fun p : Σ i, S i => A p.1 p.2) ≅ GS.pi (fun i => GS.pi (A i)) :=
  isoOfBijective (piLift fun i => piLift fun s =>
    piπ (fun p : Σ i, S i => A p.1 p.2) ⟨i, s⟩) fun f =>
    (Equiv.piCurry fun i s => (A i s).pt f).bijective

def piSwap [Finite I] [Finite J] (A : I → J → GS K) :
    (GS.pi fun i => GS.pi (A i)) ≅ GS.pi (fun j => GS.pi fun i => A i j) where
  hom := piLift fun j => piLift fun i => piπ _ i ≫ piπ _ j
  inv := piLift fun i => piLift fun j => piπ _ j ≫ piπ _ i
  hom_inv_id := GS.hom_ext fun _ _ => rfl
  inv_hom_id := GS.hom_ext fun _ _ => rfl

end

public lemma prod {w : AV K → ℝ} (hw : GeoWeight w) (A B : AV K) :
    w (A.prod B) = w A + w B := by
  let X : Fin 2 → AV K := ![A, B]
  have e : (AV.pi X).toGS ≅ (A.prod B).toGS := piTwo _
  rw [← hw.congr (GS.Isogenous.of_iso e).geom, hw.pi, Fin.sum_univ_two]
  rfl

variable [NumberField K] [NumberField L] {w : AV ℚ → ℝ}

-- Restriction becomes the product indexed by all embeddings.
attribute [local instance high] AlgebraicClosure.instAlgebra

def split (A : AV K) :
    ((A.res ℚ).toGS.bc (algebraMap ℚ Ω)) ≅
      GS.pi (fun i : K →ₐ[ℚ] Ω => A.toGS.bc i.toRingHom) :=
  A.toGS.resSplit (RingPushout.embeddings ℚ K Ω)

public lemma conjugate {M : Type} [Field M] [IsAlgClosed M]
    (i : K →+* Ω) (j : K →+* M) :
    ∃ s : Ω →+* M, s.comp i = j := by
  let := i.toAlgebra
  let := j.toAlgebra
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let s : Ω →ₐ[K] M := IsAlgClosed.lift
  exact ⟨_, s.comp_algebraMap⟩

-- An extension K → L repeats each conjugate [L:K] times in `split`.
def repeatEmb [Algebra K L] :
    (L →ₐ[ℚ] Ω) ≃ Σ _ : Fin (finrank K L), (K →ₐ[ℚ] Ω) :=
  (algHomEquivSigma (B := K)).trans <|
  (Equiv.sigmaEquivProdOfEquiv fun f : K →ₐ[ℚ] Ω =>
    let _ := f.toRingHom.toAlgebra
    Fintype.equivFinOfCardEq (AlgHom.card K L Ω)).trans <|
  (Equiv.prodComm ..).trans <|
  (Equiv.sigmaEquivProd ..).symm

lemma repetition [Algebra K L] (A : AV K) :
    ((A.bc (algebraMap K L)).res ℚ).toGS.GeomIsogenous
      (GS.pi fun _ : Fin (finrank K L) => (A.res ℚ).toGS) := by
  apply (GS.Isogenous.of_iso (split _)).trans
  let F (_ : Fin (finrank K L)) (i : K →ₐ[ℚ] Ω) := A.toGS.bc i.toRingHom
  -- `(repeatEmb j).2` is definitionally restriction of j.
  exact (GS.Isogenous.of_iso ((GS.piReindex (fun p => F p.1 p.2) repeatEmb).symm ≪≫
    piCurry F)).trans <| GS.Isogenous.pi fun _ => .of_iso (split A).symm

def mean (w : AV ℚ → ℝ) (A : AV K) : ℝ :=
  w (A.res ℚ) / finrank ℚ K

lemma mean_bc (hw : GeoWeight w) (A : AV K) (i : K →+* L) :
    mean w (A.bc i) = mean w A := by
  let := i.toAlgebra
  have h : (finrank K L : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  let F (_ : Fin (finrank K L)) := A.res ℚ
  change mean w (A.bc (algebraMap K L)) = _
  unfold mean
  rw [hw.congr (B := AV.pi F) (repetition A), hw.pi, ← finrank_mul_finrank ℚ K L]
  simp only [F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ h]

lemma mean_eq (hw : GeoWeight w) (A B : AV K) (i : K →+* Ω)
    (h : (A.bc i).toGS.Isogenous (B.bc i).toGS) :
    mean w A = mean w B := by
  refine congrArg (· / _) <| hw.congr <| (GS.Isogenous.of_iso (split A)).trans <|
    (GS.Isogenous.pi ?_).trans (.of_iso (split B).symm)
  intro j
  obtain ⟨s, e⟩ := conjugate i j.toRingHom
  rw [← e]
  exact h.bc s

lemma mean_rat (hw : GeoWeight w) (A : AV ℚ) :
    mean w A = w A := by
  rw [mean, finrank_self, Nat.cast_one, div_one]
  refine hw.congr ((GS.Isogenous.of_iso (split A)).trans ?_)
  have t (i : ℚ →ₐ[ℚ] Ω) :
      A.toGS.bc i.toRingHom = A.toGS.bc (algebraMap ℚ Ω) :=
    congrArg A.toGS.bc (Subsingleton.elim ..)
  simp_rw [t]
  exact .of_iso (piUnique (I := ℚ →ₐ[ℚ] Ω) _)

lemma mean_pi [Fintype I] (hw : GeoWeight w) (A : I → AV K) :
    mean w (AV.pi A) = ∑ i, mean w (A i) := by
  let F (j : K →ₐ[ℚ] Ω) (i : I) := (A i).toGS.bc j.toRingHom
  have h : ((AV.pi A).res ℚ).toGS.GeomIsogenous
      (AV.pi (fun i => (A i).res ℚ)).toGS :=
    (GS.Isogenous.of_iso (split (AV.pi A) ≪≫ piSwap F)).trans <|
      GS.Isogenous.pi fun i => .of_iso (split (A i)).symm
  unfold mean
  simp only [hw.congr h, hw.pi, div_eq_mul_inv, Finset.sum_mul]

/-- A number-field model exists, even up to isomorphism. -/
public lemma descends (B : AV Ω) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (A : AV K) (i : K →+* Ω), Nonempty ((A.bc i).toGS ≅ B.toGS) := by
  obtain ⟨K, _, A, _, ⟨e⟩⟩ := B.toGS.descend_finite ℚ
  have : (A.bc (algebraMap (↥K) Ω)).IsAV := GS.IsAV.of_iso e
  exact ⟨_, _, NumberField.of_module_finite ℚ _, ⟨A, .of_bc A (algebraMap (↥K) Ω)⟩,
    algebraMap (↥K) Ω, ⟨e⟩⟩

-- Pass to a common field of definition using "eventually" over the finite subfields of Ω.
local notation "Stages" => RingNet.FinFieldStage ℚ Ω

local instance (s : Stages) : NumberField (↥s.field) :=
  have := s.finite
  NumberField.of_module_finite ℚ _

def Value (w : AV ℚ → ℝ) (B : AV Ω) (x : ℝ) : Prop :=
  ∀ᶠ s : Stages in atTop, ∃ A : AV (↥s.field),
    (A.toGS.bc (algebraMap (↥s.field) Ω)).Isogenous B.toGS ∧ mean w A = x

lemma model_value (hw : GeoWeight w) (B : AV Ω) (A : AV K) (i : K →+* Ω)
    (h : (A.toGS.bc i).Isogenous B.toGS) :
    Value w B (mean w A) := by
  let f : K →ₐ[ℚ] Ω := ⟨i, DFunLike.congr_fun
    (Subsingleton.elim (i.comp (algebraMap ℚ K)) (algebraMap ℚ Ω))⟩
  have : FiniteDimensional ℚ (↥f.fieldRange) :=
    f.equivFieldRange.toLinearEquiv.finiteDimensional
  refine eventually_atTop.mpr ⟨⟨f.fieldRange, this⟩, fun s hs => ?_⟩
  let j : K →+* (↥s.field) :=
    (IntermediateField.inclusion (show f.fieldRange ≤ s.field from hs)).toRingHom.comp
      f.equivFieldRange.toRingHom
  exact ⟨A.bc j, h, hw.mean_bc A j⟩

lemma exists_value (hw : GeoWeight w) (B : AV Ω) : ∃ x, Value w B x := by
  obtain ⟨K, _, _, A, i, ⟨e⟩⟩ := descends B
  exact ⟨_, hw.model_value B A i (.of_iso e)⟩

lemma value_eq (hw : GeoWeight w) {A B : AV Ω} {x y : ℝ}
    (h : A.toGS.Isogenous B.toGS) (hx : Value w A x) (hy : Value w B y) : x = y := by
  obtain ⟨s, ⟨A', hA, rfl⟩, ⟨B', hB, rfl⟩⟩ := (hx.and hy).exists
  exact hw.mean_eq _ _ (algebraMap (↥s.field) Ω) ((hA.trans h).trans hB.symm)

lemma extends_some (hw : GeoWeight w) : ∃ v, OverWeight w v := by
  choose v hv using hw.exists_value
  have H {K : Type} [Field K] [NumberField K] (B : AV Ω) (A : AV K) (i : K →+* Ω)
      (h : (A.toGS.bc i).Isogenous B.toGS) : v B = mean w A :=
    hw.value_eq (.refl _) (hv B) (hw.model_value B A i h)
  refine ⟨v, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A B h
    exact hw.value_eq (h.isogenous (.id _)) (hv A) (hv B)
  · intro I _ B
    refine hw.value_eq (.refl _) (hv (AV.pi B)) ?_
    filter_upwards [eventually_all.mpr (fun i => hv (B i))] with s hs
    choose A ha hx using hs
    exact ⟨AV.pi A, GS.Isogenous.pi ha, (hw.mean_pi A).trans (by simp_rw [hx])⟩
  · intro B s
    obtain ⟨K, _, _, A, i, ⟨e⟩⟩ := descends B
    have ha := GS.Isogenous.of_iso e
    exact (H (B.bc s) A (s.comp i) (ha.bc s)).trans (H B A i ha).symm
  · intro A i
    exact (H (A.bc i) A i (.refl _)).trans (hw.mean_rat A)

variable {v v' : AV (AlgebraicClosure ℚ) → ℝ}

public lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.OverWeight.bc (h : OverWeight w v)
    (A : AV K) (i : K →+* Ω) :
    finrank ℚ K * v (A.bc i) = w (A.res ℚ) := by
  rw [← h.extends_rat (A.res ℚ) (algebraMap ℚ Ω)]
  let F (j : K →ₐ[ℚ] Ω) := A.bc j.toRingHom
  have e : ((A.res ℚ).bc (algebraMap ℚ Ω)).toGS ≅ (AV.pi F).toGS := split A
  rw [h.congr (GS.Isogenous.of_iso e).geom, h.pi]
  have eq (j) : v (F j) = v (A.bc i) := by
    obtain ⟨s, e⟩ := conjugate i j.toRingHom
    unfold F
    rw [← e]
    exact h.gal (A.bc i) s
  simp_rw [eq, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

public lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.OverWeight.unique (h : OverWeight w v)
    (h' : OverWeight w v') : v = v' := by
  funext B
  obtain ⟨K, _, _, A, i, ⟨e⟩⟩ := descends B
  have k := (GS.Isogenous.of_iso e).geom
  rw [← h.congr k, ← h'.congr k]
  exact mul_left_cancel₀ (by exact_mod_cast finrank_pos.ne')
    ((h.bc A i).trans (h'.bc A i).symm)

public theorem extension (hw : GeoWeight w) : ∃! v, OverWeight w v := by
  obtain ⟨v, h⟩ := hw.extends_some
  exact ⟨v, h, fun _ h' => OverWeight.unique h' h⟩

end GeoWeight
end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
