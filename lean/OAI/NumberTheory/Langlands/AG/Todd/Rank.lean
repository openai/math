module

public import OAI.NumberTheory.Langlands.AG.Todd.Fiber
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.Cartesian
public import OAI.NumberTheory.Langlands.AG.QC.Push
import OAI.NumberTheory.Langlands.AG.FrobAlg.Algebra
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.HasRank.Away

/-! Cotangent criterion is invariant under étale maps. -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space Sq

variable {k : Type} [CommRing k] {X Y : Space k}
  (p : ℕ) [Fact p.Prime]
  {f : X ⟶ Y} {A : CommAlgCat.{0} k} {x : X A}
  {M : Type} [AddCommGroup M] [Module A M]

private lemma perfect : PerfectEquiv p (Spec.map (π A M)) := by
  intro B _
  refine ⟨?_, ?_⟩
  · intro a b e
    exact congrArg (fun (g : _ ⟶ B) ↦ ι A M ≫ g) e
  · intro (b : Sq A M ⟶ B)
    refine ⟨ι A M ≫ b, ?_⟩
    show π _ _ ≫ _ = b
    apply ConcreteCategory.hom_ext
    intro v
    change b (ι _ _ (π _ _ v)) = b v
    rw [← sub_eq_zero, ← map_sub]
    have hp := Fact.out (p := p.Prime)
    apply (PerfectRing.bijective_frobenius (p := p)).injective
    dsimp only
    rw [zero_pow hp.ne_zero, ← map_pow]
    rw [pow_eq_zero_of_le hp.two_le (Sq.square (by rw [map_sub, sub_eq_zero]; rfl)), map_zero]

variable [ZeroCast k p]
include p

private lemma jetLift (hf : Etale f) {y : Y (Sq A M)} (h : Y.map (π A M) y = f.app x) :
    ∃! z, X.map (π A M) z = x ∧ f.app z = y := by
  have e : ofPoint x ≫ f = Spec.map (π A M) ≫ ofPoint y := by
    rw [ofPoint_comp, ← ofPoint_map, h]
  obtain ⟨t, ht, un⟩ := (perfect p).lift_etale hf e
  obtain ⟨z, rfl⟩ : ∃ z, ofPoint z = t := ⟨_, ofPoint_app_id t⟩
  rw [← ofPoint_map, ofPoint_comp] at ht
  refine ⟨z, ⟨(pointEquiv X _).injective ht.1, (pointEquiv Y _).injective ht.2⟩, ?_⟩
  rintro w ⟨hw, he⟩
  apply (pointEquiv X _).injective
  exact un (ofPoint w) ⟨by rw [← ofPoint_map, hw], by rw [ofPoint_comp, he]⟩

private lemma move {dx : X (Sq A M)} (hd : X.map (π A M) dx = x)
    {B} (φ : A ⟶ B) {N : Type} [AddCommGroup N] [Module B N] {z : X (Sq B N)}
    (hz : X.map (π B N) z = X.map φ x) (hf : Etale f)
    (g : M →ₛₗ[(φ.hom : A →+* B)] N) :
    Y.map (Sq.map φ g) (f.app dx) = f.app z ↔ X.map (Sq.map φ g) dx = z := by
  rw [← f.naturality]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have w : Y.map (π _ _) (f.app z) = f.app (X.map φ x) := by rw [← f.naturality, hz]
  exact (jetLift p hf w).unique
    ⟨by rw [← X.map_comp, Sq.map_π, X.map_comp, hd], h⟩ ⟨hz, rfl⟩

lemma cot_etale (hf : Etale f) : IsCotangent x M ↔ IsCotangent (f.app x) M := by
  constructor
  · rintro ⟨dx, hd, u⟩
    refine ⟨f.app dx, by rw [← f.naturality, hd], ?_⟩
    intro B φ N _ _ y hy
    rw [← f.naturality] at hy
    obtain ⟨z, ⟨hz, rfl⟩, _⟩ := jetLift p hf hy
    simp_rw [move p hd φ hz hf]
    exact u φ z hz
  · rintro ⟨dy, he, u⟩
    obtain ⟨dx, ⟨hd, rfl⟩, _⟩ := jetLift p hf he
    refine ⟨dx, hd, ?_⟩
    intro B φ N _ _ z hz
    simp_rw [← move p hd φ hz hf]
    exact u _ _ (by rw [← f.naturality, hz, f.naturality])

omit p in
lemma cot_aff {ι : Type} [Finite ι] (x : AffSpace (pt k) ι A) :
    IsCotangent x (ι → A) := by
  let b := Pi.basisFun A ι
  let dx : AffSpace (pt k) ι (Sq A (ι → A)) :=
    ((pt k).map (Sq.ι _ _) x.1, fun i ↦ pair (x.2 i) (b i))
  refine ⟨dx, Prod.ext (Subsingleton.elim ..) rfl, ?_⟩
  intro B φ N _ _ y hy
  let := Module.compHom N (φ.hom : A →+* B)
  let f := b.constr A (fun i ↦ snd (y.2 i))
  let g : (ι → A) →ₛₗ[(φ.hom : A →+* B)] N :=
    { f with map_smul' := f.map_smul }
  have hg (i) : g (b i) = snd (y.2 i) := b.constr_basis A _ i
  refine ⟨g, Prod.ext (Subsingleton.elim ..) (funext fun i ↦ ?_), fun g' hg' ↦ b.ext fun i ↦ ?_⟩
  · exact Sq.ext (congrArg (fun z ↦ z.2 i) hy.symm) (hg i)
  · rw [hg]
    exact congrArg (fun z ↦ snd (z.2 i)) hg'

end OAI.NumberTheory.Langlands.AG.Todd
end

/-! Rank of cotangent and Frobenius push by étale coordinates. -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd
open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A : CommAlgCat.{0} k} {n : ℕ}

local notation:max "Y₀" n:max => AffSpace (pt k) (Fin n)

private lemma coord (sm : Smooth (toPt X)) (dim : PureDim X n)
    (x : X A) (q : PrimeSpectrum A) :
    ∃ s ∉ q.asIdeal, ∃ (B : CommAlgCat.{0} k) (a : X B) (b : Y₀ n B)
      (φ : B ⟶ AwayAlg s), Etale (ofPoint a) ∧ Etale (ofPoint b) ∧
        (ofPoint a).app φ = X.map (toAway s) x := by
  have d := (fibersPureDim_toPt_iff sm.locallyFiniteExpansion n).mpr dim
  obtain ⟨B, a, f, ha, h, hf, -⟩ := sm.coordinates_dim d (point x q)
  rw [← range_ptMap_ofPoint] at h
  obtain ⟨s, hs, t⟩ := ha.near h
  obtain ⟨φ, e⟩ := t _ (isUnit_toAway s)
  exact ⟨s, hs, B, a, f.app (𝟙 B), φ, ha.etale, by rwa [ofPoint_app_id], e⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

include p in
lemma IsCotangent.rank (sm : Smooth (toPt X)) (dim : PureDim X n)
    {x : X A} {M : Type} [AddCommGroup M] [Module A M] (h : IsCotangent x M) :
    HasRank A M n := by
  refine HasRank.of_principal_locus (fun q ↦ ?_)
  obtain ⟨s, hs, B, a, b, φ, ha, hb, e⟩ := coord sm dim x q
  have h' : IsCotangent (X.map (toAway s) x) (LocalizedModule.Away s M) :=
    h.bc _ (isBC_toSL_iff.mpr (LocalizedModule.isBaseChange _ _))
  erw [← e, ← cot_etale p ha, cot_etale p hb] at h'
  have r := HasRank.pi (AwayAlg s) (Fin n)
  rw [Nat.card_fin] at r
  exact ⟨s, hs, r.equiv ((cot_aff _).unique h').some⟩

section

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}

private def HasDegree (σ : R →+* S) (d : ℕ) : Prop :=
  letI := σ.toAlgebra
  HasRank R S d

private lemma of_basis {ι : Type} [Finite ι] (h : FrobAlg.WithBasis σ ι) :
    HasDegree σ (Nat.card ι) :=
  letI := σ.toAlgebra
  HasRank.of_basis (Classical.choice h)

private lemma transport {M : Type} [AddCommGroup M] [Module R M]
    (f : M →ₛₗ[σ] S) (hf : Function.Bijective f) (d : ℕ) :
    HasRank R M d ↔ HasDegree σ d :=
  letI := σ.toAlgebra
  let e := LinearEquiv.ofBijective (⟨f.toAddHom, f.map_smul'⟩ : M →ₗ[R] S) hf
  ⟨(·.equiv e), (HasRank.equiv · e.symm)⟩

end

variable [PerfectRing k p] [TargetLocal (k := k) FiniteMap]

lemma affine (sm : Smooth (toPt X)) : Affine (X.rootProjHom p) :=
  (finiteMap_rootProjHom p sm.locallyFinitePresentation.locallyFiniteType).affine

open QC
local notation:max "F₀" Z:max => CategoryTheory.Functor.obj (frobPush p Z) (unit Z)

/-- Rank test on étale charts: depends only on Frobenius of the chart algebra.
Thus the rank question here is unchanged along étale maps. -/
private lemma etale (sm : Smooth (toPt X)) {x : X A} (hx : Etale (ofPoint x)) (d : ℕ) :
    HasRank A ((F₀ X).obj x) d ↔ HasDegree (pfrob A p) d := by
  obtain ⟨f, hf⟩ := exists_frobPush_etale p (affine p sm) hx (unit X)
  exact transport f hf d

omit [TargetLocal (k := k) FiniteMap] in
private lemma sm_aff : Smooth (toPt (Y₀ n)) := by
  rw [show toPt (Y₀ n) = AffSpace.π _ _ from Subsingleton.elim ..]
  exact AffSpace.smooth_π ..

private lemma poly (x : Y₀ n A) : HasRank A ((F₀ (Y₀ n)).obj x) (p ^ n) := by
  let B := AffSpace.Poly (baseAlg k) (Fin n)
  let f : Spec B ⟶ Y₀ n := AffSpace.ofSpec .. ≫ AffSpace.map (ptIso k).inv _
  have : IsIso (AffSpace.map (ptIso k).inv (Fin n)) :=
    ⟨AffSpace.map (ptIso k).hom _, by rw [← AffSpace.map_comp, Iso.inv_hom_id, AffSpace.map_id],
      by rw [← AffSpace.map_comp, Iso.hom_inv_id, AffSpace.map_id]⟩
  have : IsIso f := by unfold f; infer_instance
  let a := f.app (𝟙 B)
  have ha : Etale (ofPoint a) := by unfold a; rw [ofPoint_app_id]; exact BaseStable.of_iso _ _
  have := ZeroCast.algebra k (MvPolynomial (Fin n) k) p
  have hb : HasDegree (pfrob (MvPolynomial (Fin n) k) p) (Nat.card (Fin n → Fin p)) :=
    of_basis (FrobAlg.poly_basis p k (Fin n))
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at hb
  refine ((etale p sm_aff ha _).mpr hb).baseChange ((F₀ _).isBC ((inv f).app x) ?_)
  unfold a
  erw [← f.naturality]
  change f.app ((𝟙 B) ≫ _) = _
  erw [Category.id_comp, ← Space.comp_app, IsIso.inv_hom_id]; rfl

lemma rank_push (sm : Smooth (toPt X)) (dim : PureDim X n) (x : X A) :
    HasRank A (((frobPush p X).obj (unit X)).obj x) (p ^ n) := by
  refine HasRank.of_principal_locus (fun q ↦ ?_)
  obtain ⟨s, hs, B, a, b, φ, ha, hb, e⟩ := coord sm dim x q
  have h := (etale p sm ha _).mpr ((etale p sm_aff hb _).mp (poly p b))
  have h' := h.baseChange ((F₀ X).isBC φ e)
  exact ⟨s, hs, HasRank.to_principal_locus s h' ((F₀ X).isBC (toAway s) rfl)⟩

end OAI.NumberTheory.Langlands.AG.Todd
