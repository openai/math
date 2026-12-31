module

public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Cocycle
public import OAI.NumberTheory.Langlands.AG.FpqcTools
public import OAI.NumberTheory.Langlands.AG.Space.Sheafify
public import OAI.NumberTheory.Langlands.HasRank.Away
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.GrassChart
public import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.QC.LocalFree
public import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Zariski descent of Grassmannians -/

public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory QC Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

lemma ZarSurj.rank_desc {i : X ⟶ Y} (hi : ZarSurj i) {E : QC Y} {r : ℕ}
    (h : ((QC.pull i).obj E).HasRank r) : E.HasRank r := by
  intro A x
  refine HasRank.of_principal_locus fun p => ?_
  obtain ⟨s,hs,hg⟩ := hi x p
  obtain ⟨z,e⟩ := hg (toAway s) (isUnit_toAway _)
  exact ⟨s,hs, HasRank.to_principal_locus s (h z) (E.isBC (toAway s) e.symm)⟩

lemma ZarSurj.surj_desc {i : X ⟶ Y} (hi : ZarSurj i) {E F : QC Y} {f : E ⟶ F}
    (h : Surjective ((QC.pull i).map f)) : Surjective f := by
  intro A x
  refine f.app_surjective_of_fLocal x (ZLocal.fpqc ((hi x).mono ?_))
  rintro _ _ ⟨y,e⟩
  rw [← e]
  exact h y

lemma Zariski.of_retract (i : X ⟶ Y) [Zariski Y]
    (r : Y ⟶ X) (e : i ≫ r = 𝟙 X) : Zariski X where
  existsUnique_glue {A} S h f := by
    have er {B} (x : X B) : r.app (i.app x) = x := congrArg (·.app x) e
    obtain ⟨y,hy,uy⟩ := Zariski.existsUnique_glue S h (f ≫ i)
    refine ⟨r.app y, fun _ φ hφ => ?_, fun x hx => ?_⟩
    · rw [← r.naturality, hy φ hφ]; exact er _
    · rw [← uy (i.app x), er]
      intro B φ hφ
      rw [← i.naturality, hx φ hφ]; rfl

namespace Grass

variable {M : QC X} {r : ℕ}

lemma lift_desc {i : Y ⟶ Z} (hi : ZarEquiv i) (b : Z ⟶ X) (a : Y ⟶ X)
    (e : i ≫ b = a)
    {N : QC Y} (hN : N.HasRank r)
    (p : (QC.pull a).obj M ⟶ N) (hp : Surjective p) :
    ∃ g, i ≫ g = lift a M hN p hp := by
  subst a
  let F := QC.pull i
  have : F.IsEquivalence := hi.pull_isEquivalence
  let N' := F.objPreimage N
  let e : F.obj N' ≅ N := F.objObjPreimageIso N
  let p' : (QC.pull b).obj M ⟶ N' := F.preimage (p ≫ e.inv)
  have he : F.map p' = p ≫ e.inv := F.map_preimage _
  have hp' : Surjective p' := hi.surj.surj_desc (show Surjective (F.map p') by
    rw [he]; exact hp.comp (.of_isIso _))
  have hN' : N'.HasRank r := hi.surj.rank_desc (fun {_} y =>
    (hN y).equiv (LinearEquiv.ofBijective (e.inv.appL y) (e.inv.app_bijective y)))
  refine ⟨lift b M hN' p' hp', ?_⟩
  rw [← lift_comp]
  exact lift_iso _ _ _ _ _ _ _ _ e (by
    change F.map p' ≫ _ = _
    rw [he]
    exact show (p ≫ e.inv) ≫ e.hom = p by simp)

lemma zariski [Zariski X] (M : QC X) (r : ℕ) : Zariski (Grass M r) := by
  have hi := (Grass M r).zarEquiv_toSheafify
  obtain ⟨b,e⟩ := hi.exists_desc (π M r)
  obtain ⟨g,hg⟩ := lift_desc hi b _ e (hasRank_Q M r) (q M r) (surjective_q M r)
  exact Zariski.of_retract _ g (hg.trans (lift_pull (𝟙 _)))

end Grass
end OAI.NumberTheory.Langlands.AG

end

/-! # First geometry properties -/

public section

namespace OAI.NumberTheory.Langlands.AG.Grass.Build
open _root_.CategoryTheory QC Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

lemma spec_scheme (M : QC (Spec A)) (r : ℕ) : IsScheme (Grass M r) := by
  obtain ⟨ι,p,hp⟩ := free_quotient M
  have := zariski (free (Spec A) ι) r
  have : IsScheme (Grass (free (Spec A) ι) r) :=
    .of_cover (Chart.openImm _) (Chart.cover _) (fun _ => AffSpace.scheme ..)
  exact (closedImm_pre r hp).affine.representable.scheme

lemma rep (M : QC X) (r : ℕ) : Representable (π M r) := by
  intro A T i b j sq
  have := spec_scheme ((QC.pull j).obj M) r
  have h := representable_spec (π ((QC.pull j).obj M) r)
  exact (BaseStable.factor Representable (isPullback j M r) h sq
    (𝟙 _) (Category.id_comp _)).scheme

lemma check_local (P : MorProp k) [TargetLocal P] [BaseStable P]
    (M : QC X) (r : ℕ)
    (h : ∀ ⦃A⦄ (x : X A), ZLocal A fun φ =>
      P (π ((QC.pull (ofPoint (X.map φ x))).obj M) r)) :
    P (π M r) :=
  TargetLocal.mk_local (rep M r).relZariski fun _ x =>
    (h x).mono fun φ g => BaseStable.factor P
      (isPullback (ofPoint (X.map φ x)) M r) g (pb.isPullback ..) _ (Category.id_comp _)

lemma via_iso (P : MorProp k) [BaseStable P] [CompStable P]
    {M N : QC X} (e : M ≅ N) (r : ℕ) (h : P (π N r)) : P (π M r) :=
  CompStable.comp (BaseStable.of_iso P (Grass.congr r e).hom) h

lemma smooth_free (X : Space k) (ι : Type) [Finite ι] (r : ℕ) :
    Smooth (π (free X ι) r) := by
  apply Locally.of_local (rep _ _)
  intro t
  obtain ⟨e,he⟩ := Chart.cover X t
  exact ⟨_,_,Chart.openImm X e,he,AffSpace.smooth_π ..⟩

lemma smooth {M : QC X} (h : M.IsBundle) (r : ℕ) : Smooth (π M r) := by
  apply check_local
  intro A x
  refine (h.local_free x).mono ?_
  rintro _ _ ⟨n,e⟩
  exact via_iso Smooth e.some r (smooth_free ..)

lemma ft_free (A : CommAlgCat.{0} k) (ι : Type) [Finite ι] (r : ℕ) :
    FiniteType (π (free (Spec A) ι) r) where
  locallyFiniteType := (smooth_free ..).locallyFinitePresentation.locallyFiniteType
  quasiCompact := (quasiCompact_affine _ (.spec _)).mpr
    (.of_cover _ (fun _ => (AffSpace.affine_π ..).quasiCompact.isQuasiCompact
      (IsAffine.spec A).isQuasiCompact) (Chart.cover _))

lemma ft {M : QC X} (h : M.IsFinite) (r : ℕ) : FiniteType (π M r) := by
  apply check_local
  intro A x
  refine ZLocal.of_forall ?_
  intro _ φ
  obtain ⟨n,p,hp⟩ := finite_free_quotient (h.pull (ofPoint (X.map φ x)))
  exact (FiniteMap.finiteType (closedImm_pre r hp).finiteMap).comp (ft_free ..)

private lemma extend {R K M N : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module K N]
    {f : M →ₛₗ[algebraMap R K] N} (hf : IsBC f) {r : ℕ}
    (x : QuotientPoint K N r) :
    ∃ y, QuotientPoint.map hf y = x := by
  have clear (n : N) : ∃ (a : nonZeroDivisors R) (m : M),
      algebraMap R K a • n = f m := by
    induction n using hf.inductionOn with
    | mem m => exact ⟨1,m,by simp⟩
    | add n n' ih jh =>
      obtain ⟨a,m,e⟩ := ih
      obtain ⟨b,m',e'⟩ := jh
      refine ⟨a*b, (b:R) • m + (a:R) • m', ?_⟩
      rw [map_add, map_smulₛₗ, map_smulₛₗ, ← e, ← e', Submonoid.coe_mul,
        map_mul, smul_add, mul_smul, mul_smul, smul_comm _ _ n]
    | smul c n ih =>
      obtain ⟨a,m,e⟩ := ih
      obtain ⟨⟨d,b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) c
      refine ⟨a*b, d • m, ?_⟩
      rw [map_smulₛₗ, ← e, ← h, Submonoid.coe_mul, map_mul, mul_smul,
          smul_comm _ c n, ← mul_smul c, smul_comm]
  let L := x.kernel.comap f
  have e : spanMap f L = x.kernel := by
    refine le_antisymm (spanMap_le.mpr le_rfl) fun n hn => ?_
    obtain ⟨a,m,h⟩ := clear n
    have hm : m ∈ L := Submodule.mem_comap.mpr (h ▸ Submodule.smul_mem _ _ hn)
    refine ((spanMap f L).smul_mem_iff (IsLocalization.map_units K a).ne_zero).mp ?_
    rw [h]
    exact spanMap_le.mp (le_refl (spanMap f L)) hm
  have : Module.Flat R (M ⧸ L) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro m ⟨a,h⟩
    obtain ⟨m,rfl⟩ := L.mkQ_surjective m
    have ht : (a:R) • m ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h
    rw [show L = x.kernel.comap f from rfl, Submodule.mem_comap, map_smulₛₗ] at ht
    exact (Submodule.Quotient.mk_eq_zero L).mpr
      ((x.kernel.smul_mem_iff (IsLocalization.map_units K a).ne_zero).mp ht)
  have : Module.Free R (M ⧸ L) := Module.free_of_flat_of_isLocalRing
  have hr := HasRank.of_basis (Module.finBasis R (M ⧸ L))
  have hr' := hr.baseChange (hf.mapQ L)
  rw [e] at hr'
  rw [hr'.unique x.hasRank] at hr
  exact ⟨⟨L,hr⟩, QuotientPoint.ext e⟩

lemma valuative {M : QC X} (h : M.IsFinite) (r : ℕ) :
    ValuativeExistence (π M r) := by
  rintro V _ _ ⟨x,p⟩ y e
  change x = _ at e
  subst x
  have := h y
  obtain ⟨q,hq⟩ := extend (K:=FractionRing V) (M.isBC (toFrac V) rfl) p
  exact ⟨⟨y,q⟩, congrArg (Point.mk _) hq, rfl⟩

lemma proper {M : QC X} (h : M.IsFinite) (r : ℕ) :
    Proper (π M r) :=
  ⟨ft h r, separated M r, ValuativeExistence.universallyClosed (valuative h r) (ft h r).quasiCompact⟩

end OAI.NumberTheory.Langlands.AG.Grass.Build
