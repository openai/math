module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Untwist
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
public import OAI.NumberTheory.Langlands.AG.ExactBasic
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.PushMapAt
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Restriction to a cut by a section

Multiplication by the section on a QC module, followed by restriction to
the cut and push back. Always exact in the middle and on the right for a
closed immersion with the cuts as its functor of points; short exact if
module flat and section regular.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open scoped TensorProduct

private lemma of_quot {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N]
    (r : R) [Module (R ⧸ Ideal.span {r}) N]
    {f : M →ₛₗ[algebraMap R (R ⧸ Ideal.span {r})] N}
    (hf : IsBC f) (m : M) (h : f m = 0) :
    ∃ n, m = r • n := by
  have t : (1 : R ⧸ Ideal.span {r}) ⊗ₜ[R] m = 0 :=
    hf.fromTensor.injective (by rw [map_zero, hf.fromTensor_tmul, h, smul_zero])
  have q : (Submodule.Quotient.mk m : QuotSMulTop r M) = 0 := by
    apply (QuotSMulTop.equivQuotTensor r M).injective
    rw [map_zero]
    exact t
  obtain ⟨n,-,e⟩ := (Submodule.Quotient.mk_eq_zero _).mp q
  exact ⟨n,e.symm⟩

namespace QC.Line

variable {k : Type} [CommRing k] {X Y : Space k}
  (L : Line X) (s : L.sheaf.Sec)

section
variable (i : Y ⟶ X)
  (hi : ∀ ⦃A⦄ (x : X A), x ∈ Set.range i.app ↔ s.eval x = 0)

include hi

private lemma lift {M T : QC X} (a : T ⟶ M.tensor L.sheaf)
    (ha : (QC.pull i).map a = 0)
    {A} (x : X A) (e : L.Frame x) (z : T.obj x) :
    ∃ w, a.app x z = (s.right M).app x w := by
  have kill {B} (y : X B) (hy : s.eval y = 0) (v) : a.app y v = 0 := by
    obtain ⟨y,rfl⟩ := (hi y).mpr hy
    exact congrArg (fun f => Hom.app f y v) ha
  let r := e.coeff (s.eval x)
  let I := Ideal.span {r}
  let φ : A ⟶ CommAlgCat.of k (A ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  have zero : s.eval (X.map φ x) = 0 := by
    apply (e.map φ rfl).coeff_injective
    rw [← s.naturality φ rfl, e.coeff_map, Frame.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hz : M.mapL φ (x := x) rfl (e.untwist (a.app x z)) = 0 := by
    rw [mapL_apply, ← e.untwist_map, ← a.naturality, kill _ zero, Frame.untwist_zero]
  obtain ⟨w, hw⟩ := of_quot r (M.isBC φ (x := x) rfl) _ hz
  exact ⟨w, e.untwist_injective hw⟩

lemma cut_exact [IsScheme X] [HasPush i] (M : QC X) :
    ExactPair (s.right M) ((pullPushAdj i).unit.app (M.tensor L.sheaf)) := by
  have iff {T N : QC X} (a : T ⟶ N) :
      a ≫ (pullPushAdj i).unit.app N = 0 ↔ (QC.pull i).map a = 0 := by
    let e := pushHomEquiv i T ((QC.pull i).obj N)
    have h : a ≫ (pullPushAdj i).unit.app N = e ((QC.pull i).map a) :=
      ((pullPushAdj i).unit_naturality a).symm.trans
        ((pullPushAdj i).homEquiv_unit _ _ _).symm
    rw [h]; exact map_eq_zero_iff e e.injective
  apply ExactPair.of_comp_eq_zero
  · apply (iff _).mpr
    refine hom_ext fun A y m => ?_
    change (s.right M).app (i.app y) m = 0
    erw [Sec.right_app, (hi _).mp ⟨y,rfl⟩, TensorProduct.tmul_zero]
  · intro T N a b ha hb
    refine hom_ext_local fun A _ x z => ?_
    obtain ⟨e⟩ := Frame.nonempty L x
    obtain ⟨w, hw⟩ := lift L s i hi a ((iff a).mp ha) x e z
    rw [comp_app, hw]
    exact congrArg (fun f => Hom.app f x w) hb

end

/-- A regular line section. We ask that every local-valued point factor
through a point where the section is regular (a non-zero-divisor) and the
line is trivial. The stalkwise criterion thus readily implies this; but
the point witnessing this can equally well be, e.g., a deformation. -/
@[expose] def Regular : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [IsLocalRing A] (x : X A),
    ∃ (B : CommAlgCat.{0} k) (φ : B ⟶ A) (y : X B) (e : L.Frame y),
      X.map φ y = x ∧ IsRegular (e.coeff (s.eval y))

variable {L s}

lemma Regular.mono (hs : L.Regular s) {M : QC X} (h : M.IsFlat) :
    Mono (s.right M) := by
  constructor
  intro T a b hab
  refine hom_ext_local fun A _ x z => ?_
  obtain ⟨B, φ, y, e, hφ, hr⟩ := hs x
  have eq v : a.app y v = b.app y v := by
    have := h y
    apply Module.Flat.isSMulRegular_of_isRegular hr
    exact congrArg (fun f => e.untwist (Hom.app f y v)) hab
  have eq' : a.appL x = b.appL x := by
    refine (T.isBC φ hφ).ext fun v => ?_
    simp only [Hom.appL_apply, mapL_apply, Hom.naturality, eq]
  exact LinearMap.congr_fun eq' z

/-- The restriction short exact sequence. -/
lemma Regular.cut [IsScheme X] (hs : L.Regular s) {i : Y ⟶ X} [HasPush i]
    (hi : ClosedImm i)
    (e : ∀ ⦃A⦄ (x : X A), x ∈ Set.range i.app ↔ s.eval x = 0)
    {M : QC X} (h : M.IsFlat) :
    SEPair (s.right M) ((pullPushAdj i).unit.app (M.tensor L.sheaf)) :=
  ⟨L.cut_exact s i e M, hs.mono h, (epi_iff _).mpr (surjective_pushUnit hi _)⟩

end QC.Line
end OAI.NumberTheory.Langlands.AG
