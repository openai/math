module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Shift
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.NumberTheory.Langlands.EtaleLift
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.ValuativeBasic
import OAI.NumberTheory.Langlands.AG.SmallSupport
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper

/-!
# Strictly local specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


variable {A K : Type} [CommRing A] [Field K]

private lemma lift {B C : CommAlgCat.{0} ℤ} (i : B ⟶ C)
    {P : Spc} {f : P ⟶ Spec B}
    (t : ∀ x, f.app x = i →
      ∃! y, f.app y = 𝟙 _ ∧ P.map i y = x)
    (x : Spec C ⟶ P) (e : x ≫ f = Spec.map i) :
    ∃! y, y ≫ f = 𝟙 _ ∧ Spec.map i ≫ y = x := by
  obtain ⟨y,⟨hy,ey⟩,u⟩ := t (x.app (𝟙 _)) (congrArg (·.app (𝟙 _)) e)
  refine ⟨ofPoint y, ⟨?_,by rw [← ofPoint_map,ey,ofPoint_app_id]⟩,?_⟩
  · rw [ofPoint_comp,hy]
    rfl
  · rintro z ⟨hz,ez⟩
    rw [← u (z.app (𝟙 _)) ⟨congrArg (·.app (𝟙 _)) hz,?_⟩,ofPoint_app_id]
    erw [← z.naturality,← ez]
    rfl

lemma windows_local [IsLocalRing A] [StrictLocal A]
    (φ : A →+* K) [IsLocalHom φ] :
    PreservesWindows φ := by
  let i : aff A ⟶ aff K := CommAlgCat.ofHom φ.toIntAlgHom
  have : IsLocalHom i.hom.toRingHom := ‹IsLocalHom φ›
  intro P f _ h
  exact lift i (fun x e => h.etaleLift (Field.toIsField K) i x _ e)

lemma windows_frac [IsDomain A] [ValuationRing A]
    [Algebra A K] [IsFractionRing A K] :
    PreservesWindows (algebraMap A K) := by
  let i : aff A ⟶ aff K := CommAlgCat.ofHom (algebraMap A K).toIntAlgHom
  have hi : Function.Injective i := IsFractionRing.injective ..
  intro P f h _
  refine lift i (fun x e => ?_)
  have k : ValuativeExistence f := h.proper.universallyClosed.valuativeExistence h.proper.finiteType.representable
  obtain ⟨y,ey,hy⟩ := k.exists_lift x (𝟙 _) e
  exact ⟨y,⟨hy,ey⟩,fun z hz =>
    h.proper.separated.injective hi (hz.1.trans hy.symm) (hz.2.trans ey.symm)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma full_local [Concrete] [ProperBC]
    [IsLocalRing A] [StrictLocal A] [IsAlgClosed K]
    (φ : A →+* K) [IsLocalHom φ] (hl : IsUnit (ℓ : A))
    {P : Over (spec A)} (h : Proper P.hom)
    {X : Over (spec K)} (a : Change φ P X) (i : ℕ) :
    Function.Bijective (RAdic.pull etale ℓ a.top i) := by
  let q : etale.Pt (spec A) := ⟨GeoFld.of K,sp φ⟩
  have inv : InvertibleOn (spec A) ℓ := by
    intro p
    simpa using (hl.map (ringOfSpec p.x)).ne_zero
  let U := Adic.unit ℓ etale P.left
  have bc : U.BC P.hom := fun n => ProperBC.bc h (U.killed n) inv
  change Function.Bijective (U.pullH a.top i).Q
  rw [← U.fiberTo_edge P.hom q a.top X.hom a.sq.w i]
  apply Tower.Hom.Bijective.Q
  intro n
  exact (bc.to q _ _ a.sq i n).comp (U.edgeAt_split _ q (StrictLocal.split_point φ) i n)

variable [IsDomain A]

private lemma primitive_map {x : A} {n : ℕ} (h : IsPrimitiveRoot x n)
    (u : IsUnit (n : A)) (φ : A →+* K) :
    IsPrimitiveRoot (φ x) n := by
  refine ⟨by rw [← map_pow,h.pow_eq_one,map_one], fun m e => h.dvd_of_pow_eq_one m ?_⟩
  have g := geom_sum_mul (x^m) n
  rw [← pow_mul, mul_comm m n, pow_mul,h.pow_eq_one,one_pow,sub_self,mul_eq_zero,
    sub_eq_zero] at g
  refine g.resolve_left (fun t => (u.map φ).ne_zero ?_)
  simpa [e] using congrArg φ t

lemma wheel_frac [IsIntegrallyClosed A] [Algebra A K] [IsFractionRing A K]
    (hl : IsUnit (ℓ : A)) (r : Roots K ℓ) :
    ∃ z : Mu.Wheel (spec A) ℓ, z.pull (sp (algebraMap A K)) = r.wheel := by
  have i (n) : IsIntegral A (r.root n) :=
    ((r.primitive n).isIntegral (NeZero.pos _)).tower_top
  choose x hx using fun n => IsIntegrallyClosed.algebraMap_eq_of_integral (i n)
  have inj := IsFractionRing.injective A K
  have hp (n) := IsPrimitiveRoot.of_map_of_injective ((hx n).symm ▸ r.primitive n :
    IsPrimitiveRoot (algebraMap A K (x n)) (ℓ^(n+1))) inj
  let b (n : ℕ) : Mu.Basis (spec A) (ℓ^(n+1)) :=
    Mu.Basis.ofUnit ((hp n).isUnit (NeZero.ne _)).unit (Units.ext (hp n).pow_eq_one)
      (fun _ => primitive_map (hp n) (by rw [Nat.cast_pow]; exact hl.pow _))

  have u (n) : x (n+1)^ℓ = x n := inj (by rw [map_pow,hx,hx,r.compat])
  refine ⟨⟨b,?_⟩,?_⟩
  · intro n
    refine Mu.Basis.ext_geo _ _ (fun p => ?_)
    unfold Mu.Basis.down
    dsimp only
    rw [Mu.read_down]
    change ringOfSpec p.x (x (n+1)) ^ _ = ringOfSpec p.x (x n)
    rw [← map_pow,pow_succ' _ (n+1),Nat.mul_div_cancel _ (NeZero.pos _),u]
  · apply Mu.Wheel.ext
    funext n
    refine Mu.Basis.ext_geo _ _ (fun p => ?_)
    change ringOfSpec (p.x ≫ sp (algebraMap A K)) (x n) = ringOfSpec p.x (r.root n)
    rw [ringOfSpec_comp,ringOfSpec_sp,RingHom.comp_apply,hx]

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
