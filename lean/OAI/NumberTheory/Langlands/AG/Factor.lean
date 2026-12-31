module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.CartierDense
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Dense principality of the product passes to factors -/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

open IsLocalRing

private lemma strip_factor {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} [IsLocalRing A]
    (φ : B ⟶ A) (I J : Ideal B) {t : B}
    (e : I * J = Ideal.span {t}) (r : IsRegular t) :
    (I.map φ.hom).IsPrincipal := by
  have span {x y} (hx : x ∈ I) (hy : y ∈ J) : t ∣ x * y :=
    Ideal.mem_span_singleton.mp (e ▸ Ideal.mul_mem_mul hx hy)
  obtain ⟨x,hx,y,hy,a,p,u⟩ : ∃ x ∈ I, ∃ y ∈ J, ∃ a, x * y = t * a ∧ IsUnit (φ a) := by
    by_contra! h
    have u {b} (hb : b ∈ I * J) : ∃ a, b = t * a ∧ φ a ∈ maximalIdeal A := by
      refine Submodule.mul_induction_on hb ?_ ?_
      · intro x hx y hy
        obtain ⟨a,p⟩ := span hx hy
        exact ⟨a,p,not_not.mp (mt notMem_maximalIdeal.mp (h x hx y hy a p))⟩
      · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
        exact ⟨a+b,(mul_add ..).symm, map_add φ.hom a b ▸ add_mem ha hb⟩
    obtain ⟨a,p,v⟩ := u (b := t) (e.symm ▸ Ideal.subset_span rfl)
    exact (notMem_maximalIdeal.mpr ((r.left ((mul_one t).trans p)) ▸
        ((map_one φ.hom).symm ▸ isUnit_one : IsUnit (φ 1)))) v

  refine ⟨φ x, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem ..).mpr (Ideal.mem_map_of_mem _ hx))⟩
  intro z hz
  obtain ⟨b,q⟩ := span hz hy
  apply (Ideal.unit_mul_mem_iff_mem (Ideal.span {φ x}) u).mp
  rw [Ideal.mem_span_singleton]
  refine ⟨φ b, ?_⟩
  have k : a * z = x * b :=
    r.left (by dsimp only; rw [← mul_assoc, ← p, mul_assoc, mul_comm y z, q, mul_left_comm])
  exact (map_mul ..).symm.trans ((congrArg φ.hom k).trans (map_mul ..))

public lemma QIdeal.principal_factor {k : Type} [CommRing k]
    {X : Space k} [IsScheme X] {I J : QIdeal X} (x : Reduced X)
    (f : (I * J).FG) (p : (I * J).Principal) (d : Dense (I * J).good) :
    I.Principal ∧ J.Principal := by
  have c := cartier_dense x f p d
  suffices h : ∀ I J : QIdeal X, (I * J).Cartier → I.Principal from
    ⟨h I J c,h J I (mul_comm I J ▸ c)⟩
  intro I J c A _ z
  obtain ⟨B,y,hy,u,t,r,e⟩ := c (point z (closedPoint A))
  obtain ⟨φ,rfl⟩ := hy.factor z (by
    rintro _ ⟨q,rfl⟩
    exact ((specializes_closedPoint q).map (continuous_point z)).mem_open
      hy.point_isOpenEmbedding.isOpen_range u)
  rw [I.naturality]
  exact strip_factor φ (I.val y) (J.val y) e r

end OAI.NumberTheory.Langlands.AG
