module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LisseDesc
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata

/-!
# Finite-surjective descent for constructibility
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

set_option autoImplicit false

open _root_.CategoryTheory AG Space

variable {X Y : Spc} {A B : CommAlgCat.{0} ℤ}

private lemma origin_unique [IsDomain B] (f : Spec B ⟶ Spec A) (hf : IntegralMap f)
    (y : (Spec B).Pt) (e : ptMap f y = ptMap f (origin B)) : y = origin B := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨(integralMap_spec φ).mp hf⟩
  apply (ptSpec B).injective
  by_contra ne
  have lt : ptSpec B (origin B) < ptSpec B y :=
    lt_of_le_of_ne (by simp [origin]) (Ne.symm ne)
  have lt' : primeMap φ (ptSpec B (origin B)) < primeMap φ (ptSpec B y) :=
    Ideal.IsIntegral.under_lt_under (I := (ptSpec B (origin B)).asIdeal) (R := A) lt
  rw [← ptSpec_ptMap, ← ptSpec_ptMap, e] at lt'
  exact lt_irrefl _ lt'

variable [IsDomain A] [IsNoetherianRing A] {f : Y ⟶ X}

private lemma test_above (hf : FiniteMap f) (s : Function.Surjective (ptMap f))
    (u : Spec A ⟶ X) :
    ∃ (C : CommAlgCat.{0} ℤ) (_ : IsDomain C) (_ : IsNoetherianRing C)
      (g : Spec C ⟶ Spec A) (v : Spec C ⟶ Y),
      v ≫ f = g ≫ u ∧ FiniteMap g ∧ ptMap g (origin C) = origin A := by
  obtain ⟨B,φ,b,sq⟩ := hf.affine.exists_sq u
  obtain ⟨y,e⟩ := s (ptMap u (origin A))
  obtain ⟨x,_,e⟩ := sq.exists_pt _ _ e
  let p := ptSpec B x
  let C := CommAlgCat.of ℤ (B ⧸ p.asIdeal)
  let i : B ⟶ C := CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℤ p.asIdeal)
  have hi := (closedImm_spec i).mpr Ideal.Quotient.mk_surjective
  have hg := hi.finiteMap.comp (hf.base sq)
  have := hg.finiteType.noetherian
  refine ⟨C, inferInstance,(isChart_id C).isNoetherianRing,_,Spec.map i ≫ b,
    by rw [Category.assoc,sq.w,Category.assoc],hg,?_⟩
  have ep : primeMap i ⊥ = p := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [ptMap_comp, origin, ptMap_ptSpec_symm, ep, Homeomorph.symm_apply_apply]
  exact e

lemma Sh.Constructible.of_finite {S : Site} [S.Spatial]
    (hf : FiniteMap f) (s : Function.Surjective (ptMap f))
    {F : Sh S X} (h : (F.pull f).Constructible) : F.Constructible := by
  refine constructible_iff.mpr fun A _ _ u => ?_
  obtain ⟨C,_,_,g,v,e,hg,h0⟩ := test_above hf s u
  obtain ⟨D,_,_,w,hw,l⟩ := constructible_iff.mp h v
  have cl := hg.universallyClosed.isClosedMap
  have m : origin A ∉ ptMap g '' (Set.range (ptMap w))ᶜ := by
    rintro ⟨x,hx,eq⟩
    rw [origin_unique g hg.integralMap x (eq.trans h0.symm)] at hx
    exact hx (origin_mem hw.isOpen (Set.range_nonempty _))
  obtain ⟨B,i,j,t,ht,k⟩ := shrink_test ((cl _ hw.isOpen.isClosed_compl).isOpen_compl.mem_nhds m)
  obtain ⟨b,eb⟩ := hw.exists_lift (pb.fst g t) (by
    rintro _ ⟨x,rfl⟩
    by_contra hx
    exact k (Set.mem_range_self _) ⟨_,hx,(pb.isPullback g t).pt_comm x⟩)
  refine ⟨B,i,j,t,ht, FinLisse.of_integral (hg.pb_snd t).integralMap ?_ ?_⟩
  · rw [← Set.range_eq_univ,(pb.isPullback g t).flip.range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr (fun _ _ =>
      ((origin_generic A).mem_closed_set_iff cl.isClosed_range).mp ⟨_,h0⟩ (Set.mem_univ _))
  · change (F.pull ((pb.snd g t ≫ t) ≫ u)).FinLisse
    rw [← pb.condition,← eb, Category.assoc, ← e]
    exact l.pull b

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
