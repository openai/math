module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
import Mathlib.RingTheory.NoetherNormalization
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Elementary upper bound for point counts -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PointCount

private lemma fiber {R A : Type} [CommRing R] [CommRing A]
    (i : R →+* A) (hi : i.Finite) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (g : R →+* k),
      Nat.card {f : A →+* k // f.comp i = g} ≤ N := by
  let := i.toAlgebra
  have : Module.Finite R A := hi

  obtain ⟨s,hs⟩ := this.fg_top
  refine ⟨s.card, fun k _ g => ?_⟩
  let := g.toAlgebra
  let inc : {f : A →+* k // f.comp i = g} → (A →ₐ[R] k) :=
    fun f => ⟨f, fun a => DFunLike.congr_fun f.2 a⟩
  let eval : (A →ₗ[R] k) →ₗ[k] (s → k) :=
    ⟨⟨fun f x => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have he : Function.Injective eval :=
    fun _ _ e => LinearMap.ext_on hs (fun x hx => congrFun e ⟨x,hx⟩)
  have hl := ((linearIndependent_algHom_toLinearMap R A k).map' eval (LinearMap.ker_eq_bot.mpr he)).comp
    inc (fun _ _ e => Subtype.ext (congrArg AlgHom.toRingHom e))
  have := hl.finite
  let := Fintype.ofFinite {f : A →+* k // f.comp i = g}
  simpa [Nat.card_eq_fintype_card] using hl.fintype_card_le_finrank


variable {p d : ℕ} [Fact p.Prime]

private lemma ring (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] (hd : ringKrullDim A ≤ d) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Finite k] [Finite (A →+* k)],
      Nat.card (A →+* k) ≤ C * Nat.card k ^ d := by
  cases subsingleton_or_nontrivial A
  · refine ⟨0, fun k _ _ _ => ?_⟩
    have : IsEmpty (A →+* k) := ⟨fun f => zero_ne_one (by rw [← f.map_zero, ← f.map_one, Subsingleton.elim (0:A) 1])⟩
    simp
  obtain ⟨s,g,inj,hg⟩ := exists_finite_inj_algHom_of_fg (ZMod p) A
  have hsd : s ≤ d := by
    rw [OAI.NumberTheory.Transcendence.Modularity.CNL.dim_eq_of_integral g.toRingHom
      (RingHom.Finite.to_isIntegral hg) inj, MvPolynomial.ringKrullDim_of_isNoetherianRing] at hd
    simpa using hd
  obtain ⟨N,hN⟩ := fiber g.toRingHom hg
  refine ⟨N, fun k _ _ _ => ?_⟩

  let F := MvPolynomial (Fin s) (ZMod p) →+* k
  let h : F → Fin s → k := fun f j => f (MvPolynomial.X j)
  have ih : Function.Injective h := by
    intro x y e
    exact MvPolynomial.ringHom_ext
      (DFunLike.congr_fun (Subsingleton.elim (x.comp MvPolynomial.C) (y.comp MvPolynomial.C)))
      (congrFun e)
  have : Finite F := Finite.of_injective _ ih
  have hcard : Nat.card F ≤ Nat.card k ^ d := by
    apply (Nat.card_le_card_of_injective _ ih).trans
    rw [Nat.card_fun, Nat.card_fin]
    exact Nat.pow_le_pow_right Nat.card_pos hsd
  let := Fintype.ofFinite F
  let proj : (A →+* k) → F := fun f => f.comp g.toRingHom
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_sigma]
  apply (Finset.sum_le_sum (fun f _ => hN k f)).trans
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  exact Nat.mul_le_mul_left _ hcard

private lemma affine (A : Type) [CommRing A] (f : Sp A ⟶ Sp (ZMod p))
    [LocallyOfFiniteType f] (hd : topologicalKrullDim (Sp A) ≤ d) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Finite k],
      Nat.card ((Sp A).pt k) ≤ C * Nat.card k ^ d := by
  let := (Sp.pre f).toAlgebra
  have h : LocallyOfFiniteType (Sp.map (Sp.pre f)) := by rw [Sp.map_pre]; infer_instance
  have : (Sp.pre f).FiniteType := HasRingHomProperty.Spec_iff.mp h
  have : Algebra.FiniteType (ZMod p) A := this
  obtain ⟨C,hC⟩ := ring p A (topologicalKrullDim_sp A ▸ hd)
  refine ⟨C,fun k _ _ => ?_⟩
  have := finite_abs_pt f k
  have : Finite (A →+* k) := Finite.of_equiv _ Sp.ptEquiv
  rw [Nat.card_congr Sp.ptEquiv]
  exact hC k

variable {X : Scheme.{0}}

/-- Crude bound by dimension. -/
lemma bound (f : X ⟶ Sp (ZMod p)) [QuasiCompact f] [LocallyOfFiniteType f]
    (hd : topologicalKrullDim X ≤ d) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Finite k],
      Nat.card (X.pt k) ≤ C * Nat.card k ^ d := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := X.affineOpenCover
  let u (x : X) : Sp (U.X (U.idx x)) ⟶ X := U.f (U.idx x)
  have (x : X) : IsOpenImmersion (u x) := U.map_prop _
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => Set.range (u x))
    (fun x _ => (u x).opensRange.isOpen.mem_nhds (U.covers x))

  choose C hC using (fun x : t => affine _ (u x ≫ f)
    ((u x).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd))
  refine ⟨∑ x : t, C x, fun k _ _ => ?_⟩
  let Y (x : t) := Spec (U.X (U.idx x))
  have (x : t) : Finite ((Y x).pt k) := finite_abs_pt (u x ≫ f) k
  let push : (Σ x, (Y x).pt k) → X.pt k := fun v => (u v.1).pt v.2
  have surj : Function.Surjective push := by
    intro v
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ v.support))
    have hm : Set.range v.hom ⊆ Set.range (u x) := by
      rintro _ ⟨a,rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint k)]; exact h
    exact ⟨⟨⟨x,hx⟩,⟨IsOpenImmersion.lift _ _ hm⟩⟩,Scheme.pt.ext (IsOpenImmersion.lift_fac _ _ hm)⟩
  apply (Nat.card_le_card_of_surjective _ surj).trans
  rw [Nat.card_sigma,Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => hC x k

lemma open_bound (f : X ⟶ Sp (ZMod p)) [QuasiCompact f] [LocallyOfFiniteType f]
    [IrreducibleSpace X] (hd : topologicalKrullDim X ≤ d + 1)
    {U : Scheme.{0}} (j : U ⟶ X) [Nonempty U] [IsOpenImmersion j] :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Finite k],
      Nat.card (U.pt k) ≤ Nat.card (X.pt k) ∧
      Nat.card (X.pt k) ≤ Nat.card (U.pt k) + C * Nat.card k ^ d := by
  obtain ⟨Y,i,_,hi⟩ : ∃ (Y : Scheme) (i : Y ⟶ X),
      IsClosedImmersion i ∧ Set.range i = (Set.range j)ᶜ := by
    open Scheme.IdealSheafData in
    exact ⟨_, (vanishingIdeal ⟨_,j.opensRange.isOpen.isClosed_compl⟩).subschemeι,
      inferInstance, by rw [range_subschemeι,coe_support_vanishingIdeal]; rfl⟩
  have hg : genericPoint X ∈ Set.range j := by
    exact ((genericPoint_spec X).mem_open_set_iff j.opensRange.isOpen).mpr
      (Set.univ_inter _ ▸ Set.range_nonempty _)
  have hdim : topologicalKrullDim Y ≤ d := by
    rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
    apply iSup_le
    intro y
    rw [← i.height_of_isClosedImmersion]
    have e : i y < genericPoint X := by
      refine lt_of_le_not_ge (genericPoint_specializes _) ?_
      intro he
      exact (show i y ∈ (Set.range j)ᶜ from hi ▸ Set.mem_range_self _)
        (Specializes.mem_open he j.opensRange.isOpen hg)
    have he := (Scheme.height_le_dim (genericPoint X)).trans hd

    have hk : Order.height (genericPoint X) ≤ d + 1 := by exact_mod_cast he
    have := (ENat.add_le_add_iff_right (by simp)).mp ((Order.height_add_one_le e).trans hk)
    exact_mod_cast this
  obtain ⟨C,hC⟩ := bound (i ≫ f) hdim
  refine ⟨C,fun k _ _ => ?_⟩
  have := finite_abs_pt f k
  have := finite_abs_pt (i ≫ f) k
  have : Finite (U.pt k) := Finite.of_injective _ j.pt_injective
  refine ⟨Nat.card_le_card_of_injective _ j.pt_injective, ?_⟩
  suffices w : Function.Surjective (Sum.elim (γ := X.pt k) j.pt i.pt) by
    apply (Nat.card_le_card_of_surjective _ w).trans
    rw [Nat.card_sum]
    gcongr
    exact hC _
  intro v
  by_cases hv : v.support ∈ Set.range j
  · exact ⟨Sum.inl (v.lift j hv),v.pt_lift j hv⟩
  · have hs : Set.range v.hom ⊆ Set.range i := by
      rw [hi]; rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
      exact hv
    obtain ⟨g,e⟩ := IsClosedImmersion.exists_lift_of_reduced _ _ hs
    exact ⟨Sum.inr ⟨g⟩,Scheme.pt.ext e⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PointCount
