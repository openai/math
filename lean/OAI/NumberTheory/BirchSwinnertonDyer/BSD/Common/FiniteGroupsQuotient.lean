module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Cartier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Freeness descent and the kernel order argument -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section
open Module TensorProduct Ideal

namespace BSD.Common

section

variable {A B M : Type} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M]
variable {ι : Type}

lemma span_of_fiberBasis [Module.Finite A M] (v : ι → M)
    (h : ∀ P : MaximalSpectrum A, ∃ b : Basis ι (A ⧸ P.1) ((A ⧸ P.1) ⊗[A] M),
      ∀ i, (1 : A ⧸ P.1) ⊗ₜ[A] v i = b i) :
    Submodule.span A (Set.range v) = ⊤ := by
  by_contra hn
  obtain ⟨p,hp,hv⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  obtain ⟨I,_,e⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hp)
  obtain ⟨e⟩ := e
  obtain ⟨b,hb⟩ := h ⟨I,‹_›⟩
  let f := e.toLinearMap ∘ₗ p.mkQ
  have hz : f.liftBaseChange (A ⧸ I) = 0 := by
    refine b.ext fun i => ?_
    have : p.mkQ (v i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hv (Submodule.subset_span ⟨_, rfl⟩))
    rw [← hb]
    simp [f,this]
  have hf : Function.Surjective f := e.surjective.comp p.mkQ_surjective
  obtain ⟨x,hx⟩ := hf 1
  simpa [hx] using DFunLike.congr_fun hz (1 ⊗ₜ[A] x)

variable [Algebra A B]

lemma basis_descend [Finite (MaximalSpectrum A)] [Module.Finite A M]
    [Nontrivial B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B))
    {n : ℕ} (b : Basis (Fin n) B (B ⊗[A] M)) :
    Nonempty (Basis (Fin n) A M) := by
  let := @Ideal.Quotient.field
  have rk (P : MaximalSpectrum A) :
      finrank (A ⧸ P.1) ((A ⧸ P.1) ⊗[A] M) = n := by
    obtain ⟨Q,_,he⟩ := P.1.exists_ideal_over_maximal_of_isIntegral (S := B)
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    have : Q.LiesOver P.1 := ⟨he.symm⟩
    let c := ((b.baseChange (B ⧸ Q)).map
      (AlgebraTensorModule.cancelBaseChange A B _ _ _)).map
      (AlgebraTensorModule.cancelBaseChange A (A ⧸ P.1) _ _ _).symm
    rw [← finrank_baseChange (R := B ⧸ Q), finrank_eq_card_basis c, Fintype.card_fin]
  let d (P) := finBasisOfFinrankEq _ _ (rk P)
  -- CRT as in Module.nonempty_basis_of_flat_of_finrank_eq.
  have hp := pi_tensorProductMk_quotient_surjective M
    (fun P : MaximalSpectrum A => P.1) (fun _ _ h =>
      isCoprime_of_isMaximal (fun e => h (MaximalSpectrum.ext e)))
  choose v hv using fun i => hp (fun P => d P i)
  have hspan := span_of_fiberBasis v (fun P => ⟨d P, fun i => congrFun (hv i) P⟩)
  refine ⟨Basis.mk (LinearIndependent.of_comp (TensorProduct.mk A B M 1) ?_) hspan.ge⟩
  refine LinearIndependent.restrict_scalars (K := B)
    (by simpa only [Algebra.smul_def, mul_one] using hinj) ?_
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (finrank_eq_card_basis b).symm
  rw [Set.range_comp, ← Submodule.baseChange_span, hspan, Submodule.baseChange_top]

end

open CategoryTheory
namespace GS
variable {R : Type} [CommRing R] {G H : GS R}

lemma translation_square (f : G ⟶ H) :
    PtPullback (prodFst G (ker f))
      (prodFst G (ker f) + prodSnd G _ ≫ kerι f) f f := by
  constructor
  · ext S _ a x
    change f.app a x.1 = f.app a (x.1 + x.2.val)
    rw [map_add, x.2.property, add_zero]
  · intro S _ a x y h₁ h₂
    refine Prod.ext h₁ (Subtype.ext ?_)
    change x.1 + x.2.val = y.1 + y.2.val at h₂
    change x.1 = y.1 at h₁
    rw [h₁] at h₂
    exact add_left_cancel h₂
  · intro S _ a x y h
    change G.pt a at x y
    change f.app a x = f.app a y at h
    exact ⟨(x, ⟨-x+y, by rw [AddMonoidHom.mem_ker,map_add,map_neg,h,neg_add_cancel]⟩),
      rfl, show x + (-x + y) = y from add_neg_cancel_left _ _⟩

abbrev NatHom.pullAlgebra (f : G ⟶ H) : Algebra H.Func G.Func :=
  f.pullFun.toRingHom.toAlgebra

lemma pull_tower (f : G ⟶ H) :
    letI := f.pullAlgebra
    IsScalarTower R H.Func G.Func := by
  let := f.pullAlgebra
  exact IsScalarTower.of_algebraMap_eq' f.pullFun.comp_algebraMap.symm

lemma translation_equiv [G.Aff] [H.Aff] (f : G ⟶ H) :
    letI := f.pullAlgebra
    Nonempty ((G.Func ⊗[H.Func] G.Func) ≃ₐ[G.Func] (G.Func ⊗[R] (ker f).Func)) := by
  let := f.pullAlgebra
  let := (prodFst G (ker f)).pullAlgebra
  obtain ⟨e,_⟩ := equiv_of_isPushout (R := H.Func) G.Func G.Func (G.prod (ker f)).Func _
    (Sch.PtPullback.isPushout (translation_square f))
  refine ⟨e.trans (AlgEquiv.ofRingEquiv
    (f := (Sch.prodFuncEquiv G.space (ker f).space).toRingEquiv) (fun x => ?_))⟩
  exact Sch.eval_prodGpt_left G.space (ker f).space x

variable {k : Type} [Field k] {G H : GS k} [G.FiniteFree] [H.FiniteFree]

lemma pull_basis (f : G ⟶ H) (hinj : Function.Injective f.pullFun) :
    letI := f.pullAlgebra
    Nonempty (Basis (Fin (ker f).finOrder) H.Func G.Func) := by
  let := f.pullAlgebra
  have := pull_tower f
  have : Module.Finite H.Func G.Func := .of_restrictScalars_finite k _ _
  have : Nontrivial G.Func := (G.eval (0 : G.pts k)).domain_nontrivial
  have := IsArtinianRing.of_finite k H.Func
  obtain ⟨e⟩ := translation_equiv f
  exact basis_descend (B := G.Func) hinj
    (((finBasis k (ker f).Func).baseChange G.Func).map e.symm.toLinearEquiv)

lemma finOrder_ker_of_injective (f : G ⟶ H) (hinj : Function.Injective f.pullFun) :
    (ker f).finOrder * H.finOrder = G.finOrder := by
  let := f.pullAlgebra
  have := pull_tower f
  have : Nontrivial H.Func := (H.eval (0 : H.pts k)).domain_nontrivial
  obtain ⟨b⟩ := pull_basis f hinj
  have := Module.Free.of_basis b
  have h := finrank_mul_finrank k H.Func G.Func
  rw [finrank_eq_card_basis b, Fintype.card_fin, mul_comm] at h
  exact h

end GS

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

private lemma residue_closed (k : Type) [Field k] [IsAlgClosed k]
    (F : Type) [Field F] [Algebra k F] [Module.Finite k F] : IsAlgClosed F := by
  let f : F →ₐ[k] k := IsAlgClosed.lift
  let e := AlgEquiv.ofBijective f ⟨f.injective, fun x => ⟨_, f.commutes x⟩⟩
  exact IsAlgClosed.of_ringEquiv k F e.symm.toRingEquiv

private lemma residue_extend (k : Type) [Field k] [IsAlgClosed k]
    [Algebra k A] [Module.Finite k A]
    [Module.Finite A B] (hinj : Function.Injective (algebraMap A B))
    (P : MaximalSpectrum A) :
    Nonempty (B →ₐ[A] (A ⧸ P.1)) := by
  let := @Ideal.Quotient.field
  have := residue_closed k (A ⧸ P.1)
  obtain ⟨Q,_,he⟩ := P.1.exists_ideal_over_maximal_of_isIntegral (S := B)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  have : Q.LiesOver P.1 := ⟨he.symm⟩
  have : Module.Finite (A ⧸ P.1) (B ⧸ Q) := .of_restrictScalars_finite A _ _
  let i : (B ⧸ Q) →ₐ[A ⧸ P.1] (A ⧸ P.1) := IsAlgClosed.lift
  exact ⟨(i.restrictScalars A).comp (Ideal.Quotient.mkₐ _ Q)⟩

private def bcPow (p : PowerBasis A B)
    (C : Type) [CommRing C] [Algebra A C] : PowerBasis C (C ⊗[A] B) where
  gen := 1 ⊗ₜ[A] p.gen
  dim := p.dim
  basis := p.basis.baseChange C
  basis_eq_pow i := by simp [p.basis_eq_pow]

private lemma descendPow (k : Type) [Field k] [IsAlgClosed k]
    [Algebra k A] [Module.Finite k A] [Nontrivial B]
    (hinj : Function.Injective (algebraMap A B))
    (p : PowerBasis B (B ⊗[A] B)) [Module.Finite A B] :
    Nonempty (PowerBasis A B) := by
  have := IsArtinianRing.of_finite k A
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  obtain ⟨b⟩ := basis_descend hinj p.basis
  have aux (P : MaximalSpectrum A) :
      ∃ (x : (A ⧸ P.1) ⊗[A] B)
        (b : Basis (Fin p.dim) (A ⧸ P.1) ((A ⧸ P.1) ⊗[A] B)),
        ∀ i, b i = x ^ i.val := by
    obtain ⟨f⟩ := residue_extend k hinj P
    let := f.toRingHom.toAlgebra
    have : IsScalarTower A B (A ⧸ P.1) := .of_algebraMap_eq' f.comp_algebraMap.symm
    let q := (bcPow p (A ⧸ P.1)).map
      (Algebra.TensorProduct.cancelBaseChange A B _ _ B)
    exact ⟨q.gen, q.basis, q.basis_eq_pow⟩
  choose v c hc using aux
  obtain ⟨x,hx⟩ := pi_tensorProductMk_quotient_surjective B _
    (fun _ _ h => isCoprime_of_isMaximal (fun e => h (MaximalSpectrum.ext e))) v
  have hs : Submodule.span A (Set.range (fun i : Fin p.dim => x ^ i.val)) = ⊤ := by
    refine span_of_fiberBasis _ fun P => ⟨c P, fun i => ?_⟩
    have hx : (1 : A ⧸ P.1) ⊗ₜ[A] x = v P := congrFun hx P
    rw [hc, ← hx]
    simp
  exact ⟨⟨x, p.dim, basisOfTopLeSpanOfCardEqFinrank _ hs.ge
    (finrank_eq_card_basis b).symm, fun i => by simp⟩⟩

end

namespace GS
variable {k : Type} [Field k] [IsAlgClosed k]
  {G H : GS k} [G.FiniteFree] [H.FiniteFree]

lemma pull_pow (f : G ⟶ H) (hinj : Function.Injective f.pullFun)
    (p : PowerBasis k (ker f).Func) :
    letI := f.pullAlgebra
    Nonempty (PowerBasis H.Func G.Func) := by
  let := f.pullAlgebra
  have := pull_tower f
  have : Module.Finite H.Func G.Func := .of_restrictScalars_finite k _ _
  have : Nontrivial G.Func := (G.eval (0 : G.pts k)).domain_nontrivial
  obtain ⟨e⟩ := translation_equiv f
  exact descendPow k hinj ((bcPow p G.Func).map e.symm)

end GS

end BSD.Common

end
end

/-!
# Quotients of finite commutative group schemes over fields
-/

public section
noncomputable section

open CategoryTheory

namespace BSD.Common.GS

variable {R : Type} [CommRing R]

section
variable {X Y : GS R}

lemma pull_injective_of_fpqc [Y.Aff] (f : X ⟶ Y) (hf : FpqcEpi f) :
    Function.Injective f.pullFun := by
  intro a b e
  obtain ⟨T,_,i,hi,x,hx⟩ := hf Y.gpt
  change f.app _ x = Y.map i rfl Y.gpt at hx
  have := congrArg (X.eval x) e
  rw [eval_pullFun, eval_pullFun, hx, eval_map, eval_gpt] at this
  exact hi.injective this

lemma fpqc_of_ff_pull [X.Aff] [Y.Aff] (f : X ⟶ Y)
    (hf : f.pullFun.toRingHom.FaithfullyFlat) : FpqcEpi f := by
  intro S _ a y
  obtain ⟨T,_,i,j,hi,h⟩ := ff_square (b := (f.pullFun : Y.Func →+* X.Func)) hf (Y.eval y)
  have w : j.comp (algebraMap R _) = i.comp a := by
    rw [← f.pullFun.comp_algebraMap, ← RingHom.comp_assoc, ← h, RingHom.comp_assoc, eval_over]
  exact ⟨T, inferInstance, i, hi, X.map _ w X.gpt, by
    change f.app _ _ = Y.map i rfl y
    apply Y.eval_injective
    rw [eval_map, h]
    ext b
    rw [← eval_pullFun, eval_map, eval_gpt]
    rfl⟩
end

variable {k : Type} [Field k] {G H J : GS k}
  [G.FiniteFree] [H.FiniteFree] [J.FiniteFree]

lemma fpqc_of_pull_injective (f : G ⟶ H) (hi : Function.Injective f.pullFun) :
    FpqcEpi f := by
  let := f.pullAlgebra
  have : Nontrivial G.Func := (G.eval (0 : G.pts k)).domain_nontrivial
  obtain ⟨b⟩ := pull_basis f hi
  have := Module.Free.of_basis b
  have : (algebraMap H.Func G.Func).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  intro S _ a y
  exact fpqc_of_ff_pull f this y

lemma cartier_fpqc (f : G ⟶ H) [Mono f] : FpqcEpi (cartierMap f) :=
  fpqc_of_pull_injective _ (cartier_pullFun_injective_of_mono f)

omit [G.FiniteFree] in
lemma FpqcExact.finOrder {i : G ⟶ H} {p : H ⟶ J} (h : FpqcExact i p) :
    G.finOrder * J.finOrder = H.finOrder := by
  rw [finOrder_eq h.kerIso]
  exact finOrder_ker_of_injective p (pull_injective_of_fpqc p h.fpqcEpi)

lemma fpqcExact_of_finOrder (i : G ⟶ H) [Mono i] (p : H ⟶ J) (hp : FpqcEpi p)
    (hc : i ≫ p = 0) (he : G.finOrder * J.finOrder = H.finOrder) :
    FpqcExact i p := by
  have hk := FpqcExact.ker hp
  obtain ⟨l,hl⟩ := hk.lift i hc
  have : Mono l := mono_of_mono_fac hl
  have := isIso_of_finOrder_le l
    (Nat.le_of_mul_le_mul_right (hk.finOrder.trans he.symm).le J.finOrder_pos)
  exact hk.of_iso (asIso l).symm (.refl _) (.refl _) (by rw [← hl]; simp) (by simp)

lemma exists_finite_quotient (i : G ⟶ H) [Mono i] :
    ∃ (Q : GS k), Q.FiniteFree ∧ ∃ p : H ⟶ Q, FpqcExact i p := by
  refine ⟨(ker (cartierMap i)).cartier, inferInstance,
    H.bidualIso.hom ≫ cartierMap (kerι _), ?_⟩
  refine fpqcExact_of_finOrder _ _
    (FpqcEpi.compose (fpqcEpi_iso _) (cartier_fpqc _)) ?_ ?_
  · rw [← Category.assoc, ← bidualIso_naturality, Category.assoc,
      ← cartierMap_comp, kerι_comp]; simp
  · have h := (FpqcExact.ker (cartier_fpqc i)).finOrder
    rw [mul_comm]
    simpa using h


section

variable {X Y Z : GS R}

/-- Descent of injectivity through an epi. -/
lemma mono_of_factor (f : X ⟶ Z) (p : X ⟶ Y) (hp : FpqcEpi p)
    (q : Y ⟶ Z) (hq : p ≫ q = f)
    (h : ∀ {S} [CommRing S] (a : R →+* S) (x), f.app a x = 0 → p.app a x = 0) :
    Mono q := by
  rw [mono_iff_app]
  intro S _ a
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨T,_,i,hi,x,hx⟩ := hp y
  change p.app _ x = Y.map i rfl y at hx
  apply Y.map_injective_ff hi rfl
  rw [map_zero, ← hx]
  apply h
  rw [← hq, comp_app, hx, q.naturality, hy, map_zero]

lemma fpqc_of_factor (f : X ⟶ Z) (hf : FpqcEpi f)
    (p : X ⟶ Y) (q : Y ⟶ Z) (h : p ≫ q = f) : FpqcEpi q := by
  subst f
  intro S _ a z
  obtain ⟨T,_,i,hi,x,hx⟩ := hf z
  exact ⟨_, inferInstance, i, hi, p.app _ x, hx⟩

end

lemma image_factorization (f : G ⟶ H) :
    ∃ (Q : GS k), Q.FiniteFree ∧ ∃ (p : G ⟶ Q) (i : Q ⟶ H),
      FpqcExact (kerι f) p ∧ Mono i ∧ p ≫ i = f := by
  obtain ⟨Q,_,p,hp⟩ := exists_finite_quotient (kerι f)
  obtain ⟨i,hi⟩ := hp.desc f (kerι_comp _)
  refine ⟨Q,inferInstance,p,i,hp,mono_of_factor f p hp.fpqcEpi i hi ?_,hi⟩
  intro S _ a x hx
  exact congr($(hp.comp).app a ⟨x,hx⟩)

lemma finOrder_dvd_of_mono (f : G ⟶ H) [Mono f] : G.finOrder ∣ H.finOrder := by
  obtain ⟨_,_,_,h⟩ := exists_finite_quotient f
  exact ⟨_,h.finOrder.symm⟩

lemma finOrder_dvd_of_fpqc (f : G ⟶ H) (hf : FpqcEpi f) : H.finOrder ∣ G.finOrder := by
  rw [← (FpqcExact.ker hf).finOrder]
  exact dvd_mul_left _ _

lemma fpqc_of_prime_order (f : G ⟶ H) (hp : H.finOrder.Prime) (hn : f ≠ 0) :
    FpqcEpi f := by
  obtain ⟨Q,_,p,i,hp',_,rfl⟩ := image_factorization f
  rcases hp.eq_one_or_self_of_dvd _ (finOrder_dvd_of_mono i) with h|h
  · exact (hn (by rw [(isZero_of_finOrder_le h.le).eq_of_src i 0]; simp)).elim
  · have := isIso_of_finOrder_le i h.symm.le
    intro S _ a y
    exact FpqcEpi.compose hp'.fpqcEpi (fpqcEpi_iso i) y

variable {G' : GS k} [G'.FiniteFree]

lemma FpqcExact.push_kernel {i : G ⟶ H} {p : H ⟶ J} (h : FpqcExact i p)
    (q : G ⟶ G') (hq : FpqcEpi q) :
    ∃ (Y : GS k), Y.FiniteFree ∧ ∃ (u : H ⟶ Y) (j : G' ⟶ Y) (v : Y ⟶ J),
      FpqcExact (kerι q ≫ i) u ∧ FpqcExact j v ∧ q ≫ j = i ≫ u ∧ u ≫ v = p := by
  have := h.mono
  have hk := FpqcExact.ker hq
  obtain ⟨Y,_,u,hu⟩ := exists_finite_quotient (kerι q ≫ i)
  obtain ⟨v,hv⟩ := hu.desc p (by rw [Category.assoc, h.comp]; simp)
  obtain ⟨j,hj⟩ := hk.desc (i ≫ u) (by rw [← Category.assoc, hu.comp])
  have : Mono j := by
    apply mono_of_factor _ _ hq _ hj
    intro S _ a x hx
    obtain ⟨y,hy⟩ := (hu.exact a (i.app a x)).mp hx
    rw [comp_app] at hy
    exact (hk.exact a _).mpr ⟨y,h.injective a hy⟩
  refine ⟨Y,inferInstance,u,j,v,hu,fpqcExact_of_finOrder _ _
    (fpqc_of_factor _ h.fpqcEpi _ _ hv) ?_ ?_,hj,hv⟩
  · have := hk.epi
    rw [← cancel_epi q, ← Category.assoc, hj, Category.assoc, hv, h.comp]; simp
  · apply Nat.eq_of_mul_eq_mul_left (GS.ker q).finOrder_pos
    rw [hu.finOrder, ← mul_assoc, hk.finOrder, h.finOrder]

end BSD.Common.GS

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
