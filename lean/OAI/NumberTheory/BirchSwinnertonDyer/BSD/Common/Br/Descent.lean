module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Char.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.GroupTheory.Nilpotent

/-!
# Restriction and reduction to cyclic extensions

The cost of a Brauer class is measured by the order of a finite quotient
of the Galois group over whose kernel the class vanishes. For each prime,
a positive cost (class nonzero) can be decreased by passing either to an
extension of prime-to-it degree or to a cyclic extension. The local and global
descent arguments will use this to reduce injectivity to cyclic cases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open _root_.CategoryTheory CategoryTheory Function Topology

variable {F E : Type} [Field F] [Field E]


section Restriction
open GalAbs unitsRep

variable [Algebra F E] (i i' : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

lemma res_mapH (b : Br F) :
    res i b = CRep.mapH (restrict i) (along i) 2 b :=
  ConcreteCategory.congr_hom
    ((CRep.mapH_post (restrict i) (𝟙 _) (along i) 2).symm.trans (by rw [Category.id_comp])) b

lemma res_independent : res i = res i' := by
  obtain ⟨g,hg⟩ := exists_gal_precomp i' i
  ext b
  rw [res_mapH, res_mapH,
    CRep.mapH_conjugate (restrict i) (restrict i') g _ (along i) (along i') _]
  · intro a
    rw [restrict_conj i i' g hg, inv_mul_cancel_right]
  · intro x
    exact unitsRep.ext (hg _)

variable {L : Type} [Field L] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  (j : AlgebraicClosure E →ₐ[E] AlgebraicClosure L)

private def compProlong : AlgebraicClosure F →ₐ[F] AlgebraicClosure L :=
  (j.restrictScalars F).comp i

private lemma restrict_comp (g : GalAbs L) :
    restrict (compProlong i j) g = restrict i (restrict j g) := by
  ext x
  apply (compProlong i j).injective
  change compProlong i j _ = j (i _)
  rw [restrict_apply, restrict_apply, restrict_apply]
  rfl

lemma res_trans (k : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (b : Br F) :
    res j (res i b) = res k b := by
  rw [res_independent k (compProlong i j), res_mapH, res_mapH, res_mapH,
      ← ConcreteCategory.comp_apply, ← CRep.mapH_comp]
  refine ConcreteCategory.congr_hom (CRep.mapH_conjugate _ _ 1 ?_ _ _ ?_ 2) b
  · intro a
    rw [one_mul, mul_one, restrict_comp]
    rfl
  · intro x
    rw [map_one]
    rfl

lemma Char.restrict_independent (χ : Char F) :
    χ.restrict i = χ.restrict i' := by
  obtain ⟨g,hg⟩ := exists_gal_precomp i' i
  refine Char.ext fun a => ?_
  rw [Char.val_restrict, Char.val_restrict, restrict_conj i i' g hg]
  unfold Char.val
  apply congrArg Multiplicative.toAdd
  rw [map_mul,map_mul,map_inv,mul_comm (χ.hom g),mul_inv_cancel_right]

lemma Char.restrict_trans (k : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (χ : Char F) :
    (χ.restrict i).restrict j = χ.restrict k := by
  rw [Char.restrict_independent k (compProlong i j)]
  exact Char.ext fun g => congrArg χ.val (restrict_comp i j g).symm

lemma smul_res_kernel [FiniteDimensional F E] [CharZero F]
    (b : Br F) (h : res i b = 0) : Module.finrank F E • b = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hb : (unitsRep F).restH (restrict i) 2 b = 0 :=
    (ConcreteCategory.bijective_of_isIso ((CRep.HFunctor _ _ 2).map (along i))).1
      (h.trans (map_zero _).symm)
  rw [← index_range_restrict i,
      ← CRep.cores_restH _ _ (restrict_isOpenEmbedding i), hb, map_zero]

end Restriction

variable [CharZero F]

lemma exists_prolong_fixed (H : Subgroup (GalAbs F)) (h : IsOpen (H : Set (GalAbs F))) :
    ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure (IntermediateField.fixedField H),
      (GalAbs.restrict i).range = H := by
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective (IntermediateField.fixedField H).val
  refine ⟨i, ?_⟩
  rw [GalAbs.range_restrict, hi, IntermediateField.fieldRange_val,
    GalAbs.fixingSubgroup_fixedField H h]

namespace Char
variable (χ : Char F)

/-- Extension cut out by the character. -/
abbrev extField := IntermediateField.fixedField χ.hom.ker

lemma finite_ext : FiniteDimensional F χ.extField :=
  GalAbs.finite_fixedField _ χ.open_ker

attribute [local instance] finite_ext

lemma galois_ext : IsGalois F χ.extField := by
  unfold extField
  infer_instance

lemma finrank_of_cut [Algebra F E] [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (hi : (GalAbs.restrict i).range = χ.hom.ker) :
    Module.finrank F E = χ.order := by
  rw [← GalAbs.index_range_restrict i, hi]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ.hom).toEquiv

lemma finrank_ext : Module.finrank F χ.extField = χ.order := by
  obtain ⟨i,hi⟩ := exists_prolong_fixed _ χ.open_ker
  exact χ.finrank_of_cut i hi

lemma symbol_zero (x : Fˣ) : χ.symbol x = 0 ↔ NormFrom χ.hom x := by
  obtain ⟨i,hi⟩ := exists_prolong_fixed _ χ.open_ker
  exact χ.symbol_eq_zero_iff_norm i hi x

lemma cyclic_range : IsCyclic χ.hom.range := by
  refine ⟨⟨⟨Multiplicative.ofAdd (QModZ.generator χ.order),
    (χ.mem_range _).mpr (by rw [← addOrderOf_dvd_iff_nsmul_eq_zero,
      QModZ.order_generator])⟩, ?_⟩⟩
  intro t
  have ht : t.val.toAdd ∈ QModZ.torsion χ.order := (χ.mem_range _).mp t.2
  rw [QModZ.torsion_eq] at ht
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  exact ⟨n, Subtype.ext (congrArg Multiplicative.ofAdd hn)⟩

lemma cyclic_ext : IsCyclic (χ.extField ≃ₐ[F] χ.extField) := by
  have := χ.galois_ext
  let q := (GalAbs.quotient χ.extField.val).toMonoidHom
  have hq : q.ker = χ.hom.ker :=
    (GalAbs.quotient_ker_val _).trans (GalAbs.fixingSubgroup_fixedField _ χ.open_ker)
  apply (QuotientGroup.quotientKerEquivOfSurjective q
    (GalAbs.quotient_surjective _)).isCyclic.mp
  apply (QuotientGroup.quotientMulEquivOfEq hq).isCyclic.mpr
  exact (QuotientGroup.quotientKerEquivRange χ.hom).isCyclic.mpr χ.cyclic_range

end Char

/-- One measure of splitting complexity: a quotient of size `n`
such that restriction to its kernel annihilates the class. -/
def Cost (b : Br F) (n : ℕ) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : Finite D) (q : GalAbs F →* D), Nat.card D = n ∧
    Surjective q ∧ IsOpen (q.ker : Set (GalAbs F)) ∧
    ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (f : H →ₜ* GalAbs F), f.range ≤ q.ker → (unitsRep F).restH f 2 b = 0

lemma exists_cost (b : Br F) : ∃ n, Cost b n := by
  obtain ⟨N,hN⟩ := ((unitsRep F).eventually_restH_zero (by decide : (0:ℤ) < 2) b).exists
  have ho : IsOpen (N.toSubgroup : Set (GalAbs F)) := N.toOpenSubgroup.isOpen
  refine ⟨_, _, inferInstance, N.toSubgroup.quotient_finite_of_isOpen ho,
    QuotientGroup.mk' N.toSubgroup, rfl, QuotientGroup.mk'_surjective _, ?_⟩
  rw [QuotientGroup.ker_mk']
  exact ⟨ho,hN⟩

variable {b : Br F} {n : ℕ}

omit [CharZero F] in
lemma Cost.pos (h : Cost b n) : 0 < n := by
  obtain ⟨D,_,_,_,rfl,_⟩ := h
  exact Nat.card_pos

lemma Cost.smul (h : Cost b n) : n • b = 0 := by
  obtain ⟨D,_,_,q,rfl,qs,qo,h⟩ := h
  obtain ⟨i,hi⟩ := exists_prolong_fixed _ qo
  have := GalAbs.finite_fixedField _ qo
  have hb : res i b = 0 := by rw [res_apply, h _ hi.le, map_zero]
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q qs).toEquiv]
  change q.ker.index • b = 0
  exact (congrArg (fun m : ℕ => m • b)
      ((congrArg Subgroup.index hi).symm.trans (GalAbs.index_range_restrict i))).trans
    (smul_res_kernel _ _ hb)

lemma finite_order (b : Br F) : 0 < addOrderOf b := by
  obtain ⟨n,h⟩ := exists_cost b
  exact Nat.pos_of_dvd_of_pos
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.smul) h.pos

variable (p : ℕ) [Fact p.Prime]

private lemma smaller (D : Type) [Group D] [Finite D] [Nontrivial D] :
    ∃ S : Subgroup D, S ≠ ⊤ ∧
      (¬ p ∣ S.index ∨ ∃ c : D →* Multiplicative QModZ, S = c.ker) := by
  let P : Sylow p D := Classical.arbitrary _
  by_cases h : (P : Subgroup D) = ⊤
  swap
  · exact ⟨P,h, .inl P.not_dvd_index⟩
  have hp : IsPGroup p D := by
    intro x
    obtain ⟨n,hn⟩ := P.isPGroup' ⟨x, by rw [h]; trivial⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  have := hp.isNilpotent
  by_contra hno
  apply (_root_.Group.IsSolvable.commutator_lt_top_of_nontrivial D).not_ge
  intro x _
  refine (QuotientGroup.eq_one_iff x).mp ?_
  change Additive.ofMul (Abelianization.of x) = 0
  refine QModZ.eq_zero fun f => ?_
  let c : D →* Multiplicative QModZ :=
    (AddMonoidHom.toMultiplicative f).comp Abelianization.of
  have ht : c.ker = ⊤ := by
    by_contra h
    exact hno ⟨_, h, .inr ⟨c,rfl⟩⟩
  change x ∈ c.ker
  rw [ht]
  trivial

lemma Cost.decrease (h : Cost b n) (hb : b ≠ 0) :
    ∃ (m : ℕ) (_ : m < n) (L : IntermediateField F (AlgebraicClosure F))
      (_ : FiniteDimensional F L)
      (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L),
      Cost (res i b) m ∧
      (¬ p ∣ Module.finrank F L ∨ ∃ χ : Char F, (GalAbs.restrict i).range = χ.hom.ker) := by
  have hn : 1 < n := by
    apply lt_of_le_of_ne h.pos
    intro hn
    subst n
    exact hb (by simpa using h.smul)
  obtain ⟨D,_,_,q,rfl,qs,qo,h⟩ := h
  have := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨S,hS,hp⟩ := smaller p D
  have hlt : Nat.card S < Nat.card D := by
    by_contra! ht
    exact hS (Subgroup.eq_of_le_of_card_ge le_top (by simpa using ht))
  let H := S.comap q
  have ho : IsOpen (H : Set (GalAbs F)) := by
    apply H.isOpen_of_mem_nhds
    filter_upwards [qo.mem_nhds q.ker.one_mem] with g hg
    exact show q g ∈ S from (show q g = 1 from hg).symm ▸ S.one_mem
  let L := IntermediateField.fixedField H
  have := GalAbs.finite_fixedField _ ho
  obtain ⟨i,hi⟩ := exists_prolong_fixed H ho
  refine ⟨_,hlt,L,this,i,?_,?_⟩
  · let φ := GalAbs.restrict i
    let r : GalAbs L →* S :=
      (q.comp φ.toMonoidHom).codRestrict S fun g => hi.le ⟨g,rfl⟩
    refine ⟨S, inferInstance, inferInstance, r, rfl, ?_, ?_, ?_⟩
    · rintro ⟨x,hx⟩
      obtain ⟨g,rfl⟩ := qs x
      obtain ⟨g',rfl⟩ := hi.ge hx
      exact ⟨g',rfl⟩
    · have hk : (r.ker : Set (GalAbs L)) = φ ⁻¹' (q.ker : Set (GalAbs F)) :=
        Set.ext fun _ => Subtype.ext_iff
      rw [hk]
      exact qo.preimage φ.continuous
    · intro G _ _ _ f hf
      have hh := h (φ.comp f) (by
        rintro _ ⟨g,rfl⟩
        exact congrArg Subtype.val (show r (f g) = 1 from hf ⟨g,rfl⟩))
      rw [CRep.restH_comp] at hh
      change ((unitsRep F).res φ).restH f 2 ((unitsRep F).restH φ 2 b) = 0 at hh
      rw [res_apply, ← ConcreteCategory.comp_apply (CRep.Hom.H _ 2),
        ← CRep.restH_naturality, ConcreteCategory.comp_apply,
        hh, map_zero]
  · rcases hp with hp|⟨c,rfl⟩
    · left
      rw [← GalAbs.index_range_restrict i, hi]
      rwa [show H.index = S.index from S.index_comap_of_surjective qs]
    · exact .inr ⟨⟨c.comp q,ho⟩,hi⟩

lemma eq_zero_of_forall_prime {A : Type*} [AddCommGroup A] (x : A)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ m • x = 0) : x = 0 := by
  suffices hz : addOrderOf x = 1 by
    simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hz)
  by_contra hx
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx
  obtain ⟨m,hm,hx⟩ := h p hp
  exact hm (dvd_trans hd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx))

lemma mem_of_forall_prime {A : Type*} [AddCommGroup A] (B : AddSubgroup A) (x : A)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ m • x ∈ B) : x ∈ B := by
  refine (QuotientAddGroup.eq_zero_iff x).mp (eq_zero_of_forall_prime _ fun p hp => ?_)
  obtain ⟨m,hm,hx⟩ := h p hp
  exact ⟨m,hm,(QuotientAddGroup.eq_zero_iff _).mpr hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
