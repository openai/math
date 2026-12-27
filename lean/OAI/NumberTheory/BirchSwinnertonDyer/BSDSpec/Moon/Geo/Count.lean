module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Convergence of the closed-point sum

Noether normalization on the generic fiber of an affine integral stratum,
shrinking the base (see `Normalize`). This gives both the dimension lower
bound (by `height_map`) and a bound on the number of closed points of each
residue cardinality. Group the sum by these cardinalities.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Common Order
namespace BSDSpec.Moon.Geo

/-! ## Possible cardinalities over the base -/

private def sizes (R : Type) [CommRing R] : Set ℕ :=
  {q | ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : R →+* F), q = Nat.card F}

private lemma size_gt {R : Type} [CommRing R] (q : sizes R) : 1 < q.val := by
  rcases q with ⟨_, F, _, _, _, rfl⟩
  exact Finite.one_lt_card

private structure Base (R : Type) [CommRing R] (b : ℕ) : Prop where
  sub (F : Type) [Field F] : Subsingleton (R →+* F)
  dim : ringKrullDim R = b
  sum : ∀ a : ℝ, b < a → Summable (fun q : sizes R => (q.val : ℝ) ^ (-a))

private lemma base_int : Base ℤ 1 where
  sub _ _ := inferInstance
  dim := by simpa using ring_dim_int
  sum _ h := (Real.summable_nat_rpow.mpr (neg_lt_neg (by simpa using h))).subtype _

private lemma base_p (p : ℕ) [Fact p.Prime] : Base (ZMod p) 0 where
  sub _ _ := inferInstance
  dim := by simp [Dimension.field]
  sum a ha := by
    let r := Nat.card (ZMod p)
    have ex (q : sizes (ZMod p)) : ∃ n : ℕ, q.val = r ^ n := by
      rcases q with ⟨_, F, _, _, i, rfl⟩
      let := i.toAlgebra
      exact ⟨_, Module.natCard_eq_pow_finrank⟩
    choose n e using ex
    have hi : Function.Injective n := fun x y h => Subtype.ext (by rw [e, e, h])
    have h : (r : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Finite.one_lt_card : 1 < r)) (by simpa using ha)
    refine ((summable_geometric_of_lt_one (by positivity) h).comp_injective hi).congr fun q => ?_
    simp only [Function.comp_apply, e, Nat.cast_pow]
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]

private lemma weighted {R : Type} [CommRing R] {b d N : ℕ} (hR : Base R b)
    {I : Type} (q : I → sizes R)
    (h : ∀ r, Finite {i // q i = r} ∧ Nat.card {i // q i = r} ≤ N * r.val ^ d)
    (a : ℝ) (ha : (b : ℝ) + d < a) :
    Summable (fun i => ((q i).val : ℝ) ^ (-a)) := by
  apply (Equiv.sigmaFiberEquiv q).summable_iff.mp
  suffices Summable (fun j : Σ r, {i // q i = r} => (j.1.val : ℝ) ^ (-a)) by
    refine this.congr ?_
    rintro ⟨_, i, rfl⟩
    rfl
  rw [summable_sigma_of_nonneg (fun _ => by positivity)]
  have (r : sizes R) : Finite {i // q i = r} := (h r).1
  let (r : sizes R) := Fintype.ofFinite {i // q i = r}
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => by positivity)) ?_
    ((hR.sum (a - d) (by linarith)).mul_left (N : ℝ))
  intro r
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hpos : 0 < (r.val : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one (size_gt r)
  rw [show -(a-(d:ℝ)) = d + -a by ring, Real.rpow_add hpos, Real.rpow_natCast, ← mul_assoc]
  gcongr
  exact_mod_cast (h r).2

/-! ## Affine charts -/

private noncomputable abbrev aff (A : Type) [CommRing A] := Spec (.of A)

private abbrev FT (A : Type) [CommRing A] := Algebra.FiniteType ℤ A

private lemma dim_le {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (f : B →+* A) (hf : Function.Injective f) :
    dim (aff B) ≤ (height (α := aff A) (⊥ : PrimeSpectrum A)).toNat := by
  let p : aff A := (⊥ : PrimeSpectrum A)
  change _ ≤ (height p).toNat
  let g := Spec.map (CommRingCat.ofHom f)
  have d (y : aff B) : y ≤ g p := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change Ideal.comap f ⊥ ≤ _
    rw [Ideal.comap_bot_of_injective f hf]
    exact bot_le
  rw [← _root_.ENat.natCast_le_natCast, height_nat, ← height_dense (g p) d]
  exact height_map _ p

variable {S : Type} [CommRing S]

private abbrev ideal (x : aff S) := PrimeSpectrum.asIdeal (R := S) x

private lemma bound [Algebra.FiniteType ℤ S] (η : aff S)
    (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    {b d : ℕ} (hR : Base R b) (f : MvPolynomial (Fin d) R →+* S ⧸ ideal η)
    (hf : Function.Injective f) :
    b + d ≤ (height η).toNat := by
  let p : aff (S ⧸ ideal η) := (⊥ : PrimeSpectrum _)
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal η)))
  have : IsClosedImmersion i := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  have e : i p = η := by
    apply PrimeSpectrum.ext
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← e, ← Dimension.height_finite i]
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have hb : Algebra.FiniteType ℤ (MvPolynomial (Fin d) R) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : FT (S ⧸ ideal η) := inferInstanceAs (Algebra.FiniteType ℤ _)
  have : FT (MvPolynomial (Fin d) R) := hb
  refine le_trans ?_ (dim_le f hf)
  have h := dim_eq (aff (MvPolynomial (Fin d) R))
  rw [Dimension.spec] at h
  simp [hR.dim] at h
  exact_mod_cast h.le

variable [Algebra.FiniteType ℤ S]

private lemma to_field (η : aff S) (x : CP (aff S)) (hx : x.val ≤ η)
    (F : Type) [Field F] [Finite F] (hF : Nat.card F = x.q) :
    ∃ f : S ⧸ ideal η →+* F,
      ∀ t : S, f (Ideal.Quotient.mk _ t) = 0 ↔ t ∈ ideal x := by
  obtain ⟨g, hg⟩ := Spec.map_surjective x.fromCP
  have h : Spec.map g (⊥ : PrimeSpectrum _) = x :=
    hg.symm ▸ Scheme.fromSpecResidueField_apply _ _
  let K := (aff S).residueField x
  have e (t : S) : g.hom t = 0 ↔ t ∈ ideal x := by rw [← congrArg ideal h]; rfl
  have le : ideal η ≤ ideal x := (PrimeSpectrum.le_iff_specializes _ _).mpr hx
  let := Fintype.ofFinite K
  let := Fintype.ofFinite F
  let j : K ≃+* F := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hF.symm)
  refine ⟨j.toRingHom.comp (Ideal.Quotient.lift _ g.hom (fun t ht => (e t).mpr (le ht))), fun t => ?_⟩
  exact (map_eq_zero j).trans (e t)

variable {X : Scheme.{0}} {a : ℝ}

private abbrev Conv (Z : Set X) (a : ℝ) :=
  Summable (fun x : {x : CP X // x.val ∈ Z} => (x.val.q : ℝ) ^ (-a))

private def Local (η : X) (a : ℝ) :=
  ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ Conv (U ∩ Set.Iic η) a

private lemma ft_more (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (h : FT A) :
    Algebra.FiniteType R A :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ R A

private lemma local_base (η : aff S) (ha : (height η).toNat < a)
    (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    [Algebra R (S ⧸ ideal η)] [FaithfulSMul R (S ⧸ ideal η)]
    {b : ℕ} (hR : Base R b) :
    Local η a := by
  let A := S ⧸ ideal η
  have := ft_more R A (inferInstanceAs (Algebra.FiniteType ℤ A))
  obtain ⟨d, i, hi, s, N, hs, h⟩ := point_count R A
  have le := bound η R hR i.toRingHom hi
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
  let U : TopologicalSpace.Opens (aff S) := PrimeSpectrum.basicOpen t
  refine ⟨U, U.2, (mt Ideal.Quotient.eq_zero_iff_mem.mpr hs), ?_⟩
  let I := {x : CP (aff S) // x.val ∈ U ∧ x.val ≤ η}
  let q (x : I) : sizes R := ⟨x.val.q, by
    obtain ⟨f, -⟩ := to_field η x.val x.property.2 ((aff S).residueField x.val) rfl
    exact ⟨_, _, inferInstance, f.comp (algebraMap R A), rfl⟩⟩
  apply weighted (d := d) (N := N) hR q _ a (lt_of_le_of_lt (by exact_mod_cast le) ha)
  intro r
  let D := {x // q x = r}
  obtain ⟨F, _, _, _, hr⟩ := r.property
  choose f hf using fun x : D =>
    to_field η x.1.1 x.1.property.2 F (hr.symm.trans (congrArg Subtype.val x.property.symm))
  let u (x : D) : {f : A →+* F // f (Ideal.Quotient.mk _ t) ≠ 0} :=
    ⟨f x, fun e => x.1.property.1 ((hf _ _).mp e)⟩
  have inj : Function.Injective u := by
    intro x y e
    have : f x = f y := congrArg Subtype.val e
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply PrimeSpectrum.ext
    exact SetLike.ext fun z => (hf x z).symm.trans (by rw [this, hf])
  rw [hr]
  have := hR.sub F
  obtain ⟨_, h⟩ := h F
  exact ⟨Finite.of_injective u inj, (Nat.card_le_card_of_injective _ inj).trans h⟩

private lemma exists_base (A : Type) [CommRing A] [IsDomain A] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : FT R)
      (_ : Algebra R A) (_ : FaithfulSMul R A) (b : ℕ), Base R b := by
  let p := ringChar A
  rcases CharP.char_is_prime_or_zero A p with h|h
  · have : Fact p.Prime := ⟨h⟩
    let := (ZMod.castHom (dvd_refl p) A).toAlgebra
    exact ⟨ZMod p, _, inferInstance, inferInstance, inferInstance, inferInstance, _, base_p p⟩
  · have : CharP A 0 := h ▸ (inferInstance : CharP A p)
    have := CharP.charP_to_charZero A
    exact ⟨ℤ, _, inferInstance, inferInstance, inferInstance, inferInstance, _, base_int⟩

private lemma aff_local (η : aff S) (ha : (height η).toNat < a) : Local η a := by
  obtain ⟨R, _, _, _, _, _, b, hR⟩ := exists_base (S ⧸ ideal η)
  exact local_base η ha R hR

/-! ## Global -/

variable [FiniteTypeZ X]

private lemma local_chart (η : X) (ha : (height η).toNat < a) :
    Local η a := by
  obtain ⟨A, _, i, _, _, y, rfl⟩ := affine η
  have e := le_antisymm (height_map i y)
    (height_le_height_apply_of_strictMono _ (Dimension.strictMono i) y)
  obtain ⟨U, ho, hy, h⟩ := aff_local y (e ▸ ha)
  refine ⟨i '' U, i.isOpenEmbedding.isOpenMap U ho, Set.mem_image_of_mem _ hy, ?_⟩
  let D := {x : CP X // x.val ∈ i '' U ∩ Set.Iic (i y)}
  have lift (x : D) :
      ∃ z : {z : CP (aff A) // z.val ∈ U ∩ Set.Iic y}, CP.map i z.val = x.val := by
    rcases x with ⟨x, ⟨t, ht, e⟩, hx⟩
    obtain ⟨z, rfl⟩ := (CP.range_open i x).mpr ⟨t, e⟩
    obtain rfl := i.isOpenEmbedding.injective e
    exact ⟨⟨z, ht, i.isOpenEmbedding.isInducing.specializes_iff.mp hx⟩, rfl⟩
  choose u hu using lift
  have inj : Function.Injective u := fun x y e => Subtype.ext (by rw [← hu, ← hu, e])
  refine (Summable.comp_injective h inj).congr fun x => ?_
  simp [← CP.q_open i, hu]

open TopologicalSpace

omit [FiniteTypeZ X] in
private lemma conv_iff (s : Set X) :
    Conv s a ↔ Summable ({x : CP X | x.val ∈ s}.indicator (fun x => (x.q : ℝ)^(-a))) :=
  summable_subtype_iff_indicator (f := fun x : CP X => (x.q : ℝ)^(-a)) (s := {x | x.val ∈ s})

omit [FiniteTypeZ X] in
private lemma join {s t u : Set X} (ht : Conv t a) (hu : Conv u a) (h : s ⊆ t ∪ u) :
    Conv s a := by
  rw [conv_iff] at *
  refine Summable.of_nonneg_of_le (fun _ => by simp only [Set.indicator]; split; positivity; exact le_rfl)
    ?_ (ht.add hu)
  intro x
  simp only [Set.indicator, _root_.Set.mem_ofPred]
  have : x.val ∈ s → x.val ∈ t ∨ x.val ∈ u := fun h' => h h'
  split_ifs <;> simp <;> first | positivity | tauto

private lemma global (s : Closeds X) (ha : ∀ x ∈ s, (height x).toNat < a) :
    Conv (X := X) s a := by
  have := FiniteTypeZ.noetherian X
  induction s using (wellFounded_lt (α := Closeds X)).induction with
  | h s ih =>
    have recu (t : Closeds X) (ht : ¬ s ≤ t) : Conv (X := X) (s ⊓ t : Closeds X) a :=
      ih _ (inf_lt_left.mpr ht) (fun _ hx => ha _ hx.1)
    rcases eq_or_ne s ⊥ with rfl | ne
    · simp [conv_iff]
    by_cases h : IsPreirreducible (s : Set X)
    · have g : IsIrreducible (s : Set X) := ⟨Closeds.coe_nonempty.mpr ne, h⟩
      have he := g.isGenericPoint_genericPoint s.isClosed
      obtain ⟨U, ho, hg, hU⟩ := local_chart _ (ha _ he.mem)
      apply join hU (recu ⟨_, ho.isClosed_compl⟩ (fun e => e he.mem hg))
      intro x hx
      by_cases hy : x ∈ U
      · exact .inl ⟨hy, he.specializes hx⟩
      · exact .inr ⟨hx, hy⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at h
      push Not at h
      obtain ⟨t, u, ht, hu, h, h₁, h₂⟩ := h
      refine join (recu ⟨t, ht⟩ h₁) (recu ⟨u, hu⟩ h₂) (fun _ hx => ?_)
      exact (h hx).imp (And.intro hx) (And.intro hx)

/-- Absolute convergence threshold for a family of closed points. -/
public structure Growth {I : Type} (x : I → CP X) (d : ℝ) : Prop where
  nonneg : I → 0 ≤ d
  sum : ∀ a : ℝ, d < a → Summable (fun i => ((x i).q : ℝ) ^ (-a))

public lemma all : Growth (id : CP X → CP X) (dim X) where
  nonneg _ := by positivity
  sum s hs := by
    have h := global (X := X) ⊤ (a := s) (fun x _ => lt_of_le_of_lt
      (by exact_mod_cast _root_.ENat.toNat_le_of_le_natCast (height_le x)) hs)
    simpa [conv_iff] using h

public lemma complement [IrreducibleSpace X] {B : Scheme.{0}} [FiniteTypeZ B] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j] :
    Growth (Subtype.val : ↑(Set.range (CP.map j))ᶜ → CP X) ((dim X : ℝ) - 1) := by
  have low (x : X) (hx : x ∉ Set.range j) : (height x).toNat ≤ (dim X : ℝ) - 1 := by
    have lt : x < genericPoint X := Dimension.lt (genericPoint_specializes x) (by
      rintro rfl
      exact hx ((genericPoint_specializes _).mem_open j.isOpenEmbedding.isOpen_range
        (Set.mem_range_self (f := j) Classical.ofNonempty)))
    have h := (height_add_one_le lt).trans (height_le _)
    rw [← height_nat x] at h
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  have e : (Set.range (CP.map j))ᶜ = {x : CP X | x.val ∉ Set.range j} :=
    Set.ext fun _ => not_congr (CP.range_open _ _)
  rw [e]
  constructor
  · rintro ⟨x, hx⟩
    exact (Nat.cast_nonneg _).trans (low x hx)
  · intro s hs
    exact global (X := X) ⟨_, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
      (fun x hx => (low x hx).trans_lt hs)

public lemma finite_le (N : ℕ) : Finite {x : CP X // x.q ≤ N} := by
  let a : ℝ := (dim X : ℝ) + 1
  have h : {x : CP X | ¬ (x.q : ℝ) ^ (-a) < ((N : ℝ)+1) ^ (-a)}.Finite :=
    (all.sum a (lt_add_one _)).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity))
  apply Set.finite_coe_iff.mpr
  refine h.subset (fun x hx => not_lt.mpr (Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast x.pos) ?_ (neg_nonpos.mpr (by unfold a; positivity))))
  exact le_trans (Nat.cast_le.mpr hx) (le_add_of_nonneg_right zero_le_one)

end BSDSpec.Moon.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
