module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import Mathlib.RingTheory.Spectrum.Prime.LTSeries
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Dimension of schemes of finite type over ℤ

We use Order.height of a point x, the supremal length of chains of
strict specializations _from_ x (starting at x, running towards closed
points; not height in the sense of prime ideals!).

For f : X → Y between schemes of finite type over ℤ, show that
height(fx) ≤ height(x). Given a chain y₀ = fx, y₁, y₂, ..., we want to
lift the first step. By Chevalley we can do so after moving y₁ to be in
a suitable open neighborhood of y₀. The key is to be able to move the
middle point in a chain y₀, y₁, y₂ into any such neighborhood. That's
a consequence of the principal ideal theorem.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Order
open BSD.Common

namespace BSDSpec.Moon.Geo

section

open Ideal PrimeSpectrum

variable {R : Type} [CommRing R] [IsNoetherianRing R]
  {a b c : PrimeSpectrum R}

/-- The prime c is covered by primes in (a, c) adjacent to a. -/
private lemma exists_adjacent (h₁ : a < b) (h₂ : b < c) (t : R)
    (ht : t ∈ c.asIdeal) (hne : t ∉ a.asIdeal) :
    ∃ q : PrimeSpectrum R, a < q ∧ q < c ∧ t ∈ q.asIdeal ∧ (∀ p, a < p → ¬ p < q) := by
  obtain ⟨u, hu, hau, huc⟩ := exist_mem_one_of_mem_two h₁ h₂ ht
  let I := a.asIdeal ⊔ span {t}
  have crit (J) : I ≤ J ↔ a.asIdeal ≤ J ∧ t ∈ J := by
    rw [show I = _ from rfl, sup_le_iff, span_singleton_le_iff_mem]
  obtain ⟨Q, hQ, hQu⟩ := exists_minimalPrimes_le ((crit u.asIdeal).mpr ⟨hau.le, hu⟩)
  obtain ⟨ha, hq⟩ := (crit Q).mp hQ.1.2
  let q : PrimeSpectrum R := ⟨Q, hQ.1.1⟩
  refine ⟨q, lt_of_le_not_ge ha (fun e => hne (e hq)), lt_of_le_of_lt hQu huc, hq,
    fun p hp hpq => ?_⟩
  obtain ⟨v, hv, hav, hvq⟩ := exist_mem_one_of_mem_two hp hpq hq
  exact hvq.not_ge (hQ.2 ⟨inferInstance, (crit _).mpr ⟨hav.le, hv⟩⟩ hvq.le)

private lemma replace_prime (h₁ : a < b) (h₂ : b < c) (s : R) (hs : s ∉ a.asIdeal) :
    ∃ q : PrimeSpectrum R, a < q ∧ q < c ∧ s ∉ q.asIdeal := by
  by_contra! bad
  let I := a.asIdeal ⊔ span {s}
  let S := insert a.asIdeal {q ∈ I.minimalPrimes | q < c.asIdeal}
  have hf : S.Finite := ((finite_minimalPrimes_of_isNoetherianRing R I).sep _).insert _
  have hp (J) (h : J ∈ S) : J.IsPrime ∧ J < c.asIdeal := by
    rcases h with e | h
    · subst J; exact ⟨inferInstance, h₁.trans h₂⟩
    · exact ⟨h.1.1.1, h.2⟩
  suffices (c.asIdeal : Set R) ⊆ ⋃ J ∈ S, (J : Set R) by
    obtain ⟨J, hJ, h⟩ := (subset_union_prime_finite (f := id) hf ⊥ ⊥
      (fun J hJ _ _ => (hp J hJ).1)).mp this
    exact (hp J hJ).2.not_ge h
  intro t ht
  apply Set.mem_iUnion₂.mpr
  by_cases ha : t ∈ a.asIdeal
  · exact ⟨_, .inl rfl, ha⟩
  obtain ⟨q, haq, hqc, hq, hmin⟩ := exists_adjacent h₁ h₂ t ht ha
  refine ⟨q.asIdeal, .inr ⟨⟨⟨inferInstance, sup_le haq.le
    ((span_singleton_le_iff_mem _).mpr (bad q haq hqc))⟩, ?_⟩, hqc⟩, hq⟩
  rintro J ⟨pr, h⟩ hj
  obtain ⟨h, hsj⟩ := sup_le_iff.mp h
  by_contra hj'
  apply hmin ⟨J, pr⟩ _ (lt_of_le_not_ge hj hj')
  exact lt_of_le_not_ge h (fun e => hs (e ((span_singleton_le_iff_mem _).mp hsj)))

end

variable {X Y : Scheme.{0}}

public lemma affine [FiniteTypeZ X] (x : X) :
    ∃ (R : Type) (_ : CommRing R) (i : Spec (.of R) ⟶ X),
      Algebra.FiniteType ℤ R ∧ IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  exact ⟨_, _, hU.fromSpec, (FiniteTypeZ.spec_iff _).mp (FiniteTypeZ.of_open hU.fromSpec),
    inferInstance, hU.range_fromSpec.symm ▸ hx⟩

private lemma replace [FiniteTypeZ X] {a b c : X} (h₁ : b < a) (h₂ : c < b)
    {U : Set X} (ho : IsOpen U) (ha : a ∈ U) :
    ∃ q ∈ U, q < a ∧ c < q := by
  obtain ⟨R, _, i, _, _, hc⟩ := affine c
  obtain ⟨b, rfl⟩ := (show b ⤳ c from h₂.le).mem_open i.isOpenEmbedding.isOpen_range hc
  obtain ⟨a, rfl⟩ := (show a ⤳ i b from h₁.le).mem_open i.isOpenEmbedding.isOpen_range
      (Set.mem_range_self b)
  obtain ⟨c, rfl⟩ := hc
  have order (x y : PrimeSpectrum R) : x ≤ y ↔ i y ≤ i x :=
    (PrimeSpectrum.le_iff_specializes _ _).trans
      i.isOpenEmbedding.isInducing.specializes_iff.symm
  have lt (x y : PrimeSpectrum R) : x < y ↔ i y < i x := by simp [lt_iff_le_not_ge, order]
  obtain ⟨-, ⟨s, rfl⟩, hs, h⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open
      (show a ∈ i ⁻¹' U from ha) (ho.preimage i.continuous)
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨q, hq, hqc, hqs⟩ := replace_prime ((lt _ _).mpr h₁) ((lt _ _).mpr h₂) s hs
  exact ⟨i q, h hqs, (lt _ _).mp hq, (lt _ _).mp hqc⟩

open Topology TopologicalSpace

private lemma const {s : Set X} (hs : IsConstructible s) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ≤ x → (y ∈ s ↔ x ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U h _ =>
    by_cases hx : x ∈ U
    · exact ⟨U, h, hx, fun _ hy _ => iff_of_true hy hx⟩
    · exact ⟨_, isOpen_univ, trivial, fun y _ le =>
        ⟨(show x ⤳ y from le).mem_open h, (hx · |>.elim)⟩⟩
  | union _ _ _ _ a b =>
    obtain ⟨U, h, hx, hu⟩ := a
    obtain ⟨V, i, ix, hv⟩ := b
    exact ⟨_, h.inter i, ⟨hx, ix⟩, fun y hy le => or_congr (hu y hy.1 le) (hv y hy.2 le)⟩
  | compl _ _ a =>
    obtain ⟨U, h, hx, hu⟩ := a
    exact ⟨_, h, hx, fun y hy le => not_congr (hu y hy le)⟩

private lemma high_step (x : X) (n : ℕ) :
    (↑(n+1 : ℕ) ≤ height x) ↔ ∃ y, y < x ∧ ↑n ≤ height y := by
  rw [Nat.cast_add_one, ENat.add_one_le_iff (by simp), ← not_le, height_le_coe_iff]
  push Not
  rfl

variable [FiniteTypeZ X] [FiniteTypeZ Y]

public lemma height_map (f : X ⟶ Y) (x : X) : height (f x) ≤ height x := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [high_step, high_step]
    rintro ⟨b, hb, t⟩
    cases n with
    | zero =>
      by_contra! h
      have hx : IsClosed ({x} : Set X) := by
        refine isClosed_of_closure_subset (fun y hy => ?_)
        by_contra ne
        simpa using h y (Dimension.lt (specializes_iff_mem_closure.mpr hy) ne)
      have hy : IsClosed ({f x} : Set Y) := (CP.map f ⟨x, hx⟩).property
      exact hb.ne ((show f x ⤳ b from hb.le).mem_closed hy rfl)
    | succ m =>
      obtain ⟨c, hc, tc⟩ := (high_step ..).mp t
      have := FiniteTypeZ.noetherian X
      have := FiniteTypeZ.noetherian Y
      have := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr (FiniteTypeZ.loft f)
      have d : IsConstructible (closure ({x} : Set X)) :=
        ((NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl).of_compl
      obtain ⟨U, hU, hu, im⟩ := const (f.isConstructible_image d) (f x)
      obtain ⟨q, hq, hqf, hcq⟩ := replace hb hc hU hu
      obtain ⟨y, hy, rfl⟩ := (im q hq hqf.le).mpr (Set.mem_image_of_mem _ (subset_closure rfl))
      exact ⟨y, Dimension.lt (specializes_iff_mem_closure.mpr hy) (by rintro rfl; exact lt_irrefl _ hqf),
        ih _ ((high_step ..).mpr ⟨c, hcq, tc⟩)⟩

/-! ## Finite dimension -/

public lemma ring_dim_int : ringKrullDim ℤ = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one _ Int.not_isField

public lemma dim_spec_integer (R : Type) [CommRing R]
    [Module.Finite ℤ R] [FaithfulSMul ℤ R] : dim (Spec (.of R)) = 1 := by
  rw [dim, Dimension.spec, Dimension.ring_eq_finite (algebraMap ℤ R)
    (RingHom.finite_algebraMap.mpr inferInstance) (FaithfulSMul.algebraMap_injective _ _),
    ring_dim_int]
  rfl

private lemma finite_dim (X : Scheme.{0}) [FiniteTypeZ X] :
    ∃ n : ℕ, topologicalKrullDim X ≤ n := by
  have := FiniteTypeZ.noetherian X
  have loc (x : X) : ∃ (U : Set X) (n : ℕ), U ∈ 𝓝 x ∧ ∀ y ∈ U, height y ≤ n := by
    obtain ⟨R, _, i, fR, _, hx⟩ := affine x
    obtain ⟨n, g, hs⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp fR
    refine ⟨_, 1+n, i.isOpenEmbedding.isOpen_range.mem_nhds hx, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine (height_map i y).trans (WithBot.coe_le_coe.mp ((height_le_krullDim y).trans ?_))
    rw [← Dimension.points, Dimension.spec]
    apply (ringKrullDim_le_of_surjective g.toRingHom hs).trans
    simp [ring_dim_int]
  choose U n hx h using loc
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hx
  use s.sup n
  rw [Dimension.points, krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (show y ∈ ⋃ x ∈ s, U x by rw [hs]; trivial)
  have : height y ≤ s.sup n := (h x _ hy).trans (by exact_mod_cast Finset.le_sup hx)
  exact_mod_cast this

public lemma dim_eq (X : Scheme.{0}) [FiniteTypeZ X] [Nonempty X] :
    topologicalKrullDim X = dim X := by
  obtain ⟨n, hn⟩ := finite_dim X
  have e : topologicalKrullDim X ≠ ⊥ := by
    rw [Dimension.points]
    exact (lt_of_lt_of_le (by simp) krullDim_nonneg).ne'
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp e
  have : a ≤ n := by rw [← ha] at hn; exact_mod_cast hn
  rw [dim, ← ha, WithBot.unbotD_coe, ← WithBot.coe_natCast,
    _root_.ENat.natCast_toNat ((this.trans_lt (by simp)).ne)]

public lemma height_le (x : X) : height x ≤ dim X := by
  have : Nonempty X := ⟨x⟩
  have h := height_le_krullDim x
  rw [← Dimension.points, dim_eq] at h
  exact_mod_cast h

public lemma height_nat (x : X) :
    ((height x).toNat : ℕ∞) = height x :=
  _root_.ENat.natCast_toNat ((height_le x).trans_lt (by simp)).ne

public lemma height_dense [IrreducibleSpace X] (x : X) (hx : ∀ y : X, y ≤ x) :
    height x = dim X := by
  refine le_antisymm (height_le x) ?_
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_natCast, ← dim_eq, Dimension.points, krullDim_eq_iSup_height]
  exact iSup_le fun y => WithBot.coe_le_coe.mpr (height_mono (hx y))

public lemma dim_flat_qf [Nonempty X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [Flat f] [LocallyQuasiFinite f] :
    dim X = dim Y := by
  apply le_antisymm
  · have h := Dimension.le_lqf f
    rw [dim_eq, dim_eq] at h
    exact_mod_cast h
  · obtain ⟨x, -, hx⟩ := Flat.generalizingMap f (genericPoint_specializes (f Classical.ofNonempty))
    have : (dim Y : ℕ∞) ≤ dim X := by
      rw [← height_dense (genericPoint Y) (fun y => genericPoint_specializes y), ← hx]
      exact (height_map f x).trans (height_le x)
    exact_mod_cast this

end BSDSpec.Moon.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
