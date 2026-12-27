module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Models.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.ColourLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LiftPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft

/-!
# Comparison and Artin twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open Abelian Trace

namespace Spreads

variable {k : Type} [Field k] {X Y : Scheme.{0}} {η : Spec (.of k) ⟶ X}
  {θ : Spec (.of k) ⟶ Y} {V W τ : Rho (Galois k)}
  {ℓ p : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[p] ℂ]
  {Λ : Factors X} {Λ' : Factors Y}

private lemma dense {Z : Scheme.{0}} {ζ : Spec (.of k) ⟶ Z}
    (h : Model η) (i : Z ⟶ X) (e : ζ ≫ i = η) : DenseRange i := by
  subst η
  exact DenseRange.of_comp (g := ζ) h.dominant.denseRange

lemma matching (h : Model η) (h' : Model θ) (r : Realizes η ℓ V Λ)
    (s : Realizes θ p W Λ') (iso : V.Iso W) : Match Λ Λ' := by
  obtain ⟨-, U, du, hu⟩ := r.iso iso
  obtain ⟨-, U', du', hu'⟩ := s
  have : Nonempty X := ⟨η default⟩
  have : Nonempty Y := ⟨θ default⟩
  have : Nonempty U := du.nonempty.to_subtype
  have : Nonempty U' := du'.nonempty.to_subtype
  obtain ⟨_, e, m⟩ := h.exists_open U.ι
  obtain ⟨_, e', m'⟩ := h'.exists_open U'.ι
  obtain ⟨Z, ζ, ⟨mz, i, _, ei⟩, -, j, _, ej⟩ := Models.common m m'
  have c₁ : ζ ≫ i ≫ U.ι = η := by rw [← Category.assoc, ei, e]
  have c₂ : ζ ≫ j ≫ U'.ι = θ := by rw [← Category.assoc, ej, e']
  refine ⟨Z, _, _, inferInstance, inferInstance, dense h _ c₁, dense h' _ c₂, ?_⟩
  intro z x y hx hy
  have := h.ft
  have := h'.ft
  have := mz.ft
  have hx' : z.map (i ≫ U.ι) = x := Subtype.ext hx
  have hy' : z.map (j ≫ U'.ι) = y := Subtype.ext hy
  subst x y
  rw [← (hu _ (i z).property).2, ← (hu' _ (j z).property).2,
    ← fiber_open _ c₁, ← fiber_open _ c₂]

lemma twisted_eq (x : CP X) :
    twisted η τ Λ x = (Λ x).bind fun z => (fiber η τ x).map (z * ·) := by
  unfold twisted Multiset.product
  simp only [Multiset.map_bind, Multiset.map_map]
  rfl

lemma twisted_local {x : CP X} (u : Unram η V x) (e : fiber η V x = Λ x)
    (v : Unram η τ x) :
    Unram η (V.tprod τ) x ∧ fiber η (V.tprod τ) x = twisted η τ Λ x := by
  rw [twisted_eq, ← e]
  exact ⟨u.tprod v, Rho.roots_tprod ..⟩

lemma twisted_realizes (a : τ.Artin) (u : ∀ x : CP X, Unram η τ x)
    (r : Realizes η ℓ V Λ) :
    Realizes η ℓ (V.tprod τ) (twisted η τ Λ) := by
  have := BSD.Moon.compact_galois k (AlgebraicClosure k)
  obtain ⟨w, U, d, h⟩ := r
  exact ⟨(w.mul (a.soft ℓ).char).congr fun _ => (V.char_tprod τ _).symm,
    U, d, fun x hx => twisted_local (h x hx).1 (h x hx).2 (u _)⟩

lemma good {E : IntermediateField ℚ ℂ} [fd : FiniteDimensional ℚ E] {w : ℕ}
    (pw : ∀ x, PureAt E x.q w (Λ x)) (n : ℕ) (b : ∀ x, (Λ x).card ≤ n) :
    Good Λ w :=
  ⟨⟨⟨n, b⟩, fun x z hz => ((pw x).abs z hz).le⟩, E, fd, pw⟩

lemma twisted_good (h : Model η) (a : τ.Artin) {w : ℕ} (g : Good Λ w) :
    Good (twisted η τ Λ) w := by
  have := BSD.Moon.compact_galois k (AlgebraicClosure k)
  have := a.finite_quotient
  have := h.ft
  obtain ⟨⟨⟨n, b⟩, -⟩, E, _, pw⟩ := g
  let F := IntermediateField.adjoin ℚ (Set.range τ.char)
  have : FiniteDimensional ℚ F := τ.finite_charField
  refine good (E := E ⊔ F) (fun x => ?_) (n * τ.dim) (fun x => ?_)
  · have p0 : PureAt F x.q 0 (fiber η τ x) :=
      τ.pureAt (fun σ => IntermediateField.subset_adjoin ℚ (Set.range τ.char) ⟨σ, rfl⟩) _ _
    rw [twisted_eq]
    exact ((pw x).mono le_sup_left).tprod (p0.mono le_sup_right) x.pos
  · unfold twisted
    rw [Multiset.card_map]
    change ((Λ x) ×ˢ fiber η τ x).card ≤ _
    rw [Multiset.card_product, fiber, Rho.card_roots]
    exact Nat.mul_le_mul_right _ (b x)

/-!
An Artin representation is unramified after shrinking.

Working on an affine chart, exclude possible ramification by compactness.
For each bad σ (outside kernel) choose an element of the absolute integral
closure moved by σ; then σ isn't in inertia when the difference stays nonzero.
This works on a neighborhood, and the bad set is compact.
-/

section

open BSD.Moon

variable {R : Type} [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]

omit [IsDomain R] in
private lemma moved {σ : Galois k} (ne : σ ≠ 1) :
    ∃ z : Plus R k, Plus.act R σ z ≠ z := by
  by_contra! h
  have := Plus.fraction R k
  have e : σ.toAlgHom.toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Plus R k))
    exact RingHom.ext fun z => congrArg Subtype.val (h z)
  have := DFunLike.congr_fun e
  exact ne (AlgEquiv.ext this)

omit [IsDomain R] in
private lemma diff {σ : Galois k} {x : PrimeSpectrum R}
    (l : Lift (spm (algebraMap R k)) x 1 σ) (z : Plus R k) :
    (Ideal.span {Plus.act R σ z - z}).under R ≤ x.asIdeal := by
  let K := x.asIdeal.ResidueField
  have ex : spm (algebraMap R K) (IsLocalRing.closedPoint K) = x := by
    rw [show IsLocalRing.closedPoint K = (⊥ : PrimeSpectrum K) from Subsingleton.elim ..]
    apply PrimeSpectrum.ext
    ext
    exact Ideal.algebraMap_residueField_eq_zero
  rw [← ex] at l
  obtain ⟨u, e, h⟩ := (lift_iff_plus_ac ..).mp l
  have le : Ideal.span {Plus.act R σ z - z} ≤ RingHom.ker u := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa using h z
  intro a ha
  apply Ideal.algebraMap_residueField_eq_zero.mp
  apply (map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
  rw [← RingHom.comp_apply, ← e]
  exact le ha

private lemma exclude {σ : Galois k} (ne : σ ≠ 1) :
    (σ, ⊥) ∈ interior {p : Galois k × PrimeSpectrum R |
      ¬ Lift (spm (algebraMap R k)) p.2 1 p.1} := by
  obtain ⟨z, hz⟩ := moved (R := R) ne
  let J := (Ideal.span {Plus.act R σ z - z}).under R
  have hJ : J ≠ ⊥ :=
    Ideal.under_ne_bot _ (by simpa [sub_eq_zero] using hz)
  have op := (Plus.lc_act z {Plus.act R σ z}).prod
    (PrimeSpectrum.isClosed_zeroLocus (J : Set R)).isOpen_compl
  refine interior_maximal ?_ op ⟨rfl, fun h => hJ (le_bot_iff.mp ?_)⟩
  · rintro ⟨τ, x⟩ ⟨e, hx⟩ l
    apply hx
    rw [PrimeSpectrum.mem_zeroLocus]
    have w := diff l z
    rw [show Plus.act R τ z = Plus.act R σ z from e] at w
    exact w
  · exact (PrimeSpectrum.mem_zeroLocus ..).mp h

lemma unram_dense (a : τ.Artin) :
    ∃ U : (Spec (.of R)).Opens, Nonempty U ∧ ∀ x ∈ U, Unram (spm (algebraMap R k)) τ x := by
  have := compact_galois k (AlgebraicClosure k)
  have c : IsCompact (τ.ρ.ker : Set (Galois k))ᶜ := a.isClosed_compl.isCompact
  obtain ⟨_, T, _, o, s, t, sub⟩ := generalized_tube_lemma c
    (isCompact_singleton (x := (⊥ : PrimeSpectrum R))) isOpen_interior (by
      rintro ⟨σ, x⟩ ⟨h, rfl : x = _⟩
      exact exclude fun e => h (e.symm ▸ τ.ρ.ker.one_mem))
  refine ⟨⟨T, o⟩, ⟨⟨_, t rfl⟩⟩, fun x hx σ l => ?_⟩
  by_contra h
  exact interior_subset (sub (a := (σ, x)) ⟨s h, hx⟩) l

end

lemma artin_open (h : Model η) (a : τ.Artin) :
    ∃ (U : Scheme.{0}) (ζ : Spec (.of k) ⟶ U), Submodel ζ η ∧ ∀ x : U, Unram ζ τ x := by
  obtain ⟨R, _, _, i, _, -, e, _, _, _, _⟩ := h.exists_chart (η default)
  obtain ⟨U, _, g⟩ := unram_dense (R := R) a
  obtain ⟨ζ, c, m⟩ := (h.of_open i e).exists_open U.ι
  exact ⟨_, ζ, ⟨m, U.ι ≫ i, inferInstance, by rw [← Category.assoc, c, e]⟩,
    fun x => (unram_open _ c).mpr (g _ x.property)⟩

end Spreads

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
