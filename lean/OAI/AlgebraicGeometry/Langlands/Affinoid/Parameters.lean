module

public import Mathlib.RingTheory.Regular.Flat
import OAI.AlgebraicGeometry.Langlands.CurveCriteria
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# A regularity package

We use a regularity property `Parameters`: every maximal ideal has a list
of generators of the given length forming a weakly regular sequence on the
whole ring. Convenient for analytic localizations (polydisks and boxes),
and for invoking a version of miracle flatness.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open RingTheory.Sequence IsLocalRing

@[expose] def Parameters (R : Type*) [CommRing R] (d : ℕ) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → ∃ l : List R, l.length = d ∧ Ideal.ofList l = m ∧
    IsWeaklyRegular R l

namespace Parameters

variable {R : Type*} [CommRing R] {d : ℕ}


private lemma lift_domain [IsLocalRing R] [IsNoetherianRing R] (x : R)
    (hx : IsSMulRegular R x) (hp : (Ideal.span {x}).IsPrime) :
    IsDomain R := by
  have van (a : R) (ha : ∀ b, b * a = 0 → b ∈ Ideal.span {x}) :
      ∀ b, b * a = 0 → b = 0 := by
    let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R a)
    have h : I = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian _)
        ?_ (show Ideal.span {x} ≤ _ from by
          rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
          exact le_maximalIdeal hp.ne_top)
      intro b hb
      change b * a = 0 at hb
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp (ha b hb)
      rw [mul_assoc] at hb
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hx.right_eq_zero_of_smul hb)
    exact fun b hb => show b ∈ (⊥ : Ideal R) from h ▸ show b ∈ I from hb
  have van' (a : R) (ha : a ∉ Ideal.span {x}) := van a fun b h =>
    (hp.mem_or_mem (h.symm ▸ (Ideal.span {x}).zero_mem)).resolve_right ha
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {a b} h => ?_⟩
  exact or_iff_not_imp_right.mpr fun hb =>
    van b (fun c hc => by_contra fun hn => hb (van' c hn b ((mul_comm b c).trans hc))) a h


private lemma local_domain [IsLocalRing R] [IsNoetherianRing R] (l : List R) (hl : l.length = d)
    (hp : (Ideal.ofList l).IsPrime) (hr : IsWeaklyRegular R l) : IsDomain R := by
  induction d generalizing R with
  | zero =>
    simp only [List.length_eq_zero_iff] at hl
    have : (⊥ : Ideal R).IsPrime := by simpa [hl] using hp
    exact @NoZeroDivisors.to_isDomain _ _ _ ⟨fun h => this.mem_or_mem h⟩
  | succ d ih =>
    obtain _|⟨x,l⟩ := l
    · simp at hl
    obtain ⟨hx,hr⟩ := (isWeaklyRegular_cons_iff ..).mp hr
    refine lift_domain x hx ((Ideal.Quotient.isDomain_iff_prime _).mp ?_)
    rw [Ideal.ofList_cons] at hp
    let I := Ideal.span {x}
    let A := R ⧸ I
    let f := Ideal.Quotient.mk I
    have h : I ≠ ⊤ := ne_top_of_le_ne_top hp.ne_top le_sup_left
    have : Nontrivial A := (Ideal.Quotient.nontrivial_iff.mpr h)
    have : IsLocalRing A := of_surjective' f Ideal.Quotient.mk_surjective
    have : IsNoetherianRing A := isNoetherianRing_of_surjective R A f Ideal.Quotient.mk_surjective
    refine ih (l.map f) (by simpa using hl) ?_ ?_
    · have he := Ideal.map_isPrime_of_surjective (f := f) Ideal.Quotient.mk_surjective
          (I := I ⊔ Ideal.ofList l) (by simp [f])
      simpa [f, Ideal.map_sup,Ideal.map_ofList] using he
    · rw [show f = algebraMap R A from rfl, isWeaklyRegular_map_algebraMap_iff]
      exact (((QuotSMulTop.equivQuotTensor x R).trans (TensorProduct.rid ..)).isWeaklyRegular_congr _).mp hr

variable [IsNoetherianRing R]

lemma atPrime (h : Parameters R d) (m : Ideal R) [hm : m.IsMaximal] :
    IsDomain (Localization.AtPrime m) := by
  obtain ⟨l,hl,he,hr⟩ := h m hm
  refine local_domain _ rfl ?_ (hr.of_isLocalization _ m.primeCompl)
  rw [← Ideal.map_ofList, he, Localization.AtPrime.map_eq_maximalIdeal]
  infer_instance

lemma reduced (h : Parameters R d) : IsReduced R := by
  constructor
  intro x hx
  refine eq_zero_of_localization x ?_
  intro m hm
  have := h.atPrime m
  exact (hx.map (algebraMap R (Localization.AtPrime m))).eq_zero

lemma domain [Nontrivial R] (h : Parameters R d) (hi : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsDomain R := domain_of_local hi (fun m _ => h.atPrime m)

end OAI.AlgebraicGeometry.Langlands.Affinoid.Parameters
