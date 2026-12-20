module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pi
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Center
import OAI.NumberTheory.HeckeWeil.T.Norm.Mass

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
open OAI.NumberTheory.HeckeWeil.T
open Finset
open scoped Classical

section

variable {K : Type} [Field K] {C : Tariff K} {Z Ω : Type}

@[expose] public def Moves (C : Tariff K) (t : Z → ℝ) (cost : ℝ)
    (T T' : Ω → Z → K) : Prop :=
  ∃ M : Matrix Z Z K, (∀ z z', C.scalar (M z z') ≤ ↑(cost - t z + t z' : ℝ)) ∧
    ∀ ω z, ∑ᶠ z', M z z' * T ω z' = T' ω z

public lemma Moves.mono {t : Z → ℝ} {T T' : Ω → Z → K} {u v : ℝ}
    (h : Moves C t u T T') (huv : u ≤ v) : Moves C t v T T' := by
  obtain ⟨M, hc, ha⟩ := h
  refine ⟨M, fun z z' => (hc z z').trans (WithBot.coe_le_coe.mpr ?_), ha⟩
  exact add_le_add_left (sub_le_sub_right huv _) _

public lemma Moves.mix {A : Type} [Finite Z] [Fintype Ω]
    {t : Z → ℝ} {T T' : Ω → Z → K} {u : ℝ}
    (h : Moves C t u T T') (f : A → Ω → K) :
    Moves C t u (fun a z => ∑ ω, f a ω * T ω z)
      (fun a z => ∑ ω, f a ω * T' ω z) := by
  let := Fintype.ofFinite Z
  obtain ⟨M, hc, ha⟩ := h
  refine ⟨M, hc, fun a z => ?_⟩
  simp_rw [finsum_eq_sum_of_fintype] at ha ⊢
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← ha, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma cost_sum {A : Type} (na : ¬ C.arch) (s : Finset A)
    {f : A → K} {v : WithBot ℝ} (h : ∀ a, C.scalar (f a) ≤ v) :
    C.scalar (∑ a ∈ s, f a) ≤ v := by
  simp_rw [Tariff.scalar, C.charge_le (C.abv.nonneg _)] at h ⊢
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, map_zero]; exact C.uncharge_nonneg _
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (C.ultra na _ _).trans (max_le (h a) ih)

/-- Single local test, optionally inactive. -/
lemma localTest {R : Type} [Finite R] (y : Gen K R) {b : ℝ}
    (h : Gen.Close C y (Gen.wire K R 0) b) (r r' : R) (p : Prop) [Decidable p] :
    ∃ M : Matrix y.X y.X K,
      (∀ z z', C.scalar (M z z') ≤ ↑((if p then 2*b else 0) - y.s z + y.s z')) ∧
      ∀ k z, ∑ᶠ z', M z z' * y.T k z' =
        (if p then (if k = r then y.T r' z else 0) else y.T k z) := by
  let := Fintype.ofFinite y.X
  simp_rw [finsum_eq_sum_of_fintype]
  by_cases hp : p
  · simp_rw [ite_eq_left hp]
    obtain ⟨E, hc, he⟩ := h.fwd.extract
    simp_rw [finsum_eq_sum_of_fintype] at he
    refine ⟨Matrix.of (fun z z' => y.T r' z * E r z'), fun z z' => ?_, fun k z => ?_⟩
    · rw [Matrix.of_apply, C.scalar_mul]
      refine (add_le_add (h.rev.cost_of_wire _ _) (hc ..)).trans ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    · simp_rw [Matrix.of_apply, mul_assoc, ← mul_sum, he]
      split <;> simp
  · simp_rw [ite_eq_right hp]
    refine ⟨1, fun z z' => ?_, fun k z => ?_⟩
    · rw [Matrix.one_apply]
      split
      · subst z'; simp
      · simp
    · simp [Matrix.one_apply]

variable {ι : Type} [Fintype ι] {R : ι → Type} [∀ i, Finite (R i)]
  {y : ∀ i, Gen K (R i)} {b : ι → ℝ} {k k' : Ω → ∀ i, R i} {B : Finset ι}

public structure Update (B : Finset ι) (k k' : Ω → ∀ i, R i) : Prop where
  out : ∀ ω i, i ∉ B → k ω i = k' ω i
  inside : ∀ ω ω', (∀ i ∈ B, k ω i = k ω' i) → ∀ i ∈ B, k' ω i = k' ω' i

/-- Product local test, indexed by one reference setting w. -/
lemma test
    (close : ∀ i, Gen.Close C (y i) (Gen.wire K _ 0) (b i))
    (up : Update B k k') (w : Ω) :
    ∃ M : Matrix (∀ i, (y i).X) (∀ i, (y i).X) K,
      (∀ z z', C.scalar (M z z') ≤
        ↑(2 * (∑ i ∈ B, b i) - (∑ i, (y i).s (z i)) + ∑ i, (y i).s (z' i))) ∧
      ∀ ω z, ∑ᶠ z', M z z' * ∏ i, (y i).T (k ω i) (z' i) =
        if (∀ i ∈ B, k ω i = k w i) then ∏ i, (y i).T (k' ω i) (z i) else 0 := by
  let : ∀ i, Fintype (y i).X := fun _ => Fintype.ofFinite _
  choose M hc he using fun i => localTest (y i) (close i) (k w i) (k' w i) (i ∈ B)
  refine ⟨Matrix.of (fun z z' => ∏ i, M i (z i) (z' i)), fun z z' => ?_, fun ω z => ?_⟩
  · rw [Matrix.of_apply, C.scalar_prod]
    refine (sum_le_sum fun i _ => hc i (z i) (z' i)).trans (le_of_eq ?_)
    rw [← WithBot.coe_sum, sum_add_distrib, sum_sub_distrib, ← sum_filter, ← mul_sum,
      filter_mem_eq_inter, univ_inter]
  · simp_rw [finsum_eq_sum_of_fintype] at he ⊢
    simp_rw [Matrix.of_apply, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => M i (z i) a * (y i).T (k ω i) a)]
    simp_rw [he]
    split
    next h =>
      refine prod_congr rfl fun i _ => ?_
      split
      next hi => rw [ite_eq_left (h i hi), up.inside ω w h i hi]
      next hi => rw [up.out ω i hi]
    next h =>
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      apply prod_eq_zero (mem_univ i)
      rw [ite_eq_left hi, ite_eq_right hne]

public lemma updateMoves
    (na : ¬ C.arch)
    (close : ∀ i, Gen.Close C (y i) (Gen.wire K _ 0) (b i))
    (up : Update B k k') :
    Moves C (fun z : ∀ i, (y i).X => ∑ i, (y i).s (z i)) (2 * ∑ i ∈ B, b i)
      (fun ω z => ∏ i, (y i).T (k ω i) (z i))
      (fun ω z => ∏ i, (y i).T (k' ω i) (z i)) := by
  let f (ω : Ω) (i : {i // i ∈ B}) := k ω i.1
  let A := Set.range f
  let := Fintype.ofFinite (↥A)
  choose r hr using fun a : A => a.2
  choose M hc he using fun a : A => test close up (r a)
  refine ⟨Matrix.of (fun z z' => ∑ a : A, M a z z'), fun z z' => ?_, fun ω z => ?_⟩
  · rw [Matrix.of_apply]
    exact cost_sum na _ (fun a => hc a z z')
  · let := Fintype.ofFinite (∀ i, (y i).X)
    simp_rw [finsum_eq_sum_of_fintype] at he ⊢
    simp_rw [Matrix.of_apply, sum_mul]
    rw [sum_comm]
    simp_rw [he]
    let x : A := ⟨f ω, ω, rfl⟩
    have iff (a : A) : (∀ i ∈ B, k ω i = k (r a) i) ↔ x = a := by
      rw [Subtype.ext_iff, ← hr a]
      symm; exact funext_iff.trans Subtype.forall
    simp_rw [iff]
    simp

end

open Layout

variable {τ ι : Type} [Fintype ι] {L : ι → Layout τ}
  {R : ι → Type} {D : Decor τ}

@[expose] public def readRow (p : Hom (Layout.join L) (Layout.join L))
    (ω : D.Let (Layout.join L) × (∀ i, R i)) (i : ι) : R i × D.Let (L i) :=
  (ω.2 i, fun j => (p.relabel D.alpha).symm ω.1 ⟨i,j⟩)

variable {p p' : Hom (Layout.join L) (Layout.join L)}

lemma letter_apply (ω : D.Let (Layout.join L) × (∀ i, R i)) (s : (Layout.join L).idx) :
    (⟨_, (readRow p ω s.1).2 s.2⟩ : Sigma D.alpha) = ⟨_, ω.1 (p.e s)⟩ := by
  unfold readRow
  rw [← Hom.relabel_symm]
  exact p.symm.relabel_sigma ω.1 s

lemma rowUpdate (B : Finset ι) (out : ∀ s, s.1 ∉ B → p.e s = p'.e s) :
    Update B (readRow (D := D) (R := R) p) (readRow p') where
  out ω i hi := by
    refine Prod.ext rfl (funext fun j => ?_)
    have h := letter_apply (p := p) ω ⟨i,j⟩
    rw [out ⟨i,j⟩ hi, ← letter_apply (p := p') ω ⟨i,j⟩] at h
    exact sigma_mk_injective h
  inside ω ω' h i hi := by
    have h1 := congrArg Prod.fst (h i hi)
    refine Prod.ext h1 (funext fun j => ?_)
    obtain ⟨s,he⟩ := p.e.surjective (p'.e ⟨i,j⟩)
    have hs : s.1 ∈ B := by
      by_contra hn
      rw [out s hn] at he
      rw [p'.e.injective he] at hn
      exact hn hi
    have hx := letter_apply (p := p') ω ⟨i,j⟩
    rw [← he, ← letter_apply (p := p) ω s, h s.1 hs, letter_apply ω' s, he,
      ← letter_apply (p := p') ω' ⟨i,j⟩] at hx
    exact sigma_mk_injective hx

public lemma rowMoves {K : Type} [Field K] {C : Tariff K} (na : ¬ C.arch)
    [∀ i, Finite (R i)] {y : ∀ i, Gen K (R i × D.Let (L i))} {b : ι → ℝ}
    (close : ∀ i, Gen.Close C (y i) (Gen.wire K _ 0) (b i))
    {v : ℝ} (nn : 0 ≤ v) {S : Finset (Layout.join L).idx} (h3 : S.card ≤ 3)
    (hm : ∀ s ∈ S, b s.1 ≤ v) (ho : ∀ s ∉ S, p.e s = p'.e s) :
    Moves C (Gen.pi y).s (6 * v)
      (fun ω z => ∏ i, (y i).T (readRow p ω i) (z i))
      (fun ω z => ∏ i, (y i).T (readRow p' ω i) (z i)) := by
  let B := S.image Sigma.fst
  have out (s) (hs : s.1 ∉ B) : p.e s = p'.e s :=
    ho s (fun hx => hs (mem_image_of_mem _ hx))
  refine (updateMoves na close (rowUpdate B out)).mono ?_
  have hb : ∑ i ∈ B, b i ≤ ∑ _i ∈ B, v := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    exact hm s hs
  rw [sum_const, nsmul_eq_mul] at hb
  have hB : B.card ≤ 3 := card_image_le.trans h3
  have : ∑ i ∈ B, b i ≤ 3 * v :=
    hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) nn)
  linarith only [this]

end OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
