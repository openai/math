module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Elimination for symbol sums

Bass–Tate style descent of an invariant symbol sum over
an algebraically closed field to an actual list of pairs of
fixed-field elements. We keep track of a finite invariant set
of auxiliary elements used to prove the equality via symbol
relations. Consequently we can test with *partial* symbols,
e.g., Hilbert symbols at finite levels inside an algebraic closure.

For a symbol sum {p,q} indexed by I with p-values distinct,
write q=P(p) with deg P < #I by interpolation. P has fixed
coefficients. Factoring P and applying Steinberg gives a new
invariant symbol sum with first entries roots of P instead;
this makes the procedure terminate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bass
open Polynomial

variable {F : Type} [Field F]

def Has (L : Subfield F) (x : F) : Prop := x ∈ L ∧ x ≠ 0

variable {L : Subfield F} {x y : F} {A : Type} [AddCommGroup A]

lemma has_one : Has L 1 := ⟨L.one_mem, one_ne_zero⟩

lemma Has.mul (a : Has L x) (b : Has L y) : Has L (x*y) :=
  ⟨L.mul_mem a.1 b.1, mul_ne_zero a.2 b.2⟩

lemma Has.div (a : Has L x) (b : Has L y) : Has L (x/y) :=
  ⟨L.div_mem a.1 b.1, div_ne_zero a.2 b.2⟩

lemma Has.pow (a : Has L x) (m : ℕ) : Has L (x^m) :=
  ⟨L.pow_mem a.1 _, pow_ne_zero _ a.2⟩

lemma has_prod {I : Type} {p : I → F} (s : Finset I) (a : ∀ i, Has L (p i)) :
    Has L (∏ i ∈ s, p i) :=
  ⟨L.prod_mem (fun i _ ↦ (a i).1), Finset.prod_ne_zero_iff.mpr fun i _ ↦ (a i).2⟩

structure Sym (L : Subfield F) (b : F → F → A) : Prop where
  left {x y z : F} : Has L x → Has L y → Has L z → b (x*y) z = b x z + b y z
  right {x y z : F} : Has L x → Has L y → Has L z → b x (y*z) = b x y + b x z
  diag {x : F} : Has L x → b x x = 0
  stein {x y : F} : Has L x → Has L y → x+y = 1 → b x y = 0

namespace Sym

variable {b : F → F → A} (h : Sym L b)
include h

lemma one_left (a : Has L x) : b 1 x = 0 := by simpa using h.left has_one has_one a
lemma one_right (a : Has L x) : b x 1 = 0 := by simpa using h.right a has_one has_one

lemma pow (a : Has L x) (c : Has L y) (m : ℕ) : b x (y^m) = m • b x y := by
  induction m with
  | zero => rw [pow_zero, h.one_right a, zero_smul]
  | succ m ih => rw [pow_succ, h.right a (c.pow _) c, ih, succ_nsmul]

lemma prod_left {I : Type} {p : I → F} (s : Finset I) (a : ∀ i, Has L (p i)) (c : Has L x) :
    b (∏ i ∈ s, p i) x = ∑ i ∈ s, b (p i) x := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, h.one_left c, Finset.sum_empty]
  | @insert i s e ih => rw [Finset.prod_insert e, h.left (a _) (has_prod _ a) c, ih,
      Finset.sum_insert e]

lemma prod_right {I : Type} {p : I → F} (s : Finset I) (c : Has L x) (a : ∀ i, Has L (p i)) :
    b x (∏ i ∈ s, p i) = ∑ i ∈ s, b x (p i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, h.one_right c, Finset.sum_empty]
  | @insert i s e ih => rw [Finset.prod_insert e, h.right c (a _) (has_prod _ a), ih,
      Finset.sum_insert e]

lemma swap [DecidableEq F] (a : Has L x) (c : y ∈ L) (t : x-y ≠ 0) (m : ℕ) :
    b x ((x-y)^m) = b (if y = 0 then 1 else y) (((x-y)/x)^m) := by
  have d : Has L (x-y) := ⟨L.sub_mem a.1 c, t⟩
  rw [h.pow a d]
  split
  · subst y
    rw [h.one_left ((d.div a).pow _), sub_zero, h.diag a, smul_zero]
  · have u : Has L y := ⟨c, ‹_›⟩
    rw [h.pow u (d.div a)]
    congr 1
    have z := h.stein (u.div a) (d.div a)
      (by rw [← add_div, add_sub_cancel, div_self a.2])
    have w := h.left (u.div a) a (d.div a)
    have v := h.right a (d.div a) a
    rw [z, zero_add, div_mul_cancel₀ _ a.2] at w
    rw [h.diag a, add_zero, div_mul_cancel₀ _ a.2] at v
    exact v.trans w.symm

end Sym

variable {I : Type} {G : Set (F ≃+* F)}

/-- Invariant list (allowing permutations depending on the automorphism). -/
structure Input (G : Set (F ≃+* F)) (p q : I → F) : Prop where
  nz : ∀ i, p i ≠ 0
  nn : ∀ i, q i ≠ 0
  perm : ∀ g ∈ G, ∃ e : Equiv.Perm I, ∀ i, g (p i) = p (e i) ∧ g (q i) = q (e i)

/-- Agreement with an actual list over the fixed field for any symbol.
Only finitely many auxiliary elements, a stable set, need be in the
symbol's domain. -/
def Descends (G : Set (F ≃+* F)) [Fintype I] (p q : I → F) : Prop :=
  ∃ S : Set F, S.Finite ∧ (∀ g ∈ G, Set.MapsTo g S S) ∧
  ∃ σ : List (F × F),
    (∀ x ∈ σ, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ∀ g ∈ G, g x.1 = x.1 ∧ g x.2 = x.2) ∧
    ∀ (L : Subfield F) {A : Type} [AddCommGroup A] {b : F → F → A},
      Sym L b → S ⊆ L → (∀ i, Has L (p i)) → (∀ i, Has L (q i)) →
      (σ.map (fun x ↦ b x.1 x.2)).sum = ∑ i, b (p i) (q i)

private def Smaller (G : Set (F ≃+* F)) (n : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {p q : I → F}, Fintype.card I < n →
    Input G p q → Descends G p q

variable [Fintype I] {p q : I → F}

private lemma collapse (ih : Smaller G (Fintype.card I))
    (h : Input G p q) (hi : ¬ Function.Injective p) : Descends G p q := by
  classical
  let f := Set.rangeFactorization p
  let r : Set.range p → F := Subtype.val
  let s j := ∏ i : {i // f i = j}, q i
  have lt := Fintype.card_lt_of_surjective_not_injective f
    Set.rangeFactorization_surjective
    (fun t ↦ hi fun _ _ e ↦ t (Subtype.ext e))
  have h' : Input G r s := by
    refine ⟨?_, fun _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.nn _, fun g hg ↦ ?_⟩
    · rintro ⟨_, i, rfl⟩; exact h.nz i
    obtain ⟨e, he⟩ := h.perm g hg
    let e' : Equiv.Perm (Set.range p) := g.toEquiv.subtypeEquiv fun x ↦ by
      change x ∈ Set.range p ↔ g x ∈ Set.range p
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (he i).1.symm⟩
      · rintro ⟨i, w⟩
        obtain ⟨i, rfl⟩ := e.surjective i
        exact ⟨i, g.injective ((he i).1.trans w)⟩
    refine ⟨e', fun j ↦ ⟨rfl, ?_⟩⟩
    unfold s
    rw [map_prod]
    refine Fintype.prod_equiv (e.subtypeEquiv ?_) _ _ fun i ↦ (he i).2
    intro i
    rw [← e'.injective.eq_iff, show e' (f i) = f (e i) from Subtype.ext (he i).1]
  obtain ⟨S, fs, stable, σ, fixed, eq⟩ := ih lt h'
  refine ⟨S, fs, stable, σ, fixed, fun L A _ b hb hS hp hq ↦ ?_⟩
  have hr j : Has L (r j) := by rcases j with ⟨_, i, rfl⟩; exact hp i
  rw [eq L hb hS hr (fun j ↦ has_prod _ fun i ↦ hq i), ← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold s
  refine (hb.prod_right _ (hr j) ?_).trans ?_
  · exact fun i ↦ hq i
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ b z _) (congrArg r i.2.symm)

private lemma interpolate [IsAlgClosed F] [Nonempty I] (h : Input G p q)
    (hi : Function.Injective p) :
    ∃ c : F, ∃ R : Finset F, ∃ m : F → ℕ,
      c ≠ 0 ∧ Fintype.card R < Fintype.card I ∧
      (∀ i (r : R), p i - r.val ≠ 0) ∧
      (∀ i, q i = c * ∏ r : R, (p i - r.val) ^ m r) ∧
      ∀ g ∈ G, g c = c ∧ ∀ x, (x ∈ R ↔ g x ∈ R) ∧ m (g x) = m x := by
  classical
  let P := Lagrange.interpolate Finset.univ p q
  have d : P.degree < ↑(Finset.univ (α := I)).card :=
    Lagrange.degree_interpolate_lt _ hi.injOn
  have eval i : P.eval (p i) = q i :=
    Lagrange.eval_interpolate_at_node _ hi.injOn (Finset.mem_univ _)
  have nz : P ≠ 0 := by
    intro e
    apply h.nn (Classical.arbitrary I)
    rw [← eval, e, eval_zero]
  refine ⟨P.leadingCoeff, P.roots.toFinset, fun r ↦ P.roots.count r,
    leadingCoeff_ne_zero.mpr nz, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    refine lt_of_le_of_lt (Multiset.toFinset_card_le _) ?_
    rw [Finset.card_univ] at d
    exact_mod_cast lt_of_le_of_lt (card_roots nz) d
  · rintro i ⟨r, hr⟩
    apply sub_ne_zero.mpr
    change p i ≠ r
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot] at hr
    rintro rfl
    exact h.nn i ((eval i).symm.trans hr)
  · intro i
    rw [← eval, (IsAlgClosed.splits P).eval_eq_prod_roots,
      Finset.prod_multiset_map_count]
    congr 1
    exact (Finset.prod_attach ..).symm
  · intro g hg
    obtain ⟨e, he⟩ := h.perm g hg
    have s : P.map (g : F →+* F) = P := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hi.injOn (by rw [degree_map]; exact d)
      intro i _
      obtain ⟨i, rfl⟩ := e.surjective i
      rw [← (he i).1, ← (he i).2]
      exact (eval_map_apply (g : F →+* F) _).trans (congrArg g (eval i))
    refine ⟨(leadingCoeff_map (p := P) (g : F →+* F)).symm.trans (congrArg _ s), fun x ↦ ?_⟩
    have u : P.roots.count x = P.roots.count (g x) := by
      rw [count_roots, count_roots, eq_rootMultiplicity_map
        (f := (g : F →+* F)) g.injective x, s]
      rfl
    exact ⟨by simp only [Multiset.mem_toFinset, ← Multiset.count_pos, u], u.symm⟩

private lemma step [IsAlgClosed F] [Nonempty I] (ih : Smaller G (Fintype.card I))
    (h : Input G p q) (hi : Function.Injective p) : Descends G p q := by
  classical
  obtain ⟨c, R, m, nz, lt, ne, fact, perm⟩ := interpolate h hi
  let a (r : R) := if r.val = 0 then 1 else r.val
  let w i (r : R) := ((p i - r.val) / p i) ^ m r
  let d r := ∏ i, w i r
  have h' : Input G a d := by
    refine ⟨?_, fun r ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (div_ne_zero (ne i r) (h.nz i)), fun g hg ↦ ?_⟩
    · intro r; unfold a; split
      · exact one_ne_zero
      · assumption
    obtain ⟨e, he⟩ := h.perm g hg
    let e' : Equiv.Perm R := g.toEquiv.subtypeEquiv fun x ↦ ((perm g hg).2 x).1
    have val r : (e' r).val = g r := rfl
    refine ⟨e', fun r ↦ ⟨?_, ?_⟩⟩
    · simp only [a, val, map_eq_zero]
      split
      · rw [map_one]
      · rfl
    · unfold d
      rw [map_prod]
      refine Fintype.prod_equiv e _ _ fun i ↦ ?_
      unfold w
      rw [map_pow, map_div₀, map_sub, (he i).1, val, ((perm g hg).2 _).2]
  obtain ⟨S, fs, stable, σ, fixed, eq⟩ := ih lt h'
  refine ⟨_ ∪ _, fs.union (R.finite_toSet.insert c), fun g hg ↦ ?_,
    (∏ i, p i, c) :: σ, ?_, fun L A _ b hb hS hp _ ↦ ?_⟩
  · refine (stable g hg).union_union ?_
    rintro x (rfl|hx)
    · exact Or.inl (perm g hg).1
    · exact Or.inr (((perm g hg).2 x).1.mp hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨Finset.prod_ne_zero_iff.mpr fun _ _ ↦ h.nz _, nz,
        fun g hg ↦ ⟨?_, (perm g hg).1⟩⟩
      obtain ⟨e, he⟩ := h.perm g hg
      exact (map_prod g ..).trans (Fintype.prod_equiv e _ _ (fun i ↦ (he i).1))
    · exact fixed x hx
  · have hc : Has L c := ⟨hS (Or.inr (Or.inl rfl)), nz⟩
    have hm (r : R) : r.val ∈ L := hS (Or.inr (Or.inr r.property))
    have ha r : Has L (a r) := by
      refine ⟨?_, h'.nz _⟩
      unfold a
      split
      · exact L.one_mem
      · exact hm r
    have hsub i (r : R) : Has L (p i - r.val) :=
      ⟨L.sub_mem (hp i).1 (hm r), ne i r⟩
    have hw r i : Has L (w i r) := ((hsub i r).div (hp i)).pow _
    rw [List.map_cons, List.sum_cons, eq L hb (fun _ x ↦ hS (Or.inl x)) ha
      (fun r ↦ has_prod _ (hw r))]
    have ud r : b (a r) (d r) = ∑ i, b (a r) (w i r) :=
      hb.prod_right _ (ha r) (hw r)
    simp_rw [ud]
    rw [Finset.sum_comm, hb.prod_left _ hp hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh (r : R) : Has L ((p i - r.val) ^ m r) := (hsub i r).pow _
    rw [fact, hb.right (hp i) hc (has_prod _ hh), hb.prod_right _ (hp i) hh]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ (hb.swap (hp i) (hm r) (ne i r) _).symm)

theorem descent [IsAlgClosed F] (h : Input G p q) : Descends G p q := by
  suffices ∀ n, Smaller G n from this _ (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun lt ↦ False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro J _ p q lt h
    cases isEmpty_or_nonempty J
    · exact ⟨∅, Set.finite_empty, by simp, [], by simp, by simp⟩
    have sm : Smaller G (Fintype.card J) :=
      fun l ↦ ih (lt_of_lt_of_le l (Nat.le_of_lt_succ lt))
    by_cases hi : Function.Injective p
    · exact step sm h hi
    · exact collapse sm h hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bass
