module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
Admissible request entries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type} {M : Osc p L}
variable {t : ℝ} {l : L}

lemma Tame.chartSide {S : s.ι → Set (Poly p Var)}
    (h : Tame s S) (hm : M.Valid) (t : ℝ) (b : Bool) (l : L) :
    Tame s (fun i ↦ M.chartSide t b l '' S i) :=
  h.map_cofinite (d := M.dom) fun x hx ↦ by
    simpa only [Osc.coord_outside hx] using
      hm.lower.chartSide_coord (o := x) (t := t) (b := b) (l := l)

lemma Tame.chart {S : s.ι → Set (Poly p Var)}
    (h : Tame s S) (hm : M.Valid) (t : ℝ) (l : L) :
    Tame s (fun i ↦ M.chart t l '' S i) :=
  h.chartSide hm t false l

lemma Tame.fromSide {S : s.ι → Set (Poly p Var)}
    (h : Tame s S) (M : Osc p L) (t : ℝ) (b : Bool) (l : L) :
    Tame s (fun i ↦ M.fromSide t b l '' S i) :=
  h.map_cofinite (d := M.dom) fun x hx ↦ by rw [Osc.fromSide_X, Osc.coord_outside hx]

lemma Tame.fromChart {S : s.ι → Set (Poly p Var)}
    (h : Tame s S) (M : Osc p L) (t : ℝ) (l : L) :
    Tame s (fun i ↦ M.fromChart t l '' S i) :=
  h.fromSide M t false l

namespace Osc

variable {P Q : s.ι → Poly p Var} {ι : Type*}

lemma legal_here (h : ∀ i, M.Here t l (P i)) (hp : Tame s (fun i ↦ {P i})) :
    M.Legal s l P :=
  ⟨{t}, fun _ ↦ P, by simpa using And.intro hp h, by simp⟩

lemma legal_zero : M.Legal s l 0 :=
  legal_here (t := 0) (fun _ ↦ here_zero) (tame_const _)

lemma legal_one : M.Legal s l 1 :=
  legal_here (t := 0) (fun _ ↦ here_one) (tame_const _)

lemma Here.legal {P : Poly p Var} (h : M.Here t l P) : M.Legal s l (fun _ ↦ P) :=
  legal_here (fun _ ↦ h) (tame_const _)

lemma Here.legal_pow {P : Poly p Var} (h : M.Here t l P) {n : s.ι → ℕ}
    (hn : ∃ D, ∀ᶠ i in s.U, n i ≤ D * s.K i) :
    M.Legal s l (fun i ↦ P ^ n i) :=
  legal_here (fun _ ↦ h.pow _) (tame_pow P hn)

/-- A legal request can factor over any enlargement of a finite set of times. -/
lemma Legal.witness (h : M.Legal s l P) :
    ∃ (d : Finset ℝ) (q : ℝ → s.ι → Poly p Var),
      (∀ t, Tame s (fun i ↦ {q t i})) ∧ (∀ t i, M.Here t l (q t i)) ∧
      ∀ d' : Finset ℝ, d ⊆ d' → ∀ i, P i = ∏ t ∈ d', q t i := by
  obtain ⟨d,q,hq,he⟩ := h
  refine ⟨d, fun t ↦ if t ∈ d then q t else 1, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ d <;> simp only [ht,↓reduceIte]
    · exact (hq t ‹_›).1
    · exact tame_const 1
  · intro t i
    by_cases ht : t ∈ d <;> simp only [ht,↓reduceIte]
    · exact (hq t ‹_›).2 i
    · exact here_one
  · intro d' hd i
    rw [he, ← Finset.prod_subset hd (f := fun t ↦ (if t ∈ d then q t else 1) i)
      (by intros; simp_all only [↓reduceIte, Pi.one_apply])]
    exact Finset.prod_congr rfl fun _ ht ↦ by rw [ite_eq_left ht]

lemma Legal.mul (h : M.Legal s l P) (h' : M.Legal s l Q) :
    M.Legal s l (P * Q) := by
  obtain ⟨d,q,hq,hq',he⟩ := h.witness
  obtain ⟨d',r,hr,hr',he'⟩ := h'.witness
  refine ⟨d ∪ d', fun t i ↦ q t i * r t i,
    fun t _ ↦ ⟨(hq t).mul_singleton (hr t), fun i ↦ (hq' t i).mul (hr' t i)⟩, ?_⟩
  intro i
  rw [Pi.mul_apply, he (d ∪ d') Finset.subset_union_left,
    he' (d ∪ d') Finset.subset_union_right, Finset.prod_mul_distrib]

lemma legal_prod {d : Finset ι} {P : ι → s.ι → Poly p Var}
    (h : ∀ x ∈ d, M.Legal s l (P x)) : M.Legal s l (∏ x ∈ d, P x) :=
  d.prod_induction P (M.Legal s l) (fun _ _ ↦ Legal.mul) legal_one h

lemma Legal.tame (h : M.Legal s l P) : Tame s (fun i ↦ {P i}) := by
  obtain ⟨d,q,hq,he⟩ := h
  simp_rw [he]
  exact tame_prod_singleton fun t ht ↦ (hq t ht).1

lemma Legal.dom (h : M.Legal s l P) (hm : M.Valid) (i) : Uses (P i) M.dom := by
  obtain ⟨d,q,hq,he⟩ := h
  rw [he]
  exact uses_prod fun t ht ↦ ((hq t ht).2 i).dom hm

lemma Legal.extend {N : Osc p L} (h : M.Legal s l P) (hs : M.Sub N)
    (hm : M.Valid) (hn : N.Valid) : N.Legal s l P := by
  obtain ⟨d,q,hq,he⟩ := h
  exact ⟨d,q,fun t ht ↦ ⟨(hq t ht).1, fun i ↦ ((hq t ht).2 i).extend hs hm hn⟩, he⟩

@[simp] lemma pull_legal {L' : Type} (f : L' → L) (l' : L') :
    (M.pull f).Legal s l' P ↔ M.Legal s (f l') P := Iff.rfl

lemma Legal.induction {motive : (s.ι → Poly p Var) → Prop}
    (atom : ∀ (t) (P), (∀ i, M.Here t l (P i)) → Tame s (fun i ↦ {P i}) → motive P)
    (mul : ∀ P Q, motive P → motive Q → motive (P * Q)) (h : M.Legal s l P) :
    motive P := by
  obtain ⟨d,q,hq,he⟩ := h
  have he' : P = ∏ t ∈ d, q t := funext fun i ↦ by rw [he,Finset.prod_apply]
  rw [he']
  exact d.prod_induction q motive mul (atom 0 1 (fun _ ↦ here_one) (tame_const _))
    fun t ht ↦ atom t _ (hq t ht).2 (hq t ht).1

lemma Legal.shift (h : M.Legal s l P) (u : ℝ) : (M.shift u).Legal s l P :=
  h.induction (motive := fun Q ↦ (M.shift u).Legal s l Q)
    (fun _ _ hh ↦ legal_here (fun i ↦ (shift_here u).mpr (hh i)))
    (fun _ _ ↦ Legal.mul)

lemma Legal.rename (h : M.Legal s l P) (hm : M.Valid) (e : Equiv.Perm Var) :
    (M.rename e).Legal s l (fun i ↦ MvPolynomial.rename e (P i)) := by
  refine h.induction
    (motive := fun Q ↦ (M.rename e).Legal s l (fun i ↦ MvPolynomial.rename e (Q i))) ?_ ?_
  · exact fun _ _ hh ht ↦ legal_here (fun i ↦ (hh i).rename e hm) (ht.rename_singleton e)
  · intro P Q hp hq
    simp only [Pi.mul_apply, _root_.map_mul]
    exact hp.mul hq

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
