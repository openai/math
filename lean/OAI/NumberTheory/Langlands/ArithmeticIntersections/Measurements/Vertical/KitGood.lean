module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-! Well-formed kits, including legality of offers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC
open scoped NNRat

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L L' : Type}

section

variable {M M' : Osc p L} {P Q : Waves s p L}

theorem Proper.extend (h : Proper M P) (hs : M.Sub M') (hm : M.Valid) (hm' : M'.Valid) :
    Proper M' P :=
  fun l => (h l).extend hs hm hm'

theorem Proper.rename (h : Proper M P) (hm : M.Valid) (e : Equiv.Perm Var) :
    Proper (M.rename e) (fun l i => MvPolynomial.rename e (P l i)) :=
  fun l => (h l).rename hm e

theorem Proper.shift (h : Proper M P) (u : ℝ) : Proper (M.shift u) P :=
  fun l => (h l).shift u

theorem Proper.pull (h : Proper M P) (f : L' → L) : Proper (M.pull f) (P ∘ f) :=
  fun _ => by rw [Osc.pull_legal]; exact h _

theorem proper_zero : Proper M (0 : Waves s p L) := fun _ => Osc.legal_zero

theorem proper_one : Proper M (1 : Waves s p L) := fun _ => Osc.legal_one

theorem Proper.mul (h : Proper M P) (h' : Proper M Q) : Proper M (P * Q) :=
  fun l => (h l).mul (h' l)

theorem Proper.pow (h : Proper M P) (n : ℕ) : Proper M (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact proper_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end

namespace Kit

variable {K K' : Kit s p N L} {S S' : Set (Offer s p N L)} {a : Offer s p N L}

theorem Legal.mono (h : K.Legal S) (hS : S' ⊆ S) : K.Legal S' :=
  fun a ha => h a (hS ha)

theorem Legal.extend' (h : K.Legal S) (hs : K.Sub K') (hm : K.osc.Valid) (hm' : K'.osc.Valid) :
    K'.Legal S :=
  fun a ha => (h a ha).extend hs.osc hm hm'

theorem Legal.extend (h : K.Legal S) (hs : K.Sub K') (hK : K.Good) (hK' : K'.Good) :
    K'.Legal S :=
  h.extend' hs hK.toValid hK'.toValid

@[simp] theorem legal_empty : K.Legal ∅ :=
  fun _ h => h.elim

@[simp] theorem legal_singleton : K.Legal {a} ↔ Proper K.osc a.val := by simp [Legal]

theorem Legal.union (h : K.Legal S) (h' : K.Legal S') : K.Legal (S ∪ S') :=
  fun a ha => ha.elim (h a) (h' a)

@[simp] theorem legal_union : K.Legal (S ∪ S') ↔ K.Legal S ∧ K.Legal S' :=
  ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, fun h => h.1.union h.2⟩

theorem Legal.pull (h : K.Legal S) (f : L' → L) :
    (K.pull f).Legal ((fun a => a.pull f) '' S) := by
  rintro _ ⟨a,ha,rfl⟩
  exact (h a ha).pull f

theorem Legal.rename (h : K.Legal S) (hK : K.Good) (e : Equiv.Perm Var) :
    (K.rename e).Legal ((fun a => a.rename e) '' S) := by
  rintro _ ⟨a,ha,rfl⟩
  exact (h a ha).rename hK.toValid e

theorem Legal.shift (h : K.Legal S) (u : ℝ) :
    (K.shift u).Legal ((fun a => a.shift u) '' S) := by
  rintro _ ⟨a,ha,rfl⟩
  exact (h a ha).shift u

theorem good_empty : (empty : Kit s p N L).Good :=
  ⟨Osc.good_empty, legal_empty⟩

theorem Good.pull (h : K.Good) (f : L' → L) : (K.pull f).Good :=
  ⟨(h.toGood.pull f).mono (fun hr => pull_rel hr), h.legal.pull f⟩

theorem Good.rename (h : K.Good) (e : Equiv.Perm Var) : (K.rename e).Good :=
  ⟨(h.toGood.rename e).mono (fun hr => rename_rel hr), h.legal.rename h e⟩

theorem Good.shift (h : K.Good) (u : ℝ) : (K.shift u).Good :=
  ⟨(h.toGood.shift u).mono (fun hr => shift_relV hr), h.legal.shift u⟩

theorem Good.osc_of_sub (h : K.Good) (hs : K.Sub K') : K.osc.Good K'.RelV :=
  h.toGood.mono (fun hr => hs.rel hr)

theorem Good.add (h : K.Good) (hS : K.Legal S) : (K.add S).Good :=
  ⟨h.osc_of_sub sub_add, h.legal.union hS⟩

theorem Good.union (h : K.Good) (h' : K'.Good) (hc : K.Compat K') : (K.union K').Good :=
  let left : K.Sub (K.union K') := sub_union_left
  let right := hc.sub_union_right
  let g := (h.osc_of_sub left).union (h'.osc_of_sub right) hc
  ⟨g, (h.legal.extend' left h.toValid g.toValid).union
    (h'.legal.extend' right h'.toValid g.toValid)⟩

theorem Good.insert (h : K.Good) {o r Z} (ho : o ∉ K.osc.dom) (hr : K.Ready r Z) :
    (K.insert o r Z).Good :=
  let g := h.toGood.insert ho hr
  ⟨g, h.legal.extend' sub_insert h.toValid g.toValid⟩

theorem Good.legal_of_add (h : (K.add S).Good) : K.Legal S :=
  h.legal.mono Set.subset_union_right

theorem Fixes.rename_eq {e} (he : K.Fixes e) (h : K.Good) : K.rename e = K := by
  refine Kit.ext (h.toValid.lower.rename_self _ (fun _ hi => he _ hi)) ?_
  rw [rename_stock]
  convert Set.image_id K.stock using 1
  refine Set.image_congr ?_
  intro a ha
  refine Offer.ext rfl rfl ?_
  funext l i
  exact ((h.legal a ha l).dom h.toValid i).rename_self (fun o ho => he o ho)

variable {Z : Signal p L}

/-- Powers legal as soon as the signal is live in open-label mode. -/
theorem Open.power (h : K.Open Z) (f : Frame s) (q : ℚ≥0) :
    Proper K.osc (Vertical.power f q Z) := by
  obtain ⟨t,ht⟩ := h
  intro l
  refine (ht l).legal_pow ?_
  obtain ⟨n,hn⟩ := exists_nat_gt q
  refine ⟨n, Filter.Eventually.of_forall fun i => (f.len_mono hn.le i).trans ?_⟩
  rw [f.len_natCast]
  exact Nat.mul_le_mul_left _ (f.k_le i)

theorem Open.legal_step (h : K.Open Z) {f x b q} : K.Legal {Offer.step f x Z b q} :=
  legal_singleton.mpr (h.power f q)

theorem Open.legal_full (h : K.Open Z) {f x b} : K.Legal (full f x Z b) := by
  rintro _ ⟨q,rfl⟩
  exact h.power f q

theorem legal_record {x u} : K.Legal {Offer.record x u} := by
  rw [legal_singleton]
  intro l
  by_cases h : l ∈ u
  · simpa [Offer.record, bit, h] using! (Osc.legal_one (M := K.osc) (s := s) (l := l))
  · simpa [Offer.record, bit, h] using! (Osc.legal_zero (M := K.osc) (s := s) (l := l))

end Kit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

