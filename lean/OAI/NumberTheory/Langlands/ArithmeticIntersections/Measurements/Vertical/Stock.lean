module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
Availability and supply: core rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable {J : Kit c.s p N L} {x : Book N} {Z : Signal p L} {b : ℝ}

theorem Charge.eq (h : Charge c P K S 0) (ht : T.Legal K.osc) :
    total c P (K.add S) T = total c P K T := by
  refine le_antisymm ?_ total_add
  simpa using h.local_bound ht

namespace Available

theorem charge (h : Available c P K a) : Charge c P K {a} 0 := h

theorem good (h : Available c P K a) : K.Good := h.charge.good

theorem proper (h : Available c P K a) : Proper K.osc a.val :=
  Kit.legal_singleton.mp h.charge.legal

theorem of_mem (hK : K.Good) (ha : a ∈ K.stock) : Available c P K a :=
  Charge.of_stock hK (Set.singleton_subset_iff.mpr ha)

theorem extend (h : Available c P K a) (hs : K.Sub J) (hJ : J.Good) :
    Available c P J a :=
  h.charge.extend hs hJ

theorem mul_bg (h : Available c P K a) (Q) : Available c (Q * P) K a :=
  h.charge.mul_bg Q

theorem pull (h : Available c P K a) (g : L' → L) :
    Available c (P.pull g) (K.pull g) (a.pull g) := by
  simpa [Available] using h.charge.pull g

theorem context (h : Available c P K a) (g : L' → L)
    {H} (hH : Kit.Good H) (hs : (K.pull g).Sub H) :
    Available c (P.pull g) H (a.pull g) :=
  (h.pull g).extend hs hH

theorem token_le (h : Available c P K a) (ht : T.Legal K.osc) :
    total c P K (a.token.pair T) ≤ total c P K T :=
  total_add.trans ((total_token_le (K := K.add {a}) (.inr rfl)).trans (h.charge.eq ht).le)

end Available

namespace Supply

theorem charge (h : Supply c P K x Z b) : Charge c P K (full c.frame x Z b) 0 := h

theorem good (h : Supply c P K x Z b) : K.Good := h.charge.good

theorem step (h : Supply c P K x Z b) (q) :
    Available c P K (Offer.step c.frame x Z b q) :=
  h.charge.available (step_mem_full ..)

theorem of_step (h : ∀ q, Available c P K (Offer.step c.frame x Z b q)) :
    Supply c P K x Z b :=
  Charge.of_available (h 0).good (by rintro _ ⟨q,rfl⟩; exact h q)

theorem of_full (hK : K.Good) (h : K.Full c.frame x Z b) : Supply c P K x Z b :=
  Charge.of_stock hK h

theorem extend (h : Supply c P K x Z b) (hs : K.Sub J) (hJ : J.Good) :
    Supply c P J x Z b :=
  h.charge.extend hs hJ

theorem mul_bg (h : Supply c P K x Z b) (Q) : Supply c (Q * P) K x Z b :=
  h.charge.mul_bg Q

theorem pull (h : Supply c P K x Z b) (g : L' → L) :
    Supply c (P.pull g) (K.pull g) x (Z ∘ g) b := by
  simpa only [Supply, pull_full] using h.charge.pull g

end Supply

variable {R : Set (Offer c.s p N L)} {d : ℝ}

/-- After paying for one set of offers the other set is available for free. -/
theorem Charge.follow (h : Charge c P K S d)
    (h' : ∀ a ∈ R, Available c P (K.add S) a) :
    Charge c P K R d := by
  simpa using (Charge.of_available h.target h').reflect_add h

theorem total_le_of_available
    (hg : (K.add S).Good) (h : ∀ a ∈ R, Available c P (K.add S) a)
    (ht : T.Legal K.osc) :
    total c P (K.add R) T ≤ total c P (K.add S) T := by
  have eq := (Charge.of_available hg h).eq ht
  rw [Kit.add_add] at eq
  exact (total_add_mono Set.subset_union_right).trans eq.le

theorem Charge.iUnion {ι : Type*} [Fintype ι] (hK : K.Good)
    {U : ι → Set (Offer c.s p N L)} {d : ι → ℝ}
    (h : ∀ i, Charge c P K (U i) (d i)) :
    Charge c P K (⋃ i, U i) (∑ i, d i) := by
  classical
  have aux (s : Finset ι) : Charge c P K (⋃ i ∈ s, U i) (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Charge.empty (P := P) hK
    | @insert i s hi ih =>
      simpa [hi] using (h i).union ih
  simpa using aux Finset.univ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
