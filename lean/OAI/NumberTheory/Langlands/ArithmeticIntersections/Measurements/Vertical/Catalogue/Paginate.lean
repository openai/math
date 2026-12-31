module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Legal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs

/-!
# Every `Printed` kit can be put on a literal page

And similarly for other stock built from page instructions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

def Paginated (f : Frame s) (M : Osc p L) (S : Set (Offer s p N L)) : Prop :=
  ∃ (rs : List (Icon N L)) (ds : List (Demand s p N L)),
    S = allStock Icon.stock rs ∪ allStock (Demand.stock f) ds ∧
      ∀ d ∈ ds, d.Legit M

variable {f : Frame s} {M : Osc p L} {S T : Set (Offer s p N L)}

lemma Page.Good.paginated (f : Frame s) {P : Page s p N L} (h : P.Good) :
    Paginated f P.osc (P.kit f).stock :=
  ⟨_, _, rfl, h.legit⟩

lemma Paginated.empty : Paginated f M (∅ : Set (Offer s p N L)) :=
  ⟨[], [], by simp, by simp⟩

lemma Paginated.icon (r : Icon N L) : Paginated f M r.stock :=
  ⟨[r], [], by simp [allStock_cons], by simp⟩

lemma Paginated.demand {d : Demand s p N L} (h : d.Legit M) :
    Paginated f M (d.stock f) :=
  ⟨[], [d], by simp [allStock_cons], by simpa using h⟩

lemma Paginated.union (h : Paginated f M S) (k : Paginated f M T) :
    Paginated f M (S ∪ T) := by
  obtain ⟨r, d, rfl, hd⟩ := h
  obtain ⟨r', d', rfl, hd'⟩ := k
  refine ⟨r ++ r', d ++ d', ?_, ?_⟩
  · rw [allStock_append, allStock_append]; ac_rfl
  · exact fun x hx => (List.mem_append.mp hx).elim (hd x) (hd' x)

variable {c : LocalScene p N}

lemma program_paginated {K : Kit c.s p N L} {S} (h : Program c K S) :
    Paginated c.frame K.osc S := by
  induction h with
  | nil => exact .empty
  | bit x u => exact .icon (.bit x u)
  | @step x Z h b q =>
    obtain ⟨t, hz⟩ := h
    exact .demand (d := .whole x _ _) ⟨t, fits_power _ hz _⟩
  | span x h => exact .demand (d := .span x _ _) h
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂

private lemma finite_allStock {α : Type*} (g : α → Set (Offer s p N L)) (xs : List α)
    (h : ∀ x, (Offer.site '' g x).Finite) :
    (Offer.site '' allStock g xs).Finite := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [allStock_cons, Set.image_union]
    exact ih.union (h x)

lemma Paginated.finite_sites (h : Paginated f M S) :
    (Offer.site '' S).Finite := by
  obtain ⟨r, d, rfl, _⟩ := h
  rw [Set.image_union]
  refine (finite_allStock _ _ ?_).union (finite_allStock _ _ ?_)
  · rintro (⟨x, _⟩ | ⟨x, u⟩)
    · exact (Set.finite_singleton x).subset (by rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl)
    · simp [Icon.stock]
  · rintro (⟨x, _, _⟩ | ⟨x, _, _⟩)
    · simp [Demand.stock]
    · exact (Set.finite_singleton x).subset (by rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl)

variable [Finite L]

private lemma all_bits (h : Paginated f M S) :
    ∃ rs : List (Icon N L), allStock Icon.stock rs ⊆ S ∧
      ∀ x u, Offer.record x u ∈ S → Icon.bit x u ∈ rs := by
  let bits : Set (Book N × Set L) := {z | Offer.record z.1 z.2 ∈ S}
  have fin : bits.Finite :=
    (h.finite_sites.prod (Set.finite_univ (α := Set L))).subset
      fun _ hz => ⟨⟨_, hz, rfl⟩, trivial⟩
  refine ⟨fin.toFinset.toList.map (fun z => Icon.bit z.1 z.2), ?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr, har⟩ := mem_allStock.mp ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    have : z ∈ bits := by simpa using hz
    obtain rfl : a = _ := Set.mem_singleton_iff.mp har
    exact this
  · intro x u hxu
    exact List.mem_map.mpr ⟨(x, u), by simpa [bits] using hxu, rfl⟩

theorem Paginated.page {K : Kit s p N L} (h : Paginated f K.osc K.stock)
    (hk : K.Good) :
    ∃ P : Page s p N L, P.Good ∧ P.kit f = K ∧
      ∀ x u, Offer.record x u ∈ K.stock → Icon.bit x u ∈ P.recs := by
  obtain ⟨bs, sub, inc⟩ := all_bits h
  obtain ⟨rs, ds, e, hd⟩ := h
  refine ⟨⟨_, bs ++ rs, ds⟩, ⟨?_, hd⟩, Kit.ext rfl ?_, ?_⟩
  · exact hk.toGood.mono fun hag u hu =>
      hag _ (List.mem_append_left _ (inc _ u hu)) rfl
  · simp only [Page.kit, allStock_append, Set.union_assoc, ← e,
      Set.union_eq_self_of_subset_left sub]
  · exact fun x u hx => List.mem_append_left _ (inc x u hx)

theorem printed_page {K : Kit c.s p N L} (h : Printed c K) (hk : K.Good) :
    ∃ P : Page c.s p N L, P.Good ∧ P.kit c.frame = K := by
  obtain ⟨P, hp, e, _⟩ := (program_paginated h).page hk
  exact ⟨P, hp, e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
