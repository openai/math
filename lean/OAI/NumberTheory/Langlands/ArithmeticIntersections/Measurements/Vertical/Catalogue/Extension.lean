module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Operators
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Paginate

/-!
# Program extensions are literal page extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

lemma Paginated.extend {f : Frame s} {M M' : Osc p L} {S : Set (Offer s p N L)}
    (h : Paginated f M S) (hs : M.Sub M') (hv : M.Valid) (hv' : M'.Valid) :
    Paginated f M' S := by
  obtain ⟨r, d, rfl, hd⟩ := h
  exact ⟨r, d, rfl, fun x hx => (hd x hx).extend hs hv hv'⟩

namespace Page

variable {P Q R : Page s p N L}

structure Sub (P Q : Page s p N L) : Prop where
  osc : P.osc.Sub Q.osc
  recs : P.recs <+: Q.recs
  wants : P.wants <+: Q.wants

lemma Sub.refl : P.Sub P :=
  ⟨.refl _, List.prefix_rfl, List.prefix_rfl⟩

lemma Sub.trans (h : P.Sub Q) (k : Q.Sub R) : P.Sub R :=
  ⟨h.osc.trans k.osc, h.recs.trans k.recs, h.wants.trans k.wants⟩

lemma Sub.pull {L' : Type} (h : P.Sub Q) (g : L' → L) : (P.pull g).Sub (Q.pull g) :=
  ⟨h.osc.pull _, h.recs.map _, h.wants.map _⟩

lemma Sub.kit (h : P.Sub Q) (f : Frame s) : (P.kit f).Sub (Q.kit f) := by
  refine ⟨h.osc, Set.union_subset_union ?_ ?_⟩
  · exact Set.iUnion_mono fun _ => Set.iUnion_mono' fun hx => ⟨h.recs.subset hx, le_rfl⟩
  · exact Set.iUnion_mono fun _ => Set.iUnion_mono' fun hx => ⟨h.wants.subset hx, le_rfl⟩

lemma sub_append : P.Sub (P.append Q) :=
  ⟨Osc.sub_union_left, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

variable [Finite L] {f : Frame s} {K : Kit s p N L}

lemma extension (h : P.Good) (sub : (P.kit f).Sub K) (gd : K.Good)
    (pg : Paginated f K.osc K.stock) :
    ∃ Q : Page s p N L, Q.Good ∧ P.Sub Q ∧ Q.kit f = K := by
  obtain ⟨Q, gq, rfl, -⟩ := pg.page gd
  exact ⟨_, h.append gq sub.osc.compat, sub_append,
    by rw [kit_append, sub.union_left]⟩

lemma extension_of_program {c : LocalScene p N} {P : Page c.s p N L} {K : Kit c.s p N L}
    (h : P.Good) (sub : (P.kit c.frame).Sub K) (gd : K.Good)
    {S} (pr : Program c K S) (eq : K.stock = (P.kit c.frame).stock ∪ S) :
    ∃ Q : Page c.s p N L, Q.Good ∧ P.Sub Q ∧ Q.kit c.frame = K := by
  apply extension h sub gd
  rw [eq]
  refine Paginated.union ?_ (program_paginated pr)
  exact (h.paginated _).extend sub.osc h.valid.toValid gd.toValid

end Page

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
