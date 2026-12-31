module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Policy

/-!
# Choosing extensions realizing all recorded holdings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

/-- Extension of a page by a program, making all holdings explicit. -/
lemma accord [Finite L] {c : LocalScene p N} {P : Page c.s p N L}
    {K : Kit c.s p N L}
    (hg : P.Good) (hs : (P.kit c.frame).Sub K)
    (hk : K.Good) (ha : Append c (P.kit c.frame) K) :
    ∃ Q : Page c.s p N L, Q.Good ∧ P.Sub Q ∧ Q.kit c.frame = K ∧ Agree Q.recs = K.Rel := by
  obtain ⟨S, hp, e⟩ := ha
  have paginated : Paginated c.frame K.osc K.stock := by
    rw [e]
    exact ((hg.paginated _).extend hs.osc hg.valid.toValid hk.toValid).union
      (program_paginated hp)
  obtain ⟨Q, hQ, rfl, hr⟩ := paginated.page hk
  have hu := hg.append hQ hs.osc.compat
  have he : (P.append Q).kit c.frame = Q.kit c.frame := by
    rw [Page.kit_append, hs.union_left]
  refine ⟨P.append Q, hu, Page.sub_append, he, ?_⟩
  funext x l k
  apply propext
  refine ⟨fun h u hu => ?_, ?_⟩
  · exact h (.bit x u) (List.mem_append_right _ (hr x u hu)) rfl
  · rw [← he]
    exact Page.agree _

/-- Concretely appending the extension, keeping duplicate requests. -/
lemma duplicate {f : Frame s} {P Q : Page s p N L}
    (hp : P.Good) (hq : Q.Good) (hs : P.Sub Q) :
    (P.append Q).Good ∧ P.Sub (P.append Q) ∧
    (P.append Q).kit f = Q.kit f ∧ Agree (P.append Q).recs = Agree Q.recs := by
  refine ⟨hp.append hq hs.osc.compat, Page.sub_append,
    by rw [Page.kit_append, (hs.kit f).union_left], ?_⟩
  funext x l k
  apply propext
  constructor
  · exact fun h r hr => h r (List.mem_append_right _ hr)
  · exact fun h r hr => h r ((List.mem_append.mp hr).elim (fun e => hs.recs.subset e) id)

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
