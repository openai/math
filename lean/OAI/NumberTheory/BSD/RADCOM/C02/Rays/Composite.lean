module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Make
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Sketch

/-!
# Composite sketches

Criterion: produce, at each index, a single radial piece, with
trace loss budget. It suffices to realize that piece's ticket by
any means.

Auxiliary lemmas to assemble such pieces by finite joins.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Witt Fan CT Filter Dusk

variable {p : Nat.Primes}

section
variable {G I : Type} [AddCommGroup G] {C : ℝ}

namespace Piece

/-- Finite family of pieces. -/
def bindAll (s : Finset I) (l : I → Piece p G) : Piece p G :=
  s.toList.flatMap l

lemma mem_bindAll {s : Finset I} {l : I → Piece p G} {r} :
    r ∈ bindAll s l ↔ ∃ i ∈ s, r ∈ l i := by simp [bindAll]

lemma Good.bindAll {s : Finset I} {l : I → Piece p G} (h : ∀ i ∈ s, Good C (l i)) :
    Good C (bindAll s l) := by
  intro r hr
  obtain ⟨i,hi,hr⟩ := mem_bindAll.mp hr
  exact h i hi r hr

private lemma trace_flatMap {t : List I} {l : I → Piece p G} {r e}
    {L : I → Lat p G}
    (h : ∀ i ∈ t, Trace ((l i).eval r) (L i) e) :
    Trace (Folio.eval (t.flatMap l) r) (⨅ i ∈ t, L i) e := by
  induction t with
  | nil => simpa using Trace.nil (G:=G) (p:=p) (t:=e)
  | cons i t ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have eq : (⨅ j ∈ i :: t, L j) = L i ⊓ ⨅ j ∈ t, L j := by
      apply eq_of_forall_le_iff; intro
      simp only [le_iInf_iff, List.forall_mem_cons, le_inf_iff]
    rw [List.flatMap_cons, Folio.eval_append, eq]
    exact a.append (ih b)

lemma trace_bindAll {s : Finset I} {l : I → Piece p G} {r e} {L : I → Lat p G}
    (h : ∀ i ∈ s, Trace ((l i).eval r) (L i) e) :
    Trace ((bindAll s l).eval r) (⨅ i ∈ s, L i) e := by
  simpa [bindAll] using trace_flatMap (l:=l) (r:=r) (e:=e) (L:=L)
    (t:=s.toList) (by simpa)

lemma ask_bindAll (D : TPM.Deck E) {α : Type} [Finite α] [Nonempty α]
    (ι : Tilt) (q : Base) (f : α → G) (s : Finset I) (l : I → Piece p G) :
    ask D.frm q f ((bindAll s l).raise ι) =
      stamp D.S p (D.frm.site q) f + ∑ i ∈ s, ask D.frm q f ((l i).raise ι) := by
  apply le_antisymm
  · refine (ask_le_iff ..).mpr ⟨le_add_of_nonneg_right (token_nn _), ?_⟩
    intro _ hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi,h⟩ := mem_bindAll.mp hr
    refine le_add_of_nonneg_of_le (token_nn _) (le_trans ?_ (le_token_sum hi))
    exact digit_le_ask _ _ _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  refine add_le_token (stamp_le_ask ..) (sum_le_token fun i hi => ask_mono _ _ _ ?_)
  intro _ hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨_,mem_bindAll.mpr ⟨_,hi,hr⟩,rfl⟩

end Piece
end

variable {M : Tape.WeightPlan} {G : Digit p M}

/-- Realizations meeting an arbitrary condition on the bills. -/
lemma make_sketch (D : TPM.Deck E) (a : G.Pos)
    (P : ∀ n, (Tilt → Base → Ledger D.S p (G.reg n)) → Prop)
    {C e} (hc : 0 ≤ C) (loss : Loss p e)
    (h : ∀ᶠ n in Tape.limFilter, ∃ l,
      Specimen a n l (e n) C ∧ Make D ((Tape.n n : ℝ)^5) (l.ticket D) ∧ P n (l.ticket D)) :
    ∃ x, Sketch D a x ∧ ∀ᶠ n in Tape.limFilter, P n (x.bill D n) := by
  let s (n) (l : Piece p (G.reg n)) :=
    Specimen a n l (e n) C ∧ Make D ((Tape.n n : ℝ)^5) (l.ticket D) ∧ P n (l.ticket D)
  classical
  let l : Roll G := fun n => if h : ∃ k, s n k then h.choose else []
  have fit : ∀ᶠ n in Tape.limFilter, s n (l n) := by
    filter_upwards [h] with n hn
    change ∃ k, s n k at hn
    simp only [l,dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨x,xc,bill⟩ := make_vox (A:=labels G.reg) (D:=D) (s:=fun n => (l n).ticket D)
    (fit.mono fun _ hi => hi.2.1)
  refine ⟨x,⟨xc,l,e,C,⟨hc,loss,fit.mono fun _ hi => hi.1⟩,bill⟩,?_⟩
  filter_upwards [fit,bill] with n hi hb
  rw [show x.bill D n = (l n).ticket D by funext; exact hb _ _]
  exact hi.2.2

end OAI.NumberTheory.BSD.RADCOM.Rays
