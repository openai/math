module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Words
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board

/-! # Charge algebra at vertices

At any given vertex:

* Columns (slots) biject with incident tracks. This is where no-loops
  and the unambiguous addressing rules for gates and printers enter.
* Projection classes of supported words biject with valid charges
  available at this vertex. The key results are `Book.WF.word_unique`
  (valid charge determined by the class of its word here) and
  `Book.WF.ofWord_spec` (convert supported word to such a charge).
* Length of a charge is comparable to mass of the *projected* word
  (lower bound on mass: `Book.WF.length_le`; upper by the
  `mass_proj` estimate applied to `mass_word`).

Then build the `Charge.bank` of all charges up to given length and
bound its cardinality through this correspondence.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Finset

variable {b : Board} {v : Vertex} {g a : Addr} {p : Port}

namespace Board

lemma HasPort.mem_slots (h : b.HasPort p) : p.label ∈ b.slots p.birth :=
  h.elim (fun hp => mem_union_left _ hp.2) fun hp => mem_union_right _ hp.2

lemma hasPort_slot (hg : g ∈ b.gates) (ha : a ∈ b.slots (.gate g)) : b.HasPort ⟨g, a⟩ := by
  rcases mem_union.mp ha with ha | ha
  · exact .inl ⟨hg, ha⟩
  · exact .inr ⟨hg, ha⟩

lemma mem_slots_print {i : Bool} :
    g ∈ b.slots (.print i) ↔ ∃ a, b.Prints ⟨g, a⟩ i := by
  classical
  rw [slots, mem_filter]
  exact and_iff_right_of_imp fun ⟨_, h⟩ => h.1.1

lemma slot_birth (b : Board) (p : Port) : b.slot p.birth p = p.label :=
  congrArg Port.label (b.localPort_birth p)

lemma IsWire.slot_dst (h : b.IsWire p) (n : b.NoLoop) :
    b.slot (b.dst p).birth p = (b.dst p).label :=
  congrArg Port.label (h.localPort_dst n)

lemma HasPort.slot_track (h : b.HasPort p) (w : b.WF) (n : b.NoLoop) :
    b.slot p.birth (b.track p) = p.label :=
  congrArg Port.label (h.localPort_track w n)

lemma HasIn.slot_src (h : b.HasIn p) (w : b.WF) (n : b.NoLoop) :
    b.slot p.birth (b.src p) = p.label :=
  congrArg Port.label (h.localPort_src w n)

lemma AtVertex.slot_mem (h : b.AtVertex v p) (w : b.WF) : b.slot v p ∈ b.slots v := by
  cases v with
  | gate g =>
    have e := (h.localPort w).mem_slots
    rw [Port.birth, h.localPort_gate] at e
    exact e
  | print _ =>
    exact mem_slots_print.mpr ⟨p.label, at_print.mp h⟩

lemma AtVertex.slot_inj {q : Port} (hp : b.AtVertex v p) (hq : b.AtVertex v q) (w : b.WF)
    (e : b.slot v p = b.slot v q) : p = q := by
  cases v with
  | gate g =>
    rw [← hp.track_localPort w, ← hq.track_localPort w]
    exact congrArg b.track (Port.ext (hp.localPort_gate.trans hq.localPort_gate.symm) e)
  | print _ =>
    exact w.print_unique p q (at_print.mp hp).printing (at_print.mp hq).printing e

lemma AtVertex.ofSlot_slot (hp : b.AtVertex v p) (w : b.WF) :
    b.ofSlot v (b.slot v p) = p := by
  have h : let q := b.ofSlot v (b.slot v p); b.AtVertex v q ∧ b.slot v q = b.slot v p :=
    Classical.epsilon_spec (p := fun q => b.AtVertex v q ∧ b.slot v q = b.slot v p)
      ⟨p, hp, rfl⟩
  exact h.1.slot_inj hp w h.2

lemma WF.ofSlot (w : b.WF) (n : b.NoLoop) (hv : b.HasVertex v) (ha : a ∈ b.slots v) :
    b.AtVertex v (b.ofSlot v a) ∧ b.slot v (b.ofSlot v a) = a := by
  apply Classical.epsilon_spec (p := fun q => b.AtVertex v q ∧ b.slot v q = a)
  cases v with
  | gate g =>
    have h := hasPort_slot hv ha
    exact ⟨_, h.track w, h.slot_track w n⟩
  | print _ =>
    obtain ⟨_, hp⟩ := mem_slots_print.mp ha
    exact ⟨_, at_print.mpr hp, rfl⟩

lemma HasPort.ofSlot (h : b.HasPort p) (w : b.WF) (n : b.NoLoop) :
    b.ofSlot p.birth p.label = b.track p := by
  rw [← h.slot_track w n]; exact (h.track w).ofSlot_slot w

lemma HasOut.ofSlot (h : b.HasOut p) (w : b.WF) : b.ofSlot p.birth p.label = p := by
  rw [← b.slot_birth]; exact h.at_birth.ofSlot_slot w

lemma HasIn.ofSlot (h : b.HasIn p) (w : b.WF) (n : b.NoLoop) :
    b.ofSlot p.birth p.label = b.src p := by
  rw [h.port.ofSlot w n, h.track w]

lemma WF.card_slots_le (w : b.WF) (n : b.NoLoop) (hv : b.HasVertex v) :
    (b.slots v).card ≤ b.outputs.card := by
  refine le_trans (card_le_card (t := b.outputs.image (b.slot v)) ?_) card_image_le
  intro a ha
  have s := w.ofSlot n hv ha
  exact mem_image.mpr ⟨_, mem_outputs.mpr s.1.out, s.2⟩

def slotIns (b : Board) : Vertex → Finset Addr
  | .gate g => (b.node g).ins
  | .print i => b.slots (.print i)

def slotOuts (b : Board) : Vertex → Finset Addr
  | .gate g => (b.node g).outs
  | .print _ => ∅

lemma slots_eq (b : Board) (v : Vertex) : b.slots v = b.slotIns v ∪ b.slotOuts v := by
  cases v
  · rfl
  · simp [slotIns, slotOuts]

end Board

namespace Far

variable {C : Book} {q r : Charge} {w : Word} {n : ℤ}

lemma Book.WF.recipe (h : C.WF b) (hv : b.HasVertex v) :
    (C.recipe v).WF (b.slotIns v) (b.slotOuts v) := by
  cases v
  · exact h.gate _ hv
  · exact Recipe.empty_wf (by simp [Board.slotOuts])

namespace Charge

@[simp] lemma flip_lf : flip lf = lf := rfl
@[simp] lemma flip_flip (q : Charge) : q.flip.flip = q := by cases q <;> simp [flip]

@[simp] lemma length_flip (q : Charge) : q.flip.length = q.length := by
  cases q <;> simp [flip, length]

@[simp] lemma atVertex_flip : q.flip.AtVertex b v ↔ q.AtVertex b v := by cases q <;> rfl

@[simp] lemma word_flip (q : Charge) (b : Board) (v : Vertex) :
    q.flip.word b v = -q.word b v := by
  cases q <;> simp [flip, word]

lemma Valid.flip (hq : q.Valid b C) : q.flip.Valid b C := by
  cases q
  · exact hq
  · exact ⟨hq.1, neg_ne_zero.mpr hq.2⟩
  · obtain ⟨hv, hw, e, hm⟩ := hq
    exact ⟨hv, support_neg hw, by rw [Recipe.proj_neg, e], hm.neg⟩

@[simp] lemma valid_flip : q.flip.Valid b C ↔ q.Valid b C :=
  ⟨fun h => by simpa only [flip_flip] using h.flip, Valid.flip⟩

@[simp] lemma harmonic_zero (p : Port) : harmonic p 0 = lf := rfl

@[simp] lemma flip_harmonic (p : Port) (n : ℤ) :
    (harmonic p n).flip = harmonic p (-n) := by
  by_cases h : n = 0
  · subst n; rfl
  · simp [harmonic, h, flip]

@[simp] lemma length_harmonic (p : Port) (n : ℤ) :
    (harmonic p n).length = n.natAbs := by
  rw [harmonic]; split
  · subst n; rfl
  · rfl

@[simp] lemma word_harmonic (b : Board) (v : Vertex) (p : Port) (n : ℤ) :
    (harmonic p n).word b v = single (b.slot v p) n := by
  rw [harmonic]; split
  · subst n; simp [word]
  · rfl

lemma valid_harmonic (hp : b.HasOut p) : (harmonic p n).Valid b C := by
  rw [harmonic]; split
  · trivial
  next h => exact ⟨hp, h⟩

lemma atVertex_harmonic (hp : b.AtVertex v p) : (harmonic p n).AtVertex b v := by
  rw [harmonic]; split
  · trivial
  · exact hp

lemma mass_word (q : Charge) (b : Board) (v : Vertex) :
    mass (q.word b v) = q.length := by cases q <;> simp [word, length]

lemma Valid.support_word (hq : q.Valid b C) (hb : b.WF) (h : q.AtVertex b v) :
    (q.word b v).support ⊆ b.slots v := by
  cases q
  · exact support_zero _
  · exact support_single (Board.AtVertex.slot_mem h hb)
  · cases h; exact hq.2.1

lemma Valid.length_zero (hq : q.Valid b C) (e : q.length = 0) : q = lf := by
  cases q with
  | lf => rfl
  | harm p n => exact (hq.2 (Int.natAbs_eq_zero.mp e)).elim
  | mixed v w =>
    exact (hq.2.2.2 [] 0 (by rw [mass_eq_zero.mp e, Finsupp.single_zero])).elim

end Charge

open Charge

namespace Book.WF
variable (h : C.WF b) (hv : b.HasVertex v)
include h hv

lemma length_le (hq : q.Valid b C) (qv : q.AtVertex b v) :
    q.length ≤ mass ((C.recipe v).proj (q.word b v)) := by
  cases q
  · exact Nat.zero_le _
  · exact (h.recipe hv).single_le ..
  · cases qv
    rw [word, hq.2.2.1]
    exact le_rfl

lemma eq_lf (hq : q.Valid b C) (qv : q.AtVertex b v)
    (e : (C.recipe v).proj (q.word b v) = 0) : q = lf := by
  have hn := h.length_le hv hq qv
  rw [e, mass_zero] at hn
  exact hq.length_zero (Nat.eq_zero_of_le_zero hn)

lemma word_unique (hq : q.Valid b C) (qv : q.AtVertex b v)
    (hr : r.Valid b C) (rv : r.AtVertex b v)
    (e : (C.recipe v).proj (q.word b v) = (C.recipe v).proj (r.word b v)) : q = r := by
  rcases q with _ | ⟨p, n⟩ | ⟨_, w⟩
  · exact (h.eq_lf hv hr rv (by rw [← e, word, Recipe.proj_zero])).symm
  · cases r with
    | lf => exact h.eq_lf hv hq qv (by rw [e, word, Recipe.proj_zero])
    | harm p' n' =>
      rw [word, word] at e
      obtain ⟨en, es⟩ := (h.recipe hv).single_unique e
      rw [Board.AtVertex.slot_inj qv rv h.toWF (es hq.2), en]
    | mixed _ _ =>
      cases rv
      rw [word, word] at e
      exact (hr.2.2.2 _ _ e.symm).elim
  · cases qv
    cases r with
    | lf => exact h.eq_lf hv hq rfl (by rw [e, word, Recipe.proj_zero])
    | harm p n =>
      rw [word, word] at e
      exact (hq.2.2.2 _ _ e).elim
    | mixed _ _ =>
      cases rv
      rw [word, word, hq.2.2.1, hr.2.2.1] at e
      rw [e]

lemma ofWord_spec (hw : w.support ⊆ b.slots v) :
    (ofWord b C v w).Valid b C ∧ (ofWord b C v w).AtVertex b v ∧
    (C.recipe v).proj ((ofWord b C v w).word b v) = (C.recipe v).proj w := by
  apply Classical.epsilon_spec (p := fun q : Charge => q.Valid b C ∧ q.AtVertex b v ∧
    (C.recipe v).proj (q.word b v) = (C.recipe v).proj w)
  have r := h.recipe hv
  rw [Board.slots_eq] at hw
  by_cases hm : (C.recipe v).Mixed w
  · refine ⟨mixed v _, ⟨hv, ?_, r.proj_proj w, r.mixed_proj hm⟩, rfl, r.proj_proj w⟩
    rw [Board.slots_eq]
    exact r.support_proj hw
  · obtain ⟨a, n, e⟩ := (C.recipe v).not_mixed.mp hm
    by_cases hn : n = 0
    · exact ⟨lf, trivial, trivial, by rw [word, e, hn, Finsupp.single_zero]⟩
    have ha := r.single_mem hw hn e
    rw [← Board.slots_eq] at ha
    obtain ⟨hp, ep⟩ := h.toWF.ofSlot h.noLoop hv ha
    exact ⟨harm _ n, ⟨hp.out, hn⟩, hp, by rw [word, ep, e]⟩

lemma length_ofWord (hw : w.support ⊆ b.slots v) :
    (ofWord b C v w).length ≤ 6 * mass w := by
  obtain ⟨hq, qv, e⟩ := h.ofWord_spec hv hw
  apply (h.length_le hv hq qv).trans
  rw [e]
  exact (h.recipe hv).mass_proj w

lemma ofWord_eq (hw : w.support ⊆ b.slots v)
    (hq : q.Valid b C) (qv : q.AtVertex b v)
    (e : (C.recipe v).proj w = (C.recipe v).proj (q.word b v)) :
    ofWord b C v w = q := by
  obtain ⟨hr, rv, e'⟩ := h.ofWord_spec hv hw
  exact h.word_unique hv hr rv hq qv (e'.trans e)

lemma ofWord_word (hq : q.Valid b C) (qv : q.AtVertex b v) :
    ofWord b C v (q.word b v) = q :=
  h.ofWord_eq hv (hq.support_word h.toWF qv) hq qv rfl

lemma ofWord_slot (hp : b.AtVertex v p) (n : ℤ) :
    ofWord b C v (single (b.slot v p) n) = harmonic p n := by
  rw [← word_harmonic]
  exact h.ofWord_word hv (valid_harmonic hp.out) (atVertex_harmonic hp)

lemma ofWord_single (ha : a ∈ b.slots v) (n : ℤ) :
    ofWord b C v (single a n) = harmonic (b.ofSlot v a) n := by
  obtain ⟨hp, e⟩ := h.toWF.ofSlot h.noLoop hv ha
  rw [← h.ofWord_slot hv hp n, e]

lemma ofWord_mixed (hw : w.support ⊆ b.slots v) (hm : (C.recipe v).Mixed w) :
    ofWord b C v w = mixed v ((C.recipe v).proj w) := by
  have r := h.recipe hv
  refine h.ofWord_eq hv hw ⟨hv, ?_, r.proj_proj w, r.mixed_proj hm⟩ rfl (r.proj_proj w).symm
  rw [Board.slots_eq] at hw ⊢
  exact r.support_proj hw

lemma ofWord_congr {z : Word} (hw : w.support ⊆ b.slots v) (hz : z.support ⊆ b.slots v)
    (e : (C.recipe v).proj w = (C.recipe v).proj z) :
    ofWord b C v w = ofWord b C v z := by
  obtain ⟨hq, qv, eq⟩ := h.ofWord_spec hv hz
  exact h.ofWord_eq hv hw hq qv (e.trans eq.symm)

lemma ofWord_neg (hw : w.support ⊆ b.slots v) :
    ofWord b C v (-w) = (ofWord b C v w).flip := by
  obtain ⟨hq, qv, eq⟩ := h.ofWord_spec hv hw
  apply h.ofWord_eq hv (support_neg hw) hq.flip (atVertex_flip.mpr qv)
  rw [word_flip, Recipe.proj_neg, Recipe.proj_neg, eq]

lemma ofWord_zero : ofWord b C v 0 = lf :=
  h.ofWord_word hv (q := lf) trivial trivial

end Book.WF

lemma Charge.Valid.exists_vertex (hq : q.Valid b C) :
    ∃ v, b.HasVertex v ∧ q.AtVertex b v := by
  cases q with
  | lf => exact ⟨.print false, trivial, trivial⟩
  | harm p n => exact ⟨p.birth, hq.1.1, hq.1.at_birth⟩
  | mixed v _ => exact ⟨v, hq.1, rfl⟩

namespace Charge

/-- All valid charges up to a length bound. -/
def bank (b : Board) (C : Book) (n : ℕ) : Finset Charge := by
  classical
  let hs := image₂ harm b.outputs (Icc (-(n : ℤ)) n)
  let ms := b.vertices.biUnion fun v => (words (b.slots v) n).image (mixed v)
  exact (insert lf (hs ∪ ms)).filter (fun q => q.Valid b C ∧ q.length ≤ n)

lemma mem_bank {n : ℕ} : q ∈ bank b C n ↔ q.Valid b C ∧ q.length ≤ n := by
  classical
  unfold bank; dsimp only
  rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨hq, hl⟩
  cases q with
  | lf => exact mem_insert_self ..
  | harm p m =>
    rw [length] at hl
    exact mem_insert_of_mem (mem_union_left _ (mem_image₂.mpr
      ⟨_, Board.mem_outputs.mpr hq.1, _, mem_Icc.mpr (by omega), rfl⟩))
  | mixed v w =>
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨v, Board.mem_vertices.mpr hq.1,
        mem_image.mpr ⟨w, mem_words hq.2.1 hl, rfl⟩⟩))

lemma card_bank_le (h : C.WF b) (n : ℕ) :
    (bank b C n).card ≤ b.vertices.card * (b.outputs.card * 2 + 1) ^ n := by
  let f (v : Vertex) := (words (b.slots v) n).image (ofWord b C v)
  have hs : bank b C n ⊆ b.vertices.biUnion f := by
    intro q hq
    obtain ⟨hq, hl⟩ := mem_bank.mp hq
    obtain ⟨v, hv, qv⟩ := hq.exists_vertex
    refine mem_biUnion.mpr ⟨v, Board.mem_vertices.mpr hv,
      mem_image.mpr ⟨_, mem_words (hq.support_word h.toWF qv) ?_,
        h.ofWord_word hv hq qv⟩⟩
    rwa [mass_word]
  refine (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro v hv
  apply card_image_le.trans
  refine (card_words ..).trans (Nat.pow_le_pow_left ?_ _)
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (h.toWF.card_slots_le h.noLoop (Board.mem_vertices.mp hv))

end Charge
end Far

/-! ## Case splitting in the ultrapower -/

theorem split_vertex (v : ℋ Vertex) :
    (∃ g : ℋ Addr, Ev (v = .gate g)) ∨ ∃ l : ℋ Bool, Ev (v = .print l) := by
  have t : Ev ((∃ g, v = .gate g) ∨ ∃ l, v = .print l) := by
    evt []; cases v <;> simp
  simpa only [Ev.or_iff, Ev.exists_iff] using t

theorem split_charge (q : ℋ Far.Charge) :
    Ev (q = .lf) ∨ (∃ (p : ℋ Port) (n : ℋ ℤ), Ev (q = .harm p n)) ∨
    ∃ (v : ℋ Vertex) (w : ℋ Far.Word), Ev (q = .mixed v w) := by
  have t : Ev (q = .lf ∨ (∃ p n, q = .harm p n) ∨ (∃ v w, q = .mixed v w)) := by
    evt []; cases q <;> simp
  simpa only [Ev.or_iff, Ev.exists_iff] using t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
