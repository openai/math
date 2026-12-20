module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Pulse
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.PiecePrice

/-!
# Making prescribed row-ledgers
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan Dusk OAI.NumberTheory.RankCircuits Filter Witt

variable {p : Nat.Primes} {α : Type} {D : TPM.Deck E}

/-- A prescribed family of ledgers is realizable by bounded lines. -/
structure Make (D : TPM.Deck E) (c : ℝ) (s : Tilt → Base → Ledger D.S p α) : Prop where
  has : ∃ x : Line p α, x.Bound c ∧ ∀ ι q, x.bill D ι q = s ι q

namespace Make

variable {c : ℝ} {s t : Tilt → Base → Ledger D.S p α}

lemma mono (h : Make D c s) {d} (hb : c ≤ d) : Make D d s := by
  obtain ⟨x,b,v⟩ := h.has
  exact ⟨x,b.mono hb,v⟩

lemma eq (h : Make D c s) (e : ∀ ι q, s ι q = t ι q) : Make D c t :=
  (show s = t by funext; exact e _ _) ▸ h

lemma add (h : Make D c s) (j : Make D c t) :
    Make D c (fun ι q => s ι q + t ι q) := by
  obtain ⟨x,b,v⟩ := h.has
  obtain ⟨y,d,w⟩ := j.has
  refine ⟨_,b.prod d,fun ι q => ?_⟩
  rw [Line.bill_prod,v,w]

lemma cash (h : Make D c s) (b : ℝ) : Make D c (fun ι q => s ι q + cash b) := by
  obtain ⟨x,a,v⟩ := h.has
  refine ⟨_,a.bonus b,fun ι q => ?_⟩
  rw [Line.bill_bonus,v]

lemma copies (h : Make D c s) (I : Type) [Fintype I] :
    Make D c (fun ι q => repeatBy I (s ι q)) := by
  obtain ⟨x,b,v⟩ := h.has
  refine ⟨_,b.copies,fun ι q => ?_⟩
  rw [Line.bill_copies,v]

variable [Finite α] [Nonempty α]

lemma stamp {β : Type} (hc : 0 ≤ c) (f : α → β) :
    Make D c (fun _ q => stamp D.S p (D.frm.site q) f) := by
  refine ⟨_,(Line.bound_wire (s:=0) (by simpa)).preimage (Set.rangeFactorization f),fun ι q => ?_⟩
  rw [Line.bill_preimage, Line.bill_wire, zero_smul, add_zero, pre_stamp]
  exact stamp_congr D.S p _ (fun _ _ => Subtype.ext_iff)

lemma tent [RealizeAPI] (f : α → Ainf p) (k : ℕ) {a b}
    (ha : 0 < a) (hb : a < b) (hc : 0 < c) :
    Make D c (fun ι q => digit D.frm q f k (up ι (tent a b c))) := by
  obtain ⟨x,count,foot,works⟩ := realize f k ha hb hc 1
  refine (stamp hc.le f).add
    (t := fun ι q => flown D.frm x q (r ι) 1) ?_ |>.eq ?_
  · have fs (u) : (x u).loc.supp.Finite :=
      (((Set.finite_singleton _).insert _).insert _).subset (foot _)
    refine ⟨fun u => Flight.ofCountable (x u) (fs _), ?_, ?_⟩
    · intro u z hz
      rcases foot u hz with h|h|h
      · simpa [h] using hc.le
      · rw [h, abs_of_pos hc]
      · rw [Set.mem_singleton_iff.mp h, abs_neg, abs_of_pos hc]
    · intro ι q
      simp only [flown, one_mul]
      rfl
  · intro ι q
    simpa only [one_mul] using! works D.frm q _ (norm_r ι) 1 ⟨zero_le_one,le_rfl⟩

variable [RealizeAPI] [Dusk.DigitAPI] [Density]

lemma digit (f : α → Ainf p) (k : ℕ) (hc : 0 ≤ c) {g} (h : Pulse c g) :
    Make D c (fun ι q => digit D.frm q f k (up ι g)) := by
  induction h with
  | zero => exact (stamp hc f).eq (fun _ _ => ((digitLaw D.frm).zero _ f k).symm)
  | tent a b s => exact tent _ _ a b s
  | max p q i j =>
    exact (i.add j).eq fun _ _ =>
      (digitLaw D.frm).join _ _ _ (p.radial.licit _) (q.radial.licit _)

variable {G : Type} [AddCommGroup G]

lemma ask (f : α → G) (hc : 0 ≤ c) {l : Piece p G} (h : ∀ r ∈ l, Pulse c r.2) :
    Make D c (fun ι q => ask D.frm q f (l.raise ι)) := by
  induction l with
  | nil => exact (stamp hc f).eq fun _ _ => (ask_nil ..).symm
  | cons r l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine ((digit (r.1.val ∘ f) r.1.k hc a).add (ih b)).eq (fun ι q => ?_)
    exact (ask_cons D.frm q f (r.1, up ι r.2) _).symm

lemma uniform (f : α → G) (rs : List (Row p G)) (hc : 0 ≤ c) {g} (h : Pulse c g) :
    Make D c (fun ι q => Dusk.ask D.frm q f (Folio.uniform rs (up ι g))) := by
  refine (ask f hc (l := Folio.uniform rs g) ?_).eq (fun ι q => ?_)
  · intro _ hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact h
  simp only [Piece.raise, Folio.pull, Folio.uniform, List.map_map]
  rfl

lemma ticket [Finite G] (hc : 0 ≤ c) {l : Piece p G} (h : ∀ r ∈ l, Pulse c r.2) :
    Make D c (l.ticket D) :=
  (ask id hc h).cash _

end Make

lemma make_vox {A : Rows ℕ} {s : ∀ n, Tilt → Base → Ledger D.S p (A n)}
    (h : ∀ᶠ n in Tape.limFilter, Make D ((Tape.n n : ℝ)^5) (s n)) :
    ∃ x : Vox p A, x.Close ∧ ∀ᶠ n in Tape.limFilter, ∀ ι q, x.bill D n ι q = s n ι q := by
  classical
  let x : Vox p A := fun n =>
    if h : Make D ((Tape.n n : ℝ)^5) (s n) then h.has.choose else Vox.origin p A n
  refine ⟨x,h.mono ?_,h.mono ?_⟩
  · intro n hn; simp only [x,dite_eq_left hn]; exact hn.has.choose_spec.1
  · intro n hn; simp only [Vox.bill,x,dite_eq_left hn]; exact hn.has.choose_spec.2

end OAI.NumberTheory.BSD.RADCOM.Rays
