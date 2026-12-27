module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Build

/-! # Fine partitions of relay paths -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open Relay

/-- Fine bin at every vertex (over-partitioning is okay since we
only bound log complexity). -/
abbrev Ticket (P : Config) (c : Room) := c.I → Bin P

variable {P : Config} {m c d : Room} {t u : Times}

namespace Ticket

variable (b : Ticket P c)

def window : Set Times :=
  zone P c ∩ {t | ∀ i : c.I, t i - t c.r ∈ (b i).cell}

lemma rect : RectSector c.I b.window := by
  apply (rect_zone P c).inter
  rw [_root_.Set.ofPred_forall]
  simpa using (RectSector.biInter (A := Finset.univ)
    (f := fun i : c.I => {t : Times | t i - t c.r ∈ (b i).cell})
    (fun i _ => RectSector.Ico i.2 c.mem ..))

lemma biUnion (P : Config) (c : Room) :
    ⋃ b ∈ (Finset.univ : Finset (Ticket P c)), b.window = zone P c := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · rintro ⟨_,h⟩; exact h.1
  · intro ht
    choose b hb using fun i : c.I => Bin.cover (offset ht _ i.2)
    exact ⟨b,ht,hb⟩

lemma disjoint {a b : Ticket P c} (ne : a ≠ b) : Disjoint a.window b.window :=
  Set.disjoint_left.mpr fun _ ha hb => ne (funext fun i => Bin.cell_unique (ha.2 i) (hb.2 i))

def cut : Relay.Step c c := .cut _ b.rect.isSector

lemma after (h : b.cut.Fits (lim P) t u) : u ∈ b.window :=
  (b.rect.isSector.congr_mem (x := t)
    (fun i hi j hj => by rw [h.agree i hi hi, h.agree j hj hj])).mp h.allow

lemma card_le (P : Config) {N : ℕ} (h : c.I ⊆ Finset.range N) :
    Fintype.card (Ticket P c) ≤ 2 ^ (count P * N) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_mul]
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := count P)).le _).trans
  exact Nat.pow_le_pow_right (by positivity) (by simpa using Finset.card_le_card h)

end Ticket


/-- Path ending in a fine cut. -/
structure End (P : Config) (m c : Room) where
  body : Path m c
  ticket : Ticket P c

namespace End
variable (q : End P m c)

def path : Path m c := q.body.snoc q.ticket.cut

lemma last (h : Fits (lim P) q.path t u) : u ∈ q.ticket.window := by
  obtain ⟨_,_,hc⟩ := (fits_snoc ..).mp h
  exact q.ticket.after hc

def start (b : Ticket P m) : End P m m := ⟨.nil,b⟩

def snoc (e : Relay.Step c d) (b : Ticket P d) : End P m d :=
  ⟨q.path.snoc e, b⟩

lemma fits_start {b : Ticket P m} (h : Fits (lim P) (start b).path t u) :
    t m.r = u m.r :=
  ((fits_single _).mp h).root_eq

lemma fits_step {e : Relay.Step c d} {b : Ticket P d}
    (h : Fits (lim P) (q.snoc e b).path t u) :
    ∃ v, Fits (lim P) q.path t v ∧ e.Fits (lim P) v u := by
  obtain ⟨w,h',hw⟩ := (fits_snoc ..).mp h
  obtain ⟨v,hp,he⟩ := (fits_snoc ..).mp h'
  exact ⟨v,hp,he.src,hw.dst,fun i hi hj =>
    (he.agree i hi hj).trans (hw.agree i hj hj),he.allow⟩

end End


structure SetOfCopies (P : Config) (m c : Room) where
  Tape : Type
  [finite : Fintype Tape]
  path : Tape → End P m c

attribute [instance] SetOfCopies.finite

def copies (P : Config) : {c : Room} → Path m c → SetOfCopies P m c
  | _, .nil => ⟨Ticket P m, End.start⟩
  | _, .snoc p e =>
    let a := copies P p
    ⟨a.Tape × Ticket P _, fun t => (a.path t.1).snoc e t.2⟩

abbrev Tape (P : Config) (p : Path m c) := (copies P p).Tape

abbrev refinePath (P : Config) (p : Path m c) := (copies P p).path


lemma refine_fits (p : Path m c) (τ : Tape P p)
    (h : Fits (lim P) (refinePath P p τ).path t u) :
    ∃ t', t' m.r = t m.r ∧ Fits (lim P) p t' u := by
  induction p generalizing u with
  | nil =>
    exact ⟨u,(End.fits_start (b := τ) h).symm,.nil h.dst⟩
  | @snoc c d p e ih =>
    change Tape P p × Ticket P d at τ
    change Fits _ ((refinePath P p τ.1).snoc e τ.2).path _ _ at h
    obtain ⟨v,hp,he⟩ := End.fits_step _ h
    obtain ⟨t',eq,h'⟩ := ih _ hp
    exact ⟨t',eq,h'.snoc he⟩

lemma tape_count (P : Config) (p : Path m c) {N : ℕ}
    (h : p.On (fun a => a.I ⊆ Finset.range N)) :
    Fintype.card (Tape P p) ≤ 2 ^ ((p.length+1)*(count P * N)) := by
  induction p with
  | nil => rw [Word.length, zero_add, one_mul]; exact Ticket.card_le P h
  | @snoc c d p e ih =>
    change Fintype.card (Tape P p × Ticket P d) ≤ _
    rw [Word.length, add_mul, one_mul, pow_add, Fintype.card_prod]
    exact Nat.mul_le_mul (ih h.1) (Ticket.card_le P h.2)


open CategoryTheory
variable {C : Type*} [Category* C] [Preadditive C]
variable (R : Ops C)
variable (hz : ∀ c : Room, R.cut c.I (zone P c) = R.root c.I c.r)
include hz

lemma ticket_sum (c : Room) :
    ∑ b : Ticket P c, R.val.step b.cut = R.val.unit c := by
  have g : ∑ b : Ticket P c, R.cut c.I b.window = R.root c.I c.r := by
    rw [← hz, ← Ticket.biUnion]
    exact ((R.proj _).biUnion (fun b _ => b.rect.isSector)
      (fun _ _ _ _ ne => Ticket.disjoint ne)).symm
  simp_rw [Ops.step_eq, Ticket.cut, Ops.atom]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, g, R.root_idem, R.root_idem]
  rfl

lemma refine_eval (p : Path m c) :
    ∑ τ : Tape P p, (refinePath P p τ).path.eval R.val = p.eval R.val := by
  induction p with
  | nil =>
    change (∑ b : Ticket P m, (Word.single b.cut).eval R.val) = _
    simp_rw [Word.eval_single]
    exact ticket_sum R hz m
  | @snoc c d p e ih =>
    change (∑ τ : Tape P p × Ticket P d,
      (((refinePath P p τ.1).path.snoc e).snoc τ.2.cut).eval R.val) = _
    rw [Fintype.sum_prod_type]
    simp only [Word.eval, Category.assoc, ← Preadditive.comp_sum, ticket_sum R hz,
      Word.Val.step_unit, ← Preadditive.sum_comp, ih]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
