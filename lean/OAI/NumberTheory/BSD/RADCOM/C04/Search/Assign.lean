module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Book
import OAI.NumberTheory.HeckeWeil.Money

/-! Assigning candidates to positions; labels; transcripts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {g n k : ℕ} {j : Scale g}

def pop (n k : ℕ) (j : Scale g) (i : Axis g) : ℕ :=
  ⌊(1 - δ k 0.7) * K n j i⌋₊

abbrev Cand (n k : ℕ) (j : Scale g) (i : Axis g) :=
  Fin k ×ₗ Fin (pop n k j i)

structure Assign (n k : ℕ) (j : Scale g) where
  pos : (i : Axis g) → Cand n k j i → Pos n k i
  mono (i) : Monotone (pos i)
  block (i c) : (pos i c).block = (ofLex c).1

abbrev Labels (n k : ℕ) (j : Scale g) :=
  (i : Axis g) → (Cand n k j i ⊕ Pos n k i) ↪ Lab n i

def Labels.perm (l : Labels n k j) (σ : Perms g n) : Labels n k j :=
  fun i => (l i).trans (σ i).toEmbedding

namespace EnvJ
variable (h : EnvJ n k j)
include h

lemma pop_lo (i) :
    (1 - δ k 0.6) * K n j i ≤ pop n k j i := by
  unfold pop
  apply le_trans _ (Nat.sub_one_lt_floor _).le
  have e : δ k 0.7 * K n j i + 1 ≤ δ k 0.6 * K n j i := by money only [h.rich, h.K_lo i]
  linear_combination e

lemma pop_cap (i) :
    (pop n k j i : ℝ) ≤ (1 - δ k 0.7) * K n j i :=
  Nat.floor_le (by money only [h.big, K_pos h.pos j i])

lemma pop_hi (i) : (pop n k j i : ℝ) ≤ K n j i :=
  (h.pop_cap i).trans (mul_le_of_le_one_left (K_pos h.pos j i).le (by money only [h.big]))

lemma pop_pos (i) : 0 < pop n k j i := by
  money only [h.pop_lo i, h.big, K_pos h.pos j i]

lemma labels : Nonempty (Labels n k j) := by
  apply Classical.nonempty_pi.mpr
  intro i
  apply Function.Embedding.nonempty_of_card_le
  unfold Cand Lab
  rw [Fintype.card_sum, Fintype.card_lex, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  money only [h.bank, h.ratio_lo i, h.K_lo i, h.pos_size i, h.pop_hi i]

end EnvJ

lemma seat_order {α : Type*} [Fintype α] [LinearOrder α] (w : α → ℕ)
    {m} (h : m ≤ ∑ x, w x) :
    ∃ f : Fin m ↪o (α ×ₗ ℕ), ∀ i, (ofLex (f i)).2 < w (ofLex (f i)).1 := by
  let embed : ((x : α) × Fin (w x)) ↪ (α ×ₗ ℕ) :=
    ⟨fun p => toLex (p.1, p.2), by
      rintro ⟨x,i⟩ ⟨y,j⟩ e
      obtain ⟨(rfl : x = y), z⟩ := Prod.mk.inj (toLex.injective e)
      rw [show i = j from Fin.ext z]⟩
  let s := Finset.univ.map embed
  have le : m ≤ s.card := by simpa [s, Fintype.card_sigma] using h
  refine ⟨(Fin.castLEOrderEmb le).trans (s.orderEmbOfFin rfl), fun i => ?_⟩
  obtain ⟨p, -, e⟩ := Finset.mem_map.mp (s.orderEmbOfFin_mem rfl ((Fin.castLEOrderEmb le) i))
  rw [RelEmbedding.trans_apply, ← e]
  exact p.2.isLt

lemma seat_blocks {α : Type*} [Fintype α] [LinearOrder α] (w : (Fin k ×ₗ α) → ℕ)
    {m} (h : ∀ b, m ≤ ∑ x, w (toLex (b,x))) :
    ∃ a : (Fin k ×ₗ Fin m) → Fin k ×ₗ α,
      Monotone a ∧
      (∀ c, (ofLex (a c)).1 = (ofLex c).1) ∧
      ∀ p, Fintype.card {c // a c = p} ≤ w p := by
  choose f hf using fun b => seat_order _ (h b)
  let t (c : Fin k ×ₗ Fin m) := ofLex (f (ofLex c).1 (ofLex c).2)
  let a (c : Fin k ×ₗ Fin m) := toLex ((ofLex c).1, (t c).1)
  refine ⟨a, ?_, fun c => rfl, fun p => ?_⟩
  · rintro ⟨b,i⟩ ⟨d,j⟩ e
    rcases (Prod.Lex.toLex_le_toLex (x := (b,i)) (y := (d,j))).mp e with lt | ⟨(rfl : b = d), le⟩
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl lt)
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, Prod.Lex.monotone_fst _ _ ((f b).monotone le)⟩)
  · rw [← Fintype.card_fin (w p)]
    apply Fintype.card_le_of_injective (fun c => ⟨(t c.val).2, by rw [← congrArg w c.prop]; exact hf ..⟩)
    rintro ⟨⟨b,i⟩,rfl⟩ ⟨⟨d,j⟩,e⟩ z
    obtain ⟨(rfl : b = d), eq⟩ := Prod.mk.inj (toLex.injective e.symm)
    have ij : i = j := (f b).injective (ofLex.injective (Prod.ext eq (congrArg Fin.val z)))
    subst j; rfl

variable {L : Type 1}

def Assign.Cap (a : Assign n k j) (B : Book L g n k) : Prop :=
  ∀ i p, Fintype.card {c // a.pos i c = p} ≤ seats g n k (B.info i p)

namespace Book.Ok
variable [FlagTheory.{1}] [RankLat L] {B : Book L g n k} {f} (ok : B.Ok j f)
  (h : EnvJ n k j)
include ok

lemma trial {a : Assign n k j} (cap : a.Cap B) (i c) :
    Trial g n (B.info i (a.pos i c)) :=
  Trial.of_seats (ok.upper ..) <|
    (Fintype.card_pos_iff.mpr ⟨⟨c,rfl⟩⟩).trans_le (cap i (a.pos i c))

include h

lemma seat_count (i b) :
    pop n k j i ≤ ∑ d, seats g n k (B.info i (.atDesk b d)) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  refine le_trans (h.pop_cap i) <| le_trans ?_ (Finset.sum_le_sum fun d _ => h.seats_lo _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left (ok.lower i b)
    (by money only [h.big])) le_rfl)
  have slack :
      2 * δ k 0.9 * K n j i + (Fintype.card (Desk n k i) : ℝ) * T g n ^ (1.6 : ℝ) ≤
        δ k 0.7 * K n j i := by money only [h.rich, h.K_lo i, h.desk_size i]
  have nn : 0 ≤ δ k 0.9 ^ 2 * K n j i := mul_nonneg (sq_nonneg _) (K_pos h.pos j i).le
  have inv : η k * k = 1 := by money only [h.big]
  linear_combination slack + nn - (1 - δ k 0.9)^2 * K n j i * inv

lemma assign : ∃ a : Assign n k j, a.Cap B := by
  choose pos mono block cap using fun i => seat_blocks
    (fun p => seats g n k (B.info i p)) (ok.seat_count h i)
  exact ⟨⟨pos,mono,block⟩, cap⟩

end Book.Ok

abbrev Select (n k : ℕ) (j : Scale g) :=
  (Bin n × Blocks g k) × ((i : Axis g) → Fin (pop n k j i))

namespace Select
variable (s : Select n k j)

def win (i : Axis g) : Cand n k j i := toLex (s.1.2 i, s.2 i)

/-- Candidates tried without selection. -/
abbrev Lost := (i : Axis g) × {c // c < s.win i}

abbrev Time := s.Lost → Duration g n

lemma lost_card (h : EnvJ n k j) :
    (Fintype.card s.Lost : ℝ) ≤ T g n ^ 6 := by
  obtain ⟨l⟩ := h.labels
  apply le_trans (card_sigma (c := T g n ^ 3) ?_)
  · unfold OAI.NumberTheory.BSD.RADCOM.Find.Axis; rw [Fintype.card_fin]; money only [h.bank]
  · intro i
    have le := Fintype.card_le_of_injective
      (fun c : {c // c < s.win i} => l i (.inl c.val))
      ((l i).injective.comp (Sum.inl_injective.comp Subtype.val_injective))
    unfold Lab at le; rw [Fintype.card_fin] at le
    exact (Nat.cast_le.mpr le).trans (h.cnt_hi i)

variable (a : Assign n k j)

def pool (i : Axis g) (p : Pos n k i) : Finset s.Lost :=
  (Finset.univ.filter (fun c : {c // c < s.win i} => a.pos i c.val = p)).map
    ⟨Sigma.mk i, by intro c d e; exact eq_of_heq (Sigma.mk.inj e).2⟩

def Fit (t : s.Time) : Prop :=
  ∀ i p, horizon g n + ∑ c ∈ s.pool a i p, (t c).val ≤ sizeN g n

instance (t : s.Time) : Decidable (s.Fit a t) :=
  by unfold Fit; infer_instance

lemma pool_card (i p) : (s.pool a i p).card ≤ Fintype.card {c // a.pos i c = p} := by
  unfold pool
  rw [Finset.card_map, ← Fintype.card_coe]
  apply Fintype.card_le_of_injective
    (fun c => ⟨c.val.val, (Finset.mem_filter.mp c.property).2⟩)
  intro c d e
  exact Subtype.ext (Subtype.ext (Subtype.mk.inj e))

variable (B : Book L g n k)

def info (d : s.Lost) := B.info d.fst (a.pos d.fst d.snd.val)

def prob (t : s.Time) : ℝ := Load.mass k (s.info a B) t

lemma total_prob [FlagTheory.{1}] [RankLat L] {f} (ok : B.Ok j f)
    (cap : a.Cap B) (h : EnvJ n k j) :
    (∑ t : Subtype (s.Fit a), s.prob a B t.val) ∈ Set.Icc (1 - η k) 1 := by
  have tr d : Trial g n (s.info a B d) := ok.trial cap _ _
  refine ⟨Load.fit tr h.toEnv (s.lost_card h) h.addr_size
    (fun p => s.pool a p.1 p.2) (fun p => B.info p.1 p.2) ?_
    (fun p => (s.pool_card a p.1 p.2).trans (cap _ _)) (s.Fit a)
    (fun _ e i p => e ⟨i,p⟩), Load.mass_hi tr k _⟩
  rintro ⟨i,p⟩ d hd
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hd
  exact congrArg (B.info i) (Finset.mem_filter.mp hc).2

end Select

/-- Transcript: selection and fitting times. -/
abbrev Log (a : Assign n k j) := (s : Select n k j) × Subtype (s.Fit a)

namespace Log

variable {a : Assign n k j} (u : Log a)

abbrev Lost := u.1.Lost
abbrev win := u.1.win
abbrev time := u.2.val
abbrev bin := u.1.1.1
abbrev block := u.1.1.2
abbrev Trials := Bid g u.Lost

/-- Zero if not attempted; otherwise the outcome (rejection duration,
or horizon+1 for selected). -/
def signal (i : Axis g) (c : Cand n k j i) : ℕ :=
  if h : c < u.win i then (u.time ⟨i,c,h⟩).val
  else if c = u.win i then horizon g n + 1 else 0

lemma signal_loss {i c} (h : c < u.win i) : u.signal i c = (u.time ⟨i,c,h⟩).val :=
  dite_eq_left h

lemma signal_win (i) : u.signal i (u.win i) = horizon g n + 1 := by simp [signal]

lemma signal_after {i c} (h : u.win i < c) : u.signal i c = 0 := by
  rw [signal, dite_eq_right h.not_gt, ite_eq_right h.ne']

lemma pass_iff (i c) : horizon g n < u.signal i c ↔ c = u.win i := by
  rcases lt_trichotomy c (u.win i) with lt|rfl|gt
  · rw [u.signal_loss lt]
    exact iff_of_false (tick_le (u.time _).prop).not_gt lt.ne
  · simp [signal_win]
  · rw [u.signal_after gt]; exact iff_of_false (Nat.not_lt_zero _) gt.ne'

lemma win_eq (v : Log a) (i) (e : u.signal i = v.signal i) :
    u.win i = v.win i :=
  (v.pass_iff _ _).mp (by rw [← e, signal_win]; omega)

lemma ext (v : Log a) (e : u.signal = v.signal) (b : u.bin = v.bin) : u = v := by
  have w i := u.win_eq v i (congrFun e i)
  have sel : u.1 = v.1 := Prod.ext (Prod.ext b (funext fun i =>
    congrArg (fun c => (ofLex c).1) (w i))) (funext fun i =>
    congrArg (fun c => (ofLex c).2) (w i))
  obtain ⟨s,t⟩ := u
  obtain ⟨s',t'⟩ := v
  obtain rfl : s = s' := sel
  congr 1
  apply Subtype.ext
  funext d
  obtain ⟨i,c,h⟩ := d
  exact Subtype.ext (((signal_loss (a := a) ⟨s,t⟩ h).symm.trans
    (congrFun (congrFun e i) c)).trans (signal_loss ⟨s,t'⟩ h))

/-- Candidate for this bid. -/
def who : u.Trials → (i : Axis g) × Cand n k j i
  | .inl i => ⟨i,u.win i⟩
  | .inr ⟨i,c⟩ => ⟨i,c.val⟩

lemma who_inj : Function.Injective u.who := by
  rintro (i|⟨i,c,h⟩) (i'|⟨i',c',h'⟩) e <;> cases e
  · rfl
  · exact (lt_irrefl _ h').elim
  · exact (lt_irrefl _ h).elim
  · rfl

lemma tried (i c) (le : c ≤ u.win i) : ∃ d, u.who d = ⟨i,c⟩ := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr ⟨i,c,lt⟩, rfl⟩

lemma who_signal (d) :
    u.signal (u.who d).1 (u.who d).2 = outcome u.time d := by
  rcases d with i | ⟨i,c,h⟩
  · exact u.signal_win i
  · exact u.signal_loss h

/-- Used tick. -/
def Used (i : Axis g) (c : Cand n k j i) (q : ℕ) : Prop :=
  q ∈ ticks (horizon g n) ∧ q ≤ u.signal i c

lemma used (d q) (hq : q ∈ ticks (span u.time d)) :
    u.Used (u.who d).1 (u.who d).2 q := by
  unfold Used
  rw [who_signal]
  rcases d with i | c
  · exact ⟨hq,(tick_le hq).trans (Nat.le_succ _)⟩
  · exact ⟨ticks_mono (tick_le (u.time c).prop) hq, tick_le hq⟩

lemma Used.le {u : Log a} {i c q} (h : u.Used i c q) : c ≤ u.win i := by
  by_contra! gt
  exact (tick_pos h.1).not_ge (h.2.trans_eq (u.signal_after gt))

end Log
end OAI.NumberTheory.BSD.RADCOM.Find.Search
