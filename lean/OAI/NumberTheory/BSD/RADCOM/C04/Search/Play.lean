module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Assign

/-! Playing a book on the factors, according to transcript.
Tree property expresses that the observations suffice to identify
outcomes and queries adaptively.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

variable {g n k : ℕ} {j : Scale g} {a : Assign n k j}

namespace Log
variable (u : Log a)

/-- Ticks used so far at this position (when trying c). -/
def offset (i : Axis g) (c : Cand n k j i) : ℕ :=
  ∑ d ∈ Finset.univ.filter (fun d => d < c ∧ a.pos i d = a.pos i c), u.signal i d

def send (i : Axis g) (c : Cand n k j i) (q : ℕ) : Factor g n :=
  Fin.ofNat _ (u.offset i c + q - 1)

lemma offset_bound {i c} (le : c ≤ u.win i) :
    horizon g n + u.offset i c ≤ sizeN g n := by
  apply le_trans _ (u.2.property i (a.pos i c))
  apply Nat.add_le_add_left
  unfold offset Select.pool
  rw [Finset.sum_map]
  let s := Finset.univ.filter (fun d : {d // d < u.win i} => a.pos i d.val = a.pos i c)
  calc
    _ ≤ ∑ d ∈ s.map (Function.Embedding.subtype _), u.signal i d :=
      Finset.sum_le_sum_of_subset fun d hd =>
        let h := (Finset.mem_filter.mp hd).2
        Finset.mem_map.mpr ⟨⟨d,h.1.trans_le le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩, rfl⟩
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun d _ => u.signal_loss d.prop

lemma offset_step {i c d} (lt : c < d) (e : a.pos i c = a.pos i d) :
    u.offset i c + u.signal i c ≤ u.offset i d := by
  unfold offset
  rw [add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset
    (by simp [lt,e])
    (Finset.monotone_filter_right _ (fun x _ h => ⟨h.1.trans lt, h.2.trans e⟩)))

namespace Used
variable {u} {i c d q t} (h : u.Used i c q)
include h

lemma send_eq : (u.send i c q).val + 1 = u.offset i c + q := by
  have := u.offset_bound h.le
  have := tick_pos h.1
  have := tick_le h.1
  rw [send, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

lemma send_lt (h' : u.Used i d t) (e : a.pos i c = a.pos i d) (lt : c < d) :
    (u.send i c q).val < (u.send i d t).val := by
  rw [← Nat.succ_lt_succ_iff, Nat.succ_eq_add_one, Nat.succ_eq_add_one, h.send_eq, h'.send_eq]
  exact ((Nat.add_le_add_left h.2 _).trans (u.offset_step lt e)).trans_lt
    (Nat.lt_add_of_pos_right (tick_pos h'.1))

lemma unique (h' : u.Used i d t) (e : a.pos i c = a.pos i d)
    (s : u.send i c q = u.send i d t) :
    c = d ∧ q = t := by
  have eq := congrArg Fin.val s
  rcases lt_trichotomy c d with lt|rfl|lt
  · exact ((h.send_lt h' e lt).ne eq).elim
  · refine ⟨rfl, Nat.add_left_cancel (n := u.offset i c) ?_⟩
    rw [← h.send_eq, ← h'.send_eq, s]
  · exact ((h'.send_lt h e.symm lt).ne eq.symm).elim

end Used

/-- Candidate ticking at this position and factor. -/
def Active (x : Factor g n) (i : Axis g) (p : Pos n k i) (c : Cand n k j i) : Prop :=
  a.pos i c = p ∧ ∃ q, u.Used i c q ∧ u.send i c q = x

lemma Active.le {u : Log a} {x i p c} (h : u.Active x i p c) : c ≤ u.win i := by
  obtain ⟨-, q, t, -⟩ := h
  exact t.le

lemma Active.unique {u : Log a} {x i p c d} (h : u.Active x i p c) (h' : u.Active x i p d) : c = d := by
  obtain ⟨rfl, q, t, rfl⟩ := h
  obtain ⟨e, q', t', s⟩ := h'
  exact (t.unique t' e.symm s.symm).1

/-- Occupying the extra role. -/
def Occupy (x : Factor g n) (i : Axis g) (p : Pos n k i) (c : Cand n k j i) : Prop :=
  u.Active x i p c ∧ ¬ horizon g n < u.signal i c

open Classical in
def fill (x : Factor g n) (i : Axis g) (p : Pos n k i) : Cand n k j i ⊕ Pos n k i :=
  if h : ∃ c, u.Occupy x i p c then .inl h.choose else .inr p

def ticket (x : Factor g n) (i : Axis g) : Role n k i → Cand n k j i ⊕ Pos n k i
  | none => .inl (u.win i)
  | some p => u.fill x i p

lemma ticket_inj (x i) : Function.Injective (u.ticket x i) := by
  let read : Cand n k j i ⊕ Pos n k i → Role n k i :=
    Sum.elim (fun c => if horizon g n < u.signal i c then none else some (a.pos i c)) some
  apply Function.LeftInverse.injective (g := read)
  rintro (_|p)
  · exact ite_eq_left ((u.pass_iff _ _).mpr rfl)
  · rw [ticket, fill]
    split
    · next h =>
        obtain ⟨act, lo⟩ := h.choose_spec
        simp only [read, Sum.elim_inl, ite_eq_right lo, act.1]
    · rfl

lemma fill_eq_of_active {x i p c} (act : u.Active x i p c) (ne : c ≠ u.win i) :
    u.fill x i p = .inl c := by
  have h : ∃ d, u.Occupy x i p d := ⟨c,act, mt (u.pass_iff _ _).mp ne⟩
  rw [fill, dite_eq_left h, h.choose_spec.1.unique act]

lemma send_congr (v : Log a) {i c} (h : ∀ d < c, u.signal i d = v.signal i d) (q) :
    u.send i c q = v.send i c q := by
  have e : u.offset i c = v.offset i c :=
    Finset.sum_congr rfl fun d hd => h d (Finset.mem_filter.mp hd).2.1
  unfold send; rw [e]

lemma fill_congr (v : Log a) (x i p) (h : ∀ c, a.pos i c ≤ p → u.signal i c = v.signal i c) :
    u.fill x i p = v.fill x i p := by
  have e : u.Occupy x i p = v.Occupy x i p := by
    funext c
    unfold Occupy Active Used
    by_cases eq : a.pos i c = p
    · simp only [h c eq.le, u.send_congr v (i := i) (c := c)
        (fun d lt => h d ((a.mono i lt.le).trans_eq eq))]
    · simp [eq]
  unfold fill; rw [e]

variable (l : Labels n k j)

def frame (x : Factor g n) : Frame g n k :=
  ⟨u.bin, u.block, fun i => l i ∘ u.ticket x i⟩

lemma valid (x) : (u.frame l x).Valid :=
  fun i => (l i).injective.comp (u.ticket_inj x i)

lemma at_of_signal (v : Log a) (x i) (e : u.signal i = v.signal i) :
    (u.frame l x).At (v.frame l x) i := by
  have w := u.win_eq v i e
  refine ⟨congrArg (fun c => (ofLex c).1) w, ?_⟩
  suffices u.ticket x i = v.ticket x i by unfold frame; dsimp only; rw [this]
  funext r
  cases r with
  | none => exact congrArg _ w
  | some p => exact u.fill_congr v x i p (fun c _ => congrFun e c)

lemma extra_active {x i p c} (act : u.Active x i p c) (ne : c ≠ u.win i) :
    l i (.inl c) = (u.frame l x).extra i p :=
  congrArg (l i) (u.fill_eq_of_active act ne).symm

def demand (x : Factor g n) : Demand g n k :=
  fun i p z => ∃ c, u.Active x i p c ∧ l i (.inl c) = z

lemma fits (x) : (u.demand l x).Fits (u.frame l x) := by
  constructor
  · rintro i p _ ⟨c,act,rfl⟩
    rw [← act.1]
    exact (Pos.block_mono (a.mono i act.le)).trans_eq (a.block i (u.win i))
  · rintro i p _ ⟨c,act,rfl⟩
    by_cases e : c = u.win i
    · subst c; exact .inr rfl
    · exact .inl (u.extra_active l act e)
  · rintro i p q _ _ ⟨c,act,rfl⟩ ⟨d,act',rfl⟩ lt
    rw [← act.1, ← act'.1] at lt
    exact u.extra_active l act (((a.mono i).reflect_lt lt).trans_le act'.le).ne
  · rintro i p _ _ ⟨c,act,rfl⟩ ⟨d,act',rfl⟩
    rw [act.unique act']

end Log

variable {L : Type 1}

namespace Sensor
variable {ι : Type} {s t : Sensor L Unit} {x y : ι}

/-- Tag single-factor sensor by one factor. -/
def tag (s : Sensor L Unit) (x : ι) : Sensor L ι := { s with factor := fun _ => x }

/-- Aggregate markers. -/
def flags [Fintype ι] (r : ι → Step L) : Sensor L ι where
  Cell := ι
  factor := id
  slot := r
  wt := fun _ => 1/2

variable [RankLat L]

lemma apart_tag (h : x = y → s.Apart t) : (s.tag x).Apart (t.tag y) :=
  fun i j e => h e i j (Subsingleton.elim ..)

lemma onTape_tag {p : ι → Finset (Step L)} (h : s.OnTape (fun _ => p x)) :
    (s.tag x).OnTape p :=
  ⟨h.range, h.mem, fun ne _ => h.apart ne (Subsingleton.elim ..)⟩

variable [Fintype ι] {r : ι → Step L}

lemma onTape_flags {p} (h : ∀ i, r i ∈ p i) : (flags r).OnTape p :=
  ⟨fun _ => show (1/2 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩, h, fun ne e => (ne e).elim⟩

lemma apart_flags (h : ∀ i, (s.slot i).Apart (r x)) :
    (s.tag x).Apart (flags r) := by
  intro i y e
  obtain rfl : x = y := e
  exact h i

lemma flags_energy [Nonempty ι] {lo hi} {m : ℕ} (card : Fintype.card ι = m)
    (h : ∀ i, (1/2)^2 * (r i).rank ∈ Set.Icc lo hi) :
    (flags r).energy / m ∈ Set.Icc lo hi := by
  have e : (flags r).energy / m = 𝔼 i, (1/2)^2 * (r i).rank := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, card]; rfl
  rw [e]
  exact ⟨Finset.le_expect Finset.univ_nonempty (fun i _ => (h i).1),
    Finset.expect_le Finset.univ_nonempty (fun i _ => (h i).2)⟩

end Sensor

namespace Log

variable (u : Log a) (l : Labels n k j)

abbrev axis (d) := (u.who d).1
abbrev cand (d) := (u.who d).2
abbrev pos (d) := a.pos (u.axis d) (u.cand d)
abbrev label (d) := l (u.axis d) (.inl (u.cand d))
abbrev factor (d) := u.send (u.axis d) (u.cand d)
abbrev addr (d : u.Trials) : Addrs g n k := ⟨u.axis d, u.pos d⟩
abbrev ticksOf (d) := ticks (span u.time d)

lemma active_bid (d q) (h : q ∈ u.ticksOf d) :
    u.Active (u.factor d q) (u.axis d) (u.pos d) (u.cand d) :=
  ⟨rfl,q,u.used d q h,rfl⟩

lemma demand_bid (d q) (h : q ∈ u.ticksOf d) :
    u.demand l (u.factor d q) (u.axis d) (u.pos d) (u.label l d) :=
  ⟨_,u.active_bid d q h,rfl⟩

lemma addr_ne (d e q t) (h : q ∈ u.ticksOf d) (h' : t ∈ u.ticksOf e)
    (eq : u.factor d q = u.factor e t) (ne : d ≠ e ∨ q ≠ t) :
    u.addr d ≠ u.addr e := by
  intro same
  suffices u.who d = u.who e ∧ q = t from ne.elim (· (u.who_inj this.1)) (· this.2)
  have w := u.used d q h
  have w' := u.used e t h'
  unfold addr pos axis cand at same
  unfold factor axis cand at eq
  revert eq same w w'
  obtain ⟨i,c⟩ := u.who d
  obtain ⟨j,c'⟩ := u.who e
  intro eq same w w'
  obtain ⟨(rfl : i = j), p⟩ := Sigma.mk.inj same
  obtain ⟨(rfl : c = c'),z⟩ := w.unique w' (eq_of_heq p) eq
  exact ⟨rfl,z⟩

variable (B : Book L g n k)

def probe (x) (d) := B.probe (u.frame l x) (u.axis d) (u.pos d) (u.label l d)

def leaf : Leaf L g n k u.Lost where
  time := u.time
  info d := B.info (u.axis d) (u.pos d)
  lab i := l i (.inl (u.win i))
  bin := u.bin
  probe d q := (u.probe l B (u.factor d q) d).tag (u.factor d q)
  marker b := .flags (fun x => B.marker (u.frame l x) b)
  central x := B.central (u.frame l x)

variable [FlagTheory.{1}] [RankLat L] {f} {B}

lemma good (ok : B.Ok j f) (cap : a.Cap B) : (u.leaf l B).Good j f := by
  choose p run using fun x => ok.runs (u.valid l x) (u.fits l x)
  let D : Decoder L (Factor g n) := {
    targets := Set.range (f (u.leaf l B).lab u.bin)
    p := p
    tracks x := (run x).tracks }
  refine ⟨D, ?_⟩
  refine {
    target m := ⟨m,rfl⟩
    probes d q h := Sensor.onTape_tag ((run _).probes (u.demand_bid l d q h))
    markers b := Sensor.onTape_flags (fun x => (run x).markers b)
    cells x c := (run x).central c
    apart := ?_
    separate d q h b := Sensor.apart_flags
      (fun z => (run _).separate (u.demand_bid l d q h) z b)
    yes i q h m := (run _).yes (u.demand_bid l (.inl i) q h) rfl m
    same i q h m m' := (run _).same (u.demand_bid l (.inl i) q h) rfl m m'
    no d q h m := (run _).no (u.demand_bid l (.inr d) q h)
      (u.extra_active l (u.active_bid (.inr d) q h) d.2.prop.ne) m
    lit b le m x := (run x).lit b le m
    dim b gt m x := (run x).dim b gt m
    trial d := ok.trial cap _ _
    power d q h := (run _).power (u.demand_bid l d q h)
    marker b := Sensor.flags_energy (Fintype.card_fin _) (fun x => (run x).signal b)
    inj x := (run x).inj
    solid x c m := (run x).solid c m }
  intro d e q h t h' ne
  apply Sensor.apart_tag
  intro eq
  have dd := u.demand_bid l d q h
  rw [eq] at dd ⊢
  exact (run _).apart dd (u.demand_bid l e t h') (u.addr_ne d e q t h h' eq ne)

end Log

namespace Book.Local

variable {B : Book L g n k} (h : B.Local) {l : Labels n k j}
  {V : Type} (u : V → Log a) (con : Consensus (fun v => (u v).leaf l B))
include h con

lemma bin (zero : ∀ v w, (u v).signal 0 = (u w).signal 0) :
    ∀ v w, (u v).bin = (u w).bin := by
  refine con.marker ?_
  intro v w
  have e x := h.marker ((u v).at_of_signal l (u w) x 0 (zero v w))
  simp only [Log.leaf, e]

lemma step {i : Axis g} {c : Cand n k j i}
    (axes : ∀ i' < i, ∀ v w, (u v).signal i' = (u w).signal i')
    (earlier : ∀ d < c, ∀ v w, (u v).signal i d = (u w).signal i d) :
    ∀ v w, (u v).signal i c = (u w).signal i c := by
  by_cases all : ∀ v, c ≤ (u v).win i
  swap
  · push Not at all
    obtain ⟨z,lt⟩ := all
    have passed v : (u v).signal i c = 0 := by
      have e : (u z).win i = (u v).win i :=
        ((u v).pass_iff ..).mp <| by rw [earlier _ lt v z, Log.signal_win]; omega
      exact (u v).signal_after (e ▸ lt)
    exact fun v w => (passed v).trans (passed w).symm
  choose d hd using fun v => (u v).tried i c (all v)
  have e v : (u v).signal i c = outcome (u v).time (d v) := by
    rw [← Log.who_signal, hd]
  refine fun v w => (e v).trans ((con.probe d ?_ ?_ v w).trans (e w).symm)
  · intro v' w'
    simp only [Log.leaf, Log.pos, Log.axis, Log.cand]
    rw [hd, hd]
  · intro v' w' q _ _
    have same := (u v').send_congr (u w') (i := i) (c := c)
      (fun d lt => earlier d lt _ _) q
    simp only [Log.leaf]
    unfold Log.probe Log.factor Log.label Log.pos Log.axis Log.cand
    rw [hd, hd, same]
    congr 1
    refine h.probe ⟨fun pos => h.bin u con (axes 0 pos) v' w',
      fun i' lt => (u v').at_of_signal l (u w') _ i' (axes i' lt v' w')⟩ ?_ _
    intro p lt
    exact congrArg (l i) ((u v').fill_congr (u w') _ i p
      (fun d le => earlier d ((a.mono i).reflect_lt (le.trans_lt lt)) v' w'))

lemma unanimous (i : Axis g) : ∀ v w, (u v).signal i = (u w).signal i := by
  induction i using WellFoundedLT.induction with
  | ind i axes =>
    have e (c) : ∀ v w, (u v).signal i c = (u w).signal i c := by
      induction c using WellFoundedLT.induction with
      | ind c earlier => exact h.step u con axes earlier
    exact fun v w => funext fun c => e c v w

omit con in
lemma tree (a : Assign n k j) (l : Labels n k j) :
    Tree (fun u : Log a => u.leaf l B) :=
  fun u con v w => (u v).ext (u w)
    (funext fun i => h.unanimous u con i v w)
    (h.bin u con (h.unanimous u con 0) v w)

end Book.Local
end OAI.NumberTheory.BSD.RADCOM.Find.Search
