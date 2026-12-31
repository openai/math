module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Catalog proofs: decoding, sparse markers, and net projections

Parts of the proof of `BookTheory`. See below for the ideas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book

set_option autoImplicit false

noncomputable section
/-!
# Proof of catalog decoding

A sparse read word tells us there were no Reserve coefficients
(their blocks are disjoint). Tanner lock coefficients on the node
alphabet cost at least H node letters by expansion. A probe coefficient
forces inclusion of an oriented probe up to erasures bounded by 1/10
of the node cost: indeed any missing letter must have been canceled
by the Tanner lock message, at a port.

In particular we get uniqueness of short codes, and detection and
cost estimates separately for pure returns (no probe length to pay).
-/

section

open ZoomCalc

namespace Events

variable {A B : Type}

open scoped Classical in
def pull (f : B → A) (hf : Function.Injective f) (p : B → Prop) (w : Word A) : Word B :=
  (w.comapDomain f hf.injOn).filter p

open scoped Classical in
theorem pull_val (f : B → A) (hf : Function.Injective f) (p : B → Prop) (w : Word A) (i : B) :
    pull f hf p w i = if p i then w (f i) else 0 := by
  simp [pull,Finsupp.filter_apply]

theorem pull_len (f : B → A) (hf : Function.Injective f) (p : B → Prop) (w : Word A) :
    (pull f hf p w).len ≤ w.len := by
  classical
  rw [← Word.len_push hf]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  rintro ⟨u,i⟩
  simp only [Word.count_ink]
  by_cases hi : i ∈ Set.range f
  · rcases hi with ⟨a,rfl⟩
    rw [Word.push_apply hf, pull_val]
    split <;> simp
  · rw [Word.push_out _ hi]
    simp

theorem parts {m n t : Multiset A} (h : m ≤ n + t) :
    ∃ j k, m = j+k ∧ j ≤ n ∧ k ≤ t := by
  classical
  obtain ⟨k,hk⟩ := exists_add_of_le (tsub_le_self (a := m) (b := t))
  refine ⟨m-t,k,hk,tsub_le_iff_right.mpr h, ?_⟩
  exact le_of_add_le_add_left (hk.ge.trans le_tsub_add)

theorem tally_sub {m n : Multiset A} (h : m ≤ n) (p : A → Prop) [DecidablePred p] :
    m.countP p ≤ n.countP p := by
  obtain ⟨k,rfl⟩ := exists_add_of_le h
  rw [Multiset.countP_add]
  exact Nat.le_add_right ..

theorem port {m n : Ink A} (p : A → Prop) [DecidablePred p]
    {q : A → Prop} [DecidablePred q]
    (h : ∀ i, p i → q i) (h' : m ≤ n) :
    m.countP (fun i => p i.2) ≤ n.countP (fun i => q i.2) := by
  classical
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  apply Multiset.card_le_card
  refine Multiset.le_iff_count.mpr fun i => ?_
  rw [Multiset.count_filter, Multiset.count_filter]
  split
  · rename_i hi
    rw [ite_eq_left (h _ hi)]
    exact Multiset.le_iff_count.mp h' i
  · exact Nat.zero_le _

theorem starts {w : Word A} {i : ℤˣ × A} (hi : i ∈ w.ink) :
    i.2 ∈ w.support := Word.mem_support_iff.mpr ⟨_,hi⟩

theorem signed_card (w : Word A) (u : ℤˣ) : Word.len ((u : ℤ) • w) = w.len := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

theorem signed_count (w : Word A) (u : ℤˣ) (p : A → Prop) [DecidablePred p] :
    (Word.ink ((u : ℤ) • w)).countP (fun i => p i.2) = w.ink.countP (fun i => p i.2) := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  rw [Ink.flip, Multiset.countP_map, Multiset.countP_eq_card_filter]

theorem extract (w v : Word A) (c : ℤ) (hc : c ≠ 0)
    (key : ∀ i ∈ w.support, v i = c * w i) :
    ∃ u : ℤˣ, Word.ink ((u : ℤ) • w) ≤ v.ink := by
  classical
  obtain ⟨u,d,hd,rfl⟩ : ∃ (u : ℤˣ) (d : ℤ), 1 ≤ d ∧ c = d * (u : ℤ) := by
    rcases lt_or_gt_of_ne hc with h|h
    · exact ⟨-1, -c, by omega, by simp⟩
    · exact ⟨1, c, by omega, by simp⟩
  refine ⟨u, Multiset.le_iff_count.mpr ?_⟩
  rintro ⟨a,i⟩
  rw [Word.count_ink, Word.count_ink, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ w.support
  · rw [key i hi, mul_assoc, mul_left_comm (a : ℤ) d]
    generalize (a : ℤ) * _ = x
    rcases le_total 0 x with hx|hx
    · exact Int.toNat_le_toNat (le_mul_of_one_le_left hx hd)
    · simp [Int.toNat_of_nonpos hx]
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem length_as_sum {w : Word A} {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i ∈ w.support, (¬p i ↔ q i)) :
    w.len = w.ink.countP (fun i => p i.2) + w.ink.countP (fun i => q i.2) := by
  let P (i : ℤˣ × A) := p i.2
  have hc : w.ink.countP (fun i => q i.2) = w.ink.countP (fun i => ¬P i) :=
    Multiset.countP_congr rfl fun _ hi => propext (h _ (starts hi)).symm
  rw [hc, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    ← Multiset.card_add, Multiset.filter_add_not]
  rfl

theorem singleton_word {w : Word A} (h : w.len = 1) :
    ∃ (i : A) (u : ℤˣ), w = Finsupp.single i (u : ℤ) := by
  obtain ⟨⟨u,i⟩,he⟩ := Multiset.card_eq_one.mp h
  exact ⟨i,u,Word.ink_injective (by rw [he, Word.ink_single_unit])⟩

variable [Zoom] {b : Book}

def tall (b : Book) (m : Ink b.Wave) :=
  m.countP fun i => (b.weight i.2).high

def rows (z : b.Code) : Word b.Lock :=
  pull Sum.inl Sum.inl_injective (fun h => b.lockTeam h = .tanner) z

def nodes (z : b.Code) : Word b.Wave := b.locks (rows z)

/-- Remove the Tanner lock coefficients. -/
def rest (z : b.Code) := z - (rows z).push Sum.inl

theorem rows_val (z : b.Code) (k) :
    rows z k = if b.lockTeam k = .tanner then z (.inl k) else 0 := by
  rw [rows, pull_val]; split <;> rfl

theorem rows_kept (z : b.Code) (k) (hk : k ∈ (rows z).support) :
    b.lockTeam k = .tanner := by
  by_contra h
  exact Finsupp.mem_support_iff.mp hk ((rows_val ..).trans (ite_eq_right h))

theorem rest_kill (z : b.Code) (k) (hk : b.lockTeam k = .tanner) :
    rest z (.inl k) = 0 := by
  rw [rest, Finsupp.sub_apply, Word.push_apply Sum.inl_injective, rows_val, ite_eq_left hk, sub_self]

theorem rest_probe (z : b.Code) (p : b.Probe) :
    rest z (.inr p) = z (.inr p) := by
  rw [rest, Finsupp.sub_apply, Word.push_out _ (by rintro ⟨_,h⟩; cases h), sub_zero]

theorem read_rest (z : b.Code) :
    b.read (rest z) = b.read z - nodes z := by
  rw [rest, read_sub, read, read, Word.push_dot]
  rfl

variable [Request] [Design] [Forecast] {s : Stage}

theorem highH (s : Stage) : 10 ≤ s.H := by eprice []

variable (V : b.Structural s)
include V

theorem lensR (k) (hk : b.lockTeam k = .reserve) : (b.lock k).len = s.L + 4 := by
  have f : (b.lock k).len = b.count (b.lock k) .resHi + b.count (b.lock k) .resLo := by
    refine length_as_sum (p := fun i => b.weight i = .resHi) (q := fun i => b.weight i = .resLo) ?_
    intro i hi
    have u := (V.lock_support k i hi).trans hk
    unfold team at u
    revert u
    cases b.weight i <;> decide
  rw [f,(V.res_count _ hk).1,(V.res_count _ hk).2]
  have : 0 < s.L := by eprice []
  omega

theorem lensT (k) (hk : b.lockTeam k = .tanner) :
    (b.lock k).len = s.H ∨ (b.lock k).len = s.H + 1 := by
  have f : (b.lock k).len = b.count (b.lock k) .tanNode + b.count (b.lock k) .tanPort := by
    refine length_as_sum (p := fun i => b.weight i = .tanNode) (q := fun i => b.weight i = .tanPort) ?_
    intro i hi
    have u := (V.lock_support k i hi).trans hk
    unfold team at u
    revert u
    cases b.weight i <;> decide
  rw [f,(V.tan_count _ hk).1]
  have := (V.tan_count _ hk).2
  omega

theorem lens (k) : 0 < (b.lock k).len ∧ (b.lock k).len ≤ s.m.v 230.11 := by
  rcases V.lock_team k with h|h
  · rw [lensR V k h]; constructor <;> eprice []
  · rcases lensT V k h with h|h <;> rw [h] <;> constructor <;> eprice []

theorem lengths (p) : s.m.v 231.49 < (b.probe p).len ∧ (b.probe p).len ≤ s.m.v 241 := by
  rw [V.probe_len]; exact ⟨s.probeLen_lo _, s.probeLen_hi (V.need p).1⟩

theorem reserve_token (z : b.Code) {k} (hn : z (.inl k) ≠ 0) (hk : b.lockTeam k = .reserve) :
    ∃ u, b.dir k u ≤ (b.read z).ink := by
  classical
  refine extract _ _ _ hn fun i hi => ?_
  rw [read, Word.dot_apply]
  exact Eq.trans (Word.dot_congr z (g := fun j => if j = .inl k then b.lock k i else 0) (by
    rintro (l|p) _
    · simp only [Sum.elim_inl, Sum.inl.injEq]
      split
      · rename_i h; rw [h]
      · rename_i h
        exact Finsupp.notMem_support_iff.mp
          (fun hi' => h (V.res_uniq _ _ _ hk hi hi').symm)
    · simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      apply Finsupp.notMem_support_iff.mp
      intro hi'
      have e := (V.lock_support _ _ hi).trans hk
      rw [team, V.probe_support _ _ hi'] at e
      cases e))
    (Word.dot_single ..)

theorem rest_lock (z : b.Code) (k) (hk : Sum.inl k ∈ (rest z).support) :
    b.lockTeam k = .reserve :=
  (V.lock_team _).resolve_right fun h => Finsupp.mem_support_iff.mp hk (rest_kill z k h)

theorem probe_token (z : b.Code) {p} (hn : z (.inr p) ≠ 0) :
    ∃ u, b.path p u ≤ (b.read (rest z)).ink := by
  classical
  refine extract _ _ _ hn fun i hi => ?_
  rw [read, Word.dot_apply, ← rest_probe]
  refine Eq.trans (Word.dot_congr (rest z) ?_) (Word.dot_single ..)
  rintro (l|q) hm
  · simp only [Sum.elim_inl, reduceCtorEq, ↓reduceIte]
    apply Finsupp.notMem_support_iff.mp
    intro hi'
    have e := (V.lock_support _ _ hi').trans (rest_lock V z _ hm)
    rw [team, V.probe_support _ _ hi] at e
    cases e
  · simp only [Sum.elim_inr, Sum.inr.injEq]
    split
    · rename_i h; rw [h]
    · rename_i h
      exact Finsupp.notMem_support_iff.mp (fun hi' => h (V.probe_uniq _ _ _ hi' hi))

theorem read_node (z : b.Code) (i) (hi : b.weight i = .tanNode) :
    b.read z i = nodes z i := by
  apply sub_eq_zero.mp
  rw [← Finsupp.sub_apply, ← read_rest, read, Word.dot_apply]
  refine Eq.trans (Word.dot_congr _ ?_) (Word.dot_zero ..)
  rintro (k|p) hk
  · show b.lock k i = 0
    apply Finsupp.notMem_support_iff.mp
    intro hi'
    have e := (V.lock_support _ _ hi').trans (rest_lock V z _ hk)
    rw [team, hi] at e
    cases e
  · show b.probe p i = 0
    apply Finsupp.notMem_support_iff.mp
    intro hi'
    cases hi.symm.trans (V.probe_support _ _ hi')

theorem node_count (z : b.Code) :
    b.count (nodes z) .tanNode = b.count (b.read z) .tanNode := by
  classical
  simp only [count, Multiset.countP_eq_card_filter]
  congr 1
  ext ⟨u,i⟩
  simp only [Multiset.count_filter, Word.count_ink]
  split
  · rename_i h; rw [read_node V z _ h]
  · rfl

theorem fee (z : b.Code) (hs : z.len ≤ 2 * limit s.storeCap) :
    10 * b.count (nodes z) .tanPort ≤ b.count (b.read z) .tanNode ∧
    (2 ≤ (rows z).len → 6 * s.H ≤ 5 * b.count (b.read z) .tanNode) := by
  rw [← node_count V]
  exact V.expansion (rows z) ((pull_len ..).trans hs) (rows_kept z)

theorem full_price (z : b.Code) (hs : z.len ≤ 2 * limit s.storeCap) (hz : rows z ≠ 0) :
    s.H ≤ b.count (b.read z) .tanNode := by
  by_cases h : 2 ≤ (rows z).len
  · have := (fee V z hs).2 h; omega
  obtain ⟨k,u,he⟩ := singleton_word (w := rows z)
    (by have := Word.len_eq_zero.not.mpr hz; omega)
  have hk := rows_kept z k (by simp [he])
  rw [← node_count V, nodes,locks,he,Word.single_dot,count]
  exact ((signed_count _ u (fun i => b.weight i = .tanNode)).trans
    (V.tan_count _ hk).1).ge

omit V [Request] [Design] [Forecast] in
theorem nodeHigh {m : Ink b.Wave} :
    b.amount m .tanNode ≤ tall b m :=
  port (fun i => b.weight i = .tanNode) (q := fun i => (b.weight i).high)
    (fun _ hi => by rw [hi]; rfl) le_rfl

theorem sparse_rows {z : b.Code} (hs : z.len ≤ 2 * limit s.storeCap)
    (hl : tall b (b.read z).ink ≤ 4) : rows z = 0 := by
  by_contra h
  exact (by decide : ¬10 ≤ 4)
    ((highH s).trans ((full_price V z hs h).trans (nodeHigh.trans hl)))

theorem reserve_high (k) (u) (hk : b.lockTeam k = .reserve) :
    5 ≤ tall b (b.dir k u) := by
  rw [← (V.res_count _ hk).1, count,
    ← signed_count _ u (fun i => b.weight i = .resHi)]
  exact port (fun i => b.weight i = .resHi) (q := fun i => (b.weight i).high)
    (fun _ hi => by rw [hi]; rfl) le_rfl

theorem path_port {p u i} (h : i ∈ b.path p u) : b.weight i.2 = .tanPort := by
  apply V.probe_support p
  have hk := Finsupp.mem_support_iff.mp (starts h)
  rw [Finsupp.smul_apply] at hk
  exact Finsupp.mem_support_iff.mpr (fun h0 => hk (by rw [h0,smul_zero]))

theorem probe_high (p) (u) : 5 ≤ tall b (b.path p u) := by
  rw [tall, Multiset.countP_eq_card.mpr (fun i hi => by rw [path_port V hi]; rfl)]
  show 5 ≤ Word.len _
  rw [signed_card]
  exact le_trans (by eprice []) (lengths V p).1.le

omit V [Request] [Design] [Forecast] in
theorem rows_ne {z : b.Code} {k} (hn : z (.inl k) ≠ 0) (hk : b.lockTeam k = .tanner) :
    rows z ≠ 0 := by
  intro hz
  apply hn
  simpa only [hk,hz, ite_eq_left, Finsupp.zero_apply] using (rows_val z k).symm

theorem intact {z : b.Code} {p} (hn : z (.inr p) ≠ 0) (hz : rows z = 0) :
    ∃ u, b.path p u ≤ (b.read z).ink := by
  simpa only [rest,hz,Word.push_zero,sub_zero] using probe_token V z hn

theorem sparse {z : b.Code} (hs : z.len ≤ 2 * limit s.storeCap)
    (hl : tall b (b.read z).ink ≤ 4) : z = 0 := by
  have hr := sparse_rows V hs hl
  ext i
  rw [Finsupp.zero_apply]
  by_contra hn
  cases i with
  | inl k =>
    rcases V.lock_team k with hk|hk
    · obtain ⟨u,h⟩ := reserve_token V z hn hk
      exact (by decide : ¬5 ≤ 4)
        ((reserve_high V k u hk).trans ((tally_sub h _).trans hl))
    · exact rows_ne hn hk hr
  | inr p =>
    obtain ⟨u,h⟩ := intact V hn hr
    exact (by decide : ¬5 ≤ 4) ((probe_high V p u).trans ((tally_sub h _).trans hl))

/-! ## Decoding -/

variable {m : Ink b.Wave} {z : b.Code}

omit V in
theorem length2 (h : b.ClearVia m z) (hc : m.card ≤ s.storeCap) :
    z.len ≤ 2 * limit s.storeCap :=
  (h.2.trans (limit_mono hc)).trans (by omega)

theorem unique (hc : m.card ≤ s.storeCap) (hz : b.ClearVia m z) :
    b.narrator m = z := by
  have hn := b.clearVia_narrator hz.clear
  apply sub_eq_zero.mp
  apply sparse V
  · rw [two_mul]
    exact (Word.len_sub_le ..).trans (Nat.add_le_add
      (hn.2.trans (limit_mono hc)) (hz.2.trans (limit_mono hc)))
  · rw [read_sub, ← hn.1, ← hz.1]; simp [tall]

theorem erased {p} (hn : z (.inr p) ≠ 0)
    (hc : m.card ≤ s.storeCap) (hz : b.ClearVia m z) :
    ∃ u i e t, b.path p u = i + e ∧ m = i + t ∧ 10*e.card ≤ b.amount t .tanNode := by
  obtain ⟨u,h⟩ := probe_token V z hn
  rw [read_rest, sub_eq_add_neg] at h
  obtain ⟨i,e,path,hi,he⟩ := parts (h.trans (Word.ink_add_le ..))
  obtain ⟨t,ht⟩ := exists_add_of_le hi
  have hj : (b.read z).ink ≤ m := hz.1 ▸ m.ink_word_le
  rw [ht] at hj
  obtain ⟨x,hx⟩ := exists_add_of_le hj
  refine ⟨u,i,e,t+x,path,hx.trans (add_assoc ..), ?_⟩
  have ePort : e.card ≤ b.count (nodes z) .tanPort := by
    have f := signed_count (nodes z) (-1) (fun i => b.weight i = .tanPort)
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at f
    rw [count, ← f]
    refine le_trans ?_ (tally_sub he _)
    refine (Multiset.countP_eq_card.mpr fun _ hv => ?_).ge
    exact path_port V (path.symm ▸ Multiset.mem_add.mpr (Or.inr hv))
  refine (Nat.mul_le_mul_left _ ePort).trans ((fee V z (length2 hz hc)).1.trans ?_)
  rw [count,ht,Multiset.countP_add]
  have no : b.amount i .tanNode = 0 := by
    apply Multiset.countP_eq_zero.mpr
    intro j hj
    rw [path_port V (path.symm ▸ Multiset.mem_add.mpr (Or.inl hj))]
    decide
  unfold amount at no ⊢
  rw [no, zero_add, Multiset.countP_add]
  exact Nat.le_add_right ..

omit V [Request] [Design] [Forecast] in
theorem witness {j} (hn : b.narrator m j ≠ 0) : b.ClearVia m (b.narrator m) :=
  b.clearVia_narrator (by
    by_contra h
    exact hn (by rw [narrator_of_not h]; rfl))

theorem cost {p} (hc : m.card ≤ s.storeCap) (hn : b.narrator m (.inr p) ≠ 0) :
    (b.probe p).len ≤ m.card := by
  obtain ⟨u,i,e,t,h,hm,fee⟩ := erased V hn hc (witness hn)
  have he : 10*e.card ≤ t.card := fee.trans (Multiset.countP_le_card ..)
  rw [← signed_card _ u, Word.len, ← path_def, h, hm, Multiset.card_add, Multiset.card_add]
  omega
where
  path_def (p) (u) : b.path p u = Word.ink ((u : ℤ) • b.probe p) := rfl

theorem tLetter {k} (hc : m.card ≤ s.storeCap)
    (hn : b.narrator m (.inl k) ≠ 0) (hk : b.lockTeam k = .tanner) :
    s.H ≤ b.amount m .tanNode :=
  (full_price V _ (length2 (witness hn) hc) (rows_ne hn hk)).trans
    (tally_sub ((witness hn).1 ▸ m.ink_word_le) _)

theorem rLetter {k}
    (hn : b.narrator m (.inl k) ≠ 0) (hk : b.lockTeam k = .reserve) :
    ∃ u, b.dir k u ≤ m :=
  let ⟨_,h⟩ := reserve_token V _ hn hk
  ⟨_, h.trans ((witness hn).1 ▸ m.ink_word_le)⟩

theorem low {m} (hc : m.card ≤ s.storeCap) (hm : b.Clear m)
    (hl : tall b m.word.ink ≤ 4) : m.word = 0 := by
  have hz := b.clearVia_narrator hm
  rw [hz.1] at hl ⊢
  rw [sparse V (length2 hz hc) hl, read_zero]

omit V [Request] [Design] [Forecast] in
theorem atKey (hp : b.Pure m) (hw : m.word ≠ 0) :
    ∃ k, b.narrator m (.inl k) ≠ 0 := by
  by_contra! h
  have h0 : b.narrator m = 0 :=
    Finsupp.ext fun i => by
      cases i
      · exact h _
      · exact hp.2 _
  exact hw (((b.clearVia_narrator hp.1).1).trans (by rw [h0, read_zero]))

omit V [Request] [Design] [Forecast] in
theorem word_dir (k : b.Lock) (u : ℤˣ) :
    (b.dir k u).word = b.read (.single (.inl k) u) := by
  rw [dir, Word.word_ink, read, Word.single_dot]; rfl

theorem more {k u} (hc : m.card ≤ s.storeCap) (hm : b.Clear m) (hle : b.dir k u ≤ m) :
    b.dir k u = m ∨ (b.lock k).len + 2 ≤ m.card := by
  obtain ⟨x,rfl⟩ := exists_add_of_le hle
  rw [Multiset.card_add, show (b.dir k u).card = _ from signed_card ..]
  rcases Nat.lt_or_ge x.card 2 with hx|hx
  · left
    let z := b.narrator (b.dir k u + x)
    have hv : b.ClearVia (b.dir k u + x) z := b.clearVia_narrator hm
    have he : b.read (z - .single (.inl k) u) = x.word := by
      rw [read_sub, ← hv.1, Ink.word_add, word_dir, add_sub_cancel_left]
    have hr : z - .single (.inl k) u = 0 := by
      apply sparse V

      · rw [two_mul]
        refine (Word.len_sub_le ..).trans (Nat.add_le_add (hv.2.trans (limit_mono hc)) ?_)
        rcases Int.units_eq_one_or u with rfl|rfl <;> rw [Word.len_single]
          <;> exact (limit_mono (show 1 ≤ s.storeCap by eprice [])).trans' (by decide)
      · rw [he]
        exact (Multiset.countP_le_card ..).trans (x.len_word_le.trans (by omega))
    rw [hr,read_zero] at he
    have : x = 0 := by
      rcases Nat.eq_zero_or_pos x.card with hx0|hxp
      · simpa using hx0
      obtain ⟨⟨v,i⟩,hx'⟩ := Multiset.card_eq_one.mp (show x.card = 1 by omega)
      have hh := congr_arg (fun w : Word b.Wave => w i) he.symm
      simp [hx'] at hh
    rw [this, add_zero]
  · exact .inr (by omega)

theorem allR (hc : m.card ≤ s.storeCap) (hp : b.Pure m) (hw : m.word ≠ 0)
    (hs : ∀ i ∈ m, b.side i.2 = -1) :
    ∃ k u, b.lockTeam k = .reserve ∧ b.dir k u ≤ m ∧
      (b.dir k u = m ∨ s.L + 6 ≤ m.card) := by
  obtain ⟨k,hn⟩ := atKey hp hw
  rcases V.lock_team k with hk|hk
  · obtain ⟨u,h⟩ := rLetter V hn hk
    refine ⟨k,u,hk,h,?_⟩
    simpa only [lensR V k hk] using more V hc hp.1 h

  · have h : 0 < b.amount m .tanNode :=
      lt_of_lt_of_le (by eprice []) (tLetter V hc hn hk)
    obtain ⟨i,hi,hw⟩ := Multiset.countP_pos.mp h
    have := hs i hi
    rw [side,hw] at this
    exact absurd this (by decide)

theorem allT (hc : m.card ≤ s.storeCap) (hp : b.Pure m) (hw : m.word ≠ 0)
    (hs : ∀ i ∈ m, b.side i.2 = 1) :
    s.H ≤ b.amount m .tanNode ∧
    ((∃ k u, b.lockTeam k = .tanner ∧ b.dir k u = m) ∨ s.H + 2 ≤ m.card) := by
  let z := b.narrator m
  have hv : b.ClearVia m z := b.clearVia_narrator hp.1
  have tan : ∀ k, z (.inl k) ≠ 0 → b.lockTeam k = .tanner := by
    intro k hn
    refine (V.lock_team k).resolve_left fun hk => ?_
    obtain ⟨u,h⟩ := rLetter V hn hk
    have pos : 0 < b.amount m .resHi :=
      calc
        _ < b.amount (b.dir k u) .resHi := by
          rw [dir, amount, signed_count _ _ (fun i => b.weight i = .resHi)]
          exact lt_of_lt_of_eq (by decide) (V.res_count _ hk).1.symm
        _ ≤ _ := tally_sub h _
    obtain ⟨i,hi,hwi⟩ := Multiset.countP_pos.mp pos
    have := hs i hi
    rw [side,hwi] at this
    exact absurd this (by decide)
  obtain ⟨k₀,hn⟩ := atKey hp hw
  refine ⟨tLetter V hc hn (tan _ hn),?_⟩
  by_cases h : 2 ≤ (rows z).len
  · right
    have f := (fee V z (length2 hv hc)).2 h
    have : b.count (b.read z) .tanNode ≤ m.card := by
      rw [← hv.1]
      exact (Multiset.countP_le_card ..).trans m.len_word_le
    have := highH s
    omega
  have full : z = Word.push Sum.inl (rows z) := by
    ext (k|p)
    · rw [Word.push_apply Sum.inl_injective, rows_val]
      split
      · rfl
      · rename_i hh
        exact not_ne_iff.mp (mt (tan k) hh)
    · rw [Word.push_out _ (by rintro ⟨_,h⟩; cases h)]
      exact hp.2 p
  have : (rows z).len = 1 := by
    have nz : rows z ≠ 0 := rows_ne hn (tan _ hn)
    have := Word.len_eq_zero.not.mpr nz
    omega
  obtain ⟨k,u,he⟩ := singleton_word this
  have hk := rows_kept z k (by simp [he])
  rw [he, Word.push_single] at full
  have heq : b.dir k u = m.word.ink := by
    rw [hv.1, full, read, Word.single_dot]; rfl
  rcases more V hc hp.1 (heq.le.trans m.ink_word_le) with h|h
  · exact .inl ⟨k,u,hk,h⟩
  · right
    rcases lensT V k hk with h|h <;> omega

theorem ltNarr :
    LiftsOn b.narrator {m | m.card ≤ s.storeCap} := by
  obtain ⟨_,hf,hc,hn⟩ := V.exists_narration
  refine (hf.mono (Set.subset_univ _)).congr fun m h => ?_
  by_cases hm : b.Clear m
  · exact (unique V h (hc m hm)).symm
  · rw [hn m hm,narrator_of_not hm]

theorem plus {n} (hc : m.card + n.card ≤ s.storeCap) (hm : b.Clear m) (hn : b.Clear n) :
    b.narrator (m+n) = b.narrator m + b.narrator n :=
  unique V (by rwa [Multiset.card_add])
    ((b.clearVia_narrator hm).add (b.clearVia_narrator hn))

theorem flip (hc : m.card ≤ s.storeCap) :
    b.narrator m.flip = -b.narrator m := by
  by_cases hm : b.Clear m
  · exact unique V (by simpa using hc) (b.clearVia_narrator hm).flip
  · rw [narrator_of_not hm,narrator_of_not (clear_flip.not.mpr hm),neg_zero]

theorem purity :
    LiftsOn b.Pure {m | m.card ≤ s.storeCap} :=
  .and (V.lifts_clear.mono (Set.subset_univ _))
    (LiftsOn.all_tab (P := fun q => b.narrator q.1 (.inr q.2) = 0)
      ((((ltNarr V).comp (.fst .id) (fun _ h => h.1)).word_apply
       (.inr (.snd .id))).eq (.const _)))

omit V [Request] [Design] [Forecast] in
theorem emptyCue (z : b.Code) (h : ∀ p, z (.inr p) = 0) : b.callBeat z = 0 :=
  (Word.dot_congr z (by
    rintro (k|p) hp
    · rfl
    · exact (Finsupp.mem_support_iff.mp hp (h p)).elim)).trans z.dot_zero

theorem costly (h : b.cue m ≠ 0) : s.m.v 231.49 < m.card := by
  by_contra! hle
  have hc : m.card ≤ s.storeCap := hle.trans (by eprice [])
  apply h
  refine emptyCue _ fun p => ?_
  by_contra hn
  exact (lengths V p).1.not_ge ((cost V hc hn).trans hle)

theorem speak {j : b.Lock ⊕ b.Probe} (u : ℤˣ)
    (he : m.word = b.read (.single j u))
    (hc : 0 < m.card ∧ m.card ≤ s.storeCap) :
    b.Clear m ∧ b.narrator m = .single j u := by
  have hv : b.ClearVia m (.single j u) :=
    ⟨he, (limit_mono hc.1).trans' (by
      rcases Int.units_eq_one_or u with rfl|rfl <;> rw [Word.len_single] <;> decide)⟩
  exact ⟨hv.clear, unique V hc.2 hv⟩

theorem rSpeak (k u) : b.Clear (b.dir k u) ∧ b.narrator (b.dir k u) = .single (.inl k) u :=
  speak V u (word_dir ..) (by
    rw [show (b.dir k u).card = _ from signed_card ..]
    exact ⟨(lens V k).1,(lens V k).2.trans (by eprice [])⟩)

theorem pSpeak (p u) : b.Clear (b.path p u) ∧ b.narrator (b.path p u) = .single (.inr p) u :=
  speak V u (by rw [path, Word.word_ink, read, Word.single_dot]; rfl) (by
    rw [show (b.path p u).card = _ from signed_card ..]
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (lengths V p).1,
      (lengths V p).2.trans (by eprice [])⟩)

omit V [Request] [Design] [Forecast] in
theorem dirLt {A R : Type} [Reps A R] {w : A → Word b.Wave} (h : Lifts w) :
    Lifts (fun q : A × ℤˣ => Word.ink ((q.2 : ℤ) • w q.1)) := by
  have he : Lifts (fun q : A × ℤˣ => w q.1) := .post (.fst .id) h
  refine ((LiftsOn.id.snd.eq (.const (1 : ℤˣ))).if_then_else he.word_ink
    he.word_ink.ink_flip).congr ?_
  rintro ⟨a,u⟩ -
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

end Events

variable [Zoom] [Request] [Design] [Forecast] {b : Book} {s : Stage}

open Events in
public theorem decoderProof (h : b.Structural s) : b.Decoding s where
  reserve_len := lensR h _
  tanner_len := lensT h _
  lock_len := lens h
  probe_len_bounds := lengths h
  team_witness k := by
    obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (lens h k).1
    exact ⟨_,h.lock_support k _ (starts hi)⟩
  tanner_witness p := by
    obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp
      (lt_of_le_of_lt (Nat.zero_le _) (lengths h p).1)
    exact ⟨i.2,by rw [team,h.probe_support p _ (starts hi)]; rfl⟩
  eq_narrator := unique h
  lifts_narrator := ltNarr h
  narrator_add := plus h
  narrator_flip := Events.flip h
  pure_dir k u := ⟨(rSpeak h k u).1,fun _ => by simp [(rSpeak h k u).2]⟩
  clear_path p u := (pSpeak h p u).1
  narrator_dir k u := (rSpeak h k u).2
  narrator_path p u := (pSpeak h p u).2
  dir_inj {i j u v} he := by
    have f := congr_arg b.narrator he
    rw [(rSpeak h i u).2,(rSpeak h j v).2] at f
    have g := congr_arg Word.ink f
    rw [Word.ink_single_unit, Word.ink_single_unit] at g
    simpa [and_comm] using g

  path_inj {i j u v} he := by
    have f := congr_arg b.narrator he
    rw [(pSpeak h i u).2,(pSpeak h j v).2] at f
    have g := congr_arg Word.ink f
    rw [Word.ink_single_unit, Word.ink_single_unit] at g
    simpa [and_comm] using g
  lifts_dir := dirLt h.lifts_lock
  lifts_path := dirLt h.lifts_probe
  lifts_pure := purity h
  pure_of_word_zero hc hz :=
    ⟨.of_zero hz,fun _ => by rw [unique h hc (.of_zero hz)]; rfl⟩
  pure_add hc hm hn := ⟨hm.1.add hn.1,fun p => by
    rw [plus h hc hm.1 hn.1,Finsupp.add_apply,hm.2 p, hn.2 p, add_zero]⟩
  pure_flip hc := by simp [Pure,Events.flip h hc]
  read_res _ := rLetter h
  read_tan := tLetter h
  read_probe hc hn := erased h hn hc (witness hn)
  intact_probe {m p} _ hn hr := by
    obtain ⟨u,hu⟩ := intact h hn (by
      ext k
      rw [rows_val,Finsupp.zero_apply]
      split
      · exact hr k ‹_›
      · rfl)
    exact ⟨u, hu.trans ((witness hn).1 ▸ m.ink_word_le)⟩
  probe_cost := cost h
  pure_res := allR h
  pure_tan := allT h
  no_clear' := low h
  no_clear {m} hc hm hl := low h hc hm ((tally_sub m.ink_word_le _).trans hl)
  cue_pure hp := emptyCue _ hp.2
  cue_cost := costly h

end
/-!
# Sparse markers

By Local we mean the external, valuation-based notion of cluster
locality. We need a sparse **internal** indexing set of charge
markers covering all Local short words modulo clear words.

Idea: round temporal charges; with this build an internal proximity
graph lying between the two valuation apertures. Elect words winning
against all their neighbors for a ranking by cluster spread.
Local neighbors are actually neighbors in the *tighter* aperture
(by the clash rule and the width of cues). Thus the neighborhood
minimum at a Local word is itself Local, and wins against all its
neighbors. Nonlocal winners don't harm the coverage property.
-/

section
namespace Marking
open scoped DPrice
open ZoomCalc Function
open scoped ZoomCalc.Tablet

variable [Zoom] {A R : Type} [Reps A R]

open Ultra in
theorem round_lifts [DiscreteZ A] {f : A → K} (h : Lifts f) :
    ∃ g : A → Zed, Lifts g ∧ ∀ a, Price 0 ((g a).val - f a) := by
  obtain ⟨F,hF⟩ := h
  have aux (x : ℝ) : |↑⌊x⌋ - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  have md (a : A) : Moderate ((Int.cast ⌊F (rep a)⌋ : ℝ) - F (rep a)) :=
    by
      apply (Moderate.const 1).of_bound
      exact .of_abs_le (.of_forall ((aux _).trans (le_abs_self _)))

  have ok (a : A) : Moderate (Int.cast ⌊F (rep a)⌋) := by
    simpa only [sub_add_cancel] using (md a).add (hF.reads_univ (.rep a)).moderate
  let g (a : A) : Zed := ⟨_,_,(ok a).reads⟩
  have rd (a) : Reads (g a) ⌊F (rep a)⌋ := Zed.reads.mpr (ok a).reads
  refine ⟨g,⟨fun x => ⌊F x⌋, fun {a} _ {_} hx =>
    (rd a).congr (((Reads.rep a).ev_eq hx).mono fun e => congrArg (fun x => ⌊F x⌋) e)⟩, fun a => ?_⟩
  refine Price.one.of_abs_le ?_
  rw [abs_one]
  exact ((Zed.reads.mp (rd a)).sub (hF.reads_univ (.rep a))).abs.le .one
    (.of_forall (aux _))

/-- Elect winners if proximity is transitive on good vertices. -/
theorem elect [GenericTheory] [Tabular A] {score : A → K} (hs : Lifts score)
    (Good : A → Prop) (mono : ∀ x y, score x ≤ score y → Good y → Good x)
    (Near : A → A → Prop) (hn : Lifts (uncurry Near)) (refl : ∀ x, Near x x)
    (symm : ∀ x y, Near x y → Near y x)
    (trans : ∀ x y z, Good x → Good y → Good z → Near x y → Near y z → Near x z) :
    ∃ Win : A → Prop, Lifts Win ∧
      (∀ x y, Win x → Win y → Near x y → x = y) ∧
      (∀ x, Good x → ∃ y, Win y ∧ Good y ∧ Near x y) := by
  obtain ⟨r,hr,inj,-,low⟩ := exists_tab_rank hs
  have l : LiftsOn (fun p : A × A => Near p.1 p.2 → r p.1 ≤ r p.2)
      (Set.univ ×ˢ Set.univ) :=
    (hn.mono (Set.subset_univ _)).imp
      (Zed.lifts_le (.post (.fst .id) hr) (.post (.snd .id) hr))
  refine ⟨fun x => ∀ y, Near x y → r x ≤ r y,l.all_tab,fun x y hx hy h =>
    inj (le_antisymm (hx y h) (hy x (symm _ _ h))), fun x hx => ?_⟩
  let T := {y // Near x y}
  let : Tabular T := .subtype (hn.comp (.pair (.const x) .id) (by simp))

  have l' : Lifts (fun y : T => (r y).val) := Zed.lifts_val_iff.mpr (.post (.val .id) hr)
  obtain ⟨⟨y,hxy⟩,-,best⟩ := compactZ_tabular.exists_isMinOn ⟨⟨x,refl x⟩,trivial⟩ l'
  have mn (z) (h : Near x z) : r y ≤ r z := best (Set.mem_univ (⟨z,h⟩ : T))
  have hy := mono _ _ (low _ _ (mn x (refl x))) hx
  refine ⟨y,?_,hy,hxy⟩
  intro z hz
  rcases le_total (r y) (r z) with h|h
  · exact h
  exact mn z (trans x y z hx hy (mono _ _ (low _ _ h) hy) hxy hz)

/-! ## Spread -/

variable [Request] [Design] [Forecast] {s : Stage} {b : Book}
variable {m n : Ink b.Wave} {k : ℕ}

def spread (s : Stage) (m : Ink b.Wave) : K :=
  (m.map fun i => (m.map fun j => |b.pitch s i.2 - b.pitch s j.2|).sum).sum

theorem lifts_spread (ha : b.Atlas s) : Lifts (spread (b:=b) s) := by
  unfold spread
  apply LiftsOn.id.ms_sum
  apply LiftsOn.ms_sum (.fst .id)
  exact .abs (.sub (.post (.snd (.snd (.fst .id))) ha.lifts_pitch)
    (.post (.snd (.snd .id)) ha.lifts_pitch))

omit [Request] [Design] [Forecast] in
theorem price_sum {B : Type} {m : Multiset B} {f : B → K}
    (h : ∀ i ∈ m, Price 0 (f i)) : Price 0 (m.map f).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

theorem local_of_spread (h : spread s m ≤ spread s n) (hn : b.Local s n) : b.Local s m := by
  have p : Price 0 (spread s n) :=
    price_sum fun i hi => price_sum fun j hj => (hn i hi j hj).abs
  intro i hi j hj
  apply p.of_abs_le
  apply le_trans _ (h.trans (le_abs_self _))
  unfold spread
  let row (i : b.Letter) := m.map fun j => |b.pitch s i.2 - b.pitch s j.2|
  have pos i : ∀ x ∈ row i, 0 ≤ x := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  refine le_trans (Multiset.single_le_sum (pos i) _ (Multiset.mem_map.mpr ⟨j,hj,rfl⟩))
    (Multiset.single_le_sum ?_ _ (Multiset.mem_map.mpr ⟨i,hi,rfl⟩))
  intro x hx
  obtain ⟨a,-,rfl⟩ := Multiset.mem_map.mp hx
  exact Multiset.sum_nonneg (pos a)

/-! ## Discrete coordinates -/

abbrev t (m : Ink b.Wave) := (b.charge m.word).1
abbrev q (m : Ink b.Wave) := (b.charge m.word).2

set_option genSizeOf false in
set_option genInjectivity false in
structure Coordinates (s : Stage) (b : Book) where
  tc : Ink b.Wave → Zed
  qc : Ink b.Wave → Zed
  lt' : Lifts tc
  lq : Lifts qc
  close (m : Ink b.Wave) : Price 0 ((tc m).val - t m)
  exact' (m : Ink b.Wave) : (qc m).val = q m / s.axial

theorem coordinates (hb : b.Valid s) (ha : b.Atlas s) : Nonempty (Coordinates s b) := by
  have lf : Lifts (fun m : Ink b.Wave => b.charge m.word) :=
    .post (.ink_word .id) hb.lifts_charge
  obtain ⟨tc,l,cl⟩ := round_lifts lf.fst
  exact ⟨⟨tc,fun m => ⟨_,(ha.charge_mesh m.word).2⟩,l,
    Zed.lifts_val_iff.mp (by
      change Lifts (fun m : Ink b.Wave => q m / s.axial)
      simp only [div_eq_mul_inv]
      exact lf.snd.mul (.const _)),cl, fun _ => rfl⟩⟩

variable (g : Coordinates s b) (hs : s.Valid)

def Narrow (s : Stage) (m n : Ink b.Wave) :=
  q m = q n ∧ Price (-s.fy (50*s.b')) (t m - t n)

theorem narrow_flip (h : Narrow s m n) : Narrow s m.flip n.flip := by
  unfold Narrow q t at *
  rw [Ink.word_flip,Ink.word_flip,charge_neg,charge_neg,Prod.fst_neg,Prod.fst_neg,
    neg_sub_neg,Prod.snd_neg,Prod.snd_neg,h.1]
  exact ⟨rfl,h.2.sub_symm⟩

theorem narrow_trans {z} (h : Narrow s m n) (l : Narrow s n z) : Narrow s m z :=
  ⟨h.1.trans l.1,h.2.sub_trans l.2⟩

def edge (m n : Ink b.Wave) :=
  g.qc m = g.qc n ∧ |g.tc m - g.tc n| ≤ Zed.floor (mon (s.fy (-0.1)))

theorem tight (h : Narrow s m n) : edge g m n := by
  have err : Price (-s.fy (50*s.b')) ((g.tc m).val - (g.tc n).val) :=
    ((g.close m).mono (by eprice [s.weight_pos])).sub_trans
      (h.2.sub_trans ((g.close n).sub_symm.mono (by eprice [s.weight_pos])))

  constructor
  · ext; rw [g.exact',g.exact',h.1]
  · rw [Zed.le_floor,Zed.val_abs,Zed.val_sub]
    exact (err.high (by eprice [s.weight_pos])).abs_lt_mon.le

include hs
theorem same_q (e : g.qc m = g.qc n) : q m = q n :=
  (div_left_inj' hs.clk.axial_pos.ne').mp (by rw [← g.exact',← g.exact',e])

theorem tightens (hb : b.Valid s) (hr : b.Regions s)
    (cm : m.card ≤ s.shelves) (cn : n.card ≤ s.shelves)
    (lm : b.Local s m) (ln : b.Local s n) (h : edge g m n) :
    b.Clear (m + n.flip) ∧ Narrow s m n := by
  obtain ⟨e,h⟩ := h
  rw [Zed.le_floor,Zed.val_abs,Zed.val_sub] at h
  have eq := same_q g hs e
  have p : Price (s.fy (-0.1)) (t m - t n) :=
    ((g.close m).sub_symm.mono (by eprice [s.weight_pos])).sub_trans
      ((Price.of_mon h).sub_trans ((g.close n).mono (by eprice [s.weight_pos])))
  have c := hr.clash ((Nat.add_le_add cm cn).trans (by eprice [])) lm.sector ln.sector eq p
  refine ⟨c,eq,?_⟩
  have ret := congrArg Prod.fst (hb.charge_of_clear c)
  rw [Ink.word_add,charge_add,Ink.word_flip,charge_neg,Prod.fst_add,Prod.fst_neg,
    ← sub_eq_add_neg] at ret
  dsimp only at ret
  rw [t,t,ret]
  exact (hs.price_sound (hb.allows_cue _).2).mono (by eprice [s.weight_pos])

abbrev Pool (b : Book) (k : ℕ) := {m : Ink b.Wave // m.card ≤ k}

include g in
theorem sparse (ha : b.Atlas s) (S : Set (Ink b.Wave)) (l : Lifts (· ∈ S))
    (size : ∀ m ∈ S, m.card ≤ k)
    (uniq : ∀ m ∈ S, ∀ n ∈ S, Narrow s m n → m = n) :
    ∃ r, TabBound S r ∧ Price (-s.fy 10) r := by
  let : Tabular {x : Pool b k // x.val ∈ S} := .subtype (.post (.val .id) l)
  let : Tabular S :=
    Tabular.of_surjective
      (f := fun x : {x : Pool b k // x.val ∈ S} => (⟨x.val.val,x.prop⟩ : S))
      (.subtype_mk (.val (.val .id)) _)
      (fun ⟨m,hm⟩ => ⟨⟨⟨m,size m hm⟩,hm⟩,rfl⟩)

  let box := (Zed.floor (mon (-s.fy 4))).set
  have ct (x : S) : g.tc x ∈ box := by
    have p : Price (s.fy (-2)) (t x) := (ha.price_charge _).fst
    apply Zed.mem_floor_iff.mpr
    have h : High (-s.fy 4) (g.tc x).val := by dprice s.weight_pos [p,g.close x]
    exact h.abs_lt_mon.le

  have cq (x : S) : g.qc x ∈ box := by
    have p : Price (s.fy (-2)) (q x) := (ha.price_charge _).snd
    apply Zed.mem_floor_iff.mpr
    rw [g.exact',div_eq_mul_inv]
    exact ((p.mul hs.clk.axial_inv_price).high (by eprice [s.weight_pos])).abs_lt_mon.le

  let f (x : S) : box × box := (⟨_,ct x⟩,⟨_,cq x⟩)
  have lf : Lifts f :=
    .pair (.subtype_mk (.post (.val .id) g.lt') _) (.subtype_mk (.post (.val .id) g.lq) _)
  have inj : Injective f := by
    intro x y e
    have et : g.tc x = g.tc y := congrArg Subtype.val (congrArg Prod.fst e)
    have eq : g.qc x = g.qc y := congrArg Subtype.val (congrArg Prod.snd e)
    apply Subtype.ext
    refine uniq x x.prop y y.prop ⟨same_q g hs eq, Price.mono ?_ (show -s.fy (50*s.b') ≤ 0 by
      eprice [s.weight_pos])⟩
    exact (g.close x).sub_symm.sub_trans (by rw [et]; exact g.close y)

  refine ⟨_,(TabBound.exact _).mono (tabCard_le_of_inj lf inj),?_⟩
  have p : Price (-s.fy 4) (tabCard box) :=
    Zed.count_floor_price (by eprice [s.weight_pos])
  rw [tabCard_prod]
  exact (p.mul p).mono (by eprice [s.weight_pos])

/-! ## Election on a pool -/

include g in
theorem winners [GenericTheory] (hb : b.Valid s) (ha : b.Atlas s) (hr : b.Regions s)
    (hk : k ≤ s.shelves) :
    ∃ W : Ink b.Wave → Prop, Lifts W ∧ (∀ m, W m → m.card ≤ k) ∧
      (∀ m n, W m → W n → Narrow s m n → m = n) ∧
      (∀ m, m.card ≤ k → b.Local s m →
        ∃ n, W n ∧ b.Local s n ∧ q m = q n ∧ b.Clear (m + n.flip)) := by
  have e {m n} := tightens (m:=m) (n:=n) g hs hb hr
  obtain ⟨Win,l,u,c⟩ := elect (A := Pool b k)
    (LiftsOn.post (.val .id) (lifts_spread ha))
    (fun x => b.Local s x)
    (fun _ _ => local_of_spread)
    (fun x y => edge g x y)
    (.and ((LiftsOn.post (.val (.fst .id)) g.lq).eq (.post (.val (.snd .id)) g.lq))
      (Zed.lifts_le (Zed.lifts_abs (.sub (.post (.val (.fst .id)) g.lt')
        (.post (.val (.snd .id)) g.lt'))) (.const _)))
    (fun x => tight g ⟨rfl,by rw [sub_self]; exact Price.zero⟩)

    (fun x y h => ⟨h.1.symm,by rw [abs_sub_comm]; exact h.2⟩)
    (fun x y z lx ly lz xy yz => tight g (narrow_trans
      (e (x.prop.trans hk) (y.prop.trans hk) lx ly xy).2
      (e (y.prop.trans hk) (z.prop.trans hk) ly lz yz).2))
  have l' : LiftsOn (fun p : Ink b.Wave × Pool b k => p.1 = p.2.val ∧ Win p.2)
      (Set.univ ×ˢ Set.univ) :=
    .and (.eq (.fst .id) (.val (.snd .id))) (.post (.snd .id) l)
  refine ⟨(fun m => ∃ x : Pool b k, m = x.val ∧ Win x),l'.ex_tab,?_,?_,?_⟩
  · rintro _ ⟨x,rfl,-⟩
    exact x.prop
  · rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ h
    exact congrArg Subtype.val (u _ _ hx hy (tight g h))
  · intro m cm lm
    obtain ⟨y,wy,ly,p⟩ := c ⟨m,cm⟩ lm
    obtain ⟨cl,eq,-⟩ := e (cm.trans hk) (y.prop.trans hk) lm ly p
    exact ⟨y,⟨y,rfl,wy⟩,ly,eq,cl⟩

omit hs [Request] [Design] [Forecast] in
theorem qflip : q m.flip = -q m := by rw [q,Ink.word_flip,charge_neg]; rfl

include g in
theorem lifts_positive : Lifts (fun m : Ink b.Wave => 0 < q m) :=
  (Zed.lifts_lt (.const 0) g.lq).congr fun m _ => by
    change ((0:K) < (g.qc m).val) = _
    rw [g.exact',div_pos_iff_of_pos_right hs.clk.axial_pos]

public theorem markers [GenericTheory] (hb : b.Valid s) (ha : b.Atlas s) (hr : b.Regions s)
    (k) (hk : k ≤ s.shelves) : ∃ S, b.Marks s k S := by
  obtain ⟨g⟩ := coordinates hb ha
  obtain ⟨W,l,size,u,c⟩ := winners g hs hb ha hr hk
  let S := {m : Ink b.Wave | (0 < q m → W m) ∧ (0 < q m.flip → W m.flip) ∧
      (¬0 < q m → ¬0 < q m.flip → m = 0)}
  have pos := lifts_positive g hs
  have neg := LiftsOn.post (U:=Set.univ) (.ink_flip .id) pos
  have lifts : Lifts (· ∈ S) := .and (pos.imp l)
    (.and (neg.imp (.post (.ink_flip .id) l))
      (pos.not.imp (neg.not.imp (.eq .id (.const _)))))
  have ax : ∀ m ∈ S, q m = 0 → m = 0 :=
    fun _ hm h => hm.2.2 (by simp [h]) (by simp [qflip,h])

  have bounded : ∀ m ∈ S, m.card ≤ k := by
    intro m hm
    rcases lt_trichotomy 0 (q m) with h|h|h
    · exact size _ (hm.1 h)
    · simp [ax m hm h.symm]
    · simpa using size _ (hm.2.1 (by simpa [qflip]))
  have uniq : ∀ m ∈ S, ∀ n ∈ S, Narrow s m n → m = n := by
    intro m hm n hn p
    rcases lt_trichotomy 0 (q m) with h|h|h
    · exact u _ _ (hm.1 h) (hn.1 (p.1 ▸ h)) p
    · exact (ax m hm h.symm).trans (ax n hn (p.1 ▸ h.symm)).symm
    · have e := u _ _ (hm.2.1 (by simpa [qflip])) (hn.2.1 (by simpa [qflip,← p.1]))
        (narrow_flip p)
      simpa using congrArg Ink.flip e
  have zero : 0 ∈ S := by simp [S,q,charge_zero]
  have flip : ∀ m ∈ S, m.flip ∈ S := by
    rintro m ⟨a,b,d⟩
    simp only [S,Set.mem_ofPred_eq,Ink.flip_flip]
    exact ⟨b,a,fun h i => by rw [d i h]; simp⟩
  have cover_pos : ∀ m, m.card ≤ k → b.Local s m → 0 < q m →
      ∃ n ∈ S, b.Local s n ∧ b.Clear (m + n.flip) := by
    intro m cm lm p
    obtain ⟨n,w,ln,e,cl⟩ := c m cm lm

    exact ⟨n,by simp [S,w,qflip,← e,p,p.not_gt],ln,cl⟩
  refine ⟨S,{
    lifts := lifts
    card := sparse g hs ha S lifts bounded uniq
    zero := zero
    flip := flip _
    size := bounded _
    axial := ax _
    unique := fun hm hn e p => uniq _ hm _ hn ⟨e,p⟩
    cover := ?_
  }⟩
  intro m cm lm
  rcases lt_trichotomy 0 (q m) with h|h|h
  · exact cover_pos m cm lm h
  · have cs : m.card ≤ s.storeCap := cm.trans (hk.trans (by eprice []))
    exact ⟨0,zero,.zero,by simpa using hb.clear cs lm h.symm⟩
  · obtain ⟨n,hn,ln,cl⟩ := cover_pos m.flip (by simpa) lm.flip (by simpa [qflip])
    exact ⟨n.flip,flip n hn,ln.flip,by simpa using cl.flip⟩

end Marking
end

/-!
# Projecting in the lock net

The calculations reduce to matrix operations with the (possibly
hyperfinite) counting measure.
-/

namespace Net
open ZoomCalc ZoomCalc.TabOp Function
open scoped ZoomCalc.Tablet

variable [Zoom] [GenericTheory]

theorem dotword {A R : Type} [Reps A R] [Tabular A] (w : Word A) (x : A → K) :
    w.dot x = dot w.vec x := (tabInt_word ..).symm

omit [GenericTheory] in
theorem liftword {A R B S : Type} [Reps A R] [Reps B S] [DiscreteZ A] {w : B → Word A}
    (h : Lifts w) : Lifts (uncurry (fun b => (w b).vec)) :=
  ((LiftsOn.id.fst.post h).word_apply (.snd .id)).standard _

variable [Request] [Design] [Forecast]

public theorem projectionProof {b : Book} {s : Stage} (hb : b.Structural s)
    {k : b.Net} (h : k.FrameOK s) : k.Algebra s := by
  -- Liftable matrices and factorization
  let B := tm fun u => (k.basis u).vec
  let C := tm fun p => (b.probe p).vec
  have hbasis : Lifts k.basis := lifts_sum_elim hb.lifts_lock (LiftsOn.id.standard _)
  have hB : Lifts (uncurry B) := (liftword hbasis).tabTM
  have hC : Lifts (uncurry C) := (liftword hb.lifts_probe).tabTM
  have hD := h.lifts_dual
  have pe : k.proj = mm B k.dual := rfl
  have hP : Lifts (uncurry k.proj) := hB.tabMM hD
  have ne : k.N = eye _ - k.proj := rfl
  have hN : Lifts (uncurry k.N) := lifts_eye.tabSub hP
  have ce : k.coeff = tm (mm k.dual C) :=
    funext fun _ => funext fun _ => (dotword ..).trans (dot_comm ..)
  have hc : Lifts (uncurry k.coeff) := by rw [ce]; exact (hD.tabMM hC).tabTM

  -- Projection and range
  have duality : mm k.dual B = eye _ := by
    funext u v
    refine (dot_comm ..).trans ((dotword ..).symm.trans ?_)
    by_cases huv : u = v
    · subst v; rw [eye_eq]; exact h.diag u
    rw [eye_ne huv]; exact h.off _ _ (Ne.symm huv)
  have pm : mm k.proj B = B := by rw [pe,mm_assoc hB hD hB,duality,mm_eye]
  have nm : mm k.N B = 0 := by rw [ne,sub_mm, eye_mm, pm,sub_self]
  have pc : mm k.proj C = C :=
    funext fun i => funext fun p =>
      (dot_comm ..).trans ((dotword ..).symm.trans (h.resolve p i))
  have pp : mm k.proj k.proj = k.proj :=
    calc
      _ = mm (mm k.proj B) k.dual := (mm_assoc hP hB hD).symm
      _ = _ := by rw [pm,pe]
  have nn : mm k.N k.N = k.N := by rw [ne, sub_mm,eye_mm,mm_sub,mm_eye,pp,sub_self,sub_zero]
  -- Expand the probes
  have split : mm B (tm k.coeff) = C := by rw [ce,tm_tm, ← mm_assoc hB hD hC, ← pe, pc]
  have splitCol (p) : mv B (k.coeff p) = (b.probe p).vec :=
    congrArg (fun M => tm M p) split
  have acted (p) (f : b.Wave → K) (hf : Lifts f) :
      (∫ᶻ u, k.coeff p u * (k.basis u).dot f ∂tabZ b.Index) = (b.probe p).dot f := by
    simp only [dotword]
    rw [← splitCol,mv_dot hB (hc.tabRow _) hf]; rfl
  have ann {f : b.Wave → K} (hf : Lifts f) (zero : ∀ u, (k.basis u).dot f = 0)
      {m} (hm : b.Clear m) : m.word.dot f = 0 := by
    refine hm.dot_zero (fun l => zero (.inl l)) fun p => ?_
    rw [← acted _ _ hf]
    exact tabInt_zero fun u => by rw [zero,mul_zero]
  have nb (i u) : (k.basis u).dot (k.N i) = 0 :=
    (dotword ..).trans ((dot_comm ..).trans (congrFun (congrFun nm i) u))
  -- Team blocks
  have bp : TabOp.Blocks b.team b.team k.proj := by
    have bb : TabOp.Blocks b.team b.block B := fun i u ne => by
      have : i ∉ (k.basis u).support := fun hi => ne (h.team_basis u i hi)
      show ((k.basis u i : ℤ) : K) = 0
      rw [Finsupp.notMem_support_iff.mp this, Int.cast_zero]
    exact bb.mul h.team_dual

  have bn : TabOp.Blocks b.team b.team k.N := TabOp.Blocks.eye_blocks.sub bp
  -- Price estimates
  have card : Price (-s.volume) (tabCard b.Index) := by
    rw [tabCard_sum, tabCard_fintype (A := Bool)]
    exact hb.lock_card.add ((Price.natCast _).mono (by eprice [s.weight_pos]))
  have priceP (i j) : Price (-s.ny (s.v 230.301)) (k.proj i j) := by
    have bound := price_tabInt card ((hB.tabRow i).mul (hD.tabCol j))
      (fun u => (Price.intCast (k.basis u i)).mul (h.price_dual u j))
    exact bound.mono (by eprice [s.weight_pos])
  exact {
    lifts_basis := hbasis
    lifts_proj := hP
    lifts_N := hN
    lifts_coeff := hc
    lifts_link := hc.tabRead (.fst .id) (.inl (.snd .id))
    price_proj := priceP
    price_N := by
      intro i j
      unfold N
      refine Price.sub (Price.mono ?_ (show -s.ny (s.v 230.301) ≤ 0 by eprice [s.weight_pos])) (priceP i j)
      split
      · exact .one
      · exact .zero
    price_coeff p u := by
      rw [coeff, Word.dot_def]
      refine Price.sum fun i _ => ?_
      rw [zsmul_eq_mul]
      simpa only [zero_add] using (Price.intCast (b.probe p i)).mul (h.price_dual u i)
    team_proj := bp _ _
    team_N := bn _ _
    team_coeff p u ht := by
      refine (Word.dot_congr (b.probe p) ?_).trans (Word.dot_zero _)
      intro i hi
      exact h.team_dual u i (by rw [team,hb.probe_support p i hi]; exact ht)
    fix i u := (dotword ..).trans ((dot_comm ..).trans (congrFun (congrFun pm i) u))
    dot_N := nb
    clear_N i := ann (hN.tabRow _) (nb i)
    idem_proj i j := congrFun (congrFun pp i) j
    idem_N i j := congrFun (congrFun nn i) j
    expand p i := (dot_comm ..).trans (congrFun (splitCol p) i)
    expand_dot p := acted p _
    clear_dot := ann
  }

end Net

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book
