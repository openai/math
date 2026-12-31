module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.Roles

/-!
# Encrypted nodes

## Records

A **station** is a chart with a key choice. At each station
we store a message (state and tag) and role.

Two neighboring stations are **linked**: distinct keys,
each corresponding channel free between the two charts.
For this pair of records we get:

* alignment permuting roles;
* blindness;
* a data recovery procedure, given only the projection (cut)
  of the first record. It will recover enough of the message,
  and recover the role up to changes unimportant for computing
  the second record on the target segment.

Then (second part below): Re-encryption between nodes.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC

variable {K : ℕ}

/-! ### Splitting up the state -/

structure Close (n : ℕ) (s : Finset (Fin K)) (x y : State) : Prop where
  ptr : x.1 = y.1
  mem : Agrees n s x.2 y.2

theorem Close.mono {n s} {t : Finset (Fin K)} {x y}
    (h : Close n s x y) (ht : t ⊆ s) : Close n t x y := ⟨h.ptr, h.mem.mono ht⟩

theorem Close.refl (n) (s : Finset (Fin K)) (x) : Close n s x x :=
  ⟨rfl, Agrees.refl ..⟩

def chunk (n x : ℕ) (j : Fin K) : ℕ :=
  bits n (fun i => x.testBit (n * j.val + i))

/-- One plaintext symbol per segment (with pointer duplicated). -/
def plain (n : ℕ) (x : State) : Row K :=
  fun j => 2 ^ n * x.1 + chunk n x.2 j

def stitch (n : ℕ) (j : Fin K) (p : Row K) : State :=
  (p j / 2 ^ n, bits (K * n) fun i =>
    if h : i < K * n then (p (seg h)).testBit (i % n) else false)

theorem chunk_lt (n x) (j : Fin K) : chunk n x j < 2 ^ n :=
  Nat.size_le.mp (size_bits ..)

theorem plain_lt {n} {x : State} (hx : x.1 < 2 ^ n) (j : Fin K) :
    plain n x j < 2 ^ n * 2 ^ n := pair_lt hx (chunk_lt ..)

theorem Close.plain {n s x y} (h : Close n s x y) {j : Fin K} (hj : j ∈ s) :
    plain n x j = plain n y j := by
  unfold Code.plain
  rw [h.ptr]
  apply congrArg
  apply Nat.eq_of_testBit_eq
  intro i
  rw [chunk, chunk, testBit_bits, testBit_bits]
  split
  · rename_i hi
    apply h.mem (pair_lt j.isLt hi)
    simpa only [seg, pair_div _ hi, Fin.eta]
  · rfl

theorem size_stitch (n) (j : Fin K) (p) :
    (stitch n j p).2.size ≤ K * n := by
  dsimp only [stitch]
  exact size_bits ..

theorem close_stitch {n s x} {p : Row K} (hp : ∀ i ∈ s, p i = plain n x i)
    {j} (hj : j ∈ s) : Close n s x (stitch n j p) where
  ptr := by
    change _ = p j / _
    rw [hp j hj]; exact (pair_div _ (chunk_lt ..)).symm
  mem i hi hs := by
    have hn := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    have h := Nat.mod_lt i hn
    simp only [stitch, testBit_bits, ite_eq_left hi, dite_eq_left hi, hp _ hs, plain,
      Nat.testBit_two_pow_mul_add _ (chunk_lt ..), ite_eq_left h]
    rw [chunk, testBit_bits, ite_eq_left h]
    simp only [seg, Nat.div_add_mod]

/-! ### Stations, cuts and records -/

structure Station where
  chart : Chart
  key : Key

/-- Ciphertexts retained on a cut. -/
def window (D : ℕ) (q : Slot K) (g : Guard K) : Guard K :=
  insert q.1 (if g.card ≤ D then g else ∅)

theorem window_self (D) (q : Slot K) (g) : q.1 ∈ window D q g :=
  Finset.mem_insert_self ..

theorem window_sub {D} (q : Slot K) {g : Guard K} (hg : g.card ≤ D) :
    g ⊆ window D q g := by
  rw [window, ite_eq_left hg]
  exact Finset.subset_insert ..

theorem window_card (D) (q : Slot K) (g) : (window D q g).card ≤ D + 1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (by
    split
    · assumption
    · exact Nat.zero_le _) _)

def Station.rule (S : Station) (D : ℕ) : Rule K where
  coin := S.key.1
  keep q g r :=
    match r.2 with
    | .coin c => decide (c ≠ S.key.1 ∨ r.1 = q.1)
    | .cipher => decide (r.1 ∈ window D q g)
    | _ => true

abbrev Message := State × ℕ

def Goods.seed (g : Goods K) (k : Key) : Row K :=
  g k.1 (lane k.2)

namespace Deck
variable (d : Deck K) (n : ℕ)

attribute [local irreducible] goods plain

def record (k : Key) (g : Goods K) (p : Message) : Buf K :=
  fun (j, col) => match col with
  | .cmd => p.2
  | .cipher => d.encrypt n k.1 (g.seed k) j (plain n p.1 j)
  | .coin c => g c 0 j
  | .seed t => g.seed t j

def store (S : Station) (p : Message) (a : ℕ) :=
  d.record n S.key (d.goods n S.chart a) p

def seedRow (k : Key) (u : Buf K) : Row K :=
  fun j => u (j, .seed k)

def extract (u : Buf K) : Goods K := fun c l =>
  if l = 0 then coins c u
  else seedRow (c, decide (l = 2)) u

def decrypts (k : Key) (u : Buf K) : Row K :=
  fun j => d.decrypt n k.1 (seedRow k u) j (u (j, .cipher))

/-- Tentative recovery of state and role from a cut for segment `i`. -/
def load (S : Station) (i : Fin K) (u : Buf K) : State × ℕ :=
  (stitch n i (d.decrypts n S.key u), d.role n S.chart (extract u))

structure Link (k : Leg) (S T : Station) : Prop where
  ne : S.key ≠ T.key
  src : d.Free n k S.chart T.chart S.key.1
  tgt : d.Free n k S.chart T.chart T.key.1

variable {k : Leg} {S T : Station} {s : Guard K} {p p' : Message}

variable {d n} in
theorem Link.symm (h : d.Link n k S T) : d.Link n k T S :=
  ⟨h.ne.symm, h.tgt.symm, h.src.symm⟩

theorem store_cmd (S p a i) : d.store n S p a (i, .cmd) = p.2 := rfl

theorem coins_record (c k g p) : coins c (d.record n k g p) = g c 0 := rfl

theorem coins_store (c S p a) :
    coins c (d.store n S p a) = d.goods n S.chart a c 0 := rfl

theorem size_store (hn : 27 ≤ 6 * n) (S) {a} (ha : a < d.q n)
    (hp : p.2.size ≤ 6 * n) (q) : (d.store n S p a q).size ≤ 6 * n := by
  have h (c l i) : (d.goods n S.chart a c l i).size ≤ 6 * n :=
    d.size_cell n c hn (d.goods_mem n S.chart ha c l i)
  obtain ⟨i, col⟩ := q
  cases col with
  | cmd => exact hp
  | cipher =>
    dsimp only [store, record]
    exact d.size_encrypt ..
  | coin c => exact h c 0 i
  | seed t => exact h t.1 (lane t.2) i

theorem match_record {k : Key} {g h : Goods K}
    (hg : ∀ i ∈ s, ∀ c l, g c l i = h c l i)
    (ht : p.2 = p'.2)
    (hx : ∀ i ∈ s, d.encrypt n k.1 (g.seed k) i (plain n p.1 i) =
      d.encrypt n k.1 (h.seed k) i (plain n p'.1 i)) :
    Match s (d.record n k g p) (d.record n k h p') := by
  intro i hi col
  cases col with
  | cmd => exact ht
  | cipher => exact hx i hi
  | coin c => exact hg i hi c 0
  | seed t => exact hg i hi t.1 (lane t.2)

theorem store_close (S a) (hx : Close n s p.1 p'.1) (ht : p.2 = p'.2) :
    Match s (d.store n S p a) (d.store n S p' a) :=
  d.match_record n (fun _ _ _ _ => rfl) ht (fun _ hi => by rw [hx.plain hi])

variable {D : ℕ} {q : Slot K} {w : Guard K}

theorem cut_eq {g h : Goods K} (hx : Close n (window D q w) p.1 p'.1)
    (ht : p.2 = p'.2) (hs : ∀ t, g.seed t = h.seed t)
    (hc : ∀ c i, c ≠ S.key.1 ∨ i = q.1 → g c 0 i = h c 0 i) :
    (S.rule D).cut q w (d.record n S.key g p) =
      (S.rule D).cut q w (d.record n S.key h p') := by
  funext r
  rw [Rule.cut, Rule.cut]
  split
  · rename_i hr
    obtain ⟨i, col⟩ := r
    cases col with
    | cmd => exact ht
    | seed t => exact congrFun (hs t) _
    | coin c => exact hc c i (of_decide_eq_true hr)
    | cipher =>
      dsimp only [record]
      rw [hs, hx.plain (of_decide_eq_true hr)]
  · rfl

theorem cut_store_close (S : Station) (a) (hx : Close n (window D q w) p.1 p'.1)
    (ht : p.2 = p'.2) :
    (S.rule D).cut q w (d.store n S p a) =
      (S.rule D).cut q w (d.store n S p' a) :=
  d.cut_eq n hx ht (fun _ => rfl) (fun _ _ _ => rfl)

namespace Edit
variable {c : Channel} {l : Lane} {t : Key} {g h : Goods K} {f : Row K → Row K}

theorem same_at (e : Edit c l f g h) {i}
    (he : g c l i = f (g c l) i) (t m) : g t m i = h t m i := by
  by_cases hc : t = c ∧ m = l
  · obtain ⟨rfl, rfl⟩ := hc
    rw [e.self]
    exact he
  · rw [e.other hc]

theorem seed_of_coin (e : Edit c 0 f g h) (t) : g.seed t = h.seed t :=
  e.other (fun h => lane_ne _ h.2)

theorem coin_of_seed (e : Edit t.1 (lane t.2) f g h) (c) : g c 0 = h c 0 :=
  e.other (fun h => lane_ne _ h.2.symm)

theorem seed_other (e : Edit t.1 (lane t.2) f g h) {t'} (hne : t ≠ t') :
    g.seed t' = h.seed t' :=
  e.other (fun h => hne (Prod.ext h.1.symm (lane_inj h.2.symm)))

theorem coin_match (e : Edit c 0 f g h) (hf : ∀ i ∈ s, ∀ r, r i = f r i)
    (t p) : Match s (d.record n t g p) (d.record n t h p) :=
  d.match_record n (fun i hi => e.same_at (hf i hi _)) rfl
    (fun _ _ => by rw [e.seed_of_coin])

theorem coin_cut (D q w) (e : Edit S.key.1 0 f g h)
    (hf : ∀ r, r q.1 = f r q.1) (p) :
    (S.rule D).cut q w (d.record n S.key g p) =
      (S.rule D).cut q w (d.record n S.key h p) := by
  apply d.cut_eq n (Close.refl ..) rfl e.seed_of_coin
  intro c i hi
  rcases hi with h | rfl
  · rw [e.other (fun h' => h h'.1)]
  · exact e.same_at (hf _) _ _

end Edit

/-! ### Decoding a cut -/

def clearCoins (j : Fin K) (r : Row K) : Row K :=
  fun i => if i = j then r i else 0

theorem clear_mem (c j) ⦃r⦄ (hr : (d.row n c 0).has r) :
    (d.row n c 0).has (clearCoins j r) := by
  intro i
  rw [clearCoins]
  split
  · exact hr i
  · exact d.coin_zero ..

theorem cut_seed (S : Station) (D q w t g p) :
    seedRow t ((S.rule D).cut q w (d.record n S.key g p)) = g.seed t := rfl

theorem extract_cut (D q w) {g h} (e : Edit S.key.1 0 (clearCoins q.1) g h) (p) :
    extract ((S.rule D).cut q w (d.record n S.key g p)) = h := by
  funext c l
  rw [extract]
  split
  · subst l
    funext i
    simp only [coins, Rule.cut, Station.rule, record, decide_eq_true_eq]
    by_cases hc : c = S.key.1
    · subst c
      simp only [ne_eq, not_true_eq_false, false_or, e.self, clearCoins]
    · rw [ite_eq_left (Or.inl hc), e.other (fun h => hc h.1)]
  · rename_i hl
    have hb : lane (decide (l = 2)) = l := by
      revert hl
      exact (by decide : ∀ l : Lane, l ≠ 0 → lane (decide (l = 2)) = l) l
    rw [cut_seed, e.seed_of_coin]
    exact congrArg (h c) hb

theorem decrypts_cut (hn : d.scale ≤ 2 ^ n) {p : Message} (hp : p.1.1 < 2 ^ n)
    (S : Station) (g) {i} (hi : i ∈ window D q w) :
    d.decrypts n S.key ((S.rule D).cut q w (d.record n S.key g p)) i = plain n p.1 i := by
  rw [decrypts, cut_seed, Rule.cut]
  have hk : (S.rule D).keep q w (i, .cipher) = true := decide_eq_true hi
  rw [ite_eq_left hk]
  exact d.decrypt_encrypt n _ hn _ i (plain_lt hp i)

variable {d n} in
/-- Recovery from projections. -/
theorem Link.recovers (H : d.Link n k S T) (hn : d.scale ≤ 2 ^ n)
    {p : Message} (hp : p.1.1 < 2 ^ n) {a} (ha : a < d.q n) (D q w) :
    let z := d.load n S q.1 ((S.rule D).cut q w (d.store n S p a))
    Close n (window D q w) p.1 z.1 ∧
    z.1.2.size ≤ K * n ∧
    d.cross n k z.2 = d.cross n k a ∧
    ∀ y, d.store n T y a q = d.store n T y z.2 q := by
  dsimp only [load, store]
  refine ⟨close_stitch (fun _ hi => d.decrypts_cut n hn hp S _ hi) (window_self ..),
    size_stitch .., ?_⟩
  obtain ⟨a', ha', hc, es, et⟩ := H.src.edit (d.clear_mem n _ q.1) ha
  rw [d.extract_cut n D q w es, d.role_goods n S.chart ha']
  refine ⟨hc, fun y => ?_⟩
  have hf : ∀ i ∈ ({q.1} : Guard K), ∀ r, r i = clearCoins q.1 r i :=
    fun _ hi _ => (ite_eq_left (Finset.mem_singleton.mp hi)).symm
  exact (et.coin_match d n hf T.key y).at_slot (Finset.mem_singleton_self _)

/-! ### Security -/

variable {d n}

/-- At fixed messages, adjust total noise in the source. Both records
stay matched, cuts on the source do not change at the given query. -/
theorem Link.blind (H : d.Link n k S T) (D q) (hs : s.card ≤ d.T) (b p y δ) :
    ∃ σ : Equiv.Perm (d.Pop n k b), ∀ a,
      Match s (d.store n S p a.val) (d.store n S p (σ a).val) ∧
      Match s (d.store n T y a.val) (d.store n T y (σ a).val) ∧
      (∀ w, (S.rule D).cut q w (d.store n S p a.val) =
        (S.rule D).cut q w (d.store n S p (σ a).val)) ∧
      noise S.key.1 (coins S.key.1 (d.store n S p (σ a).val)) =
        noise S.key.1 (coins S.key.1 (d.store n S p a.val)) + δ := by
  have hs' : (insert q.1 s).card ≤ d.T + 1 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right hs _)
  obtain ⟨f, hf, he⟩ := d.blind n S.key.1 hs' δ
  obtain ⟨σ, hσ⟩ := H.src.perm hf b
  have hh (i) (hi : i ∈ s) (r) : r i = f r i := (he r).1 i (Finset.mem_insert_of_mem hi)
  refine ⟨σ, fun a => ⟨(hσ a).1.coin_match d n hh S.key p, (hσ a).2.coin_match d n hh T.key y,
    fun w => (hσ a).1.coin_cut d n D q w
      (fun r => (he r).1 _ (Finset.mem_insert_self ..)) p, ?_⟩⟩
  rw [coins_store, coins_store, (hσ a).1.self]
  exact (he _).2

def Aligned (s : Guard K) (u v : Buf K) : Prop :=
  Match s u v ∧ ∀ c, coins c u = coins c v

theorem Aligned.trans {u v w : Buf K} (h : Aligned s u v)
    (h' : Aligned s v w) : Aligned s u w :=
  ⟨h.1.trans h'.1, fun c => (h.2 c).trans (h'.2 c)⟩

/-- Align source by changing a free key lane; target uses a different key. -/
theorem Link.align_one (H : d.Link n k S T) (hs : s.card ≤ d.T + 1) (b)
    (hp : p.2 = p'.2) (y) :
    ∃ σ : Equiv.Perm (d.Pop n k b), ∀ a,
      Aligned s (d.store n S p a.val) (d.store n S p' (σ a).val) ∧
      Aligned s (d.store n T y a.val) (d.store n T y (σ a).val) := by
  obtain ⟨f, hf, he⟩ := d.align n S.key.1 (lane_ne S.key.2) hs (plain n p.1) (plain n p'.1)
  obtain ⟨σ, hσ⟩ := H.src.perm hf b
  refine ⟨σ, fun a => ?_⟩
  obtain ⟨es, et⟩ := hσ a
  have halign := fun χ => he ((d.goods n χ a.val).seed S.key)
    (d.goods_mem n χ a.property.1 S.key.1 (lane S.key.2))
  unfold store
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine d.match_record n ?_ hp ?_
    · exact fun i hi => es.same_at ((halign S.chart).1 i hi)
    intro i hi
    unfold Goods.seed
    rw [es.self]
    exact (halign S.chart).2 i hi
  · simp only [coins_record]
    exact es.coin_of_seed
  · apply d.match_record n (fun i hi => et.same_at ((halign T.chart).1 i hi)) rfl
    intro _ _
    rw [et.seed_other H.ne]
  · simp only [coins_record]
    exact et.coin_of_seed

/-- Align both records. -/
theorem Link.align (H : d.Link n k S T) (hs : s.card ≤ d.T + 1) (b)
    (hp : p.2 = p'.2) {y y' : Message} (hy : y.2 = y'.2) :
    ∃ σ : Equiv.Perm (d.Pop n k b), ∀ a,
      Aligned s (d.store n S p a.val) (d.store n S p' (σ a).val) ∧
      Aligned s (d.store n T y a.val) (d.store n T y' (σ a).val) := by
  obtain ⟨σ, hσ⟩ := H.align_one hs b hp y
  obtain ⟨τ, hτ⟩ := H.symm.align_one hs b hy p'
  exact ⟨σ.trans τ, fun a => ⟨(hσ a).1.trans (hτ _).2, (hσ a).2.trans (hτ _).1⟩⟩

end Deck
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

/-!
## Re-encryption between nodes

On each leg, a node consists of a record station, a face (which
of the two states is stored), and whether to store the authorized
command for display. We show any two nodes at linked stations
give an arrow satisfying the hypotheses of the secure XOR
compiler.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

variable {K : ℕ} {A : Type}

/-! ### Left and right faces -/

section
variable (M : Mealy K A)

/-- Given a crossing indicator `b` and a state on face `e`,
the two states. `false` for left, `true` for right. On crossing,
right is one step from left. -/
def span (b e : Bool) (x : State) (f : Bool) : State :=
  if f = e then x
  else if b then (if f then M.step x else M.back x)
  else x

theorem span_self (b e x) : span M b e x e = x := ite_eq_left rfl

/-- Guard: dependency set of the child forward step. -/
def eyes (z : Bool → State) := M.dep (z false).1

/-- Computing it from a pointer only. -/
def look (b e : Bool) (p : ℕ) := M.dep (if e && b then M.dec p else p)

theorem eyes_span (b e x) : eyes M (span M b e x) = look M b e x.1 := by
  cases e <;> cases b <;> rfl

variable {M} {D : ℕ} (h : M.OK D) {x y : State}
include h

theorem card_look (b e) {p} (hp : p < M.len) : (look M b e p).card ≤ D := by
  apply h.card_dep
  split
  · exact Mealy.dec_lt hp
  · exact hp

theorem valid_span (b e) (hx : M.Valid x) (f) : M.Valid (span M b e x f) := by
  rw [span]
  split; · exact hx
  split
  · split
    · exact h.step hx
    · exact h.back hx
  · exact hx

theorem recenter (b e) (hx : M.Valid x) (f) :
    span M b f (span M b e x f) = span M b e x := by
  funext g
  cases b <;> cases e <;> cases f <;> cases g <;> try rfl
  · exact h.back_step hx
  · exact h.step_back hx

variable {s : Guard K}

theorem span_close {b e} (hx : M.Valid x) (hy : M.Valid y)
    (hs : Close M.width s x y) (hg : look M b e x.1 ⊆ s) (f) :
    Close M.width s (span M b e x f) (span M b e y f) := by
  obtain ⟨p, x⟩ := x; obtain ⟨p', y⟩ := y
  obtain rfl : p = p' := hs.ptr
  cases b <;> cases e <;> cases f <;> try exact hs
  · exact ⟨rfl, h.fwd_dep hx.1 hx.2 hy.2 ((hs.mem.mono hg).union hs.mem)⟩
  · exact ⟨rfl, h.bwd_dep (Mealy.dec_lt hx.1) hx.2 hy.2 ((hs.mem.mono hg).union hs.mem)⟩

theorem emits_close (hx : M.Valid x) (hy : M.Valid y)
    (hs : Close M.width s x y) (hg : M.dep x.1 ⊆ s) :
    M.emit x = M.emit y := by
  obtain ⟨p, x⟩ := x; obtain ⟨p', y⟩ := y
  obtain rfl : p = p' := hs.ptr
  exact h.emit_dep hx.1 hx.2 hy.2 (hs.mem.mono hg)

end

/-! ### Kit and nodes -/

/-- Fixed design parameters. -/
structure Kit (K : ℕ) (A : Type) where
  deck : Deck K
  D : ℕ
  blank : A
  rev : A → A

structure Node where
  station : Station
  face : Bool
  display : Bool

def entry : Leg → Bool
  | .minus => true
  | _ => false

namespace Kit

variable (u : Kit K A) (M : Mealy K A)

/-- Arrow parameters. -/
def world (m : ℕ) (k : Leg) : World K A where
  child := M
  m := m
  w := 6 * M.width
  q := u.deck.q M.width
  cross := u.deck.cross M.width k
  out := k.out M u.blank u.rev
  T := u.deck.T
  cost := depCost u.D

def rule (N : Node) : Rule K := N.station.rule u.D

def react : Leg → A → A
  | .plus => id
  | .minus => u.rev
  | _ => fun _ => u.blank

variable [Finite A] (k : Leg)

/-- Message from crossing indicator and states. -/
def msg (N : Node) (b : Bool) (z : Bool → State) : Message :=
  (z N.face, label (if N.display && b then u.react k (M.emit (z false)) else u.blank))

/-- Message from entry state. -/
def post (N : Node) (b : Bool) (x : State) :=
  u.msg M k N b (span M b (entry k) x)

/-- Record from scenario. -/
def log (N : Node) (x : Input) :=
  u.deck.store M.width N.station (u.post M k N (u.deck.cross M.width k x.2) x.1) x.2

def guard (x : Input) := look M (u.deck.cross M.width k x.2) (entry k) x.1.1

/-- Guarded recovery in the re-encryption arrow. -/
def read (N P : Node) (q : Slot K) (g : Guard K) (v : Buf K) : ℕ :=
  let xa := u.deck.load M.width N.station q.1 v
  let b := u.deck.cross M.width k xa.2
  if g = look M b N.face xa.1.1 then
    u.deck.store M.width P.station (u.msg M k P b (span M b N.face xa.1)) xa.2 q
  else 0

def arrow (N P : Node) : Arrow K :=
  ⟨u.log M k N, u.log M k P, u.guard M k, u.read M k N P⟩

attribute [local irreducible] Deck.store Deck.load Deck.cross

theorem post_tag (N b x) :
    (u.post M k N b x).2 =
      label (if N.display && b then k.out M u.blank u.rev x else u.blank) := by
  cases b
  · simp only [post, msg, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · cases k <;> rfl

theorem tags_eq (N) {b x y}
    (h : b = true → k.out M u.blank u.rev x = k.out M u.blank u.rev y) :
    (u.post M k N b x).2 = (u.post M k N b y).2 := by
  rw [post_tag, post_tag]
  cases b
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rw [h rfl]

theorem display (m) {N : Node} (h : N.display = true) (x j) :
    u.log M k N x (j, .cmd) = label ((u.world M m k).call u.blank x) := by
  rw [log, Deck.store_cmd, post_tag, h, Bool.true_and]
  rfl

theorem msg_close (h : M.OK u.D) {b e x y s} (hx : M.Valid x) (hy : M.Valid y)
    (hs : Close M.width s x y) (hg : look M b e x.1 ⊆ s) (N) :
    Close M.width s (u.msg M k N b (span M b e x)).1 (u.msg M k N b (span M b e y)).1 ∧
      (u.msg M k N b (span M b e x)).2 = (u.msg M k N b (span M b e y)).2 := by
  have close := span_close h hx hy hs hg
  rw [← eyes_span] at hg
  have hem := emits_close h (valid_span h b e hx false) (valid_span h b e hy false)
    (close false) hg
  refine ⟨close _, ?_⟩
  dsimp only [msg]
  rw [hem]

theorem log_pop (N x) {b} (a : u.deck.Pop M.width k b) :
    u.log M k N (x, a.val) =
      u.deck.store M.width N.station (u.post M k N b x) a.val := by
  dsimp only [log]
  rw [a.property.2]

def Linked (N P : Node) := u.deck.Link M.width k N.station P.station

/-! ### Correctness -/

structure OK : Prop where
  ok : M.OK u.D
  fit : M.len.size ≤ M.width
  scale : u.deck.scale ≤ 2 ^ M.width
  coin : 27 ≤ 6 * M.width
  tag : arity A ≤ 6 * M.width

variable {u M k} {m : ℕ} {N P : Node}

namespace OK
variable (h : u.OK M)
include h

theorem size (N) ⦃x⦄ (hx : (u.world M m k).Valid x) (q) :
    (u.log M k N x q).size ≤ (u.world M m k).w := by
  unfold log
  refine u.deck.size_store M.width h.coin N.station hx.2 ?_ q
  rw [post_tag]
  exact (size_label _).trans h.tag

theorem read_correct (L : u.Linked M k N P) (q g) {x}
    (hx : (u.world M m k).Valid x) :
    u.read M k N P q g ((u.rule N).cut q g (u.log M k N x)) =
      if g = u.guard M k x then u.log M k P x q else 0 := by
  let b := u.deck.cross M.width k x.2
  let z := span M b (entry k) x.1
  let y := z N.face
  let v := (u.rule N).cut q g (u.log M k N x)
  change u.read M k N P q g v = _
  dsimp only [read]
  set r := u.deck.load M.width N.station q.1 v
  have hz : span M b N.face y = z :=
    recenter h.ok b (entry k) hx.1 N.face
  have hy : M.Valid y := valid_span h.ok b (entry k) hx.1 N.face
  have hp : (u.post M k N b x.1).1.1 < 2 ^ M.width :=
    hy.1.trans (Nat.size_le.mp h.fit)
  have recov :
      Close M.width (window u.D q g) y r.1 ∧
      r.1.2.size ≤ M.cap ∧ u.deck.cross M.width k r.2 = b ∧
      ∀ p, u.deck.store M.width P.station p x.2 q =
        u.deck.store M.width P.station p r.2 q :=
    Deck.Link.recovers L h.scale hp hx.2 u.D q g
  obtain ⟨hc, hs, hb, he⟩ := recov
  have hg : look M b N.face y.1 = u.guard M k x :=
    (eyes_span M b N.face y).symm.trans ((congrArg (eyes M) hz).trans (eyes_span M ..))
  rw [hb, ← hc.ptr, hg]
  split
  · rename_i heq
    have hsub : look M b N.face y.1 ⊆ window u.D q g := by
      rw [heq, ← hg]
      exact window_sub q (card_look h.ok _ _ hy.1)
    have hr : M.Valid r.1 := ⟨hc.ptr ▸ hy.1, hs⟩
    obtain ⟨hc', ht⟩ := u.msg_close M k h.ok hy hr hc hsub P
    rw [hz] at hc' ht
    symm
    apply (he (u.msg M k P b z)).trans
    exact (u.deck.store_close M.width P.station r.2 hc' ht).at_slot (window_self ..)
  · rfl

theorem locality (k N P m q g j) :
    (u.world M m k).Local fun x y => (u.arrow M k N P).Obs {j} x y ∧
      (u.arrow M k N P).Detail (u.rule N) q g x y := by
  intro a _ p hp
  let b := u.deck.cross M.width k a
  let t := look M b (entry k) p
  let w := window u.D q g
  let s := insert j (t ∪ w)
  have hj : ({j} : Guard K) ⊆ s :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have hw : w ⊆ s := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have ht : t ⊆ s := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hsize : s.card ≤ depCost u.D :=
    calc
      _ ≤ (t ∪ w).card + 1 := Finset.card_insert_le ..
      _ ≤ (u.D + (u.D + 1)) + 1 := Nat.add_le_add_right ((Finset.card_union_le ..).trans
        (Nat.add_le_add (card_look h.ok b (entry k) hp) (window_card u.D q g))) _
      _ ≤ _ := by unfold depCost; omega
  refine ⟨s, hsize, ?_⟩
  intro x y hx hy he
  have close (S) :
      Close M.width s (u.post M k S b (p, x)).1 (u.post M k S b (p, y)).1 ∧
        (u.post M k S b (p, x)).2 = (u.post M k S b (p, y)).2 :=
    u.msg_close M k h.ok (x := (p, x)) (y := (p, y)) ⟨hp, hx⟩ ⟨hp, hy⟩ ⟨rfl, he⟩ ht S
  have both (S) : Match s (u.log M k S ((p, x), a)) (u.log M k S ((p, y), a)) :=
    u.deck.store_close M.width S.station a (close S).1 (close S).2
  refine ⟨⟨(both N).mono hj, (both P).mono hj⟩,
    ⟨⟨?_, (both P).at_slot (hw (window_self ..))⟩, rfl,
      u.deck.cut_store_close M.width N.station a ((close N).1.mono hw) (close N).2⟩⟩
  dsimp only [Arrow.z, arrow, log]
  rw [Deck.coins_store, Deck.coins_store]

theorem arrow_ok (L : u.Linked M k N P) (m) :
    (u.arrow M k N P).OK (u.rule N) (u.world M m k) where
  size_src := h.size N
  size_tgt := h.size P
  read := h.read_correct L
  locality := h.locality k N P m
  align s hs := by
    intro b x y _ _ he
    obtain ⟨σ, hσ⟩ := Deck.Link.align L hs b
      (u.tags_eq M k N he) (u.tags_eq M k P he)
    refine ⟨σ, ?_⟩
    intro a
    have es := (hσ a).1
    have et := (hσ a).2
    rw [← log_pop, ← log_pop] at es et
    exact ⟨⟨es.1, et.1⟩, es.2 _⟩
  blind q s hs b x _ δ := by
    obtain ⟨σ, hσ⟩ := Deck.Link.blind L u.D q hs b
      (u.post M k N b x) (u.post M k P b x) δ
    refine ⟨σ, ?_⟩
    intro a
    have h := hσ a
    simp only [← log_pop] at h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

end OK
end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
