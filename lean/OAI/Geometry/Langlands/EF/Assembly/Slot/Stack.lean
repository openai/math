module

public import OAI.Geometry.Langlands.EF.Assembly.Slot.Letter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Local parser
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

variable {s : Scale}

namespace Mode

def len (y : Tape) : Mode → Row s → ℕ
  | empty => fun _ => 0
  | packet => fun _ => s.f
  | edge _ => Letters.extent y

def address (y : Tape) : Mode → Row s → ℕ
  | empty => fun _ => 0
  | packet => fun r => rank r * s.f
  | edge _ => Letters.line y

def cord (y : Tape) (m : Mode) (r : Row s) : Cord :=
  ⟨len y m r, fun k => y (address y m r + k.val)⟩

def Good (s : Scale) (y : Tape) : Mode → Prop
  | empty => True
  | packet => True
  | edge w => Letters.Good s w y

lemma short (h : Specs s) (m : Mode) (y : Tape) (g : Good s y m) (r : Row s) :
    len y m r ≤ s.b^80 := by
  cases m with
  | empty => exact Nat.zero_le _
  | packet => exact h.short
  | edge w => exact Letters.Good.short g r

lemma capacity (h : Specs s) (m : Mode) (y : Tape) (g : Good s y m) :
    ∑ᶠ r : Row s, len y m r ≤ used s m * s.Q := by
  cases m with
  | empty => simp [len]
  | packet =>
    rw [used,Nat.div_mul_cancel h.pkt,len,finsum_eq_sum_of_fintype,
      Finset.sum_const,Finset.card_univ,card_row,smul_eq_mul]
  | edge w =>
    rw [len,Letters.Good.length g]
    exact (Nat.le_add_left ..).trans (Letters.room h _)

open Classical in
lemma port (h : Specs s) (m : Mode) (y : Tape) (c : ℕ → Chunk s)
    (w : ∀ k b, c k b = y (k*s.Q+b.val)) :
    h.codec.port c m = if Good s y m then some (cord y m) else none := by
  cases m with
  | empty =>
    rw [ite_eq_left (show Good s y empty from trivial), Codec.port]
    congr 1; funext r
    apply congrArg (Sigma.mk 0)
    funext i; exact Fin.elim0 i
  | packet =>
    rw [ite_eq_left (show Good s y packet from trivial), Codec.port]
    congr 1; funext r
    apply congrArg (Sigma.mk s.f)
    funext k
    rw [w, pkt_val]; rfl
  | edge x =>
    have e : h.codec.decode x (fun i => c i.val) = Letters.read s x y := by
      apply Letters.respect h
      apply chunk_induction
      intro p b
      rw [tape_apply,w]
    rw [Codec.port,e,Letters.read]
    split
    · rename_i g
      rw [ite_eq_left (show Good s y (edge x) from g)]
      rfl
    · rename_i g
      rw [ite_eq_right (show ¬Good s y (edge x) from g)]
      rfl

end Mode

abbrev Pairing (s : Scale) := Row s × Port s

namespace Hand

variable {j : ℕ} (x : Hand s j)

def mode (i) := x.1.2.mode i
def index (i) := x.1.2.start i * s.Q
def offset := x.1.2.total * s.Q
def reel (i : Port s) : Tape := fun k => tape x.2 (x.index i + k)

structure Ok : Prop where
  every (i) : (x.mode i).Good s (x.reel i)
  rest : ∀ k ≥ x.offset, tape x.2 k = false

def rawLen (p : Pairing s) := (x.mode p.2).len (x.reel p.2) p.1
def rawAdr (p : Pairing s) :=
  x.index p.2 + (x.mode p.2).address (x.reel p.2) p.1

def source (p : Pairing s) : Pairing s :=
  (p.1 + x.1.2.mask p.2, p.2)

def len (p) := x.rawLen (x.source p)
def adr (p) := x.rawAdr (x.source p)
def dataLine (p : Pairing s) : Cord :=
  ⟨x.len p, fun k => tape x.2 (x.adr p + k.val)⟩

lemma dataLine_eq (p : Pairing s) :
    x.dataLine p = (x.mode p.2).cord (x.reel p.2) (x.source p).1 := by
  apply congrArg (Sigma.mk (x.len p))
  funext k
  rw [adr,rawAdr,add_assoc]; rfl

lemma short (h : Specs s) (ok : x.Ok) (p : Pairing s) : x.len p ≤ s.b^80 :=
  Mode.short h _ _ (ok.every _) _

lemma volume (h : Specs s) (ok : x.Ok) (i : Port s) :
    ∑ᶠ r : Row s, x.len (r,i) ≤ used s (x.mode i) * s.Q := by
  refine le_trans (le_of_eq ?_) (Mode.capacity h _ _ (ok.every i))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Equiv.sum_comp (Equiv.addRight (x.1.2.mask i)) ((x.mode i).len (x.reel i))

open Classical in
def value (d : Dict s) : ℤ :=
  if !x.1.1 then 1
  else if x.Ok then ∏ᶠ r, d.read x.1.2.1 r (fun i => x.dataLine (r,i)) else 0

end Hand

namespace Ask

variable {j : ℕ} (a : Ask s j) (file : File s)

lemma buffer_eq (k) (b) :
    a.buffer file k b = tape (a.hand file).2 (k*s.Q+b.val) := by
  by_cases e : k < size s j
  · exact (tape_apply (a.hand file).2 ⟨k,e⟩ _).symm
  rw [buffer, dite_eq_right e, tape, dite_eq_right]
  exact not_lt.mpr ((Nat.mul_le_mul_right _ (le_of_not_gt e)).trans (Nat.le_add_right ..))

open Classical in
lemma port_eq (h : Specs s) (i : Port s) :
    let x := a.hand file
    a.port h.codec file i =
      if (x.mode i).Good s (x.reel i) then some ((x.mode i).cord (x.reel i)) else none := by
  apply Mode.port
  intro k b
  rw [buffer_eq, add_mul, add_assoc]; rfl

lemma checks_iff (h : Specs s) :
    a.Checks h.codec file ↔ (a.hand file).Ok := by
  constructor
  · rintro ⟨p,t⟩
    refine ⟨fun i => ?_, fun k e => ?_⟩
    · by_contra g; exact p i ((a.port_eq file h i).trans (ite_eq_right g))
    · let b : Fin s.Q := ⟨_, Nat.mod_lt k h.q⟩
      have eq : k / s.Q * s.Q + b.val = k := Nat.div_add_mod' ..
      have := t (k / s.Q) ((Nat.le_div_iff_mul_le h.q).mpr e) b
      rwa [buffer_eq,eq] at this
  · intro ok
    exact ⟨fun i => by rw [port_eq, ite_eq_left (ok.every i)]; simp,
      fun k e b => by rw [buffer_eq]; exact ok.rest _ ((Nat.mul_le_mul_right _ e).trans (Nat.le_add_right ..))⟩

lemma eval_eq (h : Specs s) (d : Dict s) :
    a.eval h.codec d file = (a.hand file).value d := by
  rw [eval, Hand.value, checks_iff]
  congr 1
  split
  · rename_i ok
    apply finprod_congr; intro r
    apply congrArg (d.read _ _)
    funext i
    rw [port_eq, ite_eq_left (ok.every i), Hand.dataLine_eq]
    rfl
  · rfl

lemma offset_le (ha : a.Valid) : (a.hand file).offset ≤ cap s j :=
  (Nat.mul_le_mul_right _ ha.1).trans (Nat.div_mul_le_self ..)

end Ask
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Dictionary query stack

To amortize destination width in tagged lookup, pack multiple row queries
into one query word. Rows are assigned by offsets; cells labelled by
(row, port, local offset).
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

namespace Hand

variable {s : Scale} {j : ℕ} (x : Hand s j)

def length (r : Row s) := ∑ᶠ i, (x.len (r,i) + 1)
def head := start rank x.length
def bucket (r) := x.head r / slab s

def low (p : Pairing s) :=
  x.head p.1 + start Fin.val (fun i => x.len (p.1,i)+1) p.2
def high (p) := x.low p + (x.len p+1)

lemma low_le (p) : x.head p.1 ≤ x.low p := Nat.le_add_right ..

lemma high_le (p) : x.high p ≤ x.head p.1 + x.length p.1 := by
  rw [high,low,add_assoc]
  exact Nat.add_le_add_left (start_final Fin.val (fun i => x.len (p.1,i)+1) p.2) _

private lemma unique (p z) (h : x.low p < x.high z) (g : x.low z < x.high p) : p = z := by
  rcases p with ⟨r,i⟩
  rcases z with ⟨u,k⟩
  have e : r = u := start_unique rank x.length rank_inj
    (((x.low_le _).trans_lt h).trans_le (x.high_le _))
    (((x.low_le _).trans_lt g).trans_le (x.high_le _))
  subst u
  simp only [high,low,add_assoc, add_lt_add_iff_left] at h g
  exact Prod.ext rfl (start_unique _ _ Fin.val_injective h g)

abbrev Position (s : Scale) (j : ℕ) := Fin (rounds s j) × Fin (2*slab s)
def indexOf (u : Position s j) := u.1.val * slab s + u.2.val

def Here (u) (p) :=
  x.bucket p.1 = u.1.val ∧ x.low p ≤ indexOf (s := s) (j := j) u ∧ indexOf u < x.high p

open Classical in
def select (f : Pairing s → ℕ) (u) := ∑ᶠ p, if x.Here u p then f p else 0

lemma select_eq {u p} (h : x.Here u p) (f) : x.select f u = f p := by
  rw [select,finsum_eq_sum_of_fintype,Finset.sum_eq_single_of_mem p (Finset.mem_univ _),
    ite_eq_left h]
  intro z _ n
  exact ite_eq_right fun g => n (x.unique _ _ (g.2.1.trans_lt h.2.2) (h.2.1.trans_lt g.2.2))

def inner (u) := indexOf u - x.select x.low u

def stamp (u : Position s j) : Cell s :=
  (BitVec.ofNat _ (x.select (fun p => rank p.1 + 1) u),
    BitVec.ofNat _ (x.select (fun p => p.2.val) u),
    BitVec.ofNat _ (x.inner u),
    tape x.2 (x.select x.adr u + x.inner u))

open Classical in
def note (q : Fin (rounds s j)) : Note s :=
  ((x.1.1, decide x.Ok), x.1.2.1, fun k => x.stamp (q,k))

variable (h : Specs s) (ok : x.Ok)
include h ok

lemma length_le (r) : x.length r ≤ slab s := by
  rw [length, finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum fun i _ => Nat.add_le_add_right (x.short h ok (r,i)) 1).trans ?_
  simpa using h.pace

lemma total : (∑ᶠ r, x.length r) ≤ x.offset + s.P * ports s := by
  simp only [length,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  apply Nat.add_le_add
  · rw [Finset.sum_comm,offset,Meta.total,finsum_eq_sum_of_fintype,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [← finsum_eq_sum_of_fintype]
      exact x.volume h ok i
  · rw [← card_row (s := s)]; simp

lemma bucket_lt (hj : j < classes s) (offset : x.offset ≤ cap s j) (r) :
    x.bucket r < rounds s j := by
  rw [bucket,rounds,Nat.lt_succ_iff]
  apply Nat.div_le_div_right
  have : x.head r ≤ ∑ᶠ r, x.length r :=
    (Nat.le_add_right ..).trans (start_final rank x.length r)
  rw [two_mul]
  exact this.trans ((x.total h ok).trans (Nat.add_le_add offset (h.line ⟨_,hj⟩)))

lemma stamp_eq {u p} (e : x.Here u p) :
    (x.stamp u).1.toNat = rank p.1 + 1 ∧
    (x.stamp u).2.1.toNat = p.2.val ∧
    (x.stamp u).2.2.1.toNat = indexOf u - x.low p ∧
    (x.stamp u).2.2.2 = tape x.2 (x.adr p + (indexOf u - x.low p)) := by
  have d : indexOf u - x.low p ≤ x.len p := by
    have := e.2.2; unfold high at this; omega
  simp only [stamp, inner, x.select_eq e, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt ((Nat.succ_le_of_lt (rank_lt p.1)).trans_lt h.pmark),
    Nat.mod_eq_of_lt (p.2.isLt.trans h.imark),
    Nat.mod_eq_of_lt (d.trans_lt ((x.short h ok p).trans_lt h.lens)), trivial⟩

omit h ok in
lemma here_of_stamp {u} (e : (x.stamp u).1.toNat ≠ 0) : ∃ p, x.Here u p := by
  by_contra! n
  simp [stamp,select,n] at e

lemma reach (p : Pairing s) (q : Fin (rounds s j)) (e : x.bucket p.1 = q.val)
    (b) (hb : b ≤ x.len p) :
    ∃ k, x.Here (q,k) p ∧ indexOf (q,k) - x.low p = b := by
  have lo : q.val * slab s ≤ x.head p.1 := e ▸ Nat.div_mul_le_self _ _
  have hi : x.head p.1 < q.val * slab s + slab s := by
    rw [← Nat.succ_mul, ← e, ← Nat.div_lt_iff_lt_mul h.pos]
    exact Nat.lt_succ_self _
  have := x.length_le h ok p.1
  have := x.low_le p
  have := x.high_le p
  unfold high at this
  let k : Fin (2*slab s) := ⟨x.low p + b - q.val * slab s, by omega⟩
  refine ⟨k, ⟨e, ?_, ?_⟩, ?_⟩ <;> dsimp only [indexOf,k,high] <;> omega

end Hand

variable {s : Scale}

namespace Note

def Get (n : Note s) (p : Pairing s) (b : ℕ) (v : Bool) : Prop :=
  ∃ k,
    let c := n.2.2 k
    c.1.toNat = rank p.1 + 1 ∧ c.2.1.toNat = p.2.val ∧ c.2.2.1.toNat = b ∧ c.2.2.2 = v

def Active (n : Note s) (r : Row s) := ∃ i v, n.Get (r,i) 0 v

open Classical in
def span (n : Note s) (p : Pairing s) :=
  if e : ∃ l, ∀ b, (∃ v, n.Get p b v) ↔ b ≤ l then Classical.choose e else 0

open Classical in
def decode (n : Note s) (p : Pairing s) : Cord :=
  ⟨n.span p, fun k => decide (n.Get p k.val true)⟩

open Classical in
def response (d : Dict s) (n : Note s) : ℤ :=
  if !n.1.1 then 1 else if n.1.2 then
    ∏ᶠ r, if n.Active r then d.read n.2.1 r (fun i => n.decode (r,i)) else (1:ℤ)
  else 0

lemma small (d : Dict s) (n : Note s) : |response d n| ≤ 1 := by
  rw [response]; split
  · simp
  split
  · rw [finprod_eq_prod_of_fintype,Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro r _
    split
    · exact d.small ..
    · simp
  · simp

end Note

namespace Hand

variable {j : ℕ} (x : Hand s j) (h : Specs s) (ok : x.Ok)
include h ok

lemma get (q) (p : Pairing s) (b v) :
    (x.note q).Get p b v ↔ x.bucket p.1 = q.val ∧ b ≤ x.len p ∧ tape x.2 (x.adr p + b) = v := by
  unfold Note.Get; dsimp only [note]
  constructor
  · rintro ⟨k,a,i,l,val⟩
    obtain ⟨z,e⟩ := x.here_of_stamp (u := (q,k)) (by rw [a]; omega)
    obtain ⟨r',i',l',v'⟩ := x.stamp_eq h ok e
    cases show p = z from Prod.ext (rank_inj (Nat.succ.inj (a.symm.trans r')))
      (Fin.ext (i.symm.trans i'))
    rw [l.symm.trans l']
    refine ⟨e.1, ?_, v'.symm.trans val⟩
    have := e.2.2; unfold high at this; omega
  · rintro ⟨a,l,rfl⟩
    obtain ⟨k,e,rfl⟩ := x.reach h ok _ _ a _ l
    exact ⟨k,x.stamp_eq h ok e⟩

lemma active (q r) :
    (x.note q).Active r ↔ x.bucket r = q.val := by
  have : Nonempty (Port s) := ⟨⟨0,h.ink⟩⟩
  simp [Note.Active,x.get h ok]

omit h ok in
private lemma sigma (l l' : ℕ) (e : l = l') (f g : ℕ → Bool) (a : ∀ b < l', f b = g b) :
    (⟨l,fun k => f k.val⟩ : Cord) = ⟨l', fun k => g k.val⟩ := by
  cases e
  exact congrArg (Sigma.mk _) (funext fun _ => a _ (Fin.isLt _))

lemma decode (q) (p : Pairing s) (a : x.bucket p.1 = q.val) :
    (x.note q).decode p = x.dataLine p := by
  have P (b) : (∃ v, (x.note q).Get p b v) ↔ b ≤ x.len p := by
    simp [x.get h ok, a]
  have e : (x.note q).span p = x.len p := by
    rw [Note.span]
    split
    · rename_i g
      have := Classical.choose_spec g
      exact le_antisymm ((P _).mp ((this _).mpr le_rfl)) ((this _).mp ((P _).mpr le_rfl))
    · rename_i g; exact (g ⟨_,P⟩).elim
  classical
  apply sigma _ _ e (fun b => decide ((x.note q).Get p b true)) (fun b => tape x.2 (x.adr p+b))
  intro b hb
  simp [x.get h ok,a,hb.le]

omit ok in
lemma answers (hj : j < classes s) (offset : x.offset ≤ cap s j) (d : Dict s) :
    (∏ᶠ q, Note.response d (x.note q)) = x.value d := by
  classical
  rw [value, finprod_eq_prod_of_fintype]
  by_cases lit : x.1.1 = true
  · rw [ite_eq_right (by simp [lit])]
    split
    · rename_i g
      have resp (q) :
          Note.response d (x.note q) =
            ∏ r, if x.bucket r = q.val then d.read x.1.2.1 r (fun i => x.dataLine (r,i)) else 1 := by
        rw [Note.response, ite_eq_right (by simp [note,lit]), ite_eq_left (by simp [note,g]),
          finprod_eq_prod_of_fintype]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [x.active h g]
        split

        · rename_i a
          exact congrArg (d.read _ _) (funext fun _ => x.decode h g _ _ a)
        · rfl
      simp_rw [resp]
      rw [Finset.prod_comm,finprod_eq_prod_of_fintype]
      refine Finset.prod_congr rfl fun r _ => ?_
      let b : Fin (rounds s j) := ⟨_,x.bucket_lt h g hj offset r⟩
      rw [Finset.prod_eq_single_of_mem b (Finset.mem_univ _), ite_eq_left (show x.bucket r = b.val from rfl)]
      intro q _ ne; exact ite_eq_right fun e => ne (Fin.ext e.symm)
    · rename_i g
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0,Nat.zero_lt_succ _⟩ : Fin (rounds s j)))
      simp [Note.response,note,g,lit]
  · simp [Note.response,note,lit]

end Hand
end OAI.Geometry.Langlands.EF.Assembly.Slot
