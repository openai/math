module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Book
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Ruler
import OAI.NumberTheory.HeckeWeil.Money

/-!
Layout = atlas, scales, and **plan** of probe shapes at each
(axis, block, history). We will recover each probe/demand/marker
placement of a Book from this data and a frame.

We call a (block, serial number) pair a **token**. For given history a token
is assigned a shape. Within each block, initial serial numbers get the
probe shape in the plan, the rest are empty.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR

variable {g n k : ℕ} {i : Axis g}

abbrev Token (n k : ℕ) := Fin k × Serial n

def Token.pos (i : Axis g) (x : Hist k i.val) (t : Token n k) : Pos n k i :=
  .mk i t.1 x t.2

def Pos.token (p : Pos n k i) : Token n k := (p.block, p.serial)

lemma Token.token_pos (i : Axis g) (x) (t : Token n k) :
    (t.pos i x).token = t := rfl

lemma Pos.pos_token (p : Pos n k i) :
    p.token.pos i p.hist = p := rfl

lemma Token.pos_injective (i : Axis g) (x) :
    Function.Injective (Token.pos (n := n) (k := k) i x) :=
  Function.LeftInverse.injective (token_pos i x)

/-- Tokens of blocks 0 through b-1. -/
def through (b : ℕ) : Finset (Token n k) :=
  Finset.univ.filter (fun t => t.1.val < b)

lemma mem_through {t : Token n k} {b} : t ∈ through b ↔ t.1.val < b := by simp [through]

lemma through_zero : through (n := n) (k := k) 0 = ∅ := by simp [through]

lemma through_all : through (n := n) (k := k) k = Finset.univ :=
  Finset.eq_univ_of_forall fun t => mem_through.mpr t.1.isLt

namespace Pos

def before (p : Pos n k i) : Finset (Token n k) :=
  Finset.univ.filter (fun t => t.pos i p.hist < p)

lemma mem_before {p : Pos n k i} {t} :
    t ∈ p.before ↔ t.pos i p.hist < p := by simp [before]

lemma not_before (p : Pos n k i) : p.token ∉ p.before :=
  fun h => (lt_irrefl p) (mem_before.mp h)

lemma token_before {p q : Pos n k i} (lt : p < q) (e : p.hist = q.hist) :
    p.token ∈ q.before := by
  rw [mem_before, ← e, pos_token]
  exact lt

lemma before_subset {p q : Pos n k i} (lt : p < q) (e : p.hist = q.hist) :
    p.before ⊆ q.before := by
  intro t ht
  rw [mem_before, ← e]
  exact lt_trans (mem_before.mp ht) lt

end Pos

namespace Frame

variable (r : Frame g n k)

def keep (i : Axis g) : Finset (Token n k) :=
  through ((r.block i).val + 1)

def tag (i : Axis g) (x : Hist k i.val) (t : Token n k) : Lab n i :=
  r.extra i (t.pos i x)

/-- Replace one label. -/
def withLab (i : Axis g) (a : Lab n i) : Labs g n :=
  Function.update r.lab i a

/-- Labelling agrees through all axes earlier than l. -/
def Agrees (l : ℕ) (m : Labs g n) : Prop :=
  ∀ j : Axis g, j.val < l → r.lab j = m j

lemma withLab_self (i) (a) : r.withLab i a i = a := Function.update_self ..

lemma withLab_lab (i) : r.withLab i (r.lab i) = r.lab := Function.update_eq_self ..

lemma withLab_zero (hi : i ≠ 0) (a) : r.withLab i a 0 = r.lab 0 :=
  Function.update_of_ne hi.symm ..

lemma agrees_lab (l) : r.Agrees l r.lab := fun _ _ => rfl

lemma agrees_with (i a) : r.Agrees i.val (r.withLab i a) :=
  fun j lt => (Function.update_of_ne (show j < i from lt).ne ..).symm

variable {r} {s : Frame g n k} {m : Labs g n} {l l' : ℕ}

lemma Agrees.mono (e : r.Agrees l m) (le : l' ≤ l) : r.Agrees l' m :=
  fun _ lt => e _ (lt.trans_le le)

lemma Agrees.prev (e : r.Agrees (l+1) m) : r.Agrees l m :=
  e.mono (Nat.le_succ _)

lemma Agrees.pair (e : r.Agrees (i.val + 1) m) : Match i r.lab m :=
  ⟨e 0 (Nat.zero_lt_succ _), e i (Nat.lt_succ_self _)⟩

lemma keep_token {p : Pos n k i} (le : p.block ≤ r.block i) :
    p.token ∈ r.keep i :=
  mem_through.mpr (Nat.lt_succ_of_le le)

lemma keep_before {p : Pos n k i} (le : p.block ≤ r.block i) :
    p.before ⊆ r.keep i :=
  fun _ h => keep_token ((Pos.block_mono (Pos.mem_before.mp h).le).trans le)

lemma At.lab (e : r.At s i) : r.lab i = s.lab i :=
  congrFun e.2 _

lemma At.tag (e : r.At s i) (x t) : r.tag i x t = s.tag i x t :=
  congrFun e.2 _

lemma At.keep (e : r.At s i) : r.keep i = s.keep i := by
  unfold Frame.keep; rw [e.1]

lemma At.pair_zero (e : r.At s 0) : Match 0 r.lab s.lab :=
  ⟨e.lab,e.lab⟩

lemma Before.refl : r.Before r l :=
  ⟨fun _ => rfl, fun _ _ => ⟨rfl,rfl⟩⟩

lemma Before.zero : r.Before s 0 := by simp [Before]

lemma Before.mono (e : r.Before s l) (le : l' ≤ l) : r.Before s l' :=
  ⟨fun pos => e.1 (pos.trans_le le), fun _ lt => e.2 _ (lt.trans_le le)⟩

lemma Before.withLab (e : r.Before s i.val) {a b} (eq : a = b) :
    Match i (r.withLab i a) (s.withLab i b) := by
  subst b
  have self : r.withLab i a i = s.withLab i a i := by rw [withLab_self, withLab_self]
  refine ⟨?_, self⟩
  by_cases hi : i = 0
  · subst i; exact self
  · rw [r.withLab_zero hi, s.withLab_zero hi]
    exact (e.2 _ (Fin.pos_of_ne_zero hi)).lab

lemma Valid.tags (h : r.Valid) (i) (x) :
    Function.Injective (fun t => Option.elim t (r.lab i) (r.tag i x)) := by
  rintro (_|t) (_|u) e
  · rfl
  · cases h i e
  · cases h i e
  · congr 1; exact Token.pos_injective i x (Option.some.inj (h i e))

end Frame

/-! ### Plan of shapes -/

abbrev Plan (g n k : ℕ) :=
  (i : Axis g) → Fin k → Hist k i.val → Shape n i

def copies (k : ℕ) (u : Shape n i) : ℕ :=
  ⌊(1 - η k) * η k / u.amount⌋₊

def replica (k : ℕ) (u : Shape n i) (s : Serial n) : Shape n i :=
  if s.val < copies k u then u else .empty

lemma replica_cases (k : ℕ) (u : Shape n i) (s) :
    replica k u s = u ∨ replica k u s = .empty := by
  unfold replica; split <;> simp

lemma sum_replica {u : Shape n i} (enough : copies k u ≤ Nn n ^ 10) :
    ∑ s, (replica k u s).amount = copies k u * u.amount := by
  have eq : {s ∈ Finset.range (Nn n ^ 10) | s < copies k u} = Finset.range (copies k u) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le enough
  simp only [replica, apply_ite Shape.amount, Shape.empty_amount]
  rw [Fin.sum_univ_eq_sum_range (fun s => if s < copies k u then u.amount else 0),
    ← Finset.sum_filter, eq]
  simp

namespace Ruler.Suitable

variable {r : Ruler n k i} {u : Shape n i} (h : r.Suitable u)
include h

lemma pos : 0 < u.amount :=
  lt_of_lt_of_le (one_div_pos.mpr (pow_pos (N_pos n) _)) h.lo

lemma enough (env : Env g n k) :
    copies k u ≤ Nn n ^ 10 := by
  unfold copies
  money only [h.lo, cast_Nn n, env.N_huge, env.big]

lemma total (env : Env g n k) :
    ∑ s, (replica k u s).amount ∈ Set.Icc ((1 - 2 * η k) * η k) ((1 - η k) * η k) := by
  rw [sum_replica (h.enough env)]
  constructor
  · have b : (1 - η k) * η k < ((copies k u : ℝ) + 1) * u.amount :=
      (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one _)
    linarith only [b, h.hi]
  · exact (le_div_iff₀ h.pos).mp (Nat.floor_le (by money only [h.pos, env.big]))

end Ruler.Suitable

structure Layout (g n k : ℕ) (L : Type 1) where
  A : Atlas g n L
  j : Scale g
  plan : Plan g n k

namespace Layout

variable {L : Type 1} (p : Layout g n k L)

abbrev rule (i : Axis g) : Ruler n k i := ruler n k p.j i

def patch (i : Axis g) (x : Hist k i.val) (t : Token n k) : Shape n i :=
  replica k (p.plan i t.1 x) t.2

lemma patch_cases (i x t) : p.patch i x t = p.plan i t.1 x ∨ p.patch i x t = .empty :=
  replica_cases ..

lemma patch_congr {p q : Layout g n k L} {i} (x t)
    (eq : p.plan i t.1 = q.plan i t.1) : p.patch i x t = q.patch i x t := by
  unfold patch; rw [eq]

structure Before (p q : Layout g n k L) (l : ℕ) : Prop where
  atlas : p.A = q.A
  scale (i : Axis g) : i.val < l → p.j i = q.j i
  plan (i : Axis g) : i.val < l → p.plan i = q.plan i

namespace Before

variable {p} {q : Layout g n k L} {l l' : ℕ}

lemma refl : p.Before p l :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma mono (e : p.Before q l) (le : l' ≤ l) : p.Before q l' :=
  ⟨e.atlas, fun _ lt => e.scale _ (lt.trans_le le), fun _ lt => e.plan _ (lt.trans_le le)⟩

lemma ruler (e : p.Before q l) (lt : i.val < l) : p.rule i = q.rule i :=
  congrArg Ruler.mk (e.scale i lt)

end Before

variable [RankLat L]

structure Valid (p : Layout g n k L) : Prop extends EnvJ n k p.j where
  atlas : p.A.Ok
  one : total L = 1
  suitable (i b x) : (p.rule i).Suitable (p.plan i b x)

structure Setup (p : Layout g n k L) (r : Frame g n k) : Prop extends Valid p where
  frame : r.Valid

namespace Valid

variable {p} (h : p.Valid)
include h

lemma setup {r : Frame g n k} (v : r.Valid) : p.Setup r := ⟨h, v⟩

lemma drawn (d : Draw g n k) : p.Setup d.frame :=
  h.setup (h.draw d)

lemma patch_ok (i x t) : (p.patch i x t).Ok := by
  rcases p.patch_cases i x t with e|e <;> rw [e]
  · exact (h.suitable ..).ok
  · exact Shape.empty_ok

lemma patch_core (i x t) : (p.patch i x t).event ⊆ (p.rule i).core.event := by
  rcases p.patch_cases i x t with e|e <;> rw [e]
  · exact (h.suitable ..).core
  · rw [Shape.empty_event]; exact Set.empty_subset _

lemma serial_lo (i x b) : (1 - 2 * η k) * η k ≤ ∑ s, (p.patch i x (b,s)).amount :=
  ((h.suitable i b x).total h.toEnv).1

lemma serial_hi (i x b) : ∑ s, (p.patch i x (b,s)).amount ≤ (1 - η k) * η k :=
  ((h.suitable i b x).total h.toEnv).2

lemma block_mass (i x b) : ∑ s, (p.patch i x (b,s)).amount ≤ η k :=
  (h.serial_hi ..).trans (by nlinarith only [sq_nonneg (η k)])

lemma tokens_lo (i x) : 1 - 2 * η k ≤ ∑ t, (p.patch i x t).amount := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.sum_le_sum fun b _ => h.serial_lo i x b)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  money only [h.big]

lemma tokens_hi (i x) : ∑ t, (p.patch i x t).amount ≤ 1 - η k := by
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun b _ => h.serial_hi i x b) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  money only [h.big]

end Valid
end Layout
end OAI.NumberTheory.BSD.RADCOM.Find.Search
