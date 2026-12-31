module

public import OAI.Geometry.Langlands.EF.Assembly.Slot.API
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Geometry.Langlands.Tagged
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# Composing a worker
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

open Bulk

variable {s : Scale}

def sign (z : Bool × Bool) : ℤ :=
  if z.1 then (if z.2 then 1 else -1) else 0

namespace Pressure

variable (p : Pressure s)

def table (d : Dict s) : Table s :=
  fun n => (decide (p.response d n ≠ 0), decide (p.response d n = 1))

lemma table_sign (d n) : sign (p.table d n) = p.response d n := by
  have := abs_le.mp (p.small d n)
  simp [sign,table]
  split_ifs <;> omega

def sheet (x : File s × Requests s) (k : Cards s) : Note s :=
  p.query k.1.1 ((x.2 k.1).hand x.1) k.2

abbrev PageInput (s : Scale) := File s × Requests s × Table s

def total (x : PageInput s) : ℤ :=
  ∏ᶠ k, sign (x.2.2 (p.sheet (x.1,x.2.1) k))

lemma value (d : Dict s) (q : Requests s) (v : ∀ t, (q t).Valid) (file : File s) :
    p.total (file,q,p.table d) = ∏ᶠ t, (q t).eval p.codec d file := by
  simp only [total,p.table_sign,finprod_eq_prod_of_fintype]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun t _ => by
    rw [← finprod_eq_prod_of_fintype]
    exact p.correct _ _ (v t) _ _

def fileWord (file : File s) (k : BitVec s.h) : Chunk s :=
  if h : k.toNat < G s then file ⟨_,h⟩ else fun _ => false

def addr (q : Requests s) (i : Calls s) := (q i.1).2.2 i.2

def page (x : File s × Requests s) := fileWord x.1 ∘ addr x.2

variable (f : Finance s) (c : Bulk.Claim)
include f c

lemma pulls :
    Switch s.h (rolls s * price s.h) (@page s) := by
  have hp := f.wide
  have t : width (Chunk s) ≤ rolls s * s.h := by
    simp [Chunk]
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < s.h)).mp (Nat.lt_succ_self _)).le
  have u := gather c (by omega : 1 ≤ s.h) (by rw [width_bitVec] : width (BitVec s.h) ≤ s.h) t
    (by simpa using f.calls : Nat.card (Calls s) ≤ 1 * half s.h)
  rw [one_mul] at u
  have a : Rewire (@fileWord s) := by
    apply Rewire.pi
    intro k
    unfold fileWord
    split <;> [exact .eval _; exact .const _]
  have b : Rewire (@addr s) := by
    rintro ⟨⟨t,i⟩,k⟩
    exact .inl ⟨⟨t,.inr (.inr ⟨i,k⟩)⟩,rfl⟩
  exact u.after (g := fun x : File s × Requests s => (fileWord x.1, addr x.2))
    (.pair (a.comp .fst) (b.comp .snd))

omit f c in
def slice (t : Id s) (x : Requests s × (Calls s → Chunk s)) : Hand s t.1.val :=
  (((x.1 t).1, (x.1 t).spec), fun i => x.2 ⟨t,i⟩)

lemma issues :
    Switch s.h (perCost s + rolls s * price s.h) p.sheet := by
  let z (x : Requests s × (Calls s → Chunk s)) (t : Id s) := p.query t.1 (slice t x)
  have w (t) : Rewire (@slice s t) := by
    rintro ((b|b)|⟨i,b⟩)
    · exact .inl ⟨.inl ⟨t,.inl b⟩,rfl⟩
    · exact .inl ⟨.inl ⟨t,.inr (.inl b)⟩,rfl⟩
    · exact .inl ⟨.inr ⟨⟨t,i⟩,b⟩,rfl⟩
  have a : TC (perCost s) z := TC.pi (fun t => (p.volume t.1).comp (.rewire (w t)))
  have b := (Switch.wire s.h .snd).pair (pulls f c)
  rw [zero_add] at b
  refine ((((Switch.ofTC s.h a).comp b).thenWire (g := fun y (k : Cards s) => y k.1 k.2)
    (by rintro ⟨⟨t,i⟩,u⟩; exact .inl ⟨⟨t,⟨i,u⟩⟩,rfl⟩))).congr ?_
  intro x
  funext k
  suffices e : slice k.1 (x.2,page x) = (x.2 k.1).hand x.1 from
    congrArg (fun a => p.query k.1.1 a k.2) e
  refine Prod.ext rfl ?_
  funext i
  change _ = (x.2 k.1).buffer _ _
  rw [Ask.buffer,dite_eq_left i.isLt]; rfl

omit f c in
lemma tv_sign : TV 1 sign := by
  let s' : Factor (Bool × Bool) :=
    ⟨fun x => (false,x), .pair (.const _) .id, fun x => sign x.2, by decide⟩
  exact TV.factor s'

lemma tagged : Tags s.h (s.r * s.t^4) p.total := by
  have hp := f.wide
  have send : Switch s.h (perCost s + rolls s * price s.h)
      (fun x : PageInput s => (x.2.2,p.sheet (x.1,x.2.1))) := by
    have b := (p.issues f c).after (g := fun x : PageInput s => (x.1,x.2.1))
      (.pair .fst (.comp .fst .snd))
    rw [← zero_add (perCost _ + _)]
    exact (Switch.wire s.h (.comp .snd .snd)).pair b
  have a := gather c (by omega) f.note
    (by simpa using hp : width (Bool × Bool) ≤ 1 * s.h) f.cards
  rw [mul_one] at a
  have e : TV (Nat.card (Cards s)) (fun x : Cards s → Bool × Bool => ∏ᶠ k, sign (x k)) :=
    (TV.finprod (fun k => tv_sign.rewire (.eval k))).mono
      (by simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card])
  exact ((a.comp send).enter (Tags.ofTV s.h e)).mono f.budget

include p in
lemma worker : Nonempty (Worker s) := by
  obtain ⟨pad⟩ := Bulk.pad f.program
  let project (x : File s × Prog s) := (x.1,pad.read x.2)
  have wire : Rewire project := .pair .fst (pad.get.comp .snd)
  refine ⟨⟨p.codec, _, (p.tagged f c).wire wire, fun d =>
    ⟨_,pad.wire.comp (.pair .id (.const (p.table d))),fun q v file => ?_⟩⟩⟩
  dsimp only [project]
  rw [pad.ok _]
  exact p.value d q v _

end Pressure

public theorem claim_of (p : LocalClaim) (c : Bulk.Claim) (caution : Plan) : Claim := by
  intro L l
  refine (caution L l).mono fun _ h => ?_
  obtain ⟨w⟩ := p _ h.1
  exact w.worker h.2 c

end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Worker parameters
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

open Filter

local macro "gs" h:term : tactic => `(tactic|
  evprove => grows unfold [slab,ports,cap,classes,rolls,Bulk.price,Bulk.half] [$h])

private lemma cap_min (s : Scale) (j : ℕ) : cap s 0 ≤ cap s j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.zero_le j))

private lemma specs {L} (h : 100 ≤ L) : ∀ᶠ n in atTop, Specs ⟨L,n⟩ := by
  evas 24 n =>
    constructor
    case line =>
      intro j
      exact le_trans (by gs h) (cap_min _ _)
    case headers =>
      intro j
      exact le_trans (by gs h) (cap_min _ _)
    case span =>
      intro j
      exact le_trans (by gs h) (cap_min _ _)
    case fits =>
      intro j
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_left 16 (show cap _ j.val ≤ cap _ (classes ⟨L,n⟩) from
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) j.isLt.le))) (by gs h)
    all_goals gs h

variable (s : Scale)

private lemma reserve :
    ∑ t : Id s, cap s t.1.val ≤ classes s * (s.n * s.r) := by
  rw [Fintype.sum_sigma]
  have h (j : Fin (classes s)) :
      ∑ _ : Fin (count s j.val), cap s j.val ≤ s.n * s.r := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.div_mul_le_self ..
  exact (Finset.sum_le_sum (fun j _ => h j)).trans_eq (by simp)

private lemma call_sum :
    Nat.card (Calls s) = ∑ t : Id s, size s t.1.val := by
  rw [Nat.card_eq_fintype_card]
  simp [Calls,Fintype.card_sigma]

private lemma calls :
    Nat.card (Calls s) ≤ classes s * (s.n * s.r) / s.Q := by
  have q : 0 < s.Q := by rw [s.Q_eq]; exact Nat.two_pow_pos _
  rw [Nat.le_div_iff_mul_le q, call_sum,Finset.sum_mul]
  exact le_trans (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self ..) (reserve s)

private lemma cards (h : Specs s) :
    Nat.card (Cards s) ≤ classes s * (s.n * s.r) * 3 / slab s := by
  rw [Nat.le_div_iff_mul_le h.pos, Nat.card_eq_fintype_card,Fintype.card_sigma, Finset.sum_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right 3 (reserve s))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Fintype.card_fin,rounds,add_mul,one_mul]
  have := Nat.div_mul_le_self (2 * cap s t.1.val) (slab s)
  have := h.span t.1
  omega

private lemma perCost_le :
    perCost s ≤ classes s * (s.n * s.r) * s.n^200 := by
  rw [perCost,finsum_eq_sum_of_fintype,← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (reserve s)

private lemma requests (w : 1 + width (Meta s) ≤ s.h) (lo : s.Q ≤ cap s 0) :
    width (Requests s) ≤ Nat.card (Calls s) * (s.h+s.h) := by
  have q : 0 < s.Q := by rw [s.Q_eq]; exact Nat.two_pow_pos _
  rw [width_pi,finsum_eq_sum_of_fintype,call_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [width_prod,width_prod,width_fun,width_bitVec,Nat.card_fin,width_bool,← add_assoc,mul_add]
  exact Nat.add_le_add_right (w.trans (Nat.le_mul_of_pos_left _
    (Nat.div_pos (lo.trans (cap_min ..)) q))) _

public lemma plan : Plan := by
  intro L h
  evas 20 n =>
    let s : Scale := ⟨L,n⟩
    have p : Specs s := by evuse specs h
    have note : width (Note s) ≤ s.h := by
      simp [Note,Key,Cell,Mark]
      gs h
    have cl := calls s
    have cr := cards s p
    refine ⟨p, by gs h, note, ?_, cl.trans (by gs h), cr.trans (by gs h), ?_⟩
    · have header : 1 + width (Meta s) ≤ s.h := by
        simp [Meta,Key,Row,Port,Face]
        gs h
      rw [width_prod,width_fun,Bits.card,show width (Bool × Bool) = 2 by simp,width_bitVec]
      apply le_trans (Nat.add_le_add
        ((requests s header (by gs h)).trans (Nat.mul_le_mul_right _ cl))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) note)))
      gs h
    · apply le_trans (Nat.add_le_add cr
        (Nat.add_le_add_left (Nat.add_le_add_right (perCost_le s) _) _))
      gs h

end OAI.Geometry.Langlands.EF.Assembly.Slot
