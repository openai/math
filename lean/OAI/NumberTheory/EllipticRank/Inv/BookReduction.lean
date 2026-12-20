module

public import OAI.NumberTheory.EllipticRank.Inv.Filing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Filing
open scoped Classical

def Licensed (C : P.Cabinet) : P.Ticket → Prop
  | .menu m => m.keys ⊆ C.tokens
  | .cut f _ => C.Knows f
  | .trade t => t.input.All (· ∈ C.tokens) ∧ t.output.All (· ∈ C.tokens)
  | .add j => ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ C.tokens))

private theorem footprint (x : SlotList P.C.tokens.Slot)
    (h : x.All (Catalog.Slot.All P.Good)) :
    ∃ s : Finset P.C.Tok,
      s.card ≤ x.size ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ s' : Finset P.C.Tok, s ⊆ s' → x.All (Catalog.Slot.All (· ∈ s')) := by
  let k : P.C.tokens.Slot → Finset P.C.Tok
    | .key t => {t}
    | .aux _ => ∅
  refine ⟨Finset.univ.biUnion (fun i => k (x.slot i)),?_,?_,?_⟩
  · refine (bi_size _ _ (n := 1) (fun i _ => ?_)).trans ?_
    · cases x.slot i <;> simp [k]
    · rw [mul_one,Finset.card_univ]; exact le_rfl
  · intro t ht
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp ht
    specialize h i
    change t ∈ k (x.slot i) at m
    revert h m
    cases x.slot i <;> simp [k,slot_simp]
    rintro h rfl; exact h

  · intro s h i
    have sub : k (x.slot i) ⊆ s := fun t m =>
      h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)
    revert sub
    cases x.slot i <;> simp [k,slot_simp]

/-- Collect tokens needed by one ticket. -/
private theorem distill (q : P.Ticket) :
    ∃ s : Finset P.C.Tok, s.card ≤ P.s.M ^ 5 ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ C : P.Cabinet, s ⊆ C.tokens → Licensed C q := by
  cases q with
  | menu m => exact ⟨m.keys,by pay [m.card],m.good,fun _ h => h⟩
  | cut f g =>
    exact ⟨{f.k},by rw [Finset.card_singleton]; pay,
      by simpa using g.child false,fun _ h => h (Finset.mem_singleton_self _)⟩
  | trade t =>
    obtain ⟨s,l,g,r⟩ := footprint ((t.input.prod t.output).map .key) (by
      simpa only [slot_simp] using And.intro t.in_good.2 t.out_good.2)
    simp only [slot_simp] at l r
    exact ⟨s,by pay [l,t.in_good.1,t.out_good.1],g,fun _ h => r _ h⟩
  | add j =>
    obtain ⟨s,l,g,r⟩ := footprint (Block.pi j.list.slot).slots (by
      simpa only [slot_simp] using j.good)
    simp only [slot_simp] at r
    exact ⟨s,l.trans j.total,g,fun _ h => r _ h⟩

def txs : P.Ticket → Finset P.Trade
  | .trade t => {t}
  | _ => ∅

def adds : P.Ticket → Finset P.Joint
  | .add j => {j}
  | _ => ∅

end Filing

open Filing

/-- Reduce to solving books: collect tokens required by given tickets,
close cabinet, ensure trades nonempty. -/
theorem of_books {E : P.Extra} (hs : ∀ B : P.Book, B.Solved E) : Contract E := by
  classical
  intro s card
  choose u bd g lic using distill (P := P)
  obtain ⟨C,h⟩ := cabinet (s.biUnion u) (by
    refine (bi_size _ _ (fun q _ => bd q)).trans ?_
    pay [card]) (by
      intro t m
      obtain ⟨q,_,m⟩ := Finset.mem_biUnion.mp m
      exact g q _ m)
  have L {q} (hq : q ∈ s) : Licensed C q :=
    lic q C (fun _ m => h (Finset.mem_biUnion.mpr ⟨q,hq,m⟩))
  let J := s.biUnion adds
  let T := insert (Trade.idle P) (s.biUnion txs)
  have jint : ∀ j ∈ J, Licensed C (.add j) := by
    intro j m
    obtain ⟨q,hq,hj⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [adds] at hj
    subst j; exact L hq
  have tr : ∀ t ∈ T, Licensed C (.trade t) := by
    intro t m
    rcases Finset.mem_insert.mp m with e|m
    · subst t; exact ⟨SlotList.all_nil,SlotList.all_nil⟩
    obtain ⟨q,hq,ht⟩ := Finset.mem_biUnion.mp m
    cases q <;> simp [txs] at ht
    subst t; exact L hq
  let B : P.Book := {
    toCabinet := C
    joints := J
    nj := (bi_size s adds (n := 1) (by intro q _; cases q <;> simp [adds])).trans (by rwa [mul_one])
    joint := jint _
    trades := T

    nt := by
      have st := bi_size s txs (n := 1) (by intro q _; cases q <;> simp [txs])
      exact (Finset.card_insert_le ..).trans (by pay [st,card])
    ne := Finset.insert_nonempty ..
    input m := (tr _ m).1
    output m := (tr _ m).2 }
  obtain ⟨p,r,hp,hr,honest⟩ := hs B
  refine ⟨p,r,hp.blanket,hr,fun q m => ?_⟩
  cases q with
  | menu => exact hp.menu (L m)
  | cut => exact hp.cut (L m)
  | trade t =>
    exact honest t (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩))
  | add j =>
    have : j ∈ J := Finset.mem_biUnion.mpr ⟨_,m,Finset.mem_singleton_self _⟩
    exact hp.joint this

end OAI.NumberTheory.EllipticRank.Inv.Palette
