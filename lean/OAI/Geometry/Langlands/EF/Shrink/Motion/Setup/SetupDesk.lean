module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.PollDesk
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# EF Shrink: representing the setup pass

We only need to give the coarse representation: from the first bank code
and claims, obtain marks and test indicator for the middle bank code.
The test is the tie-broken minimizer, characterized by pairwise comparisons.
Marks use grouping by bench and slot.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion.Setup

open Page Planner Desk

variable {s : Scale} {u k d : ℕ}

private theorem low_iff (f : Test s u k → ℕ) (i) :
    low f i ↔ ∀ j, f i ≤ f j ∧ (f j ≤ f i → i ≤ j) := by
  constructor
  · rintro ⟨h, h'⟩ j
    exact ⟨h j, fun e => h' j (le_antisymm (h j) e)⟩
  · intro h
    exact ⟨fun j => (h j).1, fun j e => (h j).2 e.ge⟩

variable [Fees] [Fees.Laws]

open scoped Classical

section Choice

variable {γ : Type} {D : Desk γ} (h : Space s D.g)
variable {claims : γ → Audit.Claims s (I s u k d)}
variable (hc : D.WireRep 0 claims)

include h hc

private theorem costs (ht : Light s (Test s u k)) :
    D.Count 2 (fun a => cost (claims a)) := by
  have f := hc.uncurry.reindex (fun x : Node s × Test s u k => (x.1, Sum.inr x.2))
  exact (f.nat (h.stubs ht) h.smallWidth).bySecond (h.cap ht)

private theorem picked (ht : Light s (Test s u k)) :
    D.WireRep 20 (fun a => Poll.indicator (pick (cost (claims a)))) := by
  have c := costs h hc ht
  have rows := h.two ht ht
  have l := c.reindex Prod.fst rows
  have r := c.reindex Prod.snd rows
  have tie := D.symbols (fun x => !(decide (x.1 ≤ x.2))) rows
  have better := (l.compare r).and (((r.compare l).and tie).map (!·))
  have all := better.every (h.cap ht)
  refine ((all.send D.boolWidth).congr (fun a => ?_)).weaken (by decide)
  funext i
  simp [Poll.indicator, pick_eq, low_iff, imp_iff_not_or]

variable (S : Schema s d (u+k))

private theorem groups (hd : Light s (Fin d)) :
    D.Count 2 (fun a (x : S.fib.B × Fin d) => grouped S (claims a) x.1 x.2) := by
  have f := hc.uncurry.reindex (fun x : Node s × Fin d => (x.1, Sum.inl x.2))
  have g := f.nat (h.stubs hd) h.smallWidth
  refine (g.group (fun x => (bench S.fib x.1, x.2)) (h.benchRows S.fib hd)).congr ?_
  rintro a ⟨b, i⟩
  rw [Fintype.sum_prod_type, grouped]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases e : bench S.fib n = b <;> simp [e]

private theorem marks (z : ℝ) (hd : Light s (Fin d)) :
    D.WireRep 7 (fun a => mark S z (claims a)) := by
  have c := groups h hc S hd
  have ge := c.geConst ⌈threshold s u k z⌉₊
  have some := ((ge.map (!·)).every (h.benches S.fib)).map (!·)
  refine (some.send D.boolWidth).congr (fun a => ?_)
  funext b
  apply Bool.eq_iff_iff.mpr
  simp [mark, Nat.ceil_le]

end Choice

-- Many bit fields.
set_option synthInstance.maxSize 512 in
theorem board (S : Schema s d (u+k)) (p) (z : ℝ) {r d' : ℕ} {A : Type}
    {g : TCGrid} (h : Space s g) (ready : Ready s u k d r d' A) :
    (poll S p z).Board g (fieldDepth r) := by
  let D := Poll.desk g (S.bank p) (I s u k d)
  have input := D.encoded.fst
  have claims := D.encoded.snd
  constructor
  · exact (D.fixed true).weaken (Nat.zero_le _)
  · have m := marks h claims S z ready.curSlot
    have t := picked h claims ready.test
    exact (input.pair (m.pair t)).weaken (by unfold fieldDepth; omega)
  · exact (D.fixed false).weaken (Nat.zero_le _)
  · have live := input.snd.fst.symbol h.nodes (h.cap h.boolean) D.boolWidth
    exact (live.zip (D.symbols (copy S.fib) h.nodes) (h.cap ready.tagLight)).mono
      (by unfold fieldDepth; omega)
  · exact (D.fixed (encodeLinks ((links S).addL (Audit.links s)))).weaken (Nat.zero_le _)

end Motion.Setup

end OAI.Geometry.Langlands.EF.Shrink
