module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Aligned
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Convex
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Masking

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped Classical

/-- Pre-quote: with cold alignment to state, not yet requiring hot additivity. -/
structure Pre (s : Seal W B) (x : State W) (p : P.Table) : Prop where
  aligned : s.Aligned x p
  blanket : P.Blanket p
  menu {m : P.Menu} : m.keys ⊆ B.tokens → Prices E m p

theorem pre_convex : Convex ℝ {p | s.Pre x p} := by
  apply Blend.convex
  intro m p q l r
  refine ⟨?_,l.blanket.blend m r.blanket,fun h => (l.menu h).blend m (r.menu h)⟩
  intro A h
  apply m.eq (l.aligned A h) (r.aligned A h) <;> price_blend

/-- Suffices to add hot joints. -/
theorem Pre.quote {p} (h : s.Pre x p) (n : s.Near x)
    (hot : ∀ j ∈ B.joints, j.v ≠ none → j.Adds p) :
    B.Quoted E p where
  blanket := h.blanket
  menu := h.menu
  cut := h.aligned.cut n
  joint := fun {j} m => if e : j.v = none then h.aligned.joint m e n else hot j m e

variable (s x)

/-- Played marginal prices on Small slots; zero elsewhere. -/
def pre (ws : Warm P) : P.Table :=
  fun q => if B.Small q.c.toSlotList then x.w.spread ws s.mask q else 0

variable (ws : Warm P)

theorem apply_pre {c : Ctx P.C.tokens.Sym} (h : B.Small c.toSlotList) (v r t) :
    s.pre x ws ⟨c,v,r,t⟩ = x.w.spread ws s.mask ⟨c,v,r,t⟩ :=
  ite_eq_left h

theorem pre_cost (v) (A : P.Question v) (h : B.Small A.slots) :
    (s.pre x ws).cost v A = x.w.quotes ws s.mask v A :=
  s.apply_pre x ws (c := A.c) h _ _ _

theorem pre_align : s.Aligned x (s.pre x ws) :=
  fun A h => (s.pre_cost x ws none A h).trans (x.sound.quotes_cold ..)

theorem pre_invariant : Db.Invariant (s.pre x ws) where
  mono c v r r' t t' h := by
    dsimp only [pre]; split
    · exact (x.sound.spread_invariant ws s.mask).mono c v h
    · exact le_rfl
  reindex := by
    intro c d e v r t
    have g : B.Small c.toSlotList ↔ B.Small d.toSlotList :=
      ⟨fun h => h.sub e.bag.ge,fun h => h.sub e.bag.le⟩
    dsimp only [pre]
    simp only [g]
    split
    · exact (x.sound.spread_invariant ws s.mask).reindex e v r t
    · rfl

/-- A warm-up made of abundant slots. -/
def Warming (x : State W) {v} (A : Block P.W.Sym (P.K.ports v)) : Prop :=
  A.slots.size ≤ P.s.T ^ 100 ∧ x.w.Rich ((P.s.T : ℝ)^300) A.slots

variable {s x ws}

namespace Near

variable (n : s.Near x)

include n

theorem warm_has {v A} (h : Warming x (v := v) A) {l} (g : B.Small l) :
    x.w.Has (A.slots.prod (l.map s.mask.play.slot)) := by
  refine (h.2.prod (n.ready.rich g.fits)).has ?_
  rw [SlotList.size_prod,SlotList.size_map]
  pay [h.1,g.size]

/-- Marginal bound uniform in the warm-up. -/
theorem warm_marginal {v A} (h : Warming x (v := v) A)
    (D : P.Question v) (g : B.Small D.slots) {d : ℝ} (hd : 0 ≤ d) (c : D.Clamp d) :
    |x.w.q.cost v (A.prod (D.map s.mask.play)) - x.w.q.cost v A| ≤
      d * (P.s.M : ℝ) ^ 20 :=
  (x.sound.marginal v _ _ (n.warm_has h g) hd (c.map _)).trans
    (mul_le_mul_of_nonneg_left ((n.ready.total_le g.fits).trans (by pay [g.size])) hd)

variable (warm : ∀ v, Warming x (v := v) (back ws v))
include warm

theorem blanket : P.Blanket (s.pre x ws) where
  toInvariant := s.pre_invariant ..
  fresh := (s.pre_align x ws).fresh n
  bound v A d hd c := by
    by_cases h : B.Small A.slots
    · rw [s.pre_cost x ws _ _ h]
      exact n.warm_marginal (warm v) A h hd c
    · have e : (s.pre x ws).cost v A = 0 :=
        ite_eq_right (show ¬ B.Small A.c.toSlotList from h)
      rw [e]; pay [hd]

theorem supports (c : Ctx P.C.tokens.Sym) (h : B.Small c.toSlotList) :
    Db.Local (s.pre x ws) c (P.s.M : ℝ)⁻¹ := by
  have t := x.sound.spread_core ws s.mask c (fun v => n.warm_has (warm v) h)
  exact {
    zero v := by rw [s.apply_pre x ws h]; exact t.zero v
    stitch g := by simp only [s.apply_pre x ws h]; exact t.stitch g
    scale k hk r a := by simp only [s.apply_pre x ws h]; exact t.scale k hk r a
    upper := (s.pre_align x ws).upper n c h }

/-- Menu prices, including extras via `honors`. -/
theorem prices {m : P.Menu} (inc : m.keys ⊆ B.tokens) :
    Prices E m (s.pre x ws) where
  supports c h := n.supports warm c (Cabinet.small_of_menu inc h)
  cap t h := (s.pre_align x ws).cap n (.inl (inc h))
  abs_self t h := (s.pre_align x ws).diag n (.inl (inc h))
  extra := subset_convexHull ℝ _ <|
    x.sound.honors m s.mask ws _ x.ink
      (fun v => by change (((back ws (some v)).slots.size) : ℝ) ≤ _; pay [(warm (some v)).1])
      (fun v _ h => n.warm_has (warm v) (Cabinet.small_of_menu inc h))
      (fun v A h => s.pre_cost x ws v A (Cabinet.small_of_menu inc h))

omit warm in
/-- Pre-quote using any suitable warm-up. -/
theorem pre (hw : ∀ v, Warming x (v := some v) (ws v)) :
    s.Pre x (s.pre x ws) := by
  have h : ∀ v, Warming x (v := v) (back ws v)
    | none => ⟨by rw [back]; simp only [slot_simp,Nat.zero_le], x.w.rich_nil _⟩
    | some v => hw v
  exact ⟨s.pre_align x ws, n.blanket h, n.prices h⟩

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
