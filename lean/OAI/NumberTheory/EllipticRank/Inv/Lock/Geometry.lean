module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Plenty

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Preserves plenty (through specified radii), and never increases cold or
wire over lots of plenty (size within target radius). We use both additive-radius steps and exact
preservation at smaller radii (when minting a whole layer). -/
structure Preserves (w : P.Wallet) (s : ℝ) (w' : P.Wallet) (t : ℝ) : Prop where
  le : t ≤ s
  plenty {k} : w.Plenty s k → w'.Plenty t k
  cold {A : Cold P} : w.Rich s A.slots → (A.slots.size : ℝ) ≤ t →
    w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} {x : Bundle P.W (K.prod I)} {i : Bundle P.W I} :
    w.Rich s (x.slots.prod i.slots) → ((x.slots.prod i.slots).size : ℝ) ≤ t →
    w'.wire x i ≤ w.wire x i

variable {w' w'' : P.Wallet} {d e s t u : ℝ} {l m : P.Lot}

theorem Preserves.rich (h : w.Preserves s w' t) (g : w.Rich s l) : w'.Rich t l :=
  g.map fun _ => h.plenty

theorem preserves_self (w : P.Wallet) (h : t ≤ s) : w.Preserves s w t where
  le := h
  plenty g := g.mono h
  cold _ _ := le_rfl
  wire _ _ := le_rfl

theorem Preserves.trans (h : w.Preserves s w' t) (h' : w'.Preserves t w'' u) :
    w.Preserves s w'' u where
  le := h'.le.trans h.le
  plenty g := h'.plenty (h.plenty g)

  cold g sz := (h'.cold (h.rich g) sz).trans (h.cold g (sz.trans h'.le))
  wire g sz := (h'.wire (h.rich g) sz).trans (h.wire g (sz.trans h'.le))

theorem Move.preserves (mv : w.Move l w') (has : w.Has l) (le : t ≤ s)
    (spare : ∀ k, w.Plenty s k → ¬k.Native → t + needs l k ≤ w.shelf k) :
    w.Preserves s w' t := by
  have pair {m} (r : w.Rich s m) (sz : (m.size : ℝ) ≤ t) : w.Has (l.prod m) := by
    intro k nk
    rw [needs_prod]
    by_cases e : needs m k = 0
    · rw [e,add_zero]; exact has k nk
    cash only [needs_le_size m k,spare k (r.key (Nat.pos_of_ne_zero e)) nk,sz]
  exact {
    le := le
    plenty := fun {k} h => ⟨h.hero,fun nk => by cash only [spare k h nk,mv.shelf k]⟩
    cold := fun r sz => mv.cold _ (pair r sz)
    wire := fun r sz => mv.wire _ _ (pair r sz)
  }

/-- Consuming only far more abundant ports preserves exactly at a smaller radius. -/
theorem Move.preserves_rich (mv : w.Move l w') (has : w.Has l) (r : w.Rich s l)
    (low : t + l.size ≤ s) :
    w.Preserves t w' t := by
  refine mv.preserves has le_rfl (fun k p nk => ?_)
  by_cases e : needs l k = 0
  · simpa [e] using p.le nk
  cash only [(r.key (Nat.pos_of_ne_zero e)).le nk,needs_le_size l k,low]

/-- Forward transition: preserves at all radii allowing additive loss d. -/
structure Gap (w : P.Wallet) (d : ℝ) (w' : P.Wallet) : Prop where
  nn : 0 ≤ d
  preserves {s t : ℝ} : t + d ≤ s → w.Preserves s w' t

theorem gap_refl (w : P.Wallet) : w.Gap 0 w :=
  ⟨le_rfl, fun le => w.preserves_self (by rwa [add_zero] at le)⟩

theorem Gap.trans (h : w.Gap d w') (g : w'.Gap e w'') :
    w.Gap (d+e) w'' where
  nn := add_nonneg h.nn g.nn
  preserves {s t} le :=
    (h.preserves (t := t+e) (by cash only [le])).trans (g.preserves le_rfl)

theorem Gap.mono (h : w.Gap d w') (de : d ≤ e) : w.Gap e w' :=
  ⟨h.nn.trans de, fun le => h.preserves (by cash only [de,le])⟩

theorem Gap.zero_trans (h : w.Gap 0 w') (g : w'.Gap 0 w'') : w.Gap 0 w'' := by
  simpa using h.trans g

theorem Gap.zero_preserves (h : w.Gap 0 w') (s : ℝ) : w.Preserves s w' s :=
  h.preserves (add_zero s).le

/-- Move costs at most lot size in gap. -/
theorem Move.gap (mv : w.Move l w') (h : w.Has l) : w.Gap l.size w' where
  nn := Nat.cast_nonneg _
  preserves le := mv.preserves h (by cash only [le, Nat.cast_nonneg (α := ℝ) l.size])
    (fun k p nk => by cash only [needs_le_size l k,p.le nk,le])

/-- Actual-cargo moves use special lots, so cost zero in gap. -/
theorem Move.gap_special (mv : w.Move l w') (h : w.Has l) (sp : Special l) :
    w.Gap 0 w' where
  nn := le_rfl
  preserves le := mv.preserves h (by rwa [add_zero] at le) (fun k p nk => by
    cash only [sp.unused nk p.hero,p.le nk,le])

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
