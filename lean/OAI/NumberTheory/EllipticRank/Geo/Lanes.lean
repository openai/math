module

public import OAI.NumberTheory.EllipticRank.Geo.Medium

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW
open scoped Classical

variable {p : Stage}

/-- Valid tape at state. -/
def On (s : Board p) (x : Celluloid p) :=
  ∀ i, Pending s i → (block s i).read x < p.width (s.n i)

abbrev Lane (s : Board p) := {x // On s x}

/-- Cylinder presenting accessibility of an exposed alphabet coordinate. -/
structure Cylinder (s : Board p) (a : Block) (n : ℕ) (pool : Celluloid p → Prop) : Prop where
  bound : n ≤ a.rank p
  clear {x} : pool x → a.wipe x = x
  valid (x) : On s x ↔ pool (a.wipe x) ∧ a.read x < n

namespace Cylinder
variable {s t : Board p} {a : Block} {m n : ℕ} {pool : Celluloid p → Prop}
  (c : Cylinder s a m pool)

include c
theorem lt {x} (h : On s x) : a.read x < m := ((c.valid _).mp h).2

theorem put {x} (d : Cylinder t a n pool) (h : On s x) {k} (lt : k < n) :
    On t (a.put k x) := by
  rw [d.valid,a.read_put (lt.trans_le d.bound),a.wipe_put]
  exact ⟨((c.valid x).mp h).1,lt⟩

def split : Lane s ≃ {x // pool x} × Fin m where
  toFun l :=
    (⟨a.wipe l.val, ((c.valid _).mp l.property).1⟩,
     ⟨a.read l.val,c.lt l.property⟩)
  invFun l := ⟨a.put l.2.val l.1.val, by
    rw [c.valid,a.wipe_put,c.clear l.1.property,a.read_put (l.2.isLt.trans_le c.bound)]
    exact ⟨l.1.property,l.2.isLt⟩⟩
  left_inv l := Subtype.ext ((a.put_wipe _ _).trans (a.put_read l.val))
  right_inv l := Prod.ext
    (Subtype.ext ((a.wipe_put _ _).trans (c.clear l.1.property)))
    (Fin.ext (a.read_put (l.2.isLt.trans_le c.bound) l.1.val))

theorem card : Fintype.card (Lane s) = Fintype.card {x // pool x} * m := by
  rw [Fintype.card_congr c.split,Fintype.card_prod,Fintype.card_fin]

end Cylinder

variable {s : Board p} {i : Hue}

/-- Bypasses, represented by tapes with chosen block's code wiped. -/
def pool (s : Board p) (i : Hue) (x : Celluloid p) :=
  (block s i).wipe x = x ∧
  ∀ j, Pending s j → j ≠ i → (block s j).read x < p.width (s.n j)

/-- Even as this hue advances, product decomposition:
bypass times initial segment of this block's alphabet. -/
theorem expose (h : Pending s i) (k) :
    Cylinder (s.push i k) (block s i) (p.width ((s.push i k).n i)) (pool s i) where
  bound := p.width_mono ((s.push i k).le i)
  clear := fun hp => hp.1
  valid x := by
    have same (j) (hj : Pending s j) (ne : j ≠ i) :
        (block s j).read ((block s i).wipe x) = (block s j).read x :=
      (compat hj h ne).apart ..
    have eq (hi : Pending (s.push i k) i) : block (s.push i k) i = block s i :=
      Block.ext rfl (s.push_glyph i k i hi)
    constructor
    · intro hx
      refine ⟨⟨Block.wipe_put .., fun j hj ne => ?_⟩, ?_⟩
      · rw [same j hj ne, ← push_block s k ne, ← s.push_off i k j ne]
        exact hx j ((push_pending k ne).mpr hj)
      · rcases ((s.push i k).le i).eq_or_lt with done | lt
        · rw [done]; exact (block s i).bound x
        · rw [← eq lt]
          exact hx i lt
    · rintro ⟨⟨-,hp⟩,lt⟩ j hj
      by_cases e : j = i
      · subst j; rw [eq hj]; exact lt
      have pend := (push_pending k e).mp hj
      rw [push_block s k e,s.push_off i k j e, ←same j pend e]
      exact hp j pend e

theorem expose0 (h : Pending s i) :
    Cylinder s (block s i) (p.width (s.n i)) (pool s i) := by
  simpa only [Board.push_zero] using expose h 0

namespace Step

variable (f : Step p)

theorem source : Cylinder f.s f.a f.r.I (pool f.s f.i) := expose0 f.active

theorem target : Cylinder f.t f.a (2*f.r.I) (pool f.s f.i) := by
  have e : p.width (f.t.n f.i) = 2*f.r.I := by
    have : f.t.n f.i = f.r.bit + 1 := f.r.dst_bit
    rw [this,Rise.I,Stage.width,Stage.width,←add_assoc,pow_succ,mul_comm]
  rw [←e]
  exact expose f.active 1

theorem card_dbl : Fintype.card (Lane f.t) = 2 * Fintype.card (Lane f.s) := by
  rw [f.target.card,f.source.card]
  ac_rfl

theorem lanes_dbl : f.t.lanes = 2 * f.s.lanes := by
  rw [mul_comm]
  exact (f.r.move.lanes.trans (by rw [pow_one]; rfl))

end Step

private theorem blank_card : Fintype.card (Lane p.blank) = p.blank.lanes := by
  have all (x) : On p.blank x := fun i h => ((lt_irrefl _ : ¬ Pending p.blank i) h).elim
  rw [← (medium p).card]
  exact Fintype.card_congr ⟨Subtype.val, fun x => ⟨x,all x⟩,fun _ => rfl,fun _ => rfl⟩

/-- Lane count as designed (can verify locally by doubling across steps). -/
theorem card_lane (s : Board p) : Fintype.card (Lane s) = s.lanes := by
  let bad := {t : Board p | Fintype.card (Lane t) ≠ t.lanes}
  by_contra h
  obtain ⟨u,hu,max⟩ := bad.exists_max_image (fun t => t.bits) bad.toFinite ⟨s,h⟩
  change Fintype.card (Lane u) ≠ u.lanes at hu
  have pend : ∃ i, Pending u i := by
    by_contra! g
    have e : u = p.blank := Board.ext (fun i => (u.le i).antisymm (not_lt.mp (g i)))
      (fun i hi => (g i hi).elim)
    rw [e] at hu
    exact hu blank_card
  obtain ⟨i,hi⟩ := pend
  let f : Step p := ⟨u,i,hi⟩
  have worse : f.t ∈ bad := by
    change Fintype.card (Lane f.t) ≠ f.t.lanes
    rw [f.card_dbl,f.lanes_dbl]
    exact fun eq => hu (mul_left_cancel₀ (by decide : (2:ℕ) ≠ 0) eq)
  have e : f.t.bits = u.bits + 1 := f.r.move.bits
  have le : f.t.bits ≤ u.bits := max _ worse
  omega

end OAI.NumberTheory.EllipticRank.Geo
