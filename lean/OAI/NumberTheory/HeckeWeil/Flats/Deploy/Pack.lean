module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Layout

/-! # Pack a roster from assigned ticks -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale.Theater

open Script Seg

variable {c : Scale} {n : ℕ}

/-- Jobs → ticks. -/
@[oom_inline] abbrev Casting (c : Scale) (n : ℕ) := Fin n → Tick c

variable (r : c.Roster n) (g : Casting c n)

def load (t : Tick c) (p : c.Page) :=
  ∑ j, if g j = t then (r.jobs j).uses p else 0

/-- Each tick and page within capacity. -/
def Balanced : Prop := ∀ t p, load r g t p ≤ c.T

-- Two offset allocations: jobs within tick, occurrences within tick-page.
@[wire_rule] def spans (j : Fin n) : Tick c × Fin (c.maxInputs + 1) :=
  (g j, ⟨(r.jobs j).size.val + 1, Nat.succ_lt_succ (r.jobs j).size.isLt⟩)

@[wire_rule] def ports (o : Occ c n) : (Tick c × c.Page) × Fin 2 :=
  ((g o.1, ((r.jobs o.1).src o.2).1), if active r o then 1 else 0)

/-- Convert job offset to starting position; use only first half for starts. -/
@[wire_rule] def home (c : Scale) (s : ℕ) : c.Bank × c.Position :=
  let b := s / c.maxInputs
  (if h : b < c.bankCount then ⟨_, h⟩ else ⟨0, by oom⟩,
    ⟨s % c.maxInputs,
     lt_trans (Nat.mod_lt _ (by oom)) (by unfold bankLen; oom)⟩)

@[wire_rule] def slotOf (c : Scale) (s : ℕ) : Fin c.T :=
  if h : s < c.T then ⟨_, h⟩ else ⟨0, by oom⟩

/-- Compute success flag and layout (`Safe` if successful). Succeeds if balanced. -/
def pack : Prop × Layout c n :=
  let starts := offset (spans r g)
  let pins := offset (ports r g)
  ((∀ j, (starts j).val ≤ c.pageCount * c.T) ∧
     (∀ o, active r o → (pins o).val < c.T),
   ⟨fun j => (g j, home c (starts j).val), fun o => slotOf c (pins o).val⟩)

lemma pack_gates (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Casting c n => pack q.1 q.2)
      (c.E / c.J ^ 7) := by
  unfold pack; wire; oom

lemma pack_safe (h : (pack r g).1) : Safe r (pack r g).2 := by
  let l := (pack r g).2
  constructor
  · let s := offset (spans r g)
    -- Recover global (within-tick) position from seat.
    have where_eq (o : Occ c n) :
        c.maxInputs * (shifted l o).2.1.val + (shifted l o).2.2.val = (s o.1).val + o.2.val := by
      let a := (s o.1).val
      have hb : a / c.maxInputs < c.bankCount :=
        Nat.lt_succ_of_le (Nat.div_le_div_right (h.1 o.1))
      have hm : a % c.maxInputs + o.2.val < c.bankLen := by
        unfold bankLen; rw [two_mul]
        exact Nat.add_lt_add (Nat.mod_lt _ (by oom)) o.2.isLt
      change c.maxInputs * (home c a).1.val + (move (home c a).2 o.2).val = a + _
      simp only [home, move, dite_eq_left hb, dite_eq_left hm, ← Nat.add_assoc, Nat.div_add_mod]
    intro o p ao ap e
    have ei := offset_inj (spans r g) (i := o.1) (j := p.1)
      (by have q := congrArg Prod.fst e; exact q) (k := o.2.val) (l := p.2.val)
      (Nat.lt_succ_of_le ao) (Nat.lt_succ_of_le ap)
    have hi : (s o.1).val + o.2.val = (s p.1).val + p.2.val := by
      rw [← where_eq, ← where_eq]
      change shifted l o = shifted l p at e
      rw [e]
    exact Prod.ext (ei hi).1 (Fin.ext (ei hi).2)
  · intro o p ao ap e
    refine (offset_inj (ports r g) (k := 0) (l := 0) ?_ ?_ ?_ ?_).1
    · exact Prod.ext (by have q := congrArg Prod.fst e; exact q) (congrArg (fun x => x.2.1) e)
    · simp [ports, ao]
    · simp [ports, ap]
    · have k := congrArg (fun z => z.2.2.val) e
      change (slotOf c _).val = (slotOf c _).val at k
      simpa only [slotOf, dite_eq_left (h.2 _ ao), dite_eq_left (h.2 _ ap), Nat.add_zero] using k

lemma sum_uses (j : c.Job) : (∑ p, j.uses p) = j.size.val + 1 := by
  unfold Job.uses
  rw [sum_comm]
  simp only [ite_and]
  simp
  rw [show ({x | x ≤ j.size} : Finset c.Size) = Iic j.size by ext; simp, Fin.card_Iic]

lemma pack_ok (b : Balanced r g) : (pack r g).1 := by
  constructor
  · intro j
    refine (Nat.le_add_right ..).trans ((offset_end (spans r g) j).trans ?_)
    have agg : (∑ p, load r g (g j) p) ≤ c.pageCount * c.T := by
      simpa using (sum_le_sum (s := univ) fun p _ => b (g j) p)
    unfold load at agg
    rw [sum_comm] at agg
    simpa [sum_uses, spans] using agg
  · intro o ao
    have ep := offset_end (ports r g) o
    let t := g o.1
    let p := ((r.jobs o.1).src o.2).1
    refine lt_of_lt_of_le ?_ (b t p)
    refine lt_of_lt_of_le ?_ (ep.trans ?_)
    · exact Nat.lt_add_of_pos_right (by simp [ports, ao])
    · rw [Fintype.sum_prod_type]
      unfold load
      apply sum_le_sum
      intro j _
      simp only [ports, Prod.mk.injEq]
      change (∑ i, if g j = t ∧ ((r.jobs j).src i).1 = p then
        (if active r (j, i) then (1 : Fin 2) else 0).val else 0) ≤ _
      split
      · apply sum_le_sum
        intro i _; clear ep ao b; unfold active; dsimp only
        split_ifs <;> simp_all
      · rename_i h; simp [h]

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Theater
