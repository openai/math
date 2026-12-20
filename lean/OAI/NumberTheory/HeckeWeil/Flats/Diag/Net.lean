module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Clauses

/-!
# From clauses to a cable graph

Use three graph vertices per variable. One direction copies each
variable on a cycle to its ports (fanout); two more direct demanded
operands to the vertex checking the clause.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

/-- Sum by extending each β certificate uniquely; image contains support. -/
lemma sum_cert {α β : Type} [Fintype α] [Fintype β]
    {f : α → ℚ} {g : β → ℚ}
    (put : β → α) (read : α → β)
    (hp : ∀ b, read (put b) = b)
    (h : ∀ b, f (put b) = g b)
    (hf : ∀ a, f a ≠ 0 → a = put (read a)) :
    ∑ a, f a = ∑ b, g b :=
  (Fintype.sum_of_injective put (Function.LeftInverse.injective hp) g f
    (fun a ha => by_contra fun ne => ha ⟨_, (hf a ne).symm⟩) (fun b => (h b).symm)).symm

private lemma rotate {n : ℕ} (f : Fin n → Bool)
    (h : ∀ x, f (finRotate n x) = f x) (x y : Fin n) : f x = f y := by
  cases n
  · exact Fin.elim0 x
  rename_i n
  have hu (x : Fin (n + 1)) : f x = f 0 := by
    induction x using Fin.induction with
    | zero => rfl
    | succ i ih => exact (show f i.succ = f i.castSucc by simpa using h i.castSucc).trans ih
  exact (hu x).trans (hu y).symm

/-- One cycle per fiber. -/
lemma copyCycles {α β : Type} [Finite α] (p : α → β) :
    ∃ e : Equiv.Perm α, (∀ x, p (e x) = p x) ∧
      ∀ f : α → Bool, (∀ x, f (e x) = f x) → ∀ x y, p x = p y → f x = f y := by
  let := Fintype.ofFinite α
  let n z := Fintype.card {x // p x = z}
  let s : (Σ z, Fin (n z)) ≃ α :=
    (Equiv.sigmaCongrRight (fun _ => (Fintype.equivFin _).symm)).trans (Equiv.sigmaFiberEquiv p)
  have ps z i : p (s ⟨z, i⟩) = z := ((Fintype.equivFin {x // p x = z}).symm i).property
  let e := (s.symm.trans (Equiv.sigmaCongrRight (fun _ => finRotate _))).trans s
  have es z i : e (s ⟨z, i⟩) = s ⟨z, finRotate _ i⟩ := by simp [e]
  refine ⟨e, ?_, ?_⟩
  · rintro x
    obtain ⟨⟨z, i⟩, rfl⟩ := s.surjective x
    rw [es, ps, ps]
  · intro f h x y
    obtain ⟨⟨z, i⟩, rfl⟩ := s.surjective x
    obtain ⟨⟨z', j⟩, rfl⟩ := s.surjective y
    rw [ps, ps]; rintro rfl
    exact rotate (fun i => f (s ⟨z, i⟩)) (fun i => by rw [← es, h]) i j

variable {c : Scale} {V W : Type}

/-- Widen a pin layout by adding rows. -/
def widen (p : c.Outer ↪ V × c.Slice) (e : V ↪ W) : c.Outer ↪ W × c.Slice :=
  p.trans (e.prodMap (.refl _))

/-- Exterior input presented (pad unused slots with false). -/
def pick (p : c.Outer ↪ V × c.Slice) (u : c.Unlane) (x : c.Exterior) (v : V) (l : c.Lane) :
    Bool := Function.extend p x (fun _ _ => false) (v, (u l).1) (u l).2

lemma pick_widen (p : c.Outer ↪ V × c.Slice) (e : V ↪ W)
    (u : c.Unlane) (x : c.Exterior) (v : V) (l : c.Lane) :
    pick (widen p e) u x (e v) l = pick p u x v l := by
  let f := e.prodMap (Function.Embedding.refl c.Slice)
  change Function.extend (f ∘ p) x _ (f (v, (u l).1)) _ = _
  rw [p.injective.extend_comp f.injective, f.injective.extend_apply]
  rfl

/-- Net contraction: sum over variables (SIMD rows), product of local
factors. Each variable carries a rule querying at most two other variables
at possibly shifted lanes; the answer (rhs) is available in the factor. -/
structure Net (c : Scale) (V : Type) where
  small : 3 * Nat.card V ≤ c.graphSize
  pin : c.Outer ↪ V × c.Slice
  q : V → Rule c.Lane V
  coord : V → Fin c.dH
  flag : V → c.GraphIndex → Bool
  gates : ∀ v, Gates (flag v) (c.h ^ 2)
  sign : V → Bool → Bool → Bool → ZMod 2 → Bool → SignType

namespace Net

variable (g : Net c V)

/-- One sign. -/
def factor (u : c.Unlane) (x : c.Exterior) (j : c.GraphIndex)
    (b : V → c.Lane → Bool) (v : V) (l : c.Lane) : SignType :=
  g.sign v (b v l) ((g.q v).rhs b l) (pick g.pin u x v l) (l (g.coord v)) (g.flag v j)

variable [Fintype V]

/-- Net value for fixed exponent index. -/
def contraction (u : c.Unlane) (x : c.Exterior) (j : c.GraphIndex) : ℚ :=
  ∑ b, ∏ v, ∏ l, (g.factor u x j b v l : ℚ)

lemma compile :
    ∃ p : c.Prepared, ∀ u x j, p.coeff u x j = g.contraction u x j := by
  let n := Fintype.card (Fin 3 × V)
  let enc : (Fin 3 × V) ≃ Fin n := Fintype.equivFin _
  let port (r : Fin n) := (enc.symm r).1
  let v (r : Fin n) := (enc.symm r).2
  have pe i k : port (enc (i, k)) = i := by simp [port]
  have ve i k : v (enc (i, k)) = k := by simp [v]
  let base : V ↪ Fin n := ⟨fun k => enc (0, k), by intro _ _; simp⟩
  let signal (r : Fin n) :=
    if port r = 0 then v r else if port r = 1 then (g.q (v r)).fst else (g.q (v r)).snd
  have sb k : signal (base k) = k := by simp [signal, base, pe, ve]
  obtain ⟨e, he, copy⟩ := copyCycles signal
  let sw (i : Fin 3) :=
    (enc.symm.trans (Equiv.prodCongr (Equiv.swap 0 i) (.refl V))).trans enc
  have swap i k : sw i (base k) = enc (i, k) := by simp [sw, base]
  let p : c.Prepared := {
    n
    small := by simpa [n, Nat.card_eq_fintype_card] using g.small
    pin := widen g.pin base
    step d := (if d = 0 then e else if d = 1 then sw 1 else sw 2).symm
    shift d r := if d = 0 then 0 else if d = 1 then (g.q (v r)).d else (g.q (v r)).e
    coord r := g.coord (v r)
    flag r := g.flag (v r)
    gates r := g.gates _
    -- Outgoing cables are all the direction-0 incoming bit.
    -- Thus each fiber-cycle carries a common variable (per lane).
    sign r a b xv bit jv :=
      if (∀ d, b d = a 0) then
        if port r = 0 then g.sign (v r) (b 0) ((g.q (v r)).op (a 1) (a 2)) xv bit jv
        else 1
      else 0
  }
  refine ⟨p, fun u x j => ?_⟩
  have ic0 (a : p.Cables) (r : Fin n) l : p.incoming a r l 0 = a (e r) l 0 := by
    change a (e r) (l + 0) 0 = _; rw [add_zero]
  have cell (a : p.Cables) (r : Fin n) l :
      p.atCell u x j a r l =
        if (∀ d, a r l d = a (e r) l 0) then
          if port r = 0 then
            g.sign (v r) (a r l 0) ((g.q (v r)).op (p.incoming a r l 1) (p.incoming a r l 2))
              (p.input u x r l) (l (g.coord (v r))) (g.flag (v r) j)
          else 1
        else 0 := by simp only [← ic0 a r]; rfl
  -- Cables on a variable assignment. This enforces fanout;
  -- permuting directions 1 and 2 brings the operands back to base.
  let put (b : V → c.Lane → Bool) : p.Cables := fun r l _ => b (signal r) l
  unfold Prepared.coeff contraction
  apply sum_cert put (fun a k l => a (base k) l 0)
  · intro b; funext; simp [put, sb]
  · intro b
    have reg (r : Fin n) l : ∀ d, put b r l d = put b (e r) l 0 := by simp [put, he]
    symm
    refine Fintype.prod_of_injective _ base.injective _ _ ?_ ?_
    · intro r hr
      obtain ⟨⟨i, k⟩, rfl⟩ := enc.surjective r
      have hi : i ≠ 0 := by rintro rfl; exact hr ⟨k, rfl⟩
      apply Finset.prod_eq_one
      intro l _; rw [cell, ite_eq_left (reg _ _)]; simp [pe, hi]
    · intro k
      apply Finset.prod_congr rfl
      intro l _
      have a1 : p.incoming (put b) (base k) l 1 = b (g.q k).fst (l + (g.q k).d) := by
        change b (signal (sw 1 (base k))) (l + (g.q (v (sw 1 (base k)))).d) = _
        simp [swap, signal, pe, ve]
      have a2 : p.incoming (put b) (base k) l 2 = b (g.q k).snd (l + (g.q k).e) := by
        change b (signal (sw 2 (base k))) (l + (g.q (v (sw 2 (base k)))).e) = _
        simp [swap, signal, pe, ve]
      have inb : p.input u x (base k) l = pick g.pin u x k l := pick_widen _ base ..
      have vb : v (base k) = k := ve _ _
      have putb : put b (base k) l 0 = b k l := by simp [put, sb]
      rw [cell, ite_eq_left (reg _ _), ite_eq_left (show port (base k) = 0 from pe _ _),
        vb, a1, a2, inb, putb]
      rfl
  · intro a ne
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ne
    have reg (r : Fin n) l : ∀ d, a r l d = a (e r) l 0 := by
      by_contra h; apply ne r l
      rw [cell, ite_eq_right h]; simp
    funext r l d
    change a r l d = a (base (signal r)) l 0
    rw [reg r l d]
    exact copy (fun r => a r l 0) (fun r => (reg r l 0).symm) _ _ (by rw [he, sb])

end Net

end OAI.NumberTheory.HeckeWeil.Flats.Diag
