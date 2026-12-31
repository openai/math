module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel

/-!
# A logical relation for mixed squares of raw matrices

```
               f
   packet a -----> packet b
           |      |
         h |      | g
           v      v
   packet c -----> packet d
               k
```

`f` and `k` are on the left; `h` and `g` are on the right. Typically this says
that all four admit lifts and they make the square commute in a common quotient:
`f ; g = h ; k`.

This predicate is in addition to an enamel (uses its cross relation); whisker
stability suffices for us.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

namespace Enamel

variable {E : Enamel R R'}

abbrev Pkt.LM (a b : E.Pkt) := Mat R B.A a.left b.left

abbrev Pkt.RM (a b : E.Pkt) := ∀ i, Mat (R' i) (B' i).A (a.right i) (b.right i)

structure Cove (E : Enamel R R') where
  Square (a b c d : E.Pkt) : a.LM b → b.RM d → a.RM c → c.LM d → Prop
  wl {a b c d f g h k} (p : E.Pkt) : Square a b c d f g h k →
    Square (p.mul a) (p.mul b) (p.mul c) (p.mul d)
      (f.wl p.left) (fun i => (g i).wl (p.right i))
      (fun i => (h i).wl (p.right i)) (k.wl p.left)
  wr {a b c d f g h k} (p : E.Pkt) : Square a b c d f g h k →
    Square (a.mul p) (b.mul p) (c.mul p) (d.mul p)
      (f.wr p.left) (fun i => (g i).wr (p.right i))
      (fun i => (h i).wr (p.right i)) (k.wr p.left)

namespace Cove

inductive Cleared (V : E.Cove) :
    {p q r s : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} → {p' q' r' s' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade} →
    Mat R B.A p q → (∀ i, Mat (R' i) (B' i).A (q' i) (s' i)) →
    (∀ i, Mat (R' i) (B' i).A (p' i) (r' i)) → Mat R B.A r s → Prop
  | mk {a b c d f g h k} : V.Square a b c d f g h k → Cleared V f g h k

variable {V : E.Cove}
variable {p q r s t : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} {p' q' r' s' t' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade}
variable {f : Mat R B.A p q} {g : ∀ i, Mat (R' i) (B' i).A (q' i) (s' i)}
variable {h : ∀ i, Mat (R' i) (B' i).A (p' i) (r' i)} {k : Mat R B.A r s}

lemma Cleared.wl (e : V.Cleared f g h k) (ht : E.Wrapped t t') :
    V.Cleared (f.wl t) (fun i => (g i).wl (t' i)) (fun i => (h i).wl (t' i)) (k.wl t) := by
  obtain ⟨e⟩ := e
  obtain ⟨x⟩ := ht
  exact .mk (V.wl x e)

lemma Cleared.wr (e : V.Cleared f g h k) (ht : E.Wrapped t t') :
    V.Cleared (f.wr t) (fun i => (g i).wr (t' i)) (fun i => (h i).wr (t' i)) (k.wr t) := by
  obtain ⟨e⟩ := e
  obtain ⟨x⟩ := ht
  exact .mk (V.wr x e)

private theorem expressed (e : V.Cleared f g h k)
    (a b c d : E.Pkt) (hp : p = a.left) (hq : q = b.left)
    (hr : r = c.left) (hs : s = d.left)
    (hp' : p' = a.right) (hq' : q' = b.right) (hr' : r' = c.right) (hs' : s' = d.right) :
    V.Square a b c d
      (by unfold Pkt.LM; exact hp ▸ hq ▸ f)
      (by unfold Pkt.RM; exact hq' ▸ hs' ▸ g)
      (by unfold Pkt.RM; exact hp' ▸ hr' ▸ h)
      (by unfold Pkt.LM; exact hr ▸ hs ▸ k) := by
  cases e
  have ha := Pkt.ext hp hp'
  have hb := Pkt.ext hq hq'
  have hc := Pkt.ext hr hr'
  have hd := Pkt.ext hs hs'
  subst a b c d
  assumption

theorem cleared_iff (a b c d : E.Pkt) {f : a.LM b} {g : b.RM d} {h : a.RM c} {k : c.LM d} :
    V.Cleared f g h k ↔ V.Square a b c d f g h k :=
  ⟨fun e => expressed e a b c d rfl rfl rfl rfl rfl rfl rfl rfl, .mk⟩

/-- For applications with no mixed clearance. -/
def void (E : Enamel R R') : E.Cove where
  Square _ _ _ _ _ _ _ _ := False
  wl _ := False.elim
  wr _ := False.elim

end Cove

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
