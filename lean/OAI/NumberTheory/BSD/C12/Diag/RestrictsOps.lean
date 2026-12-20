module

public import OAI.NumberTheory.BSD.C12.Diag.Restricts
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
import OAI.NumberTheory.BSD.C06.Decor.StrictOps

/-!
# Operations on restricting diagrams

Tensor and product preservation for the strict maps, hence for
restriction to a subquotient.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable [DiagramAPI] {X Y Z W : s.B.G.Obj}
variable {r : s.Rep f X} {t : s.Rep f Y} {v : s.Rep f Z} {u : s.Rep f W}
variable {α : Type} [Finite α] {A B : α → s.B.G.Obj}
variable {m : ∀ i, s.Rep f (A i)} {n : ∀ i, s.Rep f (B i)}
variable {g : X ⟶ₒ Y} {k : Z ⟶ₒ W}

namespace Embeds

theorem prodMap (h : r.Embeds t g) (h' : v.Embeds u k) :
    (r.prod v).Embeds (t.prod u) (g.prodMap k) where
  good := h.good.prodMap h'.good
  form z := by
    rw [prod_form, prod_form]
    exact (h.form z).prodMap (h'.form z)

theorem piMap {p : ∀ i, A i ⟶ₒ B i} (h : ∀ i, (m i).Embeds (n i) (p i)) :
    (pi m).Embeds (pi n) (Hom.piMap p) where
  good := .piMap (fun i => (h i).good)
  form z := by
    rw [pi_form, pi_form]
    exact .piMap (fun i => (h i).form z)

theorem tens (h : r.Embeds t g) (h' : v.Embeds u k) :
    (r.tens v).Embeds (t.tens u) (g ⊗ₕ k) where
  good := h.good.tens h'.good
  form z := by
    rw [tens_form, tens_form]
    exact (h.form z).tens (h'.form z)

end Embeds

namespace Projects

theorem prodMap (h : r.Projects t g) (h' : v.Projects u k) :
    (r.prod v).Projects (t.prod u) (g.prodMap k) where
  good := h.good.prodMap h'.good
  form z := by
    rw [prod_form, prod_form]
    exact (h.form z).prodMap (h'.form z)

theorem piMap {p : ∀ i, A i ⟶ₒ B i} (h : ∀ i, (m i).Projects (n i) (p i)) :
    (pi m).Projects (pi n) (Hom.piMap p) where
  good := .piMap (fun i => (h i).good)
  form z := by
    rw [pi_form, pi_form]
    exact .piMap (fun i => (h i).form z)

theorem tens (h : r.Projects t g) (h' : v.Projects u k) :
    (r.tens v).Projects (t.tens u) (g ⊗ₕ k) where
  good := h.good.tens h'.good
  form z := by
    rw [tens_form, tens_form]
    exact (h.form z).tens (h'.form z)

end Projects

namespace Restricts

variable {q : X.Subquot Y} {q' : Z.Subquot W}

theorem prod (h : r.Restricts t q) (h' : v.Restricts u q') :
    (r.prod v).Restricts (t.prod u) (q.prod q') := by
  obtain ⟨_, i, p⟩ := h
  obtain ⟨_, j, q⟩ := h'
  exact ofSpan (i.prodMap j) (p.prodMap q)

theorem pi {a : ∀ i, (A i).Subquot (B i)}
    (h : ∀ i, (m i).Restricts (n i) (a i)) :
    (Rep.pi m).Restricts (Rep.pi n) (.pi a) := by
  choose t ht using h
  exact mk' (.piMap (fun i => (ht i).1)) (.piMap (fun i => (ht i).2))
    (Subquot.Span.pi fun i => (a i).canonical).iff

theorem tens (h : r.Restricts t q) (h' : v.Restricts u q') :
    (r.tens v).Restricts (t.tens u) (q.tens q') := by
  obtain ⟨_, i, p⟩ := h
  obtain ⟨_, j, q⟩ := h'
  exact ofSpan (i.tens j) (p.tens q)

end Restricts

end OAI.NumberTheory.BSD.Deck.Screen.Rep
