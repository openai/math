module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-!
# Admissible and tight arrows

Intermediate abstraction for the regular slice of the abelian envelope.

Imagine a category of integral models, with a faithful functor to the
generic category. The generic arrows that lift are called *admissible*.
Certain of those are marked *tight*; think for instance of saturated
monos. Tight arrows are used in two ways:

* tight generically-monic arrows realize kernels;
* tight generically-epic arrows are exact covers.

In our application, objects of this category will be frames, or rather
formal tensor words thereof. Since we build this auxiliary category
before having a concrete model, we describe it abstractly first as an
axiomatic system on labels with arrows via a predicate. We then pass
to Sheets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope

open Sheet

/-- A system of labels for objects and distinguished arrows in a
generic category sufficient to model the category of bundles. -/
structure Livery (G : Sheet) where
  Obj : Type 1
  η : Obj → G.Ob
  plus : Obj → Obj → Obj
  Adm : Obj → Obj → G.Arr → Prop
  Tight : Obj → Obj → G.Arr → Prop
  eta_plus (A B) : η (plus A B) = η A ⊞ η B
  has_zero : ∃ A, (η A).full = ⊥
  on {A B f} : Adm A B f → f :ₒ η A ⟶ η B
  id (A) : Adm A A (η A).id
  comp {A B C g f} : Adm B C g → Adm A B f → Adm A C (g ⊚ f)
  zero (A B) : Adm A B ((η A).zero (η B))
  neg {A B f} : Adm A B f → Adm A B (-f)
  add {A B f g} : Adm A B f → Adm A B g → Adm A B (f + g)
  inl (A B) : Adm A (plus A B) ((η A).inl (η B))
  inr (A B) : Adm B (plus A B) ((η A).inr (η B))
  fst (A B) : Adm (plus A B) A ((η A).fst (η B))
  snd (A B) : Adm (plus A B) B ((η A).snd (η B))
  adm {A B f} : Tight A B f → Adm A B f
  drop_mono {A B C i} {h : G.Arr} : Tight B C i → i.Mono →
    (h :ₒ η A ⟶ η B) → Adm A C (i ⊚ h) → Adm A B h
  drop_epi {A B C p} {h : G.Arr} : Tight A B p → p.Epi →
    (h :ₒ η B ⟶ η C) → Adm A C (h ⊚ p) → Adm B C h
  kernel {A B f} : Adm A B f →
    ∃ K i, Tight K A i ∧ i.Mono ∧ Exact i f
  factor {A B f} : Adm A B f →
    ∃ C e m, Tight A C e ∧ e.Epi ∧ Adm C B m ∧ m.Mono ∧ m ⊚ e = f
  base_change {A B C e f} : Tight A B e → e.Epi → Adm C B f →
    ∃ D p q, Tight D C p ∧ p.Epi ∧ Adm D A q ∧ f ⊚ p = e ⊚ q
  comp_cover {A B C e f} : Tight A B e → e.Epi →
    Adm B C f → f.Iso → Adm C B f.inv → Tight A C (f ⊚ e)

namespace Livery

variable {G B : Sheet} (L : Livery G) (Q : B.Map G)

/-- The regular category described by the system, presented on a Sheet
with generic functor `Q` (total, faithful). -/
structure Model where
  label : B.Ob ≃ L.Obj
  plus (X Y) : label (X ⊞ Y) = L.plus (label X) (label Y)
  eta (X) : L.η (label X) = Q.ob X
  fst (X Y) : Q.arr (X.fst Y) = (Q.ob X).fst (Q.ob Y)
  snd (X Y) : Q.arr (X.snd Y) = (Q.ob X).snd (Q.ob Y)
  adm (f : B.Arr) : L.Adm (label f.src) (label f.tgt) (Q.arr f)
  lift {X Y g} : L.Adm (label X) (label Y) g →
    ∃ f, (f :ₒ X ⟶ Y) ∧ Q.arr f = g
  epi {f : B.Arr} : L.Tight (label f.src) (label f.tgt) (Q.arr f) → (Q.arr f).Epi → f.Epi

end Livery
end OAI.NumberTheory.BSD.RADCOM.Envelope
