module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Contravariant descent by refinement

There may be many indices over each object of C (e.g. presentations).
A partial contravariant additive functor on this duplicated preadditive
quiver, satisfying a local existence property, extends to a total one.
No identities/composition constraints on indices: arrows are just arrows
of C, so a change of index is automatically invertible for the extension.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {C D : Ac} {I : C → Type*}

open scoped Ac

structure ContraDescent (I : C → Type*) (D : Ac) where
  obj : ∀ {X}, I X → D
  rel : ∀ {X Y} (P : I X) (Q : I Y), Mor X Y → Mor (obj Q) (obj P) → Prop
  unique : ∀ ⦃X Y P Q⦄ ⦃f : Mor X Y⦄ ⦃a b⦄, rel P Q f a → rel P Q f b → a = b
  id : ∀ {X} (P : I X), rel P P (aid X) (aid (obj P))
  add : ∀ ⦃X Y P Q⦄ ⦃f g : Mor X Y⦄ ⦃a b⦄,
    rel P Q f a → rel P Q g b → rel P Q (f + g) (a + b)
  comp : ∀ ⦃X Y Z P Q S⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄ ⦃a b⦄,
    rel P Q f a → rel Q S g b → rel P S (f ≫ₐ g) (b ≫ₐ a)
  refine : ∀ {X Y} (P : I X) (Q : I Y) (f : Mor X Y), ∃ R a b,
    rel R P (aid X) a ∧ rel R Q f b ∧ a.IsIso

namespace ContraDescent

variable (d : ContraDescent I D) {X Y Z : C} {P R : I X} {Q : I Y}
  {f : Mor X Y} {a : Mor (d.obj P) (d.obj R)} {b : Mor (d.obj Q) (d.obj P)}

theorem comp_left (ha : d.rel R P (aid X) a) (hb : d.rel P Q f b) :
    d.rel R Q f (b ≫ₐ a) := Mor.aid_seq f ▸ d.comp ha hb

theorem comp_right {R : I Y} {c} (hb : d.rel P Q f b) (hc : d.rel Q R (aid Y) c) :
    d.rel P R f (c ≫ₐ b) := Mor.seq_aid f ▸ d.comp hb hc

variable (P Q f)

theorem exists_map : ∃ a, ∀ ⦃R b c⦄, d.rel R P (aid X) b → d.rel R Q f c → a ≫ₐ b = c := by
  obtain ⟨U, u, v, hu, hv, hi⟩ := d.refine P Q f
  refine ⟨v ≫ₐ hi.iso.inv, ?_⟩
  intro R b c hb hc
  obtain ⟨S, t, s, ht, hs, hj⟩ := d.refine R U (aid X)
  apply hj.cancel_right.mp
  rw [Mor.seq_assoc, d.unique (d.comp_left ht hb) (d.comp_left hs hu)]
  have e : hi.iso.inv ≫ₐ u = aid _ := hi.iso.inv_hom
  rw [Mor.seq_assoc, ← Mor.seq_assoc _ u, e, Mor.aid_seq]
  exact d.unique (d.comp_left hs hv) (d.comp_left ht hc)

/-- The total extension. -/
def map (f : Mor X Y) : Mor (d.obj Q) (d.obj P) := (d.exists_map P Q f).choose

variable {P Q f}

theorem map_seq_rel {c} (ha : d.rel R P (aid X) a) (hc : d.rel R Q f c) :
    d.map P Q f ≫ₐ a = c := (d.exists_map P Q f).choose_spec ha hc

theorem map_eq (hb : d.rel P Q f b) : d.map P Q f = b := by
  simpa using d.map_seq_rel (d.id _) hb

variable (P Q)

theorem map_aid : d.map P P (aid X) = aid (d.obj P) := d.map_eq (d.id P)

theorem map_add (f g : Mor X Y) : d.map P Q (f + g) = d.map P Q f + d.map P Q g := by
  obtain ⟨R, a, b, ha, hb, hi⟩ := d.refine P Q f
  obtain ⟨S, c, e, hc, he, hj⟩ := d.refine R Q g
  apply (hi.seq hj).cancel_right.mp
  have hz := d.comp_left hc ha
  have hu := d.comp_left hc hb
  rw [Mor.add_seq, d.map_seq_rel hz hu, d.map_seq_rel hz he]
  exact d.map_seq_rel hz (d.add hu he)

theorem map_seq (S : I Z) (f : Mor X Y) (g : Mor Y Z) :
    d.map P S (f ≫ₐ g) = d.map Q S g ≫ₐ d.map P Q f := by
  obtain ⟨T, a, b, ha, hb, _⟩ := d.refine Q S g
  obtain ⟨R, c, e, hc, he, hj⟩ := d.refine P T f
  apply hj.cancel_right.mp
  rw [Mor.seq_assoc, d.map_seq_rel hc (d.comp_right he ha),
    ← Mor.seq_assoc, d.map_seq_rel ha hb]
  exact d.map_seq_rel hc (d.comp he hb)

theorem vertical_isIso (R : I X) : (d.map P R (aid X)).IsIso :=
  ⟨d.map R P (aid X), by rw [← map_seq, Mor.aid_seq, map_aid],
    by rw [← map_seq, Mor.aid_seq, map_aid]⟩

end ContraDescent

end OAI.CategoryTheory.Langlands
