module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleAssay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawX

/-!
# Positioning the assay tapes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

variable {F S B : Type} {p : B → ℕ+}

/-- Choice of spectator arrangement for each basic label. -/
structure Layout (S : Type) (p : B → ℕ+) where
  book : ∀ b, Format S (Fin (p b).val)

namespace Layout

def On (l : Layout S p) (pool : Set S) : Prop :=
  ∀ b, ↑(l.book b).support ⊆ pool

variable [Field F] (l : Layout S p) (s : Assay F B)

/-- Induced arrangement on an arbitrary tape. -/
def fmt (g : Rows.Grade s.C) : Format S (s.Tape p g) :=
  (Format.pi (fun i => l.book (s.label i))).pull (s.readTape p).toEmbedding

lemma fmt_on {pool} (h : l.On pool) (g : Rows.Grade s.C) :
    ↑(l.fmt s g).support ⊆ pool := by
  intro x hx
  by_contra hp
  have ⟨a,b,hne⟩ := Format.mem_support.mp hx
  exact hne fun i => Format.on_support _ (fun t => hp (h (s.label i) t)) _ _

lemma book_cast {b b'} (e : b = b') {x a a' c c'}
    (h : (a' : Fin (p b').val).val = (a : Fin (p b).val).val)
    (k : (c' : Fin (p b').val).val = (c : Fin (p b).val).val) :
    (l.book b').eqAt x a' c' ↔ (l.book b).eqAt x a c := by
  subst b'
  rw [Fin.ext h, Fin.ext k]
lemma bath (b) :
    FitTape (l.book b) (l.fmt s (s.bath b).grade) (s.bathTape p b) := by
  intro x a c
  constructor
  · intro h
    let := s.posBath b
    exact (l.book_cast (s.labelBath b default).symm (s.readBath p b a _) (s.readBath p b c _)).mp
      (h default)
  · intro h i
    exact (l.book_cast (s.labelBath b i).symm (s.readBath p b a i) (s.readBath p b c i)).mpr h

lemma mul {g h} (m : s.Mix g h) :
    FitTape ((l.fmt s g).prod (l.fmt s h)) (l.fmt s (g*h)) (s.mulTape p m) := by
  rintro x ⟨a,b⟩ ⟨c,d⟩
  constructor
  · intro t
    constructor
    · intro i
      exact (l.book_cast (s.labelL m i).symm (s.readL p m a b i) (s.readL p m c d i)).mp
        (t (s.mulPos m (.inl i)))
    · intro i
      exact (l.book_cast (s.labelR m i).symm (s.readR p m a b i) (s.readR p m c d i)).mp
        (t (s.mulPos m (.inr i)))
  · rintro ⟨u,v⟩ i
    obtain ⟨i|i,rfl⟩ := (s.mulPos m).surjective i
    · exact (l.book_cast (s.labelL m i).symm (s.readL p m a b i) (s.readL p m c d i)).mpr (u i)
    · exact (l.book_cast (s.labelR m i).symm (s.readR p m a b i) (s.readR p m c d i)).mpr (v i)

lemma cast {g h} (e : g = h) :
    FitTape (l.fmt s g) (l.fmt s h) (Equiv.cast (congrArg (s.Tape p) e)) := by
  subst h
  exact .refl _

lemma single {b x} (h : l.book b = .single x) (n : ℕ) :
    l.fmt s ((s.bath b).grade ^ n) = .single x := by
  have key {T T' : Type} {D : Format S T'} {e : T ≃ T'}
      (g : FitTape (.single x) D e) : D = .single x := by
    ext y a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    simp [g y a b]
  have m : l.fmt s (s.bath b).grade = .single x :=
    key (h ▸ l.bath s b)
  induction n with
  | zero =>
    rw [pow_zero]
    let := s.uniqueTape p s.bare_one
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pow_succ]
    apply key (e := s.mulTape p (Classical.arbitrary _))
    have eq : ((l.fmt s ((s.bath b).grade ^ n)).prod (l.fmt s (s.bath b).grade)) =
        Format.single x := by
      rw [ih,m]
      ext y a b
      simp [Format.prod,Prod.ext_iff,imp_and]
    rw [← eq]
    exact l.mul s _

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
