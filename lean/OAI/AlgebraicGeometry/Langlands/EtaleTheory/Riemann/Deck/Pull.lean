module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Deck.Compare

/-! # Independence of pullback -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Deck
variable {L M N : Type} [Field L] [Field M] [Field N]
  {A A' A'' : Deck L} {B B' : Deck M} {C : Deck N}
  {R : Subring L} {S : Subring M} {T : Subring N}
  {p : Place L M} {q : Place M N} {n : ℕ}

abbrev Reads.hom {f} (r : Reads A B p R S f) (n) := r.pull.H n

lemma Reads.thenDo {f g} (r : Reads A B p R S f) (s : Reads B C q S T g) :
    Reads A C (p.thenDo q) R T (f ∘ g) := by
  constructor
  · rw [Place.then_pre]; exact r.ground.trans (p.ahead s.ground)
  · intro i; rw [Place.then_pre]; exact (r.patch _).trans (p.ahead (s.patch i))

lemma Reads.then_hom {f g} (r : Reads A B p R S f) (s : Reads B C q S T g)
    (x : (A.cech R).H n) :
    (r.thenDo s).hom n x = s.hom n (r.hom n x) := by
  induction x using Cx.induction; rfl

abbrev Sub.move {f} (r : Sub A A' f) (R) := (r.reads R).hom

lemma Sub.refl (A : Deck L) : Sub A A id := fun _ => le_rfl

lemma Sub.trans {f g} (r : Sub A A' f) (s : Sub A' A'' g) :
    Sub A A'' (f ∘ g) := fun i => (r _).trans (s i)

lemma Sub.refl_move (x : (A.cech R).H n) : (Sub.refl A).move R n x = x := by
  induction x using Cx.induction; rfl

lemma Sub.trans_move {f g} (r : Sub A A' f) (s : Sub A' A'' g)
    (x : (A.cech R).H n) :
    (r.trans s).move R n x = s.move R n (r.move R n x) := by
  induction x using Cx.induction; rfl

lemma Reads.after {f g} (r : Reads A' B p R S f) (s : Sub A A' g) :
    Reads A B p R S (g ∘ f) := ⟨r.ground,fun i => (s _).trans (r.patch i)⟩

lemma Reads.before {f g} (r : Reads A B p R S f) (s : Sub B B' g) :
    Reads A B' p R S (f ∘ g) := ⟨r.ground,fun i => (r.patch _).trans (p.ahead (s i))⟩

lemma Reads.after_hom {f g} (r : Reads A' B p R S f) (s : Sub A A' g)
    (x : (A.cech R).H n) :
    (r.after s).hom n x = r.hom n (s.move R n x) := by
  induction x using Cx.induction; rfl

lemma Reads.before_hom {f g} (r : Reads A B p R S f) (s : Sub B B' g)
    (x : (A.cech R).H n) :
    (r.before s).hom n x = s.move S n (r.hom n x) := by
  induction x using Cx.induction; rfl

abbrev twice (B : Deck M) : Deck M := ⟨B.I × Bool,fun i => B i.1⟩

lemma twice_sect (b : Bool) : Sub B.twice B (fun i => (i,b)) := fun _ => le_rfl

lemma twice_same (x : (B.twice.cech S).H n) :
    (twice_sect false).move S n x = (twice_sect true).move S n x := by
  have u : Sub B B.twice Prod.fst := fun _ => le_rfl
  have h : Function.Bijective (u.move S n) :=
    u.qi (fun _ w => disk_split (w 0,false) (patch_le w 0)) n
  obtain ⟨y,rfl⟩ := h.2 x
  rw [← Sub.trans_move, ← Sub.trans_move]

lemma Reads.same {f g} (r : Reads A B p R S f) (s : Reads A B p R S g)
    (x : (A.cech R).H n) :
    r.hom n x = s.hom n x := by
  have t : Reads A B.twice p R S (fun i => if i.2 then g i.1 else f i.1) :=
    ⟨r.ground,by rintro ⟨i,_|_⟩; exact r.patch i; exact s.patch i⟩
  have e := twice_same (t.hom n x)
  rw [← Reads.before_hom, ← Reads.before_hom] at e
  exact e

lemma Sub.same {f g} (r : Sub A A' f) (s : Sub A A' g) (x : (A.cech R).H n) :
    r.move R n x = s.move R n x := Reads.same ..

end Deck
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
