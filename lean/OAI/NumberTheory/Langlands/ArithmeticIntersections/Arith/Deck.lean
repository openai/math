module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Decks: compatible presentations on generic objects

Used in the cone lemma to avoid incompatibility with trimming.
A deck chooses for each generic object a coherent bundle and presentation
as a subquotient of its fiber. We consider maps *strictly* preserving this.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S T : Arith} {P : R.G}

structure CardFrame (P : R.G) where
  X : R.C
  bundle : IsBundle X
  sq : Sq (R.η X) P

attribute [instance] CardFrame.bundle

abbrev Deck (R : Arith) := ∀ P : R.G, CardFrame P

def Deck.ofTrim (R : Arith) [Trimmed R] : Deck R := fun P =>
  Classical.choice <| by
    obtain ⟨A,x,p,hp⟩ := Trimmed.generated P
    exact ⟨⟨A.obj, inferInstance, Sq.span _ _ (x.incl_monic.seq A.iso.inv_monic) hp⟩⟩

namespace CardFrame

variable (X : R.C) [IsBundle X] {Y : R.G}

def span (i : Mor Y (R.η X)) (p : Mor Y P) (hi : i.Monic) (hp : p.Epic) : CardFrame P :=
  ⟨X,inferInstance,Sq.span i p hi hp⟩

theorem span_proj (c : CardFrame P) :
    span c.X _ _ c.sq.hi.incl_monic c.sq.proj_epic = c :=
  congrArg (CardFrame.mk c.X inferInstance) c.sq.span_proj

theorem with_sq {q r : Sq (R.η X) P} :
    mk X inferInstance q = mk X inferInstance r ↔ q = r := by simp

end CardFrame


namespace Map

variable (m : Map R S)

def card (c : CardFrame P) : CardFrame (m.g P) :=
  ⟨m.c c.X, inferInstance, (Sq.epi _ (m.fiber.app c.X).hom_epic).seq (m.exactG.sq c.sq)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem card_span (X : R.C) [IsBundle X] {Y : R.G}
    {i : Mor Y (R.η X)} {p : Mor Y P} (hi : i.Monic) (hp : p.Epic) :
    m.card (.span X i p hi hp) =
      .span (m.c X) (m.g.map i ≫ₐ (m.fiber.app X).inv) (m.g.map p)
      ((m.exactG.map_monic hi).seq (m.fiber.app X).inv_monic) (m.exactG.map_epic hp) := by
  refine (CardFrame.with_sq _).mpr ?_
  dsimp only [CardFrame.span]
  rw [m.exactG.sq_span]
  apply Sq.ext
  intro x y
  simp only [Sq.seq_has, Sq.epi_has, exists_eq_left', Sq.span_has, Mor.seq_apply]
  apply exists_congr
  intro t
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

theorem id_card (c : CardFrame P) : (Map.id _).card c = c := by
  refine (CardFrame.with_sq _).mpr ?_
  exact ((congrArg (Sq.refl _ |>.seq) (AF.Exact.id_sq c.sq)).trans c.sq.refl_seq)

theorem seq_card (n : Map S T) (c : CardFrame P) :
    (m.seq n).card c = n.card (m.card c) := by
  unfold card
  dsimp only
  refine (CardFrame.with_sq _).mpr ?_
  rw [n.exactG.sq_seq,n.exactG.sq_epi,← Sq.seq_assoc,
    ← m.exactG.seq_sq]
  congr 1
  apply Sq.ext
  intro x y
  simp only [Sq.seq_has, Sq.epi_has, exists_eq_left']
  rw [← Mor.seq_apply]; rfl

private theorem cancel {C : Ac} [Abel C] {X Y Z : C} {f : Mor X Y} (hf : f.Epic)
    {q r : Sq Y Z} (h : (Sq.epi f hf).seq q = (Sq.epi f hf).seq r) : q = r := by
  apply Sq.ext
  intro y z
  obtain ⟨x,rfl⟩ := hf y
  simpa [Sq.seq_has] using (congrArg (fun q => q.has x z) h).to_iff

theorem card_injective (inj : Function.Injective m.c.obj) :
    Function.Injective (m.card (P := P)) := by
  rintro ⟨X,u,q⟩ ⟨Y,v,r⟩ h
  cases inj (a₁ := X) (a₂ := Y) (congrArg CardFrame.X h)
  have k : m.exactG.sq q = m.exactG.sq r :=
    cancel _ ((CardFrame.with_sq _).mp h)
  rw [← Sq.rel_inj, m.exactG.sq_rel, m.exactG.sq_rel] at k
  exact (CardFrame.with_sq _).mpr (Sq.rel_inj.mp <| m.faithfulG.sub_injective <|
    (m.g.bipIso ..).hom_monic.push_injective k)

def Decked (a : Deck R) (b : Deck S) : Prop :=
  ∀ P, m.card (a P) = b (m.g P)

theorem Decked.id (a : Deck R) : (Map.id R).Decked a a := fun _ => id_card _

theorem Decked.seq {a : Deck R} {b : Deck S} {c : Deck T} {m : Map R S} {n : Map S T}
    (h : m.Decked a b) (k : n.Decked b c) :
    (m.seq n).Decked a c := by
  intro P
  rw [seq_card,h,k]
  rfl

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
