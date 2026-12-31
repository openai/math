module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Canonical
public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Decompose

/-!
# Paired rays from splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open CategoryTheory.Langlands

open ED ED.Torsion
open scoped Ac

variable {d e : Type} [Fintype d] [Fintype e] [Division] [TorsionData]
  {C : Ac.{0}} {I J : Type}

def Ray.move {u : I → Width d} {X X' : I → C}
    (a : Ray u X) (iso : ∀ i, IsoA (X i) (X' i)) :
    Ray u X' where
  go i j := {
    toFun f := (iso i).inv ≫ₐ a.go i j f ≫ₐ (iso j).hom
    map_zero' := by simp
    map_add' _ _ := by simp [Mor.add_seq, Mor.seq_add] }
  one i := by simp [a.one]
  seq hf hg := by simp; rw [← a.seq hf hg, Mor.seq_assoc]

def blocks (u : I → Width d) (v : J → Width e) (p : I × J) : Width (d ⊕ e) :=
  (u p.1).sum (v p.2)

variable [SemTensor C]
  {u : I → Width d} {v : J → Width e} {X : I → C} {Y : J → C}
  {a : Ray u X} {b : Ray v Y}
abbrev PairRay (u : I → Width d) (v : J → Width e) (X : I → C) (Y : J → C) :=
  Ray (blocks u v) (fun p => X p.1 ⊗ₒ Y p.2)

def Paired (a : Ray u X) (b : Ray v Y) (c : PairRay u v X Y) : Prop :=
  ∀ (p q : I × J) {f g}, f ∈ gamma (u q.1 - u p.1) → g ∈ gamma (v q.2 - v p.2) →
    c.go p q (crossFn f g) = a.go p.1 q.1 f ⊗ₐ b.go p.2 q.2 g

omit [Division] [TorsionData] [Fintype d] [Fintype e] in
lemma blocks_sub (p q : I × J) :
    blocks u v q - blocks u v p = (u q.1 - u p.1).sum (v q.2 - v p.2) := by
  apply Subtype.ext
  ext (_|_) (_|_) : 1 <;> simp [blocks]

variable [TorsionLaws]

lemma Paired.expand [Division.Laws] {c : PairRay u v X Y} (hp : Paired a b c)
    (p q : I × J) {h} (hh : h ∈ gamma (blocks u v q - blocks u v p)) :
    ∃ (K : Type) (_ : Fintype K) (f : K → Fun d) (g : K → Fun e),
      (∀ k, f k ∈ gamma (u q.1 - u p.1)) ∧ (∀ k, g k ∈ gamma (v q.2 - v p.2)) ∧
      h = ∑ k, crossFn (f k) (g k) ∧
      c.go p q h = ∑ k, a.go p.1 q.1 (f k) ⊗ₐ b.go p.2 q.2 (g k) := by
  rw [blocks_sub] at hh
  obtain ⟨K,hK,f,g,hf,hg,rfl⟩ := Eval.expand hh
  refine ⟨K,hK,f,g,hf,hg,rfl, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => hp p q (hf k) (hg k))

lemma emit_cross {U V : Width d} {W Z : Width e} {f g}
    (hf : f ∈ gamma (V-U)) (hg : g ∈ gamma (Z-W)) :
    emit (U.sum W) (V.sum Z) (crossFn f g) = Division.box (emit _ _ f) (emit _ _ g) := by
  rw [← emit_eval (Division.box (emit U V f) (emit W Z g))]
  congr 1
  funext x
  rw [TorsionLaws.eval_box, eval_emit hf, eval_emit hg]
  rfl

variable {T : Target C} {D : Set (Width d)} {E : Set (Width e)}
  {A : Diagram d C} {B : Diagram e C} {H : Diagram (d ⊕ e) C}

section
variable (hb : IsBox T (tensorBi C) D E A B H)

def duo :
    PairRay (Subtype.val : D → _) (Subtype.val : E → _)
      (fun i => A i) (fun j => B j) :=
  (play hb.pencil (w := blocks Subtype.val Subtype.val)
    (fun p : D × E => Or.inl ⟨_,p.1.property,_,p.2.property,rfl⟩)).move
      (fun p => hb.splitting.iso p.1.property p.2.property)

lemma duo_go (p q f) :
    (duo hb).go p q f =
      hb.splitting.inv _ _ ≫ₐ H.map (emit _ _ f) ≫ₐ hb.splitting.hom _ _ := rfl

lemma duo_paired (hA : IsPencil T D A) (hB : IsPencil T E B) :
    Paired (beam hA) (beam hB) (duo hb) := by
  intro p q f g hf hg
  rw [duo_go, emit_cross hf hg, hb.splitting.natural p.1.property q.1.property
    p.2.property q.2.property, ← Mor.seq_assoc,
    hb.splitting.inv_hom p.1.property p.2.property, Mor.aid_seq]
  rfl

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
