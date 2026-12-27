module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View

/-!
# Label-dependent actions on scalar sections
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw.Sheet

variable {C : P4.Context} (D : Sheet C) {n n' : Node} (a : Wheel C n)
    {M N P : FAb}

/-- Action by a locally constant label function with values in
coefficient arrows. Extend arbitrarily at invalid inputs. -/
noncomputable def act (f : Paint → (M ⟶ N)) :
    (D.V a).obj M ⟶ (D.V a).obj N := by exact D.words a f

variable {f g : Paint → (M ⟶ N)}

lemma act_ext (hf : n.Label a.val.face f) (hg : n.Label a.val.face g)
    (h : ∀ x, Good a.val x → f x = g x) :
    D.act a f = D.act a g := by exact (D.says_words a hf).ext (D.says_words a hg) h

@[simp] lemma act_const (f : M ⟶ N) :
    D.act a (fun _ => f) = (D.V a).map f := by exact (D.says_words a (.const f)).unique (.const f)

lemma act_add (hf : n.Label a.val.face f) (hg : n.Label a.val.face g) :
    D.act a (fun x => f x + g x) = D.act a f + D.act a g := by exact (D.says_words a (hf.zip hg _)).unique ((D.says_words a hf).add (D.says_words a hg))

@[reassoc] lemma act_act {g : Paint → (N ⟶ P)}
    (hf : n.Label a.val.face f) (hg : n.Label a.val.face g) :
    D.act a f ≫ D.act a g = D.act a (fun x => f x ≫ g x) := by exact ((D.says_words a hf).comp (D.says_words a hg)).unique (D.says_words a (hf.zip hg _))

variable {D a} {E : Sheet C} {b : Wheel C n'}

@[reassoc] lemma act_move
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val)
    (hf : n.Label a.val.face f) :
    D.act a f ≫ (move d e h).app N = (move d e h).app M ≫ E.act b f := by exact (D.says_words a hf).travel (E.says_words b (hf.mono e h.1)) d e h

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
