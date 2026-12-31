module

public import OAI.NumberTheory.Langlands.AG.Op.Composition
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.Units
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-! Small API for external products of absolute orientations. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X Y Z : Space k}

/-- Absolute operation. -/
abbrev AbsOp (X : Space k) := Op (toPt X)

/-- Compose with an absolute operation. -/
def Op.chain {a : Z ⟶ X} (x : AbsOp X) (α : Op a) : AbsOp Z :=
  x.thenAs α (Subsingleton.elim ..)

lemma Op.chain_assoc {a : Z ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ X}
    (x : AbsOp X) (β : Op b) (α : Op a)
    (hx : BRep (toPt X)) (hb : BRep b) (ha : BRep a) (e : a ≫ b = c) :
    (Op.chain x β).chain α = Op.chain x (β.thenAs α e) :=
  Op.assoc _ _ _ hx hb ha _ _ _ _

abbrev Rect (a : Z ⟶ X) (b : Z ⟶ Y) := IsPullback a b (toPt X) (toPt Y)

variable {a : Z ⟶ X} {b : Z ⟶ Y}

def boxOp (s : Rect a b) (x : AbsOp X) (y : AbsOp Y) : AbsOp Z :=
  Op.chain x (y.base s.flip)

lemma boxOp_flip (s : Rect a b) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y)) :
    boxOp s.flip y x = boxOp s x y :=
  Op.interchange _ _ hx hy s _ _

variable {U V W : Space k} {c : W ⟶ U} {d : W ⟶ V} {h : W ⟶ Z}

omit [BM (Space k)] [Biv (Space k)] in
lemma rect_factor {d : W ⟶ Y} {f : U ⟶ X} (s : Rect a b) (t : Rect c d)
    (ex : c ≫ f = h ≫ a) (ey : h ≫ b = d) :
    IsPullback c h f a := by
  subst d
  exact IsPullback.of_bot t ex s

lemma boxOp_left {d : W ⟶ Y} {f : U ⟶ X}
    (s : Rect a b) (t : Rect c d) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y))
    (α : Op f) (hf : BRep f) (ex : c ≫ f = h ≫ a) (ey : h ≫ b = d) :
    boxOp t (x.chain α) y = (boxOp s x y).chain (α.base (rect_factor s t ex ey)) := by
  have hu : BRep (toPt U) := hf.comp hx
  rw [← boxOp_flip t _ _ hu hy, ← boxOp_flip s _ _ hx hy]
  unfold boxOp
  rw [Op.chain_assoc _ _ _ hy (hx.base s) (hf.base (rect_factor s t ex ey)) ey]
  congr 1
  exact Op.thenAs_base _ _ hx hf s _ ey t


lemma boxOp_equiv {f : U ⟶ X} {g : V ⟶ Y}
    (s : Rect a b) (t : Rect c d) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y))
    (hf : BEquiv f) (hg : BEquiv g) (hh : BEquiv h)
    (ex : c ≫ f = h ≫ a) (ey : d ≫ g = h ≫ b) :
    boxOp t (x.chain hf.op) (y.chain hg.op) = (boxOp s x y).chain hh.op := by
  obtain ⟨P,p,q,r⟩ := obtain_pb f a
  have s' : Rect p (q ≫ b) := r.paste_vert s
  obtain ⟨j,hp,hq⟩ := r.exists_lift c h ex
  have ev : d ≫ g = j ≫ (q ≫ b) := by rw [ey, ← Category.assoc,hq]
  have hu : BRep (toPt U) := hf.proper.rep.comp hx
  have hv : BRep (toPt V) := hg.proper.rep.comp hy
  have hz : BRep (toPt Z) := (hy.base s.flip).comp hx
  have r' := rect_factor s'.flip t.flip ev hp
  rw [← boxOp_flip t _ _ hu hv,
    boxOp_left s'.flip t.flip _ _ hy hu _ hg.proper.rep ev hp,
    boxOp_flip s' _ _ hu hy,
    boxOp_left s s' _ _ hx hy _ hf.proper.rep r.w rfl,
    Op.chain_assoc _ _ _ hz (hf.proper.rep.base r) (hg.proper.rep.base r') hq]
  congr 1
  rw [hf.op_base r, hg.op_base r']
  exact (hf.base r).then_equiv _ _ hq

end OAI.NumberTheory.Langlands.AG
