module

public import OAI.NumberTheory.Langlands.AG.Op.Rescale

/-! # Representable maps with an operation
A little notation to help navigating large bivariant diagrams.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]

structure Stroke (X Y : C) where
  f : Y ⟶ X
  rep : BRep f
  op : Op f

namespace Stroke

variable {X Y Z W X' Y' Z' : C} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma ext {a b : Stroke X Y} (e : a.f = b.f) (h : a.op.cast e = b.op) : a = b := by
  cases a; cases b; cases e; cases h; rfl

lemma mk_inj {r : BRep f} {a b : Op f}
    (h : mk f r a = mk f r b) : a = b := by
  simpa using h

variable [HasPullbacks C]

variable (a : Stroke X Y) (b : Stroke Y Z)

def next : Stroke X Z :=
  ⟨_,b.rep.comp a.rep,a.op.thenAs b.op rfl⟩

scoped infixr:80 " ⨟ " => Stroke.next

@[simp] lemma next_f : (a ⨟ b).f = b.f ≫ a.f := rfl

lemma concat {h : Z ⟶ X} (e : b.f ≫ a.f = h) :
    a ⨟ b = ⟨h,e ▸ b.rep.comp a.rep,a.op.thenAs b.op e⟩ := by cases e; rfl

lemma assoc (c : Stroke Z W) : (a ⨟ b) ⨟ c = a ⨟ b ⨟ c := by
  rw [concat a (b ⨟ c) (Category.assoc ..)]
  exact ext rfl (Op.assoc a.op b.op c.op a.rep b.rep c.rep rfl rfl rfl _)

def Strong : Prop := ∃ i, a.op.Strong i
def Universal : Prop := a.op.UniversalIso

structure Copy (u : X' ⟶ X) (v : Y' ⟶ Y) (a' : Stroke X' Y') : Prop where
  pb : IsPullback v a'.f a.f u
  act : a.op.base pb = a'.op

variable {u : X' ⟶ X} {v : Y' ⟶ Y} {w : Z' ⟶ Z} {k : Y' ⟶ X'}

def base (s : IsPullback v k a.f u) : Stroke X' Y' :=
  ⟨_,a.rep.base s,a.op.base s⟩

omit [HasPullbacks C] in
@[simp] lemma base_f (s : IsPullback v k a.f u) : (a.base s).f = k := rfl

omit [HasPullbacks C] in
lemma copy (s : IsPullback v k a.f u) : a.Copy u v (a.base s) := ⟨s,rfl⟩

instance : MulAction ℚ (Stroke X Y) where
  smul r x := ⟨_,x.rep,r • x.op⟩
  one_smul _ := ext rfl (one_smul _ _)
  mul_smul _ _ _ := ext rfl (mul_smul ..)

omit [HasPullbacks C] in
@[simp] lemma smul_f (r : ℚ) : (r • a).f = a.f := rfl

lemma smul_next (r : ℚ) : (r • a) ⨟ b = r • (a ⨟ b) :=
  ext rfl (Op.smul_thenAs ..)

lemma next_smul (r : ℚ) : a ⨟ (r • b) = r • (a ⨟ b) :=
  ext rfl (Op.thenAs_smul ..)

variable {a b} {a' : Stroke X' Y'} {b' : Stroke Y' Z'}

omit [HasPullbacks C] in
lemma Copy.unique {a'' : Stroke X' Y'} (s : a.Copy u v a') (t : a.Copy u v a'')
    (e : a'.f = a''.f) : a' = a'' := by
  cases a'; cases a''; cases e
  exact ext rfl (s.act.symm.trans t.act)

omit [HasPullbacks C] in
lemma Copy.trans {X'' Y'' : C} {u' : X'' ⟶ X'} {v' : Y'' ⟶ Y'} {a'' : Stroke X'' Y''}
    (s : a.Copy u v a') (t : a'.Copy u' v' a'') :
    a.Copy (u' ≫ u) (v' ≫ v) a'' := by
  refine ⟨t.pb.paste_horiz s.pb,?_⟩
  rw [← Op.base_base _ s.pb t.pb,s.act,t.act]

lemma Copy.comp (s : a.Copy u v a') (t : b.Copy v w b') :
    (a ⨟ b).Copy u w (a' ⨟ b') := by
  refine ⟨t.pb.paste_vert s.pb,?_⟩
  unfold next
  dsimp only
  rw [Op.thenAs_base _ _ a.rep b.rep s.pb t.pb rfl,s.act,t.act]

lemma Copy.swap {c : Stroke X X'} {c' : Stroke Y Y'}
    (s : a.Copy c.f c'.f a') (t : c.Copy a.f a'.f c') :
    c ⨟ a' = a ⨟ c' := by
  rw [concat a _ s.pb.w]
  refine ext rfl ?_
  simpa only [s.act,t.act] using! Op.interchange a.op c.op a.rep c.rep s.pb s.pb.w rfl

omit [HasPullbacks C] in
lemma Copy.scale (s : a.Copy u v a') (r : ℚ) :
    (r • a).Copy u v (r • a') := by
  refine ⟨s.pb,?_⟩
  simpa only [s.act] using! a.op.smul_base r s.pb

omit [HasPullbacks C] in
lemma Copy.change {i : X' ⟶ X} {j : Y' ⟶ Y} (s : a.Copy u v a') (e : u = i) (g : v = j) :
    a.Copy i j a' := by cases e; cases g; exact s

omit [HasPullbacks C] in
lemma Copy.factor {X'' Y'' : C} {i : X'' ⟶ X} {j : Y'' ⟶ Y} {a'' : Stroke X'' Y''}
    {u' : X'' ⟶ X'} {v' : Y'' ⟶ Y'}
    (s : a.Copy u v a') (t : a.Copy i j a'')
    (h : v' ≫ a'.f = a''.f ≫ u') (e : u' ≫ u = i) (g : v' ≫ v = j) :
    a'.Copy u' v' a'' := by
  subst i j
  have p := IsPullback.of_right t.pb h s.pb
  refine ⟨p,?_⟩
  rw [← s.act, Op.base_base,t.act]

lemma Strong.cancel (h : a.Strong) {c : Stroke Y Z}
    (e : b.f = c.f) (g : a ⨟ b = a ⨟ c) : b = c := by
  cases b; cases c; cases e
  exact ext rfl (h.choose_spec.cancel (by assumption) rfl (mk_inj g))

lemma Strong.comp (h : a.Strong) (k : b.Strong) : (a ⨟ b).Strong :=
  ⟨_,h.choose_spec.thenAs k.choose_spec rfl⟩

lemma Strong.copy (h : a.Strong) (s : a.Copy u v a') : a'.Strong := by
  refine ⟨h.choose,?_⟩
  rw [← s.act]
  exact h.choose_spec.base _

lemma Strong.base (h : a.Strong) (s : IsPullback v k a.f u) : (a.base s).Strong :=
  h.copy (a.copy s)

lemma Universal.cancel (h : b.Universal) {c : Stroke X Y}
    (e : a.f = c.f) (g : a ⨟ b = c ⨟ b) : a = c := by
  cases a; cases c; cases e
  exact ext rfl (Op.UniversalIso.right_injective h (by assumption) b.rep rfl (mk_inj g))

omit [HasPullbacks C] in
lemma Universal.copy (h : a.Universal) (s : a.Copy u v a') : a'.Universal := by
  unfold Universal
  rw [← s.act]
  exact Op.UniversalIso.base h _


lemma Copy.split (s : a.Copy u v a') {c : Stroke X' Z'}
    (t : (a ⨟ b).Copy u w c) {g' : Z' ⟶ Y'}
    (e : w ≫ b.f = g' ≫ v) (d : g' ≫ a'.f = c.f) :
    IsPullback w g' b.f v :=
  .of_bot (by rw [d]; exact t.pb) e s.pb

lemma Copy.split_next (s : a.Copy u v a') {c : Stroke X' Z'}
    (t : (a ⨟ b).Copy u w c) {g' : Z' ⟶ Y'}
    (p : IsPullback w g' b.f v) (d : g' ≫ a'.f = c.f) :
    a' ⨟ b.base p = c :=
  (s.comp (b.copy p)).unique t d

lemma Strong.lift (h : a.Strong) (s : a.Copy u v a')
    (t : (a ⨟ b).Copy u w (a' ⨟ b')) (e : w ≫ b.f = b'.f ≫ v) : b.Copy v w b' := by
  have p := IsPullback.of_bot t.pb e s.pb
  have c : b.base p = b' :=
    (h.copy s).cancel rfl ((s.comp (b.copy p)).unique t rfl)
  exact c ▸ b.copy p

variable [BMLaws C]

def quotient (a : Stroke X Y) (c : Stroke X Z) (e : g ≫ a.f = c.f) : Stroke Y Z :=
  ⟨g, a.rep.of_comp (e.symm ▸ c.rep), a.op.divide e c.op⟩

lemma Strong.quot (h : a.Strong) (c : Stroke X Z) (e : g ≫ a.f = c.f) :
    a ⨟ a.quotient c e = c := by
  let d := a.quotient c e
  rw [concat a _ e]
  exact ext rfl (h.choose_spec.then_divide d.rep e _)

end OAI.NumberTheory.Langlands.AG.Stroke
