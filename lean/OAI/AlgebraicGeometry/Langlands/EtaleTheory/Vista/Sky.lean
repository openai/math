module

public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.QcqsMap
public import OAI.NumberTheory.Langlands.AG.Finite

/-! # Affine systems with cartesian arrows, including a top vertex -/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open NumberTheory.Langlands.AG Space

variable {ι : Type} [Preorder ι]

abbrev Vista (ι : Type) [Preorder ι] := InvSystem ℤ (WithTop ι)

namespace Vista

open NumberTheory.Langlands

variable {X Y Z : Vista ι}

abbrev stage (X : Vista ι) : InvSystem ℤ ι :=
  X.reindex (fun _ _ e => WithTop.coe_le_coe.mpr e)

abbrev proj (X : Vista ι) (i : ι) : X.obj ⊤ ⟶ X.obj i := X.map le_top

structure Good (X : Vista ι) : Prop where
  lim : X.stage.IsAffineLimit X.proj
  noeth (i : WithTop ι) : NoetherianScheme (X.obj i)

structure Cart (X Y : Vista ι) where
  f (i : WithTop ι) : X.obj i ⟶ Y.obj i
  sq {i j : WithTop ι} (e : i ≤ j) : IsPullback (X.map e) (f j) (f i) (Y.map e)
  ft (i) : FiniteType (f i)

def Cart.comp (f : Cart X Y) (g : Cart Y Z) : Cart X Z where
  f i := f.f i ≫ g.f i
  sq e := (f.sq e).paste_vert (g.sq e)
  ft i := (f.ft i).comp (g.ft i)

section
variable [OrderBot ι]

lemma Cart.good (f : Cart X Y) (hy : Good Y) : Good X := by
  have no (i : WithTop ι) : NoetherianScheme (X.obj i) := letI := hy.noeth i; (f.ft i).noetherian
  refine ⟨⟨⟨fun e => X.map_trans _ _, ?_, ?_⟩, fun i => inferInstanceAs (QcqsScheme (X.obj i)),
    fun e => (hy.lim.transition e).base (f.sq _).flip⟩, no⟩
  · intro A x hx
    obtain ⟨y,hy⟩ := hy.lim.lift (fun i => (f.f i).app (x i)) fun e =>
      ((f.sq (WithTop.coe_le_coe.mpr e)).w_app _).symm.trans (congrArg _ (hx e))
    obtain ⟨z,hz,e⟩ := (f.sq le_top).exists_app (x ⊥) y (hy _).symm
    refine ⟨z, fun i => (f.sq (WithTop.coe_le_coe.mpr bot_le)).app_ext ?_ ?_⟩
    · rw [← comp_app, proj, X.map_trans, hz, ← hx (i := ⊥) (j := i) bot_le]
      rfl
    · exact ((f.sq le_top).w_app z).trans ((congrArg _ e).trans (hy i))
  · intro A a b e
    refine (f.sq le_top).app_ext (e ⊥) (hy.lim.uniq _ _ fun i => ?_)
    exact ((f.sq le_top).w_app a).symm.trans ((congrArg _ (e i)).trans ((f.sq le_top).w_app b))

end

lemma fp {U V : Space ℤ} [NoetherianScheme V] {f : U ⟶ V} (hf : FiniteType f) :
    FinitePresentation f := by
  have := hf.noetherian
  refine ⟨TargetLocal.of_chart LocallyFinitePresentation (relZariski f) ?_, hf.quasiCompact,
    (qcqsMap f).qs⟩
  intro A y hy
  have := hy.isNoetherianRing
  have h := hf.locallyFiniteType.pb_snd (ofPoint y)
  have := h.representable.scheme
  apply Locally.of_onCharts
  intro B x hx
  let := (x.1.2).hom.toRingHom.toAlgebra
  exact Algebra.FinitePresentation.of_finiteType.mp
    (show Algebra.FiniteType A B from h.onCharts x hx)

lemma open_ft {U V : Space ℤ} [NoetherianScheme V] {f : U ⟶ V} (hf : OpenImm f) :
    FiniteType f := by
  have := hf.noetherian
  exact ⟨hf.locally _, quasiCompact_of_noetherian _⟩

open Filter

lemma Cart.eventually_spread [OrderBot ι] [IsDirectedOrder ι] (f : Cart X Y) (hy : Good Y)
    {P : InvSystem.ArrowProp ℤ} (hp : InvSystem.Spreads ℤ P) (h : P (f.f ⊤)) :
    ∀ᶠ i : ι in atTop, P (f.f i) := by
  have := hy.noeth (↑(⊥ : ι))
  have hf := fp (f.ft (↑(⊥ : ι)))
  exact (hp hy.lim (i := ⊥) hf (f.sq le_top) h).mono
    (fun _ hh => hh bot_le (f.sq _))

structure Arr (X Y : Vista ι) where
  f (i : WithTop ι) : X.obj i ⟶ Y.obj i
  w {i j : WithTop ι} (e : i ≤ j) : X.map e ≫ f i = f j ≫ Y.map e

def Cart.arr (f : Cart X Y) : Arr X Y := ⟨_, fun e => (f.sq e).w⟩

structure Box {A B C : Space ℤ} (f : A ⟶ C) (g : B ⟶ C) where
  T : Space ℤ
  a : T ⟶ A
  b : T ⟶ B
  sq : IsPullback a b f g

def box {A B C : Space ℤ} (f : A ⟶ C) (g : B ⟶ C) : Box f g :=
  ⟨_,_,_,pb.isPullback ..⟩

abbrev Boxes (f : Arr X Z) (g : Arr Y Z) :=
  (i : WithTop ι) → Box (f.f i) (g.f i)

namespace Boxes

variable {f : Arr X Z} {g : Arr Y Z} (p : Boxes f g)

def ofTop (f : Arr X Z) (g : Arr Y Z) (b : Box (f.f ⊤) (g.f ⊤)) : Boxes f g :=
  WithTop.recTopCoe b (fun _ => box ..)

def map {i j : WithTop ι} (e : i ≤ j) : (p j).T ⟶ (p i).T :=
  (p i).sq.lift ((p j).a ≫ X.map e) ((p j).b ≫ Y.map e) (by
    rw [Category.assoc, Category.assoc, f.w, g.w]; exact (p j).sq.w_assoc _)

lemma a {i j : WithTop ι} (e : i ≤ j) : p.map e ≫ (p i).a = (p j).a ≫ X.map e :=
  (p i).sq.lift_fst ..

lemma b {i j : WithTop ι} (e : i ≤ j) : p.map e ≫ (p i).b = (p j).b ≫ Y.map e :=
  (p i).sq.lift_snd ..

def obj : Vista ι where
  obj i := (p i).T
  map := p.map
  map_refl i := (p i).sq.hom_ext (by simp [a]) (by simp [b])
  map_trans {i _ _} _ _ := (p i).sq.hom_ext
    (by rw [Category.assoc,a,← Category.assoc,a,Category.assoc,X.map_trans,a])
    (by rw [Category.assoc,b,← Category.assoc,b,Category.assoc,Y.map_trans,b])

def cartA {g : Cart Y Z} (p : Boxes f g.arr) : Cart p.obj X where
  f i := (p i).a
  sq {i j} e := by
    show IsPullback (p.map e) _ _ _
    refine .of_right ?_ (p.a e) (p i).sq.flip
    rw [p.b e, f.w e]
    exact (p j).sq.flip.paste_horiz (g.sq e)
  ft i := (g.ft i).base (p i).sq.flip

def cartB {f : Cart X Z} (p : Boxes f.arr g) : Cart p.obj Y where
  f i := (p i).b
  sq {i j} e := by
    show IsPullback (p.map e) _ _ _
    refine .of_right ?_ (p.b e) (p i).sq
    rw [p.a e, g.w e]
    exact (p j).sq.paste_horiz (f.sq e)
  ft i := (f.ft i).base (p i).sq

end Boxes

variable (ι) in
def const (A : Space ℤ) : Vista ι where
  obj _ := A
  map _ := 𝟙 _
  map_refl _ := rfl
  map_trans _ _ := Category.id_comp _

variable (ι) in
def constant {A B : Space ℤ} {f : A ⟶ B} (h : FiniteType f) :
    Cart (const ι A) (const ι B) where
  f _ := f
  sq _ := .of_id_fst
  ft _ := h

structure Anchor (X : Vista ι) (A : Space ℤ) where
  f (i : WithTop ι) : X.obj i ⟶ A
  w {i j : WithTop ι} (e : i ≤ j) : X.map e ≫ f i = f j

variable {A B : Space ℤ}

def Anchor.arr (x : Anchor X A) : Arr X (const ι A) :=
  ⟨x.f, fun e => (x.w e).trans (Category.comp_id _).symm⟩

lemma Anchor.pull (x : Anchor X A) {g : B ⟶ A} (h : FiniteType g) :
    ∃ (Y : Vista ι) (f : Cart Y X) (y : Anchor Y B),
      ∀ i, IsPullback (y.f i) (f.f i) g (x.f i) := by
  let p : Boxes (constant ι h).arr x.arr := fun _ => box ..
  exact ⟨_, p.cartB, ⟨fun i => (p i).a, fun e => (p.a e).trans (Category.comp_id _)⟩,
    fun i => (p i).sq⟩

def shift (i : ι) : WithTop (Set.Ici i) → WithTop ι := WithTop.map Subtype.val

lemma shift_mono (i : ι) : Monotone (shift i) :=
  Monotone.withTop_map (fun _ _ e => e)

abbrev cut (X : Vista ι) (i : ι) : Vista (Set.Ici i) := X.reindex (shift_mono i)

def platform (X : Vista ι) (i : ι) : Anchor (X.cut i) (X.obj i) where
  f j := X.map (by cases j with
    | top => exact le_top
    | coe j => exact WithTop.coe_le_coe.mpr j.2)
  w _ := X.map_trans _ _

def Anchor.cut (x : Anchor X A) (i : ι) : Anchor (X.cut i) A :=
  ⟨fun j => x.f (shift i j), fun e => x.w (shift_mono i e)⟩

def Cart.cut (f : Cart X Y) (i : ι) : Cart (X.cut i) (Y.cut i) :=
  ⟨fun j => f.f (shift i j), fun e => f.sq (shift_mono i e), fun _ => f.ft _⟩

lemma Good.cut [IsDirectedOrder ι] (h : Good X) (i : ι) : Good (X.cut i) :=
  ⟨⟨h.lim.toIsLimit.tail i, fun _ => h.lim.stage _, fun e => h.lim.transition e⟩,
    fun _ => h.noeth _⟩

variable {s : InvSystem ℤ ι} {π : (i : ι) → A ⟶ s.obj i}

def withTop (h : s.IsLimit π) : Vista ι where
  obj := WithTop.recTopCoe A s.obj
  map := by
    intro i j
    induction i <;> induction j <;> intro e
    · exact 𝟙 _
    · exact ((WithTop.coe_lt_top _).not_ge e).elim
    · exact π _
    · exact s.map (WithTop.coe_le_coe.mp e)
  map_refl i := by
    cases i
    · rfl
    · exact s.map_refl _
  map_trans {i j l} a b := by
    cases i <;> cases j <;> cases l
    all_goals first
      | exact ((WithTop.coe_lt_top _).not_ge a).elim
      | exact ((WithTop.coe_lt_top _).not_ge b).elim
      | skip
    · exact Category.id_comp _
    · exact Category.id_comp _
    · exact h.comm (WithTop.coe_le_coe.mp a)
    · exact s.map_trans _ _

lemma good_withTop (h : s.IsAffineLimit π) (hn : ∀ i, NoetherianScheme (s.obj i))
    [NoetherianScheme A] : Good (withTop h.toIsLimit) := by
  refine ⟨h, ?_⟩
  intro i
  cases i
  · exact inferInstanceAs (NoetherianScheme A)
  · exact hn _

end Vista
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
