module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Edge.Engrave
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Sword
import OAI.NumberTheory.Langlands.EquivExact

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
Extending a Sync hub to common Db coefficients, with tuple action.
-/

open _root_.CategoryTheory DG

namespace Edge

private theorem control_pre {A B : Type} [SmallCategory A] [SmallCategory B]
    {C D : DGCat.{0}} [Stable D] {j : A ⥤ C.Obj}
    (h : Control C D j) (p : B ⥤ A) [p.IsEquivalence] :
    Control C D (p ⋙ j) := by
  have n {F G : Enh C D}
      (k : ∀ x y, D.NoNeg (F.ob (j.obj (p.obj x))) (G.ob (j.obj (p.obj y)))) (a b) :
      D.NoNeg (F.ob (j.obj a)) (G.ob (j.obj b)) :=
    (k _ _).of_iso ((j ⋙ F.h).mapIso (p.objObjPreimageIso a))
      ((j ⋙ G.h).mapIso (p.objObjPreimageIso b))
  let w := (Functor.whiskeringLeft B A D.Obj).obj p
  constructor
  · intro F G α ha
    have : ∀ a, IsIso ((w.map (onGen j α)).app a) := ha
    have : IsIso (w.map (onGen j α)) := NatIso.isIso_of_isIso_app _
    have : IsIso (onGen j α) := isIso_of_reflects_iso _ w
    exact h.reflects _ (fun x => inferInstanceAs (IsIso ((onGen j α).app x)))
  · intro F G k
    have m : Function.Bijective (w.map (X := j ⋙ F.h) (Y := j ⋙ G.h)) :=
      ⟨w.map_injective, w.map_surjective⟩
    exact m.comp (h.bijective (n k))
  · intro F G k
    exact h.noNeg (n k)

variable {A E : Ac.{0}}

@[instance_reducible] def cell {p q : AF A E} (a : AT p q) :
    functor p ⟶ functor q :=
  ⟨a.app, fun _ _ => a.natural⟩

@[instance_reducible] def tile {p q : AF A E} (a : AI p q) :
    functor p ≅ functor q :=
  NatIso.ofComponents
    (fun x => ⟨_, _, (a.app x).hom_inv, (a.app x).inv_hom⟩)
    (fun f => a.natural f)

variable [Tensor A] {S : Store.{0}} {X : Stock A S}

@[instance_reducible] def ground (X : Stock A S) : X.wired ⥤ (Db X.C).Obj :=
  functor X.realize ⋙ Db.up X.C

theorem control [Db.Law] [X.Sound] (D : DGCat.{0}) [Stable D] :
    Control (Db X.C) D (ground X) := by
  let p := functor X.realize
  let : p.IsEquivalence := by
    let e := X.equivalence.equiv
    exact Functor.IsEquivalence.mk' (functor e.inverse) (tile e.unit) (tile e.counit)
  exact control_pre (Db.control ..) p

variable [QLinear E] {Λ : Type}

structure Etch (p : AF X.wired E) (u : Λ → AT p p) where
  t : Enh (Db X.C) (Db E)
  cmp : ground X ⋙ t.h ≅ functor p ⋙ Db.up E
  mark : Λ → (t ⟶ t)
  spell (l) (x) :
    atV (mark l) ((ground X).obj x) ≫ cmp.hom.app x =
      cmp.hom.app x ≫ (Db.up E).map ((u l).app x).cat

variable [Db.Law] [X.Sound] [Abel E] [Measured E]

theorem etch {p : AF X.wired E} (u : Λ → AT p p) :
    Nonempty (Etch p u) := by
  let e := X.equivalence.equiv
  obtain ⟨a⟩ := plate (e.symm.isEquiv.exact.seq (X.exact_wired p))
  let c : ground X ⋙ a.t.h ≅ functor p ⋙ Db.up E :=
    Functor.isoWhiskerLeft (functor X.realize) a.cmp ≪≫
      Functor.isoWhiskerRight (tile e.unit).symm (functor p ⋙ Db.up E)
  have n (x y) := (neg (p x) (p y)).of_iso (c.app x).symm (c.app y).symm
  let uo (l) := Functor.whiskerRight (cell (u l)) (Db.up E)
  choose m hm using fun l =>
    (control (X := X) _).lift (F := a.t) (G := a.t) n (c.hom ≫ uo l ≫ c.inv)
  refine ⟨⟨_, c, m, fun l x => ?_⟩⟩
  rw [hm]
  have h : (c.hom ≫ uo l ≫ c.inv) ≫ c.hom = c.hom ≫ uo l := by simp
  exact congrArg (fun f => f.app x) h

section

variable {C D : Type} [SmallCategory C] [SmallCategory D] {x y z : C}

def Runs (a : x ⟶ x) (b : y ⟶ y) (f : x ⟶ y) : Prop :=
  a ≫ f = f ≫ b

variable {a : x ⟶ x} {b : y ⟶ y} {c : z ⟶ z} {f : x ⟶ y} {g : y ⟶ z}

omit [Db.Law]
theorem Runs.trans (h : Runs a b f) (k : Runs b c g) : Runs a c (f ≫ g) := by
  rw [Runs, ← Category.assoc, h, Category.assoc, k, Category.assoc]

theorem Runs.map (h : Runs a b f) (F : C ⥤ D) : Runs (F.map a) (F.map b) (F.map f) := by
  rw [Runs, ← Functor.map_comp, h, Functor.map_comp]

end

variable {B : Ac} [Tensor B] {T : Store} {Y : Stock B T} {g : Gate X Y}
  {p : AF X.wired E} {u : Λ → AT p p} (a : Etch p u)
  {F : Enh (Db X.C) (Db Y.C)} (d : (stain X).Dilute (stain Y) g.recipe F)

@[instance_reducible] def rinse :
    functor g.see ⋙ Db.up Y.C ≅ ground X ⋙ F.h :=
  NatIso.ofComponents (fun x => d.cmp (X.off x)) (fun f => d.comm f)

def bolt {C D L : DGCat.{0}} (f : Enh C D) (g : Enh D L) :
    (g.comp f).h ≅ f.h ⋙ g.h :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun u => (Category.comp_id _).trans
      ((g.comp_h_map f u).trans (Category.id_comp _).symm))

def EdgeLine (v : Λ → Shelf Y) {q : AF E Y.C}
    (b : Plate q) (i : b.t.comp a.t ≅ F) : Prop :=
  ∀ (l) (x : A),
    Runs (b.t.h.map (atV (a.mark l) ((stain X).coat x)))
      ((stain Y).dye (action Y (v l) (g.j x)))
      (atV i.hom ((stain X).coat x) ≫ (d.cmp x).inv)

theorem match_line {v : Λ → Shelf Y} (h : g.Projects p u v) :
    ∃ (q : AF E Y.C) (b : Plate q) (i : b.t.comp a.t ≅ F),
      q.Scales 1 ∧ EdgeLine a d v b i := by
  obtain ⟨q, e, hq, he⟩ := h
  obtain ⟨b⟩ := plate hq.exact
  let c : ground X ⋙ (b.t.comp a.t).h ≅ functor g.see ⋙ Db.up Y.C :=
    Functor.isoWhiskerLeft _ (bolt a.t b.t) ≪≫
      Functor.isoWhiskerRight a.cmp b.t.h ≪≫
      Functor.isoWhiskerLeft (functor p) b.cmp ≪≫
      Functor.isoWhiskerRight (tile e) (Db.up Y.C)
  have n (x y) :=
    (neg (g.see x) (g.see y)).of_iso (c.app x).symm ((rinse d).app y)
  obtain ⟨i, hi⟩ := (control (X := X) _).lift_iso (F := b.t.comp a.t) (G := F)
    n (c ≪≫ rinse d)
  refine ⟨_, b, i, hq, fun l x => ?_⟩
  let w := X.on x
  have hi' : atV i.hom ((stain X).coat x) ≫ (d.cmp x).inv = c.hom.app w := by
    show atV i.hom ((ground X).obj w) ≫ (d.cmp x).inv = _
    rw [hi]
    exact (Iso.comp_inv_eq (rinse d |>.app w)).mpr rfl

  have r₁ := Runs.map (a.spell l w) b.t.h
  have r₂ : Runs (b.t.h.map ((Db.up E).map ((u l).app w).cat))
      ((Db.up Y.C).map (q.map ((u l).app w)).cat)
      (b.cmp.hom.app (p w)) := b.cmp.hom.naturality _
  have r₃ : Runs _ _ (e.app w).hom.cat := he l x
  have r := r₁.trans (r₂.trans (r₃.map (Db.up Y.C)))
  rw [hi']
  exact Runs.trans (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    r

end Edge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
