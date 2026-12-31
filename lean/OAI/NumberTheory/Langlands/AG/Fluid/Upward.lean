module

public import OAI.NumberTheory.Langlands.AG.Fluid.Diagram
import OAI.NumberTheory.Langlands.AG.Fluid.Signal

/-!
# Gluing out of an fpqc-local upward region
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid

variable {k : Type} [CommRing k] {F : Fluid k} {X : Fluid k} {s : Region X}
  {A B C : CommAlgCat.{0} k} {x : X.obj A} {y : X.obj B}

lemma cart_over_id {m n : F.obj A} {f : F.hom m n} (e : ⌊f⌋ₐ = 𝟙 _) (h : Cart f) :
    ∃ g, ⌊g⌋ₐ = 𝟙 _ ∧ Cart g ∧ f ≫ₐ g = F.id _ ∧ g ≫ₐ f = F.id _ := by
  obtain ⟨g,r,t⟩ := h.lift (𝟙 _) (F.id _) (by simp [e])
  exact ⟨g,r,h.of_comp (t.symm ▸ cart_id _),t,h.ext (by simp [e,r]) (by rw [← assoc,t]; simp)⟩

lemma Diagram.Nat.Iso.symm {M N : Diagram s F} {f : M.Nat N} (h : f.Iso) :
    ∃ g : N.Nat M, g.Iso ∧ ∀ {A} {x : X.obj A} (hx : s.has x),
      f.app hx ≫ₐ g.app hx = F.id _ ∧ g.app hx ≫ₐ f.app hx = F.id _ := by
  choose g e t v w using fun {A} {x : X.obj A} (hx : s.has x) =>
    cart_over_id (f.base hx) (h hx)
  refine ⟨⟨g,e,fun a i j => ?_⟩,fun _ _ => t,fun hx => ⟨v hx,w hx⟩⟩
  apply (h i).ext (by simp [e])
  rw [← assoc, ← assoc, ← f.nat, assoc, v, v, comp_id, id_comp]

variable [Free X]

/-- Factor through a scalar change. -/
def liftVia {C} (x : X.obj A) (φ : A ⟶ C) (a : X.hom x y)
    (ψ : C ⟶ B) (e : φ ≫ ψ = ⌊a⌋ₐ) : X.hom (shift x φ) y :=
  ((all_cart (via x φ)).lift ψ a (by simpa using e)).choose

@[simp] lemma base_liftVia (φ : A ⟶ C) (a : X.hom x y) (ψ : C ⟶ B) (e) :
    ⌊liftVia x φ a ψ e⌋ₐ = ψ :=
  ((all_cart (via x φ)).lift ψ a (by simpa using e)).choose_spec.1

@[simp] lemma via_liftVia (φ : A ⟶ C) (a : X.hom x y) (ψ : C ⟶ B) (e) :
    via x φ ≫ₐ liftVia x φ a ψ e = a :=
  ((all_cart (via x φ)).lift ψ a (by simpa using e)).choose_spec.2

/-- Source for the diagram of legs into the region. -/
structure Apex (M : Diagram s F) (x : X.obj A) where
  m : F.obj A
  leg {B : _} {y : X.obj B} (a : X.hom x y) (i : s.has y) : F.hom m (M.obj i)
  base {B : _} {y : X.obj B} (a : X.hom x y) (i) : ⌊leg a i⌋ₐ = ⌊a⌋ₐ
  nat {B C : _} {y : X.obj B} {z : X.obj C} (a : X.hom x y) (b : X.hom y z) (i j) :
    leg a i ≫ₐ M.arr b i j = leg (a ≫ₐ b) j
  flat {B : _} {y : X.obj B} (a : X.hom x y) (i) : FF ⌊a⌋ₐ → Cart (leg a i)

attribute [simp] Apex.base

private def down (M : Diagram s F) (x : X.obj A) : Flood F A where
  dom φ := s.has (shift x φ)
  obj _ i := M.obj i
  map {B C φ ω} ψ e i j :=
    M.arr (liftVia x φ (via x ω) ψ (by simpa using e)) i j
  base _ _ _ _ := by simp
  comp {B C D φ ω η} ψ ζ e r i j h := by
    rw [← M.comp]
    congr 1
    apply (all_cart (via x φ)).ext (by simp)
    rw [← assoc]; simp

variable {P : Pool F} {M : Diagram s F}

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_apex (l : s.Local) (u : s.Up) (g : M.Good P) (c : M.Strong)
    (x : X.obj A) :
    ∃ a : Apex M x, P.ok a.m ∧ ∀ {B} {y : X.obj B} (f : X.hom x y) i, Cart (a.leg f i) := by
  obtain ⟨m,h,⟨t⟩⟩ := P.descent (down M x) (l.shift u x)
    (fun {B C φ} i ψ => u (liftVia x φ (via x (φ ≫ ψ)) ψ (by simp)) i)
    (fun _ i => g i) (fun _ _ _ _ => c _ _ _)
  have ok {B} {y : X.obj B} (a : X.hom x y) (i : s.has y) : s.has (shift x ⌊a⌋ₐ) :=
    u (((all_cart a).lift (𝟙 _) (via x ⌊a⌋ₐ) (by simp)).choose) i
  let leg {B} {y : X.obj B} (a : X.hom x y) (i : s.has y) : F.hom m (M.obj i) :=
    t.leg ⌊a⌋ₐ (ok a i) ≫ₐ M.arr (liftVia x ⌊a⌋ₐ a (𝟙 _) (by simp)) _ i
  have cf {B} {y : X.obj B} (a : X.hom x y) (i) : Cart (leg a i) :=
    (t.cart _ _).comp (c _ _ _)
  refine ⟨⟨m,leg,?_,?_,fun a i _ => cf a i⟩,h,cf⟩
  · intros; simp [leg]; erw [M.base, base_liftVia, Category.comp_id]
  · intro B C y z a b i j
    dsimp only [leg]
    rw [assoc, ← t.nat ⌊b⌋ₐ (φ := ⌊a⌋ₐ) (ω := ⌊a ≫ₐ b⌋ₐ) (by simp) (ok a i) (ok _ j), assoc]
    simp only [down]
    rw [← M.comp, ← M.comp]
    congr 2
    apply (all_cart (via x ⌊a⌋ₐ)).ext (by simp)
    rw [← assoc, via_liftVia, ← assoc, via_liftVia, via_liftVia]

omit [Free X] in
lemma Apex.ext_arrow (a : Apex M x) (l : s.Local)
    {m : F.obj B} (h : P.ok m) {f g : F.hom m a.m}
    (e : ⌊f⌋ₐ = ⌊g⌋ₐ)
    (e' : ∀ {C} {z : X.obj C} (w : X.hom x z) i, f ≫ₐ a.leg w i = g ≫ₐ a.leg w i) :
    f = g := by
  refine P.detect h e ((l x).mono ?_)
  rintro C _ ⟨_,w,rfl,i⟩ hw
  exact ⟨_,_,a.base w i,a.flat w i hw,e' w i⟩

lemma Apex.lift (a : Apex M x) (l : s.Local) (u : s.Up) (c : M.AlongFlat)
    {m : F.obj B} (h : P.ok m) (φ : B ⟶ A)
    (w : ∀ {C} {y : X.obj C} (_ : X.hom x y) (i : s.has y), F.hom m (M.obj i))
    (e : ∀ {C} {y : X.obj C} (b : X.hom x y) i, ⌊w b i⌋ₐ = φ ≫ ⌊b⌋ₐ)
    (r : ∀ {C D} {y : X.obj C} {z : X.obj D}
      (b : X.hom x y) (d : X.hom y z) i j, w b i ≫ₐ M.arr d i j = w (b ≫ₐ d) j) :
    ∃ f : F.hom m a.m, ⌊f⌋ₐ = φ ∧
      ∀ {C} {y : X.obj C} (b : X.hom x y) i, f ≫ₐ a.leg b i = w b i := by
  let S : Signal m a.m φ := {
    dom := fun ψ => s.has (shift x ψ)
    cover := l.shift u x
    obj := fun _ i => M.obj i
    left := fun ψ i => w (via x ψ) i
    right := fun ψ i => a.leg (via x ψ) i
    base_left := fun _ _ => by simp [e]
    base_right := fun _ _ => by simp
    flat := fun _ _ k => a.flat _ _ (by simpa)
    step := by
      intro C D ψ ω ζ e' i
      let b := liftVia x ψ (via x ω) ζ (by simpa using e')
      exact ⟨u b i,M.arr b _ _,by simp [b], by simp [r,b], by simp [a.nat,b],
        fun k => c _ _ _ (by simpa [b])⟩
    }
  obtain ⟨f,bf,p⟩ := S.splice P h
  refine ⟨f,bf,fun {C y} b i => ?_⟩
  have i' : s.has (shift x ⌊b⌋ₐ) :=
    u (((all_cart b).lift (𝟙 _) (via x ⌊b⌋ₐ) (by simp)).choose) i
  have p' : f ≫ₐ a.leg (via x ⌊b⌋ₐ) i' = w _ _ := p ⌊b⌋ₐ i'
  rw [← via_liftVia ⌊b⌋ₐ b (𝟙 _) (by simp), ← a.nat _ _ i', ← assoc, p', r]

omit [Free X] in
lemma Diagram.id_of_cart (M : Diagram s F) (i : s.has x)
    (c : Cart (M.arr (X.id x) i i)) :
    M.arr (X.id x) i i = F.id _ := by
  apply c.ext (by simp)
  rw [← M.comp, id_comp, comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- Extension from any upward fpqc-local region. -/
lemma extend_top (P : Pool F) (l : s.Local) (u : s.Up) :
    Extend P (le_top (a := s)) where
  object {M} g c := by
    choose a h ca using fun {A} (x : X.obj A) => exists_apex l u g c x
    choose f bf p using fun {A B} {x : X.obj A} {y : X.obj B} (e : X.hom x y) =>
      (a y).lift l u (fun _ _ _ _ e i j _ => c e i j) (h x) ⌊e⌋ₐ
        (fun b i => (a x).leg (e ≫ₐ b) i) (by intros; simp)
        (by intros; rw [Apex.nat, assoc])
    let N : Diagram ⊤ F := {
      obj := fun {A} {x : X.obj A} _ => (a x).m
      arr := fun e _ _ => f e
      base := fun e _ _ => bf e
      comp := fun b d _ _ _ => by
        apply Apex.ext_arrow _ l (h _) (by simp [bf])
        intros
        rw [assoc, p, p, p, assoc]
      }
    refine ⟨N,fun _ x _ => h x,?_,?_⟩
    · intro A B x y e _ _
      refine P.clear (h x) (h y) ((l y).mono ?_)
      rintro C _ ⟨_,b,rfl,i⟩ -
      exact ⟨_,_,(a y).base b i,ca y b i,by change Cart (f e ≫ₐ _); rw [p]; apply ca⟩
    · let j : (N.pull le_top).Nat M := {
        app := fun {A x} i => (a x).leg (X.id x) i
        base := fun _ => by erw [Apex.base, base_id]
        nat := fun e i t => by
          change f e ≫ₐ _ = _
          erw [p,Apex.nat,id_comp,comp_id]
        }
      have cj : j.Iso := fun _ _ i => ca _ _ i
      obtain ⟨_,d,-⟩ := cj.symm
      exact ⟨_,d⟩
  hom {M N} g c d := by
    let n {A} (x : X.obj A) : Apex (N.pull (le_top (a := s))) x := {
      m := N.obj (x := x) trivial
      leg := fun e _ => N.arr e trivial trivial
      base := fun e _ => N.base ..
      nat := fun _ _ _ _ => (N.comp _ _ trivial trivial trivial).symm
      flat := fun _ _ => d _ _ _
      }
    constructor
    · intro f g' e
      apply Diagram.Nat.ext
      intro A x i
      apply (n x).ext_arrow l (g i) (by simp)
      intro C z w j
      have : f.app (x := z) trivial = g'.app trivial :=
        congrArg (fun a => a.app j) e
      change f.app i ≫ₐ N.arr w _ _ = g'.app i ≫ₐ N.arr w _ _
      rw [← f.nat, ← g'.nat, this]
    intro f
    choose t bt r using fun {A} (x : X.obj A) =>
      (n x).lift l u (fun _ _ _ _ a _ _ => d a _ _) (g (x := x) trivial) (𝟙 _)
        (fun a i => M.arr a trivial trivial ≫ₐ f.app i)
        (by intros; simp; erw [f.base, Category.comp_id])
        (fun b e i j => by
          erw [assoc, ← f.nat e i j, M.comp b e trivial trivial trivial, assoc]; rfl)
    change ∀ {A} (x : X.obj A) {C} {z : X.obj C} (a : X.hom x z) i,
      t x ≫ₐ N.arr a trivial trivial = M.arr a trivial trivial ≫ₐ f.app i at r
    refine ⟨⟨fun _ => t _,fun _ => bt _,?nat⟩,?_⟩
    case nat =>
      intro A B x y a i j
      apply (n y).ext_arrow l (g i) (by simp [bt])
      intro C z b h
      change _ ≫ₐ N.arr b trivial trivial = _ ≫ₐ N.arr b trivial trivial
      erw [assoc,assoc,← N.comp,r x (a ≫ₐ b) h,r y b h,← assoc,← M.comp]
      rfl
    apply Diagram.Nat.ext
    intro A x i
    have : FF (𝟙 A) := RingHom.Flat.id _
    have e := r x (X.id x) i
    erw [N.id_of_cart _ (d (X.id x) _ _ (by simpa)), M.id_of_cart _ (c (X.id x) _ _),
      id_comp,comp_id] at e
    exact e

end Fluid
end OAI.NumberTheory.Langlands.AG
