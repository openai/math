module

public import OAI.NumberTheory.Langlands.AG.Fluid.Cover
import OAI.NumberTheory.Langlands.AG.Fluid.Cover.Descent
import OAI.NumberTheory.Langlands.AG.Fluid.Upward

/-!
# Dense full restrictions

Application of cover descent to a full subshape of marked tokens. If G is a
groupoid, we will take the marking either to select affine flat test points,
or to come from restricting G to a cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid
open Cover

variable {k : Type} [CommRing k]

structure Mark (X : Fluid k) where
  obj : CommAlgCat.{0} k → Type
  app : ∀ {A}, obj A → X.obj A

namespace Mark

variable {X F : Fluid k}

/-- Full restriction to marked tokens. -/
def shape (s : Mark X) : Fluid k where
  obj := s.obj
  hom i j := X.hom (s.app i) (s.app j)
  id i := X.id (s.app i)
  comp := X.comp
  id_comp := X.id_comp
  comp_id := X.comp_id
  assoc := X.assoc
  base := X.base
  base_id _ := X.base_id _
  base_comp := X.base_comp

def res (s : Mark X) (D : Diag X F) : Diag s.shape F where
  obj {_ i} _ := D.obj (x := s.app i) trivial
  arr f _ _ := D.arr f trivial trivial
  base _ _ _ := D.base ..
  comp _ _ _ _ _ := D.comp ..

def pull (s : Mark X) {D N : Diag X F} (f : D.Nat N) : (s.res D).Nat (s.res N) where
  app _ := f.app trivial
  base _ := f.base trivial
  nat _ _ _ := f.nat _ trivial trivial

variable {s : Mark X}
  {A B C : CommAlgCat.{0} k}
  {i : s.obj A} {j : s.obj B}

/-- Marked cospan -/
structure Edge (i : s.obj A) (j : s.obj B) where
  S : CommAlgCat.{0} k
  w : s.obj S
  l : X.hom (s.app i) (s.app w)
  r : X.hom (s.app j) (s.app w)

abbrev Selector (s : Mark X) :=
  ∀ {A B} {i : s.obj A} {j : s.obj B}, Edge i j → Prop

def cover (s : Mark X) (q : s.Selector) : Cover X where
  I := Σ A, s.obj A
  R i := i.1
  x i := s.app i.2
  E i j := {e : Edge i.2 j.2 // q e}
  S e := e.val.S
  w e := s.app e.val.w
  l e := e.val.l
  r e := e.val.r

/-- Conditions for a full restriction to capture data on X. -/
structure Dense (s : Mark X) (q : s.Selector) : Prop where
  /-- Marked points can still be moved along flat maps. -/
  flat {A B : _} (i : s.obj A) (φ : A ⟶ B) (h : FF φ) :
    ∃ j : s.obj B, ∃ a : X.hom (s.app i) (s.app j), ⌊a⌋ₐ = φ
  seed {A : _} (x : X.obj A) :
    FLocal A fun {B} φ =>
      ∃ (z : X.obj B) (f : X.hom x z), ⌊f⌋ₐ = φ ∧
        ∃ (C : _) (i : s.obj C), Nonempty (X.hom (s.app i) z)
  span {A B C : _} {i : s.obj A} {j : s.obj B} {z : X.obj C}
      (a : X.hom (s.app i) z) (b : X.hom (s.app j) z) :
    FLocal C fun {D} φ => ∀ {y : X.obj D} (f : X.hom z y), ⌊f⌋ₐ = φ →
      ∃ (e : Edge i j), q e ∧ ∃ d,
        e.l ≫ₐ d = a ≫ₐ f ∧ e.r ≫ₐ d = b ≫ₐ f
  triangle {A B C D : _} {i : s.obj A} {j : s.obj B} {m : s.obj C}
    (e : Edge i j) (d : Edge j m) (t : Edge i m) (he : q e) (hd : q d) (ht : q t)
    {y : X.obj D} (a : X.hom (s.app e.w) y) (b : X.hom (s.app d.w) y)
    (c : X.hom (s.app t.w) y)
    (h₁ : e.l ≫ₐ a = t.l ≫ₐ c) (h₂ : e.r ≫ₐ a = d.l ≫ₐ b) (h₃ : d.r ≫ₐ b = t.r ≫ₐ c) :
    FLocal D fun {E} φ => ∃ (L : _) (i : s.obj L) (ψ : L ⟶ E)
      (u : X.hom (s.app e.w) (s.app i)) (v : X.hom (s.app d.w) (s.app i))
      (w : X.hom (s.app t.w) (s.app i)),
      ⌊u⌋ₐ ≫ ψ = ⌊a⌋ₐ ≫ φ ∧ ⌊v⌋ₐ ≫ ψ = ⌊b⌋ₐ ≫ φ ∧ ⌊w⌋ₐ ≫ ψ = ⌊c⌋ₐ ≫ φ ∧
      e.l ≫ₐ u = t.l ≫ₐ w ∧ e.r ≫ₐ u = d.l ≫ₐ v ∧ d.r ≫ₐ v = t.r ≫ₐ w

variable {q : s.Selector}

lemma Dense.valid (h : s.Dense q) : (s.cover q).Valid where
  seed _ x := (h.seed x).mono (by
    rintro _ _ ⟨z,f,h,C,i,p⟩
    exact ⟨z,f,h,⟨C,i⟩,p⟩)
  cover {i j _ _} a b := (h.span (i := i.2) (j := j.2) a b).mono (by
    intro _ _ h _ f hf
    obtain ⟨e,he,d,l,r⟩ := h f hf
    exact ⟨⟨e,he⟩,d,l,r⟩)

/-- Act on a token without marking in arrow type. -/
abbrev val (M : Diag s.shape F) (i : s.obj A) : F.obj A :=
  M.obj (x := i) trivial

def act (M : Diag s.shape F) (a : X.hom (s.app i) (s.app j)) :
    F.hom (val M i) (val M j) :=
  M.arr (x := i) (y := j) a trivial trivial

lemma act_base (M : Diag s.shape F) (a : X.hom (s.app i) (s.app j)) :
    ⌊act M a⌋ₐ = ⌊a⌋ₐ :=
  M.base (x := i) (y := j) a trivial trivial

lemma act_comp (M : Diag s.shape F) {m : s.obj C}
    (a : X.hom (s.app i) (s.app j)) (b : X.hom (s.app j) (s.app m)) :
    act M (a ≫ₐ b) = act M a ≫ₐ act M b :=
  M.comp (x := i) (y := j) (z := m) a b trivial trivial trivial

private def read (M : Diag s.shape F) (q : s.Selector) :
    (s.cover q).Data F where
  x i := val M i.2
  w e := val M e.val.w
  l e := act M e.val.l
  r e := act M e.val.r
  left e := act_base M e.val.l
  right e := act_base M e.val.r

variable {M N : Diag s.shape F} {P : Pool F}

private lemma ready [Moves F] (h : s.Dense q)
    (g : M.Good P) (c : M.Strong) : (read M q).Valid P where
  good i := g (x := i.2) _
  left e := c (x := _) (y := e.val.w) e.val.l trivial trivial
  right e := c (x := _) (y := e.val.w) e.val.r trivial trivial
  fill e d t _ _ a b f h₁ h₂ h₃ := by
    refine (h.triangle e.val d.val t.val e.property d.property t.property
      a b f h₁ h₂ h₃).mono ?_
    rintro E φ ⟨L,i,ψ,u,v,w,bu,bv,bw,n₁,n₂,n₃⟩
    obtain ⟨_,x,rfl,cx⟩ := move (val M i) ψ
    refine ⟨_, act M u ≫ₐ x, act M v ≫ₐ x, act M w ≫ₐ x, ?_,?_,?_,?_,?_,?_,?_⟩
    · erw [base_comp, act_base]; exact bu
    · erw [base_comp, act_base]; exact bv
    · erw [base_comp, act_base]; exact bw
    · exact (c (x := e.val.w) (y := i) u trivial trivial).comp cx
    · change act M e.val.l ≫ₐ (act M u ≫ₐ x) = act M t.val.l ≫ₐ (act M w ≫ₐ x)
      rw [← assoc, ← assoc, ← act_comp, ← act_comp, n₁]
    · change act M e.val.r ≫ₐ (act M u ≫ₐ x) = act M d.val.l ≫ₐ (act M v ≫ₐ x)
      rw [← assoc, ← assoc, ← act_comp, ← act_comp, n₂]
    · change act M d.val.r ≫ₐ (act M v ≫ₐ x) = act M t.val.r ≫ₐ (act M w ≫ₐ x)
      rw [← assoc, ← assoc, ← act_comp, ← act_comp, n₃]

private lemma natural (h : s.Dense q)
    (g : M.Good P) (c : M.Strong) (w : N.AlongFlat)
    (t : (read M q).Hom (read N q)) (a : X.hom (s.app i) (s.app j)) :
    act M a ≫ₐ t.v ⟨_,j⟩ = t.v ⟨_,i⟩ ≫ₐ act N a := by
  refine P.detect (g (x := i) trivial) ?_
    ((h.span (j := j) a (X.id _)).mono ?_)
  · erw [base_comp,base_comp,act_base,act_base,t.base,t.base,
      Category.id_comp, Category.comp_id]; rfl
  intro C φ p f
  obtain ⟨k,b,rfl⟩ := h.flat j φ f
  obtain ⟨e,he,d,l,r⟩ := p b rfl
  rw [id_comp] at r
  let E : (s.cover q).E ⟨_,i⟩ ⟨_,j⟩ := ⟨e,he⟩
  refine ⟨_,act N b,act_base ..,w (x := j) (y := k) b trivial trivial f,?_⟩
  have cb : Cart (act M b) := c (x := j) (y := k) b trivial trivial
  obtain ⟨v,hv,tv⟩ := cb.lift (𝟙 _) (t.v ⟨_,j⟩ ≫ₐ act N b) (by
    erw [base_comp,act_base,act_base,t.base,Category.id_comp,Category.comp_id]; rfl)
  have cr : Cart (act M e.r) := c (x := j) (y := e.w) e.r trivial trivial
  have tl : act M e.l ≫ₐ t.e E = t.v ⟨_,i⟩ ≫ₐ act N e.l := t.left E
  have tr : act M e.r ≫ₐ t.e E = t.v ⟨_,j⟩ ≫ₐ act N e.r := t.right E
  have td : act M d ≫ₐ v = t.e E ≫ₐ act N d := by
    apply cr.ext
    · erw [base_comp,base_comp,hv,t.base_edge,act_base,act_base,Category.id_comp,Category.comp_id]; rfl
    erw [← assoc, ← assoc,tr,F.assoc (t.v _),← act_comp,← act_comp,r,tv]
    rfl
  erw [assoc,assoc,← tv,← assoc, ← act_comp, ← act_comp, ← l,act_comp,assoc,
    td, ← assoc, tl, assoc, ← act_comp]
  rfl

lemma Dense.extend [Free X] [Moves F]
    (h : s.Dense q) (g : M.Good P) (c : M.Strong) :
    ∃ D : Diag X F, D.Good P ∧ D.Strong ∧ ∃ f : (s.res D).Nat M, f.Iso := by
  obtain ⟨D,g',c',t,ct⟩ := descend h.valid (ready h g c)
  have w : (s.res D).AlongFlat := fun _ _ _ _ a _ _ _ => c' a _ _
  let f : M.Nat (s.res D) := {
    app := fun {_ i} _ => t.v ⟨_,i⟩
    base := fun _ => t.base _
    nat := fun a _ _ => natural h g c w t a
    }
  have hf : f.Iso := fun _ _ _ => ct _
  obtain ⟨k,hk,-⟩ := hf.symm
  exact ⟨D,g',c',k,hk⟩

lemma Dense.bijective [Free X] (h : s.Dense q) {U V : Diag X F}
    (g : U.Good P) (c : U.Strong) (w : V.AlongFlat) :
    Function.Bijective (s.pull (D := U) (N := V)) := by
  constructor
  · intro f f' e
    exact hom_ext h.valid g c w fun i =>
      congrArg (fun k => k.app (x := i.2) trivial) e
  intro f
  let t : ((s.cover q).data U).Hom ((s.cover q).data V) := {
    v := fun i => f.app (x := i.2) trivial
    e := fun e => f.app (x := e.val.w) trivial
    base := fun _ => f.base _
    base_edge := fun _ => f.base _
    left := fun {i _} e => f.nat (x := i.2) (y := e.val.w) e.val.l trivial trivial
    right := fun {_ j} e => f.nat (x := j.2) (y := e.val.w) e.val.r trivial trivial
    }
  obtain ⟨f',e⟩ := liftHom h.valid g c w t
  exact ⟨f', Diagram.Nat.ext fun {A i} _ => e ⟨_,i⟩⟩

lemma Dense.strong (h : s.Dense q)
    (legs : ∀ {A B} {i : s.obj A} {j : s.obj B} (e : Edge i j), q e →
      FF ⌊e.l⌋ₐ ∧ FF ⌊e.r⌋ₐ)
    (g : M.Good P) (w : M.AlongFlat) : M.Strong := by
  intro A B i j a _ _
  change Cart (act M (i := i) (j := j) a)
  change X.hom (s.app i) (s.app j) at a
  refine P.clear (g trivial) (g trivial) ((h.span (j := j) a (X.id _)).mono ?_)
  intro C φ p f
  obtain ⟨k,b,rfl⟩ := h.flat j φ f
  obtain ⟨e,he,d,l,r⟩ := p b rfl
  rw [id_comp] at r
  have cb : Cart (act M b) := w (x := j) (y := k) b trivial trivial f
  have cl : Cart (act M e.l) := w (x := i) (y := e.w) e.l trivial trivial (legs e he).1
  have cr : Cart (act M e.r) := w (x := j) (y := e.w) e.r trivial trivial (legs e he).2
  refine ⟨_,_,act_base M b,cb,?_⟩
  erw [← act_comp, ← l, act_comp]
  exact cl.comp (cr.of_comp (by erw [← act_comp, r]; exact cb))

/-- If marks have scalar moves and are reachable locally, they are dense
using every edge on marks. -/
lemma dense_reachable [Free X]
    (hm : ∀ {A B} (i : s.obj A) (φ : A ⟶ B),
      ∃ j : s.obj B, ∃ f : X.hom (s.app i) (s.app j), ⌊f⌋ₐ = φ)
    (hr : ∀ {A} (x : X.obj A), FLocal A fun {B} φ =>
      ∃ j : s.obj B, ∃ f : X.hom x (s.app j), ⌊f⌋ₐ = φ) :
    s.Dense (fun _ => True) where
  flat i φ _ := hm i φ
  seed x := (hr x).mono (by
    rintro _ _ ⟨j,f,e⟩
    exact ⟨_,f,e,_,j,⟨X.id _⟩⟩)
  span {_ _ _ _ _ z} a b := (hr z).mono (by
    rintro D _ ⟨k,t,rfl⟩ y f hf
    obtain ⟨d,_,rfl⟩ := (all_cart t).lift (𝟙 _) f (by simp [hf])
    exact ⟨⟨_,k,a ≫ₐ t,b ≫ₐ t⟩,trivial,d,assoc ..,assoc ..⟩)
  triangle e d t _ _ _ y a b c h₁ h₂ h₃ := (hr y).mono (by
    rintro _ _ ⟨j,f,rfl⟩
    refine ⟨_,j,𝟙 _,a ≫ₐ f,b ≫ₐ f,c ≫ₐ f,by simp,by simp,by simp,?_,?_,?_⟩
    all_goals rw [← assoc, ← assoc]
    · rw [h₁]
    · rw [h₂]
    · rw [h₃])

end Mark
end Fluid
end OAI.NumberTheory.Langlands.AG
