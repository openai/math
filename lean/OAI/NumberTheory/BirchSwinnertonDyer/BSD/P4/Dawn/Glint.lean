module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Facet

/-!
# At the positive corner squares

Physical cells for calibration:
* `Seal`: directly by sections, at a concentrated twist;
* `Glint`: the degree-one case by connecting from a seal
  on a high corner.

The API is at physical level only. We use all four corners
of a square with the bottom one at ordinary stage, and
three concentrated higher corners. A split presentation on
sections gives the coefficient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P2

variable {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{0} P] [Preadditive P]

/-- A coefficient at a concentrated twist. -/
structure Seal (X : Sh I T (Obj P)) (t : T) (x : P) where
  rep : RepAt X t x
  conc : Concentrated X t

def Seal.post {X : Sh I T (Obj P)} {t : T} {x y}
    (r : Seal X t x) (i : x ≅ y) : Seal X t y :=
  ⟨r.rep.post i, r.conc⟩

abbrev Seal.Rel {X Y : Sh I T (Obj P)} {t : T} {u} {x y}
    (r : Seal X t x) (s : Seal Y u y)
    (f : X.obj t ⟶ Y.obj u) (a : x ⟶ y) : Prop :=
  r.rep.Rel s.rep ((sections I _).map f) a


section
variable {A B C : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]

/-- A split presentation: `D = X ⊞ Y ⊞ E`. -/
def Present {X Y D E : A} (f : X ⟶ D) (g : Y ⟶ D) (q : D ⟶ E) : Prop :=
  f ≫ q = 0 ∧ g ≫ q = 0 ∧
  ∃ (r : D ⟶ X) (t : D ⟶ Y) (s : E ⟶ D),
    f ≫ r = 𝟙 _ ∧ g ≫ r = 0 ∧ f ≫ t = 0 ∧ g ≫ t = 𝟙 _ ∧
    s ≫ q = 𝟙 _ ∧ r ≫ f + t ≫ g + q ≫ s = 𝟙 _

variable {X Y D E : A} {f : X ⟶ D} {g : Y ⟶ D} {q : D ⟶ E}

lemma Present.map (h : Present f g q) (F : A ⥤ B) [F.Additive] :
    Present (F.map f) (F.map g) (F.map q) := by
  obtain ⟨fq,gq,r,t,s,fr,gr,ft,gt,sq,tot⟩ := h
  refine ⟨?_,?_, F.map r,F.map t,F.map s,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [← F.map_comp, ← F.map_add, fq,gq,fr,gr,ft,gt,sq,tot,F.map_id,F.map_zero]

lemma Present.split (h : Present f g q) : IsSplitEpi q := by
  obtain ⟨_,_,_,_,s,_,_,_,_,sq,_⟩ := h
  exact ⟨⟨s,sq⟩⟩

end


section

variable {U V : Type*} [Preorder U] [Preorder V]

/-- Square of twists at a fixed bottom. -/
structure Pane (u : U) where
  high : U
  arm : Bool → U
  low (i) : u ≤ arm i
  reach (i) : arm i ≤ high

namespace Pane

variable {u : U} {v : V} (b : Pane u)

abbrev ambient : Facet u b.high where
  A := b.arm false
  B := b.arm true
  p := homOfLE (b.low _)
  q := homOfLE (b.low _)
  r := homOfLE (b.reach _)
  s := homOfLE (b.reach _)

abbrev facet {C : Type*} [Category* C] (X : U ⥤ C) :
    Facet (X.obj u) (X.obj b.high) :=
  b.ambient.map X

/-- Projecting the pane along a function. -/
structure Projects (c : Pane v) (f : U → V) : Prop where
  bottom : f u = v
  high : f b.high = c.high
  arm (i) : f (b.arm i) = c.arm i

def forward (f : U → V) (m : Monotone f) (h : f u = v) :
    Pane v where
  high := f b.high
  arm i := f (b.arm i)
  low i := h.ge.trans (m (b.low i))
  reach i := m (b.reach i)

lemma forward_ok (f : U → V) (m) (h : f u = v) :
    b.Projects (b.forward f m h) f :=
  ⟨h,rfl,fun _ => rfl⟩

end Pane
end


/-- A corner calibration at `t`: the high twist is calibrated by
sections, with a split surjection to the coefficient intended for
degree one at the low twist `t`. -/
structure Glint (X : Sh I T (Obj P)) (t : T) (x : P) where
  pane : Pane t
  top : P
  hat : Seal X pane.high top
  pin : top ⟶ x
  split : IsSplitEpi pin

namespace Glint

variable {X : Sh I T (Obj P)} {t : T} {x : P}
  (g : Glint X t x)

attribute [instance] split

abbrev facet := g.pane.facet X

/-- Bicartesian with the two arms concentrated and jointly
presenting the kernel of pin. -/
def Lit : Prop :=
  g.facet.Tight ∧
    ∃ (a b : P)
      (A : Seal X (g.pane.arm false) a)
      (B : Seal X (g.pane.arm true) b)
      (i : a ⟶ g.top) (j : b ⟶ g.top),
      A.Rel g.hat g.facet.r i ∧ B.Rel g.hat g.facet.s j ∧ Present i j g.pin

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {Y : Sh I U (Obj P)} {u} {y} (k : Glint Y u y)

/-- A map at low comes with a compatible map on coefficients.
Checked by extending to the three high corners, then at the top only. -/
def Map (f : X.obj t ⟶ Y.obj u) (a : x ⟶ y) : Prop :=
  ∃ (w : X.obj g.pane.high ⟶ Y.obj k.pane.high) (e : g.top ⟶ k.top),
    Nonempty (g.facet.Compare k.facet f w) ∧
    g.hat.rep.Rel k.hat.rep ((sections I _).map w) e ∧
    e ≫ k.pin = g.pin ≫ a

end Glint


/-! ## Frozen stack -/

variable {J K : Type*} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {U V : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {Q R : Type*} [Category.{0} Q] [Category.{0} R] [Preadditive Q] [Preadditive R]
    {μ : BiAdd P Q R} {τ : TMap₂ T U V}
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
    (s : Stack μ.day τ X Y Z)
    {t u v} {x : P} {y : Q} {z : R}

namespace Seal

variable (a : Seal X t x) (b : Seal Y u y)

def via : Seal Z (τ t u) (μ.obj x y) where
  rep := a.rep.viaStack s b.rep
  conc := s.conc a.conc b.conc

lemma via_iso :
    s.repIsoTo rfl a.rep b.rep (via s a b).rep = Iso.refl _ := by
  rw [Stack.repIsoTo_rfl]
  exact RepBy.repIso_viaStack ..

end Seal

namespace Glint

section
variable (a : Glint X t x) (b : Seal Y u y)

/-- Exterior law with the right factor frozen. Tested using
`repIsoTo` only at the top corner. -/
structure OverRight (c : Glint Z v z) (e : μ.obj x y ⟶ z) : Prop where
  projects : a.pane.Projects c.pane (τ.right u)
  square :
    (s.repIsoTo projects.high a.hat.rep b.rep c.hat.rep).hom ≫ c.pin =
      μ.map a.pin (𝟙 _) ≫ e

variable (w : τ t u = v)


abbrev extendRight : Glint Z v (μ.obj x y) where
  pane := a.pane.forward (τ.right u) (τ.right u).monotone w
  top := μ.obj a.top y
  hat := Seal.via s a.hat b
  pin := (μ.right y).map a.pin
  split := IsSplitEpi.mk' (a.split.exists_splitEpi.some.map _)

lemma over_right :
    OverRight s a b (extendRight s a b w) (𝟙 _) where
  projects := ⟨w,rfl,fun _ => rfl⟩
  square := by
    erw [Seal.via_iso, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

end

section
variable (a : Seal X t x) (b : Glint Y u y)

/-- Exterior law with the left factor frozen. -/
structure OverLeft (c : Glint Z v z) (e : μ.obj x y ⟶ z) : Prop where
  projects : b.pane.Projects c.pane (τ.left t)
  square :
    (s.repIsoTo projects.high a.rep b.hat.rep c.hat.rep).hom ≫ c.pin =
      μ.map (𝟙 _) b.pin ≫ e

variable (w : τ t u = v)

abbrev extendLeft : Glint Z v (μ.obj x y) where
  pane := b.pane.forward (τ.left t) (τ.left t).monotone w
  top := μ.obj x b.top
  hat := Seal.via s a b.hat
  pin := (μ.left x).map b.pin
  split := IsSplitEpi.mk' (b.split.exists_splitEpi.some.map _)

lemma over_left :
    OverLeft s a b (extendLeft s a b w) (𝟙 _) where
  projects := ⟨w,rfl,fun _ => rfl⟩
  square := by
    erw [Seal.via_iso, Iso.refl_hom, Category.id_comp, Category.comp_id]

end
end Glint
end BSD.P4.Dawn


namespace BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory BSD.P2
open BSD.SharedCat

universe k

/-- The coefficients of a reader. -/
structure Viewer (P : Type*) [Category.{0} P] [Preadditive P] where
  Q : Type k
  [cat : Category.{0} Q]
  [add : Preadditive Q]
  L : P ⥤ Q
  R : P ⥤ Q
  [La : L.Additive]
  [Ra : R.Additive]

namespace Viewer
attribute [instance] cat add La Ra

variable {I : Type*} [Finite I]
    {P : Type*} [Category.{0} P] [Preadditive P]
    (v : Viewer P)

abbrev Label (x : P) := v.L.obj x ⟶ v.R.obj x

def Respects {x y} (a : v.Label x) (b : v.Label y) (f : x ⟶ y) : Prop :=
  v.L.map f ≫ b = a ≫ v.R.map f

abbrev l := Obj.change v.L
abbrev r := Obj.change v.R
abbrev Label' (x : Obj P) := v.l.obj x ⟶ v.r.obj x

abbrev ll := (Functor.whiskeringRight (Chart I) _ _).obj v.l
abbrev rr := (Functor.whiskeringRight (Chart I) _ _).obj v.r

abbrev Look (X : Chart I ⥤ Obj P) := (X ⋙ v.l) ⟶ (X ⋙ v.r)

def Follows {X Y : Chart I ⥤ Obj P} (a : v.Look X) (b : v.Look Y)
    (f : X ⟶ Y) : Prop :=
  v.ll.map f ≫ b = a ≫ v.rr.map f

def sectionsLabel {X : Chart I ⥤ Obj P} (a : v.Look X) :
    v.Label' ((sections I _).obj X) :=
  (Sh.secPush v.l X).hom ≫ (sections I _).map a ≫ (Sh.secPush v.r X).inv


variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [LinearOrder I]
  {X : Sh I T (Obj P)} {t} {x}

def Sees (p : Seal X t x) (a : v.Look (X.obj t)) (c : v.Label x) : Prop :=
  (p.rep.change v.L).Rel (p.rep.change v.R) (v.sectionsLabel a) c

/-- A label on the low complex determines this label on the
coefficient. Checked via a lift to labels on the other three corners,
a label seen at the top, and commutation with `pin`. -/
def Reads (g : Glint X t x) (a : v.Look (X.obj t)) (c : v.Label x) : Prop :=
  ∃ (b : v.Look (X.obj g.pane.high)) (k : v.Label g.top),
    Nonempty ((g.facet.map v.ll).Compare (g.facet.map v.rr) a b) ∧
    v.Sees g.hat b k ∧ v.Respects k c g.pin

end Viewer
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
