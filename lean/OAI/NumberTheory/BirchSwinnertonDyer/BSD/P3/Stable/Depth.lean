module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Join
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Depth marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

section
variable {I : Type*} [Category* I] {X : I ⥤ C}

structure Mark (X : I ⥤ C) where
  spot (i : I) : Subobject (X.obj i)
  maps ⦃i j : I⦄ (f : i ⟶ j) : MapsTo (X.map f) (spot i) (spot j)

namespace Mark
variable (m : Mark X)

def diagram : I ⥤ C where
  obj i := m.spot i
  map f := (m.maps f).restrict
  map_id i := by
    rw [← cancel_mono (m.spot i).arrow, Subobject.MapsTo.restrict_arrow]
    simp
  map_comp {i j k} f g := by
    erw [← cancel_mono (m.spot k).arrow]
    simp

def arrow : m.diagram ⟶ X where
  app i := (m.spot i).arrow
  naturality _ _ f := (m.maps f).restrict_arrow

instance : Mono m.arrow :=
  have _h (i) : Mono (m.arrow.app i) := inferInstanceAs (Mono (m.spot i).arrow)
  NatTrans.mono_of_mono_app m.arrow

def inc (n : Mark X) (h : ∀ i, m.spot i ≤ n.spot i) : m.diagram ⟶ n.diagram where
  app i := Subobject.ofLE _ _ (h i)
  naturality i j f := by
    erw [← cancel_mono (n.spot j).arrow]
    simp [diagram]

@[reassoc]
lemma inc_arrow (n : Mark X) (h : ∀ i, m.spot i ≤ n.spot i) :
    m.inc n h ≫ n.arrow = m.arrow := by
  ext i
  exact Subobject.ofLE_arrow (h i)

end Mark

end

/-- Laurent slot filtered by depth, with a permanent part at depth ∞. -/
structure Depth (p : Aster ι G → Prop) (C : Type*) [Category* C] [Abelian C] where
  L : Subtype p ⥤ C
  J (a : Subtype p) : WithTop ℝ → Subobject (L.obj a)
  anti (a) : Antitone (J a)
  roof ⦃a b⦄ (f : a ⟶ b) : MapsTo (L.map f) (J a ⊤) (J b ⊤)
  same ⦃a b⦄ (f : a ⟶ b) (t) : a.val.root = b.val.root →
    MapsTo (L.map f) (J a t) (J b t)

namespace Depth
variable (T : Depth p C)

def rootMark (i : ι) (t : WithTop ℝ) : Mark (atRoot T.L i) where
  spot a := T.J ⟨_, a.property.1⟩ t
  maps {a b} f := T.same (homOfLE f.le) t (a.property.2.trans b.property.2.symm)

structure Level (A : Sample p) where
  d : FaceIx A.block → WithTop ℝ
  maps ⦃i j⦄ (f : i ⟶ j) : MapsTo (T.L.map (A.stars.map f))
    (T.J (A.stars.obj i) (d i)) (T.J (A.stars.obj j) (d j))

namespace Level

instance : Preorder (T.Level A) := .lift d
instance : OrderTop (T.Level A) where
  top := ⟨fun _ => ⊤, fun _ _ f => T.roof (A.stars.map f)⟩
  le_top _ _ := le_top

variable {T} (a : T.Level A)

def Real : Prop := ∀ s, a.d s < ⊤
def Deep (r : ℝ) : Prop := ∀ s, r ≤ a.d s

def mark : Mark (A.stars ⋙ T.L) :=
  ⟨fun s => T.J _ (a.d s), fun _ _ f => a.maps f⟩

variable [LinearOrder ι]

def jet : CochainComplex C ℤ :=
  ((simplex A.block).offset (-1)).cochain a.mark.diagram

def arrow : a.jet ⟶ (A.cochain (-1)).obj T.L :=
  ((simplex A.block).offset (-1)).cochainMap a.mark.arrow

variable {a} {b : T.Level A}

def res (h : a ≤ b) : b.jet ⟶ a.jet :=
  ((simplex A.block).offset (-1)).cochainMap <|
    b.mark.inc a.mark fun s => T.anti _ (h s)

@[reassoc]
lemma res_arrow (h : a ≤ b) : res h ≫ a.arrow = b.arrow := by
  have := ((simplex A.block).offset (-1)).cochainFunctor.map_comp
    (b.mark.inc a.mark fun s => T.anti _ (h s)) a.mark.arrow
  rw [Mark.inc_arrow] at this
  exact this.symm

instance : Mono a.arrow :=
  inferInstanceAs (Mono (((simplex A.block).offset (-1)).cochainFunctor.map a.mark.arrow))

end Level

/-- Impose one depth at all pieces of a string. -/
def net {t : Thread p} (r : Reading T.L t) (d : WithTop ℝ) : Subobject r.obj :=
  Finset.univ.inf fun i => (T.J (t.piece i) d).pull (r.π i)

variable [LinearOrder ι]

def weight (a : T.Level A) (b : T.Level B) (x : Mix A.block B.block) : WithTop ℝ :=
  if h : x.tgt.Nonempty then b.d ⟨x.tgt, x.tgt_sub, h⟩
  else a.d ⟨x.src, x.src_sub, by
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using x.nonempty⟩

def Guarded (a : T.Level A) (b : T.Level B) (j : Join A B) : Prop :=
  ∀ (R : j.View T.L) ⦃i k⦄ (f : i ⟶ k), MapsTo (R.diagram.map f)
    (T.net (R.read i) (T.weight a b i)) (T.net (R.read k) (T.weight a b k))

namespace Guarded

variable {T} {a : T.Level A} {b : T.Level B} {j : Join A B}
  (g : T.Guarded a b j) (R : j.View T.L)

def mark : Mark R.diagram :=
  ⟨fun i => T.net (R.read i) (T.weight a b i), g R⟩

def jet : CochainComplex C ℤ :=
  ((Mix.cell A.block B.block).offset (-1)).cochain (g.mark R).diagram

def arrow : g.jet R ⟶ R.cochain (-1) :=
  ((Mix.cell A.block B.block).offset (-1)).cochainMap (g.mark R).arrow

instance : Mono (g.arrow R) :=
  inferInstanceAs (Mono (((Mix.cell A.block B.block).offset (-1)).cochainFunctor.map
    (g.mark R).arrow))

end Guarded
end Depth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
