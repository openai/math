module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Room

/-!
# Identifying cohomology coefficients

A stamp identifies concentrated cohomology with a coefficient in
the desired category (`Room.P`). The underlying complex only is
needed (`Room.View`). For a decorated complex (`Room.Ch`), this
also imparts a decoration on the coefficient.

The relation of exterior product, positive factor first. It uses the
class product (`BiAdd.Cup`) and the room merge's reorder, e.g. a
positive-negative product that uses the reversed merge and its
Koszul sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P4.Maneuver

attribute [local instance] Abelian.hasFiniteBiproducts

universe u v k l r s

/-- Identifying a cohomology coefficient. -/
structure Stamp (A : Room) (x : A.P) (X : A.View) (i : ℤ) where
  iso : A.rep.obj x ≅ X.homology i
  thin : ThinH X i

namespace Stamp

variable {A B D : Room.{u,v,k,l,r,s}}
  {i j n : ℤ}
  {x x' : A.P} {X X' : A.View}

section
variable (a : Stamp A x X i)

include a in
lemma image : A.rep.essImage (X.homology i) := ⟨x,⟨a.iso⟩⟩

include a in
lemma proj : Projective (X.homology i) := A.projective a.image

def along (e : x' ≅ x) : Stamp A x' X i where
  iso := A.rep.mapIso e ≪≫ a.iso
  thin := a.thin

def move (e : X ≅ X') : Stamp A x X' i where
  iso := a.iso ≪≫ (homologyFunctor _ _ i).mapIso e
  thin j h := (a.thin j h).of_iso ((homologyFunctor _ _ j).mapIso e.symm)


@[reassoc]
lemma move_hom (e : X ≅ X') :
    (a.move e).iso.hom = a.iso.hom ≫ homologyMap e.hom i := rfl

@[ext]
lemma ext (a' : Stamp A x X i) (h : a.iso.hom = a'.iso.hom) : a = a' := by
  obtain ⟨e,_⟩ := a
  obtain ⟨e',_⟩ := a'
  have : e = e' := Iso.ext h
  cases this
  rfl

def decorate (d : Decor A.see X) : Decor A.O (A.rep.obj x) :=
  (d.homology i).along a.iso

lemma decorate_fits (d) : (a.decorate d).Fits (d.homology i) a.iso.hom :=
  (d.homology i).fits_along _

lemma decorate_fits_inv (d : Decor A.see X) : (d.homology i).Fits (a.decorate d) a.iso.inv :=
  (d.homology i).fits_along_inv _

lemma move_fits {d : Decor A.see X} {d' : Decor A.see X'} {e : X ≅ X'}
    (h : d.Fits d' e.hom) :
    (a.decorate d).Fits ((a.move e).decorate d') (𝟙 _) := by
  rw [← (a.move e).iso.hom_inv_id, move_hom]
  exact ((a.decorate_fits d).comp (h.homology i)).comp ((a.move e).decorate_fits_inv d')

/-- On the forgetful image, decoration from cohomology in C. -/
abbrev native {x : A.P} {X : A.Ch} (a : Stamp A x (A.see.obj X) i) :=
  a.decorate (.given ..)

end

variable {y : B.P} {Y Y' : B.View} {Z Z' : D.View}
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  (m : Socket T A B D)
  (a : Stamp A x X i)
  (b : Stamp B y Y j)
  (c : Stamp D (m.μ.obj x y) Z n)

/-- Identification on the product source. -/
def root : D.rep.obj (m.μ.obj x y) ≅ m.F.obj (X.homology i) (Y.homology j) :=
  (m.cmp.app x y).symm ≪≫ m.F.iso a.iso b.iso

@[reassoc]
lemma root_hom :
    (root m a b).hom = (m.cmp.app x y).inv ≫ m.F.map a.iso.hom b.iso.hom := rfl

/-- Computed cohomology pairing. -/
def join :=
  (root m a b).inv ≫ c.iso.hom

@[reassoc]
lemma join_hom :
    m.F.map a.iso.hom b.iso.hom ≫ join m a b c =
    (m.cmp.app x y).hom ≫ c.iso.hom := by
  rw [← cancel_epi (m.cmp.app x y).inv, ← assoc, ← root_hom]
  simp only [join, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- The computed pairing on the stamps is the product of classes. -/
structure Cross (p : m.outer.obj X Y ⟶ Z) : Prop where
  eq : i+j=n
  cup [CochainLower X] [CochainLower Y] :
    BiAdd.Cup ((m.reorder X Y).hom ≫ p) i j n eq (join m a b c)

section

variable [CochainLower X] [CochainLower Y]
  {p : m.outer.obj X Y ⟶ Z}

variable {m a b c} in
lemma Cross.unique {c' : Stamp D (m.μ.obj x y) Z n}
    (h : Cross m a b c p) (h' : Cross m a b c' p) : c = c' := by
  have := a.proj
  have := b.proj
  apply Stamp.ext
  rw [← cancel_epi (root m a b).inv]
  exact h.cup.unique h'.cup

lemma of_cup {h : i+j=n} {μ}
    (cup : BiAdd.Cup ((m.reorder X Y).hom ≫ p) i j n h μ)
    (agree : m.F.map a.iso.hom b.iso.hom ≫ μ = (m.cmp.app x y).hom ≫ c.iso.hom) :
    Cross m a b c p := by
  have eq : μ = join m a b c := by
    rw [← cancel_epi (root m a b).hom, root_hom, assoc, agree, assoc, join_hom]
  subst μ
  exact ⟨h, cup⟩

variable {m a b c} in
lemma Cross.has {h : i+j=n} {μ}
    (cross : Cross m a b c p) (cup : BiAdd.Cup ((m.reorder X Y).hom ≫ p) i j n h μ) :
    m.F.map a.iso.hom b.iso.hom ≫ μ = (m.cmp.app x y).hom ≫ c.iso.hom := by
  have := a.proj
  have := b.proj
  rw [cup.unique cross.cup, join_hom]

lemma of_class {x' : A.rep.obj x ⟶ X.X i} {y' : B.rep.obj y ⟶ Y.X j}
    (hx : IsClass x' a.iso.hom) (hy : IsClass y' b.iso.hom) (h : i+j=n)
    (hc : IsClass
      (m.F.map x' y' ≫ m.F.boxι X Y i j n h ≫ ((m.reorder X Y).hom ≫ p).f n)
      ((m.cmp.app x y).hom ≫ c.iso.hom)) :
    Cross m a b c p := by
  have := a.proj
  have := b.proj
  obtain ⟨μ,cup⟩ := BiAdd.Cup.exists_cup ((m.reorder X Y).hom ≫ p) h
  exact of_cup m a b c cup ((cup.rep hx hy).unique hc)

variable {m a b c}

lemma Cross.cycle {x' : A.rep.obj x ⟶ X.X i} {y' : B.rep.obj y ⟶ Y.X j}
    (cross : Cross m a b c p) (hx : IsClass x' a.iso.hom) (hy : IsClass y' b.iso.hom) :
    IsClass
      (m.F.map x' y' ≫ m.F.boxι X Y i j n cross.eq ≫ ((m.reorder X Y).hom ≫ p).f n)
      ((m.cmp.app x y).hom ≫ c.iso.hom) := by
  rw [← join_hom m a b]
  exact cross.cup.rep hx hy

lemma Cross.travel {p' : m.outer.obj X' Y' ⟶ Z'}
    (cross : Cross m a b c p)
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')
    (comm : m.outer.map f g ≫ p' = p ≫ k)
    {a' : Stamp A x X' i} {b' : Stamp B y Y' j} {c' : Stamp D (m.μ.obj x y) Z' n}
    (ha : a.iso.hom ≫ homologyMap f i = a'.iso.hom)
    (hb : b.iso.hom ≫ homologyMap g j = b'.iso.hom)
    (hc : c.iso.hom ≫ homologyMap k n = c'.iso.hom) :
    Cross m a' b' c' p' := by
  refine ⟨cross.eq, ?_⟩
  intro _ _
  have := a'.proj
  have := b'.proj
  obtain ⟨μ,cup⟩ := BiAdd.Cup.exists_cup ((m.reorder X' Y').hom ≫ p') cross.eq
  refine (of_cup m a' b' c' cup ?_).cup
  have := a.proj
  have := b.proj
  rw [← ha, ← hb, BiAdd.map_comp, assoc, cross.cup.naturality cup f g k,
    join_hom_assoc, hc]
  rw [m.naturality_assoc, comm, assoc]

lemma Cross.move {p' : m.outer.obj X' Y' ⟶ Z'}
    (cross : Cross m a b c p)
    (f : X ≅ X') (g : Y ≅ Y') (k : Z ≅ Z')
    (comm : m.outer.map f.hom g.hom ≫ p' = p ≫ k.hom) :
    Cross m (a.move f) (b.move g) (c.move k) p' :=
  cross.travel f.hom g.hom k.hom comm rfl rfl rfl

end

lemma exists_cross (p : m.outer.obj X Y ⟶ Z) [QuasiIso p]
    (hx : A.Mild X) (hy : B.Mild Y) (h : i+j=n) :
    ∃ c : Stamp D (m.μ.obj x y) Z n, Cross m a b c p := by
  have := A.lower hx
  have := B.lower hy
  have := a.proj
  have := b.proj
  obtain ⟨μ,cup⟩ := BiAdd.Cup.exists_cup ((m.reorder X Y).hom ≫ p) h
  have k := m.F.kunneth a.thin b.thin
    (.inl ⟨m.exactLeft (A.soft_rep a.image),m.flat₂ hy⟩)
    ((m.reorder X Y).hom ≫ p) h
  have := k.2 μ cup
  refine ⟨⟨root m a b ≪≫ asIso μ,k.1⟩, of_cup m a b _ cup ?_⟩
  change _ = _ ≫ (root m a b).hom ≫ μ
  rw [root_hom_assoc, Iso.hom_inv_id_assoc]

end Stamp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn
