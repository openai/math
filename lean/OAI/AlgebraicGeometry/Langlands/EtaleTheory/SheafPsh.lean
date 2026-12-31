module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic

/-! # Big presheaves of abelian groups

For strict functoriality we always let the domain of a presheaf on X
include *all* spaces over X. Thus restrict to any U→X on the nose.
For the small site, use only the values on charts; and for sheaves,
we will be able to extend canonically as a cartesian sheaf. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open CategoryTheory

abbrev Spc := AG.Space ℤ

-- Group the proof fields to make definitional equality cheaper.
structure PshLaws {X : Spc} (val : ∀ {U}, (U ⟶ X) → Ab)
    (r : ∀ {U V} (u : U ⟶ X) (f : V ⟶ U), val u →+ val (f ≫ u)) : Prop where
  r_id {U} (u : U ⟶ X) (x : val u) : r u (𝟙 U) x = x
  r_r {U V W} (u : U ⟶ X) (f : V ⟶ U) (g : W ⟶ V) (x : val u) :
    r _ g (r u f x) = r u (g ≫ f) x

structure Psh (X : Spc) where
  val {U : Spc} : (U ⟶ X) → Ab
  r {U V} (u : U ⟶ X) (f : V ⟶ U) : val u →+ val (f ≫ u)
  laws : PshLaws (@val) (@r)

lemma Psh.r_id {X} (A : Psh X) {U} (u : U ⟶ X) (x : A.val u) : A.r u (𝟙 U) x = x :=
  A.laws.r_id ..

lemma Psh.r_r {X} (A : Psh X)
    {U V W} (u : U ⟶ X) (f : V ⟶ U) (g : W ⟶ V) (x : A.val u) :
    A.r _ g (A.r u f x) = A.r u (g ≫ f) x :=
  A.laws.r_r ..

variable {X U V W : Spc}

def Ab.cast {A B : Ab} (e : A = B) : A →+ B :=
  e ▸ AddMonoidHom.id _

namespace Psh

variable (A B C : Psh X)
variable {u : U ⟶ X} {v : V ⟶ X} {w : W ⟶ X}

abbrev Ob := A.val (𝟙 X)

abbrev ρ (f : U ⟶ X) : A.Ob →+ A.val f := A.r _ f

@[instance_reducible]
def pull (u : U ⟶ X) : Psh U where
  val v := A.val (v ≫ u)
  r v := A.r (v ≫ u)
  laws.r_id _ := A.r_id _
  laws.r_r _ := A.r_r _

/-- Restriction with a commutative triangle. -/
def res (f : V ⟶ U) (e : f ≫ u = v) : A.val u →+ A.val v :=
  (Ab.cast (congrArg A.val e)).comp (A.r u f)

lemma res_rfl (f : V ⟶ U) : A.res f (u := u) rfl = A.r u f := rfl

lemma res_congr {f g : V ⟶ U} (h : f = g) {e : f ≫ u = v} {d : g ≫ u = v} :
    A.res f e = A.res g d := by cases h; rfl

lemma res_id (x : A.val u) : A.res (𝟙 U) rfl x = x := A.r_id u x

lemma res_res (f : V ⟶ U) (g : W ⟶ V)
    (e : f ≫ u = v) (d : g ≫ v = w) (x) :
    A.res g d (A.res f e x) = A.res (g ≫ f) (by rw [Category.assoc, e, d]) x := by
  subst v w
  exact A.r_r ..

lemma res_ρ (f : V ⟶ U) (e : f ≫ u = v) (x) :
    A.res f e (A.ρ u x) = A.ρ v x := by subst v; exact A.r_r (𝟙 X) u f x

lemma r_ρ (u : U ⟶ X) (f : V ⟶ U) (x) :
    A.r u f (A.ρ u x) = A.ρ (f ≫ u) x := A.r_r (𝟙 X) u f x

lemma ρ_id (x) : A.ρ (𝟙 X) x = x := A.r_id ..

@[ext]
structure Hom where
  app {U : Spc} (u : U ⟶ X) : A.val u →+ B.val u
  natural {U V : Spc} (u : U ⟶ X) (f : V ⟶ U) (x) :
    B.r u f (app u x) = app _ (A.r u f x)

@[simps]
def id : A.Hom A where
  app _ := AddMonoidHom.id _
  natural _ _ _ := rfl

namespace Hom

variable {A B C}

abbrev atX (f : A.Hom B) : A.Ob →+ B.Ob := f.app _

lemma res (f : A.Hom B) (g : V ⟶ U) (e : g ≫ u = v) (x) :
    B.res g e (f.app u x) = f.app v (A.res g e x) := by
  subst v
  exact f.natural ..

@[simps]
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  app u := (g.app u).comp (f.app u)
  natural _ _ _ := by simp [natural]

@[simps]
def pull (f : A.Hom B) (u : U ⟶ X) : (A.pull u).Hom (B.pull u) where
  app v := f.app (v ≫ u)
  natural v := f.natural (v ≫ u)

instance : Zero (A.Hom B) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (A.Hom B) := ⟨fun f g => ⟨fun u => f.app u + g.app u, by simp [natural]⟩⟩
instance : Neg (A.Hom B) := ⟨fun f => ⟨fun u => -f.app u, by simp [natural]⟩⟩
instance : Sub (A.Hom B) := ⟨fun f g => ⟨fun u => f.app u - g.app u, by simp [natural]⟩⟩
instance : SMul ℕ (A.Hom B) := ⟨fun n f => ⟨fun u => n • f.app u, by simp [natural, map_nsmul]⟩⟩
instance : SMul ℤ (A.Hom B) := ⟨fun n f => ⟨fun u => n • f.app u, by simp [natural, map_zsmul]⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup (@app _ A B) (fun _ _ => Hom.ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app u = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app u = f.app u + g.app u := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app u = -f.app u := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app u = f.app u - g.app u := rfl
@[simp] lemma zsmul_app (n : ℤ) (f : A.Hom B) : (n • f).app u = n • f.app u := rfl

end Hom

@[ext]
structure Pair where
  app {U : Spc} (u : U ⟶ X) : A.val u →+ B.val u →+ C.val u
  natural {U V : Spc} (u : U ⟶ X) (f : V ⟶ U) (x y) :
    C.r u f (app u x y) = app _ (A.r u f x) (B.r u f y)

namespace Pair

variable {A B C}

abbrev atX (p : Pair A B C) : A.Ob →+ B.Ob →+ C.Ob := p.app _

lemma res (p : Pair A B C) (g : V ⟶ U) (e : g ≫ u = v) (x y) :
    C.res g e (p.app u x y) = p.app v (A.res g e x) (B.res g e y) := by
  subst v
  exact p.natural ..

@[simps]
def pull (p : Pair A B C) (u : U ⟶ X) : Pair (A.pull u) (B.pull u) (C.pull u) where
  app v := p.app (v ≫ u)
  natural v := p.natural (v ≫ u)

instance : Zero (Pair A B C) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (Pair A B C) := ⟨fun f g => ⟨fun u => f.app u + g.app u, by simp [natural]⟩⟩
instance : Neg (Pair A B C) := ⟨fun f => ⟨fun u => -f.app u, by simp [natural]⟩⟩
instance : Sub (Pair A B C) := ⟨fun f g => ⟨fun u => f.app u - g.app u, by simp [natural]⟩⟩
instance : SMul ℕ (Pair A B C) := ⟨fun n f => ⟨fun u => n • f.app u, by simp [natural, map_nsmul]⟩⟩
instance : SMul ℤ (Pair A B C) := ⟨fun n f => ⟨fun u => n • f.app u, by simp [natural, map_zsmul]⟩⟩

instance : AddCommGroup (Pair A B C) :=
  Function.Injective.addCommGroup (@app _ A B C) (fun _ _ => Pair.ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app : (0 : Pair A B C).app u = 0 := rfl
@[simp] lemma add_app (f g : Pair A B C) : (f+g).app u = f.app u + g.app u := rfl
@[simp] lemma neg_app (f : Pair A B C) : (-f).app u = -f.app u := rfl
@[simp] lemma sub_app (f g : Pair A B C) : (f-g).app u = f.app u - g.app u := rfl
@[simp] lemma zsmul_app (n : ℤ) (f : Pair A B C) : (n • f).app u = n • f.app u := rfl

variable {A' B' C' : Psh X}

@[simps!]
def pre (p : Pair A' B' C) (f : A.Hom A') (g : B.Hom B') : Pair A B C where
  app u := bi (fun x y => p.app u (f.app u x) (g.app u y)) (by simp) (by simp)
  natural _ _ _ _ := by simp [natural, Hom.natural]

@[simps!]
def post (p : Pair A B C) (h : C.Hom C') : Pair A B C' where
  app u := bi (fun x y => h.app u (p.app u x y)) (by simp) (by simp)
  natural _ _ _ _ := by simp [natural, Hom.natural]

@[simps!]
def act (p : Pair A B C) (x : A.Ob) : B.Hom C where
  app u := p.app u (A.ρ u x)
  natural _ _ _ := by rw [natural, r_ρ]

@[simps!]
def flip (p : Pair A B C) : Pair B A C where
  app u := (p.app u).flip
  natural _ _ _ _ := p.natural ..

end Pair

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
