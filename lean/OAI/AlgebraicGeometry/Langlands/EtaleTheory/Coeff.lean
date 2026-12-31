module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafPsh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.One

/-! # Coefficients (presheaves of cochain complexes) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

-- Group the proof fields to make definitional equality cheaper.
structure CoeffLaws {X : Spc} (val : ∀ {U}, (U ⟶ X) → Cx)
    (r : ∀ {U V} (u : U ⟶ X) (f : V ⟶ U), (val u).Hom (val (f ≫ u))) : Prop where
  r_id {U} (u : U ⟶ X) (i) (x) : (r u (𝟙 U)).f i x = x
  r_r {U V W} (u : U ⟶ X) (f : V ⟶ U) (g : W ⟶ V) (i) (x) :
    (r _ g).f i ((r u f).f i x) = (r u (g ≫ f)).f i x

structure Coeff (X : Spc) where
  val {U : Spc} : (U ⟶ X) → Cx
  r {U V} (u : U ⟶ X) (f : V ⟶ U) : (val u).Hom (val (f ≫ u))
  laws : CoeffLaws (@val) (@r)

lemma Coeff.r_id {X} (A : Coeff X) {U} (u : U ⟶ X) (i) (x) : (A.r u (𝟙 U)).f i x = x :=
  A.laws.r_id ..

lemma Coeff.r_r {X} (A : Coeff X)
    {U V W} (u : U ⟶ X) (f : V ⟶ U) (g : W ⟶ V) (i) (x) :
    (A.r _ g).f i ((A.r u f).f i x) = (A.r u (g ≫ f)).f i x :=
  A.laws.r_r ..

variable {X U V W : Spc}

namespace Coeff

variable (A B C : Coeff X)
variable {u : U ⟶ X} {v : V ⟶ X} {w : W ⟶ X}

abbrev Ob := A.val (𝟙 X)
abbrev ρ (f : U ⟶ X) : A.Ob.Hom (A.val f) := A.r _ f

@[instance_reducible]
def pull (u : U ⟶ X) : Coeff U where
  val v := A.val (v ≫ u)
  r v := A.r (v ≫ u)
  laws.r_id _ := A.r_id _
  laws.r_r _ := A.r_r _

@[instance_reducible]
def term (i : ℕ) : Psh X where
  val u := (A.val u).X i
  r u f := (A.r u f).f i
  laws.r_id u := A.r_id u i
  laws.r_r u f g := A.r_r u f g i

def d (i : ℕ) : (A.term i).Hom (A.term (i+1)) where
  app u := (A.val u).d i
  natural u f x := ((A.r u f).comm i x).symm

lemma d_d (i) : (A.d (i+1)).comp (A.d i) = 0 := by
  ext U u x
  exact (A.val u).d_d ..

def res (f : V ⟶ U) (e : f ≫ u = v) : (A.val u).Hom (A.val v) where
  f i := (A.term i).res f e
  comm i x := by subst v; exact (A.r u f).comm i x

lemma res_rfl (f : V ⟶ U) : A.res f (u := u) rfl = A.r u f := rfl

lemma res_congr {f g : V ⟶ U} (h : f = g) {e : f ≫ u = v} {d : g ≫ u = v} :
    A.res f e = A.res g d := by cases h; rfl

lemma res_id (i) (x : (A.val u).X i) : (A.res (𝟙 U) rfl).f i x = x := A.r_id u i x

lemma res_res (f : V ⟶ U) (g : W ⟶ V)
    (e : f ≫ u = v) (d : g ≫ v = w) (i) (x) :
    (A.res g d).f i ((A.res f e).f i x) =
    (A.res (g ≫ f) (by rw [Category.assoc, e, d])).f i x :=
  (A.term i).res_res f g e d x

lemma res_ρ (f : V ⟶ U) (e : f ≫ u = v) (i) (x) :
    (A.res f e).f i ((A.ρ u).f i x) = (A.ρ v).f i x :=
  (A.term i).res_ρ f e x

lemma r_ρ (u : U ⟶ X) (f : V ⟶ U) (i) (x) :
    (A.r u f).f i ((A.ρ u).f i x) = (A.ρ (f ≫ u)).f i x :=
  A.r_r (𝟙 X) u f i x

lemma ρ_id (i) (x) : (A.ρ (𝟙 X)).f i x = x := A.r_id ..

@[ext]
structure Hom where
  app {U : Spc} (u : U ⟶ X) : (A.val u).Hom (B.val u)
  natural {U V : Spc} (u : U ⟶ X) (g : V ⟶ U) (i) (x) :
    (B.r u g).f i ((app u).f i x) = (app _).f i ((A.r u g).f i x)

@[simps]
def id : A.Hom A where
  app _ := Cx.id _
  natural _ _ _ _ := rfl

namespace Hom

variable {A B C}

abbrev atX (f : A.Hom B) : A.Ob.Hom B.Ob := f.app _

@[simps]
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  app u := (g.app u).comp (f.app u)
  natural _ _ _ _ := by simp [natural]

@[simps]
def pull (f : A.Hom B) (u : U ⟶ X) : (A.pull u).Hom (B.pull u) where
  app v := f.app (v ≫ u)
  natural v := f.natural (v ≫ u)

def term (f : A.Hom B) (i : ℕ) : (A.term i).Hom (B.term i) where
  app u := (f.app u).f i
  natural u g := f.natural u g i

lemma comm (f : A.Hom B) (i) :
    (B.d i).comp (f.term i) = (f.term _).comp (A.d i) := by
  ext U u x
  exact (f.app u).comm ..

lemma res (f : A.Hom B) (g : V ⟶ U) (e : g ≫ u = v) (i) (x) :
    (B.res g e).f i ((f.app u).f i x) = (f.app v).f i ((A.res g e).f i x) := by
  subst v; exact f.natural ..

instance : Zero (A.Hom B) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (A.Hom B) := ⟨fun f g => ⟨fun u => f.app u + g.app u, by simp [natural]⟩⟩
instance : Neg (A.Hom B) := ⟨fun f => ⟨fun u => -f.app u, by simp [natural]⟩⟩

lemma inj : Function.Injective (fun f : A.Hom B => @Hom.app _ _ _ f) :=
  fun _ _ => Hom.ext

instance : AddCommGroup (A.Hom B) where
  add_assoc f g h := inj (add_assoc (@f.app) (@g.app) (@h.app))
  zero_add f := inj (zero_add (@f.app))
  add_zero f := inj (add_zero (@f.app))
  add_comm f g := inj (add_comm (@f.app) (@g.app))
  neg_add_cancel f := inj (neg_add_cancel (@f.app))
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma zero_app : (0 : A.Hom B).app u = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app u = f.app u + g.app u := rfl

end Hom

@[ext]
structure Pair where
  app {U : Spc} (u : U ⟶ X) : (A.val u).Pair (B.val u) (C.val u)
  natural {U V : Spc} (u : U ⟶ X) (f : V ⟶ U) :
    (app u).Comm (app _) (A.r u f) (B.r u f) (C.r u f)

namespace Pair
variable {A B C} (p : Pair A B C)

abbrev atX : A.Ob.Pair B.Ob C.Ob := p.app _

lemma res (g : V ⟶ U) (e : g ≫ u = v) :
    (p.app u).Comm (p.app v) (A.res g e) (B.res g e) (C.res g e) := by
  subst v; exact p.natural ..

@[simps]
def pull (u : U ⟶ X) : Pair (A.pull u) (B.pull u) (C.pull u) where
  app v := p.app (v ≫ u)
  natural v := p.natural (v ≫ u)

def term {i j k : ℕ} (e : i+j=k) : Psh.Pair (A.term i) (B.term j) (C.term k) where
  app u := (p.app u).cup e
  natural u f := p.natural u f e

lemma leibniz {i j k : ℕ} (e : i+j=k) :
    (p.term e).post (C.d k) =
      (p.term (by omega)).pre (A.d i) (B.term j).id +
      sgn i • (p.term (by omega)).pre (A.term i).id (B.d j) := by
  ext U u x y
  exact (p.app u).d_cup e x y

variable {A' B' C' : Coeff X}

def Comm (p' : Pair A' B' C') (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  ∀ ⦃U : Spc⦄ (u : U ⟶ X), (p.app u).Comm (p'.app u) (f.app u) (g.app u) (h.app u)

variable {p} in
lemma Comm.pull {p' : Pair A' B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (hc : p.Comm p' f g h) (u : U ⟶ X) :
    (p.pull u).Comm (p'.pull u) (f.pull u) (g.pull u) (h.pull u) :=
  fun _ v => hc (v ≫ u)

variable {p} in
lemma Comm.term {p' : Pair A' B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (hc : p.Comm p' f g h) {i j k : ℕ} (e : i+j=k) :
    (p.term e).post (h.term k) = (p'.term e).pre (f.term i) (g.term j) := by
  ext U u x y
  exact hc u e x y

@[simps]
def opp : Pair B A C where
  app u := (p.app u).opp
  natural u f _ _ _ _ _ _ := by
    simp [map_zsmul, Cx.Pair.opp, p.natural u f _]

end Pair

/-! ## Cohomology presheaf -/

@[instance_reducible]
def H (i : ℕ) : Psh X where
  val u := (A.val u).H i
  r u f := (A.r u f).H i
  laws.r_id u x := by
    induction x using Cx.induction
    rw [Cx.Hom.H_cls]
    exact (A.val u).cls_congr (A.r_id ..)
  laws.r_r u f g x := by
    induction x using Cx.induction
    rw [Cx.Hom.H_cls, Cx.Hom.H_cls, Cx.Hom.H_cls]
    exact (A.val _).cls_congr (A.r_r ..)

lemma H_res (i) (f : V ⟶ U) (e : f ≫ u = v) :
    (A.H i).res f e = (A.res f e).H i := by subst v; rfl

variable {A B C}

def Hom.H (h : A.Hom B) (i : ℕ) : (A.H i).Hom (B.H i) where
  app u := (h.app u).H i
  natural u f x := by
    change (B.r u f).H _ _ = (h.app _).H i ((A.r u f).H _ x)
    induction x using Cx.induction
    simp only [Cx.Hom.H_cls]
    exact (B.val _).cls_congr (h.natural ..)

def Pair.H (p : Pair A B C) {i j k : ℕ} (e : i+j=k) : Psh.Pair (A.H i) (B.H j) (C.H k) where
  app u := (p.app u).H e
  natural u f := (p.natural u f).H e

end Coeff

namespace Psh

variable {A B C : Psh X}

@[instance_reducible]
def one (A : Psh X) : Coeff X where
  val u := Cx.one (A.val u)
  r u f := Cx.oneMap (A.r u f)
  laws.r_id u i x := by cases i; exact A.r_id ..; rfl
  laws.r_r u f g i x := by cases i; exact A.r_r ..; rfl

def Hom.one (h : A.Hom B) : A.one.Hom B.one where
  app u := Cx.oneMap (h.app u)
  natural u f i x := by cases i; exact h.natural ..; rfl

def Pair.one (p : Pair A B C) : Coeff.Pair A.one B.one C.one where
  app u := Cx.onePair (p.app u)
  natural u f := by
    rintro i j _ rfl x y
    cases j
    · cases i; exact p.natural ..; rfl
    · rfl

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
