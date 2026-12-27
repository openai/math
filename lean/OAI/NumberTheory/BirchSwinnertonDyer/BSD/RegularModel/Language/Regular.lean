module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.RegularModel
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.RegularReedy
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# A single-model representation theorem

Any pointed regular doctrine on a preadditive category with finite limits has a model with each
predicate interpreted as a single orbit (and with all orbits so obtained).

Build the category of predicates (contexts), and image-covers between them.
Use the homogeneous pro-object from [RegularReedy](../RegularReedy.lean),
and take elements to be germs of arrows from its contexts. Operators are diagram endomorphisms.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.RegularModel.Language

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (L : Language.{u,v,w} C)

/-- Regular doctrine with pointed predicates. -/
public class Law : Prop where
  refl {X} (S : L.pred X) : L.rel S S
  trans {X} {R S T : L.pred X} : L.rel R S → L.rel S T → L.rel R T
  top {X} (S : L.pred X) : L.rel S (L.top X)
  meet {X} (R S T : L.pred X) : L.rel R (L.meet S T) ↔ L.rel R S ∧ L.rel R T
  adj {X Y} (f : X ⟶ Y) S T : L.rel (L.push f S) T ↔ L.rel S (L.pull f T)
  id {X} (S : L.pred X) : L.pull (𝟙 X) S = S
  comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) S :
    L.pull (f ≫ g) S = L.pull f (L.pull g S)
  zero {X Y} (S : L.pred X) (T : L.pred Y) : L.rel (L.push 0 S) T
  base {X Y Z W} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
      (pb : IsPullback p q f g) (S : L.pred X) (T : L.pred Y) :
    L.rel (L.push f S) (L.push g T) →
      L.rel S (L.push p (L.meet (L.pull p S) (L.pull q T)))

structure Ctx where
  X : C
  S : L.pred X

variable {L} [L.Law]

section context

variable {X Y Z : C}

theorem rel_id (S T : L.pred X) : L.rel (L.push (𝟙 X) S) T ↔ L.rel S T := by
  rw [Law.adj, Law.id]

theorem rel_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S T) :
    L.rel (L.push (f ≫ g) S) T ↔ L.rel (L.push f S) (L.pull g T) := by
  rw [Law.adj, Law.comp, Law.adj]

namespace Ctx

variable {A B D : L.Ctx}

structure Hom (A B : L.Ctx) where
  hom : A.X ⟶ B.X
  rel : L.rel (L.push hom A.S) B.S

omit [Preadditive C] [L.Law] in
theorem ext {f g : Hom A B} (e : f.hom = g.hom) : f = g := by
  cases f; cases g; cases e; rfl

instance : Category L.Ctx where
  Hom := Hom
  id A := ⟨𝟙 A.X, (rel_id ..).mpr (Law.refl _)⟩
  comp f g := ⟨f.hom ≫ g.hom,
    (rel_comp ..).mpr (Law.trans f.rel ((Law.adj ..).mp g.rel))⟩
  id_comp f := ext (Category.id_comp f.hom)
  comp_id f := ext (Category.comp_id f.hom)
  assoc f g h := ext (Category.assoc f.hom g.hom h.hom)

instance : HasZeroMorphisms L.Ctx where
  zero _ _ := ⟨⟨0, Law.zero ..⟩⟩
  comp_zero f _ := ext (comp_zero (f := f.hom))
  zero_comp _ {_ _} f := ext (zero_comp (f := f.hom))

@[simp] theorem id_hom : Hom.hom (𝟙 A) = 𝟙 A.X := rfl
@[simp] theorem comp_hom (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def Good (f : A ⟶ B) : Prop := L.rel B.S (L.push f.hom A.S)

theorem good_iff (f : A ⟶ B) : Good f ↔
    ∀ T, L.rel (L.push f.hom A.S) T ↔ L.rel B.S T :=
  ⟨fun h _ => ⟨Law.trans h, Law.trans f.rel⟩, fun h => (h _).mp (Law.refl _)⟩

theorem good_comp_iff {f : A ⟶ B} (hf : Good f) (g : B.X ⟶ X) T :
    L.rel (L.push (f.hom ≫ g) A.S) T ↔ L.rel (L.push g B.S) T := by
  rw [rel_comp, (good_iff _).mp hf, ← Law.adj]

variable [HasFiniteLimits C]

-- Also used with no predicate at the apex.
theorem pb (f : A.X ⟶ X) (g : B.X ⟶ X) :
    ∃ (W : L.Ctx) (p : W ⟶ A) (q : W ⟶ B),
      p.hom ≫ f = q.hom ≫ g ∧
      (L.rel (L.push f A.S) (L.push g B.S) → Good p) ∧
      ∀ (Z : L.Ctx) (a : Z ⟶ A) (b : Z ⟶ B), a.hom ≫ f = b.hom ≫ g →
        ∃! u, u ≫ p = a ∧ u ≫ q = b := by
  let S := L.meet (L.pull (pullback.fst f g) A.S) (L.pull (pullback.snd f g) B.S)
  let W : L.Ctx := ⟨pullback f g, S⟩
  have h := (Law.meet ..).mp (Law.refl S)
  let p : W ⟶ A := ⟨pullback.fst .., (Law.adj ..).mpr h.1⟩
  let q : W ⟶ B := ⟨pullback.snd .., (Law.adj ..).mpr h.2⟩
  refine ⟨W,p,q,pullback.condition,Law.base (IsPullback.of_hasPullback f g) _ _,?_⟩
  intro Z a b e
  let l := pullback.lift _ _ e
  have lf : l ≫ pullback.fst f g = a.hom := pullback.lift_fst ..
  have ls : l ≫ pullback.snd f g = b.hom := pullback.lift_snd ..
  have rl : L.rel (L.push l Z.S) S :=
    (Law.meet ..).mpr ⟨(rel_comp ..).mp (lf.symm ▸ a.rel), (rel_comp ..).mp (ls.symm ▸ b.rel)⟩
  refine ⟨⟨l,rl⟩, ⟨ext lf, ext ls⟩, fun u hu => ext ?_⟩
  exact pullback.hom_ext ((congrArg Hom.hom hu.1).trans lf.symm)
    ((congrArg Hom.hom hu.2).trans ls.symm)

instance : HasFiniteLimits L.Ctx := by
  let T : L.Ctx := ⟨⊤_ C, L.top _⟩
  have : HasTerminal L.Ctx := IsTerminal.hasTerminal
    (IsTerminal.ofUniqueHom (X := T) (fun _ => 0)
      (fun _ _ => ext (terminal.hom_ext _ _)))
  have : ∀ {X Y Z : L.Ctx} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    obtain ⟨W,p,q,e,_,lift⟩ := pb f.hom g.hom
    have h (s : PullbackCone f g) := lift _ s.fst s.snd (congrArg Hom.hom s.condition)
    exact ⟨_, PullbackCone.IsLimit.mk (show p ≫ f = q ≫ g from ext e)
      (fun s => (h s).choose)
      (fun s => (h s).choose_spec.1.1)
      (fun s => (h s).choose_spec.1.2)
      (fun s _ a b => (h s).choose_spec.2 _ ⟨a,b⟩)⟩
  have := hasPullbacks_of_hasLimit_cospan L.Ctx
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

variable (L) in
def coverage : Coverage L.Ctx where
  good := Good
  id _ := (good_iff _).mpr fun _ => rel_id ..
  comp {X Y Z} {f g} hf hg := (good_iff _).mpr fun T =>
    (good_comp_iff hf g.hom T).trans ((good_iff _).mp hg T)
  factor f g h := ((good_iff _).mp h _).mp
    ((rel_comp ..).mpr (Law.trans f.rel ((Law.adj ..).mp (Law.refl _))))
  ore f g h := by
    obtain ⟨W,p,q,e,gp,_⟩ := pb f.hom g.hom
    exact ⟨W,p,q,gp (Law.trans f.rel h),ext e⟩

end Ctx

end context

namespace Build

section monoid

variable {A : Type*} [Category* A] {I : Type*} [PartialOrder I] {D : Tower A I}

def compose (a b : D.Endo) : D.Endo where
  reindex i := a.reindex (b.reindex i)
  map i := a.map (b.reindex i) ≫ b.map i
  mono := a.mono.comp b.mono
  comm h := by
    rw [Category.assoc, b.comm, ← Category.assoc, a.comm, Category.assoc]

def identity : D.Endo where
  reindex i := i
  map _ := 𝟙 _
  mono := monotone_id
  comm _ := by simp

local instance band : Monoid D.Endo where
  mul := compose
  one := identity
  one_mul a := by change compose identity a = a; cases a; simp [compose,identity]
  mul_one a := by change compose a identity = a; cases a; simp [compose,identity]
  mul_assoc a b c := by
    change compose (compose a b) c = compose a (compose b c)
    simp [compose]

end monoid

variable {I : Type (max u v w)} [PartialOrder I] (D : Tower L.Ctx I)
variable {X Y Z : C}

abbrev Rep (X : C) (i : I) := (D.obj i).X ⟶ X

def along (X : C) (i j : I) (h : i ≤ j) : Rep D X i →+ Rep D X j where
  toFun f := (D.tr h).hom ≫ f
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add ..

instance : DirectedSystem (Rep D X) (along D X · · ·) where
  map_self := by simp [along]
  map_map := by
    intro k j i h g x
    change _ ≫ _ ≫ _ = _ ≫ _
    rw [← Category.assoc, ← Ctx.comp_hom, D.tr_comp]

variable [IsDirectedOrder I]

abbrev E (X : C) := DirectLimit (Rep D X) (along D X)

def mk (i : I) (f : Rep D X i) : E D X := ⟦⟨i,f⟩⟧

theorem induction {P : E D X → Prop} (h : ∀ i f, P (mk D i f)) : ∀ x, P x :=
  DirectLimit.induction _ h

theorem mk_tr {i j : I} (h : i ≤ j) (f : Rep D X i) :
    mk D j ((D.tr h).hom ≫ f) = mk D i f :=
  (DirectLimit.eq_of_le ⟨i,f⟩ j h).symm

theorem mk_add (i : I) (f g : Rep D X i) :
    mk D i (f + g) = mk D i f + mk D i g :=
  (DirectLimit.add_def ..).symm

variable [Nonempty I]

theorem mk_zero (i : I) : mk D i (X := X) 0 = 0 :=
  (DirectLimit.zero_def ..).symm

-- Generic lift shortcut.
def lift (f : ∀ i, Rep D X i → E D Y)
    (c : ∀ i j (h : i ≤ j) g, f j ((D.tr h).hom ≫ g) = f i g)
    (a : ∀ i g k, f i (g+k) = f i g + f i k) : E D X →+ E D Y :=
  let F : E D X → E D Y := DirectLimit.lift _ f (fun _ _ h g => (c _ _ h g).symm)
  let e (i g) : F (mk D i g) = f i g := DirectLimit.lift_def ..
  AddMonoidHom.mk' F (DirectLimit.induction₂ _ fun i g k => by
    change F (mk D i g + mk D i k) = F (mk D i g) + F (mk D i k)
    rw [← mk_add, e, e, e, a])

theorem lift_mk (f : ∀ i, Rep D X i → E D Y) (c a i g) :
    lift D f c a (mk D i g) = f i g := by rfl

def ap (f : X ⟶ Y) : E D X →+ E D Y :=
  lift D (fun i g => mk D i (g ≫ f))
    (by intros; rw [Category.assoc, mk_tr])
    (by intros; rw [Preadditive.add_comp, mk_add])

theorem ap_mk (f : X ⟶ Y) (i g) : ap D f (mk D i g) = mk D i (g ≫ f) :=
  lift_mk ..

def op (a : D.Endo) : E D X →+ E D X :=
  lift D (fun i g => mk D _ ((a.map i).hom ≫ g))
    (by
      intro i j h g
      rw [← Category.assoc, ← Ctx.comp_hom, a.comm, Ctx.comp_hom, Category.assoc, mk_tr])
    (by intros; rw [Preadditive.comp_add, mk_add])

theorem op_mk (a : D.Endo) (i) (g : Rep D X i) :
    op D a (mk D i g) = mk D _ ((a.map i).hom ≫ g) :=
  lift_mk ..

attribute [local instance] band

local instance action : DistribMulAction D.Endo (E D X) where
  smul a := op D a
  one_smul := induction D fun i g => by
    change op D identity _ = _
    rw [op_mk]
    simp [identity]
  mul_smul a b := induction D fun i g => by
    change op D (compose a b) _ = op D a (op D b _)
    rw [op_mk, op_mk, op_mk]
    simp [compose]
  smul_zero a := map_zero (op D a)
  smul_add a := map_add (op D a)

theorem smul_mk (a : D.Endo) (i) (g : Rep D X i) :
    a • mk D i g = mk D _ ((a.map i).hom ≫ g) :=
  op_mk ..

variable [HasFiniteLimits C]
variable (rich : D.Rich (Ctx.coverage L))

include rich

def holds (S : L.pred X) : Set (E D X) :=
  DirectLimit.lift _ (fun i g => L.rel (L.push g (D.obj i).S) S)
    (fun _ _ h g => propext (Ctx.good_comp_iff (rich.good h) g S).symm)

omit [Nonempty I] in
theorem mk_mem (S : L.pred X) (i g) :
    mk D i g ∈ holds D rich S ↔ L.rel (L.push g (D.obj i).S) S := by
  rfl

-- A regular existential lifts to a new representative.
omit [IsDirectedOrder I] [Nonempty I] in
theorem realizable (f : X ⟶ Y) (S : L.pred X) (i : I) (g : Rep D Y i)
    (h : L.rel (L.push g (D.obj i).S) (L.push f S)) :
    ∃ (j : I) (le : i ≤ j) (b : D.obj j ⟶ (⟨X,S⟩ : L.Ctx)),
      (D.tr le).hom ≫ g = b.hom ≫ f := by
  obtain ⟨W,p,q,e,gp,_⟩ := Ctx.pb (A := D.obj i) (B := ⟨X,S⟩) g f
  obtain ⟨j,le,k,hk⟩ := rich.lift p (gp h)
  exact ⟨j,le,k ≫ q,by rw [← hk, Ctx.comp_hom, Ctx.comp_hom, Category.assoc, Category.assoc, e]⟩

omit [Nonempty I] in
theorem rel_iff (S T : L.pred X) :
    L.rel S T ↔ holds D rich S ⊆ holds D rich T := by
  constructor
  · intro h x
    induction x using induction D with
    | _ i g =>
      rw [mk_mem,mk_mem]
      exact fun hx => Law.trans hx h
  · intro h
    obtain ⟨i,f,hf⟩ := rich.cover ⟨X,S⟩
    exact Law.trans hf
      ((mk_mem D rich T i f.hom).mp (h ((mk_mem ..).mpr f.rel)))

theorem orbit (i : I) (f : Rep D X i) (x : E D X) :
    x ∈ holds D rich (L.push f (D.obj i).S) ↔ ∃ a : D.Endo, a • mk D i f = x := by
  constructor
  · induction x using induction D with
    | _ j g =>
      rw [mk_mem]
      intro h
      obtain ⟨k,le,b,e⟩ := realizable D rich f _ _ g h
      obtain ⟨a,ha⟩ := rich.extend (show D.obj k ⟶ D.obj i from b)
      refine ⟨a,?_⟩
      rw [smul_mk, ← mk_tr D le g, e]
      exact congrArg (fun p => mk D p.fst (p.snd.hom ≫ f)) ha
  · rintro ⟨a,rfl⟩
    rw [smul_mk,mk_mem,rel_comp]
    exact Law.trans (a.map i).rel ((Law.adj ..).mp (Law.refl _))

def model : L.Model where
  El := E D
  Op := D.Endo
  ap := ap D
  holds := holds D rich
  ap_id := induction D fun _ _ => by rw [ap_mk, Category.comp_id]
  ap_comp f g := induction D fun _ _ => by rw [ap_mk,ap_mk,ap_mk,Category.assoc]
  ap_zero := induction D fun _ _ => by rw [ap_mk,comp_zero,mk_zero]
  ap_add f g := induction D fun _ _ => by rw [ap_mk,ap_mk,ap_mk,Preadditive.comp_add,mk_add]
  ap_smul f a := induction D fun _ _ => by rw [smul_mk,ap_mk,ap_mk,smul_mk,Category.assoc]
  rel_iff := rel_iff D rich
  mem_top := induction D fun _ _ => (mk_mem ..).mpr (Law.top _)
  mem_meet p q := induction D fun _ _ => by rw [mk_mem,mk_mem,mk_mem,Law.meet]
  mem_pull f p := induction D fun _ _ => by rw [ap_mk,mk_mem,mk_mem,rel_comp]
  mem_push f p y := by
    constructor
    · induction y using induction D with
      | _ i g =>
        rw [mk_mem]
        intro h
        obtain ⟨j,le,b,e⟩ := realizable D rich f p i g h
        exact ⟨mk D j b.hom, (mk_mem ..).mpr b.rel, by rw [ap_mk, ← e, mk_tr]⟩
    · rintro ⟨x,hx,rfl⟩
      induction x using induction D with
      | _ i g =>
        rw [mk_mem] at hx
        rw [ap_mk,mk_mem,rel_comp]
        exact Law.trans hx ((Law.adj ..).mp (Law.refl _))
  generic_pred p := by
    obtain ⟨i,f,hf⟩ := rich.cover ⟨_,p⟩
    refine ⟨mk D i f.hom, fun y => ?_⟩
    rw [← orbit D rich]
    exact ⟨fun h => (rel_iff D rich ..).mp hf h, fun h => (rel_iff D rich ..).mp f.rel h⟩
  pred_generic := induction D fun i g => ⟨_,orbit D rich i g⟩

end Build

public theorem exists_model (L : Language.{u,v,w} C) [L.Law] [HasFiniteLimits C] :
    Nonempty L.Model := by
  obtain ⟨I,_,D,_,_,rich⟩ := exists_rich (Ctx.coverage L)
  exact ⟨Build.model D rich⟩

end BSD.RegularModel.Language

end OAI.NumberTheory.BirchSwinnertonDyer
