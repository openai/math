module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory

/-! ## Contexts over a scheme

We use `Ctx X` for something like a covering sieve in the fpqc topology:
a family of types over X-points, with lifts everywhere locally (ff over each
affine). Typical example: the context of choosing a frame of a line bundle.
It is often convenient to work relative to actual choices rather than
mere existence of a lift, e.g. to write explicit cocycles.
-/

variable {R : Type} [CommRing R]
variable {X Y : Sch R}

namespace Sch

/-- A point over an affine test. -/
structure Arg (X : Sch R) where
  S : Test R
  x : X.pt S.ι

namespace Arg

instance : CoeSort (Arg X) Type := ⟨fun p => p.S⟩
abbrev ι (p : Arg X) := p.S.ι

abbrev of {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : Arg X :=
  ⟨Test.of f,x⟩

structure Hom (p q : Arg X) where
  base : p.S ⟶ q.S
  comm : X.mapT base p.x = q.x

instance : Category (Arg X) where
  Hom := Hom
  id p := ⟨𝟙 _, X.mapT_id _⟩
  comp i j := ⟨i.base ≫ j.base, by rw [← X.mapT_mapT, i.comm, j.comm]⟩

variable {p q r : Arg X}

abbrev Hom.φ (i : p ⟶ q) : p →+* q := i.base.φ

@[ext] theorem hom_ext {i j : p ⟶ q} (h : i.φ = j.φ) : i = j := by
  cases i; cases j; cases Test.hom_ext h; rfl

@[simp] theorem id_base : (𝟙 p : p ⟶ p).base = 𝟙 _ := rfl
@[simp] theorem id_φ : (𝟙 p : p ⟶ p).φ = .id p := rfl

@[simp] theorem comp_base (i : p ⟶ q) (j : q ⟶ r) : (i ≫ j).base = i.base ≫ j.base := rfl
@[simp] theorem comp_φ (i : p ⟶ q) (j : q ⟶ r) : (i ≫ j).φ = j.φ.comp i.φ := rfl

def hom {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
      (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
    : of x ⟶ of y := ⟨⟨i,h⟩,e⟩

abbrev under (p : Arg X) (T : Test p) : Arg X :=
  ⟨_, X.mapT (p.S.to T) p.x⟩

def «to» (p : Arg X) (T : Test p) : p ⟶ p.under T :=
  ⟨p.S.to T, rfl⟩

abbrev Hom.asTest (i : p ⟶ q) : Test p := Test.of i.φ

@[elab_as_elim]
theorem under_induction {P : ∀ {q : Arg X}, (p ⟶ q) → Prop}
    (h : ∀ T : Test p, P (p.to T)) (i : p ⟶ q) : P i := by
  rcases q with ⟨T,y⟩
  rcases i with ⟨a,e⟩
  change p.S ⟶ T at a
  change X.mapT a p.x = y at e
  subst y
  induction a using Test.under_induction with
  | _ T => exact h T

/-- Arrow obtained from a triangle of underlying rings. -/
def factor (i : p ⟶ q) (j : p ⟶ r) (a : q →+* r) (w : a.comp i.φ = j.φ) : q ⟶ r := by
  have wa : a.comp q.ι = r.ι := calc
    _ = (a.comp i.φ).comp p.ι := (congrArg (a.comp ·) i.base.w).symm
    _ = r.ι := by rw [w]; exact j.base.w
  let b : q.S ⟶ r.S := ⟨a,wa⟩
  refine ⟨b, ?_⟩
  have t : i.base ≫ b = j.base := Test.hom_ext w
  rw [← i.comm, X.mapT_mapT, t, j.comm]

abbrev Hom.FF (i : p ⟶ q) := i.φ.FaithfullyFlat

lemma ff_square {i : p ⟶ q} (hi : i.FF) (j : p ⟶ r) :
    ∃ (z : Arg X) (a : q ⟶ z) (b : r ⟶ z), b.FF ∧ i ≫ a = j ≫ b := by
  obtain ⟨U,_,b,a,hb,e⟩ := BSD.Common.ff_square hi j.φ
  let β := r.to (.of b)
  exact ⟨_, factor i (j ≫ β) a e.symm, β, hb, hom_ext e.symm⟩

abbrev push (p : Arg X) (u : X ⟶ Y) : Arg Y :=
  ⟨p.S,u.app _ p.x⟩

def Hom.push (i : p ⟶ q) (u : X ⟶ Y) : p.push u ⟶ q.push u :=
  ⟨i.base, (u.naturalityT _ _).symm.trans (congrArg _ i.comm)⟩

lemma naturality (u : X ⟶ Y) (i : p ⟶ q) :
    Y.mapT i.base (u.app _ p.x) = u.app _ q.x := (i.push u).comm

lemma under_push (p : Arg X) (u : X ⟶ Y) (T : Test p) :
    (p.under T).push u = (p.push u).under T :=
  congrArg (Arg.mk _) (u.naturalityT _ _)

abbrev unbc {S : Type} [CommRing S] (i : R →+* S) (p : Arg (X.bc i)) : Arg X :=
  of (f := p.ι.comp i) p.x

def Hom.unbc {S : Type} [CommRing S] {f : R →+* S} {p q : Arg (X.bc f)}
    (i : p ⟶ q) : p.unbc f ⟶ q.unbc f :=
  hom i.φ (right_whisker f i.base.w) i.comm

/-- Points of any scheme descend along an ff arrow. -/
lemma descend_ff {i : p ⟶ q} (hi : i.FF) (y : Y.pt q.ι)
    (h : ∀ {r} (a b : q ⟶ r), i ≫ a = i ≫ b → Y.mapT a.base y = Y.mapT b.base y) :
    ∃ x, Y.mapT i.base x = y := by
  refine Y.descend_ff hi i.base.w y ?_
  intro U _ k a b ha hb e
  let α : q.S ⟶ Test.of k := ⟨a,ha⟩
  let r : Arg X := ⟨_, X.mapT α q.x⟩
  let j : q ⟶ r := ⟨α,rfl⟩
  exact h j (factor i (i ≫ j) b e.symm) (hom_ext e)

end Arg
end Sch

/-- An fpqc context. -/
structure Ctx (X : Sch R) where
  obj : X.Arg → Type
  map {p q} (i : p ⟶ q) : obj p → obj q
  map_id {p} (s : obj p) : map (𝟙 _) s = s
  map_map {p q r} (i : p ⟶ q) (j : q ⟶ r) (s : obj p) :
    map j (map i s) = map (i ≫ j) s
  cover (p : X.Arg) : ∃ (q : X.Arg) (i : p ⟶ q), i.FF ∧ Nonempty (obj q)

instance : CoeFun (Ctx X) (fun _ => X.Arg → Type) := ⟨Ctx.obj⟩

namespace Ctx

attribute [simp] map_id map_map

structure Hom (C D : Ctx X) where
  app {p} : C p → D p
  naturality {p q} (i : p ⟶ q) (s : C p) : app (C.map i s) = D.map i (app s)

instance : Category (Ctx X) where
  Hom := Hom
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨fun t => g.app (f.app t), fun _ _ => by rw [f.naturality,g.naturality]⟩

lemma cover_under (C : Ctx X) (p : X.Arg) :
    ∃ T : Test p, T.ι.FaithfullyFlat ∧ Nonempty (C (p.under T)) := by
  obtain ⟨q,i,hi,h⟩ := C.cover p
  induction i using Sch.Arg.under_induction with
  | _ T => exact ⟨T,hi,h⟩

@[instance_reducible] def pull (C : Ctx Y) (u : X ⟶ Y) : Ctx X where
  obj p := C (p.push u)
  map i := C.map (i.push u)
  map_id s := C.map_id s
  map_map i j := C.map_map (i.push u) (j.push u)
  cover p := by
    obtain ⟨T,h,k⟩ := C.cover_under (p.push u)
    exact ⟨_, p.to T, h, by rwa [p.under_push]⟩

@[instance_reducible] def bc (C : Ctx X) {S : Type} [CommRing S] (i : R →+* S) : Ctx (X.bc i) where
  obj p := C (p.unbc i)
  map a := C.map (a.unbc)
  map_id s := C.map_id s
  map_map a b := C.map_map a.unbc b.unbc
  cover p := by
    obtain ⟨T,h,k⟩ := C.cover_under (p.unbc i)
    exact ⟨_, p.to T, h, k⟩

@[instance_reducible] def unit (X : Sch R) : Ctx X where
  obj _ := Unit
  map _ _ := ()
  map_id _ := rfl
  map_map _ _ _ := rfl
  cover p := ⟨p,𝟙 _,ff_id _,⟨()⟩⟩

def terminal (C : Ctx X) : C ⟶ unit X :=
  ⟨fun _ => (), fun _ _ => rfl⟩

@[instance_reducible] def prod (C D : Ctx X) : Ctx X where
  obj p := C p × D p
  map i s := (C.map i s.1, D.map i s.2)
  map_id _ := by simp
  map_map _ _ _ := by simp
  cover p := by
    obtain ⟨q,i,h,⟨s⟩⟩ := C.cover p
    obtain ⟨r,j,k,⟨t⟩⟩ := D.cover q
    exact ⟨_,i ≫ j,ff_comp h k,⟨C.map j s,t⟩⟩

def fst (C D : Ctx X) : C.prod D ⟶ C := ⟨fun s => s.1, fun _ _ => rfl⟩

def snd (C D : Ctx X) : C.prod D ⟶ D := ⟨fun s => s.2, fun _ _ => rfl⟩

/-- Context of lifts along `u`. -/
@[instance_reducible] def lifts (u : Y ⟶ X) (hu : Sch.FpqcEpi u) : Ctx X where
  obj p := { y : Y.pt p.ι // u.app _ y = p.x }
  map i y := ⟨Y.mapT i.base y.1, by rw [u.naturalityT, y.2, i.comm]⟩
  map_id y := Subtype.ext (Y.mapT_id _)
  map_map i j y := Subtype.ext (Y.mapT_mapT i.base j.base _)
  cover p := by
    obtain ⟨_,_,i,h,y,e⟩ := hu p.x
    exact ⟨_,p.to (.of i),h,⟨y,e⟩⟩

variable (C : Ctx X)

lemma hom_ext {u v : X ⟶ Y}
    (h : ∀ (p : X.Arg) (_ : C p), u.app _ p.x = v.app _ p.x) :
    u = v := by
  suffices ∀ p : X.Arg, u.app _ p.x = v.app _ p.x from Sch.hom_ext fun _ x => this (.of x)
  intro p
  obtain ⟨q,i,hi,⟨s⟩⟩ := C.cover p
  apply Y.map_injective_ff hi i.base.w
  exact (i.push u).comm.trans ((h q s).trans (i.push v).comm.symm)

lemma desc (f : ∀ p : X.Arg, C p → Y.pt p.ι)
    (hn : ∀ {p q : X.Arg} (i : p ⟶ q) (s : C p), Y.mapT i.base (f p s) = f q (C.map i s))
    (hi : ∀ p s t, f p s = f p t) :
    ∃ u : X ⟶ Y, ∀ p : X.Arg, ∀ s, u.app _ p.x = f p s := by
  let graph : Sch.PartialGraph X Y := {
    rel _ x y := ∃ s, y = f (.of x) s
    uniq := by
      rintro _ _ _ _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
      exact hi _ _ _
    map := by
      rintro _ _ _ _ _ _ i w x _ ⟨s,rfl⟩
      exact ⟨_, hn (Sch.Arg.hom (x := x) i w rfl) s⟩
    cover x := by
      obtain ⟨T,h,⟨s⟩⟩ := C.cover_under (.of x)
      exact ⟨_,_,_,h,_,s,rfl⟩ }
  exact ⟨graph.hom, fun _ s => graph.hom_app ⟨s,rfl⟩⟩

/-- A multiplicative cocycle in the context `C`: transition units from one
local choice to another. Convention `c(s,t)` means frame(s) / frame(t). -/
structure Code where
  app {p : X.Arg} : C p → C p → pˣ
  cocycle {p : X.Arg} (s t u : C p) : app s t * app t u = app s u
  naturality {p q : X.Arg} (i : p ⟶ q) (s t : C p) :
    app (C.map i s) (C.map i t) = Units.map i.φ.toMonoidHom (app s t)

namespace Code

variable {C} {p q : X.Arg}

@[ext] theorem ext {a b : C.Code}
    (h : ∀ (p : X.Arg) (s t : C p), a.app s t = b.app s t) : a = b := by
  cases a; cases b; congr; funext; apply h

@[simp] lemma app_self (a : C.Code) (s : C p) : a.app s s = 1 := by
  apply mul_right_cancel (b := a.app s s)
  rw [cocycle, one_mul]

instance : One C.Code := ⟨⟨fun _ _ => 1, fun _ _ _ => one_mul _, fun _ _ _ => (map_one _).symm⟩⟩

instance : Mul C.Code := ⟨fun a b => {
  app s t := a.app s t * b.app s t
  cocycle _ _ _ := by rw [mul_mul_mul_comm, cocycle, cocycle]
  naturality _ _ _ := by rw [naturality, naturality, map_mul] }⟩

instance : Inv C.Code := ⟨fun a => {
  app s t := (a.app s t)⁻¹
  cocycle _ _ _ := by rw [← mul_inv, cocycle]
  naturality _ _ _ := by rw [naturality, map_inv] }⟩

instance : CommGroup C.Code where
  one_mul a := ext fun _ s t => one_mul (a.app s t)
  mul_one a := ext fun _ s t => mul_one (a.app s t)
  mul_assoc a b c := ext fun _ s t => mul_assoc (a.app s t) (b.app s t) (c.app s t)
  mul_comm a b := ext fun _ s t => mul_comm (a.app s t) (b.app s t)
  inv_mul_cancel a := ext fun _ s t => inv_mul_cancel (a.app s t)

def eval (s t : C p) : C.Code →* pˣ := ⟨⟨fun a => a.app s t,rfl⟩,fun _ _ => rfl⟩

variable (a b : C.Code) (s t : C p)

@[simp] lemma one_app : (1 : C.Code).app s t = 1 := rfl
@[simp] lemma mul_app : (a*b).app s t = a.app s t * b.app s t := rfl
@[simp] lemma inv_app : a⁻¹.app s t = (a.app s t)⁻¹ := rfl
@[simp] lemma div_app : (a/b).app s t = a.app s t / b.app s t := map_div (eval s t) a b
@[simp] lemma pow_app (n : ℕ) : (a^n).app s t = (a.app s t)^n := map_pow (eval s t) a n
@[simp] lemma zpow_app (n : ℤ) : (a^n).app s t = (a.app s t)^n := map_zpow (eval s t) a n

/-- Restrict along a change of context. -/
def restrict {D : Ctx X} (u : D ⟶ C) : C.Code →* D.Code where
  toFun a := {
    app s t := a.app (u.app s) (u.app t)
    cocycle _ _ _ := a.cocycle _ _ _
    naturality _ _ _ := by rw [u.naturality,u.naturality,a.naturality] }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma restrict_injective {D : Ctx X} (u : D ⟶ C)
    (h : ∀ {p} (s t : C p), ∃ (q : X.Arg) (i : p ⟶ q) (s' t' : D q),
      i.FF ∧ u.app s' = C.map i s ∧ u.app t' = C.map i t) :
    Function.Injective (restrict u) := by
  intro a b e
  apply ext
  intro p s t
  obtain ⟨q,i,S,T,hi,hS,hT⟩ := h s t
  have E : a.app (u.app S) (u.app T) = b.app (u.app S) (u.app T) :=
    congrArg (fun c => c.app S T) e
  rw [hS,hT,a.naturality,b.naturality] at E
  exact Units.ext (hi.injective (congrArg Units.val E))

def pull (u : Y ⟶ X) : C.Code →* (C.pull u).Code where
  toFun a := {
    app := a.app
    cocycle := a.cocycle
    naturality i := a.naturality (i.push u) }
  map_one' := rfl
  map_mul' _ _ := rfl

def bc {S : Type} [CommRing S] (i : R →+* S) : C.Code →* (C.bc i).Code where
  toFun a := {
    app := a.app
    cocycle := a.cocycle
    naturality j := a.naturality j.unbc }
  map_one' := rfl
  map_mul' _ _ := rfl

end Code
end Ctx
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
