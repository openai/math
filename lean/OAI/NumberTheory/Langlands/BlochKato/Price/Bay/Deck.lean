module
public import Mathlib.Algebra.Algebra.Bilinear
public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Vectors on wires
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}

/-- Typed viewpoint on a stable site, for strings. -/
structure Deck (A : Site O) where
  C : Ac.{0}
  [tensor : Tensor C]
  val {X Y : C} : Mor X Y →+ A.R
  inj {X Y} : Function.Injective (@val X Y)
  seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    val (f ≫ₐ g) = val g * val f
  full {X Y a} :
    val (aid Y) * a = a → a * val (aid X) = a → ∃ f : Mor X Y, val f = a
  obj (X) : A.Obj (val (aid X))
  all {p} : A.Obj p → ∃ X, val (aid X) = p
  map {X Y Z W} (f : Mor X Y) (g : Mor Z W) :
    val (f ⊗ₐ g) = A.t (val f) (val g)
  unit : val (aid (tUnit C)) = A.e
  val_L (X) : val (tLUnit X).hom = A.L (val (aid X))
  val_Linv (X) : val (tLUnit X).inv = A.Linv (val (aid X))
  val_Rho (X) : val (tRUnit X).hom = A.Rho (val (aid X))
  val_Rinv (X) : val (tRUnit X).inv = A.Rinv (val (aid X))
  val_B (X Y) : val (tBraid X Y).hom = A.B (val (aid X)) (val (aid Y))
  val_A (X Y Z) : val (tAssoc X Y Z).hom = A.A (val (aid X)) (val (aid Y)) (val (aid Z))
  val_Ainv (X Y Z) : val (tAssoc X Y Z).inv = A.Ainv (val (aid X)) (val (aid Y)) (val (aid Z))

attribute [instance] Deck.tensor

variable {D : Deck A} {X Y Z W : D.C}

abbrev peb (X : D.C) := D.val (aid X)

lemma peb_t (X Y : D.C) : peb (X ⊗ₒ Y) = A.t (peb X) (peb Y) := by
  simpa only [tMap_aid] using D.map (aid X) (aid Y)

lemma peb_l (f : Mor X Y) : peb Y * D.val f = D.val f := by
  rw [peb,← D.seq,Mor.seq_aid]

lemma peb_r (f : Mor X Y) : D.val f * peb X = D.val f := by
  rw [peb,← D.seq,Mor.aid_seq]

lemma peb_sq (X : D.C) : peb X * peb X = peb X := peb_l _

def Enter (f : Mor X Y) : Prop := D.val f = peb X
def Exit (f : Mor X Y) : Prop := D.val f = peb Y

lemma enter (X : D.C) : Enter (aid X) := rfl
lemma exit (X : D.C) : Exit (aid X) := rfl

lemma Enter.t {f : Mor X Y} {g : Mor Z W} (hf : Enter f) (hg : Enter g) :
    Enter (f ⊗ₐ g) := by rw [Enter,D.map,hf,hg,peb_t]

lemma Exit.t {f : Mor X Y} {g : Mor Z W} (hf : Exit f) (hg : Exit g) :
    Exit (f ⊗ₐ g) := by rw [Exit,D.map,hf,hg,peb_t]

def Below (X Y : D.C) : Prop := peb Y * peb X = peb X ∧ peb X * peb Y = peb X

lemma together (X Y : D.C) : ∃ Z, Below X Z ∧ Below Y Z := by
  obtain ⟨p,hp,h⟩ := A.units (peb X) (peb Y)
  obtain ⟨Z,rfl⟩ := D.all hp
  exact ⟨Z,h⟩

lemma Below.enter (h : Below X Y) : ∃ f : Mor X Y, Enter f :=
  D.full h.1 (peb_sq X)

lemma Below.exit (h : Below X Y) : ∃ f : Mor Y X, Exit f :=
  D.full (peb_sq X) h.2

/-- Data on a coupon module needed for breaking its final output. -/
structure Dock (D : Deck A) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module O V]
  act : A.R →ₗ[O] Module.End O V
  law (a b x) : act a (act b x) = act (a*b) x
  supp (x) : ∃ X : D.C, act (peb X) x = x
  t : V →ₗ[O] V →ₗ[O] V
  nat (a b x y) : act (A.t a b) (t x y) = t (act a x) (act b y)
  u : V
  eu : act A.e u = u

attribute [instance] Dock.add Dock.mod

lemma Deck.units (D : Deck A) (a : A.R) : ∃ X : D.C, peb X * a = a ∧ a * peb X = a := by
  obtain ⟨p,hp,h,_⟩ := A.units a a
  obtain ⟨X,rfl⟩ := D.all hp
  exact ⟨X,h⟩

@[instance_reducible]
def reg (D : Deck A) : Dock D where
  V := A.R
  act := LinearMap.mul O A.R
  law _ _ _ := (mul_assoc ..).symm
  supp x := (D.units x).imp (fun _ => And.left)
  t := A.t
  nat := A.tt
  u := A.e
  eu := A.idem A.obj_e

variable {M : Dock D}

/-- Vector ending on wire X. -/
def Out (M : Dock D) (X : D.C) : Submodule O M.V where
  carrier := { x | M.act (peb X) x = x }
  zero_mem' := map_zero _
  add_mem' := fun hx hy => (map_add _ _ _).trans (congrArg₂ _ hx hy)
  smul_mem' := fun _ _ hx => (map_smul _ _ _).trans (congrArg _ hx)

/-- Vector starting on wire X. -/
def In (X : D.C) : Submodule O A.R where
  carrier := { y | y * peb X = y }
  zero_mem' := zero_mul _
  add_mem' := fun hx hy => (add_mul ..).trans (congrArg₂ _ hx hy)
  smul_mem' := fun _ _ hx => (smul_mul_assoc ..).trans (congrArg _ hx)

lemma fixed (x : Out M X) : M.act (peb X) x.val = x.val := x.property
lemma starts (y : In X) : y.val * peb X = y.val := y.property

def post (f : Mor X Y) : Out M X →ₗ[O] Out M Y :=
  LinearMap.codRestrict _ ((M.act (D.val f)).comp (Out M X).subtype)
    (fun _ => (M.law ..).trans (by rw [peb_l]; rfl))

def pre (f : Mor X Y) : In Y →ₗ[O] In X :=
  LinearMap.codRestrict _ (((LinearMap.mul O A.R).flip (D.val f)).comp (In Y).subtype)
    (fun _ => (mul_assoc ..).trans (by rw [peb_r]; rfl))

lemma post_val (f : Mor X Y) (x : Out M X) :
    (post f x).val = M.act (D.val f) x.val := rfl

lemma pre_val (f : Mor X Y) (y : In Y) :
    (pre f y).val = y.val * D.val f := rfl

lemma post_id (x : Out M X) : post (aid X) x = x := Subtype.ext (fixed x)
lemma pre_id (y : In X) : pre (aid X) y = y := Subtype.ext (starts y)

lemma post_post (f : Mor X Y) (g : Mor Y Z) (x : Out M X) :
    post g (post f x) = post (f ≫ₐ g) x :=
  Subtype.ext (by rw [post_val,post_val,M.law,post_val,D.seq])

lemma pre_pre (f : Mor X Y) (g : Mor Y Z) (y : In Z) :
    pre f (pre g y) = pre (f ≫ₐ g) y :=
  Subtype.ext (by rw [pre_val,pre_val,mul_assoc,pre_val,D.seq])

lemma Enter.val {f : Mor X Y} (hf : Enter f) (x : Out M X) :
    (post f x).val = x.val := by rw [post_val,hf,fixed]

lemma Exit.val {f : Mor X Y} (hf : Exit f) (y : In Y) :
    (pre f y).val = y.val := by rw [pre_val,hf,starts]

def narrow {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module O U] [Module O V] [Module O W]
    {X : Submodule O U} {Y : Submodule O V} {Z : Submodule O W}
    (f : U →ₗ[O] V →ₗ[O] W) (h : ∀ (x : X) (y : Y), f x y ∈ Z) :
    X →ₗ[O] Y →ₗ[O] Z :=
  LinearMap.mk₂ O (fun x y => ⟨_, h x y⟩)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)

def side : Out M X →ₗ[O] Out M Y →ₗ[O] Out M (X ⊗ₒ Y) :=
  narrow M.t <| by
    intro x y
    show M.act (peb _) _ = _
    rw [peb_t,M.nat,fixed,fixed]

def pair : In X →ₗ[O] In Y →ₗ[O] In (X ⊗ₒ Y) :=
  narrow A.t <| by
    intro x y
    show _ * peb _ = _
    rw [peb_t,A.tt,starts,starts]

lemma side_val (x : Out M X) (y : Out M Y) : (side x y).val = M.t x y := rfl
lemma pair_val (x : In X) (y : In Y) : (pair x y).val = A.t x y := rfl

lemma side_post (f : Mor X Y) (g : Mor Z W) (x : Out M X) (y : Out M Z) :
    side (post f x) (post g y) = post (f ⊗ₐ g) (side x y) :=
  Subtype.ext (by rw [side_val,post_val,post_val,post_val,side_val,D.map,M.nat])

lemma pair_pre (f : Mor X Y) (g : Mor Z W) (x : In Y) (y : In W) :
    pair (pre f x) (pre g y) = pre (f ⊗ₐ g) (pair x y) :=
  Subtype.ext (by rw [pair_val,pre_val,pre_val,pre_val,pair_val,D.map,A.tt])

abbrev raw (x : Out (reg D) X) : A.R := x.val

lemma ends (x : Out (reg D) X) : peb X * raw x = raw x := x.property

lemma post_reg (f : Mor X Y) (x : Out (reg D) X) :
    raw (post f x) = D.val f * (raw x) := rfl

lemma side_reg (x : Out (reg D) X) (y : Out (reg D) Y) :
    raw (side x y) = A.t (raw x) (raw y) := rfl

/-- Read a regular vector as a map, projecting on its open leg. -/
def see (x : Out (reg D) X) (Y : D.C) : Mor Y X :=
  (D.full (a:=(raw x) * peb Y)
    (by rw [← mul_assoc,ends]) (by rw [mul_assoc,peb_sq])).choose

def peek (y : In X) (Y : D.C) : Mor X Y :=
  (D.full (a:=peb Y * y.val)
    (by rw [← mul_assoc,peb_sq]) (by rw [mul_assoc,starts])).choose

lemma see_val (x : Out (reg D) X) (Y : D.C) :
    D.val (see x Y) = raw x * peb Y := by
  exact Classical.choose_spec (D.full (by rw [← mul_assoc,ends]) (by rw [mul_assoc,peb_sq]))

lemma peek_val (y : In X) (Y : D.C) :
    D.val (peek y Y) = peb Y * y.val := by
  exact Classical.choose_spec (D.full (by rw [← mul_assoc,peb_sq]) (by rw [mul_assoc,starts]))

lemma see_post (x : Out (reg D) X) (f : Mor X Y) (Z : D.C) :
    see (post f x) Z = see x Z ≫ₐ f :=
  D.inj (by rw [see_val,post_reg,D.seq,see_val,mul_assoc])

lemma peek_pre (y : In Y) (f : Mor X Y) (Z : D.C) :
    peek (pre f y) Z = f ≫ₐ peek y Z :=
  D.inj (by rw [peek_val,pre_val,D.seq,peek_val,mul_assoc])

lemma see_side (x : Out (reg D) X) (y : Out (reg D) Y) (Z W : D.C) :
    see (side x y) (Z ⊗ₒ W) = see x Z ⊗ₐ see y W :=
  D.inj (by rw [see_val,side_reg,D.map,see_val,see_val,peb_t,A.tt])

lemma peek_pair (x : In X) (y : In Y) (Z W : D.C) :
    peek (pair x y) (Z ⊗ₒ W) = peek x Z ⊗ₐ peek y W :=
  D.inj (by rw [peek_val,pair_val,D.map,peek_val,peek_val,peb_t,A.tt])

lemma Enter.see {f : Mor X Y} (hf : Enter f) (x : Out (reg D) Z) :
    see x X = f ≫ₐ see x Y :=
  D.inj (by rw [see_val,D.seq,see_val,mul_assoc,peb_l,hf])

lemma Exit.peek {f : Mor X Y} (hf : Exit f) (y : In Z) :
    peek y Y = peek y X ≫ₐ f :=
  D.inj (by rw [peek_val,D.seq,peek_val,← mul_assoc,peb_r,hf])

lemma raw_add (x y : Out (reg D) X) : raw (x+y) = raw x + raw y := rfl
lemma raw_smul (c : O) (x : Out (reg D) X) : raw (c • x) = c • raw x := rfl
