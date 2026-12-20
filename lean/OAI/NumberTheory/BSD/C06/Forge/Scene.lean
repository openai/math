module

public import OAI.NumberTheory.BSD.C06.Forge.Edge

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

universe u v

/-- A scene consists of pieces indexed by finite scopes, covariant
in renamings. We can join pieces of disjoint scopes.

Operations `join`, `rename` are totalized for convenience. -/
structure Scene where
  Piece : Type u
  scope : Piece → Scope
  allDiv (p : Piece) : AllDiv (scope p)
  join : Piece → Piece → Piece
  rename : Piece → (Axis → Axis) → Piece
  scope_join {p q : Piece} (d : Disjoint (scope p) (scope q)) :
    scope (join p q) = scope p ∪ scope q
  join_comm {p q : Piece} (d : Disjoint (scope p) (scope q)) :
    join p q = join q p
  join_assoc {p q r : Piece} (d : Disjoint (scope p) (scope q))
      (e : Disjoint (scope p) (scope r)) (g : Disjoint (scope q) (scope r)) :
    join (join p q) r = join p (join q r)
  scope_rename {p : Piece} {f : Axis → Axis} (h : Renames (scope p) f) :
    scope (rename p f) = (scope p).image f
  rename_id (p : Piece) : rename p id = p
  rename_congr {p : Piece} {f g : Axis → Axis} (h : Renames (scope p) f)
      (e : Set.EqOn f g (scope p)) :
    rename p f = rename p g
  rename_comp {p : Piece} {f g : Axis → Axis} (h : Renames (scope p) f)
      (h' : Renames ((scope p).image f) g) :
    rename (rename p f) g = rename p (g ∘ f)
  rename_join {p q : Piece} (d : Disjoint (scope p) (scope q)) {f : Axis → Axis}
      (h : Renames (scope p ∪ scope q) f) :
    rename (join p q) f = join (rename p f) (rename q f)

namespace Scene

structure Hom (A : Scene.{u}) (B : Scene.{v}) where
  map : A.Piece → B.Piece
  scope_map (p : A.Piece) : B.scope (map p) = A.scope p
  map_join {p q : A.Piece} (d : Disjoint (A.scope p) (A.scope q)) :
    map (A.join p q) = B.join (map p) (map q)
  map_rename {p : A.Piece} {f : Axis → Axis} (h : Renames (A.scope p) f) :
    map (A.rename p f) = B.rename (map p) f

end Scene

/-- A choice of freshening, depending only on scopes. -/
def off (s avoid : Scope) : Axis → Axis :=
  (exists_fresh_rename s avoid).choose

theorem off_renames (s avoid : Scope) : Renames s (off s avoid) :=
  (exists_fresh_rename s avoid).choose_spec.1

theorem off_disjoint (s avoid : Scope) : Disjoint (s.image (off s avoid)) avoid :=
  (exists_fresh_rename s avoid).choose_spec.2

namespace Scene

variable {i j : Color}

/-- Piece on exactly two marks. -/
@[ext] structure Pair (A : Scene) (i j : Color) where
  p : A.Piece
  a : Axis
  b : Axis
  scope_eq : A.scope p = {a,b}
  ne : a ≠ b
  ac : a.color = i
  bc : b.color = j

variable {A : Scene}

namespace Pair

variable (x : A.Pair i j)

abbrev scope : Scope := A.scope x.p

theorem am : x.a ∈ x.scope := by simp [scope, x.scope_eq]
theorem bm : x.b ∈ x.scope := by simp [scope, x.scope_eq]

theorem adiv : x.a.div = true := A.allDiv _ x.am
theorem bdiv : x.b.div = true := A.allDiv _ x.bm

def rev : A.Pair j i :=
  ⟨x.p,x.b,x.a,x.scope_eq.trans (Finset.pair_comm ..), x.ne.symm,x.bc,x.ac⟩

/-- Specialization. -/
def edge (x : A.Pair i .M) : Edge :=
  ⟨x.a,x.b,x.adiv,x.bdiv,x.bc,x.ne⟩

def ofEdge (p : A.Piece) (e : Edge) (hs : A.scope p = e.scope)
    (hi : e.a.color = i) : A.Pair i .M :=
  ⟨p,e.a,e.b,hs,e.ne,hi,e.bc⟩

def rename (f : Axis → Axis) (hf : Renames x.scope f) : A.Pair i j where
  p := A.rename x.p f
  a := f x.a
  b := f x.b
  scope_eq := by rw [A.scope_rename hf, x.scope_eq]; simp
  ne h := x.ne (hf.inj x.am x.bm h)
  ac := (hf.color _ x.am).trans x.ac
  bc := (hf.color _ x.bm).trans x.bc

variable {f : Axis → Axis}

@[simp] theorem rename_p (hf : Renames x.scope f) :
    (x.rename f hf).p = A.rename x.p f := rfl
@[simp] theorem rename_a (hf : Renames x.scope f) :
    (x.rename f hf).a = f x.a := rfl
@[simp] theorem rename_b (hf : Renames x.scope f) :
    (x.rename f hf).b = f x.b := rfl
@[simp] theorem scope_rename (hf : Renames x.scope f) :
    (x.rename f hf).scope = x.scope.image f := A.scope_rename hf

def fresh (avoid : Scope) : A.Pair i j :=
  x.rename _ (off_renames _ avoid)

theorem disjoint (avoid : Scope) : Disjoint (x.fresh avoid).scope avoid := by
  unfold fresh
  rw [scope_rename]
  exact off_disjoint ..

theorem target (a b : Axis) (ac : a.color = i) (bc : b.color = j)
    (ad : a.div = true) (bd : b.div = true) (ab : a ≠ b) :
    ∃ f, Renames x.scope f ∧ f x.a = a ∧ f x.b = b := by
  let L : Scope := {x.a}
  let R : Scope := {x.b}
  have l : Renames L (fun _ => a) := by
    constructor
    · simp [L]
    · simp [L, ac, x.ac]
    · simp [L, ad, x.adiv]
  have r : Renames R (fun _ => b) := by
    constructor
    · simp [R]
    · simp [R, bc, x.bc]
    · simp [R, bd, x.bdiv]
  obtain ⟨f,h,ha,hb⟩ := Renames.amalgamate (by simp [L,R,x.ne]) l r (by simp [L,R,ab])
  rw [show L ∪ R = x.scope by simp [L,R,scope,x.scope_eq]] at h
  exact ⟨f,h,ha (Finset.mem_singleton_self _), hb (Finset.mem_singleton_self _)⟩

end Pair

variable {B : Scene}

def Hom.pair (H : A.Hom B) (x : A.Pair i j) : B.Pair i j where
  p := H.map x.p
  a := x.a
  b := x.b
  scope_eq := (H.scope_map _).trans x.scope_eq
  ne := x.ne
  ac := x.ac
  bc := x.bc

end Scene

end OAI.NumberTheory.BSD.C06
