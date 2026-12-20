module

public import OAI.NumberTheory.EllipticRank.Gems.Catalog
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open Gems

variable {g : Grid}

abbrev Duo (S : Shape g) := S.prod S

abbrev aln (S : Shape g) (M : Type) (_ : M) := (Duo S).Label

/-- Report: four syndromes, plus two answer ports. -/
abbrev Report (S : Shape g) := (Duo (Duo S)).prod (Duo S)

/-- Lyric coefficients. -/
structure Lyric (S : Shape g) where
  ua : (Duo S).Hom S := 0
  ub : (Duo S).Hom S := 0
  uc : (Duo S).Hom S := 0
  ac : S.Hom S := 0
  x : (Duo S).Hom (Duo S) := 0
  a : S.Hom (Duo S) := 0
  b : S.Hom (Duo S) := 0
  c : S.Hom (Duo S) := 0
  d : S.Hom (Duo S) := 0

namespace Lyric

inductive Col | x | y | a | b | c | d
deriving DecidableEq

instance : Fintype Col :=
  ⟨{.x, .y, .a, .b, .c, .d}, by intro column; cases column <;> simp⟩

abbrev Col.tuple {A : Type*} (x y a b c d : A) : Col → A
  | .x => x
  | .y => y
  | .a => a
  | .b => b
  | .c => c
  | .d => d

abbrev Read (S : Shape g) := Shape.pi fun _ : Col => Duo S

abbrev fst {S : Shape g} : (Duo S).Hom S := .fst _ _ _
abbrev snd {S : Shape g} : (Duo S).Hom S := .snd _ _ _
abbrev inl {S : Shape g} : S.Hom (Duo S) := .inl _ _ _
abbrev inr {S : Shape g} : S.Hom (Duo S) := .inr _ _ _

variable {S : Shape g} {M : Type}

/-- Charge by reading this report vector, layerwise. -/
def matrix (L : Lyric S) : (Read S).Hom (Report S) :=
  let p : Col → (Read S).Hom (Duo S) := LinearMap.proj
  let sa := fst.comp (p .a) - L.ua.comp (p .x)
  let sb := fst.comp (p .b) - L.ub.comp (p .x)
  let y g := snd.comp (p g)
  let sc := fst.comp (p .c) - (L.uc.comp (p .x) + L.ac.comp (y .a))
  let sd := fst.comp (p .d) - y .b
  ((sa.prod sb).prod (sc.prod sd)).prod <| p .y +
    (L.x.comp (p .x) + L.a.comp (y .a) + L.b.comp (y .b)
    + L.c.comp (y .c) + L.d.comp (y .d))

theorem matrix_def (L : Lyric S) (v : Col → (Duo S).Sig) :
    L.matrix v =
    (( ((v .a).1 - L.ua (v .x), (v .b).1 - L.ub (v .x)),
       ((v .c).1 - (L.uc (v .x) + L.ac (v .a).2), (v .d).1 - (v .b).2) ),
      v .y + (L.x (v .x) + L.a (v .a).2 + L.b (v .b).2 + L.c (v .c).2 + L.d (v .d).2)) := rfl

abbrev ctx (S : Shape g) (m : Col → M) : Ctx (aln S M) where
  I := Col
  slot := m
  Ω := (Read S).Label
  symbols := {
    toFun v i r := v r i
    invFun v r i := v i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

variable {K : Clock}

def ent (L : Lyric S) (p : Db (aln S M) K) (m : Col → M) : ℝ :=
  p.ent (ctx S m) (L.matrix.compLeft g.Rep)

/-- Error measured here in register length units. -/
def Echo (L : Lyric S) (p : Db (aln S M) K) (err : ℝ)
    (X Y A B C D : M) : Prop :=
  L.ent p (Col.tuple X Y A B C D) ≤ 4*S.vol + p.rate Y + err

/-- Response (a X₀, b X₁). -/
def mask (S : Shape g) : Lyric S :=
  { ua := fst, ub := snd, a := inl, b := inr }

/-- Direct linear response. -/
def direct (s : (Duo S).Hom (Duo S)) : Lyric S := { x := s }

/-- Response (0, a X₀ + b X₀ - c X₀). -/
def add (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, uc := fst, a := inr, b := inr, c := -inr }

/-- Response (0, s a X₀ - b t X₀). -/
def slide (s t : S.Hom S) : Lyric S :=
  { ua := fst, ub := t.comp fst, a := inr.comp s, b := -inr }

/-- Response (0, c a X₀ - d b X₀). -/
def square (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, ac := LinearMap.id, c := inr, d := -inr }

end Lyric
open Lyric

variable {S : Shape g} {M : Type} {K : Clock}

/-- Unary reading. -/
def face (p : Db (aln S M) K) (m : M) {T : Shape g}
    (s : (Duo S).Hom T) : ℝ :=
  p.ent (.single _ m) (s.compLeft g.Rep)

/-- Projection on first input certifies the graph property. -/
def IsGraph (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  p.rate A ≤ S.vol + err ∧ S.vol ≤ face p A fst + err

/-- Lower bound for map rank. -/
def Active (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  S.vol ≤ face p A snd + err

/-- a,b carry X into Y. -/
def Keeps (p : Db (aln S M) K) (err : ℝ) (X Y A B : M) : Prop :=
  (mask S).Echo p err X Y A B A A

/-- a + b = c. -/
def Adds (p : Db (aln S M) K) (err : ℝ) (A B C : M) : Prop :=
  (Lyric.add S).Echo p err A A A B C A

/-- s a = b t. Includes multiplying either side and commuting actions.
With s=id, t=0 tests missing path (a=0). -/
def Slides (p : Db (aln S M) K) (err : ℝ) (s t : S.Hom S) (A B : M) : Prop :=
  (slide s t).Echo p err A A A B A A

/-- c a = d b. -/
def Squares (p : Db (aln S M) K) (err : ℝ) (A B C D : M) : Prop :=
  (square S).Echo p err A A A B C D

end OAI.NumberTheory.EllipticRank.Arrow
