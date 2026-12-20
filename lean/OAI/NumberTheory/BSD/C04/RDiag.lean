module
public import OAI.NumberTheory.BSD.C04.BDiag
public import OAI.NumberTheory.BSD.C04.Box

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

structure RadEdge (pr : Set Nat.Primes) (a b : ℝ) where
  p : pr
  le : a ≤ b

abbrev RadDiag (A : AC) (pr : Set Nat.Primes) := BDiag A (RadEdge pr)

structure RV where
  row : Option Box
  w : ℝ

abbrev RV.tape (w : ℝ) : RV := ⟨none, w⟩
abbrev RV.slot (B : Box) (w : ℝ) : RV := ⟨some B, w⟩

/-- Expected rank at multiplier one. -/
def RV.mass : RV → ℝ
  | ⟨none, w⟩ => max w 0
  | ⟨some B, _⟩ => B.m

inductive REdge (pr : Set Nat.Primes) : RV → RV → Type
  | rad (row : Option Box) {a b : ℝ} (e : RadEdge pr a b) : REdge pr ⟨row,a⟩ ⟨row,b⟩
  | eval (B : Box) (w : ℝ) : REdge pr (.tape w) (.slot B w)
  | res {B C : Box} (h : C ≤ B) (w : ℝ) : REdge pr (.slot B w) (.slot C w)

abbrev RDiag (A : AC) (pr : Set Nat.Primes) := BDiag A (REdge pr)

variable {A : AC} {pr : Set Nat.Primes}

@[implicit_reducible]
def RadDiag.mk (T : ℝ → A.Bundle)
    (rad : pr → ∀ {a b}, a ≤ b → T a ⟶ᵦ T b) : RadDiag A pr where
  obj := T
  map e := rad e.p e.le

namespace BDiag

abbrev rad (T : RadDiag A pr) (p : pr) {a b : ℝ} (h : a ≤ b) :
    T.obj a ⟶ᵦ T.obj b := T.map ⟨p, h⟩

def Hom.ofRad {T S : RadDiag A pr}
    (app : ∀ w, T.obj w ⟶ᵦ S.obj w)
    (comm : ∀ p {a b} (h : a ≤ b), app b ∘ᵦ T.rad p h = S.rad p h ∘ᵦ app a) :
    T ⟶ᴰ S where
  app := app
  natural e := comm e.p e.le

theorem Hom.natural_rad {T S : RadDiag A pr} (f : T ⟶ᴰ S) (p : pr) {a b} (h : a ≤ b) :
    f.app b ∘ᵦ T.rad p h = S.rad p h ∘ᵦ f.app a :=
  f.natural _

variable (X : RDiag A pr)

abbrev tape (w : ℝ) := X.obj (.tape w)
abbrev slot (B : Box) (w : ℝ) := X.obj (.slot B w)
abbrev eval (B : Box) (w : ℝ) : X.tape w ⟶ᵦ X.slot B w := X.map (.eval B w)
abbrev res {B C : Box} (h : C ≤ B) (w : ℝ) : X.slot B w ⟶ᵦ X.slot C w :=
  X.map (.res h w)

abbrev trad (p : pr) {a b} (h : a ≤ b) : X.tape a ⟶ᵦ X.tape b :=
  X.map (.rad none ⟨p, h⟩)
abbrev srad (B : Box) (p : pr) {a b} (h : a ≤ b) : X.slot B a ⟶ᵦ X.slot B b :=
  X.map (.rad (some B) ⟨p, h⟩)

abbrev row (r : Option Box) : RadDiag A pr where
  obj w := X.obj ⟨r, w⟩
  map e := X.map (.rad r e)

abbrev tapeRad := X.row none
abbrev slotRad (B : Box) := X.row (some B)

/-- The multiplier. -/
def rho : ℝ := (X.tape 1).rank

theorem rho_nonneg : 0 ≤ X.rho := (X.tape 1).rank_nonneg

end BDiag

/-- Constructor taking the tape and slot rows, evaluations and restrictions. -/
@[implicit_reducible]
def RDiag.mk (T : RadDiag A pr) (S : Box → RadDiag A pr)
    (eval : ∀ B w, T.obj w ⟶ᵦ (S B).obj w)
    (res : ∀ {B C : Box}, C ≤ B → ∀ w, (S B).obj w ⟶ᵦ (S C).obj w) :
    RDiag A pr where
  obj i := (i.row.elim T S).obj i.w
  map
    | .rad r e => (r.elim T S).map e
    | .eval B w => eval B w
    | .res h w => res h w

namespace BDiag

variable {X Y : RDiag A pr}

namespace Hom

variable (f : X ⟶ᴰ Y)

abbrev tape (w : ℝ) : X.tape w ⟶ᵦ Y.tape w := f.app (.tape w)

abbrev slot (B : Box) (w : ℝ) : X.slot B w ⟶ᵦ Y.slot B w := f.app (.slot B w)

theorem natural_eval (B : Box) (w : ℝ) :
    f.slot B w ∘ᵦ X.eval B w = Y.eval B w ∘ᵦ f.tape w :=
  f.natural _

theorem natural_res {B C : Box} (h : C ≤ B) (w : ℝ) :
    f.slot C w ∘ᵦ X.res h w = Y.res h w ∘ᵦ f.slot B w :=
  f.natural _

theorem natural_trad (p : pr) {a b} (h : a ≤ b) :
    f.tape b ∘ᵦ X.trad p h = Y.trad p h ∘ᵦ f.tape a :=
  f.natural _

theorem natural_srad (B : Box) (p : pr) {a b} (h : a ≤ b) :
    f.slot B b ∘ᵦ X.srad B p h = Y.srad B p h ∘ᵦ f.slot B a :=
  f.natural _

abbrev row (r : Option Box) : X.row r ⟶ᴰ Y.row r where
  app w := f.app ⟨r, w⟩
  natural e := f.natural (.rad r e)

abbrev tapeRad : X.tapeRad ⟶ᴰ Y.tapeRad := f.row none
abbrev slotRad (B : Box) : X.slotRad B ⟶ᴰ Y.slotRad B := f.row (some B)

def ofRows (t : X.tapeRad ⟶ᴰ Y.tapeRad) (s : ∀ B, X.slotRad B ⟶ᴰ Y.slotRad B)
    (ev : ∀ B w, (s B).app w ∘ᵦ X.eval B w = Y.eval B w ∘ᵦ t.app w)
    (res : ∀ {B C : Box} (h : C ≤ B) w,
      (s C).app w ∘ᵦ X.res h w = Y.res h w ∘ᵦ (s B).app w) :
    X ⟶ᴰ Y where
  app
    | ⟨none,w⟩ => t.app w
    | ⟨some B,w⟩ => (s B).app w
  natural
    | .rad none e => t.natural e
    | .rad (some B) e => (s B).natural e
    | .eval B w => ev B w
    | .res h w => res h w

theorem ext_rows (g : X ⟶ᴰ Y) (ht : ∀ w, f.tape w = g.tape w)
    (hs : ∀ B w, f.slot B w = g.slot B w) : f = g := by
  ext1 ⟨_ | B,w⟩
  · exact ht w
  · exact hs B w

end Hom

namespace Iso

variable (e : X ≅ᴰ Y)

abbrev tape (w : ℝ) : X.tape w ≅ᵦ Y.tape w := e.app (.tape w)
abbrev slot (B : Box) (w : ℝ) : X.slot B w ≅ᵦ Y.slot B w := e.app (.slot B w)

abbrev row (r : Option Box) : X.row r ≅ᴰ Y.row r where
  app w := e.app ⟨r, w⟩
  natural a := e.natural (.rad r a)

abbrev tapeRad : X.tapeRad ≅ᴰ Y.tapeRad := e.row none
abbrev slotRad (B : Box) : X.slotRad B ≅ᴰ Y.slotRad B := e.row (some B)

theorem rho_eq (e : X ≅ᴰ Y) : X.rho = Y.rho := (e.tape 1).rank_eq

end Iso
end BDiag
end OAI.NumberTheory.BSD
