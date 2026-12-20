module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Structural
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Variation
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Pattern

/-!
# The drawing on the ledger carpet

Blank symbols are neutral. Varying just the palette gives glides
by the uniform estimate; increasing the palette gives an integral
wire by graph testing. We use this in particular for place lines.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Shape.blank (X : Shape c) : c.studio.Obj :=
  Symbol.blank X

lemma Shape.blank_mul (h : X * Y = Z) : X.blank * Y.blank = Z.blank :=
  (Symbol.blank_mul X Y).trans (congrArg Symbol.blank h)

namespace Palette

def obj (p : Palette X) : c.studio.Obj :=
  Symbol.mk X p

def link (p q : Palette X) : c.studio.Hom (obj p) (obj q) :=
  Ribbon.unit X

lemma link_iso (p q : Palette X) : c.studio.IsIso (link p q) :=
  ⟨link q p,Ribbon.unit_comp _,Ribbon.unit_comp _⟩

def twin (p : Palette X) : Twin X.blank :=
  ⟨obj p,link 0 p,link_iso 0 p⟩

lemma twin_zero : twin (0 : Palette X) = Twin.same X.blank := rfl

lemma twin_eq (p : Palette X) (t : Twin X.blank) (h : t.B = obj p)
    (e : t.f = Ribbon.cast (show X = t.B.shape from congrArg Symbol.shape h.symm)) :
    twin p = t := by
  rcases t with ⟨b,f,_⟩
  change b = obj p at h
  subst b
  apply Twin.ext
  · rfl
  exact heq_of_eq (e.trans Ribbon.cast_rfl).symm

lemma twist_line (X : Shape c) (v : c.P) (t s : ℝ) :
    twin (line X v (t+s)) =
      Twin.twist (twin (line 1 v t)) (twin (line X v s)) := by
  have h : obj (line 1 v t) * obj (line X v s) = obj (line X v (t+s)) :=
    (congrArg obj (line_add 1 X v t s)).trans
      (congrArg (fun Y => obj (line Y v (t+s))) (one_mul X))
  apply twin_eq _ _ h
  dsimp only [Twin.twist]
  rw [Loom.transport]
  change Ribbon.comp (Ribbon.tensor (.unit 1) (.unit X)) (.cast (one_mul X).symm) =
    Ribbon.cast (one_mul X).symm
  rw [Ribbon.tensor_unit,Ribbon.unit_comp]

lemma plus_link (p q : Palette X) (r s : Palette Y) :
    c.studio.plusMap (link p q) (link r s) = link (pair p r) (pair q s) :=
  c.studio.plusMap_id (obj p) (obj r)

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

open Ledger

lemma glide (p q : Palette X) :
    ∃ k, c.carpet.Glide (link p q) k := by
  obtain ⟨k,h,u⟩ := uniform p q
  refine ⟨k,link_iso p q,h,fun H => ?_⟩
  have e : c.studio.whisker H (link p q) =
      link (tensor H.pal p) (tensor H.pal q) :=
    Ribbon.tensor_unit H.shape X
  rw [e]
  constructor
  · intro x
    change Reg (Ledger.map (.unit (H.shape * X)) x) ↔ Reg x
    rw [Ledger.map_unit]
  intro x y _ _
  change |(deg (tensor H.pal q) (Ledger.map (.unit (H.shape * X)) x) - _) -
    (deg (tensor H.pal q) (Ledger.map (.unit (H.shape * X)) y) - _)| ≤ _
  rw [Ledger.map_unit,Ledger.map_unit]
  exact u _ _ x y

lemma below {p q : Palette X} (h : p ≤ q) :
    Twin.Below c.carpet (twin p) (twin q) := by
  refine ⟨link p q,⟨Loom.reg_graph _,?_⟩,Ribbon.unit_comp _⟩
  exact (c.standard.id (obj p)).le.trans <|
    deg_mono (pair_mono (show p ≤ p from le_rfl) h) _

lemma cost (p : Palette X) (x : Ledger X) :
    c.carpet.deg (c.carpet.map (twin p).f x) = deg p x :=
  congrArg (deg p) (Ledger.map_unit x)

lemma diff (p : Palette X) (q : Palette Y) (x : Ledger (X.plus Y)) :
    Twin.diff c.carpet (twin p) (twin q) x = deg (pair p q) x - deg 0 x := by
  change deg (pair p q)
    (Ledger.map (c.studio.plusMap (link 0 p) (link 0 q)) x) - deg (pair 0 0) x = _
  rw [plus_link]
  change deg (pair p q) (Ledger.map (.unit (X.plus Y)) x) - _ = _
  rw [Ledger.map_unit,pair_zero]

lemma total_line (v : c.P) (t : ℝ) :
    c.carpet.total (obj (line 1 v t)) = c.ν v * t := by
  have h : len (⊤ : Ledger (1 : Shape c)) = 1 := c.carpet.rk_one
  have e := deg_line v t (⊤ : Ledger (1 : Shape c))
  rw [h,mul_one,clean_top.deg,sub_zero] at e
  exact e

lemma indep {v w : c.P} (h : v ≠ w) (t s : ℝ) (x : Ledger (X.plus Y)) :
    Twin.diff c.carpet (twin (line X v t)) (twin (line Y w s)) x =
      Twin.diff c.carpet (twin (line X v t)) (twin (line Y w 0)) x +
        Twin.diff c.carpet (twin (line X v 0)) (twin (line Y w s)) x := by
  rw [diff,diff,diff,line_zero,line_zero]
  exact indep_pair h t s x

end Palette

namespace Loom

open Palette Ledger

def Bare (A : c.studio.Obj) := ∃ X : Shape c, X.blank = A

lemma bare (X : Shape c) : Bare X.blank := ⟨X,rfl⟩

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

lemma neutral (X : Shape c) : c.carpet.Neutral X.blank where
  total := (clean_top (X := X)).deg
  nonpos := fun {_} _ => deg_nonpos _

lemma wires {A B : c.studio.Obj} (h : Bare A) (k : Bare B) (f : c.studio.Hom A B) :
    c.carpet.Integral f := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨Y,rfl⟩ := k
  refine ⟨reg_graph f,?_⟩
  rw [(neutral X).total]
  change 0 ≤ deg (Palette.pair (0 : Palette X) (0 : Palette Y)) _
  rw [pair_zero]
  exact (clean_graph f).deg.ge

lemma scale (c : Loom) (t : ℝ) (ht : 0 < t) :
    ∃ A B : c.studio.Obj, Bare A ∧ Bare B ∧ c.carpet.rk A = t ∧ A * B = 1 := by
  obtain ⟨a,b,e,w⟩ := c.g.scale t ht
  exact ⟨_,_,bare (Shape.dot a),bare (Shape.dot b),(rk_dot a).trans w,
    Shape.blank_mul (Shape.dot_mul e)⟩

variable [Stage.GridTheory]

lemma input (c : Loom) : c.carpet.Input Bare where
  toSym := c.sym
  toPure := c.isPure
  toGrid := c.grid
  reg_graph := reg_graph
  dense A := Ledger.dense (X := A.shape)
  one := bare 1
  mul := by
    rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    exact ⟨X*Y,(Shape.blank_mul rfl).symm⟩
  neutral := by rintro _ ⟨X,rfl⟩; exact neutral X
  vary A := ⟨_,bare A.shape,link A.pal 0,glide A.pal 0⟩

def drawing (c : Loom) : Drawing c.carpet c.ν where
  N := Bare
  input := c.input
  standard := c.standard
  wires := wires
  scale := c.scale
  sca B := Ribbon.scal B.shape
  sca_add _ _ _ := Ribbon.ext fun _ => add_smul ..
  sca_mul B x y := Ribbon.ext fun _ => by
    change (x*y) • _ = (x • (1 : Wire _ _ _)) * (y • (1 : Wire _ _ _))
    rw [mul_smul, Matrix.smul_mul, Matrix.one_mul]
  sca_one _ := Ribbon.ext fun _ => one_smul ..
  line v t := twin (line 1 v t)
  zero v := congrArg twin (line_zero 1 v)
  add := twist_line 1
  mono v _ _ h := below (line_mono 1 v h)
  total := total_line
  glide := by
    intro v w t s
    change ∃ k, c.carpet.Glide
      (c.studio.plusMap (link 0 (line 1 v t)) (link 0 (line 1 w s))) k
    rw [plus_link]
    exact glide _ _
  indep v w t s h {x} _ := indep (X := 1) (Y := 1) h t s x

lemma line_twist (X : Shape c) (v : c.P) (t : ℝ) :
    (c.drawing.line v t).twist (.same X.blank) = twin (line X v t) := by
  have h := twist_line X v t 0
  rw [line_zero,twin_zero,add_zero] at h
  exact h.symm

lemma form {p : Palette X} {v : c.P} {t : ℝ}
    (hl : 0 ≤ p) (hu : p ≤ line X v t) :
    ∃ k, Twin.Below c.carpet (.same X.blank) (twin p) ∧
      Twin.Below c.carpet (twin p) ((c.drawing.line v t).twist (.same X.blank)) ∧
      c.carpet.Glide (twin p).f k := by
  obtain ⟨k,h⟩ := glide 0 p
  rw [line_twist]
  exact ⟨k,below hl,below hu,h⟩

end Loom
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
