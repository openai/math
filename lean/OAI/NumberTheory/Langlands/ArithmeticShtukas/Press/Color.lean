module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Basic
public import OAI.NumberTheory.Langlands.Stock.Fuse
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Coloring

Add more active arrows to a plate. We close under compositions as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S} {Y : Type}
  {P : Plate K Y}

variable {R : Store} (P) (V : Stock K R)

/-- Color edges on a plate. -/
inductive Dye : Cell K Y → Cell K Y → Type
  | base {u v} (e : P.edge u v) : Dye u v
  | aux (y : Y) {X X'} (f : V.arr X X') : Dye ⟨y, X⟩ ⟨y, X'⟩
  | seq {u v w} (e : Dye u v) (d : Dye v w) : Dye u w

/-- Enlarged syntax with the same vertices. -/
abbrev Plate.color : Plate K Y := ⟨Dye P V⟩

def Plate.colorChain : (P.color V).Chain := ⟨Dye.seq⟩

variable {P V} {L : Type}

def Print.colorStroke (p : Print W P L) (σ : W.Fuse V) {u v} (e : Dye P V u v) (i : L) :
    V.arr (p.row u i) (p.row v i) :=
  match e with
  | .base g => σ.map (p.stroke g i)
  | .aux y f => V.A.wr f (p.page y i)
  | .seq g d => p.colorStroke σ g i ≫ₐ p.colorStroke σ d i

@[instance_reducible]
def Print.color (p : Print W P L) (σ : W.Fuse V) : Print V (P.color V) L where
  page := p.page
  stroke := p.colorStroke σ

@[instance_reducible]
def Print.Clock.color {p : Print W P L} {tick} (t : p.Clock tick) (σ : W.Fuse V) :
    (p.color σ).Clock tick where
  line := t.line

namespace Print

variable (p : Print W P L) (σ : W.Fuse V)

theorem stroke_base {u v} (e : P.edge u v) (i) :
    (p.color σ).stroke (.base e) i = σ.map (p.stroke e i) := by
  apply colorStroke.eq_1

theorem stroke_aux (y : Y) {X X'} (f : V.arr X X') (i) :
    (p.color σ).stroke (.aux y f) i = V.A.wr f ((p.color σ).page y i) := by
  apply colorStroke.eq_2

theorem stroke_seq {u v w} (e : Dye P V u v) (d : Dye P V v w) (i) :
    (p.color σ).stroke (.seq e d) i = (p.color σ).stroke e i ≫ₐ (p.color σ).stroke d i := by
  apply colorStroke.eq_3

theorem colorChain_clear [Preorder L] : (P.colorChain V).Clear (p.color σ) :=
  fun _ _ _ e d => Eventually.of_forall (p.stroke_seq σ e d)

end Print

namespace Staff

def colorMove (s : Staff W P) (m : S.Move) (n : R.Move)
    {u v} : Dye P V u v → Dye P V u v
  | .base e => .base (s.move m e)
  | .aux y f => .aux y (V.stored.move n f)
  | .seq e d => .seq (s.colorMove m n e) (s.colorMove m n d)

def colorLay (s : Staff W P) (A) {u v} :
    Dye P V u v → Dye P V (u.lay A) (v.lay A)
  | .base e => .base (s.lay A e)
  | .aux y f => .aux y (V.A.wl A f)
  | .seq e d => .seq (s.colorLay A e) (s.colorLay A d)

/-- Operations on the colored plate. -/
def color (s : Staff W P) (V : Stock K R) (base : R.Move → S.Move) :
    Staff V (P.color V) where
  emit := Dye.aux
  move n := s.colorMove (base n) n
  lay := s.colorLay

variable [Preorder L] {p : Print W P L} {s : Staff W P}

theorem Clear.colorMove (h : s.Clear p) (σ : W.Fuse V) {m : S.Move} {n : R.Move}
    (hσ : ∀ ⦃X X'⦄ (f : W.arr X X'), σ.map (W.stored.move m f) = V.stored.move n (σ.map f))
    {u v} (e : Dye P V u v) :
    ∀ᶠ i in atTop, (p.color σ).stroke (s.colorMove m n e) i =
      V.stored.move n ((p.color σ).stroke e i) := by
  induction e with
  | base e =>
    filter_upwards [h.move m e] with i hi
    rw [Staff.colorMove, Print.stroke_base, Print.stroke_base, hi, hσ]
  | aux y f =>
    filter_upwards with i
    rw [Staff.colorMove, Print.stroke_aux, Print.stroke_aux, Stored.move_wr]
  | seq e d he hd =>
    filter_upwards [he, hd] with i he hd
    rw [Staff.colorMove, Print.stroke_seq, Print.stroke_seq, he, hd, Stored.move_seq]

theorem Clear.colorLay (h : s.Clear p) (σ : W.Fuse V) (A) {u v} (e : Dye P V u v) :
    ∀ᶠ i in atTop, (p.color σ).stroke (s.colorLay A e) i ≫ₐ
        V.F.map ((p.color σ).flat A v i).hom =
      V.F.map ((p.color σ).flat A u i).hom ≫ₐ V.A.wl A ((p.color σ).stroke e i) := by
  induction e with
  | base e =>
    filter_upwards [h.lay A e] with i hi
    rw [Staff.colorLay, Print.stroke_base, Print.stroke_base, ← σ.passive, ← σ.passive,
      ← σ.map_wl, ← σ.map_seq, ← σ.map_seq]
    exact congrArg σ.map hi
  | aux y f =>
    filter_upwards with i
    rw [Staff.colorLay, Print.stroke_aux, Print.stroke_aux]
    exact V.A.w_assoc A f _
  | seq e d he hd =>
    filter_upwards [he, hd] with i he hd
    rw [Staff.colorLay, Print.stroke_seq, Print.stroke_seq, Mor.seq_assoc, hd,
      raₐ% he, Active.wl_seq]

theorem Clear.color (h : s.Clear p) (σ : W.Fuse V) {base : R.Move → S.Move}
    (hσ : ∀ n, ∀ ⦃X X'⦄ (f : W.arr X X'),
      σ.map (W.stored.move (base n) f) = V.stored.move n (σ.map f)) :
    (s.color V base).Clear (p.color σ) where
  emit y _ _ f := Eventually.of_forall (p.stroke_aux σ y f)
  move n _ _ e := h.colorMove σ (hσ n) e
  lay := h.colorLay σ

end Staff

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
