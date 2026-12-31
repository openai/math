module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track.Theater
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cabinet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation

import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens.ColLens

/-!
# Display

Contract for horizontal realization of models at a word via the Cabinet
and ports of a Spindle.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith Spindle
open scoped Ac

variable {I : Type} {U : UFrame I}
variable {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}]

open Var
variable {l : ALim U (fun _ => R) m} (r : Track l)

variable [R.NeutralTensor]
variable {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} (p : House l D v)

variable {M : ModeAlg} {w : Tree} {X : Clear U R}
variable {G : Ac.{0}} [Abel G] [Measured G]


/-- Amber from Clear to Raw at an evaluated word. -/
def amberLens (X : Clear U R) (w : Tree) :
    Lens (amber U R).toAF (w.eval X) (w.eval (amber U R X)) :=
  ⟨(w.tmap (amber U R) X).symm⟩

theorem cut_amberLens (c) (K) :
    ((amberLens X w).col c).cut K =
      (Spindle.compare X w c).inv.push ((amber U R).sub K) := by
  rw [Lens.cut, Lens.col_eq]
  rfl

section Preset

/-- Row placements. -/
structure Preset (D : R.wires.SubRightAct (TimeGroup H)) (X : Clear U R)
    (M : ModeAlg) (w : Tree) where
  phase : Phase M w
  x : w.channel → ℝ
  a : w.pos → Port D X

namespace Preset
variable (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat)
variable (t t' : Preset D X M w)

def hit : Ticket M w := .hit t.phase t.x

def fee := (wordPort w t.a).c

def Idle : Prop := ∀ i, t.a i = .idle D X

def Offer [TopologicalSpace H] : Prop :=
  ∀ i, k.Offer ρ (fun j => Phase.probe t.phase t.x (i,j)) (t.a i)

/-- Visibility comparison. -/
def Duo : Prop :=
  t.hit = t'.hit ∧
    ∀ i, k.Duo (fun j => Phase.probe t.phase t.x (i,j)) (t.a i) (t'.a i)

/-- Moved placements. -/
def Slide (ζ : Option (I → TimeGroup H)) : Prop :=
  ∀ i, t'.a i = (t.a i).run ζ

end Preset
end Preset

variable (S : Atelier G (Ticket M w))

/-- Display assignments: realize a model in trim with given framing via Clear. -/
structure Display (D : R.wires.SubRightAct (TimeGroup H)) (X : Clear U R)
    (g : AF G (Clear U R)) where
  reads (t : Preset D X M w) {Y B} (y : S.M Y) (i : Lens g Y B) (c : r.Visit B) : Prop

namespace Display
variable {r S}
variable {Z : G} {g : AF G (Clear U R)}
  (d : Display r S D X g) (z : S.M Z) (o : Lens g Z (w.eval X))

/-- Rules at one preset. -/
structure Plays (t : Preset D X M w) : Prop where
  valid : (wordPort w t.a).Valid
  root (a) : r.Fit p (wordPort w t.a) a → d.reads t z o a ∧ a.bundle.Neutral
  idle : t.Idle → ∀ {Y B} (y : S.M Y) (i : Lens g Y B) (c),
    r.Fit p (.idle D B) c → d.reads t y i c
  read {Y B} (y : S.M Y) (i : Lens g Y B) : ∃ c, d.reads t y i c
  iso {Y B B'} {y : S.M Y} {i : Lens g Y B} {i' : Lens g Y B'} {c : r.Visit B} {c' : r.Visit B'}
    (e : IsoA c.obj c'.obj) (h : d.reads t y i c) :
      c.send c' e.hom = (amber U R).map (i.send i' (aid _)) → d.reads t y i' c'
  plus {Y B Y' B'} {y : S.M Y} {y' : S.M Y'} {i : Lens g Y B} {i' : Lens g Y' B'} {c c'} :
    d.reads t y i c → d.reads t y' i' c' →
    d.reads t (S.plus y y') (i.plus i') (c.plus c')
  degree {Y B} {y : S.M Y} {i : Lens g Y B} {c} (h : d.reads t y i c) (V) (K) :
    c.lens.cut K = (amber U R).sub (i.cut V) → c.bundle.d K = S.d t.hit y V
  lift {Y B Y' B'} {y : S.M Y} {y' : S.M Y'} {i : Lens g Y B} {i' : Lens g Y' B'} {c c'} :
    d.reads t y i c → d.reads t y' i' c' →
    ∀ f, S.Good t.hit y y' f →
      ∃ u, c.send c' u = (amber U R).map (i.send i' f)

variable [TopologicalSpace H] [T.Coherent]

/-- Display kit. -/
structure Working (k : Cabinet D M X) (ρ : TimeGroup H → M.Mat) : Prop where
  plays {t : Preset D X M w} : t.Offer k ρ → d.Plays p z o t
  seat {t : Preset D X M w} (ht : t.Offer k ρ) {Y B} (y : S.M Y) (i : Lens g Y B) :
    ∃ a : Track.Seat D t.fee B, ∀ (ζ) (_ : Paced U ζ) (t' : Preset D X M w),
      t'.Offer k ρ → t.Slide t' ζ →
      ∃ c, r.Fit p (a.a.run ζ) c ∧ d.reads t' y i c
  visible {t t' : Preset D X M w} (ht : t.Offer k ρ) (ht' : t'.Offer k ρ) (pair : t.Duo k t')
      {Y B} {y : S.M Y} {i : Lens g Y B} {c c'} :
    d.reads t y i c → d.reads t' y i c' →
    Dense {u |
      let K := c.lens.cut (c.bundle.hn.gt u)
      K = c'.lens.cut (c'.bundle.hn.gt u) →
      Plain D K ∧
        (ClearCut K → ∀ b, (∀ V, S.d t.hit y V - u * rk V ≤ b) → c.bundle.dPlus u ≤ b)}

end Display
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
