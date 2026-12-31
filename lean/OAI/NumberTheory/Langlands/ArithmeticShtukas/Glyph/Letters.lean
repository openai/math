module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lyre
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stroke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Cast
public import OAI.NumberTheory.Langlands.DG.Hub

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-!
# Slot typography

Envelope for rating a multipull stage and producing a Bill cast.
Γ (aperture evaluations) and plain criterion are left to the caller.
The Γ are *inputs* to these constructors; no restriction on how
built (not necessarily a passport by definition).
-/

@[expose] section

/-- Chamber coordinates of a solo price. Outside the safe chamber,
clamp to `I`; those prices on the color side are not significant. -/
def hue (F : Face) (t : ℍ) : Zone F :=
  if h : 1 ≤ t.im then ⟨fun _ => t, fun _ => h⟩
  else ⟨fun _ => I, fun _ => show 1 ≤ I.im from by simp⟩

lemma hue_safe {F : Face} {t : ℍ} (h : 1 ≤ t.im) :
    (hue F t).val = fun _ => (t : ℂ) := by
  simp [hue, h]

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L} {c : Cup r}

/-- One dial's aperture labels. -/
structure Letters (D : DGCat.{0}) where
  Coef : TriCat.{0}
  price : Price Coef
  eval : ℚ → D.Obj ⥤ Coef

/-- Default pin slot. -/
@[instance_reducible]
def pin (o : Dock w F L) (N : Letters o.D) : Bill.Base where
  C := o.D
  price t := o.price (fun _ => t)
  Coef := N.Coef
  Q := N.price
  Γ := N.eval

@[instance_reducible]
def color (c : Cup r) (M : Letters c.C) : RatSlot where
  Act := c.C.triCat
  P t := c.priceC (hue F t)
  Coef := M.Coef
  Q := M.price
  Γ := M.eval

/-- A two-panel label lot. Independent of stage and tandem. -/
structure Fonts (c : Cup r) where
  N : Letters r.o.D
  M : Letters c.C
  fiber : Bill.Index → (M.Coef ⥤ N.Coef)

abbrev Fonts.C (a : Fonts c) := color c a.M

/-- Multipull color stage. -/
abbrev Form (c : Cup r) := Hub c.u (fun _ => c.d)

/-- Tariff on a multipull color stage. -/
structure Binder (H : Form c) where
  pay : Zone F → Price H.cat.triCat
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable {H : Form c}

/-- Full assembled cast for a multipull color stage. -/
@[instance_reducible]
def Binder.cast (b : Binder H) (a : Fonts c)
    (l : Lyre p c) (s : Stroke S) (plain : H.cat.Obj → Prop) : Bill.Cast where
  base := pin r.o a.N
  C := a.C
  act := H.cat.triCat
  price t := b.pay (hue F t)
  left := H.p.h
  right i := (H.q i).h
  fiber := a.fiber
  plain := plain
  shift := l.tint s.l

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
