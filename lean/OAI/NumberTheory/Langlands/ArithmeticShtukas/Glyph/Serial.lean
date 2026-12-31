module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Letters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Partner
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.BoardGoal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Fee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Armament
public import OAI.NumberTheory.Langlands.Price.HalfComplete
import OAI.NumberTheory.Langlands.Price.Scale

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-!
# Typeface credentials

A binder is **luminous** at a pair of fonts if our typography is
eligible: the cast and partner are equipped for the stitch protocol,
and there is an extension of arbitrary sound readings preserving all
payouts along pin identifications.

This module defines these outputs. External strategies may seek
further premises (not part of luminous).
-/

@[expose] section

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L} {c : Cup r}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

lemma Fonts.seat (a : Fonts c) (t : ℍ) : c.Seat (a.C.P t) :=
  ⟨hue F t, 1, one_pos, 0, Price.scale_one _ |>.symm⟩

/-- Replay partner, with literal operation from the specified Reel. -/
@[instance_reducible]
def Fonts.mate (a : Fonts c) (l : Lyre p c) (s : Stroke S) (h : l.Tuned)
    (f : ℝ) : Partner a.C f :=
  partner a.C f (len _) l.reels (s.tandem U p.κ)
    (h.projects (a.seat I) _).toPreserves

def Turnkey (p : SSP.Prize Λ g base core) (s : Stroke S) : Prop :=
  ∃ e : Stock.Exterior (warehouse p), e.pair = s.tandem U p.κ

/-- Universal validity of all bounded charge readings on a partner. -/
def Audited {X : RatSlot} {f} (P : Partner X f) : Prop :=
  ∀ {q k}, 0 ≤ k → IsCharge q → (∀ u, |q u| ≤ k * (X.P I).mass u) → P.Good q k

/-- Type matching across pay sources. -/
def Copies (c : Cup r) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E →ₗ[ℝ] (r.o.D.Obj → ℝ)) (f : Bill.Index → E →ₗ[ℝ] (c.C.Obj → ℝ)) : Prop :=
  ∀ i u X Y, ((c.u i).ob X ≅ c.d.ob Y) → f i u X = v u Y

variable {H : Form c}

/-- Slot-wide fee properties on a binder. -/
structure Binder.Embossed (b : Binder H) : Prop where
  left (t) : (b.pay t).Display (c.priceC t) H.p.h
  right (t : Zone F) (i) : (b.pay t).Display (r.o.price t) (H.q i).h
  direct (t) : (b.pay t).DirectComplete

/-- A stage capable of taking any plain class and label-grid.
All appearances of `mate` use the same Reel; applies at any floor.
Marker property `Copies` is for subsequently detecting gaps. -/
structure Binder.Luminous (b : Binder H) (a : Fonts c)
    (l : Lyre p c) (s : Stroke S) : Prop extends b.Embossed where
  tuned : l.Tuned
  bright (plain) : (b.cast a l s plain).Bright
  light {G} : LensLaw G a.C → ∀ plain, (b.cast a l s plain).Light G
  extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E →ₗ[ℝ] (r.o.D.Obj → ℝ)} : Bill.Sound ((pin r.o a.N).slot.P I) v →
    ∃ f, Copies c v f ∧ ∀ plain, Bill.Paid (b.cast a l s plain) v f
  rect f : (a.mate l s tuned f).Rectangular
  audit f : Audited (a.mate l s tuned f)
  pair f : Turnkey p s → (a.mate l s tuned f).duo.Pairable
  armed f : Arch.Quarry x → (a.mate l s tuned f).Armed

/-- Required credentials on fonts (separate from any slot-specific
properties e.g. lens laws). -/
structure Fonts.Fonted (a : Fonts c) : Prop where
  fiber i : a.M.price.Display a.N.price (a.fiber i)
  coals (k : ℝ) : Bill.Netted a.M.price (Coals a.C k)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
