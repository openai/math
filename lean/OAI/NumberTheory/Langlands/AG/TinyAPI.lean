module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.Restrict
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Tiny perturbations

1. Lift an FG ideal from a reduced closed subspace to the whole
charted space. The lift can preserve finitely many equalities of
pullbacks, provided the reduction is also cut out set-theoretically
by an FG ideal satisfying these equalities.
2. A sharper version for an ideal given by a tuple of sections of a
collection of lines on the reduced special fibre of a parameter `t`. We obtain
`J` containing a tiny power of `t`, and ratios after any pullback
principalizing `J`. We don't need the lines to extend: those ratios are
given just on reduced special fibres.
We also have a version with `t` replaced by an ideal.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC Filter

variable {k : Type} [Field k] {X Y Z W : Space k}

namespace Tiny

/-- A presentation of a reduced closed subspace. -/
structure Center (S : Set X.Pt) (z : Z ⟶ X) : Prop where
  total : Charted X
  special : Charted Z
  closedImm : ClosedImm z
  range : Set.range (ptMap z) = S

/-- Simultaneous lifting in the ideal version. -/
structure Lift (I : QIdeal X) (z : Z ⟶ X) (K : QIdeal Z) (J : ℕ → QIdeal X) : Prop where
  fg (n) : (J n).FG
  le (n) : I ≤ J n
  pull (n) : (J n).pull z = K
  eq {U V : Space k} {f g : U ⟶ X} (fg : I.pull f = I.pull g)
    {v : V ⟶ U} (hv : Center (I.pull f).vanishing v)
    {F G : V ⟶ Z} (sf : F ≫ z = v ≫ f) (sg : G ≫ z = v ≫ g)
    (h : K.pull F = K.pull G) :
    ∀ᶠ n in atTop, (J n).pull f = (J n).pull g

variable {ι : Type}

structure Edge (I : QIdeal X) (z : Z ⟶ X)
    (L : ι → Line Z) (s : ∀ i, (L i).sheaf.Sec) where
  U : Space k
  f : U ⟶ X
  g : U ⟶ X
  fg : I.pull f = I.pull g
  V : Space k
  v : V ⟶ U
  hv : Center (I.pull f).vanishing v
  F : V ⟶ Z
  G : V ⟶ Z
  sf : F ≫ z = v ≫ f
  sg : G ≫ z = v ≫ g
  e (i) : ((L i).pull F).sheaf ≅ ((L i).pull G).sheaf
  eq (i) : ((s i).pull F).map (e i).hom = (s i).pull G

variable {I : QIdeal X} {z : Z ⟶ X} {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}

/-- A diagram to test equivariance of ratios, lifting an `Edge`.

Here `h : Y ⟶ X` is the model, `w : W ⟶ Y` its reduced special
fibre. Totals:
* `S ―u→ E.U ―f,g⇉ X`
* `S ―a,b⇉ Y ―h→ X`.
Likewise on spaces mapping to totals:
* `T ―u'→ E.V ―F,G⇉ Z`
* `T ―A,B⇉ W ―H→ Z`.
Finally `α` is the linearization of the stamp over S.
-/
structure Pair (E : Edge I z L s) (h : Y ⟶ X) (D : QIdeal.Stamp Y)
    (w : W ⟶ Y) (H : W ⟶ Z) where
  S : Space k
  charted : Charted S
  u : S ⟶ E.U
  dense : Dense (I.pull (u ≫ E.f)).good
  a : S ⟶ Y
  b : S ⟶ Y
  ah : a ≫ h = u ≫ E.f
  bh : b ≫ h = u ≫ E.g
  α : (D.L.pull a).sheaf ≅ (D.L.pull b).sheaf
  fac : α.hom ≫ (QC.pull b).map D.e = (QC.pull a).map D.e
  T : Space k
  i : T ⟶ S
  u' : T ⟶ E.V
  sq : u' ≫ E.v = i ≫ u
  A : T ⟶ W
  B : T ⟶ W
  Aw : A ≫ w = i ≫ a
  Bw : B ≫ w = i ≫ b
  AH : A ≫ H = u' ≫ E.F
  BH : B ≫ H = u' ≫ E.G

variable {h : Y ⟶ X} {D : QIdeal.Stamp Y} {w : W ⟶ Y} {H : W ⟶ Z}
variable {E : Edge I z L s}

noncomputable def Pair.iso (P : Pair E h D w H) (i : ι) :
    let M := ((L i).pull H).mul (D.L.pull w)
    (M.pull P.A).sheaf ≅ (M.pull P.B).sheaf :=
  tensorIso
    (pullEq P.AH (L i).sheaf ≪≫ (QC.pull P.u').mapIso (E.e i) ≪≫ pullEq P.BH.symm (L i).sheaf)
    (pullEq P.Aw D.L.sheaf ≪≫ (QC.pull P.i).mapIso P.α ≪≫ pullEq P.Bw.symm D.L.sheaf)

structure Residue (Φ : Set (Edge I z L s))
    (h : Y ⟶ X) (D : QIdeal.Stamp Y) (w : W ⟶ Y) (H : W ⟶ Z) where
  r : ∀ i, (((L i).pull H).mul (D.L.pull w)).sheaf.Sec
  good (i) {x : W.Pt} : ptMap H x ∉ (s i).zeroSet ↔
    ptMap w x ∉ D.sec.zeroSet ∧ x ∉ (r i).zeroSet
  eq {E : Edge I z L s} (hE : E ∈ Φ) (P : Pair E h D w H) (i) :
    ((r i).pull P.A).map (P.iso i).hom = (r i).pull P.B

structure GeneralRatio (Φ : Set (Edge I z L s)) (j : QIdeal X)
    (h : Y ⟶ X) (D : QIdeal.Stamp Y) (w : W ⟶ Y) (H : W ⟶ Z)
    extends Residue Φ h D w H where
  B : QIdeal Y
  fg : B.FG
  fac : j.pull h = D.ideal * B
  cover (x : W.Pt) : ptMap w x ∈ B.good ∨ ∃ i, x ∉ (r i).zeroSet

structure LiftTuple (Φ : Set (Edge I z L s)) (j J : QIdeal X) : Prop where
  small_fg : j.FG
  small_vanishing : j.vanishing = I.vanishing
  small_eq {E : Edge I z L s} (hE : E ∈ Φ) : j.pull E.f = j.pull E.g
  le : j ≤ J
  fg : J.FG
  pull : J.pull z = ⨆ i, (QIdeal.Stamp.ofSec (L i) (s i)).ideal
  vanishing : J.vanishing = ptMap z '' {x | ∀ i, x ∈ (s i).zeroSet}
  eq {E : Edge I z L s} (hE : E ∈ Φ) : J.pull E.f = J.pull E.g

structure GeneralClip (Φ : Set (Edge I z L s)) (j J : QIdeal X) : Prop
    extends LiftTuple Φ j J where
  ratio {Y W : Space k} {h : Y ⟶ X} (hd : Dense (I.pull h).good)
    {w : W ⟶ Y} (hw : Center (I.pull h).vanishing w)
    {H : W ⟶ Z} (sH : H ≫ z = w ≫ h)
    {D : QIdeal.Stamp Y} (hD : D.ideal = J.pull h) :
    Nonempty (GeneralRatio Φ j h D w H)

variable {t : (unit X).Sec}

structure Ratio (Φ : Set (Edge (QIdeal.spanOne t) z L s)) (j : (unit X).Sec)
    (h : Y ⟶ X) (D : QIdeal.Stamp Y) (w : W ⟶ Y) (H : W ⟶ Z)
    extends Residue Φ h D w H where
  c : D.L.sheaf.Sec
  fac : c.map D.e = j.pull h
  cover (x : W.Pt) : ptMap w x ∉ c.zeroSet ∨ ∃ i, x ∉ (r i).zeroSet

structure Clip (Φ : Set (Edge (QIdeal.spanOne t) z L s)) (n : ℕ) (j : (unit X).Sec)
    (J : QIdeal X) : Prop extends LiftTuple Φ (QIdeal.spanOne j) J where
  pow {R} (x : X R) : (j.eval x : R) ^ (ringChar k ^ n) = t.eval x
  ratio {Y W : Space k} {h : Y ⟶ X} (hd : Dense (t.pull h).zeroSetᶜ)
    {w : W ⟶ Y} (hw : Center (t.pull h).zeroSet w)
    {H : W ⟶ Z} (sH : H ≫ z = w ≫ h)
    {D : QIdeal.Stamp Y} (hD : D.ideal = J.pull h) :
    Nonempty (Ratio Φ j h D w H)

end Tiny

open Tiny

variable (k) in
class TinyAPI : Prop where
  lift {X Z : Space k} {I : QIdeal X} (hI : I.FG)
    {z : Z ⟶ X} (hz : Center I.vanishing z) {K : QIdeal Z} (hK : K.FG) :
    ∃ J, Lift I z K J
  general {X Z : Space k} {I : QIdeal X} (hI : I.FG)
    {z : Z ⟶ X} (hz : Center I.vanishing z)
    {ι : Type} [Finite ι] {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
    {Φ : Set (Edge I z L s)} (hΦ : Φ.Finite) :
    ∃ j J, GeneralClip Φ j J
  clip {X Z : Space k} {t : (unit X).Sec}
    {z : Z ⟶ X} (hz : Center t.zeroSet z)
    {ι : Type} [Finite ι] {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
    {Φ : Set (Edge (QIdeal.spanOne t) z L s)} (hΦ : Φ.Finite) :
    ∀ᶠ n in atTop, ∃ j J, Clip Φ n j J

end OAI.NumberTheory.Langlands.AG
