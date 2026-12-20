module

public import OAI.NumberTheory.BSD.C02.Entropy.Target
public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
public import OAI.NumberTheory.BSD.C02.Model.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

structure Stencil {s : Scale} {K : NF} (P : FullPages s.ent K) {v : K.Pl} (t : Tower v) where
  display {X : Coord s} {k} : t.Lat X k → P.Y (X.lab (Modulus.digit v.1 k)) v
  cut (D : ℝ) {X : Coord s} {k} :
    t.Lat X k → (P.L v D).Cut (X.lab (Modulus.digit v.1 k))
  display_anchor (X : Coord s) (k : ℕ) {h} (hh : 0 ≤ h) :
    display (t.anchor X k h) = anchor h
  display_shift {X : Coord s} {k} (U : t.Lat X k) {h} (hh : 0 ≤ h) :
    display (U.shift h) = shift (display U) h
  display_inf {X : Coord s} {k} (U V : t.Lat X k) :
    display (U ⊓ V) = display U ⊔ display V
  display_sup {X : Coord s} {k} (U V : t.Lat X k) :
    display (U ⊔ V) = display U ⊓ display V
  len_display {X : Coord s} {k} (U : t.Lat X k) :
    len (display U) = U.col
  loc_cut_eq (D) {X : Coord s} {k} (U : t.Lat X k) :
    P.loc (cut D U) = display U ⊓ anchor (max D 0)
  map_cut {X Y : Coord s} {k D} (hD : 0 ≤ D) (f : Tbl X Y ℤ)
      (U : t.Lat X k) (hu : t.anchor X k D ≤ U) :
    ((P.L v D).map (f.dmap (Modulus.digit v.1 k))).map (cut D U) =
      cut D (U.comap f)

namespace Stencil

variable {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}

/-- Image of a stencil cut on the label of another modulus, by digit readout. -/
def send (S : Stencil P t) (D : ℝ) (N : Modulus)
    {X : Coord s} {k} (U : t.Lat X k) : (P.L v D).Cut (X.lab N) :=
  ((P.L v D).map (X.read N (Modulus.digit v.1 k))).map (S.cut D U)

/-- The local specialization constraint on the generic answer to the target. -/
def Fits (S : Stencil P t) (T : Target K s) (N : Modulus)
    (x : P.G.Cut (T.lab N)) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ k, Enough v.1 k T.B D →
    S.send D N (t.slot T.le T.X k T.B {T.σ} D) ≤ P.spec v D x

end Stencil

structure Atlas (C : ℝ) (s : Scale) (K : NF) extends FullPages s.ent K where
  tower (v : K.Pl) : Tower v
  stencil (v : K.Pl) : Stencil toFullPages (tower v)
  packet (T : Target K s) (N : Modulus) (hw : T.B.h * Real.log 2 < N.w) :
    ∃ x : G.Cut (T.lab N), len x = T.mass ∧ cost x ≤ ↑(T.price C N.w) ∧
      ∀ v, (stencil v).Fits T N x

end OAI.NumberTheory.BSD.C02
