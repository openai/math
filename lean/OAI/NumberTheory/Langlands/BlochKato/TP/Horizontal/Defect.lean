module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Needle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Windows
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Defect hypothesis on an edge

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function

section

open Fabric Scale

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {b : Dust F} {E : Set D} {r p q t : D} {J : Type} [Fintype J]

/-- Slot template. A challenge (root pivot minus row moved leaf pivots)
admits a raw representative of form g + w, with g global and w refundable
on the c cut. -/
def Patch (ok : b.Good E)
    (M : J → Op b.X b.X E r)
    (d : HZ) (g : F.W t)
    (u c : D) (x : b.X.W p) (y : J → b.X.W q) : Prop :=
  ∃ w : F.W (u-c),
  ∀ (h : t ≤ u) (hc : u-c ≤ u) (hp : p ≤ u) (hq : q+r ≤ u),
    (ok.win u).Rep d
      ((F.up E h).f (F.castZ E _ g).val + (F.up E hc).f (F.castZ E _ w).val)
      ((b.X.up E hp).f (b.X.castZ E _ x).val -
        ∑ j, ((M j).map hq).f (b.X.castZ E _ (y j)).val)

end

open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Fabric Scale Filter
variable {S : Finset (Place ℚ)} {aux : Place ℚ → Place ℚ} {x y : ℕ}
  {R : Type} [Ring R] {F : Fabric R (HD I K)} {b : Dust F} {E : Set (HD I K)}
  {J : Type} [Fintype J] {r : HD I K}

abbrev bank (S : Finset (Place ℚ)) (x y : ℕ) (H : HB I) : HD I K :=
  badge S x H + badge S y H

/-- Possible higher fees at v, before paying r. -/
def Branch (aux : Place ℚ → Place ℚ) (x y : ℕ)
    (A B : HB I) (D : HD I K) (v : Place ℚ) (u : HD I K) : Prop :=
  ∃ a b, A-1 ≤ a ∧ B-1 ≤ b ∧
    u = D + pun x (aux v) a + pun y (aux v) b

variable (ok : b.Good E) (M : J → Op b.X b.X E r)
    (nx : Needle b.X S aux x) (ny : J → Needle b.X S aux y)

def Patched (D : HD I K) (A B : HB I) : Prop :=
  ∃ d, Den d ∧ ∃ g : F.W (D+r),
    ∀ v ∈ S, ∃ u, Branch aux x y A B D v u ∧
      Patch ok M d g (u+r) (pun x v A)
        (nx.pivot v A) (fun j => (ny j).pivot v B)

/-- One global denominator and one global section work for all v ∈ S,
at testing depths much deeper than initial bank twist. -/
def Defect : Prop :=
  ∀ᶠ H : HB I in atTop, ∀ᶠ A : HB I in atTop, ∀ᶠ B : HB I in atTop,
    Patched ok M nx ny (bank S x y H) A B

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
