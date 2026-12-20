module

public import OAI.NumberTheory.BSD.C02.Entropy.Pages
public import OAI.NumberTheory.BSD.C04.Canon.CA

/-!
# Full pages

Pages of the entropy predicate category together with canonical arithmetic data on each
register, in the same units. The generic lattice for this data is by definition the generic
cuts; on the local side, cuts at each duration are identified with the interval in the
arithmetic data. See `FullPages.ca`.

No rescaling of rank is done: unit volume registers will occur directly by a suitable choice
of scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open ShaFiniteness HeckeWeil.Ent HeckeWeil.AR C04

structure FullPages (s : HeckeWeil.Ent.Scale) (K : NF) extends Pages s K.wt where
  Y (A : Reg s) (v : K.Pl) : Type 1
  [wbt : ∀ A v, WBT (Y A v)]
  R {A} (v : K.Pl) : F (G.Cut A) → Y A v
  h {A} : F (G.Cut A) → WithTop ℝ
  arith (A : Reg s) : Arithmetic K.wt (R (A := A)) h
  loc {A v d} : (L v d).Cut A → Y A v
  len_loc {A v d} (X : (L v d).Cut A) : len (loc X) = len X
  loc_le_loc {A v d} {X X' : (L v d).Cut A} : loc X ≤ loc X' ↔ X ≤ X'
  loc_inf {A v d} (X X' : (L v d).Cut A) : loc (X ⊓ X') = loc X ⊓ loc X'
  loc_sup {A v d} (X X' : (L v d).Cut A) : loc (X ⊔ X') = loc X ⊔ loc X'
  cap_loc {A v d} (X : (L v d).Cut A) : InCap 0 (max d 0) (loc X)
  exists_loc {A v} (d : ℝ) (x : Y A v) (hx : InCap 0 (max d 0) x) :
    ∃ X : (L v d).Cut A, loc X = x
  /-- Map action respects duration subquotients. -/
  map_suffix {A B v d e} (f : Value A B) (X : (L v d).Cut B)
      (X' : (L v e).Cut B) (t : ℝ) (ht : 0 ≤ t)
      (he : loc X ⊔ anchor t = shift (loc X') t) :
    loc (((L v d).map f).map X) ⊔ anchor t = shift (loc (((L v e).map f).map X')) t
  h_ind {A} (X : G.Cut A) : h (ind X) = cost X
  loc_spec_data {A} (v d) (X : G.Cut A) :
    loc (spec v d X) = specialize (R v) X d

attribute [instance] FullPages.wbt

namespace FullPages

variable {s : HeckeWeil.Ent.Scale} {K : NF} (P : FullPages s K) {A : Reg s}

/-- Canonical arithmetic on the page lattice. -/
abbrev ca (A : Reg s) : CA K where
  L := P.G.Cut A
  Y := P.Y A
  R := P.R
  h := P.h
  arith := P.arith A

theorem loc_spec (v d) (X : P.G.Cut A) :
    P.loc (P.spec v d X) = (P.ca A).spec v X d :=
  P.loc_spec_data ..

theorem ht_ca (X : P.G.Cut A) :
    (P.ca A).ht X = P.cost X :=
  P.h_ind X

end FullPages
end OAI.NumberTheory.BSD.C02
