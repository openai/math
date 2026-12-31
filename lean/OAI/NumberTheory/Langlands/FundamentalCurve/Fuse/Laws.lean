module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Maps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Laws of the thin fusion quotient

Interface `BridgeAPI`. Assumptions: two `Ready` tapes, i.e. valid, full, primes
available; dense ambient arithmetic. No existential closure.
Notation: A and B tape; X and Z slots; D and E tiny boxes (no smallness needed for
the statements, D for the construction with X and E for Z).
Both tapes have slots on `Box L`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}


variable (A B : Tape P L)

structure Ready : Prop where
  valid : A.Valid
  full : A.Full
  uses : A.uses = Set.univ

/-- Mass multiplier for the fusion with D. -/
abbrev m (D : Box L) := B.mult * D.mass

/-- The B-box Z receives X with margin for D. -/
structure Margin (X D Z : Box L) : Prop where
  lo : Z.band.lo ≤ D.band.lo + X.band.lo
  hi : D.band.hi + X.band.hi ≤ Z.band.hi
  age : D.age + X.age / D.band.lower < Z.age

theorem Margin.shift_le {X D Z : Box L} (h : Margin X D Z)
    {z : ℝ} (h₁ : X.band.lo ≤ z) (h₂ : z ≤ X.band.hi) : D.shift z ≤ Z := by
  exact ⟨⟨h.lo.trans (add_le_add le_rfl h₁), (add_le_add le_rfl h₂).trans h.hi⟩,
    (le_add_of_nonneg_right (div_pos X.pos D.band.lower_pos).le).trans h.age.le⟩


/-- Dual of D dominated by E. -/
structure DualLe (D E : Box L) : Prop where
  lo : E.band.lo ≤ -D.band.hi
  hi : -D.band.lo ≤ E.band.hi
  age : D.age * D.band.upper ≤ E.age

/-- Base laws about Q. -/
structure SheetLaws (D : Box L) : Prop where
  q_epi (X u) {v} (hv : D.mass < v) : (q A B D X u v).Epic
  rank (X u) {v} (hv : D.mass < v) :
    (Q A B D X u v).rank = m B D * (A.S X u).rank
  deg (X u) {v} (hv : D.mass < v) :
    (Q A B D X u v).deg =
      m B D * (A.S X u).deg + A.mult * X.moment * (B.S D v).deg

  q_res {X Y} (h : Y ≤ X) (u) {v} (hv : D.mass < v) :
    q A B D X u v ≫ₐ res A B D X Y u v =
      (B.T v).obj ◁ₐ A.res X Y u ≫ₐ q A B D Y u v
  q_cross {p j X Y a b} (h : Cross p j X Y a b) (u) {v} (hv : D.mass < v) :
    (P.reduce p a b).map (q A B D X u v) ≫ₐ cross A B D p X Y u v a b =
      (A.amplify (B.T v)).cross p X Y u a b ≫ₐ (P.reduce p a b).map (q A B D Y u v)

  q_radA (p X) {u u' v} (h : u ≤ u') (hv : D.mass < v) :
    q A B D X u v ≫ₐ radA A B D p X u u' v =
      (B.T v).obj ◁ₐ A.radS p X u u' ≫ₐ q A B D X u' v
  q_radB (p X u) {v v'} (hv : D.mass < v) (h : v ≤ v') :
    q A B D X u v ≫ₐ radB A B D p X u v v' =
      B.radT p v v' ▷ₐ (A.S X u).obj ≫ₐ q A B D X u v'
  radA_iso (p X) {u u' v} (h : u ≤ u') (hv : D.mass < v) :
    (radAG A B D p X u u' v).IsIso
  radB_iso (p X u) {v v'} (hv : D.mass < v) (h : v ≤ v') :
    (radBG A B D p X u v v').IsIso

structure WindowLaws (D : Box L) : Prop where
  radA_win {p r} (hne : p ≠ r) {a b} (hab : a ≤ b) (X) {u u' v}
      (h : u ≤ u') (hv : D.mass < v) :
    ((P.reduce p a b).map (radA A B D r X u u' v)).IsIso
  radB_win {p r} (hne : p ≠ r) {a b} (hab : a ≤ b) (X u) {v v'}
      (hv : D.mass < v) (h : v ≤ v') :
    ((P.reduce p a b).map (radB A B D r X u v v')).IsIso

structure MixLaws (D : Box L) : Prop where
  ev_mix {X Z} (h : Margin X D Z) (u) {v} (hv : D.mass < v) :
    B.ev Z v ▷ₐ (A.S X u).obj ≫ₐ mix A B D X Z u v = q A B D X u v
  mix_radA {X Z} (h : Margin X D Z) (p) {u u' v}
      (h' : u ≤ u') (hv : D.mass < v) :
    mix A B D X Z u v ≫ₐ radA A B D p X u u' v =
      (B.S Z v).obj ◁ₐ A.radS p X u u' ≫ₐ mix A B D X Z u' v
  mix_radB {X Z} (h : Margin X D Z) (p u) {v v'}
      (hv : D.mass < v) (h' : v ≤ v') :
    mix A B D X Z u v ≫ₐ radB A B D p X u v v' =
      B.radS p Z v v' ▷ₐ (A.S X u).obj ≫ₐ mix A B D X Z u v'

structure TrLaws (D E : Box L) : Prop where
  q_tr {X Z} (h : Margin X D Z) {u v} (hu : E.mass < u) (hv : D.mass < v) :
    q B A E Z v u ≫ₐ tr A B D E X Z u v =
      (tBraid ..).hom ≫ₐ (B.S Z v).obj ◁ₐ A.ev X u ≫ₐ mix A B D X Z u v
  trG_epi {X Z} (h : Margin X D Z) {u v} (hu : E.mass < u) (hv : D.mass < v) :
    (trG A B D E X Z u v).Epic

  tr_radA {X Z} (h : Margin X D Z) (p) {u u' v}
      (hu : E.mass < u) (h' : u ≤ u') (hv : D.mass < v) :
    tr A B D E X Z u v ≫ₐ radA A B D p X u u' v =
      radB B A E p Z v u u' ≫ₐ tr A B D E X Z u' v
  tr_radB {X Z} (h : Margin X D Z) (p) {u v v'}
      (hu : E.mass < u) (hv : D.mass < v) (h' : v ≤ v') :
    tr A B D E X Z u v ≫ₐ radB A B D p X u v v' =
      radA B A E p Z v v' u ≫ₐ tr A B D E X Z u v'
  tr_res {X Y Z W} (h : Margin X D Z) (h' : Margin Y D W)
      (hX : Y ≤ X) (hZ : W ≤ Z) {u v} (hu : E.mass < u) (hv : D.mass < v) :
    tr A B D E X Z u v ≫ₐ res A B D X Y u v =
      res B A E Z W v u ≫ₐ tr A B D E Y W u v
  tr_cross {X Y Z W} (h : Margin X D Z) (h' : Margin Y D W)
      {p j k a b} (hX : Cross p j X Y a b) (hZ : Cross p k Z W a b)
      {u v} (hu : E.mass < u) (hv : D.mass < v) :
    (P.reduce p a b).map (tr A B D E X Z u v) ≫ₐ cross A B D p X Y u v a b =
      cross B A E p Z W v u a b ≫ₐ (P.reduce p a b).map (tr A B D E Y W u v)


class BridgeAPI : Prop where
  sheet {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ D, SheetLaws A B D
  win {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ D, WindowLaws A B D
  mix {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ D, MixLaws A B D
  tr {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B → ∀ {D E}, DualLe D E → TrLaws A B D E

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
