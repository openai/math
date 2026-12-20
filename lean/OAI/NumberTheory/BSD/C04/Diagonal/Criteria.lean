module

public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C04.Diagonal.Bound
public import OAI.NumberTheory.BSD.C04.Panel
public import OAI.NumberTheory.BSD.C04.Slot.Parts
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C07.Horiz.Unary

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

/-- Local properties at a spot, on labels in the corresponding field. -/
structure LocalInfo (S : ArithSys) {E : Geo} {F : Amb} [NumberField F]
    {p : Nat.Primes} (v : Spot F (some p)) (b : ℝ)
    (B : S.A.Bundle) (age : ℝ → B.DCut) (pkt tri : Algebraic E → ℝ → B.DCut) : Prop where
  /-- Age-packet compatibility. -/
  rigid {P : Algebraic E} (hP : (P : Pt) ∈ Defined E F) (d u t : ℝ) :
    (S.spot v).dspec t B (age u ⊔ pkt P d) =
      (S.spot v).dspec t B (age u) ⊔ (S.spot v).dspec t B (pkt P d)
  /-- Triangle transfer across contact. -/
  transfer {P Q : Algebraic E} (hP : (P : Pt) ∈ Defined E F) (hQ : (Q : Pt) ∈ Defined E F)
    (hc : 0 < contact E v.world P Q) {t t' : ℝ} (ht : 0 < t) (ht' : t < t') :
    let r := (t' - t) * contact E v.world P Q * b
    (S.spot v).dspec r B (tri P t) ≤ (S.spot v).dspec r B (tri Q t')

/-- One packet flag per label. Parameters after the base system & curve:
span `a`, lower and upper frequencies `b`, `c`, thickness `h`. -/
structure Palette (S : ArithSys) (E : Geo) (a b c h : ℝ) where
  b_pos : 0 < b
  b_le_c : b ≤ c
  h_pos : 0 < h
  bundle : S.A.Bundle
  panel : Panel bundle.DCut (Algebraic E)
  width : panel.width = a
  age : ℝ → bundle.DCut
  tri : Algebraic E → ℝ → bundle.DCut
  good_age (u) : bundle.DGood (age u)
  good_pkt (P d) : bundle.DGood (panel.pkt P d)
  good_tri (P t) : bundle.DGood (tri P t)
  mono_age : Monotone age
  age_zero : age 0 = ⊥
  age_h : age h = ⊤
  stable (u) : panel.Stable (age u)
  mono_tri (P) : Monotone (tri P)
  le_tri (P t) {u} (hu : u ∈ Set.Icc 0 h) : age u ⊓ panel.pkt P (t-u) ≤ tri P t
  tri_le (P t) {u} (hu : u ∈ Set.Icc 0 h) : tri P t ≤ age u ⊔ panel.pkt P (t-u)
  locals (F : Amb) [NumberField F] [IsGalois ℚ F] :
    ∀ᶠ p in cofinite, ∀ v : Spot F (some p), LocalInfo S v b bundle age panel.pkt tri
  fee (F : Amb) [NumberField F] [IsGalois ℚ F] {d} (hd : d ∈ Set.Ioo 0 a) :
    ∃ K, ∀ (P : Algebraic E), (P : Pt) ∈ Defined E F →
      bundle.fee (panel.pkt P d) ≤ c * a * height E P * len (panel.pkt P d) + K

abbrev Palette.pkt {S : ArithSys} {E : Geo} {a b c h : ℝ}
    (W : Palette S E a b c h) := W.panel.pkt

/-- Input for all boxes, vertical case. -/
structure Vertical (S : ArithSys) (E : Geo) (a : ℝ) where
  box (B : Box) : Palette S E a B.band.lower B.band.upper B.h
  rho : ℝ
  rank (B) : (box B).bundle.rank = rho * B.m
  len_age (B) {u} (hu : u ∈ Set.Icc 0 B.h) :
    len ((box B).age u) = (box B).bundle.rank * (u / B.h)
  shorter (B) {u} (hu : u ∈ Set.Ioc 0 B.h) :
    let C : Box := ⟨B.band, u, hu.1⟩
    ∃ f : (box B).bundle ⟶ᵦ (box C).bundle, ∀ P t,
      f.fiber.dmap ((box C).pkt P t) = (box B).age u ⊓ (box B).pkt P t
  parts (B) {s} (hs : Band.Parts s B.band.lo B.band.hi) :
    ∃ f : (i : s) → (box B).bundle ⟶ᵦ (box (B.onBand i)).bundle, ∀ P t,
      (box B).pkt P t = ⨆ i : s, (f i).fiber.dmap ((box (B.onBand i)).pkt P t)

class Criterion : Prop where
  bound {S : ArithSys} {E : Geo} {a : ℝ} (V : Vertical S E a) {C : ℚ} (hC : 0 < C) (B : Box) :
    Bound B a C (V.box B).age (V.box B).pkt (fun P => Horiz.pkt S.coord E C P)

end OAI.NumberTheory.BSD.Diagonal
