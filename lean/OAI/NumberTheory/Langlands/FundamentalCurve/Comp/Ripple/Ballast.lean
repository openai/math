module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Salvage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return

/-! Slot cost data for a common test application. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac

variable {B : Base} [Venue B] {X Y Z : B.R.Bundle}
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


lemma close_gap (p : Nat.Primes) (T) (X : B.R.Bundle) (x y ε) :
    CloseTo (B.prime p) T X x y ε ↔
      gap ((sounding B p T).sp X x) ((sounding B p T).sp X y) ≤
        ε*((sounding B p T).time * rk x) := by
  rw [CloseTo,Place.len,Place.len,Venue.weight,div_one,div_one]
  rw [←Span.size,gap,sub_mul,one_mul,sub_le_iff_le_add,sub_le_iff_le_add,add_comm]
  rfl

lemma wall (s : Span B) {e} (h : s.place.Mirror X Y e) (x y z) :
    let u := s.sp X x ⊓ s.sp X y
    let v := s.sp Y (e.hom.push x) ⊓ s.sp Y (e.hom.push y)
    rk u = rk v ∧ gap u (s.sp X z) = gap v (s.sp Y (e.hom.push z)) := by
  let g := h.printIso s.a s.b
  have r (u) : g.sub (s.sp X u) = s.sp Y (e.hom.push u) :=
    s.place.canSpec.mirror_sp _ _ h u

  have b (u) : rk (g.sub u) = rk u := B.R.deg_push_of_monic g.hom_monic u
  dsimp only
  simp only [←r,gap,←map_inf,b,and_self]

def bow : ℝ := 0.9999
def tip : ℝ := 1 / 10^80
def mainDepth (R : ℝ) := 1 / 10^13 * R
def voyage (R w : ℝ) := mainDepth R * w
def slack : ℝ := 1 / 10^27

variable {G : Type} [Finite G] (S : SectorRay B G) (p : Nat.Primes) (R c : ℝ)

local notation "M" => HB.E (H w)
local notation "N" => HB.twist (H w) S c
local notation "T" => voyage R w
local notation "s" => sounding B p T

structure Ballast (a : Canal X) (t : Till X)
    (Δ : (X.tensor (H w).E).Cut) : Prop where
  long : 0 < T
  mirror : (s).place.Mirror N M (.refl _)
  neutral : (N).Neutral
  rate : ScaleRate (X.tensor N) (bow*T)
  cheap : Net (X.tensor N) (bow*T) Δ (tip*T*(X.rank*w))
  slot : Net X (bow*T) ⊤ (tip*T*X.rank)
  clean : t.Clean
  sound : (s).sp X (a.row 1 buoy) ≤ t.toll s

variable {S p R c} {a : Canal X} {t : Till X} {Δ : (X.tensor (H w).E).Cut} {y : (H w).E.Cut}

namespace Ballast
variable (h : Ballast (H:=H) (w:=w) S p R c a t Δ)
  (u : Admissible (H w) S p R c y)

include h u

omit [Venue B] in
lemma rat : (M).Rational y := by
  obtain ⟨_,_,g⟩ := h.mirror.hom
  have := g.rational_push u.rational
  rwa [IsoA.refl_hom,Mor.aid_push] at this

lemma win :
    (1-bow)*(rk ((s).sp (X.tensor M) Δ ⊓ (s).sp (X.tensor M) (.tensor ⊤ y)) -
      T * rk (Δ ⊓ t.demand.tensor y)) ≤
      tip*T*(X.rank*w)+(tip*T*X.rank*rk y+slack*T*rk y*X.rank) +
        gap ((s).sp (X.tensor M) Δ ⊓ (s).sp (X.tensor M) (.tensor ⊤ y))
          ((s).sp (X.tensor M) (.tensor (a.row 1 buoy) ⊤)) := by
  have tm : (s).time = T := sounding_time _ h.long.le
  have i : Bill N y (slack*T*rk y) := by
    rw [show slack*T = 1/10^40*R*w by unfold slack voyage mainDepth; ring,Bill,←neg_mul]
    exact u.cheap
  have k := Till.prize s h.clean h.neutral (d:=bow) (a:=bow*T) (by rw [tm])
    (by norm_num [bow]) h.rate h.cheap h.slot i h.sound
  have g := wall s ((Place.Mirror.refl _ X).tensor h.mirror) Δ (.tensor ⊤ y)
    (.tensor (a.row 1 buoy) ⊤)
  simp only [IsoA.tensor,IsoA.refl_hom,tMap_aid] at g
  erw [Mor.aid_push,Mor.aid_push,Mor.aid_push] at g
  rwa [tm,g.1,g.2] at k

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ballast
