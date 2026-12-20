module

public import OAI.NumberTheory.EllipticRank.ANG.Grazes
public import OAI.NumberTheory.EllipticRank.ANG.Mask.Source

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev space (t : Theater) := t.spaceAt zero_lt_one zero_lt_one

structure Flight (t : Theater) where
  Y : Sec t
  Z : Sec t
  rect : ∃ c w, Z.carrier = rect c w
  lower : t.eps ^ 100 ≤ Z.mass
  good : Huge.Good t.toDial Y Z

abbrev len (t : Theater) := Huge.l t.toDial

abbrev Src (t : Theater) := Huge.source t.toDial

def a (t : Theater) := (1 - t.s^20)*t.eps^6
def b (t : Theater) := (1 + t.s^20)*t.eps^6

def claim (t : Theater) :=
  (1 - t.s^10) * len t * (Src t).mass * Real.log 2

lemma lim (t : Theater) : (t.k : ℝ) ≤ t.s⁻¹^2 := by
  have l : 1/2 ≤ Real.log 2 := by lcash
  gpay t [width t, l]

lemma small (t : Theater) : (Nat.card t.Lane : ℝ) * t.k ≤ t.eps⁻¹^100 := by
  gpay geometry t [lim t, lanes t]

lemma a_pos (t : Theater) : 0 < a t := by
  gpay geometry t unfold [a]

lemma a_le (t : Theater) : a t ≤ b t := by
  unfold a b
  gcongr
  linarith only [show 0 ≤ t.s^20 by positivity]

lemma b_le (t : Theater) : b t ≤ t.eps := by
  gpay geometry t unfold [b]

lemma gap (t : Theater) : (b t - a t) * (2 * t.k) ≤ t.s^10 := by
  gpay geometry t [lim t,b_le t,a_pos t]

namespace Flight
variable (F : Flight t)

open Drum

abbrev problem := Huge.problem t.toDial F.Y F.Z

lemma ready : Drum.Ready F.problem t.k (a t) (b t) (t.eps⁻¹^100) (claim t) where
  cert := .inl F.good.act
  range := F.good.range
  a_pos := a_pos _
  a_le := a_le _
  b_le := by gpay geometry t [b_le t]
  narrow := by gpay geometry t [gap t]
  k_pos := NeZero.pos _

lemma grazes : Grazes (Src t) F.Y F.Z t.eps := by
  let x : Fin (len t) := 0
  let z : Fin (Huge.m t.toDial F.Z) := 0
  exact grazes_slice fun p m q n k e => (F.ready.range x (z,x) z rfl p m q n k e).2.trans (b_le _)

lemma fee (r : Shard) :
    ((xCap (space t) F.problem r.label t.Lane t.k -
        val (space t) r.label t.Lane t.k (a t) (b t) (claim t)) +
        3*(2*b t*xCap (space t) F.problem r.label t.Lane t.k)) ≤
      t.s^5 * (Nat.card r.label * len t) := by
  let X := xCap (space t) F.problem r.label t.Lane t.k
  let g := (b t - a t)*(2*t.k)
  have xeq : X = Nat.card r.label * Nat.card t.Lane * (t.k * Real.log 2)
      * (len t * (Src t).mass) := by
    have e : (∑ᶠ x, (F.problem.sx x).mass) = len t * (Src t).mass := by
      change (∑ᶠ _ : Fin (len t), (Src t).mass) = _
      rw [FSum.const,Nat.card_fin]
    unfold X xCap
    rw [e,show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num]
    ring
  have xnn : 0 ≤ X := by rw [xeq]; have := (Src t).mass_pos; positivity
  have eq : val (space t) r.label t.Lane t.k (a t) (b t) (claim t) =
      (1-g) * (1-t.s^10) * X := by
    rw [xeq]
    unfold g val claim
    rw [show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num]
    ring
  rw [eq]
  change X - _ + 3*(2*b t*X) ≤ _
  calc
    _ = (g + (1-g)*(t.s^10) + 6*b t) * X := by ring
    _ ≤ t.s^9 * X := mul_le_mul_of_nonneg_right (by
        have gnn : 0 ≤ g := mul_nonneg (sub_nonneg.mpr (a_le t)) (by positivity)
        gpay geometry t [show g ≤ t.s^10 from gap t, gnn, b_le t]) xnn
    _ ≤ _ := by
      rw [xeq]
      gpay t [lanes t, width t, (Src t).mass_pos, (Src t).mass_le]

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
