module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Full


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

open BSD.P2
open Pole (H growth)

namespace Ori

variable (u : Ori)

/-- Upper bound for Taylor shift. -/
def basic (t : Qbar) : Pole := u.aperture • ((100 : ℝ) • H + (growth t)⁺)

open Classical in
/-- Same, capped at infinity by twice the modulus times the aperture. -/
def tiny (t : Qbar) : Pole :=
  if t = 0 then 0
  else u.aperture • Pole.map₂
    (fun a x => if a = 0 then x⁺ else min (100 + x⁺) (2 * Real.exp x))
    (by simp) H (growth t)

end Ori

/-- Finite-place proximity on common integrality locus, used in `saving_admits`. -/
def saving (t s : Qbar) : Pole :=
  Pole.map₂ (fun bad x => if bad = 0 then x else 0) (by simp)
    (H + (growth t)⁺ + (growth s)⁺) (growth (t-s))⁻

/-- Quantitative height and separation bounds. -/
structure Palette.Box {ι : Type*} (P : Palette Qbar ι) (p : Pole) : Prop where
  nonneg : 0 ≤ p
  high (i) : growth (P.center i) ≤ p
  low (i) (h : P.band.fst ≠ 0) : -growth (P.center i) ≤ p
  sep (i j) (h : i ≠ j) : -growth (P.center i - P.center j) ≤ p

variable {S : Type*} [Ring S]

structure Costs (O : Ops Qbar S) (Admits : S → Pole → Prop) : Prop where
  laws : O.Laws (· ≠ 0)
  full : O.Full
  term_admits {ι : Type} [Fintype ι] {P : Palette Qbar ι} {u : Ori} (h : P.Valid u)
      {p} (hp : P.Box p) (i) :
    Admits (P.term O u i) ((100 * u.aperture) • (H + p))
  proj_admits (u I) :
    Admits (O.proj u I) 0
  /-- Sharp estimate in terms of input and output frequency. -/
  sharp_admits {u : Ori} {I J t p} (hI : I ≤ u.span) (hJ : J ≤ u.span) (ht : t ≠ 0)
      (hp : ∀ i ∈ I, ∀ j ∈ J, (100 * u.aperture) • H + (i-j) • growth t ≤ p) :
    Admits (O.repl u t J * O.proj u I) p
  tay_admits (u t d) :
    Admits (O.tay u t d) (u.basic t)
  tiny_admits (u t d) :
    Admits (O.tay u t d) (u.tiny t)
  saving_admits (u t s e d) :
    Admits (O.tay u t e * (1 - O.tay u s d))
      (u.basic t + u.basic s - (u.clip d - u.clip e)⁺ • saving t s)
  repl_of_invalid {u t I} (h : ¬ (I ≤ u.span ∧ (I.fst = 0 ∨ t ≠ 0))) :
    O.repl u t I = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
