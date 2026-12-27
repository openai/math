module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.StrictDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Place


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P2 P3 P4 Mask Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev realAxes (A : Finset ℝ) := A.map realAxis

lemma zero_notMem_realAxes (A : Finset ℝ) : 0 ∉ realAxes A := by
  simp [realAxes, realAxis_ne]

structure Pixel (R : Realization) (A : Finset ℝ) (C : ℝ) where
  U : R.sat.C
  J : ℕ
  f : RealOp R U
  t : Test R (realAxes A) U
  thin : t.band.Thin (Real.exp (-J))
  agree : (R.sat.over U).map R.W.incl ≫ f.hom =
            t.nom ≫ (R.sat.over U).map R.W.incl
  tame (h : ℝ) : 0 ≤ h → ocost f (C*(1+J+h)) ≤ ENNReal.ofReal (Real.exp (-h))

namespace Pixel

variable {R : Realization} {A : Finset ℝ} {C : ℝ}

abbrev slope (x : Pixel R A C) := x.t.band.slope.lo

abbrev center (x : Pixel R A C) (i : ℝ) := (x.t.band.center (realAxis i)).l

structure Near (x : Pixel R A C) (p q : Place) : Prop where
  len : |q.len - x.slope * p.len| ≤ Real.exp (-x.J)
  left (i) : i ∈ A →
    |q.left i - (x.slope * p.left i + (1-x.slope) * x.center i)| ≤ Real.exp (-x.J)

structure Edge (R : Realization) (A : Finset ℝ) (C k : ℝ) where
  x : Pixel R A C
  p : Cab k
  q : Cab k
  near : x.Near p.val q.val

/-- All approximate contraction edges from pixel masks. -/
abbrev web (R : Realization) (A : Finset ℝ) (C k : ℝ) : Web R.sat (Cab k) where
  E := Edge R A C k
  p := Edge.p
  q := Edge.q
  U e := e.x.U
  J e := e.x.J

def cast (R : Realization) (A : Finset ℝ) (C k : ℝ) :
    (web R A C k).Cast R.W.arch where
  m e := e.x.f
  tame := by
    rw [weight_iff]
    refine ⟨Growth.const C * (1 + Growth.id), fun e h hh =>
      (ocost_mono _ ?_).trans (e.x.tame h (zero_le_one.trans hh))⟩
    simp
    have : 0 ≤ h := zero_le_one.trans hh
    rw [add_assoc, max_eq_right (by positivity)]
    gcongr
    exact le_abs_self _

end Pixel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
