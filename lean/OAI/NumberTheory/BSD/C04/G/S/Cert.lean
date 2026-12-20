module

public import OAI.NumberTheory.BSD.C04.G.Planner.Address
public import OAI.NumberTheory.BSD.C04.G.P.Bin
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Round

open MeasureTheory HeckeWeil.M.Gauss
open scoped BigOperators

variable {b : GRW} (r : Round b)

structure Cert (j : r.J) (z : ℝ) where
  Leaf : Type
  Atom : Type
  [finLeaf : Fintype Leaf]
  [finAtom : Fintype Atom]

  /-- Model for atom exposures at each leaf. -/
  S : Model Atom
  fac : Atom → Fin r.copies
  addr : Leaf → Atom → r.Addr
  active : Leaf → Set Atom
  wt : Leaf → Atom → ℝ
  labels : Leaf → (i : Fin b.D) → r.Label i
  bin : Leaf → Fin r.n
  hit : Leaf → r.Grid
  event : Leaf → Set (Sample Atom)
  /-- Allow thinning the leaf mass for better control of the budget. -/
  prob : Leaf → ℝ

  valid l {a} : a ∈ active l → (addr l a).Valid
  order l {a d} : a ∈ active l → d ∈ active l → fac a = fac d → a ≠ d →
    (addr l a).Before (addr l d) ∨ (addr l d).Before (addr l a)
  var l {a} : a ∈ active l → S.c (coord a) (coord a) = r.vol (addr l a).cells / r.copies
  orth l {a d} : a ∈ active l → d ∈ active l → a ≠ d → S.c (coord a) (coord d) = 0
  wt_nonneg l a : 0 ≤ wt l a
  support l {a} : 0 < wt l a → a ∈ active l
  tracks l {a} : 0 < wt l a → (addr l a).Tracks (labels l)
  wt_le l {a} : 0 < wt l a → wt l a ≤ r.score j (bin l) (hit l) (addr l a).cells
  mean l : ∑ a, wt l a * r.vol (addr l a).cells = r.copies * r.mean j
  second l : ∑ a, wt l a ^ 2 * r.vol (addr l a).cells = r.copies * r.sd j ^ 2

  meas l : MeasurableSet[fields (active l)] (event l)
  prob_nonneg l : 0 ≤ prob l
  prob_le l : prob l ≤ S.P.real (event l)
  high l : ∀ ω ∈ event l, r.sd j * r.thresh z ≤ ∑ a, wt l a * ω a
  sep (s : Set Leaf) : s.Nontrivial → ∃ B : Set Leaf,
    (s ∩ B).Nonempty ∧ (s \ B).Nonempty ∧
    ∀ l ∈ s ∩ B, ∀ l' ∈ s \ B, ∀ ω ∈ event l, ∀ ω' ∈ event l',
      ∃ q : Leaf → Atom, (∀ x ∈ s, q x ∈ active x) ∧
        (∀ x ∈ s, ∀ y ∈ s, (fac (q x), addr x (q x)) = (fac (q y), addr y (q y))) ∧
        ω (q l) ≠ ω' (q l')

attribute [instance] Cert.finLeaf Cert.finAtom

namespace Cert
variable {r} {j : r.J} {z : ℝ} (c : r.Cert j z)

def p : ℝ := ∑ l, c.prob l

def Q (w : r.Credit) (l : c.Leaf) : ℝ :=
  (∑ a, c.wt l a * r.vol (c.addr l a).cells * w.rate (c.addr l a) b.D)
    / (r.copies * r.mean j)

/-- Mass and budget tests for the certificate, with allowed error. -/
structure Good (w : r.Credit) (err : ℝ) : Prop where
  nonneg : 0 ≤ err
  mass : r.a j 0 * Real.exp (-z) * (1 - err) ≤ c.p
  budget : ∑ l, c.prob l * c.Q w l ≤ c.p * (w.root + err)

end Cert

class Planner : Prop where
  plan {b : GRW} (r : Round b) (mom : ∀ j, r.Moments j)
      (w : r.Credit) (z : ℝ) (hz : Real.exp |z| ≤ r.k) :
    ∃ err : r.J → ℝ, (𝔼 j, err j) ≤ (r.k : ℝ) ^ (-0.1 : ℝ) ∧
      ∀ j, ∃ c : r.Cert j z, c.Good w (err j)

end OAI.NumberTheory.BSD.C04.G.Round
