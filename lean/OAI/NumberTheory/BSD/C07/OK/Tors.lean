module

public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.AG.PMark.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Horiz

open Lit Filter RankCircuits.EC

/-- Torsion multiplier (at depth r and level D).
The construction is used for r nonnegative and P torsion; then the
power exponent is a multiple of the required period for sufficiently
divisible D. -/
def tors (E : Geo) (c : Color) (v : MarkRow) (P : Pt) (r : ℚ) (D : ℕ+) : MarkVal :=
  pmark E c v P (powerNat r D)

lemma eventually_pmarkPeriod_dvd {P : Pt} {r : ℚ}
    (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    ∀ᶠ D in dlarge, pmarkPeriod P ∣ powerNat r D :=
  eventually_powerNat_dvd hr (pmarkPeriod_pos hP)

lemma tors_zero (E : Geo) (c : Color) (v : MarkRow) (P : Pt) :
    tors E c v P 0 = 1 := by
  funext D; simp [tors]

class TorsAPI : Prop where
  supOrd_pmark_le (E w) {c v P n} (hv : AGRow false c v)
      (h : pmarkPeriod P ∣ n) :
    supOrd E (n • FMat.outer v) w (pmark E c v P n) ≤ (c.geo E).slack w ^ n
  ok_tors (E) {c v P r} (hv : AGRow false c v)
      (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    OK E (r • FMat.outer v) (tors E c v P r) ((r : ℝ) • logSlack (c.geo E))
  tors_power (E c v) {P r n}
      (h : pmarkPeriod P ∣ n) (hn : 0 < n) (hr : 0 ≤ r) :
    tors E c v P r =ᶠ[dlarge] power (pmark E c v P n) ↑(r / n : ℚ)
  tors_add (E c v) {P r s}
      (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tors E c v P (r+s) =ᶠ[dlarge] tors E c v P r * tors E c v P s
  tors_neg (E) {c v P r} (hv : RatRow c v)
      (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    tors E c (-v) (-P) r =ᶠ[dlarge] tors E c v P r
  pullM_tors (E P r) {c v} (hv : RatRow c v)
      {A} (ha : RatBlock A) (D) :
    pullM A (tors E c v P r D) = tors E c (A.vecMul v) P r D
  tors_origin (E) {c v r} (hv : RatRow c v) (hr : 0 ≤ r) :
    tors E c v 0 r =ᶠ[dlarge] power (rowZ E c v) r
  tors_axis_origin (E) (i : Axis) {r} (hr : 0 ≤ r) :
    tors E i.color i.row 0 r =ᶠ[dlarge] power (markZ E i) r
  tors_noBase (E c v) {P Q r s}
      (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
      (h : P ≠ Q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ D in dlarge, NoBase (tors E c v P r D) (tors E c v Q s D)

export TorsAPI (supOrd_pmark_le ok_tors tors_power tors_add tors_neg pullM_tors
  tors_origin tors_axis_origin tors_noBase)

lemma okAt_tors [TorsAPI] (E : Geo) {c v P} {r : ℚ}
    (hv : AGRow false c v) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r)
    {q : Option Nat.Primes} (h : ∀ p, q = some p → (c.geo E).Good p) :
    OKAt E q (r • FMat.outer v) (tors E c v P r) := by
  refine (ok_tors E hv hP hr).okAt ?_
  intro hq w hw
  cases q with
  | none => exact (hq rfl).elim
  | some p => simp [logSlack_good (h p rfl) hw]

end OAI.NumberTheory.BSD.Horiz
