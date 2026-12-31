module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap

/-!
# Algebra with two completions

Interface (`SeamAPI`, usually used alongside `BaseAPI`, `RoughAPI`).
The lowering rules needing principal symbols are separate. See
`Paired`, `OppErr`, `SeamErr`, `Sewn`. This calculus is used to implement
ideas of ADS.

An operator may have useful commutator structure for wall-tangent
fields but not for general fields. It can be useful to track also
two "smooth completions", one for each side, with errors measured by
powers of z and an order offset. We treat such tagging syntactically:
even priors like principal cancellation can then be checked on smooth
operators. The algebra helps manage the errors in long expressions
and get precise matching at the wall.

Parts:
* Side multiplication (`sidePower`; true is plus).
* Algebra for `OppErr`, `SeamErr`, `Paired`, `Sewn`.
* Sharp wall crossing (`Rough.cross`, `OppErr.on_side`).
* Mirror, antipode, conjugation. Careful: `Paired.opposite` is
  taken (agreement to opposite-side errors), so for Paired and Sewn
  the antipode lemma is called `antipode`; otherwise `opposite`.

`charge`: adjusts cost and order (not depth). Key for Paired and
Sewn is the actual operator, not the completions; can for example try
`apply Exists.intro; charge [h,g]` to synthesize completions of a product
from its factors. Where there are multiple obvious choices such as
smooth multiplications where just one factor is an error, use explicit
lemmas or hints.

When doing induction on error terms use an unexpanded index variable;
for example `change SeamErr b A m (@X) at h` before `induction h`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge

open Micro Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff

sb_fix_matrix

/-! ## The wall powers -/

open Classical in
def sidePowerFn (s : Bool) (k : ℕ) (q : ESU) : ℂ :=
  if onSide s q then (ESU.z q : ℂ) ^ k else 0

theorem sidePower_eq {I : Type} [Period] (s : Bool) (k : ℕ) :
    sidePower (I := I) s k = scalarOp (sidePowerFn s k) := rfl

class SeamCore.Powers : Prop where
  measurableSet_onSide (s : Bool) : MeasurableSet {p | onSide s p}
  measurable_sidePowerFn (s : Bool) (k : ℕ) : Measurable (sidePowerFn s k)
  per_sidePowerFn [Period] (s : Bool) (k : ℕ) : Per (sidePowerFn s k)
  norm_sidePowerFn_le (s : Bool) (k : ℕ) (p : ESU) : ‖sidePowerFn s k p‖ ≤ 1
  memLp_sidePowerFn [Period] (s : Bool) (k : ℕ) {p : ENNReal} : MemLp (sidePowerFn s k) p cylVol

  dag_wallOp [Period] {I : Type} [Fintype I] : (wallOp (I := I))† = wallOp
  wallOp_pow [Period] {I : Type} [Fintype I] (k : ℕ) :
      (wallOp (I := I)) ^ k = scalarOp (fun q => (ESU.z q : ℂ) ^ k)
  dag_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      (sidePower (I := I) s k)† = sidePower s k
  sidePower_sum [Period] {I : Type} [Fintype I] (k : ℕ) :
      sidePower true k + sidePower false k = (wallOp (I := I)) ^ k
  sidePower_sum_zero [Period] {I : Type} [Fintype I] :
      sidePower (I := I) true 0 + sidePower false 0 = 1
  sidePower_mul [Period] {I : Type} [Fintype I] (s : Bool) (k l : ℕ) :
      sidePower (I := I) s k ⊚ sidePower s l = sidePower s (k + l)
  sidePower_mul_not [Period] {I : Type} [Fintype I] (s : Bool) (k l : ℕ) :
      sidePower (I := I) s k ⊚ sidePower (!s) l = 0
  wallOp_pow_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k l : ℕ) :
      (wallOp (I := I)) ^ k ⊚ sidePower s l = sidePower s (k + l)
  sidePower_wallOp_pow [Period] {I : Type} [Fintype I] (s : Bool) (k l : ℕ) :
      sidePower (I := I) s k ⊚ wallOp ^ l = sidePower s (k + l)
  sidePower_coeff [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) {f : ESU → Arr I}
    (hf : MemLp f 2 cylVol) :
      sidePower s k (coeff f) = coeff (fun q => sidePowerFn s k q • f q)
  sidePower_comm_scalar [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) {f : ESU → ℂ}
    (hf : MemLp f 2 cylVol) :
      sidePower (I := I) s k ⊚ scalarOp f = scalarOp f ⊚ sidePower s k
  sidePower_comm_matrix [Period] {I J : Type} [Fintype I] [Fintype J] (s : Bool) (k : ℕ)
    {f : ESU → Matrix J I ℂ} (hf : MemLp f 2 cylVol) :
      sidePower s k ⊚ matrixOp f = matrixOp f ⊚ sidePower s k

  mbd_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      MBd 1 1 (sidePower (I := I) s k) 1
  mbd_sidePower_temp [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) (r : ℝ) :
      MBd (temp r) (temp r) (sidePower (I := I) s k) 1
  sidePower_same_time [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) {i j : CIdx × I}
    (h : (sidePower s k).get j i ≠ 0) :
      j.1.1 = i.1.1

export SeamCore.Powers (measurableSet_onSide measurable_sidePowerFn per_sidePowerFn
  norm_sidePowerFn_le memLp_sidePowerFn dag_wallOp wallOp_pow dag_sidePower sidePower_sum
  sidePower_sum_zero sidePower_mul sidePower_mul_not wallOp_pow_sidePower sidePower_wallOp_pow
  sidePower_coeff sidePower_comm_scalar sidePower_comm_matrix mbd_sidePower mbd_sidePower_temp
  sidePower_same_time)

class SeamCore.Commute : Prop where
  /-- The unsmoothed indicator commutes with tangent momenta. -/
  momOp_sidePower_zero [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hp : Per v)
    (hv : Cm ESU 1 v) (ht : IsTangent v) (s : Bool) :
      momOp (I := I) v ⊚ sidePower s 0 = sidePower s 0 ⊚ momOp v
  comm_momOp_sidePower [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hp : Per v)
    (hv : Cm ESU 1 v) (s : Bool) (k : ℕ) :
      momOp (I := I) v ⊚ sidePower s (k+1) - sidePower s (k+1) ⊚ momOp v =
        scalarOp (fun q => -Complex.I * (k+1 : ℂ) * vfDer v ESU.z q) ⊚ sidePower s k
  comm_frameOp_sidePower [Period] {I : Type} [Fintype I] (i : Fin 4) (s : Bool) (k : ℕ) :
      frameOp (I := I) i ⊚ sidePower s (k+1) - sidePower s (k+1) ⊚ frameOp i =
        scalarOp (fun q => (k+1 : ℂ) * Ederiv i ESU.z q) ⊚ sidePower s k

  mbd_sidePower_succ_one {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      ∃ C : ℝ, ∀ [Period], MBd (full 1) (full 1) (sidePower (I := I) s (k+1)) C
  omb_sidePower_succ_one [HPeriod] {I : Type} [Fintype I] {b : Budget} (s : Bool) (k : ℕ) :
      OMB b (full 1) (full 1) (sidePower (I := I) s (k+1)) 1

  rough_sidePower [HPeriod] {I : Type} [Fintype I] {b : Budget} (s : Bool) (k : ℕ) :
      Rough b 1 0 .T .T (sidePower (I := I) s k)

  ad_sidePower_zero [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Probe} (hp : p.Valid true b)
    (s : Bool) :
      Ev (p.ad (sidePower (I := I) s 0) = 0)

  /-- Factoring the commutator on a power (tangent probes).
  For positive gain the commutator vanishes. -/
  ad_wallOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Probe} (hp : p.Valid true b) :
      ∃ f : Hy (ESU → ℂ), Coeff b 1 f ∧ (0 < p.gain → Ev (f = 0)) ∧
        Ev (p.ad wallOp = scalarOp f ⊚ wallOp (I := I))
  ad_sidePower [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Probe} (hp : p.Valid true b)
    (s : Bool) (k : ℕ) :
      ∃ f : Hy (ESU → ℂ), Coeff b 1 f ∧ (0 < p.gain → Ev (f = 0)) ∧
        Ev (p.ad (sidePower (I := I) s k) = scalarOp f ⊚ sidePower s k)

export SeamCore.Commute (momOp_sidePower_zero comm_momOp_sidePower comm_frameOp_sidePower
  mbd_sidePower_succ_one omb_sidePower_succ_one rough_sidePower)

namespace Probe.Valid
export SeamCore.Commute (ad_sidePower_zero ad_wallOp ad_sidePower)
end Probe.Valid

attribute [charge_rule] SeamCore.Commute.rough_sidePower

/-! ## Crossing the wall -/

class SeamCore.Crossing : Prop where
  /-- Sharp gain from a power when crossing the wall. All orders,
  and no epsilon loss. -/
  cross [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : Rough b A m .T .T X) (s : Bool) (k : ℕ) :
      Rough b A (m - k) .T .T (sidePower s 0 ⊚ X ⊚ sidePower (!s) k)

namespace Rough
export SeamCore.Crossing (cross)
end Rough

/-- Internal boundary: multiplier facts, commutation and sharp crossing.
Used to build `SeamAPI`; downstream, just use `SeamAPI`. -/
class SeamFloorAPI : Prop where
  powers : SeamCore.Powers
  commute : SeamCore.Commute
  crossing : SeamCore.Crossing

/-! ## The errors -/

class SeamCore.Opp : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (hA : A ≲[b] B)
    (hm : m ≤ n) :
      OppErr s b B n i j X
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (hA : A ≲[b] B) :
      OppErr s b B m i j X
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (hm : m ≤ n) :
      OppErr s b A n i j X
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b c : Budget} {A : Hy ℝ}
    {m : ℝ} {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (hb : b ≤ c) :
      OppErr s c A m i j X

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} :
      OppErr (I := I) (J := J) s b A m i j 0
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      OppErr s b A m i j (-X)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X Y : Hy (COp I J)} (h : OppErr s b A m i j X) (g : OppErr s b A m i j Y) :
      OppErr s b A m i j (X - Y)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (d : Hy ℂ) :
      OppErr s b (‖d‖ * A) m i j (d • X)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (d : Hy ℝ) :
      OppErr s b (d * A) m i j (d • X)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {α : Type} {t : Finset α} {X : Hy (α → COp I J)}
    (h : ∀ a ∈ t, OppErr s b A m i j (X a)) :
      OppErr s b A m i j (∑ a ∈ t, X a)

  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      OppErr s b A m j i X†
  left_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : Bool} {b : Budget}
    {A B : Hy ℝ} {m n : ℝ} {i j r : Lane} {X : Hy (COp I J)} {Z : Hy (COp J K)}
    (h : OppErr s b B n i j X) (g : Rough b A m j r Z) :
      OppErr s b (A * B) (m + n) i r (Z ⊚ X)
  right_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : Bool} {b : Budget}
    {A B : Hy ℝ} {m n : ℝ} {i j r : Lane} {X : Hy (COp I J)} {Z : Hy (COp J K)}
    (g : OppErr s b A m j r Z) (h : Rough b B n i j X) :
      OppErr s b (A * B) (m + n) i r (Z ⊚ X)
  ad [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {p : Probe} (h : OppErr s b A m i j X) (hp : p.Valid true b) :
      OppErr s b A (m - p.gain) i j (p.ad X)

  some_order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ}
    {m : ℝ} {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      ∃ n, Rough b A n i j X
  ready [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      Ready i.dom j.dom X

  /-- Extract honest rough agreement when observed on that side. -/
  on_side [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i .T X) :
      Rough b A m i .T (sidePower s 0 ⊚ X)

  toTT [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) (hm : i = .F → j = .F → m ≤ 0) :
      OppErr s b A m .T .T X

  /-- A single factor in the opposite ideal. Multiply on either side to
  build the more general form. -/
  sidePower [HPeriod] {I : Type} [Fintype I] {b : Budget} {s : Bool} (k : ℕ) :
      OppErr s b 1 (-(k : ℝ)) .T .T (sidePower (I := I) (!s) k)

namespace OppErr
export SeamCore.Opp (adjust mono order mono_budget zero neg sub smul rsmul sum dag left_mul
  right_mul ad some_order ready on_side toTT sidePower)
end OppErr

attribute [charge_adjust] SeamCore.Opp.adjust
attribute [charge_rule] SeamCore.Opp.zero SeamCore.Opp.neg SeamCore.Opp.sub SeamCore.Opp.smul
  SeamCore.Opp.rsmul SeamCore.Opp.sum SeamCore.Opp.dag

class SeamCore.Seam : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m n : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (hA : A ≲[b] B) (hm : m ≤ n) :
      SeamErr b B n X
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (hA : A ≲[b] B) :
      SeamErr b B m X
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (hm : m ≤ n) :
      SeamErr b A n X
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (hb : b ≤ c) :
      SeamErr c A m X

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} :
      SeamErr (I := I) (J := J) b A m 0
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      SeamErr b A m (-X)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X Y : Hy (COp I J)} (h : SeamErr b A m X) (g : SeamErr b A m Y) :
      SeamErr b A m (X - Y)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (d : Hy ℂ) :
      SeamErr b (‖d‖ * A) m (d • X)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) (d : Hy ℝ) :
      SeamErr b (d * A) m (d • X)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {α : Type}
    {t : Finset α} {X : Hy (α → COp I J)} (h : ∀ a ∈ t, SeamErr b A m (X a)) :
      SeamErr b A m (∑ a ∈ t, X a)

  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      SeamErr b A m X†
  left_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {X : Hy (COp I J)} {Z : Hy (COp J K)} (h : SeamErr b B n X) (g : Smooth b A m Z) :
      SeamErr b (A * B) (m + n) (Z ⊚ X)
  right_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {X : Hy (COp I J)} {Z : Hy (COp J K)} (g : SeamErr b A m Z) (h : Smooth b B n X) :
      SeamErr b (A * B) (m + n) (Z ⊚ X)
  ad [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} {p : Probe} (h : SeamErr b A m X) (hp : p.Valid true b) :
      SeamErr b A (m - p.gain) (p.ad X)

  some_order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      ∃ n, Smooth b A n X
  ready [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      Ready Full Full X

  wall_pow [HPeriod] {I : Type} [Fintype I] {b : Budget} (k : ℕ) :
      SeamErr b 1 (-(k : ℝ)) ((wallOp (I := I)) ^ k)

  /-- Truncate: put terms with too few powers of z into a smooth remainder.
  Note `T` is not asserted to be Smooth specifically at order `m`. -/
  split [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} (h : SeamErr b A (m - k) X) :
      ∃ R T : Hy (COp I J), Smooth b A (m - 1) R ∧ SeamErr b A m T ∧
        Ev (X = wallOp ^ k ⊚ T + R)

namespace SeamErr
export SeamCore.Seam (adjust mono order mono_budget zero neg sub smul rsmul sum dag left_mul
  right_mul ad some_order ready wall_pow split)
end SeamErr

attribute [charge_adjust] SeamCore.Seam.adjust
attribute [charge_rule] SeamCore.Seam.zero SeamCore.Seam.neg SeamCore.Seam.sub SeamCore.Seam.smul
  SeamCore.Seam.rsmul SeamCore.Seam.sum SeamCore.Seam.dag

attribute [charge_rule] OppErr.add SeamErr.add

/-! ## Pairing rules -/

attribute [charge_key 1] Paired Sewn

class SeamCore.PairedTheory : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hA : A ≲[b] B) (hm : m ≤ n) :
      Paired b B n i j k X V
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hA : A ≲[b] B) :
      Paired b B m i j k X V
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hm : m ≤ n) :
      Paired b A n i j k X V
  weaken [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : ℕ}
    (h : Paired b A m i j k X V) (hm : m ≤ n) (hk : m - k ≤ n - l) :
      Paired b A n i j l X V
  depth [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : ℕ} (h : Paired b A m i j k X V)
    (hk : l ≤ k) :
      Paired b A m i j l X V
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hb : b ≤ c) :
      Paired c A m i j k X V
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (he : Ev (X = Y)) (hv : Ev (V = W)) :
      Paired b A m i j k Y W

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} :
      Paired (I := I) (J := J) b A m i j k 0 0
  one [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} {k : ℕ} :
      Paired (I := I) (J := I) b 1 0 i i k 1 1
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (g : Paired b A m i j k Y W) :
      Paired b A m i j k (X + Y) (fun s => V s + W s)
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) :
      Paired b A m i j k (-X) (fun s => -V s)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (g : Paired b A m i j k Y W) :
      Paired b A m i j k (X - Y) (fun s => V s - W s)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) (d : Hy ℂ) :
      Paired b (‖d‖ * A) m i j k (d • X) (fun s => d • V s)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) (d : Hy ℝ) :
      Paired b (d * A) m i j k (d • X) (fun s => d • V s)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {α : Type} {t : Finset α} {X : Hy (α → COp I J)} {V : Hy (α → Bool → COp I J)}
    (h : ∀ a ∈ t, Paired b A m i j k (X a) (V a)) :
      Paired b A m i j k (∑ a ∈ t, X a) (fun s => ∑ a ∈ t, V a s)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) :
      Paired b A m j i k X† (fun s => (V s)†)
  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j r : Lane} {k : ℕ} {X : Hy (COp I J)} {Z : Hy (COp J K)} {V : Hy (Bool → COp I J)}
    {R : Hy (Bool → COp J K)} (g : Paired b A m j r k Z R) (h : Paired b B n i j k X V) :
      Paired b (A * B) (m + n) i r k (Z ⊚ X) (fun s => R s ⊚ V s)
  pow [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane} {k : ℕ}
    {T : Hy (COp I I)} {S : Hy (Bool → COp I I)} (h : Paired b A m i i k T S) (l : ℕ) :
      Paired b (A ^ l) (l*m) i i k (T ^ l) (fun s => S s ^ l)

  ad [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {p : Probe} (h : Paired b A m i j k X V)
    (hp : p.Valid true b) :
      Paired b A (m - p.gain) i j k (p.ad X) (fun s => p.ad (V s))
  word [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : List Probe}
    (h : Paired b A m i j k X V) (hl : ∀ p ∈ l, Probe.Valid true b p) :
      Paired b A (m - gainWord l) i j k (adWord l X) (fun s => adWord l (V s))

  neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {k : ℕ}
    {T : Hy (COp I I)} {S : Hy (Bool → COp I I)} (h : Paired b A 0 i i k T S) (hA : A ≺[b] 1) :
      Paired b 1 0 i i k T.neumann (fun s => (S s).neumann)

  tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) (hm : m ≤ 0) :
      Paired b A m .T .T k X V
  source [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i .T k X V) :
      Paired b A m .T .T k X V
  target [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m .T j k X V) :
      Paired b A m .T .T k X V

  same [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} (h : Rough b A m i j X) (g : Smooth b A m X) :
      Paired b A m i j k X (fun _ => X)
  smooth_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} (h : Smooth b A m X) :
      Paired b A m .F .F k X (fun _ => X)
  smooth_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} (h : Smooth b A m X) (hm : m ≤ 0) :
      Paired b A m .T .T k X (fun _ => X)
  error [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} (h : Rough b A (m - k) i j X) :
      Paired b A m i j k X 0

namespace Paired
export SeamCore.PairedTheory (adjust mono order weaken depth mono_budget congr zero one add neg sub
  smul rsmul sum dag mul pow ad word neumann tt source target same smooth_ff smooth_tt error)
end Paired

attribute [charge_adjust] SeamCore.PairedTheory.adjust
attribute [charge_rule] SeamCore.PairedTheory.zero SeamCore.PairedTheory.one
  SeamCore.PairedTheory.add SeamCore.PairedTheory.neg SeamCore.PairedTheory.sub
  SeamCore.PairedTheory.smul SeamCore.PairedTheory.rsmul SeamCore.PairedTheory.sum
  SeamCore.PairedTheory.dag SeamCore.PairedTheory.mul SeamCore.PairedTheory.pow

class SeamCore.SewnTheory : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hA : A ≲[b] B) (hm : m ≤ n) :
      Sewn b B n i j k X V
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hA : A ≲[b] B) :
      Sewn b B m i j k X V
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hm : m ≤ n) :
      Sewn b A n i j k X V
  weaken [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : ℕ}
    (h : Sewn b A m i j k X V) (hm : m ≤ n) (hk : m - k ≤ n - l) :
      Sewn b A n i j l X V
  depth [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : ℕ} (h : Sewn b A m i j k X V)
    (hk : l ≤ k) :
      Sewn b A m i j l X V
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hb : b ≤ c) :
      Sewn c A m i j k X V
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (he : Ev (X = Y)) (hv : Ev (V = W)) :
      Sewn b A m i j k Y W

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} :
      Sewn (I := I) (J := J) b A m i j k 0 0
  one [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} {k : ℕ} :
      Sewn (I := I) (J := I) b 1 0 i i k 1 1
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (g : Sewn b A m i j k Y W) :
      Sewn b A m i j k (X + Y) (fun s => V s + W s)
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) :
      Sewn b A m i j k (-X) (fun s => -V s)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X Y : Hy (COp I J)} {V W : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (g : Sewn b A m i j k Y W) :
      Sewn b A m i j k (X - Y) (fun s => V s - W s)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) (d : Hy ℂ) :
      Sewn b (‖d‖ * A) m i j k (d • X) (fun s => d • V s)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) (d : Hy ℝ) :
      Sewn b (d * A) m i j k (d • X) (fun s => d • V s)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {α : Type} {t : Finset α} {X : Hy (α → COp I J)} {V : Hy (α → Bool → COp I J)}
    (h : ∀ a ∈ t, Sewn b A m i j k (X a) (V a)) :
      Sewn b A m i j k (∑ a ∈ t, X a) (fun s => ∑ a ∈ t, V a s)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) :
      Sewn b A m j i k X† (fun s => (V s)†)
  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j r : Lane} {k : ℕ} {X : Hy (COp I J)} {Z : Hy (COp J K)} {V : Hy (Bool → COp I J)}
    {R : Hy (Bool → COp J K)} (g : Sewn b A m j r k Z R) (h : Sewn b B n i j k X V) :
      Sewn b (A * B) (m + n) i r k (Z ⊚ X) (fun s => R s ⊚ V s)
  pow [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane} {k : ℕ}
    {T : Hy (COp I I)} {S : Hy (Bool → COp I I)} (h : Sewn b A m i i k T S) (l : ℕ) :
      Sewn b (A ^ l) (l*m) i i k (T ^ l) (fun s => S s ^ l)

  ad [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {p : Probe} (h : Sewn b A m i j k X V)
    (hp : p.Valid true b) :
      Sewn b A (m - p.gain) i j k (p.ad X) (fun s => p.ad (V s))
  word [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {l : List Probe} (h : Sewn b A m i j k X V)
    (hl : ∀ p ∈ l, Probe.Valid true b p) :
      Sewn b A (m - gainWord l) i j k (adWord l X) (fun s => adWord l (V s))

  neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {k : ℕ}
    {T : Hy (COp I I)} {S : Hy (Bool → COp I I)} (h : Sewn b A 0 i i k T S) (hA : A ≺[b] 1) :
      Sewn b 1 0 i i k T.neumann (fun s => (S s).neumann)

  tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) (hm : m ≤ 0) :
      Sewn b A m .T .T k X V
  source [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i .T k X V) :
      Sewn b A m .T .T k X V
  target [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m .T j k X V) :
      Sewn b A m .T .T k X V

  same [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} (h : Rough b A m i j X) (g : Smooth b A m X) :
      Sewn b A m i j k X (fun _ => X)
  smooth_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} (h : Smooth b A m X) :
      Sewn b A m .F .F k X (fun _ => X)
  smooth_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} (h : Smooth b A m X) (hm : m ≤ 0) :
      Sewn b A m .T .T k X (fun _ => X)
  error [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} (h : Rough b A (m - k) i j X) :
      Sewn b A m i j k X 0

namespace Sewn
export SeamCore.SewnTheory (adjust mono order weaken depth mono_budget congr zero one add neg sub
  smul rsmul sum dag mul pow ad word neumann tt source target same smooth_ff smooth_tt error)
end Sewn

attribute [charge_adjust] SeamCore.SewnTheory.adjust
attribute [charge_rule] SeamCore.SewnTheory.zero SeamCore.SewnTheory.one SeamCore.SewnTheory.add
  SeamCore.SewnTheory.neg SeamCore.SewnTheory.sub SeamCore.SewnTheory.smul SeamCore.SewnTheory.rsmul
  SeamCore.SewnTheory.sum SeamCore.SewnTheory.dag SeamCore.SewnTheory.mul SeamCore.SewnTheory.pow

class SeamCore.Multipliers : Prop where
  sidePower [HPeriod] {I : Type} [Fintype I] {b : Budget} (s : Bool) (k : ℕ) :
      Sewn b 1 0 .T .T k (sidePower (I := I) s k) (fun t => if t = s then wallOp ^ k else 0)

  matrix [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {i : Lane} {k : ℕ}
    {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
      Sewn b A 0 i i k (matrixOp M) (fun _ => matrixOp M)
  scalar [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {k : ℕ}
    {a : Hy (ESU → ℂ)} (h : Coeff b A a) :
      Sewn b A 0 i i k (scalarOp (I := I) a) (fun _ => scalarOp a)

  /-- Piecewise matrix multiplier with matching jets
  (given in factored form). -/
  matrix_match [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {k : ℕ}
    {N : Hy (Bool → ESU → Matrix J I ℂ)} {M : Hy (ESU → Matrix J I ℂ)} (h : ∀ s, Coeff b A (N s))
    (hd : Coeff b A M) (he : Ev (∀ q, N true q - N false q = (ESU.z q ^ k) • M q)) :
      Sewn b A 0 .T .T k
        (matrixOp (fun q => if 0 ≤ ESU.z q then N true q else N false q)) (fun s => matrixOp (N s))
  scalar_match [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {k : ℕ}
    {f : Hy (Bool → ESU → ℂ)} {a : Hy (ESU → ℂ)} (h : ∀ s, Coeff b A (f s)) (hd : Coeff b A a)
    (he : Ev (∀ q, f true q - f false q = (ESU.z q ^ k) • a q)) :
      Sewn (I := I) b A 0 .T .T k
        (scalarOp (fun q => if 0 ≤ ESU.z q then f true q else f false q)) (fun s => scalarOp (f s))

namespace Sewn
export SeamCore.Multipliers (sidePower matrix scalar matrix_match scalar_match)
end Sewn

attribute [charge_rule] SeamCore.Multipliers.matrix SeamCore.Multipliers.scalar

/-! ## Symmetries -/

class SeamCore.VectorMirrors : Prop where
  mirror [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) :
      Coeff b A (fun p => f (ESU.mirror p))
  opposite [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) :
      Coeff b A (fun p => f (ESU.opposite p))
  vfMirror [HPeriod] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)} (h : Coeff b A v) :
      Coeff b A (vfMirror v)

namespace Coeff
export SeamCore.VectorMirrors (mirror opposite vfMirror)
end Coeff

attribute [charge_rule] SeamCore.VectorMirrors.vfMirror

class SeamCore.TangentMirrors : Prop where
  mirror {v} (h : IsTangent v) : IsTangent (vfMirror v)
  opposite {v} (h : IsTangent v) : IsTangent (fun p => v (ESU.opposite p))
  vfMirror_vfMirror (v) : vfMirror (vfMirror v) = v

  mirrorOp_diffOp [Period] {I : Type} [Fintype I] {v} (h : Continuous v) :
      mirrorOp (I := I) ⊚ diffOp v = diffOp (vfMirror v) ⊚ mirrorOp
  mirrorOp_momOp [Period] {I : Type} [Fintype I] {v} (h : Continuous v) :
      mirrorOp (I := I) ⊚ momOp v = momOp (vfMirror v) ⊚ mirrorOp
  oppositeOp_diffOp [Period] {I : Type} [Fintype I] {v} (h : Continuous v) :
      oppositeOp (I := I) ⊚ diffOp v = diffOp (fun p => v (ESU.opposite p)) ⊚ oppositeOp
  oppositeOp_momOp [Period] {I : Type} [Fintype I] {v} (h : Continuous v) :
      oppositeOp (I := I) ⊚ momOp v = momOp (fun p => v (ESU.opposite p)) ⊚ oppositeOp

  mirrorOp_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      mirrorOp (I := I) ⊚ sidePower s k =
        ((-1 : ℂ)^k) • (sidePower (!s) k ⊚ mirrorOp)
  oppositeOp_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      oppositeOp (I := I) ⊚ sidePower s k =
        ((-1 : ℂ)^k) • (sidePower (!s) k ⊚ oppositeOp)
  mirrorOp_wallOp [Period] {I : Type} [Fintype I] :
      mirrorOp (I := I) ⊚ wallOp = -(wallOp ⊚ mirrorOp)
  oppositeOp_wallOp [Period] {I : Type} [Fintype I] :
      oppositeOp (I := I) ⊚ wallOp = -(wallOp ⊚ oppositeOp)

  barMat_diffOp [Period] {I : Type} [Fintype I] (v) : barMat (diffOp (I := I) v) = diffOp v
  barMat_momOp [Period] {I : Type} [Fintype I] (v) : barMat (momOp (I := I) v) = -momOp v
  barMat_sidePower [Period] {I : Type} [Fintype I] (s : Bool) (k : ℕ) :
      barMat (sidePower (I := I) s k) = sidePower s k
  barMat_wallOp [Period] {I : Type} [Fintype I] : barMat (wallOp (I := I)) = wallOp

  cbarMat_diffOp [Period] {I : Type} [Fintype I] [Swap I] (v) :
      cbarMat (diffOp (I := I) v) = diffOp v
  cbarMat_momOp [Period] {I : Type} [Fintype I] [Swap I] (v) : cbarMat (momOp (I := I) v) = -momOp v
  cbarMat_sidePower [Period] {I : Type} [Fintype I] [Swap I] (s : Bool) (k : ℕ) :
      cbarMat (sidePower (I := I) s k) = sidePower s k
  cbarMat_wallOp [Period] {I : Type} [Fintype I] [Swap I] : cbarMat (wallOp (I := I)) = wallOp

namespace IsTangent
export SeamCore.TangentMirrors (mirror opposite)
end IsTangent

export SeamCore.TangentMirrors (vfMirror_vfMirror mirrorOp_diffOp mirrorOp_momOp oppositeOp_diffOp
  oppositeOp_momOp mirrorOp_sidePower oppositeOp_sidePower mirrorOp_wallOp oppositeOp_wallOp
  barMat_diffOp barMat_momOp barMat_sidePower barMat_wallOp cbarMat_diffOp cbarMat_momOp
  cbarMat_sidePower cbarMat_wallOp)

class SeamCore.FullMirrors : Prop where
  mirror [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Full x) : Full (mirrorOp x)
  opposite [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Full x) : Full (oppositeOp x)
  bar [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Full x) : Full (barOp x)
  cbar [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} [Swap I] (h : Full x) : Full (cbar x)

namespace Full
export SeamCore.FullMirrors (mirror opposite bar cbar)
end Full

attribute [charge_rule] SeamCore.FullMirrors.mirror SeamCore.FullMirrors.opposite
  SeamCore.FullMirrors.bar SeamCore.FullMirrors.cbar

class SeamCore.ConormMirrors : Prop where
  mirror [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Conorm x) : Conorm (mirrorOp x)
  opposite [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Conorm x) :
      Conorm (oppositeOp x)
  bar [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (h : Conorm x) : Conorm (barOp x)
  cbar [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} [Swap I] (h : Conorm x) :
      Conorm (cbar x)

namespace Conorm
export SeamCore.ConormMirrors (mirror opposite bar cbar)
end Conorm

attribute [charge_rule] SeamCore.ConormMirrors.mirror SeamCore.ConormMirrors.opposite
  SeamCore.ConormMirrors.bar SeamCore.ConormMirrors.cbar

class SeamCore.MirrorReady : Prop where
  shift_mirrorOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} :
      Shift (I := I) b 1 0 i i mirrorOp
  shift_oppositeOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} :
      Shift (I := I) b 1 0 i i oppositeOp
  ready_mirrorOp [HPeriod] {I : Type} [Fintype I] (i : Lane) : Ready (i.dom (I := I)) i.dom mirrorOp
  ready_oppositeOp [HPeriod] {I : Type} [Fintype I] (i : Lane) :
      Ready (i.dom (I := I)) i.dom oppositeOp

export SeamCore.MirrorReady (shift_mirrorOp shift_oppositeOp ready_mirrorOp ready_oppositeOp)

attribute [charge_rule] SeamCore.MirrorReady.shift_mirrorOp SeamCore.MirrorReady.shift_oppositeOp

class SeamCore.ShiftMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : Shift b A m i j X) :
      Shift b A m i j (mirrorOp ⊚ X ⊚ mirrorOp)
  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Shift b A m i j X) :
      Shift b A m i j (oppositeOp ⊚ X ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : Shift b A m i j X) :
      Shift b A m i j (barMat X)
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} [Swap I] [Swap J] (h : Shift b A m i j X) :
      Shift b A m i j (cbarMat X)

namespace Shift
export SeamCore.ShiftMirrors (mirror opposite bar cbar)
end Shift

attribute [charge_rule] SeamCore.ShiftMirrors.bar SeamCore.ShiftMirrors.cbar

class SeamCore.SmoothMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : Smooth b A m X) :
      Smooth b A m (mirrorOp ⊚ X ⊚ mirrorOp)
  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : Smooth b A m X) :
      Smooth b A m (oppositeOp ⊚ X ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : Smooth b A m X) :
      Smooth b A m (barMat X)
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} [Swap I] [Swap J] (h : Smooth b A m X) :
      Smooth b A m (cbarMat X)

namespace Smooth
export SeamCore.SmoothMirrors (mirror opposite bar cbar)
end Smooth

attribute [charge_rule] SeamCore.SmoothMirrors.bar SeamCore.SmoothMirrors.cbar

class SeamCore.RoughMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : Rough b A m i j X) :
      Rough b A m i j (mirrorOp ⊚ X ⊚ mirrorOp)
  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Rough b A m i j X) :
      Rough b A m i j (oppositeOp ⊚ X ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : Rough b A m i j X) :
      Rough b A m i j (barMat X)
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} [Swap I] [Swap J] (h : Rough b A m i j X) :
      Rough b A m i j (cbarMat X)

namespace Rough
export SeamCore.RoughMirrors (mirror opposite bar cbar)
end Rough

attribute [charge_rule] SeamCore.RoughMirrors.bar SeamCore.RoughMirrors.cbar

class SeamCore.OppErrMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      OppErr (!s) b A m i j (mirrorOp ⊚ X ⊚ mirrorOp)
  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      OppErr (!s) b A m i j (oppositeOp ⊚ X ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : OppErr s b A m i j X) :
      OppErr s b A m i j (barMat X)
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {s : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} [Swap I] [Swap J] (h : OppErr s b A m i j X) :
      OppErr s b A m i j (cbarMat X)

namespace OppErr
export SeamCore.OppErrMirrors (mirror opposite bar cbar)
end OppErr

attribute [charge_rule] SeamCore.OppErrMirrors.bar SeamCore.OppErrMirrors.cbar

class SeamCore.SeamErrMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      SeamErr b A m (mirrorOp ⊚ X ⊚ mirrorOp)
  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      SeamErr b A m (oppositeOp ⊚ X ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (h : SeamErr b A m X) :
      SeamErr b A m (barMat X)
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} [Swap I] [Swap J] (h : SeamErr b A m X) :
      SeamErr b A m (cbarMat X)

namespace SeamErr
export SeamCore.SeamErrMirrors (mirror opposite bar cbar)
end SeamErr

attribute [charge_rule] SeamCore.SeamErrMirrors.bar SeamCore.SeamErrMirrors.cbar

class SeamCore.PairedMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) :
      Paired b A m i j k (mirrorOp ⊚ X ⊚ mirrorOp) (fun s => mirrorOp ⊚ V (!s) ⊚ mirrorOp)
  antipode [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) :
      Paired b A m i j k (oppositeOp ⊚ X ⊚ oppositeOp) (fun s => oppositeOp ⊚ V (!s) ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V) :
      Paired b A m i j k (barMat X) (fun s => barMat (V s))
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} [Swap I] [Swap J]
    (h : Paired b A m i j k X V) :
      Paired b A m i j k (cbarMat X) (fun s => cbarMat (V s))

namespace Paired
export SeamCore.PairedMirrors (mirror antipode bar cbar)
end Paired

attribute [charge_rule] SeamCore.PairedMirrors.bar SeamCore.PairedMirrors.cbar

class SeamCore.SewnMirrors : Prop where
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) :
      Sewn b A m i j k (mirrorOp ⊚ X ⊚ mirrorOp) (fun s => mirrorOp ⊚ V (!s) ⊚ mirrorOp)
  antipode [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) :
      Sewn b A m i j k (oppositeOp ⊚ X ⊚ oppositeOp) (fun s => oppositeOp ⊚ V (!s) ⊚ oppositeOp)
  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V) :
      Sewn b A m i j k (barMat X) (fun s => barMat (V s))
  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} [Swap I] [Swap J]
    (h : Sewn b A m i j k X V) :
      Sewn b A m i j k (cbarMat X) (fun s => cbarMat (V s))

namespace Sewn
export SeamCore.SewnMirrors (mirror antipode bar cbar)
end Sewn

attribute [charge_rule] SeamCore.SewnMirrors.bar SeamCore.SewnMirrors.cbar

/-! ## Contract -/

class SeamAPI : Prop where
  powers : SeamCore.Powers
  commute : SeamCore.Commute
  crossing : SeamCore.Crossing
  opp : SeamCore.Opp
  seam : SeamCore.Seam
  pairedTheory : SeamCore.PairedTheory
  sewnTheory : SeamCore.SewnTheory
  multipliers : SeamCore.Multipliers
  vectorMirrors : SeamCore.VectorMirrors
  tangentMirrors : SeamCore.TangentMirrors
  fullMirrors : SeamCore.FullMirrors
  conormMirrors : SeamCore.ConormMirrors
  mirrorReady : SeamCore.MirrorReady
  shiftMirrors : SeamCore.ShiftMirrors
  smoothMirrors : SeamCore.SmoothMirrors
  roughMirrors : SeamCore.RoughMirrors
  oppErrMirrors : SeamCore.OppErrMirrors
  seamErrMirrors : SeamCore.SeamErrMirrors
  pairedMirrors : SeamCore.PairedMirrors
  sewnMirrors : SeamCore.SewnMirrors

attribute [instance] SeamAPI.powers SeamAPI.commute SeamAPI.crossing SeamAPI.opp SeamAPI.seam
  SeamAPI.pairedTheory SeamAPI.sewnTheory SeamAPI.multipliers SeamAPI.vectorMirrors
  SeamAPI.tangentMirrors SeamAPI.fullMirrors SeamAPI.conormMirrors SeamAPI.mirrorReady
  SeamAPI.shiftMirrors SeamAPI.smoothMirrors SeamAPI.roughMirrors SeamAPI.oppErrMirrors
  SeamAPI.seamErrMirrors SeamAPI.pairedMirrors SeamAPI.sewnMirrors

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
