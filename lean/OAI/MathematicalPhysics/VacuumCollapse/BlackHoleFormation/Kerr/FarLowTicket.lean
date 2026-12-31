module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bills
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.ThreadJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarThread
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisComm

/-!
# Radial integration for paired low-order estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.Ultra.Grow

/-!
## Prices in the low pointwise estimates

Here both high-low tiers of `Bill` collapse to one. We pair up
estimates (`Ticket`) on the second field (always with a little-o
gain) and the difference at relative scale `ε` (with a little-o
gain if `θ`). Coefficients multiplying these can have weaker prices
(`Rate`, just a `Quote`): there, differences need only be bounded
relative to `ε`, even for `θ` true.
-/

public section

namespace Far.LowOrder
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Ticket (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (ε : Hy ℝ) (θ : Bool)
    (f f' : Jet d.zone E) (r : Hy ℝ) : Prop where
  right : Jet.ZCap z k true f' r
  diff : Jet.ZCap z k θ (f - f') (ε * r)

abbrev Rate (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (ε : Hy ℝ)
    (f f' : Jet d.zone E) (r : Hy ℝ) :=
  Jet.Quote (.flat d.vec z k) ε 1 false f f' r

variable {z : ∀ [UIdx], d.zone.Loc} {k : ℕ} {ε r s : Hy ℝ} {θ : Bool}
  {f f' : Jet d.zone E}

lemma rate_self (h : Jet.ZCap z k false f r) : Rate z k ε f f r :=
  h.bill.quote

lemma rate_of_caps (he : ε ≲ 1) (h : Jet.ZCap z k false f' r)
    (hd : Jet.ZCap z k false (f - f') (ε * r)) : Rate z k ε f f' r := by
  refine ⟨?_, h.bill, hd.bill⟩
  have hs : ε * r ≲ r := by simpa only [one_mul] using he.mul (Bound.rfl (x := r))
  rw [← sub_add_cancel f f']
  exact ((hd.trans hs).add h).bill

namespace Ticket

lemma rate (hf : Ticket z k ε θ f f' r) (he : ε ≲ 1) : Rate z k ε f f' r :=
  rate_of_caps he hf.right.bound hf.diff.bound

lemma trans (hf : Ticket z k ε θ f f' r) (h : r ≲ s) : Ticket z k ε θ f f' s :=
  ⟨hf.right.trans h, hf.diff.trans (Bound.rfl.mul h)⟩

lemma mono {m : ℕ} (hf : Ticket z k ε θ f f' r) (hm : m ≤ k) : Ticket z m ε θ f f' r :=
  ⟨hf.right.mono hm, hf.diff.mono hm⟩

lemma congr {g g' : Jet d.zone E} (hf : Ticket z k ε θ f f' r)
    (he : Jet.Around z f g) (he' : Jet.Around z f' g') : Ticket z k ε θ g g' r :=
  ⟨hf.right.congr he', hf.diff.congr (he.sub he')⟩

lemma pair {g g' : Jet d.zone F} (hf : Ticket z k ε θ f f' r) (hg : Ticket z k ε θ g g' r) :
    Ticket z k ε θ (f.pair g) (f'.pair g') r :=
  ⟨hf.right.pair hg.right, hf.diff.pair hg.diff⟩

lemma add {g g' : Jet d.zone E} (hf : Ticket z k ε θ f f' r) (hg : Ticket z k ε θ g g' r) :
    Ticket z k ε θ (f + g) (f' + g') r :=
  ⟨hf.right.add hg.right, by rw [add_sub_add_comm]; exact hf.diff.add hg.diff⟩

lemma sub {g g' : Jet d.zone E} (hf : Ticket z k ε θ f f' r) (hg : Ticket z k ε θ g g' r) :
    Ticket z k ε θ (f - g) (f' - g') r :=
  ⟨hf.right.sub hg.right, by rw [sub_sub_sub_comm]; exact hf.diff.sub hg.diff⟩

lemma sum {ι : Type*} {I : Finset ι} {g g' : ι → Jet d.zone E}
    (h : ∀ i ∈ I, Ticket z k ε θ (g i) (g' i) r) :
    Ticket z k ε θ (∑ i ∈ I, g i) (∑ i ∈ I, g' i) r := by
  refine ⟨Jet.Cap.sum (fun i hi => (h i hi).right), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Jet.Cap.sum fun i hi => (h i hi).diff

lemma map (L : E →L[ℝ] F) (hf : Ticket z k ε θ f f' r) :
    Ticket z k ε θ (f.map L) (f'.map L) r := by
  refine ⟨hf.right.map L, ?_⟩
  have e : (f-f').map L = f.map L - f'.map L := Jet.ext fun _ => map_sub L _ _
  rw [← e]
  exact hf.diff.map L

lemma Z (a : Axis) (hf : Ticket z (k+1) ε θ f f' r) :
    Ticket z k ε θ (f.Z a) (f'.Z a) r :=
  ⟨hf.right.D a, by unfold Jet.Z; rw [← Jet.D_sub]; exact hf.diff.D a⟩

lemma act {L L' : Jet d.zone (E →L[ℝ] F)} (hL : Rate z k ε L L' s)
    (hf : Ticket z k ε θ f f' r) :
    Ticket z k ε θ (L.ap f) (L'.ap f') (s * r) := by
  refine ⟨hL.right.lo.ap hf.right, ?_⟩
  rw [Jet.sub_ap]
  apply Jet.Cap.add
  · simpa only [Jet.Counter.flat, Bool.false_or, mul_left_comm] using hL.left.lo.ap hf.diff
  · simp only [← mul_assoc]
    exact (hL.diff.lo.ap hf.right).of_little

lemma act_one {L L' : Jet d.zone (E →L[ℝ] F)} (hL : Rate z k ε L L' 1)
    (hf : Ticket z k ε θ f f' r) :
    Ticket z k ε θ (L.ap f) (L'.ap f') r := by
  simpa only [one_mul] using hf.act hL

lemma smul {c : Jet d.zone ℝ} (hc : Jet.ZCap z k false c s) (hf : Ticket z k ε θ f f' r) :
    Ticket z k ε θ (c • f) (c • f') (s * r) :=
  hf.act (rate_self (hc.map (ContinuousLinearMap.lsmul ℝ (E := E) ℝ)))

end Ticket
end Far.LowOrder

end

/-!
## Normal derivative from threading

If we control conormal derivatives through order k+1 and the thread
derivative through order k, this gives one full ordinary derivative
through conormal order k. In particular there is a factor of x saved
on the Euler radial derivative.
-/

section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : ∀ [UIdx], d.zone.Loc} {k : ℕ} {θ : Bool} {r : Hy ℝ}
    {f : Jet d.zone E}

namespace Jet.Cap

private lemma normal_deriv (f : Jet d.zone E) :
    d.jxi • f.Z .radial =
      (16 : ℝ) • (f.Z .time + (1/4 : ℝ) • f.Z .radial - Jet.D d.thread f) := by
  rw [D_thread, sub_smul, smul_assoc, smul_assoc, one_smul, ← add_sub_assoc,
    sub_sub_cancel, smul_smul]
  norm_num

private lemma normal (h : ZCap z (k+1) θ f r)
    (hX : ZCap z k θ (Jet.D d.thread f) r) :
    ZCap z k θ (d.jxi • f.Z .radial) r := by
  rw [normal_deriv]
  exact (((h.D .time).add ((h.D .radial).real_smul _)).sub hX).real_smul _

public lemma jac_thread (h : ZCap z (k+1) θ f r)
    (hX : ZCap z k θ (Jet.D d.thread f) r) :
    ZCap z k θ f.jac r :=
  of_P (h.P_radial (h.normal hX))

end Jet.Cap

namespace Far.LowOrder.Ticket

variable {ε : Hy ℝ} {f' : Jet d.zone E}

private lemma normal (h : Ticket z (k+1) ε θ f f' r)
    (hX : Ticket z k ε θ (Jet.D d.thread f) (Jet.D d.thread f') r) :
    Ticket z k ε θ (d.jxi • f.Z .radial) (d.jxi • f'.Z .radial) r := by
  refine ⟨h.right.normal hX.right, ?_⟩
  rw [← smul_sub]
  unfold Jet.Z; rw [← Jet.D_sub]
  exact h.diff.normal (by rw [Jet.D_sub]; exact hX.diff)

private lemma cancel (g : Jet d.zone E) : d.jx • d.jxi • g = g :=
  Jet.ext fun w => smul_inv_smul₀ (d.good.x_pos w.property).ne' _

public lemma radial (h : Ticket z (k+1) ε θ f f' r)
    (hX : Ticket z k ε θ (Jet.D d.thread f) (Jet.D d.thread f') r)
    (hx : Jet.ZCap z k false d.jx (x z)) :
    Ticket z k ε θ (f.Z .radial) (f'.Z .radial) (x z * r) := by
  simpa only [cancel] using (h.normal hX).smul hx

end Far.LowOrder.Ticket
end

/-!
## Radial upgrade

If x∂ₓ f costs x^q on a time slice up to x=1/8, q nonzero, then f differs
from its value at x=1/8 by O(1 + x^q). We prove this by Cauchy's mean value
theorem, so as to use the derivative hypothesis at just one hyperpoint.
-/

section
namespace Far
open SmoothBranching SmoothBranching.Extensions
open _root_.Set SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cauchy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (q : ℝ)
    {g g' : ℝ → E} (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Icc a b, ‖g b - g a‖ * |q * c ^ q| ≤ |b ^ q - a ^ q| * ‖c • g' c‖ := by
  rcases hab.eq_or_lt with rfl|lt
  · exact ⟨a,left_mem_Icc.mpr hab, by simp⟩
  obtain ⟨d,hd,he⟩ := exists_dual_vector'' ℝ (g b - g a)
  let f (x : ℝ) := x ^ q
  let f' (x : ℝ) := q * x ^ (q-1)
  have hf (x) (hx : x ∈ Icc a b) : HasDerivAt f (f' x) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')
  have dh x hx := d.hasFDerivAt.comp_hasDerivAt x (hg x hx)
  obtain ⟨c,hc,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' lt
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
    (d ∘ g) (d ∘ g')
    (fun x hx => (dh x hx).continuousAt.continuousWithinAt)
    (fun x hx => dh x (Ioo_subset_Icc_self hx))
  refine ⟨c,Ioo_subset_Icc_self hc, ?_⟩
  change d (g b - g a) = ‖g b - g a‖ at he
  simp only [Function.comp_apply, ← map_sub, he] at eq
  have mul : f' c * c = q * c ^ q := by
    have nz := (ha.trans hc.1).ne'
    unfold f'
    rw [mul_assoc, Real.rpow_sub_one nz, div_mul_cancel₀ _ nz]
  have eq' : ‖g b - g a‖ * (q * c ^ q) = (b ^ q - a ^ q) * d (c • g' c) := by
    rw [← mul, ← mul_assoc, eq, mul_assoc, map_smul, smul_eq_mul, mul_comm (d _)]
  rw [← abs_norm (g b - g a), ← abs_mul, eq', abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((d.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hd)) (abs_nonneg _)

private lemma near_cauchy [UIdx] (f : Jet d.zone E) (q : ℝ) (z : d.zone.Loc)
    (hz : x z.val ≤ 1/8) :
    ∃ e m : d.zone.Loc,
      e.val 0 = z.val 0 ∧ x e.val = 1/8 ∧
      m.val 0 = z.val 0 ∧ x m.val ≤ 1/8 ∧
      ‖f e - f z‖ * |q * x m.val ^ q| ≤
        |(1/8 : ℝ) ^ q - x z.val ^ q| * ‖f.Z .radial m‖ := by
  let t := z.val 0
  let n := ang z.val
  let I := Icc (x z.val) (1/8)
  let r s := polar t s n
  let v := tx 0 ((-1:ℝ) • n)
  have dr (s : ℝ) : HasDerivAt r v s :=
    (hasDerivAt_const s t).tx (((hasDerivAt_id' s).const_sub 2).smul_const n)
  have ex : r (x z.val) = z.val := polar_repr _
  have dn : rad n = 1 := rad_ang (d.good.x_lt z.property)
  have mem s (hs : s ∈ I) : r s ∈ d.zone.set :=
    d.tube.face_subset z.property.1
      ((d.good.mono z.property.1).polar_mem
        ⟨z.property.2.1.trans hs.1, hs.2.trans ((by norm_num : (1:ℝ)/8 ≤ 0.5).trans
          d.good.inner.1)⟩ dn)
  obtain ⟨c,hc,h⟩ := cauchy (d.good.x_pos z.property) hz q
    (g := f.rep ∘ r) (g' := fun s => fderiv ℝ f.rep (r s) v) (by
      intro s hs
      exact ((f.cd ⟨_,mem s hs⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (dr s))
  let e : d.zone.Loc := ⟨_,mem _ (right_mem_Icc.mpr hz)⟩
  let m : d.zone.Loc := ⟨_,mem _ hc⟩
  have lt : (1/8 : ℝ) < 2 := by norm_num
  have xm : x m.val = c := x_polar t (hc.2.trans_lt lt) dn
  have am : ang m.val = n := ang_polar t (hc.2.trans_lt lt) dn
  refine ⟨e,m,rfl,x_polar t lt dn,rfl,xm.le.trans hc.2,?_⟩
  have vm : Axis.radial.vec m.val = c • v := by
    rw [Axis.vec, xm, am]
    unfold v
    rw [← tx_smul, mul_zero, smul_smul, mul_neg_one]
  have dm : f.Z .radial m = c • fderiv ℝ f.rep (r c) v := by
    rw [← map_smul, ← vm]
    rfl
  rw [xm, dm, ← f.rep_val e, ← f.rep_val z]
  simpa only [Function.comp_apply, ex] using h

private theorem radial_upgrade {f : Jet d.zone E} {z : ∀ [UIdx], d.zone.Loc}
    {θ : Bool} {r : Hy ℝ} {q : ℝ} (hq : q ≠ 0)
    (hz : Ev (x z.val ≤ 1/8))
    (hend : ∀ e : ∀ [UIdx], d.zone.Loc, Ev (e.val 0 = z.val 0) → Ev (x e.val = 1/8) →
      ‖f e‖ ≲{θ} r)
    (hr : ∀ m : ∀ [UIdx], d.zone.Loc, Ev (m.val 0 = z.val 0) → Ev (x m.val ≤ 1/8) →
      ‖f.Z .radial m‖ ≲{θ} r * x m.val ^ q) :
    ‖f z‖ ≲{θ} r * (1 + x z.val ^ q) := by
  let : ∀ [UIdx], Nonempty d.zone.Loc := ⟨z⟩
  obtain ⟨e,he⟩ := ev_exists'.mp (hz.mono (near_cauchy f q z))
  obtain ⟨m,hm⟩ := ev_exists'.mp he
  have be := hend e hm.left hm.right.left
  have bm := hr m hm.right.right.left hm.right.right.right.left
  have xp : Ev (0 < x z.val) := Ev.of_forall (d.good.x_pos z.property)
  have mp : Ev (0 < x m.val) := Ev.of_forall (d.good.x_pos m.property)
  have tri : Ev (‖f z‖ ≤ ‖f e‖ + ‖f e - f z‖) :=
    Ev.of_forall (sub_le_iff_le_add'.mp (by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _))
  cases θ <;> simp only [Rel] at be bm ⊢ <;>
    ugrow [hq, hm.right.right.right.right, be, bm, xp, mp, tri]

end Far
end

/-!
## Recovering a power by radial integration

On a fixed slice suppose we have crude tickets of order `k+1` with
spatial price `x^q / x`. To recover a power through order `k` (price
`1 + x^q`), it suffices to save the power on the Euler radial derivative,
at infinitesimal x.
-/

namespace Far.LowOrder
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

/-- The outer collar on a slice. -/
public structure On (s : d.Time) (z : ∀ [UIdx], d.zone.Loc) : Prop where
  time : Ev (z.val 0 = s.val)
  far : Ev (x z ≤ 1/8)

variable {s t : d.Time} {z : ∀ [UIdx], d.zone.Loc}

public lemma On.le (h : On s z) (hst : s ≤ t) : Ev (z.val 0 ≤ t.val) :=
  (h.time.and hst).mono fun h => h.1.le.trans h.2

private lemma On.swap (h : On s z) {e : ∀ [UIdx], d.zone.Loc}
    (ht : Ev (e.val 0 = z.val 0)) (hx : Ev (x e ≤ 1/8)) : On s e :=
  ⟨(ht.and h.time).mono fun h => h.1.trans h.2, hx⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma commute (l : Word) (f : Jet d.zone E) :
    (f.Zs l).Z .radial = (f.Z .radial).Zs l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((f.Zs l).Z a).Z .radial = _
    rw [← Jet.Z_comm_radial, ih]
    rfl

variable {k : ℕ} {ε r : Hy ℝ} {θ : Bool} {f f' : Jet d.zone E} {q : ℝ}

private lemma gain_cap (hq : q ≠ 0) (hz : On s z)
    (hc : ∀ m : ∀ [UIdx], d.zone.Loc, On s m → Jet.ZCap m (k+1) θ f (r * x m ^ q / x m))
    (hr : ∀ m : ∀ [UIdx], d.zone.Loc, On s m → x m ≺ 1 →
      Jet.ZCap m k θ (f.Z .radial) (r * x m ^ q)) :
    Jet.ZCap z k θ f (r * (1 + x z ^ q)) := by
  intro l hl
  refine radial_upgrade (f := f.Zs l) hq hz.far ?_ ?_
  · intro e ht he
    refine (hc e (hz.swap ht (he.mono fun h => h.le)) l (Nat.le_succ_of_le hl)).trans ?_
    have hq' : x e ^ q ≲ 1 :=
      (Bound.of_ev_eq (he.mono fun h => congrArg (fun a : ℝ => a ^ q) h)).trans (.const _)
    ugrow [he, hq']
  · intro m ht hm
    rw [commute]
    by_cases hx : 1 ≲ x m
    · exact ((hc m (hz.swap ht hm)).D .radial l hl).trans (by ugrow [hx])
    exact hr m (hz.swap ht hm) hx l hl

public theorem gain (hq : q ≠ 0) (hz : On s z)
    (hc : ∀ m : ∀ [UIdx], d.zone.Loc, On s m →
      Ticket m (k+1) ε θ f f' (r * x m ^ q / x m))
    (hr : ∀ m : ∀ [UIdx], d.zone.Loc, On s m → x m ≺ 1 →
      Ticket m k ε θ (f.Z .radial) (f'.Z .radial) (r * x m ^ q)) :
    Ticket z k ε θ f f' (r * (1 + x z ^ q)) := by
  constructor
  · exact gain_cap hq hz (fun m h => (hc m h).right) (fun m h hx => (hr m h hx).right)
  · refine (gain_cap (r := ε * r) hq hz ?_ ?_).trans (by ugrow [])
    · exact fun m h => (hc m h).diff.trans (by ugrow [])
    · intro m h hx
      unfold Jet.Z; rw [Jet.D_sub]
      exact (hr m h hx).diff.trans (by ugrow [])

/-- Price `x^q` for q negative dominates 1 on the collar. -/
public lemma On.one (hz : On s z) {a : ℝ} (ha : a ≤ 0) :
    1 ≲ x z ^ a :=
  .of_le (.of_forall zero_le_one) <| hz.far.mono fun h =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (d.good.x_pos z.property)
      (h.trans (by norm_num)) ha

end Far.LowOrder

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
