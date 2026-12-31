module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial

/-!
# Budget calculations over K

We embed the Robinson field as an ordered subfield of the ultrapower,
preserving all reals and monomials. Thus we can translate scalar arithmetic,
order and valuation calculations on K directly to the ultrapower language,
including zeros and calculations on the *borderline* of a given price.
For this purpose we offer `reprK : K → Hy ℝ`, preserving these operations
up to **eventual equality**, and define budget relations on K via this embedding.

This is an auxiliary device; we need no definability or uniformity. Equality
for each input separately does *not* give simultaneous equalities, and do
not expect the embedding to respect additional operations like exp or
cutoffs, or the integer part.

## API guide

* `reads_reprK`, `reprK_add` etc., `reprK_le`, `reprK_mon`.
* Compare growth in K: `x ≲ₖ[b] y` (`KBound`), `x ≺ₖ[b] y`
  (`KStrict`: not the opposite bound; implies `y ≠ 0`),
  `x ≐ₖ[b] y` (`KSame`: both bounds), `x ≺ₖ₀[b] y`
  (`KLittle`: strict or both zero). Support `calc`.
  Omitting `[b]` gives base budget (bound up to real constant:
  `kbound_iff`, `kstrict_one_iff`).
* `price_iff_kbound`, `high_iff_kstrict`, `low_iff_kbound`,
  `exactPrice_iff_ksame` for the `thin` budget.
* Compatibility with arbitrary representatives: `Reads.kbound_iff`,
  `Reads.kstrict_iff`, `Reads.kbound_one`, `Reads.kstrict_one`.
  Don't forget the caveats when both K-values are zero!
* `KHuge`, `kpoly`, `ksubpow` analogous to level 0 `Huge`, `Budget.poly`,
  `Budget.subpow`. E.g. `Reads.kpoly_eq`, `KHuge.bound_subpow_iff`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

open Ultra
variable [Zoom]

namespace SectionAux

/-!
## Constructing the section

Consider the residue map `res` from moderate families of reals to K.
Take a maximal subring S of the moderates containing the reals and
monomials, on which `res` is injective up to eventual equality. We show
it is surjective too, by lifting simple roots.
-/

def moderates : Subring (UIdx → ℝ) where
  carrier := {f | Moderate @f}
  zero_mem' := Moderate.const 0
  one_mem' := Moderate.const 1
  add_mem' hx hy := Moderate.add hx hy
  mul_mem' hx hy := Moderate.mul hx hy
  neg_mem' hx := Moderate.neg hx

def M : Type := ↥moderates

instance : CommRing M := inferInstanceAs (CommRing moderates)

def pt (i : UIdx) : M →+* ℝ :=
  (Pi.evalRingHom _ i).comp moderates.subtype

abbrev raw (x : M) : Hy ℝ := fun [i : UIdx] => pt i x

theorem mod_raw (x : M) : Moderate (raw x) := x.property

def res : M →+* K where
  toFun x := K.of (raw x)
  map_zero' := Reads.zero.of_eq
  map_one' := Reads.one.of_eq
  map_add' x y := ((mod_raw x).reads.add (mod_raw y).reads).of_eq
  map_mul' x y := ((mod_raw x).reads.mul (mod_raw y).reads).of_eq

theorem reads_raw (x : M) : Reads (res x) (raw x) := (mod_raw x).reads

def cst : ℝ →+* M where
  toFun c := ⟨fun _ => c, Moderate.const _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem res_cst (c : ℝ) : res (cst c) = K.real c := (Reads.real c).of_eq

def mono : Multiplicative ℝ →* M where
  toFun p := ⟨@stepR _ p.toAdd, moderate_stepR _⟩
  map_one' := Subtype.ext (funext fun i => @stepR_zero _ i)
  map_mul' p q := Subtype.ext (funext fun i => @stepR_add _ i p.toAdd q.toAdd)

theorem res_mono (p : ℝ) : res (mono (.ofAdd p)) = mon p := (Reads.mon p).of_eq

def Good (S : Subring M) : Prop :=
  ∀ x ∈ S, res x = 0 → Ev (raw x = 0)

-- The ring of finite sums of real multiples of monomials works.

def realize : AddMonoidAlgebra ℝ ℝ →+* M :=
  AddMonoidAlgebra.liftNCRingHom cst mono fun _ _ => Commute.all ..

theorem realize_single (p c : ℝ) :
    realize (.single p c) = cst c * mono (.ofAdd p) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

theorem good_range : Good realize.range := by
  rintro _ ⟨f, rfl⟩ hz
  let s := f.coeff.support
  rcases Finset.eq_empty_or_nonempty s with hem | hn
  · unfold s at hem
    rw [← f.sum_coeff_single, Finsupp.sum, hem, Finset.sum_empty, map_zero]
    exact .of_forall rfl
  · -- The first term dominates.
    let p := s.min' hn
    have hp : p ∈ s := s.min'_mem hn
    suffices h : ExactPrice p (res (realize f)) from (h.ne_zero hz).elim
    rw [← f.sum_coeff_single, Finsupp.sum, map_sum, map_sum, ← Finset.add_sum_erase _ _ hp]
    have hterm (q : ℝ) (hq : q ∈ s) :
        ExactPrice q (res (realize (.single q (f.coeff q)))) := by
      rw [realize_single, map_mul, res_cst, res_mono]
      simpa only [zero_add] using
        (ExactPrice.real (Finsupp.mem_support_iff.mp hq)).mul (ExactPrice.mon q)
    refine (hterm p hp).add (.sum fun q hq => ?_)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact (hterm q hmem).price.high (lt_of_le_of_ne (s.min'_le q hmem) hne.symm)

theorem exists_maximal : ∃ S, realize.range ≤ S ∧ Maximal Good S := by
  refine zorn_le_nonempty₀ {S | Good S} ?_ _ good_range
  intro c hc hchain T hT
  refine ⟨sSup c, ?_, fun _ => le_sSup⟩
  intro x hx
  obtain ⟨S, hS, hxS⟩ := (Subring.mem_sSup_of_directedOn ⟨T, hT⟩ hchain.directedOn).mp hx
  exact (show Good S from hc hS) x hxS

open Polynomial

theorem res_surjective : Function.Surjective res := by
  intro a
  obtain ⟨x, hx⟩ := exists_reads a
  exact ⟨⟨@x, hx.moderate⟩, hx.of_eq⟩

-- Pointwise IVT between points of the same residue.

theorem root_ivt {p : Polynomial M} {x y : M} (h : res y = res x)
    (hsgn : Ev (0 ∈ Set.uIcc (raw (p.eval x)) (raw (p.eval y)))) :
    ∃ z, res z = res x ∧ Ev (raw (p.eval z) = 0) := by
  have hpt : Ev (fun [i : UIdx] =>
      ∃ t ∈ Set.uIcc (pt i x) (pt i y), p.eval₂ (pt i) t = 0) := by
    filter_upwards [hsgn] with i hi
    apply intermediate_value_uIcc (p.continuous_eval₂ (pt i)).continuousOn
    simpa only [eval₂_at_apply] using hi
  obtain ⟨t, ht⟩ := ev_exists.mp hpt
  have ht' : Reads (res x) t :=
    (reads_raw x).of_flat
      ((((reads_raw y).flat_sub_iff (reads_raw x)).mpr h).of_bound
        (.of_abs_le (ht.mono fun e => Set.abs_sub_left_of_mem_uIcc e.1)))
  let z : M := ⟨@t, ht'.moderate⟩
  refine ⟨z, ht'.of_eq, ?_⟩
  filter_upwards [ht] with i hi
  exact (eval₂_at_apply (pt i) z).symm.trans hi.2

theorem lift_simple {p : Polynomial M} {x : M}
    (hx : res (p.eval x) = 0) (hd : res ((derivative p).eval x) ≠ 0) :
    ∃ z, res z = res x ∧ Ev (raw (p.eval z) = 0) := by
  -- Try an overshooting Newton step.
  obtain ⟨v, hv⟩ := res_surjective (-2 / res ((derivative p).eval x))
  obtain ⟨c, hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add x (v * p.eval x)
  let b := c * v^2 * p.eval x + v * (derivative p).eval x + 1
  have hb : res b < 0 := by
    unfold b
    rw [map_add, map_add, map_mul, hx, mul_zero, zero_add, map_mul, hv,
      div_mul_cancel₀ _ hd, map_one]
    norm_num
  have he : p.eval (x + v * p.eval x) = b * p.eval x := by
    rw [← hc]
    unfold b
    ring
  apply root_ivt (y := x + v * p.eval x)
  · rw [map_add, map_mul, hx, mul_zero, add_zero]
  rw [he]
  filter_upwards [(reads_raw b).ev_lt .zero hb] with i hi
  rcases le_total (pt i (p.eval x)) 0 with h | h
  · exact Set.mem_uIcc_of_le h (mul_nonneg_of_nonpos_of_nonpos hi.le h)
  · exact Set.mem_uIcc_of_ge (mul_nonpos_of_nonpos_of_nonneg hi.le h) h

/-!
Fix S and consider polynomial relations at a value in K. We say there's
a relation if there's one with leading coefficient nonzero in K. We can
lift the value so a shortest relation holds exactly (eventually), since
its derivative doesn't give a shorter relation. Then *all* polynomials
vanishing in K vanish on the lift eventually, by pseudo-division.
-/

section

-- `incl` will be the inclusion of S into M.

variable {R : Type} [CommRing R] (incl : R →+* M)

def evl (x : M) : R[X] →+* M := eval₂RingHom incl x

theorem evl_eq (p : R[X]) (x : M) :
    evl incl x p = (p.map incl).eval x :=
  (eval_map incl x).symm

theorem evl_C (x : M) (a : R) : evl incl x (C a) = incl a := eval₂_C incl x

theorem evl_X (x : M) : evl incl x X = x := eval₂_X incl x

theorem evl_const {p : R[X]} (hp : p.natDegree = 0) (x : M) :
    evl incl x p = incl p.leadingCoeff := by
  calc
    _ = evl incl x (C (p.coeff 0)) := congrArg _ (eq_C_of_natDegree_eq_zero hp)
    _ = _ := by rw [evl_C, leadingCoeff, hp]

def relation (x : M) (p : R[X]) : Prop :=
  res (incl p.leadingCoeff) ≠ 0 ∧ res (evl incl x p) = 0

def Resolved (z : M) : Prop :=
  ∀ q, relation incl z q →
    ∃ p : R[X], p.natDegree ≤ q.natDegree ∧ res (incl p.leadingCoeff) ≠ 0 ∧
      Ev (raw (evl incl z p) = 0)

theorem resolve [IsAddTorsionFree R] (x : M) :
    ∃ z, res z = res x ∧ Resolved incl z := by
  by_cases h : ∃ p, relation incl x p
  swap
  · exact ⟨x, rfl, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨p, ⟨hlead, hx⟩, hmin⟩ :=
    (measure natDegree).wf.has_min {p | relation incl x p} h
  have hn : p.natDegree ≠ 0 := by
    intro hzero
    rw [evl_const _ hzero] at hx
    exact hlead hx
  have hd : res (evl incl x (derivative p)) ≠ 0 := by
    intro hzero
    refine hmin (derivative p) ⟨?_, hzero⟩ (natDegree_derivative_lt hn)
    rw [leadingCoeff_derivative, map_mul, map_mul, map_natCast, map_natCast]
    exact mul_ne_zero hlead (Nat.cast_ne_zero.mpr hn)
  rw [evl_eq] at hx hd
  rw [← derivative_map] at hd
  obtain ⟨z, hz, he⟩ := lift_simple hx hd
  rw [← evl_eq] at he
  refine ⟨z, hz, fun q hq => ⟨p, ?_, hlead, he⟩⟩
  refine le_of_not_gt (hmin q ⟨hq.1, ?_⟩)
  rw [evl_eq, ← eval₂_at_apply, ← hz, eval₂_at_apply, ← evl_eq]
  exact hq.2

-- If a lower-degree p vanishes or the leading coefficient of q vanishes,
-- cancelLeads gives the value of q times the leading coefficient of p.

theorem evl_cancel {z : M} {p q : R[X]} (hd : p.natDegree ≤ q.natDegree)
    (he : Ev (raw (evl incl z p) = 0 ∨ raw (incl q.leadingCoeff) = 0)) :
    Ev (raw (evl incl z (p.cancelLeads q)) =
      raw (incl p.leadingCoeff * evl incl z q)) := by
  rw [cancelLeads, Nat.sub_eq_zero_of_le hd, pow_zero, mul_one,
    map_sub, map_mul, evl_C, map_mul, map_mul, evl_C]
  unfold raw at *
  filter_upwards [he] with i hi
  rw [map_sub, sub_eq_self, map_mul, map_mul]
  rcases hi with h | h
  · rw [h, mul_zero]
  · rw [h, zero_mul, zero_mul]

theorem descend {z : M} (hz : Resolved incl z)
    (hS : ∀ a, res (incl a) = 0 → Ev (raw (incl a) = 0)) (q : R[X]) :
    res (evl incl z q) = 0 → Ev (raw (evl incl z q) = 0) := by
  induction q using (measure natDegree).wf.induction with
  | h q ih =>
    rcases Nat.eq_zero_or_pos q.natDegree with hdeg | hdeg
    · rw [evl_const _ hdeg]
      exact hS _
    intro hq
    obtain ⟨p, hd, hn, he⟩ :
        ∃ p : R[X], p.natDegree ≤ q.natDegree ∧ res (incl p.leadingCoeff) ≠ 0 ∧
          Ev (raw (evl incl z p) = 0 ∨ raw (incl q.leadingCoeff) = 0) := by
      by_cases h : res (incl q.leadingCoeff) = 0
      · refine ⟨1, by rw [natDegree_one]; exact Nat.zero_le _, ?_, (hS _ h).mono Or.inr⟩
        rw [leadingCoeff_one, map_one, map_one]
        exact one_ne_zero
      · obtain ⟨p, hd, hn, he⟩ := hz q ⟨h, hq⟩
        exact ⟨p, hd, hn, he.mono Or.inl⟩
    have heq := evl_cancel incl hd he
    have hc : Ev (raw (evl incl z (p.cancelLeads q)) = 0) := by
      apply ih _ (natDegree_cancelLeads_lt_of_natDegree_le_natDegree hd hdeg)
      rw [(reads_raw _).eq (reads_raw _) heq, map_mul, hq, mul_zero]
    have hn' : Ev (raw (incl p.leadingCoeff) ≠ 0) :=
      nz_of_not_flat (mt (reads_raw _).flat_iff.mp hn)
    filter_upwards [heq, hc, hn'] with i heq hc hn
    exact (mul_eq_zero.mp (heq.symm.trans hc)).resolve_left hn

end

def S : Subring M := exists_maximal.choose

theorem range_le : realize.range ≤ S := exists_maximal.choose_spec.1
theorem maxS : Maximal Good S := exists_maximal.choose_spec.2

theorem onto (a : K) : ∃ z ∈ S, res z = a := by
  have : IsAddTorsionFree M :=
    Function.Injective.isAddTorsionFree moderates.subtype.toAddMonoidHom moderates.subtype_injective
  have : IsAddTorsionFree S :=
    Function.Injective.isAddTorsionFree S.subtype.toAddMonoidHom S.subtype_injective
  obtain ⟨x, rfl⟩ := res_surjective a
  obtain ⟨z, hz, hr⟩ := resolve S.subtype x
  have hg : Good (evl S.subtype z).range := by
    rintro _ ⟨p, rfl⟩
    exact descend _ hr (fun a => maxS.1 _ a.property) p
  have he : S ≤ (evl S.subtype z).range :=
    fun x hx => ⟨C ⟨x, hx⟩, evl_C ..⟩
  exact ⟨z, maxS.2 hg he ⟨X, evl_X ..⟩, hz⟩

def lift (a : K) : M := (onto a).choose

theorem lift_mem (a : K) : lift a ∈ S := (onto a).choose_spec.1
theorem lift_res (a : K) : res (lift a) = a := (onto a).choose_spec.2

theorem lift_eq {a : K} {x : M} (hx : x ∈ S) (hr : res x = a) :
    Ev (raw (lift a) = raw x) :=
  (maxS.1 _ (S.sub_mem (lift_mem a) hx)
    (by rw [map_sub, lift_res, hr, sub_self])).mono fun e => sub_eq_zero.mp e

end SectionAux

public section

/-! ## The embedding -/

section
open SectionAux

/-- Arbitrary lift to the ultrapower as an ordered field embedding fixing
reals and monomials. This is not uniform in its input. -/
def reprK (a : K) : Hy ℝ := raw (SectionAux.lift a)

theorem reads_reprK (a : K) : Reads a (reprK a) := by
  have h := reads_raw (SectionAux.lift a)
  rw [lift_res] at h
  exact h

theorem reprK_real (c : ℝ) : Ev (reprK (K.real c) = c) := by
  have hm : cst c ∈ S := by
    refine range_le ⟨.single 0 c, ?_⟩
    rw [realize_single, show Multiplicative.ofAdd (0:ℝ) = 1 from rfl, map_one, mul_one]
  exact lift_eq hm (res_cst c)

theorem reprK_mon (p : ℝ) : Ev (reprK (mon p) = stepR p) := by
  have hm : mono (.ofAdd p) ∈ S := by
    refine range_le ⟨.single p 1, ?_⟩
    rw [realize_single, map_one, one_mul]
  exact lift_eq hm (res_mono p)

theorem reprK_add (a b : K) : Ev (reprK (a+b) = reprK a + reprK b) :=
  lift_eq (S.add_mem (lift_mem a) (lift_mem b)) (by rw [map_add, lift_res, lift_res])

theorem reprK_mul (a b : K) : Ev (reprK (a*b) = reprK a * reprK b) :=
  lift_eq (S.mul_mem (lift_mem a) (lift_mem b)) (by rw [map_mul, lift_res, lift_res])

theorem reprK_sub (a b : K) : Ev (reprK (a-b) = reprK a - reprK b) :=
  lift_eq (S.sub_mem (lift_mem a) (lift_mem b)) (by rw [map_sub, lift_res, lift_res])

theorem reprK_neg (a : K) : Ev (reprK (-a) = -reprK a) :=
  lift_eq (S.neg_mem (lift_mem a)) (by rw [map_neg, lift_res])

theorem reprK_pow (a : K) (n : ℕ) : Ev (reprK (a^n) = reprK a ^ n) :=
  lift_eq (S.pow_mem (lift_mem a) n) (by rw [map_pow, lift_res])

end

theorem reprK_zero : Ev (reprK 0 = 0) := by simpa only [map_zero] using reprK_real 0
theorem reprK_one : Ev (reprK 1 = 1) := by simpa only [map_one] using reprK_real 1

theorem reprK_natCast (n : ℕ) : Ev (reprK n = n) := by
  simpa only [map_natCast] using reprK_real n

theorem reprK_ofNat (n : ℕ) [n.AtLeastTwo] : Ev (reprK ofNat(n) = ofNat(n)) := reprK_natCast n

theorem reprK_intCast (n : ℤ) : Ev (reprK n = n) := by
  simpa only [map_intCast] using reprK_real n

theorem reprK_ratCast (q : ℚ) : Ev (reprK q = q) := by
  simpa only [map_ratCast] using reprK_real q

open OfScientific in
theorem reprK_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    Ev (reprK (ofScientific m s e) = ofScientific m s e) := by
  simpa only [Rat.cast_ofScientific] using reprK_ratCast (ofScientific m s e)

theorem reprK_inv (a : K) : Ev (reprK a⁻¹ = (reprK a)⁻¹) := by
  by_cases h : a = 0
  · subst a
    rw [inv_zero]
    exact reprK_zero.mono fun e => by rw [e, inv_zero]
  have hm := reprK_mul a⁻¹ a
  rw [inv_mul_cancel₀ h] at hm
  filter_upwards [hm, reprK_one] with i hm he
  exact eq_inv_of_mul_eq_one_left (hm.symm.trans he)

theorem reprK_div (a b : K) : Ev (reprK (a/b) = reprK a / reprK b) := by
  filter_upwards [reprK_mul a b⁻¹, reprK_inv b] with i hm hi
  rw [div_eq_mul_inv, hm, hi, div_eq_mul_inv]

theorem reprK_zpow (a : K) (n : ℤ) : Ev (reprK (a ^ n) = reprK a ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using reprK_pow a n
  | negSucc n =>
    filter_upwards [reprK_inv (a ^ (n+1)), reprK_pow a (n+1)] with i hi hp
    rw [zpow_negSucc, zpow_negSucc, hi, hp]

theorem reprK_real_smul (c : ℝ) (a : K) : Ev (reprK (c • a) = c * reprK a) := by
  filter_upwards [reprK_real c, reprK_mul (K.real c) a] with i hr hm
  rw [K.real_smul, hm, hr]

theorem reprK_eq {a b : K} : Ev (reprK a = reprK b) ↔ a = b :=
  ⟨(reads_reprK a).eq (reads_reprK b), by rintro rfl; exact .of_forall rfl⟩

theorem reprK_ne {a b : K} : Ev (reprK a ≠ reprK b) ↔ a ≠ b :=
  ev_not.trans (not_congr reprK_eq)

theorem reprK_le {a b : K} : Ev (reprK a ≤ reprK b) ↔ a ≤ b := by
  refine ⟨(reads_reprK a).le (reads_reprK b), fun h => ?_⟩
  rcases h.eq_or_lt with rfl | h
  · exact .of_forall le_rfl
  · exact ((reads_reprK a).ev_lt (reads_reprK b) h).mono le_of_lt

theorem reprK_lt {a b : K} : Ev (reprK a < reprK b) ↔ a < b := by
  simp only [← not_le, ev_not, reprK_le]

theorem reprK_max (a b : K) : Ev (reprK (max a b) = max (reprK a) (reprK b)) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact (reprK_le.mpr h).mono fun e => (max_eq_right e).symm
  · rw [max_eq_left h]
    exact (reprK_le.mpr h).mono fun e => (max_eq_left e).symm

theorem reprK_min (a b : K) : Ev (reprK (min a b) = min (reprK a) (reprK b)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact (reprK_le.mpr h).mono fun e => (min_eq_left e).symm
  · rw [min_eq_right h]
    exact (reprK_le.mpr h).mono fun e => (min_eq_right e).symm

theorem reprK_abs (a : K) : Ev (reprK |a| = |reprK a|) := by
  filter_upwards [reprK_max a (-a), reprK_neg a] with i hm hn
  rw [abs_eq_max_neg, abs_eq_max_neg, hm, hn]

theorem reprK_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    Ev (reprK (∑ i ∈ s, f i) = ∑ i ∈ s, reprK (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reprK_zero
  | insert j s hj ih =>
    filter_upwards [reprK_add (f j) (∑ i ∈ s, f i), ih] with i he ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, he, ih]

theorem reprK_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    Ev (reprK (∏ i ∈ s, f i) = ∏ i ∈ s, reprK (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using reprK_one
  | insert j s hj ih =>
    filter_upwards [reprK_mul (f j) (∏ i ∈ s, f i), ih] with i he ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, he, ih]

omit [Zoom] in
private theorem raw_bin {x x' y y' : Hy ℝ} {r : ℝ → ℝ → Prop}
    (hx : Ev (x = x')) (hy : Ev (y = y')) : Ev (r x y) ↔ Ev (r x' y') :=
  Filter.eventually_congr ((hx.and hy).mono fun h => by rw [h.1, h.2])

theorem reprK_eq_zero {a : K} : Ev (reprK a = 0) ↔ a = 0 :=
  (raw_bin (.of_forall rfl) reprK_zero).symm.trans reprK_eq

theorem reprK_ne_zero {a : K} : Ev (reprK a ≠ 0) ↔ a ≠ 0 :=
  (raw_bin (.of_forall rfl) reprK_zero).symm.trans reprK_ne

theorem reprK_nonneg {a : K} : Ev (0 ≤ reprK a) ↔ 0 ≤ a :=
  (raw_bin reprK_zero (.of_forall rfl)).symm.trans reprK_le

theorem reprK_pos {a : K} : Ev (0 < reprK a) ↔ 0 < a :=
  (raw_bin reprK_zero (.of_forall rfl)).symm.trans reprK_lt

theorem reprK_abs_le {a b : K} : Ev (|reprK a| ≤ |reprK b|) ↔ |a| ≤ |b| :=
  (raw_bin (reprK_abs _) (reprK_abs _)).symm.trans reprK_le

theorem reprK_abs_lt {a b : K} : Ev (|reprK a| < |reprK b|) ↔ |a| < |b| :=
  (raw_bin (reprK_abs _) (reprK_abs _)).symm.trans reprK_lt

/-!
## Budgets over K

For use with the same budget as in `Ultra`. Recall `Budget.base` is the
smallest. The largest budget that's interesting here is `wide` (at which
all nonzero values are on the same footing). Each relation compares growth
of two K-scalars.
-/

/-- Bound up to a factor in the budget. -/
@[expose] def KBound (b : Budget) (x y : K) : Prop := reprK x ≲[b] reprK y

scoped notation:50 x:51 " ≲ₖ[" b "] " y:51 => KBound b x y
scoped notation:50 x:51 " ≲ₖ " y:51 => KBound Budget.base x y

/-- Strict domination (`y ≠ 0`). -/
@[expose] def KStrict (b : Budget) (x y : K) : Prop := ¬ y ≲ₖ[b] x

scoped notation:50 x:51 " ≺ₖ[" b "] " y:51 => KStrict b x y
scoped notation:50 x:51 " ≺ₖ " y:51 => KStrict Budget.base x y

/-- Same order. -/
@[expose] def KSame (b : Budget) (x y : K) : Prop := x ≲ₖ[b] y ∧ y ≲ₖ[b] x

scoped notation:50 x:51 " ≐ₖ[" b "] " y:51 => KSame b x y
scoped notation:50 x:51 " ≐ₖ " y:51 => KSame Budget.base x y

/-- Strict domination or both zero. -/
@[expose] def KLittle (b : Budget) (x y : K) : Prop := reprK x ≺₀[b] reprK y

scoped notation:50 x:51 " ≺ₖ₀[" b "] " y:51 => KLittle b x y
scoped notation:50 x:51 " ≺ₖ₀ " y:51 => KLittle Budget.base x y

variable {b c : Budget} {x y z w : K} {X Y : Hy ℝ}

theorem KBound.raw (h : x ≲ₖ[b] y) : reprK x ≲[b] reprK y := h
theorem KStrict.raw (h : x ≺ₖ[b] y) : reprK x ≺[b] reprK y := h

theorem kbound_raw (hx : Ev (reprK x = X)) (hy : Ev (reprK y = Y)) :
    x ≲ₖ[b] y ↔ X ≲[b] Y :=
  ⟨fun h =>
    .trans (.of_ev_eq (hx.mono Eq.symm)) (h.raw.trans (.of_ev_eq hy)), fun h =>
    Budget.Bound.trans (.of_ev_eq hx) (h.trans (.of_ev_eq (hy.mono Eq.symm)))⟩

theorem kstrict_raw (hx : Ev (reprK x = X)) (hy : Ev (reprK y = Y)) :
    x ≺ₖ[b] y ↔ X ≺[b] Y :=
  not_congr (kbound_raw hy hx)

theorem ksame_raw (hx : Ev (reprK x = X)) (hy : Ev (reprK y = Y)) :
    x ≐ₖ[b] y ↔ X ≐[b] Y :=
  and_congr (kbound_raw hx hy) (kbound_raw hy hx)

theorem klittle_raw (hx : Ev (reprK x = X)) (hy : Ev (reprK y = Y)) :
    x ≺ₖ₀[b] y ↔ X ≺₀[b] Y :=
  or_congr (raw_bin hx (.of_forall rfl)) (kstrict_raw hx hy)

theorem kbound_total (b : Budget) (x y : K) : x ≲ₖ[b] y ∨ y ≲ₖ[b] x :=
  b.total (reprK x) (reprK y)

/-! ### Basic API -/

@[refl] theorem KBound.refl (x : K) : x ≲ₖ[b] x := Budget.Bound.rfl
theorem KBound.rfl : x ≲ₖ[b] x := .refl _

theorem KBound.trans (h : x ≲ₖ[b] y) (g : y ≲ₖ[b] z) : x ≲ₖ[b] z := h.raw.trans g
theorem KBound.mono (h : x ≲ₖ[b] y) (g : b ≤ c) : x ≲ₖ[c] y := h.raw.mono g
theorem KBound.up (h : x ≲ₖ y) : x ≲ₖ[b] y := h.mono (Budget.base_le b)

theorem KBound.of_abs_le (h : |x| ≤ |y|) : x ≲ₖ[b] y :=
  Budget.Bound.of_abs_le (reprK_abs_le.mpr h)

theorem KBound.of_le (hx : 0 ≤ x) (h : x ≤ y) : x ≲ₖ[b] y :=
  Budget.Bound.of_le (reprK_nonneg.mpr hx) (reprK_le.mpr h)

theorem KBound.zero : 0 ≲ₖ[b] y := .of_abs_le (by rw [abs_zero]; exact abs_nonneg _)

theorem KBound.nz (h : x ≲ₖ[b] y) (hx : x ≠ 0) : y ≠ 0 :=
  reprK_ne_zero.mp (h.raw.nz (reprK_ne_zero.mpr hx))

theorem kbound_zero_iff : x ≲ₖ[b] 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => h.nz hx rfl, by rintro rfl; exact .rfl⟩

theorem KBound.real (r : ℝ) : K.real r ≲ₖ[b] 1 :=
  (kbound_raw (reprK_real r) reprK_one).mpr (.const r)

theorem KStrict.bound (h : x ≺ₖ[b] y) : x ≲ₖ[b] y := h.raw.bound
theorem KStrict.nz (h : x ≺ₖ[b] y) : y ≠ 0 := reprK_ne_zero.mp h.raw.nz
theorem KStrict.lt (h : x ≺ₖ[b] y) : |x| < |y| := reprK_abs_lt.mp h.raw.strict.lt

theorem kstrict_zero_iff : 0 ≺ₖ[b] y ↔ y ≠ 0 := not_congr kbound_zero_iff

theorem KStrict.mono (h : x ≺ₖ[c] y) (g : b ≤ c) : x ≺ₖ[b] y := fun e => h (e.mono g)
theorem KStrict.down (h : x ≺ₖ[b] y) : x ≺ₖ y := h.mono (Budget.base_le _)

theorem KStrict.trans_bound (h : x ≺ₖ[b] y) (g : y ≲ₖ[b] z) : x ≺ₖ[b] z :=
  fun e => h (g.trans e)

theorem KBound.trans_strict (h : x ≲ₖ[b] y) (g : y ≺ₖ[b] z) : x ≺ₖ[b] z :=
  fun e => g (e.trans h)

theorem KStrict.trans (h : x ≺ₖ[b] y) (g : y ≺ₖ[b] z) : x ≺ₖ[b] z := h.trans_bound g.bound

theorem not_kstrict : ¬ x ≺ₖ[b] y ↔ y ≲ₖ[b] x := not_not

theorem klittle_iff : x ≺ₖ₀[b] y ↔ x = 0 ∨ x ≺ₖ[b] y := or_congr reprK_eq_zero .rfl
theorem KLittle.zero : 0 ≺ₖ₀[b] y := klittle_iff.mpr (.inl rfl)
theorem KStrict.little (h : x ≺ₖ[b] y) : x ≺ₖ₀[b] y := .inr h

theorem KLittle.strict (h : x ≺ₖ₀[b] y) (hy : y ≠ 0) : x ≺ₖ[b] y := by
  rcases klittle_iff.mp h with rfl | h
  · exact kstrict_zero_iff.mpr hy
  exact h

theorem KLittle.bound (h : x ≺ₖ₀[b] y) : x ≲ₖ[b] y := by
  rcases klittle_iff.mp h with rfl | h
  · exact .zero
  exact h.bound

theorem KLittle.mono (h : x ≺ₖ₀[c] y) (g : b ≤ c) : x ≺ₖ₀[b] y :=
  klittle_iff.mpr ((klittle_iff.mp h).imp_right fun h => h.mono g)

theorem KLittle.trans_bound (h : x ≺ₖ₀[b] y) (g : y ≲ₖ[b] z) : x ≺ₖ₀[b] z :=
  klittle_iff.mpr ((klittle_iff.mp h).imp_right fun h => h.trans_bound g)

theorem KBound.trans_little (h : x ≲ₖ[b] y) (g : y ≺ₖ₀[b] z) : x ≺ₖ₀[b] z :=
  klittle_iff.mpr ((klittle_iff.mp g).imp
    (fun e => kbound_zero_iff.mp (e ▸ h)) h.trans_strict)

theorem KLittle.trans (h : x ≺ₖ₀[b] y) (g : y ≺ₖ₀[b] z) : x ≺ₖ₀[b] z := h.trans_bound g.bound

@[refl] theorem KSame.refl (x : K) : x ≐ₖ[b] x := ⟨.rfl, .rfl⟩
theorem KSame.rfl : x ≐ₖ[b] x := .refl _
@[symm] theorem KSame.symm (h : x ≐ₖ[b] y) : y ≐ₖ[b] x := ⟨h.2, h.1⟩

theorem KSame.bound (h : x ≐ₖ[b] y) : x ≲ₖ[b] y := h.1
theorem KSame.trans (h : x ≐ₖ[b] y) (g : y ≐ₖ[b] z) : x ≐ₖ[b] z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem KSame.mono (h : x ≐ₖ[b] y) (g : b ≤ c) : x ≐ₖ[c] y :=
  ⟨h.1.mono g, h.2.mono g⟩

instance : Trans (KSame b) (KSame b) (KSame b) := ⟨KSame.trans⟩
instance : Trans (KSame b) (KBound b) (KBound b) := ⟨fun h g => h.bound.trans g⟩
instance : Trans (KSame b) (KLittle b) (KLittle b) := ⟨fun h g => h.bound.trans_little g⟩
instance : Trans (KSame b) (KStrict b) (KStrict b) := ⟨fun h g => h.bound.trans_strict g⟩
instance : Trans (KBound b) (KSame b) (KBound b) := ⟨fun h g => h.trans g.bound⟩
instance : Trans (KBound b) (KBound b) (KBound b) := ⟨KBound.trans⟩
instance : Trans (KBound b) (KLittle b) (KLittle b) := ⟨fun h g => h.trans_little g⟩
instance : Trans (KBound b) (KStrict b) (KStrict b) := ⟨fun h g => h.trans_strict g⟩
instance : Trans (KLittle b) (KSame b) (KLittle b) := ⟨fun h g => h.trans_bound g.bound⟩
instance : Trans (KLittle b) (KBound b) (KLittle b) := ⟨fun h g => h.trans_bound g⟩
instance : Trans (KLittle b) (KLittle b) (KLittle b) := ⟨KLittle.trans⟩
instance : Trans (KLittle b) (KStrict b) (KStrict b) := ⟨fun h g => h.bound.trans_strict g⟩
instance : Trans (KStrict b) (KSame b) (KStrict b) := ⟨fun h g => h.trans_bound g.bound⟩
instance : Trans (KStrict b) (KBound b) (KStrict b) := ⟨fun h g => h.trans_bound g⟩
instance : Trans (KStrict b) (KLittle b) (KStrict b) := ⟨fun h g => h.trans_bound g.bound⟩
instance : Trans (KStrict b) (KStrict b) (KStrict b) := ⟨KStrict.trans⟩

/-! ### Arithmetic -/

theorem KSame.of_abs_eq (h : |x| = |y|) : x ≐ₖ[b] y :=
  ⟨.of_abs_le h.le, .of_abs_le h.ge⟩

theorem ksame_neg (x : K) : -x ≐ₖ[b] x := .of_abs_eq (abs_neg _)
theorem ksame_abs (x : K) : |x| ≐ₖ[b] x := .of_abs_eq (abs_abs _)

namespace KBound

theorem neg (h : x ≲ₖ[b] y) : -x ≲ₖ[b] y := (ksame_neg _).1.trans h
theorem abs (h : x ≲ₖ[b] y) : |x| ≲ₖ[b] y := (ksame_abs _).1.trans h

theorem add (h : x ≲ₖ[b] z) (g : y ≲ₖ[b] z) : x + y ≲ₖ[b] z :=
  (kbound_raw (reprK_add x y) (.of_forall (Eq.refl (reprK z)))).mpr (h.raw.add g.raw)

theorem sub (h : x ≲ₖ[b] z) (g : y ≲ₖ[b] z) : x - y ≲ₖ[b] z := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, f i ≲ₖ[b] x) :
    ∑ i ∈ s, f i ≲ₖ[b] x :=
  Finset.sum_induction f (fun y => y ≲ₖ[b] x) (fun _ _ => add) zero h

theorem mul (h : x ≲ₖ[b] y) (g : z ≲ₖ[b] w) : x*z ≲ₖ[b] y*w :=
  (kbound_raw (reprK_mul x z) (reprK_mul y w)).mpr (h.raw.mul g.raw)

theorem mul_left (h : x ≲ₖ[b] 1) (g : y ≲ₖ[b] z) : x*y ≲ₖ[b] z := by
  simpa only [one_mul] using h.mul g

theorem mul_right (h : x ≲ₖ[b] y) (g : z ≲ₖ[b] 1) : x*z ≲ₖ[b] y := by
  simpa only [mul_one] using h.mul g

theorem pow (h : x ≲ₖ[b] y) (n : ℕ) : x^n ≲ₖ[b] y^n :=
  (kbound_raw (reprK_pow x n) (reprK_pow y n)).mpr (h.raw.pow n)

end KBound

theorem mul_kbound_mul_iff_right (hz : z ≠ 0) :
    x*z ≲ₖ[b] y*z ↔ x ≲ₖ[b] y :=
  ⟨fun h => by simpa only [mul_inv_cancel_right₀ hz] using h.mul (.refl z⁻¹),
   fun h => h.mul .rfl⟩

theorem mul_kstrict_mul_iff_right (hz : z ≠ 0) :
    x*z ≺ₖ[b] y*z ↔ x ≺ₖ[b] y :=
  not_congr (mul_kbound_mul_iff_right hz)

theorem div_kbound_iff (hz : z ≠ 0) : x/z ≲ₖ[b] y ↔ x ≲ₖ[b] y*z := by
  rw [← mul_kbound_mul_iff_right hz, div_mul_cancel₀ _ hz]

theorem kbound_div_iff (hz : z ≠ 0) : x ≲ₖ[b] y/z ↔ x*z ≲ₖ[b] y := by
  rw [← mul_kbound_mul_iff_right hz, div_mul_cancel₀ _ hz]

theorem inv_kbound_inv_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ ≲ₖ[b] x⁻¹ ↔ x ≲ₖ[b] y := by
  rw [← mul_kbound_mul_iff_right (mul_ne_zero hx hy),
    inv_mul_cancel_left₀ hx, mul_comm x, inv_mul_cancel_left₀ hy]

theorem KBound.inv_rev (h : x ≲ₖ[b] y) (hx : x ≠ 0) : y⁻¹ ≲ₖ[b] x⁻¹ :=
  (inv_kbound_inv_iff hx (h.nz hx)).mpr h

theorem KStrict.inv_rev (h : x ≺ₖ[b] y) (hx : x ≠ 0) : y⁻¹ ≺ₖ[b] x⁻¹ :=
  fun g => h ((inv_kbound_inv_iff h.nz hx).mp g)

theorem KSame.mul (h : x ≐ₖ[b] y) (g : z ≐ₖ[b] w) : x*z ≐ₖ[b] y*w :=
  ⟨h.1.mul g.1, h.2.mul g.2⟩

theorem KSame.inv (h : x ≐ₖ[b] y) : x⁻¹ ≐ₖ[b] y⁻¹ := by
  by_cases hx : x = 0
  · subst x
    rw [kbound_zero_iff.mp h.2]
  exact ⟨h.2.inv_rev (h.1.nz hx), h.1.inv_rev hx⟩

theorem KStrict.mul_bound (h : x ≺ₖ[b] y) (g : z ≲ₖ[b] w) (hw : w ≠ 0) :
    x*z ≺ₖ[b] y*w :=
  ((KBound.refl x).mul g).trans_strict ((mul_kstrict_mul_iff_right hw).mpr h)

theorem KStrict.mul (h : x ≺ₖ[b] y) (g : z ≺ₖ[b] w) : x*z ≺ₖ[b] y*w :=
  h.mul_bound g.bound g.nz

namespace KLittle

theorem neg (h : x ≺ₖ₀[b] y) : -x ≺ₖ₀[b] y := (ksame_neg _).1.trans_little h
theorem abs (h : x ≺ₖ₀[b] y) : |x| ≺ₖ₀[b] y := (ksame_abs _).1.trans_little h

theorem add (h : x ≺ₖ₀[b] z) (g : y ≺ₖ₀[b] z) : x+y ≺ₖ₀[b] z := by
  rcases kbound_total b x y with e | e
  · exact (e.add .rfl).trans_little g
  · exact ((KBound.refl _).add e).trans_little h

theorem sub (h : x ≺ₖ₀[b] z) (g : y ≺ₖ₀[b] z) : x-y ≺ₖ₀[b] z := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, f i ≺ₖ₀[b] x) :
    ∑ i ∈ s, f i ≺ₖ₀[b] x :=
  Finset.sum_induction f (fun y => y ≺ₖ₀[b] x) (fun _ _ => add) zero h

theorem mul_bound (h : x ≺ₖ₀[b] y) (g : z ≲ₖ[b] w) : x*z ≺ₖ₀[b] y*w := by
  rcases klittle_iff.mp h with rfl | h
  · rw [zero_mul]; exact zero
  by_cases hz : z = 0
  · rw [hz, mul_zero]; exact zero
  exact (h.mul_bound g (g.nz hz)).little

end KLittle

namespace KStrict

theorem neg (h : x ≺ₖ[b] y) : -x ≺ₖ[b] y := (ksame_neg _).1.trans_strict h
theorem abs (h : x ≺ₖ[b] y) : |x| ≺ₖ[b] y := (ksame_abs _).1.trans_strict h

theorem add (h : x ≺ₖ[b] z) (g : y ≺ₖ[b] z) : x+y ≺ₖ[b] z :=
  (h.little.add g.little).strict h.nz

theorem sub (h : x ≺ₖ[b] z) (g : y ≺ₖ[b] z) : x-y ≺ₖ[b] z :=
  (h.little.sub g.little).strict h.nz

theorem add_same (h : y ≺ₖ[b] x) : x+y ≐ₖ[b] x := by
  refine ⟨(KBound.refl _).add h.bound, not_kstrict.mp fun g => ?_⟩
  have e := g.sub h
  rw [add_sub_cancel_right] at e
  exact e .rfl

theorem pow (h : x ≺ₖ[b] y) {n : ℕ} (hn : n ≠ 0) : x^n ≺ₖ[b] y^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ', pow_succ']
  exact h.mul_bound (h.bound.pow _) (pow_ne_zero _ h.nz)

end KStrict

theorem pow_kbound_pow_iff {n : ℕ} (hn : n ≠ 0) : x^n ≲ₖ[b] y^n ↔ x ≲ₖ[b] y :=
  ⟨fun h => not_kstrict.mp fun g => g.pow hn h, fun h => h.pow n⟩

/-! ### The base budget -/

private theorem reprK_scaled (r : ℝ) (y : K) :
    Ev (reprK (K.real r * |y|) = r * |reprK y|) := by
  filter_upwards [reprK_mul (K.real r) |y|, reprK_real r, reprK_abs y] with i hm hr hy
  rw [hm, hr, hy]

private theorem scaled_le {r : ℝ} :
    Ev (|reprK x| ≤ r * |reprK y|) ↔ |x| ≤ K.real r * |y| :=
  (raw_bin (reprK_abs _) (reprK_scaled _ _)).symm.trans reprK_le

theorem kbound_iff : x ≲ₖ y ↔ ∃ r : ℝ, 0 < r ∧ |x| ≤ K.real r * |y| :=
  Budget.bound_base.trans <| exists_congr fun _ => and_congr_right fun _ => scaled_le

theorem kbound_one_iff : x ≲ₖ 1 ↔ ∃ r : ℝ, |x| ≤ K.real r := by
  rw [kbound_raw (.of_forall rfl) reprK_one, Budget.bound_base, bound_one_iff]
  exact exists_congr fun _ => (raw_bin (reprK_abs _) (reprK_real _)).symm.trans reprK_le

theorem kstrict_iff : x ≺ₖ y ↔ ∀ r : ℝ, 0 < r → |x| < K.real r * |y| := by
  refine ⟨fun h r hr => ?_, fun h g => ?_⟩
  · rw [← reprK_lt, raw_bin (reprK_abs _) (reprK_scaled _ _)]
    exact h.raw.strict.lt_mul hr
  · obtain ⟨r, hr, e⟩ := kbound_iff.mp g
    apply (h r⁻¹ (inv_pos.mpr hr)).not_ge
    have hr' := K.real_strictMono hr
    rw [map_zero] at hr'
    rwa [map_inv₀, inv_mul_le_iff₀ hr']

theorem kstrict_one_iff : x ≺ₖ 1 ↔ ∀ r : ℝ, 0 < r → |x| < K.real r := by
  simp only [kstrict_iff, abs_one, mul_one]

theorem klittle_base_iff : x ≺ₖ₀ y ↔ ∀ r : ℝ, 0 < r → |x| ≤ K.real r * |y| :=
  Budget.little_base.trans
    ⟨fun h _ hr => scaled_le.mp (h hr), fun h r hr => scaled_le.mpr (h r hr)⟩

theorem KSame.real {r : ℝ} (hr : r ≠ 0) : K.real r ≐ₖ[b] 1 := by
  refine ⟨.real _, ?_⟩
  have h : K.real r⁻¹ * K.real r ≲ₖ[b] K.real r := (KBound.real _).mul_left .rfl
  rwa [← map_mul, inv_mul_cancel₀ hr, map_one] at h

/-! ### Translation between prices and comparisons to monomials -/

variable {p : ℝ}

theorem price_iff_kbound : Price p x ↔ x ≲ₖ[thin] mon p :=
  (reads_reprK x).price_iff.trans (kbound_raw (.of_forall rfl) (reprK_mon p)).symm

theorem high_iff_kstrict : High p x ↔ x ≺ₖ[thin] mon p :=
  (reads_reprK x).high_iff.trans (kstrict_raw (.of_forall rfl) (reprK_mon p)).symm

theorem low_iff_kbound : Low p x ↔ mon p ≲ₖ[thin] x :=
  (reads_reprK x).low_iff.trans (kbound_raw (reprK_mon p) (.of_forall rfl)).symm

theorem exactPrice_iff_ksame : ExactPrice p x ↔ x ≐ₖ[thin] mon p :=
  (reads_reprK x).exactPrice_iff.trans (ksame_raw (.of_forall rfl) (reprK_mon p)).symm

/-!
### Using arbitrary representatives

For budgets at most `wide`, all relations agree with those on raw readings,
unless both residue values are zero. The bound itself agrees for any budget
if the right side has nonzero residue.
-/

theorem ksame_wide (hx : x ≠ 0) : x ≐ₖ[wide] 1 :=
  (ksame_raw (.of_forall rfl) reprK_one).mpr
    ⟨(reads_reprK x).moderate, of_not_flat (mt (reads_reprK x).flat_iff.mp hx)⟩

omit [Zoom] in
private theorem shift_raw {Z : Hy ℝ} (he : (X-Y) ≲[b] Z) (h : Y ≲[b] Z) : X ≲[b] Z := by
  simpa only [sub_add_cancel] using he.add h

theorem Flat.strict_of_reads (h : Flat X) (hy : Reads y Y) (hny : y ≠ 0) : X ≺[wide] Y :=
  fun g => h ((of_not_flat (mt hy.flat_iff.mp hny)).trans g)

namespace Reads

theorem reprK_flat (hx : Reads x X) : Flat (X - reprK x) :=
  (hx.flat_sub_iff (reads_reprK x)).mpr rfl

theorem reprK_bound (hx : Reads x X) : reprK x ≲ X := by
  by_cases hn : x = 0
  · subst x
    exact .trans (.of_ev_eq reprK_zero) .zero
  have he := ((reads_reprK x).flat_sub_iff hx).mpr rfl
  exact Budget.bound_base.mp (shift_raw
    (Budget.bound_base.mpr (he.strict_of_reads hx hn).strict.bound) .rfl)

theorem reprK_same (hx : Reads x X) (hn : x ≠ 0) : reprK x ≐ X :=
  ⟨hx.reprK_bound, Budget.bound_base.mp (shift_raw
    (Budget.bound_base.mpr (hx.reprK_flat.strict_of_reads (reads_reprK x) hn).strict.bound) .rfl)⟩

theorem kbound_iff (hx : Reads x X) (hy : Reads y Y) (hn : y ≠ 0) :
    x ≲ₖ[b] y ↔ X ≲[b] Y :=
  ⟨fun h =>
    shift_raw (b.of_bound (hx.reprK_flat.strict_of_reads hy hn).strict.bound)
      (h.raw.trans (b.of_bound hy.reprK_bound)),
   fun h =>
    (b.of_bound hx.reprK_bound).trans (h.trans (b.of_bound (hy.reprK_same hn).2))⟩

theorem kbound_of (hx : Reads x X) (hy : Reads y Y) (hb : b ≤ wide)
    (h : X ≲[b] Y) : x ≲ₖ[b] y := by
  by_cases hn : y = 0
  · subst y
    exact kbound_zero_iff.mpr (hx.flat_iff.mp ((hy.flat_iff.mpr rfl).of_bound (h.mono hb)))
  exact (hx.kbound_iff hy hn).mpr h

theorem kbound_iff' (hx : Reads x X) (hy : Reads y Y) (hn : x ≠ 0 ∨ y ≠ 0)
    (hb : b ≤ wide) : x ≲ₖ[b] y ↔ X ≲[b] Y :=
  ⟨fun h => (hx.kbound_iff hy (hn.elim h.nz id)).mp h, hx.kbound_of hy hb⟩

theorem kstrict_iff (hx : Reads x X) (hy : Reads y Y) (hn : x ≠ 0 ∨ y ≠ 0)
    (hb : b ≤ wide) : x ≺ₖ[b] y ↔ X ≺[b] Y :=
  not_congr (hy.kbound_iff' hx hn.symm hb)

theorem ksame_iff (hx : Reads x X) (hy : Reads y Y) (hn : x ≠ 0 ∨ y ≠ 0)
    (hb : b ≤ wide) : x ≐ₖ[b] y ↔ X ≐[b] Y :=
  and_congr (hx.kbound_iff' hy hn hb) (hy.kbound_iff' hx hn.symm hb)

theorem klittle_iff (hx : Reads x X) (hy : Reads y Y) (hn : x ≠ 0 ∨ y ≠ 0)
    (hb : b ≤ wide) : x ≺ₖ₀[b] y ↔ X ≺₀[b] Y := by
  constructor
  · intro h
    have hny := hn.elim h.bound.nz id
    exact .inr ((hx.kstrict_iff hy hn hb).mp (h.strict hny))
  · rintro (h|h)
    · rw [hx.eq .zero h]
      exact .zero
    exact ((hx.kstrict_iff hy hn hb).mpr h).little

theorem kbound_one (hx : Reads x X) : x ≲ₖ 1 ↔ X ≲ 1 :=
  (hx.kbound_iff .one one_ne_zero).trans Budget.bound_base

theorem kstrict_one (hx : Reads x X) : x ≺ₖ 1 ↔ X ≺ 1 :=
  (hx.kstrict_iff .one (.inr one_ne_zero) (Budget.base_le _)).trans Budget.strict_base

end Reads

/-! ### Polynomial and subpower budgets -/

/-- Losses polynomial in max(2, H). -/
abbrev kpoly (H : K) : Budget := Budget.poly 0 (reprK H)

/-- Losses smaller than every (standard) positive power of H; base budget if H isn't huge. -/
abbrev ksubpow (H : K) : Budget := Budget.subpow 0 (reprK H)

@[expose] def KHuge (H : K) : Prop := ∀ r : ℝ, K.real r < H

variable {H : K}

theorem Reads.khuge_iff (hx : Reads x X) : KHuge x ↔ Huge 0 X := by
  constructor
  · intro h y hy
    obtain ⟨r, e⟩ := std_zero_iff.mp hy
    filter_upwards [e, (Reads.real r).ev_lt hx (h r)] with i e hi
    rwa [e]
  · intro h r
    obtain ⟨s, hs⟩ := exists_gt r
    exact (K.real_strictMono hs).trans_le ((Reads.real s).le hx ((h.const_lt s).mono le_of_lt))

theorem KHuge.raw (h : KHuge H) : Huge 0 (reprK H) :=
  (reads_reprK H).khuge_iff.mp h

theorem KHuge.one_lt (h : KHuge H) : 1 < H := by simpa only [map_one] using h 1
theorem KHuge.pos (h : KHuge H) : 0 < H := zero_lt_one.trans h.one_lt

theorem khuge_iff (hp : 0 ≤ H) : KHuge H ↔ 1 ≺ₖ H := by
  simp only [KStrict, kbound_one_iff, abs_of_nonneg hp, not_exists, not_le]
  rfl

omit [Zoom] in
private theorem powers_zero (b : Budget) : b.StdPowers 0 := by
  intro d hd X hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  have h := hx.pow n
  simp only [one_pow] at h
  exact .trans (.of_ev_eq (hn.mono fun e => by rw [e])) h

omit [Zoom] in
private theorem base_aux (h : ¬ Huge 0 X) :
    Budget.poly 0 X = Budget.base ∧ Budget.subpow 0 X = Budget.base := by
  have hp := Budget.poly_le_of_not_huge h (powers_zero Budget.base)
  exact ⟨le_antisymm hp (Budget.base_le _),
    le_antisymm ((Budget.subpow_le_poly _ _).trans hp) (Budget.base_le _)⟩

theorem base_of_not_khuge (h : ¬ KHuge H) :
    kpoly H = Budget.base ∧ ksubpow H = Budget.base :=
  base_aux (mt (reads_reprK H).khuge_iff.mpr h)

theorem Reads.kscales (hx : Reads x X) :
    kpoly x = Budget.poly 0 X ∧ ksubpow x = Budget.subpow 0 X := by
  by_cases h : KHuge x
  · have he := hx.reprK_same h.pos.ne'
    exact ((hx.khuge_iff.mp h).scale_eq_of_same h.raw.pos
      ⟨Budget.of_bound _ he.1, Budget.of_bound _ he.2⟩).2
  · obtain ⟨hp, hs⟩ := base_of_not_khuge h
    obtain ⟨hp', hs'⟩ := base_aux (mt hx.khuge_iff.mpr h)
    exact ⟨hp.trans hp'.symm, hs.trans hs'.symm⟩

theorem Reads.kpoly_eq (hx : Reads x X) : kpoly x = Budget.poly 0 X := hx.kscales.1
theorem Reads.ksubpow_eq (hx : Reads x X) : ksubpow x = Budget.subpow 0 X := hx.kscales.2

theorem ksubpow_le_kpoly (H : K) : ksubpow H ≤ kpoly H := Budget.subpow_le_poly _ _

namespace KHuge

variable (h : KHuge H)
include h

theorem same_poly : H ≐ₖ[kpoly H] 1 :=
  (ksame_raw (.of_forall rfl) reprK_one).mpr h.raw.same_poly

theorem strict_subpow : 1 ≺ₖ[ksubpow H] H :=
  (kstrict_raw reprK_one (.of_forall rfl)).mpr h.raw.one_strict

theorem poly_le_iff : kpoly H ≤ b ↔ H ≲ₖ[b] 1 :=
  (h.raw.poly_le_iff (powers_zero b)).trans (kbound_raw (.of_forall rfl) reprK_one).symm

theorem le_subpow_iff : b ≤ ksubpow H ↔ 1 ≺ₖ[b] H :=
  (h.raw.le_subpow_iff (powers_zero b)).trans (kstrict_raw reprK_one (.of_forall rfl)).symm

theorem le_subpow_iff_not : b ≤ ksubpow H ↔ ¬ kpoly H ≤ b :=
  h.raw.le_subpow_iff_not (powers_zero b)

theorem poly_le_iff_lt (hx : KHuge x) : kpoly H ≤ kpoly x ↔ 1 ≺ₖ[ksubpow H] x :=
  (h.raw.poly_le_iff_lt hx.raw).trans (kstrict_raw reprK_one (.of_forall rfl)).symm

theorem subpow_le_iff_poly_le (hx : KHuge x) : ksubpow H ≤ ksubpow x ↔ kpoly H ≤ kpoly x :=
  h.raw.subpow_le_iff_poly_le hx.raw

theorem subpow_lt_poly : ksubpow H < kpoly H := h.raw.subpow_lt_poly

theorem bound_poly_iff :
    x ≲ₖ[kpoly H] y ↔ ∃ n : ℕ, |x| ≤ H^n * |y| := by
  constructor
  · intro hxy
    obtain ⟨d, hd, hb⟩ := h.raw.bound_poly_iff.mp hxy
    obtain ⟨r, hr⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine ⟨n, reprK_le.mp ?_⟩
    filter_upwards [reprK_abs x, reprK_abs y, reprK_pow H n, reprK_mul (H^n) |y|, hr,
      h.raw.one_lt, hb] with i hx hy hp hm hr hH hb
    rw [hx, hm, hp, hy, ← Real.rpow_natCast]
    rw [hr] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hH.le hn.le) (abs_nonneg _))
  · rintro ⟨n, hn⟩
    have hp : H^n ≲ₖ[kpoly H] 1 := by
      simpa only [one_pow] using h.same_poly.1.pow n
    calc
      x ≐ₖ[kpoly H] |x| := (ksame_abs _).symm
      _ ≲ₖ[kpoly H] H^n * |y| := .of_le (abs_nonneg _) hn
      _ ≲ₖ[kpoly H] y := hp.mul_left (.abs .rfl)

private theorem subpow_of_powers (hx : 0 ≤ x) (hpow : ∀ n : ℕ, x^n ≤ H) :
    x ≲ₖ[ksubpow H] 1 := by
  by_contra hn
  have h' : 1 ≺ₖ[ksubpow H] x := hn
  have hx' := (khuge_iff hx).mpr h'.down
  have le : H ≲ₖ[kpoly x] 1 := h.poly_le_iff.mp ((h.poly_le_iff_lt hx').mpr h')
  obtain ⟨n, hn⟩ := hx'.bound_poly_iff.mp le
  rw [abs_of_pos h.pos, abs_one, mul_one] at hn
  exact (pow_lt_pow_right₀ hx'.one_lt (Nat.lt_succ_self n)).not_ge ((hpow _).trans hn)

theorem bound_subpow_iff :
    x ≲ₖ[ksubpow H] y ↔ ∀ n : ℕ, |x|^n ≤ H * |y|^n := by
  constructor
  · intro hxy n
    by_contra! hn
    have hn' : |x|^n ≠ 0 :=
      ((mul_nonneg h.pos.le (pow_nonneg (abs_nonneg _) _)).trans_lt hn).ne'
    have a : |x|^n ≲ₖ[ksubpow H] |y|^n := (hxy.abs.trans (ksame_abs _).2).pow n
    have e := (mul_kstrict_mul_iff_right (a.nz hn')).mpr h.strict_subpow
    rw [one_mul] at e
    exact e ((KBound.of_le (mul_nonneg h.pos.le (pow_nonneg (abs_nonneg _) _)) hn.le).trans a)
  · intro hn
    by_cases hy : y = 0
    · subst y
      rw [kbound_zero_iff]
      simpa only [pow_one, abs_zero, mul_zero, abs_nonpos_iff] using hn 1
    have hr : x/y ≲ₖ[ksubpow H] 1 := by
      refine (ksame_abs _).2.trans (h.subpow_of_powers (abs_nonneg _) fun n => ?_)
      rw [abs_div, div_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hy) _)]
      exact hn n
    rwa [div_kbound_iff hy, one_mul] at hr

theorem strict_poly_iff :
    x ≺ₖ[kpoly H] y ↔ ∀ n : ℕ, H^n * |x| < |y| := by
  simp only [KStrict, h.bound_poly_iff, not_exists, not_le]

theorem strict_subpow_iff :
    x ≺ₖ[ksubpow H] y ↔ ∃ n : ℕ, H * |x|^n < |y|^n := by
  simp only [KStrict, h.bound_subpow_iff, not_forall, not_le]

end KHuge

theorem kpoly_le_wide (H : K) : kpoly H ≤ wide := by
  by_cases h : KHuge H
  · exact h.poly_le_iff.mpr (ksame_wide h.pos.ne').1
  · rw [(base_of_not_khuge h).1]
    exact Budget.base_le _

theorem ksubpow_le_thin (H : K) : ksubpow H ≤ thin := by
  by_cases h : KHuge H
  · exact (h.raw.subpow_le_iff_poly_le Zoom.huge).mpr (kpoly_le_wide H)
  · rw [(base_of_not_khuge h).2]
    exact Budget.base_le _

theorem kpoly_le_thin (h : Price 0 H) : kpoly H ≤ thin := by
  by_cases h' : KHuge H
  · rw [price_iff_kbound, mon_zero] at h
    exact h'.poly_le_iff.mpr h
  · rw [(base_of_not_khuge h').1]
    exact Budget.base_le _

theorem kscales_of_not_price (hp : 0 ≤ H) (h : ¬ Price 0 H) :
    kpoly H = wide ∧ ksubpow H = thin := by
  rw [price_iff_kbound, mon_zero] at h
  have h' : 1 ≺ₖ[thin] H := h
  have hh := (khuge_iff hp).mpr h'.down
  have le := hh.le_subpow_iff.mpr h'
  exact ⟨le_antisymm (kpoly_le_wide H) ((Zoom.huge.subpow_le_iff_poly_le hh.raw).mp le),
    le_antisymm (ksubpow_le_thin H) le⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
