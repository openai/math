module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.GlueRows
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

/-! # The global adapted jet row theorem

Complete the rows at finitely many good primes simultaneously,
and conclude the theorem. We use a pivot criterion to get
unit determinant: at every prescribed place, exhibit for each
row an integral column vanishing on all earlier rows and pairing
to a unit with the current one.

* For every row except last, the construction is via model jet
  surjectivity, comparing leading jet stratum to that over the
  field using that scalar's norm.
* For the last, such a column is obtained by normalizing
  any nonzero vector with enough vanishing. We select the
  completing row directly to have unit pairings with these local
  columns, by approximation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux

open Matrix Real AG
open OAI.NumberTheory.RankCircuits.EC (Pt)
set_option autoImplicit false

variable {E : Curve} {P : E.Point KB} {F : NF} {S : Finset Nat.Primes}
variable {n i j : ℕ} {τ : KB} {C D : ℝ}

private structure Success (F : NF) (S : Finset Nat.Primes) (P : E.Point KB)
    (τ : KB) (i : Fin n) (C D : ℝ) (a : Fin n → KB) : Prop extends Global F P i.val C D a where
  leading (hi : i.val+1 < n) : Leading P τ i.val a
  pivot {p} (hg : E.Good p) (hS : p ∈ S) (w : Sector F (some p)) :
    ∃ x, (∀ l, w.lift.abs (x l) ≤ 1) ∧
      E.Van P.toProj i.val (E.bandSec KB n x) ∧ w.lift.abs (a ⬝ᵥ x) = 1

private lemma success_lead [BandStack] {i : Fin n} {a : Fin n → KB}
    (hτ : Scale F S P n τ) (hi : i.val+1 < n)
    (ha : Global F P i.val C D a) (hl : Leading P τ i.val a) :
    Success F S P τ i C D a := by
  refine ⟨ha,fun _ => hl,?_⟩
  intro p hg hS w
  let v := w.lift
  have := hg.smooth_V v
  let Q := E.liftV v P
  obtain ⟨z,hz⟩ := E.bandJets_surjective Q hi
    (fun k => if k.val = i.val then 1 else 0)
  have e (k : Fin (i.val+1)) :
      E.jet Q k.val (E.bandSec v.V n z) = if k.val = i.val then 1 else 0 :=
    (E.bandJets_mulVec ..).symm.trans (congrFun hz k)
  have vz : E.Van Q i.val (E.bandSec v.V n z) :=
    van_iff.mpr fun k hk => (e ⟨k,by omega⟩).trans (ite_eq_right hk.ne)
  have ez : E.jet Q i.val (E.bandSec v.V n z) = 1 :=
    (e ⟨i.val,by omega⟩).trans (ite_eq_left rfl)
  have emap : Q.map v.V.subtype = P.toProj := E.map_liftV v P
  have vx := vz.extend (E.bandSec_mem ..) v.V.subtype
  have ex := vz.map_jet (E.bandSec_mem ..) v.V.subtype
  rw [emap, extend_bandSec] at vx
  rw [ez, map_one, emap, extend_bandSec] at ex
  refine ⟨v.V.subtype ∘ z, fun l => v.V_le (z l), vx, ?_⟩
  rw [hl _ vx, map_mul, hτ.good hg hS, ← E.abs_factor_liftV v hg,
    ← map_pow, ← map_mul, ← ex, map_one]

/-! ## Completing row -/

private lemma lastpivot (P : E.Point KB) (i : Fin n)
    {p} (v : Abs (some p)) :
    ∃ (l : Fin n) (x : Fin n → KB), x l = 1 ∧ (∀ j, v.abs (x j) ≤ 1) ∧
      E.Van P.toProj i.val (E.bandSec KB n x) := by
  let L := (E.bandJets P.toProj n i.val).mulVecLin
  have : ¬ Function.Injective L := fun h =>
    i.isLt.not_ge (by simpa using L.finrank_le_finrank_of_injective h)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at this
  push Not at this
  obtain ⟨y,hy,hne⟩ := this
  obtain ⟨l,-,hl⟩ := Finset.exists_max_image Finset.univ (fun j => v.abs (y j))
    ⟨i, Finset.mem_univ i⟩
  have nz : y l ≠ 0 := by
    intro h
    apply hne
    funext j
    refine v.abs.eq_zero.mp (le_antisymm ?_ (v.abs.nonneg _))
    simpa [h] using hl j (Finset.mem_univ j)
  have vv := (E.bandJets_van ..).mp hy
  refine ⟨l,(y l)⁻¹ • y, inv_mul_cancel₀ nz, fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (v.abs.pos nz), mul_one]
    exact hl j (Finset.mem_univ j)
  · rw [map_smul]
    exact vv.smul _

private structure EndRow (F : NF) (S : Finset Nat.Primes) (P : E.Point KB)
    (i : Fin n) (a : Fin n → KB) : Prop where
  field (l) : a l ∈ F
  integral (l) : IsIntegral ℤ (a l)
  bound (v : Abs none) (l) : v.abs (a l) ≤ exp (fee F S)
  pivot {p} (hS : p ∈ S) (w : Sector F (some p)) :
    ∃ x, (∀ l, w.lift.abs (x l) ≤ 1) ∧
      E.Van P.toProj i.val (E.bandSec KB n x) ∧ w.lift.abs (a ⬝ᵥ x) = 1

private lemma endrow (F : NF) (S : Finset Nat.Primes) (P : E.Point KB) (i : Fin n) :
    ∃ a, EndRow F S P i a := by
  choose l x hx using fun p (w : Sector F (some p)) => lastpivot P i w.lift
  let d : Seat F → Fin n → KB
    | ⟨none,_⟩ => 0
    | ⟨some p,w⟩ => Pi.single (l p w) 1
  have hd (j) : ∀ s, d s j ∈ F
    | ⟨none,_⟩ => zero_mem _
    | ⟨some _,_⟩ => by simp [d, Pi.single_apply]; split <;> simp
  have bd (j p) (v : Abs (some p)) : v.abs (d (seat F v) j) ≤ 1 := by
    simp [d, seat, Pi.single_apply]
    split <;> simp
  choose a ha hf hs hi using fun j => approx0 S (hd j) (FinTail.of_all (bd j))
  refine ⟨a,ha, fun j => (Abs.integral_iff _).mpr ?_,
    fun v j => by simpa [seat, d] using hi j v, ?_⟩
  · intro p v
    rw [← sub_add_cancel (a j) (d (seat F v) j)]
    exact (v.nonarch ..).trans (max_le (hf j p v) (bd j p v))
  · intro p hS w
    obtain ⟨eq,b,v⟩ := hx p w
    refine ⟨x p w,b,v,?_⟩
    let z := d (seat F w.lift)
    have ez : z ⬝ᵥ x p w = 1 := by
      unfold z
      rw [seat_lift]
      exact (single_dotProduct _ 1 (l p w)).trans (by rw [eq, one_mul])
    have hlt : w.lift.abs ((a-z) ⬝ᵥ x p w) < w.lift.abs 1 := by
      rw [map_one]
      refine abs_sum_lt _ _ one_pos (fun j _ => ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (w.lift.abs.nonneg _) (b j))
        (hs j p hS _)
    rw [← sub_add_cancel a z, add_dotProduct, ez, w.lift.nonarch.add_eq_right_of_lt w.lift.abs.map_neg hlt, map_one]

private def torusCost : ℝ := Metric.diam (Set.univ : Set Pt) ^ 2

private lemma torusCost_nn : 0 ≤ torusCost := sq_nonneg _

private lemma Trial.allow_last (t : Trial E n) (P : E.Point KB) (d : ℝ)
    (i : Fin n) (hi : ¬ i.val + 1 < n) :
    t.B * exp (d * √n) ≤ t.allow P torusCost (torusCost + d) i.val := by
  let x := dist (E.arch t.σ P) t.a
  have hx : x ≤ Metric.diam (Set.univ : Set Pt) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)
  have h1 : t.c * n * x ^ 2 ≤ torusCost * n := by
    rw [mul_comm torusCost]
    exact mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) t.hi)
      (pow_le_pow_left₀ dist_nonneg hx _) (sq_nonneg _) (Nat.cast_nonneg _)
  have h2 : (n : ℝ) ≤ jetErr n i.val + √n := by
    refine le_trans ?_ (add_le_add (jetErr_lower (Nat.cast_nonneg _)
      (Nat.cast_le.mpr i.isLt.le)) (sqrt_lower (Fin.pos i)))
    exact_mod_cast (not_lt.mp hi)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) t.nonneg
  change _ ≤ -t.c * n * x ^ 2 + _ + _ + _
  linarith only [h1, mul_le_mul_of_nonneg_left h2 torusCost_nn,
    mul_nonneg (Nat.cast_nonneg n) (E.height_nonneg P)]

private lemma Trial.coeff_bound (t : Trial E n)
    {K : ℝ} (band : E.BandBound n t.σ.av K) (l) :
    t.σ.av.abs (t.x l) ≤ K * t.B := by
  refine band.lower ?_ l
  intro Q
  obtain ⟨Q,rfl⟩ := (E.project KB).surjective Q
  refine (t.est Q).trans (mul_le_of_le_one_right t.nonneg
    (exp_le_one_iff.mpr ?_))
  rw [neg_mul, neg_mul, neg_nonpos]
  exact mul_nonneg (mul_nonneg t.lo (Nat.cast_nonneg _)) (sq_nonneg _)

private abbrev HasBand (E : Curve) (n : ℕ) (B : ℝ) :=
  ∀ v : Abs none, E.BandBound n v (exp (B * √n))

private lemma success_end {B : ℝ} (band : HasBand E n B) (i : Fin n)
    (hi : ¬ i.val + 1 < n) {a} (ha : EndRow F S P i a) :
    Success F S P τ i torusCost (torusCost + (fee F S + 2 + B)) a := by
  refine ⟨⟨ha.field,ha.integral,?_⟩,fun h => (hi h).elim,fun _ => ha.pivot⟩
  intro t
  let A := exp (fee F S) * (exp (B * √n) * t.B)
  have hA : 0 ≤ A := mul_nonneg (exp_nonneg _) (mul_nonneg (exp_nonneg _) t.nonneg)
  refine le_trans ?_ (t.allow_last P _ i hi)
  refine (t.σ.av.sum_le _ hA (fun l _ => ?_)).trans ?_
  · rw [map_mul]
    exact mul_le_mul (ha.bound ..) (t.coeff_bound (band _) l)
      (t.σ.av.abs.nonneg _) (exp_nonneg _)
  · unfold A
    rw [archLoss_none, Finset.card_univ, Fintype.card_fin, add_mul, exp_add,
      mul_comm t.B, mul_assoc, ← mul_assoc (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (many_fee (Fin.pos i) (fee_nonneg ..))
      (mul_nonneg (exp_nonneg _) t.nonneg)

/-! ## Success implies row claims -/

private lemma Success.mono {i : Fin n} {a} (h : Success F S P τ i C D a)
    {C' D' : ℝ} (hc : C ≤ C') (hd : D ≤ D') :
    Success F S P τ i C' D' a :=
  ⟨h.toGlobal.mono i.isLt.le hc hd,h.leading,h.pivot⟩

variable {J : Matrix (Fin n) (Fin n) KB}

private lemma det_mem {I : Type*} [Fintype I] [DecidableEq I]
    {T : Type*} [SetLike T KB] [SubringClass T KB] {R : T}
    {A : Matrix I I KB} (h : ∀ i j, A i j ∈ R) :
    A.det ∈ R := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => h ..)

private lemma det_le {p} (v : Abs (some p))
    (h : ∀ i j, v.abs (J i j) ≤ 1) :
    v.abs J.det ≤ 1 :=
  v.mem_V.mp (det_mem fun i j => v.mem_V.mpr (h i j))

variable (hJ : ∀ i, Success F S P τ i C D (J i))
include hJ

private lemma mulVec_zero_of_van {x} (hv : E.Van P.toProj j (E.bandSec KB n x))
    (hj : j < n) (i : Fin n) (hi : i.val < j) : (J *ᵥ x) i = 0 := by
  rw [mulVec, (hJ i).leading (by omega) x (hv.mono hi.le), hv.jet_zero hi, mul_zero]

private lemma det_abs {p} (hg : E.Good p) (hS : p ∈ S) (v : Abs (some p)) :
    v.abs J.det = 1 := by
  let w := v.restr F
  have e : v.restr F = w.lift.restr F := w.restr_lift.symm
  rw [AV.restr_eq_iff.mp e _ (det_mem fun i => (hJ i).field)]
  refine le_antisymm (det_le _ (fun i j =>
    (Abs.integral_iff _).mp ((hJ i).integral j) _ _)) ?_
  choose x hx vx eq using fun i => (hJ i).pivot hg hS w
  let X := Matrix.of (fun i j => x j i)
  have tri : (J * X).BlockTriangular OrderDual.toDual :=
    fun i j hij => mulVec_zero_of_van hJ (vx j) j.isLt i hij
  have h : w.lift.abs (J * X).det = 1 := by
    rw [det_of_isLowerTriangular _ tri, map_prod]
    exact Finset.prod_eq_one fun i _ => eq i
  rw [← h, det_mul, map_mul]
  exact mul_le_of_le_one_right (w.lift.abs.nonneg _) (det_le _ (fun i j => hx j i))

private lemma arithmetic {p} (hg : E.Good p) (hS : p ∈ S)
    {S' : Finset Nat.Primes} (hsub : S' ⊆ S) :
    E.JetRowsInt F S' J := by
  refine ⟨?_, fun i => (hJ i).integral, fun i => (hJ i).field,
    fun hg' hs => det_abs hJ hg' (hsub hs)⟩
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h := det_abs hJ hg hS Classical.ofNonempty
  intro h0
  rw [h0, map_zero] at h
  exact zero_ne_one h

private lemma flag (hu : IsUnit J) (hne : τ ≠ 0) : E.JetRowsFlag P J := by
  refine ⟨hu, ?_⟩
  intro k hk x
  rw [cutRows_mulVec_zero_iff]
  refine ⟨?_, fun hv => mulVec_zero_of_van hJ hv hk⟩
  induction k with
  | zero => exact fun _ => van_zero_order
  | succ k ih =>
    intro h
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hv := ih hk' (fun i hi => h i (Nat.lt_succ_of_lt hi))
    apply hv.succ_iff.mpr
    have e := h ⟨k,hk'⟩ (Nat.lt_succ_self _)
    rw [mulVec, (hJ ⟨k,hk'⟩).leading hk x hv] at e
    exact (mul_eq_zero.mp e).resolve_left hne

private lemma arch {B : ℝ} (hB : 0 ≤ B) (band : HasBand E n B) :
    E.JetRowsArch P C (D+B) J where
  peak {σ a L c} lo hi {x} h i :=
    ((hJ i).mono le_rfl (le_add_of_nonneg_right hB)).arch
      ⟨σ,x,a,L,c,lo,hi,h⟩
  bound v i j := by
    obtain ⟨σ,rfl⟩ := Emb.av_surjective v
    let t : Trial E n :=
      ⟨σ, Pi.single j 1, 0, exp (B * √n), 0, le_rfl, zero_le_one,
        fun Q => by simpa using (band σ.av).single j Q.toProj⟩
    have h := (hJ i).arch t
    simp only [Trial.allow, t, dotProduct_single, mul_one, neg_zero,
      zero_mul, zero_add] at h
    rw [add_mul, ← add_assoc, exp_add, mul_comm]
    exact h

omit hJ

public theorem jetRow_service [CubeLaw] [BandAPI] [BandStack] : JetRowThm := by
  constructor
  intro E
  obtain ⟨p,hp⟩ := E.eventually_good.exists
  obtain ⟨C,hC,g⟩ := globals E
  obtain ⟨B,hB,b⟩ := BandAPI.bound E
  refine ⟨max C torusCost, hC.trans (le_max_left ..), fun F S => ?_⟩
  let T := insert p S
  obtain ⟨D,hD,f⟩ := g F T
  let D' := torusCost + (fee F T + 2 + B)
  refine ⟨max D D' + B, add_nonneg (hD.trans (le_max_left ..)) hB.le,
    fun P hP n => ?_⟩
  have band : HasBand E n B := fun v => b n none v
  have suc : ∃ τ, τ ≠ 0 ∧ ∀ i : Fin n, ∃ a,
      Success F T P τ i (max C torusCost) (max D D') a := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨1,one_ne_zero,fun i => Fin.elim0 i⟩
    obtain ⟨τ,hτ,r⟩ := f P hP hn
    refine ⟨τ,hτ.ne,fun i => ?_⟩
    by_cases hi : i.val+1 < n
    · obtain ⟨a,ha,hl⟩ := r i.val i.isLt
      exact ⟨a,(success_lead hτ hi ha hl).mono (le_max_left ..) (le_max_left ..)⟩
    · obtain ⟨a,ha⟩ := endrow F T P i
      exact ⟨a,(success_end band i hi ha).mono (le_max_right ..) (le_max_right ..)⟩
  obtain ⟨τ,hne,r⟩ := suc
  choose rows hrows using r
  let J := Matrix.of rows
  have ar : E.JetRowsInt F S J :=
    arithmetic hrows hp (Finset.mem_insert_self ..) (Finset.subset_insert ..)
  exact ⟨J,ar,flag hrows ar.unit hne,arch hrows hB.le band⟩

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
