module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonTests
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Simultaneous construction

First choose the four centers and solve the balance. Then match the
potentials and assemble all conditions.

# Placing the four centers

With a positive small parameter:

* the large center and the main one at distance 1;
* right and left satellites, placed at distance asymptotic to L (the main
  orbit length unit) from the main center;
* length units also for the private orbits.

Choose the prograde strengths realizing the tuned main orbit. Check our
smallness regimes both for this orbit and around each private center.
Solve the balance, checking its signs and nondegeneracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

section

def A := tilt 0
def B := tilt 1

lemma A_pos : 0 < A := tilt_prograde
lemma B_neg : B < 0 := tilt_retrograde

abbrev Row := Center → ℝ

def sat (j : Fin 2) : Center := ![2,3] j
def row (l m : ℝ) (s : Two) : Row := ![l,m,s 0,s 1]

lemma row_sat (l m : ℝ) (s : Two) (j : Fin 2) : row l m s (sat j) = s j := by
  fin_cases j <;> rfl

lemma centers {P : Center → Prop} (l : P 0) (m : P 1) (s : ∀ j, P (sat j)) (i : Center) : P i := by
  fin_cases i
  · exact l
  · exact m
  · exact s 0
  · exact s 1

def remoteForce (x a : Row) (W : ℝ) (i : Center) :=
  W - ∑ k, a k / (x i - x k)

-- Around an individual center

def ratioRow (x : Row) (L : ℝ) (i : Center) : Row :=
  fun k => L / (x i - x k)

def privateBank (x a : Row) (L : ℝ) (i : Center) : Bank :=
  (L * remoteForce x a A i / a i, ratioRow x L i,
    fun k => ratioRow x L i k ^ 2 * a k / a i)

structure Seed where
  u : ℝ

namespace Seed

def t (s : Seed) := s.u^10
def L (s : Seed) := s.u^11
def h (s : Seed) := s.u^24
def η (s : Seed) := gap s.h

def large (s : Seed) := A - s.t - s.t^2

def rig (s : Seed) : Rig :=
  ((s.u * (A+s.large), Pi.single 0 (-s.L), Pi.single 0 (s.L*s.u*s.large)), s.L, s.h)

def X (s : Seed) : Row := row 1 0 (fun j => s.L * s.rig.seats j)
def a (s : Seed) (θ : Two) : Row :=
  row (s.large+s.rig.control θ 0/s.u) s.t
    (fun j => s.t * (s.η * (s.rig.tune j + θ j)))

def F (s : Seed) := remoteForce s.X (s.a 0) A

def unitRow (s : Seed) : Row :=
  row (s.u^2) (s.u^12) (fun _ => s.u^397)

def bank (s : Seed) (i : Center) := privateBank s.X (s.a 0) (s.unitRow i) i

lemma X_sat (s : Seed) (j : Fin 2) : s.X (sat j) = s.L * s.rig.seats j :=
  by rw [X,row_sat]

lemma a_sat (s : Seed) (j : Fin 2) (θ : Two) :
    s.a θ (sat j) = s.t * (s.η * (s.rig.tune j + θ j)) := by rw [a,row_sat]

lemma unit_sat (s : Seed) (j : Fin 2) : s.unitRow (sat j) = s.u^397 := by rw [unitRow,row_sat]

lemma L_eq (s : Seed) : s.L = s.t*s.u := pow_succ _ _

lemma a_cd {s : Seed} (g : s.rig.Tuned) : ContDiffAt ℝ ω s.a 0 := by
  apply contDiffAt_pi.mpr
  apply centers
  · exact contDiffAt_const.add
      ((g.control_cd.nmap (ContinuousLinearMap.proj 0)).div_const s.u)
  · exact contDiffAt_const
  · intro j
    simp_rw [a_sat]
    exact contDiffAt_const.mul (contDiffAt_const.mul
      (contDiffAt_const.add (ContinuousLinearMap.proj j : Two →L[ℝ] ℝ).contDiff.contDiffAt))

end Seed

/-! ## Asymptotic tools -/

opaque draw : {u : Hy ℝ // Near (𝓝[>] 0) u} :=
  ⟨_,(exists_near _).choose_spec⟩

def σ : Hy Seed := ⟨draw.val⟩

lemma seed_right : Near (𝓝[>] 0) σ.u := draw.property

lemma seed_pos : Ev (0 < σ.u) := seed_right.mem_of_within

lemma seed_tiny : Tiny σ.u := seed_right.mono (nhdsGT_le_nhdsNE _)

def scale (n : ℤ) : Hy ℝ := σ.u^n

lemma scale_pos (n : ℤ) : Ev (0 < scale n) :=
  seed_pos.mono fun g => zpow_pos g _

lemma scale_ne (n : ℤ) : Ev (scale n ≠ 0) :=
  (scale_pos n).mono fun g => g.ne'

lemma scale_lt {m n : ℤ} (g : m < n) : scale n ≺ scale m := by
  have k : 0 < (n-m).toNat := by omega
  have h : scale (n-m) ≺ 1 := by
    have w := (seed_tiny.pow _ k.ne').tends.qsmall
    rwa [show n-m = ↑(n-m).toNat by omega]
  exact ((h.mul_bound .rfl (scale_ne m)).trans_bound
    (.of_ev_eq (.of_forall (one_mul _)))).qtoL
      (seed_tiny.ne.mono fun e => by unfold scale; rw [← zpow_add₀ e, sub_add_cancel])

structure Lead (n : ℤ) (x : Hy ℝ) (a : ℝ) : Prop where
  limit : x / scale n ⇝₀ a

namespace Lead

variable {m n : ℤ} {x y : Hy ℝ} {a b : ℝ}

lemma as_eq (h : Lead n x a) (e : a = b) : Lead n x b := e ▸ h

lemma congr (h : Lead n x a) (e : Ev (x = y)) : Lead n y a :=
  ⟨h.limit.congr (e.mono fun g => by rw [g])⟩

lemma near (g : x ⇝₀ a) : Lead 0 x a :=
  ⟨g.congr (.of_forall (by intro; rw [scale,zpow_zero,div_one]))⟩

lemma const (a : ℝ) : Lead 0 a a := near (.const _)

lemma tends (h : Lead 0 x a) : x ⇝₀ a :=
  h.limit.congr (.of_forall (by intro; rw [scale,zpow_zero,div_one]))

lemma pure (n : ℤ) : Lead n (scale n) 1 :=
  ⟨(Near.const _).congr ((scale_ne n).mono fun e => (div_self e).symm)⟩

lemma zro (n : ℤ) : Lead n 0 0 := ⟨(Near.const _).congr (.of_forall (zero_div _).symm)⟩

lemma bound (h : Lead n x a) : x ≲ scale n := h.limit.zxRate (scale_ne _)

lemma lower (h : Lead n x a) (ha : a ≠ 0) : scale n ≲ x :=
  (h.limit.zxCompare ha (scale_ne _)).2

lemma ne (h : Lead n x a) (ha : a ≠ 0) : Ev (x ≠ 0) :=
  (h.lower ha).nz (scale_ne _)

lemma pos (h : Lead n x a) (ha : 0 < a) : Ev (0 < x) :=
  ((h.limit.ev_pos ha).and (scale_pos n)).mono fun ⟨k,p⟩ =>
    (div_pos_iff_of_pos_right p).mp k

lemma zero (h : Lead n x a) (e : Ev (x = 0)) : a = 0 :=
  h.limit.eq_of_const (e.mono fun g => by rw [g,zero_div])

lemma small (h : Lead n x 0) : x ≺ scale n :=
  ((h.limit.qsmall.mul_bound .rfl (scale_ne n)).trans_bound
    (.of_ev_eq (.of_forall (one_mul _)))).qtoL
      ((scale_ne n).mono fun e => div_mul_cancel₀ _ e)

lemma drop (h : Lead n x a) (m : ℤ) (lt : m < n := by decide) : Lead m x 0 :=
  ⟨(h.bound.trans_strict (scale_lt lt)).qratio⟩

lemma tiny (h : Lead n x a) (g : 0 < n) (ha : a ≠ 0) : Tiny x :=
  (h.drop 0 g).tends.within (h.ne ha)

lemma neg (h : Lead n x a) : Lead n (-x) (-a) :=
  ⟨h.limit.neg.congr (.of_forall (neg_div ..).symm)⟩

lemma add (h : Lead n x a) (g : Lead n y b) : Lead n (x+y) (a+b) :=
  ⟨(h.limit.add g.limit).congr (.of_forall (add_div ..).symm)⟩

lemma sub (h : Lead n x a) (g : Lead n y b) : Lead n (x-y) (a-b) :=
  ⟨(h.limit.sub g.limit).congr (.of_forall (sub_div ..).symm)⟩

lemma plus (h : Lead n x a) (g : Lead n y 0) : Lead n (x+y) a :=
  (h.add g).as_eq (add_zero _)

lemma minus (h : Lead n x a) (g : Lead n y 0) : Lead n (x-y) a :=
  (h.sub g).as_eq (sub_zero _)

lemma mul (h : Lead n x a) (g : Lead m y b) : Lead (n+m) (x*y) (a*b) :=
  ⟨(h.limit.mul g.limit).congr
    (seed_tiny.ne.mono fun e => by unfold scale; rw [zpow_add₀ e,div_mul_div_comm])⟩

lemma div (h : Lead n x a) (g : Lead m y b) (hb : b ≠ 0) : Lead (n-m) (x/y) (a/b) :=
  ⟨(h.limit.div g.limit hb).congr
    (seed_tiny.ne.mono fun e => by unfold scale; rw [zpow_sub₀ e,div_div_div_comm])⟩

lemma pow (h : Lead n x a) (k : ℕ) : Lead (n*k) (x^k) (a^k) :=
  ⟨(h.limit.pow k).congr
    (.of_forall (by intro; unfold scale; rw [zpow_mul,zpow_natCast,div_pow]))⟩

end Lead

lemma lead_pi {n : ℤ} {v : Hy Row} (g : ∀ i, Lead n (v i) 0) : Lead n ‖v‖ 0 := by
  let w : Hy Row := (scale n)⁻¹ • v
  have k : w ⇝₀ 0 := near_pi.mpr fun i =>
    (g i).limit.congr (.of_forall (by intro; change _ = (scale n)⁻¹ * _; rw [div_eq_inv_mul]))
  exact ⟨(k.norm.qto (norm_zero)).congr
    ((scale_pos n).mono fun p => by
      unfold w
      rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,div_eq_inv_mul])⟩

lemma thin_of_leads {b : Hy Bank} {n : ℤ} (hn : 0 < n) {c : ℝ} (hc : c ≠ 0)
    (t : Lead n b.tilt c) (d : ∀ i, Lead 0 (b.d i) 0)
    (a : ∀ i, Lead (n*6) (b.a i) 0) : Thin b where
  tiny := t.tiny hn hc
  d := near_pi.mpr fun i => (d i).tends
  far := (lead_pi a).small.trans_bound ((t.pow 6).lower (pow_ne_zero _ hc))

/-! ## Tuning scale -/
namespace Seed

lemma param : Lead 1 σ.u 1 := (Lead.pure _).congr (.of_forall (zpow_one _))

lemma t_lead : Lead 10 σ.t 1 := Lead.pure 10
lemma length : Lead 11 σ.L 1 := Lead.pure 11
lemma seed_h : Lead 24 σ.h 1 := Lead.pure 24
lemma gap_lead : Lead 384 σ.η 1 := (seed_h.pow 16).as_eq (one_pow _)

lemma base_large : Lead 0 σ.large A :=
  ((Lead.const A).minus (t_lead.drop 0)).minus ((t_lead.pow 2).drop 0)

lemma main_tilt : Lead 1 σ.rig.bank.tilt (A+A) :=
  (param.mul ((Lead.const A).add base_large)).as_eq (one_mul _)

lemma main_ok : Rig.Small σ.rig := by
  have p := add_pos A_pos A_pos
  refine ⟨thin_of_leads (by decide) p.ne' main_tilt ?_ ?_,
    main_tilt.pos p,(length.drop 0).tends,seed_h.pos zero_lt_one,
    ((seed_h.drop 1).small.trans_bound (main_tilt.lower p.ne'))⟩
  · intro i
    change Lead 0 ((Pi.single 0 (-σ.L) : Row) i) 0
    by_cases g : i = 0
    · exact (length.neg.drop 0).congr (.of_forall (by intro; rw [g,Pi.single_eq_same]))
    · exact (Lead.zro _).congr (.of_forall (by intro; rw [Pi.single_eq_of_ne g]))
  · intro i
    change Lead 6 ((Pi.single 0 (σ.L*σ.u*σ.large) : Row) i) 0
    by_cases g : i = 0
    · exact (((length.mul param).mul base_large).drop 6).congr
        (.of_forall (by intro; rw [g,Pi.single_eq_same]))
    · exact (Lead.zro _).congr (.of_forall (by intro; rw [Pi.single_eq_of_ne g]))

lemma target (j : Fin 2) : σ.rig.target j ⇝₀ side j :=
  ((main_ok.rig.map_nhds Rig.target_cd.continuousAt).qto Rig.target_zero).apply j

lemma seat (j : Fin 2) : Lead 0 (σ.rig.seats j) (side j) :=
  (Lead.near (target j)).plus (((Lead.const (side j)).mul gap_lead).drop 0)

lemma big_delta : Lead 20 (σ.rig.control 0 0 / σ.u) 0 := by
  have k := (main_ok.control_close.map (ContinuousLinearMap.proj 0)).scalar
  have b : σ.rig.control 0 0 ≲ scale 24 := k.qto (.of_forall (sub_zero _))
  have d : Lead 21 (σ.rig.control 0 0) 0 :=
    ⟨(b.trans_strict (scale_lt (by decide))).qratio⟩
  exact (d.div param one_ne_zero).as_eq (zero_div _)

lemma big_defect : Lead 20 (σ.a 0 0 + σ.a 0 1 - A) (-1) :=
  ((big_delta.sub (t_lead.pow 2)).as_eq (by norm_num)).congr (.of_forall (by
    intro
    change _ = σ.large + _ + σ.t - A
    unfold large
    rarith))

lemma big : Lead 0 (σ.a 0 0) A := base_large.plus (big_delta.drop 0)

lemma main : Lead 10 (σ.a 0 1) 1 := t_lead

lemma satellite (j : Fin 2) : Lead 394 (σ.a 0 (sat j)) 1 := by
  have k : Lead 0 (σ.rig.tune j + (0:Two) j) 1 :=
    (Lead.near (show σ.rig.tune j ⇝₀ 1 from main_ok.aim.apply j)).plus (Lead.zro _)
  exact ((t_lead.mul (gap_lead.mul k)).as_eq (by norm_num)).congr
    (.of_forall (σ.a_sat j 0).symm)

/-! ## External forces -/

lemma spot (j : Fin 2) : Lead 11 (σ.X (sat j)) (side j) :=
  ((length.mul (seat j)).as_eq (one_mul _)).congr (.of_forall (σ.X_sat _).symm)

lemma wide : Lead 0 (σ.X 0 - σ.X 1) 1 := (Lead.const 1).minus (Lead.zro _)

lemma far (j : Fin 2) : Lead 0 (σ.X 0 - σ.X (sat j)) 1 :=
  (Lead.const 1).minus ((spot j).drop 0)

lemma inner (j : Fin 2) : Lead 11 (σ.X (sat j) - σ.X 1) (side j) :=
  (spot j).minus (Lead.zro _)

lemma across (j : Fin 2) :
    Lead 11 (σ.X (sat j) - σ.X (sat j.rev)) (2*side j) :=
  ((spot j).sub (spot j.rev)).as_eq (by rw [side_rev]; rarith)

end Seed

lemma twice_ne (j : Fin 2) : 2*side j ≠ 0 := mul_ne_zero (by norm_num) (side_ne _)

lemma Lead.reverse {n : ℤ} {x y : Hy ℝ} {a : ℝ} (h : Lead n (x-y) a) :
    Lead n (y-x) (-a) :=
  h.neg.congr (.of_forall (neg_sub ..))

lemma sum_centers (b : Row) (j : Fin 2) :
    ∑ i, b i = b 0 + b 1 + b (sat j) + b (sat j.rev) := by
  rw [Fin.sum_univ_four]
  fin_cases j
  · rfl
  · exact add_right_comm _ _ _

namespace Seed

lemma F_big : Lead 0 (σ.F 0) A := by
  have v := (main.div wide one_ne_zero).drop 0
  have w (j : Fin 2) := ((satellite j).div (far j) one_ne_zero).drop 0
  refine ((Lead.const A).minus ((v.plus (w 0)).plus (w (0:Fin 2).rev))).congr ?_
  exact .of_forall (by intro; rw [F,remoteForce,sum_centers _ 0,sub_self,div_zero,zero_add])

lemma F_main : Lead 0 (σ.F 1) (A+A) := by
  have v := big.div wide.reverse (neg_ne_zero.mpr one_ne_zero)
  have w (j : Fin 2) :=
    ((satellite j).div (inner j).reverse (neg_ne_zero.mpr (side_ne _))).drop 0
  refine (((Lead.const A).sub ((v.plus (w 0)).plus (w (0:Fin 2).rev))).as_eq
    (by rw [div_neg,div_one,sub_neg_eq_add])).congr ?_
  exact .of_forall (by intro; rw [F,remoteForce,sum_centers _ 0,sub_self,div_zero,add_zero])

lemma F_sat (j : Fin 2) : Lead (-1) (σ.F (sat j)) (-side j) := by
  have l := (big.div (far j).reverse (neg_ne_zero.mpr one_ne_zero)).drop (-1)
  have m := main.div (inner j) (side_ne _)
  have s := ((satellite j.rev).div (across j) (twice_ne _)).drop (-1)
  refine ((((Lead.const A).drop (-1)).sub ((l.add m).plus s)).as_eq ?_).congr ?_
  · have := side_ne j
    field_simp
    rarith [side_sq j]
  exact .of_forall (by intro; rw [F,remoteForce,sum_centers _ j,sub_self,div_zero,add_zero])

/-! ## Private centers -/

lemma unit_big : Lead 2 (σ.unitRow 0) 1 := Lead.pure 2
lemma unit_main : Lead 12 (σ.unitRow 1) 1 := Lead.pure 12

lemma unit_edge (j : Fin 2) : Lead 397 (σ.unitRow (sat j)) 1 :=
  (Lead.pure _).congr (.of_forall (σ.unit_sat j).symm)

lemma private_tilt (i : Center) :
    ∃ c ≠ 0, Lead 2 (σ.bank i).tilt c := by
  induction i using centers with
  | l => exact ⟨_,div_ne_zero (mul_ne_zero one_ne_zero A_pos.ne') A_pos.ne',
      (unit_big.mul F_big).div big A_pos.ne'⟩
  | m => exact ⟨_,div_ne_zero (mul_ne_zero one_ne_zero (add_pos A_pos A_pos).ne') one_ne_zero,
      (unit_main.mul F_main).div main one_ne_zero⟩
  | s j => exact ⟨_,div_ne_zero (mul_ne_zero one_ne_zero (neg_ne_zero.mpr (side_ne _))) one_ne_zero,
      ((unit_edge j).mul (F_sat j)).div (satellite j) one_ne_zero⟩

-- Far-field coefficients and noncollision for any pair

private def Clears (i k : Center) :=
  Lead 0 ((σ.bank i).d k) 0 ∧ Lead 12 ((σ.bank i).a k) 0 ∧
  Ev (σ.X i = σ.X k → i = k)

private lemma diagonal (i : Center) : Clears i i := by
  refine ⟨(Lead.zro _).congr (.of_forall ?_),
    (Lead.zro _).congr (.of_forall ?_),.of_forall (fun _ => rfl)⟩
  · intro; change 0 = σ.unitRow i / (σ.X i-σ.X i); simp
  · intro; change 0 = (σ.unitRow i / (σ.X i-σ.X i))^2 * _ / _; simp

private lemma clears_pair {i k : Center} {m n r d : ℤ} {c b h : ℝ}
    (p : Lead m (σ.a 0 i) c) (hc : c ≠ 0) (q : Lead n (σ.a 0 k) b)
    (u : Lead r (σ.unitRow i) 1) (g : Lead d (σ.X i-σ.X k) h) (hh : h ≠ 0)
    (d0 : 0 < r-d := by decide)
    (d1 : 12 < (r-d)*2+n-m := by decide) : Clears i k := by
  have v := u.div g hh
  exact ⟨v.drop 0 d0,(((v.pow 2).mul q).div p hc).drop 12 d1,
    (g.ne hh).mono fun ne e => False.elim (ne (sub_eq_zero.mpr e))⟩

private lemma clears : ∀ i k, Clears i k := by
  apply centers
  · exact centers (diagonal _) (clears_pair big A_pos.ne' main unit_big wide one_ne_zero)
      (fun j => clears_pair big A_pos.ne' (satellite j) unit_big (far j) one_ne_zero)
  · exact centers (clears_pair main one_ne_zero big unit_main wide.reverse
      (neg_ne_zero.mpr one_ne_zero)) (diagonal _)
      (fun j => clears_pair main one_ne_zero (satellite j) unit_main (inner j).reverse
        (neg_ne_zero.mpr (side_ne _)))
  · intro j
    refine centers (clears_pair (satellite j) one_ne_zero big (unit_edge j)
      (far j).reverse (neg_ne_zero.mpr one_ne_zero))
      (clears_pair (satellite j) one_ne_zero main (unit_edge j) (inner j) (side_ne _)) ?_
    intro k
    rcases show k = j ∨ k = j.rev by fin_cases k <;> fin_cases j <;> decide with rfl | rfl
    · exact diagonal _
    · exact clears_pair (satellite j) one_ne_zero (satellite _) (unit_edge j)
        (across j) (twice_ne _)

lemma thin (i : Center) : Thin (σ.bank i) := by
  obtain ⟨_,hc,t⟩ := private_tilt i
  exact thin_of_leads (by decide) hc t (fun k => (clears i k).1) (fun k => (clears i k).2.1)

end Seed

lemma ev_finite_all {ι : Type} [Finite ι] {P : Hy (ι → Prop)}
    (h : ∀ i, Ev (P i)) : Ev (∀ i, P i) :=
  eventually_all.mpr h

namespace Seed

lemma separated : Ev (Function.Injective σ.X) := by
  have g : Ev (∀ i k, σ.X i = σ.X k → i = k) :=
    ev_finite_all fun i => ev_finite_all fun k => (clears i k).2.2
  exact g.mono fun h _ _ => h _ _

lemma positive : Ev (∀ i, 0 < σ.a 0 i) :=
  ev_finite_all (centers (big.pos A_pos) (main.pos zero_lt_one)
    (fun j => (satellite j).pos zero_lt_one))

end Seed

/-! ## Balancing -/

def Q := -B / A

lemma Q_pos : 0 < Q := div_pos (neg_pos.mpr B_neg) A_pos

lemma Q_mul : Q * A = -B := div_mul_cancel₀ _ A_pos.ne'

def duo (a b : Row) (i : Center) : Hand → ℝ := ![a i,b i]

def mat (x a : Row) := balanceMat x (duo a 0)

def imbal (x a : Row) (p : ℝ) (b : Row) : Row :=
  fun i => b i * remoteForce x a A i + a i * remoteForce x b (p*B) i

/-- Positivity on the kernel cone of the balance system
(homogenize by using p times the prescribed second tilt). -/
def Cone (x a : Row) :=
  ∀ (p : ℝ) (b : Row), 0 ≤ p → ¬(p=0 ∧ b=0) → imbal x a p b = 0 →
    0 < p ∧ ∀ i, 0 < b i

section
variable {x a b : Row} {p : ℝ}

lemma mat_entry (x a : Row) (i k : Center) :
    mat x a i k =
      (if i=k then remoteForce x a A i else 0) - a i / (x i-x k) := by
  unfold mat balanceMat incident
  rw [Matrix.of_apply,Algebra.algebraMap_self_apply]
  rfl

lemma imbal_balance (x a b : Row) : imbal x a 1 b = balance x (duo a b) := by
  funext i
  simp only [imbal, balance, incident, Algebra.algebraMap_self_apply,one_mul]
  rfl

def matL (x a : Row) : Row →L[ℝ] Row :=
  (mat x a).mulVecLin.toContinuousLinearMap

lemma imbal_affine (x a : Row) (p : ℝ) (b : Row) :
    imbal x a p b = matL x a b + (p*B) • a := by
  funext i
  change b i * remoteForce x a A i + a i * (p*B - ∑ k, b k / (x i-x k)) =
    (∑ k, mat x a i k * b k) + (p*B)*a i
  have z : ∑ k, a i / (x i-x k) * b k = a i * ∑ k, b k / (x i-x k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [div_eq_mul_inv]; rarith
  simp only [mat_entry, sub_mul, Finset.sum_sub_distrib,z, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rarith

lemma imbal_scale (h : imbal x a p b = 0) (c : ℝ) :
    imbal x a (c*p) (c • b) = 0 := by
  rw [imbal_affine,map_smul,mul_assoc,mul_smul,← smul_add,← imbal_affine,h,smul_zero]

lemma mass_lock (h : imbal x a p b = 0) :
    ∑ i, b i = p * Q * ∑ i, a i := by
  have z : ∑ i, imbal x a p b i = 0 := by rw [h]; simp
  simp only [imbal,remoteForce,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul] at z
  have k :
      ∑ i, b i * ∑ j, a j / (x i-x j) = -(∑ i, a i * ∑ j, b j / (x i-x j)) := by
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (x i) (x j),div_neg]
    simp only [div_eq_mul_inv]
    rarith
  apply mul_right_cancel₀ A_pos.ne'
  rarith [z,k,Q_mul * (p * ∑ i, a i)]

lemma Cone.injective (g : Cone x a) : Function.Injective (matL x a) := by
  rw [injective_iff_map_eq_zero]
  intro y e
  by_contra no
  exact lt_irrefl _ (g 0 y le_rfl (fun k => no k.2)
    (by rw [imbal_affine,e,zero_mul,zero_smul,zero_add])).1

lemma Cone.det (g : Cone x a) (b : Row) :
    (balanceMat x (duo a b)).det ≠ 0 := by
  change (mat x a).det ≠ 0
  intro no
  obtain ⟨y,ne,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr no
  exact ne (g.injective (by rw [map_zero]; exact e))

def defect (x : Row) (y : Row × Row) := imbal x y.1 1 y.2

lemma defect_cd (x : Row) {k : ℕ∞ω} (y : Row × Row) :
    ContDiffAt ℝ k (defect x) y := by
  have h := contDiffAt_pi.mp (show ContDiffAt ℝ k Prod.fst y from contDiffAt_fst)
  have g := contDiffAt_pi.mp (show ContDiffAt ℝ k Prod.snd y from contDiffAt_snd)
  refine contDiffAt_pi.mpr fun i =>
    ((g i).mul (contDiffAt_const.sub ?_)).add ((h i).mul (contDiffAt_const.sub ?_))
  · exact ContDiffAt.sum fun j _ => (h j).div_const _
  · exact ContDiffAt.sum fun j _ => (g j).div_const _

lemma Cone.solve_balance (g : Cone x a) :
    ∃ f : Row → Row, ContDiffAt ℝ ω f a ∧ (∀ i, 0 < f a i) ∧
      ∀ᶠ c in 𝓝 a, balance x (duo c (f c)) = 0 := by
  have sur : Function.Surjective (matL x a) :=
    (LinearMap.injective_iff_surjective (f := (matL x a).toLinearMap)).mp g.injective
  obtain ⟨v,e⟩ := sur (-((1*B) • a))
  have z : imbal x a 1 v = 0 := by rw [imbal_affine,e,neg_add_cancel]
  have p : Pivot (defect x) a v 0 := by
    refine ⟨z, defect_cd .., ?_⟩
    change Function.Bijective (fderiv ℝ (imbal x a 1) v)
    rw [funext (imbal_affine x a 1),(((matL x a).hasFDerivAt).add_const _).fderiv]
    exact ⟨g.injective,sur⟩
  have d : ContDiffAt ℝ ω (fun c => ((c,(0 : Row)),v)) a :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  have i := p.inverse (k := ω)
  refine ⟨fun c => solve (defect x) (c,0) v, ?_, ?_, ?_⟩
  · exact (i.self_of_nhds.2 (defect_cd ..)).ncomp d rfl
  · dsimp only
    rw [p.solve_self]
    exact (g 1 v (by norm_num) (fun w => one_ne_zero w.1) z).2
  · filter_upwards [d.continuousAt.eventually i] with c hc
    rw [← imbal_balance]
    exact hc.1

end

/-! ## Positive cone for this placement -/

structure Normalized (x a : Row) (w : Row) (p : ℝ) (b : Row) : Prop where
  nonneg : 0 ≤ p
  unit : ‖(p,b/w)‖ = 1
  eqn : imbal x a p b = 0

lemma cone_of_normalized {x a w : Row} (nw : ∀ i, w i ≠ 0)
    (pos : ∀ p b, Normalized x a w p b → 0 < p ∧ ∀ i, 0 < b i) : Cone x a := by
  intro p b hp ne eqn
  let v := (p,b/w)
  have n : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h : b/w = 0 := congrArg Prod.snd e
    exact ne ⟨congrArg Prod.fst e, funext fun i =>
      (div_eq_zero_iff.mp (congrFun h i)).resolve_right (nw i)⟩
  let c := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr n
  have unit : ‖(c*p,(c • b)/w)‖ = 1 := by
    have k : (c*p,(c • b)/w) = c • v :=
      Prod.ext rfl (funext fun _ => mul_div_assoc ..)
    rw [k,norm_smul,Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ n.ne'
  obtain ⟨h,g⟩ := pos _ _ ⟨mul_nonneg hc.le hp,unit,imbal_scale eqn c⟩
  exact ⟨pos_of_mul_pos_right h hc.le, fun i => pos_of_mul_pos_right (g i) hc.le⟩

namespace ConeStudy

def weights : Hy Row := row (scale 0) (scale 30) (fun _ => scale 406)

lemma weight_sat (j : Fin 2) : Ev (weights (sat j) = scale 406) :=
  .of_forall (by intro; rw [weights,row_sat])

lemma weights_ok : Ev (∀ i, weights i ≠ 0) :=
  ev_finite_all (centers (scale_ne 0) (scale_ne 30) (fun j => by
    filter_upwards [weight_sat j,scale_ne 406] with i e n
    rw [e]
    exact n))

structure Sampled (p : Hy ℝ) (b : Hy Row) (K : ℝ) (y : Row) : Prop where
  ok : Ev (Normalized σ.X (σ.a 0) weights p b)
  limit : (p,b/weights) ⇝₀ (K,y)

namespace Sampled

open Seed
variable {p : Hy ℝ} {b : Hy Row} {K : ℝ} {y : Row} (h : Sampled p b K y)
include h

lemma eqn : Ev (imbal σ.X (σ.a 0) p b = 0) := h.ok.mono fun z => z.eqn

lemma k : Lead 0 p K := Lead.near h.limit.fst
lemma l : Lead 0 (b 0) (y 0) := ⟨h.limit.snd.apply 0⟩
lemma m : Lead 30 (b 1) (y 1) := ⟨h.limit.snd.apply 1⟩

lemma s (j : Fin 2) : Lead 406 (b (sat j)) (y (sat j)) := by
  refine ⟨(h.limit.snd.apply (sat j)).congr ((weight_sat j).mono fun e => ?_)⟩
  rw [← e]; rfl

lemma defect : Lead 20 (p*B + b 0) (K*Q*(-1)) := by
  have z := ((big_defect.plus ((satellite 0).drop 20)).plus
    ((satellite (0:Fin 2).rev).drop 20))
  have v := (h.k.mul (Lead.const Q)).mul z
  have u := ((h.m.drop 20).plus ((h.s 0).drop 20)).plus ((h.s (0:Fin 2).rev).drop 20)
  refine (v.minus u).congr (h.eqn.mono fun e => ?_)
  have w := mass_lock e
  rw [sum_centers _ 0,sum_centers _ 0] at w
  rarith [w,Q_mul * p]

lemma leading : y 0 = -K*B := by
  have z := ((h.k.mul (Lead.const B)).add h.l).tends.unique (h.defect.drop 0).tends
  rarith [z]

lemma main_force : Lead 20 (remoteForce σ.X b (p*B) 1) (K*Q*(-1)) := by
  have v (j : Fin 2) :=
    ((h.s j).div (inner j).reverse (neg_ne_zero.mpr (side_ne _))).drop 20
  refine ((h.defect.minus (v 0)).minus (v (0:Fin 2).rev)).congr (.of_forall ?_)
  intro
  rw [remoteForce, sum_centers _ 0,sub_self,div_zero,add_zero,
    show σ.X 1 - σ.X 0 = -1 from zero_sub _,div_neg,div_one]
  rarith

lemma main_ratio : y 1 * (A+A) = K*Q := by
  have t := (h.m.mul F_main).add (Seed.main.mul h.main_force)
  have z := t.zero (h.eqn.mono fun e => congrFun e 1)
  rarith [z]

omit h in
private lemma expand (c z : ℝ) (e : 1-z ≠ 0) :
    c/(z-1) = -c - (c*z)/(1-z) := by
  rw [← neg_sub 1 z,div_neg]
  field_simp
  rarith

lemma sat_force (j : Fin 2) :
    Lead 11 (remoteForce σ.X b (p*B) (sat j)) (y 0*side j) := by
  have d := (h.l.mul (spot j)).div (far j) one_ne_zero
  have g := ((h.defect.drop 11).add d).as_eq
    (show 0 + y 0 * side j / 1 = y 0 * side j by simp)
  have v := (h.m.div (inner j) (side_ne _)).drop 11
  have w := ((h.s j.rev).div (across j) (twice_ne _)).drop 11
  refine ((g.minus v).minus w).congr (((far j).ne one_ne_zero).mono fun e => ?_)
  rw [remoteForce, sum_centers _ j, sub_self, div_zero,add_zero,
    show σ.X 0 = 1 from rfl, expand _ _ e]
  rarith

lemma sat_ratio (j : Fin 2) : y (sat j) = y 0 := by
  have t := ((h.s j).mul (F_sat j)).add ((satellite j).mul (h.sat_force j))
  have z := t.zero (h.eqn.mono fun e => congrFun e (sat j))
  exact mul_right_cancel₀ (side_ne j) (by rarith [z])

lemma nonzero : 0 < K := by
  refine lt_of_le_of_ne' ((Near.const _).le h.k.tends (h.ok.mono fun z => z.nonneg)) ?_
  intro e
  have l0 : y 0 = 0 := by rw [h.leading,e,neg_zero,zero_mul]
  have m0 : y 1 = 0 :=
    mul_right_cancel₀ (add_pos A_pos A_pos).ne' (by rw [h.main_ratio,e,zero_mul,zero_mul])
  have z : y = 0 := by
    apply funext
    exact centers l0 m0 (fun j => (h.sat_ratio j).trans l0)
  have n := h.limit.norm.eq_of_const (h.ok.mono fun g => g.unit)
  rw [show (K,y) = 0 from Prod.ext e z,norm_zero] at n
  exact zero_ne_one n

lemma positive : Ev (0 < p ∧ ∀ i, 0 < b i) := by
  have hl : 0 < y 0 := by
    rw [h.leading]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.nonzero) B_neg
  have hm : 0 < y 1 :=
    pos_of_mul_pos_left (h.main_ratio.symm ▸ mul_pos h.nonzero Q_pos) (add_pos A_pos A_pos).le
  exact (h.k.pos h.nonzero).and (ev_finite_all (centers (h.l.pos hl) (h.m.pos hm)
    (fun j => (h.s j).pos (by rw [h.sat_ratio]; exact hl))))

end Sampled

lemma cone : Ev (Cone σ.X (σ.a 0)) := by
  have g : Ev (∀ p b, Normalized σ.X (σ.a 0) weights p b → 0 < p ∧ ∀ i, 0 < b i) := by
    refine ev_forall.mpr fun p => ev_forall.mpr fun b => ev_imp.mpr fun h => ?_
    obtain ⟨⟨_,_⟩,k⟩ := exists_near_of_norm_le (h.mono fun v => v.unit.le)
    exact Sampled.positive ⟨h,k⟩
  filter_upwards [weights_ok,g] with _ w v using cone_of_normalized w v

end ConeStudy

/-! ## The ridge and its layout -/

namespace Seed

@[instance_reducible] def ridge (s : Seed) (b : Row → Row) : Ridge :=
  ⟨s.X, fun θ => duo (s.a θ) (b (s.a θ))⟩

lemma ridge_ok : Ev (∃ b, @Ridge.Valid (σ.ridge b)) := by
  filter_upwards [separated,positive,main_ok.works,ConeStudy.cone] with i hs hp ht hc
  obtain ⟨b,hb,p,q⟩ := hc.solve_balance
  have ha := a_cd ht
  let := σ.ridge b
  refine ⟨b, hs, ?_, ?_, ha.continuousAt.eventually q, hc.det _⟩
  · intro j k
    fin_cases k
    · exact hp _
    · exact p _
  · apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro j
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact contDiffAt_pi.mp ha j
    · exact contDiffAt_pi.mp (hb.ncomp ha rfl) j

open Stage Glide

def border (s : Seed) (j : Fin 2) := s.rig.target j + side j * (s.η / 2)

@[instance_reducible] def loop (s : Seed) (order : ℕ) : Loop where
  L
    | .main => s.L
    | .disk i => s.unitRow i
  G lane := √(s.a 0 lane.center)
  xmin := s.border 1
  xmax := s.border 0
  order := order

lemma border_limit (j : Fin 2) : σ.border j ⇝₀ side j :=
  ((target j).add ((Near.const _).mul
    ((gap_lead.drop 0).tends.div (.const 2) (by norm_num)))).qto (by simp)

lemma satellite_room (j : Fin 2) :
    Ev (10 * σ.unitRow (sat j) < side j * (σ.X (sat j) - σ.L * σ.border j)) := by
  have v : Lead 395 (σ.L * σ.η / 2 - 10 * σ.unitRow (sat j)) (1*1/2) :=
    ((length.mul gap_lead).div (Lead.const 2) (by norm_num)).minus
      (((Lead.const 10).mul (unit_edge j)).drop 395)
  filter_upwards [v.pos (by norm_num)] with i g
  apply (sub_pos.mp g).trans_eq
  rw [X_sat,border]
  change _ = _ * (σ.L * (σ.rig.target j + side j * σ.η) - _)
  rarith [side_sq j * (σ.L*σ.η)]

lemma widths : Ev (∀ i, 0 < σ.unitRow i) :=
  ev_finite_all (centers (unit_big.pos zero_lt_one) (unit_main.pos zero_lt_one)
    (fun j => (unit_edge j).pos zero_lt_one))

lemma layout : Ev (∀ b n, @Loop.Layout (σ.ridge b) (σ.loop n)) := by
  have small := (((length.mul (Lead.const (1/4))).minus
    (((Lead.const 10).mul unit_main).drop 11))).pos (by norm_num)
  have outer := (((far 0).minus (((Lead.const 10).mul unit_big).drop 0)).minus
    (((Lead.const 10).mul (unit_edge 0)).drop 0)).pos zero_lt_one
  have lo : Ev (σ.border 1 ∈ Ioo (-1.1) (-0.9)) :=
    (border_limit 1).open isOpen_Ioo (by constructor <;> norm_num [side])
  have hi : Ev (σ.border 0 ∈ Ioo 0.9 1.1) :=
    (border_limit 0).open isOpen_Ioo (by constructor <;> norm_num [side])
  filter_upwards [length.pos zero_lt_one,widths,positive,lo,hi,
    small,satellite_room 0,satellite_room 1,outer] with _ l w g h k m r d u b n
  let := σ.ridge b
  let := σ.loop n
  refine ⟨?_,fun i => Real.sqrt_pos.mpr (g i.center),h,k,?_,sub_pos.mp m,?_,?_⟩
  · rintro (_|_)
    · exact l
    · exact w _
  · change σ.X (sat 1) + 10*σ.unitRow (sat 1) < 0 + σ.L * σ.border 1
    rw [show side 1 = -1 from rfl] at d
    rarith [d]
  · change 0 + σ.L * σ.border 0 < σ.X (sat 0) - 10*σ.unitRow (sat 0)
    rw [show side 0 = 1 from rfl] at r
    rarith [r]
  · change σ.X (sat 0) + 10*σ.unitRow (sat 0) < σ.X 0 - 10*σ.unitRow 0
    rarith [u]

end Seed

end

/-!
# Five Newton gliders in one equilibrium

Match the local-unit potentials. Choose all the conditions simultaneously.
-/

open Stage Glide
open Glide.Test (XY)

/-! ## Potential in local units -/

structure Chart where
  x : Row
  i : Center
  L : ℝ
  mass : ℝ

namespace Chart

def hori (c : Chart) (z : XY) := c.x c.i + c.L * z 0
def vert (c : Chart) (z : XY) := c.L * z 1

def dist2 (c : Chart) (z : XY) (k : Center) :=
  (c.hori z-c.x k)^2 + (c.vert z)^2

def pot (c : Chart) (a : Row) (z : XY) :=
  (-A*c.hori z + ∑ k, a k * Real.log √(c.dist2 z k)) / c.mass

def den (c : Chart) (z : ℂ) (k : Center) :=
  ((c.x c.i-c.x k : ℝ) : ℂ) + c.L * conj z

def term (c : Chart) (a : Row) (z : ℂ) (k : Center) :=
  ((c.L*a k/c.mass : ℝ) : ℂ) * (c.den z k)⁻¹

def field (c : Chart) (a : Row) (z : ℂ) :=
  - ((c.L*A/c.mass : ℝ) : ℂ) + ∑ k, c.term a z k

variable {c : Chart} {z : ℂ}

lemma re (c : Chart) (z : ℂ) (k : Center) :
    (c.den z k).re = c.hori (pair z)-c.x k := by
  change _ = (_ + _ * z.re) - _
  simp [den]; rarith

lemma im (c : Chart) (z : ℂ) (k : Center) :
    (c.den z k).im = -c.vert (pair z) := by
  change _ = -(_ * z.im)
  simp [den]

lemma den_sq (c : Chart) (z : ℂ) (k : Center) :
    Complex.normSq (c.den z k) = c.dist2 (pair z) k := by
  rw [Complex.normSq_apply,re,im,dist2]
  rarith

lemma pos {k : Center} (hn : c.den z k ≠ 0) : 0 < c.dist2 (pair z) k := by
  rw [← den_sq,Complex.normSq_eq_norm_sq]
  positivity

lemma cd (hn : ∀ k, c.den z k ≠ 0) (a : Row) :
    ContDiffAt ℝ ω (Function.uncurry c.pot) (a,pair z) := by
  let w := (a,pair z)
  have u : ContDiffAt ℝ ω (fun y => c.hori y.2) w :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_snd 0))
  have v : ContDiffAt ℝ ω (fun y => c.vert y.2) w :=
    contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_snd 1)
  have d (k : Center) : ContDiffAt ℝ ω (fun y => c.dist2 y.2 k) w :=
    ((u.sub contDiffAt_const).pow _).add (v.pow _)
  unfold Function.uncurry pot
  refine ((contDiffAt_const.mul u).add (ContDiffAt.sum ?_)).div_const _
  intro k _
  have p := pos (hn k)
  exact (contDiffAt_pi.mp contDiffAt_fst k).mul
    (((d k).sqrt p.ne').log (Real.sqrt_pos.mpr p).ne')

lemma tan_log {s x v : ℝ} {f : ℝ → ℝ} (h : Tan s f x v) (hx : 0 < x) :
    Tan s (fun t => Real.log √(f t)) (Real.log √x) (v/(2*x)) := by
  rcases h with ⟨rfl,h⟩
  refine ⟨rfl,?_⟩
  have g := (h.sqrt hx.ne').log (Real.sqrt_pos.mpr hx).ne'
  rwa [div_div, mul_assoc,← sq,Real.sq_sqrt hx.le] at g

lemma pot_tan (hn : ∀ k, c.den z k ≠ 0) (a : Row) (w : XY) :
    Tan 0 (fun s : ℝ => c.pot a (pair z + s • w))
      (c.pot a (pair z)) (dot (c.field a z) (unpair w)) := by
  let y := fun s : ℝ => pair z + s • w
  let t (k : Fin 2) := (Tan.line (pair z) w).map (ContinuousLinearMap.proj k)
  have u : Tan 0 (fun s => c.hori (y s)) (c.hori (pair z)) (c.L*w 0) :=
    ((Tan.const _).add ((t 0).lmul _)).change (zero_add _)
  have v : Tan 0 (fun s => c.vert (y s)) (c.vert (pair z)) (c.L*w 1) :=
    (t 1).lmul _
  let d (k : Center) := a k *
    ((2*(c.hori (pair z)-c.x k)*(c.L*w 0-0) + 2*c.vert (pair z)*(c.L*w 1)) /
      (2*c.dist2 (pair z) k))
  have tt (k : Center) :
      Tan 0 (fun s => a k * Real.log √(c.dist2 (y s) k))
        (a k * Real.log √(c.dist2 (pair z) k)) (d k) :=
    (tan_log (((u.sub (Tan.const (c.x k))).sq).add v.sq) (pos (hn k))).lmul _
  have per (k : Center) :
      (c.term a z k).re * w 0 + (c.term a z k).im * w 1 = d k * c.mass⁻¹ := by
    rw [term,Complex.mul_re,Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,
      Complex.inv_re,Complex.inv_im,den_sq,re,im]
    simp only [d,div_eq_mul_inv,mul_inv_rev]
    rarith
  have all : (∑ k, (c.term a z k).re) * w 0 + (∑ k, (c.term a z k).im) * w 1 =
      (∑ k, d k) * c.mass⁻¹ := by
    rw [Finset.sum_mul,Finset.sum_mul, ← Finset.sum_add_distrib,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => per k)
  unfold pot
  simp only [div_eq_mul_inv]
  refine (((u.lmul _).add (Tan.sum tt _)).rmul _).change ?_
  rw [field,dot]
  rw [Complex.add_re, Complex.add_im, Complex.re_sum,Complex.im_sum,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    show (unpair w).re = w 0 from rfl, show (unpair w).im = w 1 from rfl, div_eq_mul_inv]
  rarith [all]

lemma diff (hn : ∀ k, c.den z k ≠ 0) (a : Row) :
    DifferentiableAt ℝ (c.pot a) (pair z) :=
  ((cd hn a).ncomp (contDiffAt_const.prodMk contDiffAt_id) rfl).differentiableAt (by simp)

def Model (c : Chart) (a : Row) (v : World) :=
  ∀ z, v.Clear z → (∀ k, c.den z k ≠ 0) ∧ c.field a z = v.field z

lemma Model.faithful {a : Row} {v : World} (m : Model c a v) :
    Faithful v (c.pot a) where
  diff g := diff (m _ g).1 a
  eval g w := by
    obtain ⟨n,e⟩ := m _ g
    rw [← e]
    exact ((Tan.line _ w).bind (diff n a).hasFDerivAt).unique (pot_tan n a w)

lemma input (b : XY → Request) (a : XY → Row)
    (bc : ContDiffAt ℝ ω b 0) (ac : ContDiffAt ℝ ω a 0)
    (g : ∀ᶠ θ in 𝓝 0, (b θ).Active ∧ Model c (a θ) (b θ).world) :
    Book.Input ⟨b,fun θ => c.pot (a θ)⟩ 0 := by
  refine ⟨bc, ?_, g.mono fun _ h => ⟨h.1,h.2.faithful⟩⟩
  obtain ⟨h,m⟩ := g.self_of_nhds
  have k := (h.ok start).clear
  rw [h.half_eq] at k
  exact (cd (m _ k).1 (a 0)).ncomp ((ac.ncomp contDiffAt_fst rfl).prodMk contDiffAt_snd) rfl

lemma central {a : Row} (hL : c.L ≠ 0)
    (hm : a c.i ≠ 0) (ma : c.mass = a c.i) (hz : z ≠ 0) :
    c.den z c.i ≠ 0 ∧ c.term a z c.i = (conj z)⁻¹ := by
  have d : c.den z c.i = c.L * conj z := by simp [den]
  have l : (c.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [term,d,ma,mul_div_cancel_right₀ _ hm]
  exact ⟨mul_ne_zero l ((map_ne_zero _).mpr hz),
    by rw [mul_inv, ← mul_assoc,mul_inv_cancel₀ l, one_mul]⟩

-- Far source: expansion into tilt plus far-field remainder.

lemma far (a : Row) {k : Center} {d g : ℝ}
    (ne : c.x c.i - c.x k ≠ 0)
    (ratio : d = c.L / (c.x c.i-c.x k))
    (amp : g = d^2*a k/c.mass) (clear : 1 + d * conj z ≠ 0) :
    c.den z k ≠ 0 ∧ c.term a z k =
      ((c.L*(a k / (c.x c.i-c.x k))/c.mass : ℝ) : ℂ) -
      g * (conj z / (1+d*conj z)) := by
  let r : ℝ := c.x c.i-c.x k
  have rn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ne
  have e : (c.L:ℂ) = d * (r:ℂ) := by exact_mod_cast ((eq_div_iff ne).mp ratio).symm
  have de : c.den z k = r * (1+d*conj z) := by
    change (r:ℂ) + _ = _
    rw [e]; ring
  rw [term,de,amp]
  refine ⟨mul_ne_zero rn clear, ?_⟩
  change _ = ((c.L*(a k/r)/c.mass : ℝ) : ℂ) - _
  push_cast
  rw [e]
  field_simp
  ring

lemma around {a : Row} (hL : c.L ≠ 0)
    (hm : a c.i ≠ 0) (ma : c.mass = a c.i) (hx : Function.Injective c.x) :
    Model c a (privateBank c.x a c.L c.i).world := by
  let b := privateBank c.x a c.L c.i
  intro z hz
  have e (k : Center) :
      c.den z k ≠ 0 ∧ c.term a z k =
        (if c.i=k then (conj z)⁻¹ else 0) +
        ((c.L*(a k / (c.x c.i - c.x k))/c.mass : ℝ) : ℂ) -
        b.a k * (conj z / b.den k z) := by
    split
    · rename_i h
      subst k
      have v : b.a c.i = 0 := by simp [b,privateBank,Bank.a, ratioRow]
      obtain ⟨n,t⟩ := central hL hm ma hz.1.1
      exact ⟨n,by simp [v,t]⟩
    · rename_i h
      rw [zero_add]
      exact far a (sub_ne_zero.mpr (hx.ne h)) (d := b.d k) rfl
        (by rw [ma]; rfl) (hz.1.2 k)
  refine ⟨fun k => (e k).1, ?_⟩
  have pub : b.world.field z = b.field z := by
    simp [World.field,World.power,World.bank,Bank.world]
  change _ = b.world.field z
  rw [pub,field,Finset.sum_congr rfl (fun k _ => (e k).2),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have tt : b.tilt = c.L * A / c.mass -
      ∑ k, c.L*(a k / (c.x c.i - c.x k))/c.mass := by
    rw [ma, ← Finset.sum_div, ← Finset.mul_sum, ← sub_div, ← mul_sub]
    rfl
  rw [Bank.field,tt,Complex.ofReal_sub,Complex.ofReal_sum,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  ring

end Chart

lemma Shape.annulus {o : Request} (h : Shape o) (s : ℝ) :
    1/4 < ‖pair (o.X s).z‖ ∧ ‖pair (o.X s).z‖ < 2 := by
  let z := (o.X s).z
  have e : |‖z‖ - 1| < 1/4 := by
    have k := (abs_norm_sub_norm_le z (cis s)).trans_lt (h.z s)
    rw [cis_norm] at k
    exact k.trans (by norm_num [Test.tol])
  have a : |z.re| ≤ ‖pair z‖ := norm_le_pi_norm (pair z) 0
  have b : |z.im| ≤ ‖pair z‖ := norm_le_pi_norm (pair z) 1
  change 1/4 < ‖pair z‖ ∧ ‖pair z‖ < 2
  constructor
  · rarith [a,b,(abs_lt.mp e).1,Complex.norm_le_abs_re_add_abs_im z]
  · rarith [pair_le z,(abs_lt.mp e).2]

/-! ## Private lanes -/

namespace Seed

def disk (s : Seed) (i : Center) : Chart := ⟨s.X,i,s.unitRow i,s.a 0 i⟩

def diskBook (s : Seed) (i : Center) : Book :=
  ⟨fun _ => (s.bank i).solo, fun _ => (s.disk i).pot (s.a 0)⟩

lemma disk_pot {s : Seed} (b : Row → Row) (n : ℕ) (i : Center) (h : 0 ≤ s.a 0 i) :
    @Loop.potential (s.ridge b) (s.loop n) (.disk i) = (s.diskBook i).V := by
  let := s.ridge b
  let := s.loop n
  funext θ z
  rw [Loop.potential, ite_eq_right (by simp),
    show Loop.G (.disk i) = √(s.a 0 i) from rfl, Real.sq_sqrt h]
  rfl

def PrivateTask (s : Seed) (b : Row → Row) (n : ℕ) (i : Center) : Prop :=
  letI := s.ridge b
  letI := s.loop n
  ∃ f : Test.Family, f.Runs (Loop.potential (.disk i)) (Loop.box (.disk i)) ∧
    f.Private (Loop.potential (.disk i))

lemma private_lanes [J.ModelTheory] :
    Ev (∀ i b n, PrivateTask σ b n i) := by
  refine ev_finite_all fun i => ?_
  have t := thin i
  have p := t.example_solo
  filter_upwards [separated,positive,widths,p.active,p.shape,
    (Thin.bare _).force p.toProfile,t.rank] with _ hx g w a sh f k b n
  have m : Chart.Model (σ.disk i) (σ.a 0) (σ.bank i).solo.world :=
    Chart.around (c := σ.disk i) (w i).ne' (g i).ne' rfl hx
  have book : (σ.diskBook i).Input 0 :=
    Chart.input _ _ contDiffAt_const contDiffAt_const (.of_forall fun _ => ⟨a,m⟩)
  unfold PrivateTask
  rw [disk_pot b n i (g i).le]
  exact ⟨_, book.runs sh
    (fun r => ⟨(sh.annulus r).1,(sh.annulus r).2,by simp⟩),book.private_test f k⟩

/-! ## Tuned lane -/

def window (s : Seed) : Chart := ⟨s.X,1,s.L,s.t⟩

def tunedBook (s : Seed) : Book :=
  ⟨s.rig.mainOrbit,fun θ => s.window.pot (s.a θ)⟩

def regular (s : Seed) (θ : XY) := Rig.bankAt (s.rig.setting θ)

def system (s : Seed) (θ : XY) : World :=
  (s.regular θ, s.rig.seats, Rig.masses (s.rig.setting θ))

variable {s : Seed}

lemma regular_tilt (g : s.u ≠ 0) (θ : XY) :
    (s.regular θ).tilt = s.L*A/s.t + s.L*s.a θ 0/s.t := by
  change s.u * (A+s.large) + s.rig.control θ 0 =
    _ + s.L * (s.large+s.rig.control θ 0/s.u) / s.t
  have ht : s.t ≠ 0 := pow_ne_zero _ g
  rw [L_eq]
  field_simp
  rarith

lemma regular_a (θ : XY) :
    (s.regular θ).a = Pi.single 0 (s.L*s.u*s.large) +
      Pi.single 0 (s.L*s.rig.control θ 0) := rfl

lemma regular_d (θ : XY) : (s.regular θ).d 0 = -s.L := by
  change (Pi.single 0 (-s.L) : Row) 0 = _
  rw [Pi.single_eq_same]

lemma regular_amp (g : s.u ≠ 0) (θ : XY) :
    (s.regular θ).a 0 = (s.regular θ).d 0 ^ 2 * s.a θ 0 / s.t := by
  rw [regular_a,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_same,regular_d]
  change _ = _ * (s.large+s.rig.control θ 0/s.u) / s.t
  have ht : s.t ≠ 0 := pow_ne_zero _ g
  rw [L_eq]
  field_simp

lemma sat_term (g : s.u ≠ 0) (θ : XY) (z : ℂ) (j : Fin 2)
    (clear : (s.system θ).den j z ≠ 0) :
    s.window.den z (sat j) ≠ 0 ∧
      s.window.term (s.a θ) z (sat j) =
        (s.system θ).power j * ((s.system θ).den j z)⁻¹ := by
  have d : s.window.den z (sat j) = s.L * (s.system θ).den j z := by
    change ((0 - s.X (sat j) : ℝ) : ℂ) + s.L * conj z =
      s.L * (conj z - s.rig.seats j)
    rw [X_sat]
    push_cast
    ring
  have u : s.window.L * s.a θ (sat j) / s.window.mass =
      s.L * (s.system θ).power j := by
    have ht : s.t ≠ 0 := pow_ne_zero _ g
    rw [a_sat]
    change s.L * (s.t * (s.system θ).power j) / s.t = _
    field_simp
  have ne : (s.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ g)
  rw [Chart.term,d,u]
  refine ⟨mul_ne_zero ne clear, ?_⟩
  rw [Complex.ofReal_mul,mul_inv,mul_mul_mul_comm,mul_inv_cancel₀ ne,one_mul]

lemma regular_field (s : Seed) (θ : XY) (z : ℂ) :
    (s.regular θ).field z = (conj z)⁻¹ - (s.regular θ).tilt -
      (s.regular θ).a 0 * (conj z / (s.regular θ).den 0 z) := by
  rw [Bank.field,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  intro k _ n
  rw [regular_a,Pi.add_apply,Pi.single_eq_of_ne n,Pi.single_eq_of_ne n,zero_add,
    Complex.ofReal_zero,zero_mul]

lemma model (g : s.u ≠ 0) (θ : XY) :
    s.window.Model (s.a θ) (s.system θ) := by
  intro z hz
  have far :
      s.window.den z 0 ≠ 0 ∧ s.window.term (s.a θ) z 0 =
        ((s.L * (s.a θ 0 / (0-1)) / s.t : ℝ) : ℂ) -
          (s.regular θ).a 0 * (conj z / (s.regular θ).den 0 z) :=
    Chart.far (c := s.window) (d := (s.regular θ).d 0) _
      (k := 0) (show (0:ℝ)-1 ≠ 0 by norm_num)
      (by change _ = s.L/(0-1); rw [regular_d,zero_sub,div_neg,div_one])
      (regular_amp g θ) (hz.1.2 _)
  have mid : s.window.den z 1 ≠ 0 ∧ s.window.term (s.a θ) z 1 = (conj z)⁻¹ :=
    Chart.central (c := s.window) (pow_ne_zero _ g) (pow_ne_zero _ g) rfl hz.1.1
  have spot (j) := sat_term g θ z j (hz.2 _)
  refine ⟨centers far.1 mid.1 (fun j => (spot j).1), ?_⟩
  rw [Chart.field,Fin.sum_univ_four,show (2:Center) = sat 0 from rfl,
    show (3:Center) = sat 1 from rfl,far.2,mid.2,(spot _).2,(spot _).2,
    World.field,show (s.system θ).bank = s.regular θ from rfl,
    regular_field,regular_tilt g,Fin.sum_univ_two]
  rw [show s.window.L = s.L from rfl,show s.window.mass = s.t from rfl,
    zero_sub,div_neg,div_one,mul_neg,neg_div, Complex.ofReal_neg,Complex.ofReal_add]
  ring

lemma book_ok (g : s.u ≠ 0) (t : s.rig.Tuned) : s.tunedBook.Input 0 := by
  refine Chart.input _ _ t.main_cd (a_cd t) ?_
  filter_upwards [t.around] with θ k
  refine ⟨k.active, ?_⟩
  have e : (s.rig.mainOrbit θ).world = s.system θ := k.world
  rw [e]; exact model g θ

lemma window_pot (b : Row → Row) (n : ℕ) (h : 0 ≤ s.t) :
    @Loop.potential (s.ridge b) (s.loop n) .main = s.tunedBook.V := by
  let := s.ridge b
  let := s.loop n
  funext θ z
  rw [Loop.potential, ite_eq_left rfl,show Loop.G .main = √s.t from rfl, Real.sq_sqrt h]
  rfl

lemma inside (tun : s.rig.Tuned) (g : 0 < s.η) (sh : Shape (s.rig.mainOrbit 0))
    (ax : AxisShape (s.rig.mainOrbit 0)) (n : ℕ) (x : ℝ) :
    pair ((s.tunedBook.base 0).X x).z ∈ @Loop.box (s.loop n) .main := by
  let o := s.rig.mainOrbit 0
  refine ⟨(sh.annulus x).1,(sh.annulus x).2, fun _ => ?_⟩
  have a : o.Active := tun.center.active
  have e (j : Fin 2) : crossings o.trace j = s.rig.target j := by
    have q : (o.X (edge j)).z = (s.rig.target j : ℂ) := tun.center.edge_z j
    rw [a.half_eq] at q
    have v := congrArg Complex.re q
    exact v
  have v := a.span ax x
  rw [e,e] at v
  change s.rig.target 1 + -1 * (s.η/2) < (o.X x).z.re ∧
    (o.X x).z.re < s.rig.target 0 + 1 * (s.η/2)
  exact ⟨by rarith [v.1,g],by rarith [v.2,g]⟩

def MainTask (s : Seed) (b : Row → Row) (n : ℕ) : Prop :=
  letI := s.ridge b
  letI := s.loop n
  ∃ f : Test.Family, f.Runs (Loop.potential .main) (Loop.box .main) ∧
    f.Main (Loop.potential .main) Loop.order

lemma main_lane [J.ModelTheory] :
    Ev (∀ b, ∃ n, MainTask σ b n) := by
  have sh := main_ok.example_main
  have sp := Spiked.axisShape ⟨sh.toProfile,main_ok.loaded⟩
  filter_upwards [main_ok.works, seed_tiny.ne, t_lead.pos zero_lt_one,
    gap_lead.pos zero_lt_one, sh.shape, sp] with _ tun u t g shape ax b
  have k := book_ok u tun
  obtain ⟨n,z⟩ := tun.order
  refine ⟨n,?_⟩
  unfold MainTask
  rw [window_pot b n t.le]
  refine ⟨_,k.runs shape (inside tun g shape ax n),
    k.main_test tun.bends tun.transverse ?_ ax.fall z⟩
  intro s p q
  exact ax.arch s ⟨p,q.trans_lt (lt_of_lt_of_le (by norm_num) Real.two_le_pi)⟩

lemma simultaneous [J.ModelTheory] :
    Ev (∃ b n, @Ridge.Valid (σ.ridge b) ∧
      @Loop.Layout (σ.ridge b) (σ.loop n) ∧ @Loop.Valid (σ.ridge b) (σ.loop n)) := by
  filter_upwards [ridge_ok,layout,private_lanes,main_lane] with _ r g p m
  obtain ⟨b,hb⟩ := r
  obtain ⟨n,v⟩ := m b
  let := σ.ridge b
  let := σ.loop n
  exact ⟨b,n,hb,g b n, fun i => p i b n,v⟩

end Seed

/-! ## Assembly -/

class Base where
  ridge : Ridge
  ridge_valid : @Ridge.Valid ridge
  loop : Loop
  layout : @Loop.Layout ridge loop
  valid : @Loop.Valid ridge loop

theorem exists_base [J.ModelTheory] : Nonempty Base := by
  obtain ⟨_,_,_,r,g,v⟩ := Seed.simultaneous.exists_point
  exact ⟨⟨_,r,_,g,v⟩⟩

@[instance_reducible] def makeBase [J.ModelTheory] : Base := Classical.choice exists_base

attribute [instance_reducible] Base.ridge Base.loop

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Newton.makeBase
  SmoothBranching.ADS.Ext.T.Newton.Base.ridge
  SmoothBranching.ADS.Ext.T.Newton.Base.ridge_valid
  SmoothBranching.ADS.Ext.T.Newton.Base.loop
  SmoothBranching.ADS.Ext.T.Newton.Base.layout
  SmoothBranching.ADS.Ext.T.Newton.Base.valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
