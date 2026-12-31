module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.VSeam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Strings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Dynamics in a band

Characterization of stays and construction/detection of the peeling
tails on cones. Here we work in recentered recurrence coordinates.
We also prove the passage obstruction between opposite cones.

All estimates here are uniform for a board.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb Filter Set Ultra Recur
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {s : End} {k i j : ℤ}

theorem mem_tail_iff : i ∈ tail s k ↔ s.later k i := by
  cases s
  · exact End.stable_later.symm
  · exact End.unstable_later.symm

theorem reach_mem (s k n) : s.reach k n ∈ tail s k :=
  mem_tail_iff.mpr (End.later_reach ..)

theorem reach_near (s : End) (k n) : |s.reach k (n+1) - s.reach k n| ≤ 1 := by
  rw [s.reach_add, abs_le]
  cases s <;> simp [End.reach]

theorem steps_reach (s : End) (k n) : steps k (s.reach k n) = n := by
  cases s <;> simp [End.reach, steps]

theorem abs_signed_sub (s : End) (x y) : |signed s x - signed s y| = |x-y| := by
  cases s
  · rfl
  · rw [signed,signed,←neg_sub_neg, neg_neg,neg_neg,abs_sub_comm]

namespace Board
open SmoothBranching.Extensions
open scoped RealArith

variable (p : Board)

/-- Cone in recentered positions. -/
def cone (s : End) : Set Q :=
  {x | signed s x.1 < p.height ∧ ‖x.2‖ < 2*p.S.C * signed s x.1}

theorem cone_pos {x} (hx : x ∈ p.cone s) : 0 < signed s x.1 :=
  pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx.2) (by rarith [p.S.C0])

theorem cone_open (s) : IsOpen (p.cone s) :=
  (isOpen_lt ((continuous_signed s).comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_snd.norm) (continuous_const.mul ((continuous_signed s).comp continuous_fst)))

theorem cone_convex (s) : Convex ℝ (p.cone s) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with he|ha
  · have : b = 1 := by rarith [he,hab]
    simpa only [← he,this,zero_smul,one_smul,zero_add] using hy
  have hl : signed s (a • x + b • y).1 = a*signed s x.1 + b*signed s y.1 := by
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    cases s <;> simp only [signed]
    rarith
  constructor
  · rw [hl]
    rarith [ha*hx.1,hb*hy.1,hab*p.height]
  · rw [hl,Prod.snd_add,Prod.smul_snd,Prod.smul_snd]
    apply (norm_add_le ..).trans_lt
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb]
    rarith [ha*hx.2,hb*hy.2]

theorem cone_wide {x} (hx : x ∈ p.cone s) : ‖x.2‖ ≤ 2*p.S.C * |x.1| := by
  rw [← abs_signed s x.1,abs_of_pos (p.cone_pos hx)]
  exact hx.2.le

/-! ### Sign propagation on arbitrary intervals -/

variable {p} {r : Roll} {q : Track}

def OpenEnds (p : Board) (I : Set ℤ) (q : Track) : Prop :=
  ∀ i ∈ I, ¬Inner I i → ‖(q i).2‖ ≤ 2*p.S.C * |(q i).1|

namespace Good
variable (h : p.Good r) {I : Set ℤ} (hI : I.OrdConnected) (hq : (p.ops r).Sol I q)
  (he : p.OpenEnds I q)
include h hI hq he

theorem near_bd (hk : k ∈ I) (hi : i ∈ I) (hn : |i-k| ≤ 2) :
    ‖q i‖ ≤ 16*p.S.C^3 * |(q k).1| := by
  let t := |(q k).1|
  have ht : 0 ≤ t := abs_nonneg _
  have h0 := Scale.integrate hI hk p.S.σ_mem (fun i => (q i).1)
    (show t ≤ t+1 from by rarith) (fun j hj hj' => by
      rw [hq.step hj hj',add_sub_cancel_left]
      exact (h.recurs.F_bd ..).trans
        (one_le_mul_of_one_le_of_one_le (by rarith [ht]) (w_one p.S.pos.le)))
  obtain ⟨U,hU,up,least⟩ := least_bound (fun i => |(q i).1|)
    (mul_nonneg p.S.D0.le (add_nonneg ht zero_le_one)) h0
  have ht' : t ≤ 2*p.S.C * U := by
    have hh : t ≤ U := by simpa only [w_self,mul_one] using up k hk
    rarith [hh,p.S.C1*hU,hU]
  have hp := h.recurs.stability_sol hI hk p.S.σ_mem hq (h.zero_sol I) ht'
    (by simp [t]) (fun j hj hn => by
      rw [Prod.snd_zero,sub_zero,mul_assoc]
      exact (he j hj hn).trans (mul_le_mul_of_nonneg_left (up j hj) (by rarith [p.S.C0])))
  simp only [Prod.fst_zero,sub_zero] at hp
  have hu := least _ (mul_nonneg p.S.C0.le (add_nonneg ht
    (mul_nonneg p.γ0.le (ht.trans ht')))) (fun j hj => (hp j hj).2)
  have hv : U ≤ 2*p.S.C*t := by rarith [hu,p.soft2*hU,hU]
  rarith [(hp i hi).1,sq_nonneg p.S.C*hv,sq_nonneg p.S.C*hU*p.S.w_two p.S.σ_mem hn]

theorem same_sign (s) (hi : i ∈ I) (hj : j ∈ I) :
    0 < signed s (q i).1 ↔ 0 < signed s (q j).1 := by
  have hs (n : ℤ) (ha : n ∈ I) (hb : n+1 ∈ I) :
      0 < signed s (q n).1 ↔ 0 < signed s (q (n+1)).1 := by
    have hd := h.step_bound hq ha hb
    have hx := edge_norm (h.near_bd hI hq he ha ha (by simp)) (h.near_bd hI hq he ha hb (by rw [abs_le]; omega))
    have ht : |signed s (q (n+1)).1 - signed s (q n).1| ≤ |signed s (q n).1|/2 := by
      rw [abs_signed_sub,abs_signed]
      rarith [hd,p.γ0*hx,p.soft*abs_nonneg (q n).1, abs_nonneg (q n).1]
    constructor
    · intro h₁; rarith [abs_of_pos h₁,(abs_le.mp ht).1,h₁]
    intro h₂
    by_contra! h₁
    rarith [abs_of_nonpos h₁,(abs_le.mp ht).2,h₂,h₁]
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  induction j,hij using Int.leInduction with
  | base => rfl
  | succ n hn ih =>
    have ha : n ∈ I := hI.out hi hj ⟨hn,by omega⟩
    exact (ih ha).trans (hs n ha hj)

omit hI hq he in
theorem cannot_cross {i j} (hij : i ≤ j) (hq : (p.ops r).Sol (Icc i j) q)
    (hi : q i ∈ p.cone .stable) (hj : q j ∈ p.cone .unstable) : False := by
  have hb : p.OpenEnds (Icc i j) q := by
    intro n hn hbd
    simp only [Recur.Inner,mem_Icc] at hn hbd
    rcases (show n = i ∨ n = j from by omega) with rfl|rfl
    · exact p.cone_wide hi
    · exact p.cone_wide hj
  have hs := (h.same_sign ordConnected_Icc hq hb .stable
    (left_mem_Icc.mpr hij) (right_mem_Icc.mpr hij)).mp (p.cone_pos hi)
  exact (neg_pos.mp (p.cone_pos hj)).not_gt hs

end Good

/-! ### Scalar dynamics -/

def lb (p : Board) := p.K⁻¹ / 8
def ub (p : Board) := 4*p.K*p.S.C^2

theorem lb0 (p : Board) : 0 < p.lb := div_pos (inv_pos.mpr p.K0) (by rarith)
theorem ub0 (p : Board) : 0 < p.ub :=
  mul_pos (by rarith [p.K0]) (pow_pos p.S.C0 2)

def clock (s : End) (k : ℤ) (q : Track) (n : ℕ) := signed s (q (s.reach k n)).1

@[simp] theorem clock_zero (s k q) : clock s k q 0 = signed s (q k).1 := by rw [clock,End.reach_zero]

structure Moves (p : Board) (a : ℕ → ℝ) : Prop where
  slow (n) : |a (n+1) - a n| ≤ |a n|/100
  step (n) : |a n| ≤ 2*p.height →
    p.lb * (a n * a (n+1)) ≤ a n - a (n+1) ∧ a n - a (n+1) ≤ p.ub * (a n * a (n+1))

theorem Good.moves_edge (h : p.Good r) (hq : (p.ops r).Sol univ q)
    (hi : |(q i).1| ≤ 4*p.height) :
    p.lb * ((q i).1 * (q (i+1)).1) ≤ (q i).1 - (q (i+1)).1 ∧
    (q i).1 - (q (i+1)).1 ≤ p.ub * ((q i).1 * (q (i+1)).1) := by
  have hs := h.full_slow hq (show |i+1-i| ≤ 1 from by rw [abs_le]; omega)
  have hs' : |(q i).1*((q (i+1)).1-(q i).1)| ≤ (q i).1^2/100 := by
    rw [abs_mul,←sq_abs]
    rarith [abs_nonneg (q i).1 * hs]
  have hp : 2*p.lb * (q i).1^2 ≤ (q i).1 - (q (i+1)).1 ∧
      (q i).1 - (q (i+1)).1 ≤ p.ub/2 * (q i).1^2 := by
    unfold lb ub
    constructor <;> rarith [h.parabolic hq hi]
  constructor
  · rarith [hp.1,p.lb0*(abs_le.mp hs').2,p.lb0*sq_nonneg (q i).1]
  · rarith [hp.2,p.ub0*(abs_le.mp hs').1,p.ub0*sq_nonneg (q i).1]

theorem Good.moves (h : p.Good r) (hq : (p.ops r).Sol univ q) (s k) :
    p.Moves (clock s k q) where
  slow n := by
    rw [clock,clock,abs_signed_sub,abs_signed]
    exact h.full_slow hq (reach_near ..)
  step n hn := by
    rw [clock,abs_signed] at hn
    cases s with
    | stable =>
      unfold clock
      rw [End.reach_add]
      exact h.moves_edge hq (by rarith [hn,p.height0])
    | unstable =>
      let i := End.unstable.reach k (n+1)
      have hi : |(q i).1| ≤ 4*p.height := by
        let j := End.unstable.reach k n
        have hs := h.full_slow hq (show |i-j| ≤ 1 from reach_near ..)
        rarith [abs_sub_abs_le_abs_sub (q i).1 (q j).1,hn,p.height0,hs,
          le_abs_self (|(q i).1|-|(q j).1|)]
      have hp := h.moves_edge hq hi
      unfold clock
      rw [show End.unstable.reach k n = i+1 from by simp [i,End.reach]; omega]
      simp only [signed]
      constructor <;> rarith [hp]

namespace Moves
variable {a : ℕ → ℝ} (h : p.Moves a)
include h

theorem zero (hz : a 0 = 0) (n) : a n = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    simpa [ih] using h.slow n

theorem pos (ha : 0 < a 0) (n) : 0 < a n := by
  induction n with
  | zero => exact ha
  | succ n ih => rarith [(abs_le.mp (h.slow n)).1,abs_of_pos ih,ih]

theorem neg (ha : a 0 < 0) (n) : a n < 0 := by
  induction n with
  | zero => exact ha
  | succ n ih => rarith [(abs_le.mp (h.slow n)).2,abs_of_neg ih,ih]

theorem le (ha : 0 < a 0) (hb : a 0 ≤ 2*p.height) (n) : a n ≤ a 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hs := h.step n ((abs_of_pos (h.pos ha n)).trans_le (ih.trans hb))
    rarith [hs.1,p.lb0*h.pos ha n*h.pos ha (n+1),ih]

theorem reciprocal (hb : ∀ n, |a n| ≤ 2*p.height) (hp : ∀ n, 0 < a n * a (n+1)) (n : ℕ) :
    (a 0)⁻¹ + p.lb*n ≤ (a n)⁻¹ ∧ (a n)⁻¹ ≤ (a 0)⁻¹ + p.ub*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := hp n
    have he : ((a (n+1))⁻¹-(a n)⁻¹) * (a n * a (n+1)) = a n - a (n+1) := by
      obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp.ne'
      rarith [inv_mul_cancel₀ hx * a (n+1), inv_mul_cancel₀ hy * a n]
    have hs := h.step n (hb n)
    rw [←he] at hs
    rw [Nat.cast_succ]
    constructor
    · rarith [ih.1,le_of_mul_le_mul_right hs.1 hp]
    · rarith [ih.2,le_of_mul_le_mul_right hs.2 hp]

theorem nonneg (hb : ∀ n, |a n| ≤ 2*p.height) : 0 ≤ a 0 := by
  by_contra! ha
  obtain ⟨n,hn⟩ := exists_nat_gt (-(a 0)⁻¹ / p.lb)
  have hr := h.reciprocal hb (fun i => mul_pos_of_neg_of_neg (h.neg ha i) (h.neg ha (i+1))) n
  rarith [(div_lt_iff₀ p.lb0).mp hn,hr.1,inv_neg''.mpr (h.neg ha n)]

variable (ha : 0 < a 0) (hb : a 0 ≤ 2*p.height)
include ha hb

theorem envelopes (n : ℕ) :
    ((a 0)⁻¹ + p.ub)⁻¹ ≤ (n+1:ℝ)*a n ∧ (n+1:ℝ)*a n ≤ 2*p.height + p.lb⁻¹ := by
  have h0 := inv_pos.mpr ha
  have hp := h.pos ha n
  have hr := h.reciprocal (fun i => (abs_of_pos (h.pos ha i)).trans_le ((h.le ha hb i).trans hb))
    (fun i => mul_pos (h.pos ha i) (h.pos ha (i+1))) n
  constructor
  · apply le_of_mul_le_mul_right _ (add_pos h0 p.ub0)
    rw [inv_mul_cancel₀ (add_pos h0 p.ub0).ne']
    rarith [hr.2*hp,inv_mul_cancel₀ hp.ne',hp*p.ub0,hp*h0*Nat.cast_nonneg (α:=ℝ) n]
  · have hn : n*a n ≤ p.lb⁻¹ := by
      apply le_of_mul_le_mul_right _ p.lb0
      rw [inv_mul_cancel₀ p.lb0.ne']
      rarith [hr.1*hp,inv_mul_cancel₀ hp.ne',h0*hp]
    rarith [hn,(h.le ha hb n).trans hb]

end Moves
theorem Good.stays_full (h : p.Good r) (hq : (p.ops r).Sol univ q)
    (hb : ∀ i, ‖q i‖ ≤ p.height) (i) : q i = 0 := by
  have hn (s) : 0 ≤ signed s (q i).1 := by
    rw [← clock_zero]
    apply (h.moves hq ..).nonneg
    intro n; rw [clock,abs_signed]
    exact ((norm_fst_le (q _)).trans (hb _)).trans (by rarith [p.height0])
  have hz := le_antisymm (neg_nonneg.mp (hn .unstable)) (hn .stable)
  simpa [hz] using h.full_bd hq i

/-! ### Half tails -/

variable (p)

def fade (n : ℕ) := Real.exp (-p.S.σ * n)

theorem fade_pos (n) : 0 < p.fade n := Real.exp_pos _
theorem fade_le (n) : p.fade n ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr p.S.pos.le) (Nat.cast_nonneg _))

theorem fade_pow (j : ℕ) : Tendsto (fun n : ℕ => (n+1:ℝ)^j * p.fade n) (atTop : Filter ℕ) (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => p.S.σ * (n+1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop p.S.pos
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp ht).const_mul
    ((p.S.σ^j)⁻¹ * Real.exp p.S.σ)
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  have he : p.fade n = Real.exp p.S.σ * Real.exp (-(p.S.σ * (n+1))) := by
    rw [fade,←Real.exp_add]; congr 1; rarith
  rw [he]
  simp only [Function.comp_apply,mul_pow]
  rarith [inv_mul_cancel₀ (pow_ne_zero j p.S.pos.ne') *
    ((n+1:ℝ)^j * Real.exp p.S.σ * Real.exp (-(p.S.σ * (n+1))))]

/-- A small half with a full-solution shadow. `Ref` uses just endpoint conditions,
`Trail` adds strict sign. -/
structure Ref (r : Roll) (s : End) (k : ℤ) (q c : Track) : Prop extends p.Good r where
  sol : (p.ops r).Sol (tail s k) q
  full : (p.ops r).Sol univ c
  lo : |(c k).1| ≤ 2*p.height
  close (n : ℕ) :
    ‖q (s.reach k n)-c (s.reach k n)‖ ≤ 16*p.S.C^2*p.height*p.fade n
  closer (n : ℕ) :
    |(q (s.reach k n)).1-(c (s.reach k n)).1| ≤ p.height/10

structure Trail (r : Roll) (s : End) (k : ℤ) (q c : Track) : Prop extends p.Ref r s k q c where
  start_pos : 0 < signed s (c k).1

theorem fades : Tendsto p.fade atTop (𝓝 0) := by simpa using p.fade_pow 0

variable {p} {c : Track}

private theorem Good.shadow (h : p.Good r) (hq : (p.ops r).Sol (tail s k) q) {a : ℝ}
    (ha : |(q k).1| ≤ a) (hb : ‖(q k).2‖ ≤ 2*p.S.C*a) (hs : a ≤ p.height) :
    ∃ c, p.Ref r s k q c ∧ |(q k).1-(c k).1| ≤ a/10 := by
  let c := ((p.ops r).center k · ((p.ops r).label s k (q k)))
  have hc : (p.ops r).Sol univ c := h.recurs.center_sol ..
  let d := 4*p.S.C * ‖(q k).2 - (c k).2‖
  have hw (n) :
      ‖q (s.reach k n)-c (s.reach k n)‖ ≤ d*p.fade n ∧
      |(q (s.reach k n)).1-(c (s.reach k n)).1| ≤ p.γ*(d*p.fade n) := by
    have hn := reach_mem s k n
    have hn' := h.recurs.shadow hn (q k)
    dsimp only at hn'
    rwa [h.recurs.half_eq hq hn,w,steps_reach] at hn'
  have ha0 := (abs_nonneg _).trans ha
  have hd : d ≤ 4*p.S.C^2*(2*a + |(c k).1|) := by
    unfold d
    have ht := (norm_sub_le ..).trans (add_le_add hb ((norm_snd_le _).trans (h.full_bd hc k)))
    rarith [p.S.C0 * ht]
  have h0 : |(q k).1 - (c k).1| ≤ p.γ*d := by simpa [fade] using (hw 0).2
  have he : |(c k).1| ≤ 2*a := by
    rarith [abs_sub_abs_le_abs_sub (c k).1 (q k).1,abs_sub_comm (q k).1 (c k).1,ha,h0,
      p.γ0*hd,p.soft2*ha0,p.soft2*abs_nonneg (c k).1,ha0]
  have hd' : d ≤ 16*p.S.C^2*a := by rarith [hd,sq_nonneg p.S.C*he]
  have hu : p.γ*d ≤ a/10 := by rarith [p.γ0*hd',p.soft2*ha0,ha0]
  refine ⟨c,⟨h,hq,hc,by rarith [he,hs],fun n => ?_,fun n => ?_⟩,h0.trans hu⟩
  · exact (hw n).1.trans (mul_le_mul_of_nonneg_right (by rarith [hd',sq_nonneg p.S.C * hs])
      (p.fade_pos n).le)
  · apply (hw n).2.trans
    rarith [hu * p.fade_pos n,p.fade_le n * ha0,hs]

theorem Good.trail (h : p.Good r) (hq : (p.ops r).Sol (tail s k) q)
    (hc : q k ∈ p.cone s) :
    ∃ c, p.Trail r s k q c ∧ signed s (q k).1 ≤ 2*signed s (c k).1 := by
  have ha : |(q k).1| = signed s (q k).1 :=
    (abs_signed s _).symm.trans (abs_of_pos (p.cone_pos hc))
  obtain ⟨c,hc',he⟩ := h.shadow hq ha.le hc.2.le hc.1.le
  rw [←abs_signed_sub s] at he
  exact ⟨c,⟨hc',by rarith [(abs_le.mp he).2,p.cone_pos hc]⟩,
    by rarith [(abs_le.mp he).2,p.cone_pos hc]⟩

def weight (n : ℕ) := (n+1:ℝ)⁻¹

theorem weight_pos (n) : 0 < weight n := by unfold weight; positivity

theorem weight_tends : Tendsto weight atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- Uniform envelope for the tail. -/
def envelope (p : Board) (n : ℕ) :=
  16*p.S.C^2*p.height*p.fade n + p.S.C*((2*p.height + p.lb⁻¹)*weight n)

theorem envelope_tends (p : Board) : Tendsto p.envelope atTop (𝓝 0) := by
  simpa using! ((p.fades.const_mul (16*p.S.C^2*p.height)).add
    ((weight_tends.const_mul (2*p.height+p.lb⁻¹)).const_mul p.S.C))

/-- The fast decay predicate on the tail of a track. -/
def Fast (s : End) (k : ℤ) (q : Track) : Prop :=
  Tendsto (fun n : ℕ => (n+1:ℝ) * ‖q (s.reach k n)‖) atTop (𝓝 0)

namespace Trail
variable (h : p.Trail r s k q c)
include h

theorem moves : p.Moves (clock s k c) := h.toGood.moves h.full s k

theorem init : 0 < clock s k c 0 := by rw [clock_zero]; exact h.start_pos

theorem high : clock s k c 0 ≤ 2*p.height :=
  (le_abs_self _).trans (by rw [clock_zero,abs_signed]; exact h.lo)

theorem pos (n) : 0 < clock s k c n := h.moves.pos h.init n

theorem bd (n) : clock s k c n ≤ 2*p.height :=
  (h.moves.le h.init h.high n).trans h.high

theorem abs_eq (n) : |(c (s.reach k n)).1| = clock s k c n :=
  (abs_signed s _).symm.trans (abs_of_pos (h.pos n))

theorem full_norm (n) : ‖c (s.reach k n)‖ ≤ p.S.C * clock s k c n := by
  rw [←h.abs_eq]
  exact h.full_bd h.full _

theorem full_small (n) : ‖c (s.reach k n)‖ ≤ p.ρ/4 := by
  rarith [h.full_norm n,p.S.C0*h.bd n,p.height1,p.pos]

theorem small (hi : i ∈ tail s k) : ‖q i‖ ≤ p.ρ/4 := by
  obtain ⟨n,rfl⟩ := (mem_tail_iff.mp hi).exists_reach
  apply (norm_le_norm_sub_add (q (s.reach k n)) (c (s.reach k n))).trans
  rarith [h.full_norm n,p.S.C0*h.bd n,p.height1,h.close n,p.height2,
    sq_nonneg p.S.C * p.height0 * p.fade_le n,p.pos]

theorem upper (n) : clock s k c n ≤ (2*p.height + p.lb⁻¹)*weight n := by
  rw [weight,←div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact (h.moves.envelopes h.init h.high n).2

theorem envelope (n) : ‖q (s.reach k n)‖ ≤ p.envelope n :=
  (norm_le_norm_sub_add ..).trans (add_le_add (h.close n)
    ((h.full_norm n).trans (mul_le_mul_of_nonneg_left (h.upper n) p.S.C0.le)))

private theorem lower : ∃ c₀ > 0, ∀ n : ℕ, c₀ ≤ (n+1:ℝ)*clock s k c n :=
  ⟨_,inv_pos.mpr (add_pos (inv_pos.mpr h.init) p.ub0),
    fun n => (h.moves.envelopes h.init h.high n).1⟩

private theorem error_small :
    ∀ᶠ n in atTop, ‖q (s.reach k n)-c (s.reach k n)‖ ≤ clock s k c n/4 := by
  obtain ⟨c₀,h₀,hl⟩ := h.lower
  have ht := (p.fade_pow 1).const_mul (64*p.S.C^2*p.height)
  simp only [mul_zero,pow_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds h₀)] with n hn
  apply (h.close n).trans
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
  change _*_ < c₀ at hn
  rarith [hn,hl n]

theorem slow : ¬ Fast s k q := by
  intro hf
  obtain ⟨c₀,h₀,hl⟩ := h.lower
  obtain ⟨n,hn,hm⟩ := (h.error_small.and (hf.eventually
    (gt_mem_nhds (half_pos h₀)))).exists
  have he : clock s k c n ≤ ‖c (s.reach k n)‖ :=
    (h.abs_eq n).symm.trans_le (norm_fst_le (c (s.reach k n)))
  have he' : 3/4*clock s k c n ≤ ‖q (s.reach k n)‖ := by
    rw [norm_sub_rev] at hn
    rarith [hn,he,norm_sub_norm_le (c (s.reach k n)) (q (s.reach k n))]
  change _*_ < _ at hm
  rarith [hm,hl n,(show (0:ℝ)<n+1 by positivity)*he',h₀]

theorem late : ∀ᶠ i in s.towards, q i ∈ p.cone s := by
  rw [←s.map_reach k]
  apply eventually_map.mpr
  filter_upwards [h.error_small,p.envelope_tends.eventually (gt_mem_nhds p.height0)] with n hn hm
  let i := s.reach k n
  change q i ∈ p.cone s
  refine ⟨(le_abs_self _).trans_lt ((abs_signed ..).trans_lt
    ((norm_fst_le (q i)).trans_lt ((h.envelope n).trans_lt hm))), ?_⟩
  have he : |signed s (q i).1 - clock s k c n| ≤ clock s k c n/4 := by
    rw [clock,abs_signed_sub]
    exact (norm_fst_le (q i-c i)).trans hn
  apply (norm_snd_le _).trans_lt
  rarith [p.S.C0*(abs_le.mp he).1,p.S.C1*h.pos n,h.pos n,
    h.full_norm n,hn,norm_sub_norm_le (q i) (c i)]

end Trail

theorem Good.stays_half (h : p.Good r) (hq : (p.ops r).Sol (tail s k) q)
    (hb : ∀ i ∈ tail s k, ‖q i‖ ≤ p.height) :
    (∀ n, ‖q (s.reach k n)‖ ≤ p.envelope n) ∧
    (¬Fast s k q → ∀ᶠ i in s.towards, q i ∈ p.cone s) := by
  obtain ⟨c,hc,_⟩ := h.shadow hq ((norm_fst_le _).trans (hb k (mem_tail s k)))
    ((norm_snd_le _).trans ((hb k (mem_tail s k)).trans
      (by rarith [p.S.C1*p.height0,p.height0]))) le_rfl
  have hm := h.moves hc.full s k
  have ht : 0 ≤ clock s k c 0 := by
    apply hm.nonneg
    intro n
    rw [clock,abs_signed]
    have ha : |(q (s.reach k n)).1| ≤ p.height :=
      (norm_fst_le _).trans (hb _ (reach_mem s k n))
    apply abs_le.mpr
    constructor <;> rarith [abs_le.mp (hc.closer n),abs_le.mp ha,p.height0]
  rcases ht.lt_or_eq with ht|ht
  · have hr : p.Trail r s k q c := ⟨hc,by rwa [clock_zero] at ht⟩
    exact ⟨hr.envelope,fun _ => hr.late⟩
  have hn (n) : ‖q (s.reach k n)‖ ≤ 16*p.S.C^2*p.height*p.fade n := by
    have ha : |(c (s.reach k n)).1| = 0 := by
      rw [←abs_signed s, ←clock,hm.zero ht.symm,abs_zero]
    have hb := h.full_bd hc.full (s.reach k n)
    rw [ha,mul_zero,norm_le_zero_iff] at hb
    simpa only [hb,sub_zero] using hc.close n
  have hf : Fast s k q := by
    have hb := (p.fade_pow 1).const_mul (16*p.S.C^2*p.height)
    simp only [mul_zero,pow_one] at hb
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hb
    rarith [(show (0:ℝ)<n+1 by positivity)*hn n]
  refine ⟨fun n => (hn n).trans (le_add_of_nonneg_right ?_),fun h => (h hf).elim⟩
  have := p.height0
  have := p.lb0
  have := p.S.C0
  have := weight_pos n
  positivity

/-! ### Convergence in families -/

open Bichar
abbrev Phase3 := Bichar.Phase

def knot (r : Roll) := launch r.L r.center

namespace Good
variable (h : p.Good r)
include h

theorem leg0 : LegAt (p.c.hop r.g r.G) r.L r.center := h.leg _ (Metric.mem_ball_self p.pos)
theorem hops0 : p.c.Hops r.g r.G (knot r) := h.hops _ (Metric.mem_ball_self p.pos)
theorem base : p.c.Based r.g (knot r) := h.hops0.based

theorem fixed_knot : p.c.hop r.g r.G (knot r) = knot r := h.leg0.eq.trans h.fixed

theorem face : p.c.Facing r.g r.e := h.seam ▸ h.base.facing_seam p.good
theorem chart_eq : p.c.chart r.g r.e = knot r := h.seam ▸ h.base.chart_seam p.good

theorem closed [EndAPI] : ClosedRay p.c.p r.G r.e :=
  have ⟨_,a,b⟩ := h.pin
  b ▸ EndAPI.closedRay a.about
end Good

variable {ι ι' : Type} {l : Filter ι} {l' : Filter ι'} {R : ι → Roll}

structure Family (p : Board) (l : Filter ι) (R : ι → Roll) (r : Roll) : Prop where
  good : p.Good r
  ev : ∀ᶠ i in l, p.Good (R i)
  pos : Tendsto (fun i => (R i).z) l (𝓝 r.z)
  leg : TendsCOn 1 l (fun i => (R i).L) r.L (r.box p.ρ)
  follows {ι' : Type} {l' : Filter ι'} {a} (ha : Tendsto a l' l) :
    p.c.Follows l' (fun i => (R (a i)).g) r.g ∧
    p.c.Follows l' (fun i => (R (a i)).G) r.G

theorem family (h : p.Good r) (hi : ∀ᶠ i in l, p.Good (R i))
    (t : Tends l p.ρ p.c R r) : p.Family l R r where
  good := h
  ev := hi
  pos := t.pos
  leg := t.leg
  follows ha := ⟨VSeam.follows (t.bg.reindex ha),VSeam.follows (t.lite.reindex ha)⟩

theorem Good.family (h : p.Good r) (l : Filter ι) : p.Family l (fun _ => r) r where
  good := h
  ev := Eventually.of_forall (fun _ => h)
  pos := tendsto_const_nhds
  leg z hz := ((h.cd z hz).of_le (by decide)).tendsCAt
  follows _ := ⟨VSeam.follows_fixed p.good,VSeam.follows_fixed p.good⟩

namespace Family
variable (h : p.Family l R r)
include h

theorem reindex {a} (ha : Tendsto a l' l) : p.Family l' (fun i => R (a i)) r where
  good := h.good
  ev := ha.eventually h.ev
  pos := h.pos.comp ha
  leg z hz := (h.leg z hz).reindex ha
  follows hb := h.follows (ha.comp hb)

theorem bg : p.c.Follows l (fun i => (R i).g) r.g := (h.follows tendsto_id).1
theorem act : p.c.Follows l (fun i => (R i).G) r.G := (h.follows tendsto_id).2

theorem middle : Tendsto (fun i => (R i).center) l (𝓝 r.center) :=
  h.pos.prodMk_nhds h.pos.snd_nhds

theorem atEdge {Z : ι → Edge} {z} (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (R i).atEdge (Z i)) l (𝓝 (r.atEdge z)) :=
  h.middle.add tz

theorem launch {Z z} (hz : z ∈ r.box p.ρ) (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => launch (R i).L (Z i)) l (𝓝 (launch r.L z)) :=
  (Strong.tends_launch (h.leg z hz) (h.good.leg z hz).pos.ne'
    (m := 0) (by decide)).tendsto_apply tz

theorem land {Z z} (hz : z ∈ r.box p.ρ) (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => land (R i).L (Z i)) l (𝓝 (land r.L z)) :=
  (Strong.tends_land (h.leg z hz) (m := 0) (by decide)).tendsto_apply tz

theorem bead : Tendsto (fun i => knot (R i)) l (𝓝 (knot r)) :=
  h.launch (Metric.mem_ball_self p.pos) h.middle

theorem bridge : Tendsto (fun i => (R i).e) l (𝓝 r.e) := by
  rw [←h.good.seam]
  exact (h.good.base.tends_seam p.good h.bg h.bead).congr' (h.ev.mono (fun _ hi => hi.seam))
theorem varies : Ops.Varies l (fun i => p.ops (R i)) (p.ops r) 1 p.S p.γ where
  good := h.good.recurs
  ev := h.ev.mono (fun _ hi => hi.recurs)
  F _ z := (((h.leg _ (r.box_atEdge (p.clip_local z))).tendsto_apply
    (h.atEdge tendsto_const_nhds)).sub h.pos.fst_nhds).sub tendsto_const_nhds
  G _ _ := tendsto_const_nhds.add
    ((h.launch (r.box_atEdge (p.clip_local _)) (h.atEdge tendsto_const_nhds)).snd_nhds.sub
      (h.land (r.box_atEdge (p.clip_local _)) (h.atEdge tendsto_const_nhds)).snd_nhds)
end Family

/-! ### A uniform decoding neighborhood

A joint inverse to launch holds on a definite neighborhood of the bridge.
Though the hop needn't have uniformly bounded derivative,
it does converge continuously at the bridge; this is enough, by continuation.
-/

private theorem persist {X : Type} [TopologicalSpace X] {U : Set X} (hu : IsPreconnected U)
    {P : X → Prop} {a} (ha : a ∈ U) (h : P a)
    (he : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x ∈ U, P x := by
  let V := {x | P x}
  have hs : U ⊆ interior V ∪ interior Vᶜ := by
    intro x hx
    by_cases hp : P x
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr ((he x hx).mono (fun _ e => e.mpr hp)))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr ((he x hx).mono (fun _ e => mt e.mp hp)))
  rcases hu.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) hs with hs|hs
  · exact fun _ hx => interior_subset (hs hx)
  · exact ((interior_subset (hs ha)) h).elim

variable (p)

def phase (r : Roll) := p.c.chart r.g
def grab (r : Roll) (e : Phase3) : Q := (p.phase r e).1 - r.z
def hop (r : Roll) := p.c.hop r.g r.G
def joint (r : Roll) (e) := Hb.joint (p.hop r) (p.phase r e)

structure NearKnot (r : Roll) (e : Phase3) : Prop where
  small : ‖p.grab r e‖ ≤ p.height
  face : p.c.Facing r.g e
  hop : p.c.Hops r.g r.G (p.phase r e)
  box : p.joint r e ∈ r.box p.ρ

structure FitsKnot (r : Roll) (e : Phase3) : Prop extends p.NearKnot r e where
  eq : launch r.L (p.joint r e) = p.phase r e

def Radius (r : Roll) (δ : ℝ) := ∀ e, dist e r.e < δ → p.FitsKnot r e

variable {p}

theorem Good.grab_zero (h : p.Good r) : p.grab r r.e = 0 := by
  rw [grab,phase,h.chart_eq]
  exact sub_self _

theorem Family.grab {Y y} (h : p.Family l R r) (hy : p.c.Facing r.g y) (t : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => p.grab (R i) (Y i)) l (𝓝 (p.grab r y)) :=
  (hy.tends_chart h.bg t).1.fst_nhds.sub h.pos

private theorem Good.radius_of (h : p.Good r) {δ} (hd : 0 < δ)
    (hh : ∀ e, dist e r.e < δ → p.NearKnot r e) : p.Radius r δ := by
  suffices he : ∀ e ∈ Metric.ball r.e δ, launch r.L (p.joint r e) = p.phase r e from
    fun e h => ⟨hh _ h,he _ h⟩
  refine persist (convex_ball _ _).isPreconnected (Metric.mem_ball_self hd) ?_ ?_
  · unfold joint phase hop
    rw [h.chart_eq,knot,h.leg0.joint_eq]
  intro e he
  obtain ⟨-,hf,hp,hq⟩ := hh e he
  have tc : ContinuousAt (p.phase r) e := (hf.cd_chart p.good VSeam.smooth_one).continuousAt
  have hl := h.leg _ hq
  by_cases heq : launch r.L (p.joint r e) = p.phase r e
  · have hu := hl.left
    rw [heq] at hu
    exact (tc.eventually hu).mono (fun _ he => iff_of_true he heq)
  · have tj : ContinuousAt (p.joint r) e := tc.fst.prodMk
      (((hp.cd_hop p.good VSeam.smooth_one VSeam.smooth_one).continuousAt.comp tc).fst.snd)
    exact (((hl.cd_launch.continuousAt.comp tj).sub tc).eventually_ne
      (sub_ne_zero.mpr heq)).mono (fun _ he => iff_of_false (sub_ne_zero.mp he) heq)

private theorem Family.near (h : p.Family l R r) {Y} (t : Tendsto Y l (𝓝 r.e)) :
    ∀ᶠ i in l, p.NearKnot (R i) (Y i) := by
  obtain ⟨tc,hc⟩ := h.good.face.tends_chart h.bg t
  rw [h.good.chart_eq] at tc
  have ts := (h.grab h.good.face t).norm
  rw [h.good.grab_zero,norm_zero] at ts
  obtain ⟨th,hh⟩ := h.good.hops0.tends_hop p.good h.bg h.act tc
  rw [h.good.fixed_knot] at th
  have tj : Tendsto (fun i => p.joint (R i) (Y i)) l (𝓝 r.center) :=
    tc.fst_nhds.prodMk_nhds th.fst_nhds.snd_nhds
  filter_upwards [ts.eventually (ge_mem_nhds p.height0),hc,hh,
    (tj.dist h.middle).eventually (gt_mem_nhds (by simpa using p.pos))] with i
  exact fun a b c d => ⟨a,b,c,d⟩

theorem Family.radius (h : p.Family l R r) :
    ∃ δ > 0, ∀ᶠ i in l, p.Radius (R i) δ := by
  have t : Tendsto (fun y => (R y.1).e + y.2) (l ×ˢ 𝓝 0) (𝓝 r.e) := by
    simpa using! (h.bridge.comp tendsto_fst).add (tendsto_snd (g := 𝓝 (0:Phase3)))
  obtain ⟨U,hu,V,hv,he⟩ := mem_prod_iff.mp ((h.reindex tendsto_fst).near t)
  obtain ⟨δ,hd,hdv⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu,h.ev] with i hi g
  apply g.radius_of hd
  intro e hc
  have hm : e - (R i).e ∈ V := hdv (by simpa [dist_eq_norm] using hc)
  rw [←add_sub_cancel (R i).e e]
  exact he (a := (i,_)) ⟨hi,hm⟩

theorem Good.radius (h : p.Good r) : ∃ δ > 0, p.Radius r δ :=
  let ⟨δ,hd,he⟩ := (h.family (pure ())).radius
  ⟨δ,hd,eventually_pure.mp he⟩

theorem Radius.mono {δ δ'} (h : p.Radius r δ) (hd : δ' ≤ δ) : p.Radius r δ' :=
  fun e he => h e (he.trans_le hd)
/-! ### Decoding stays -/

structure Stay (p : Board) (r : Roll) (I : Set ℤ) (v : ℤ → Phase3) : Prop extends p.Good r where
  unit {i : ℤ} : i ∈ I → normed (v i) = v i
  step {i : ℤ} : i ∈ I → i+1 ∈ I → pRay r.G 0 (v i) p.c.p = v (i+1)
  near {i : ℤ} : i ∈ I → p.FitsKnot r (v i)

def holds (p : Board) (r : Roll) (v : ℤ → Phase3) : Track := fun i => p.grab r (v i)

theorem height_half (p : Board) : p.height ≤ p.ρ/2 := by
  rarith [p.height1,p.S.C1*p.height0,p.pos]

variable {v : ℤ → Phase3} {I : Set ℤ}

namespace Stay
variable (h : p.Stay r I v)
include h

theorem mono {I'} (hs : I' ⊆ I) : p.Stay r I' v :=
  ⟨h.toGood,fun hi => h.unit (hs hi),fun hi hj => h.step (hs hi) (hs hj),fun hi => h.near (hs hi)⟩

theorem seam_eq (hi : i ∈ I) : p.c.seam r.g (p.phase r (v i)) = v i :=
  (h.near hi).face.seam_chart.trans (h.unit hi)
theorem legs (hi : i ∈ I) (hj : i+1 ∈ I) :
    launch r.L (r.atEdge (edge (p.holds r v) i)) = p.phase r (v i) ∧
    land r.L (r.atEdge (edge (p.holds r v) i)) = p.phase r (v (i+1)) := by
  have hp : p.c.hop r.g r.G (p.phase r (v i)) = p.phase r (v (i+1)) := by
    have g := (h.near hi).hop
    have hb : p.c.Based r.g (p.c.hop r.g r.G _) := g.passes.based_end
    have he := g.seam_hop
    rw [h.seam_eq hi,h.step hi hj] at he
    exact (hb.chart_seam p.good).symm.trans (congrArg _ he)
  have he : r.atEdge (edge (p.holds r v) i) = p.joint r (v i) := by
    rw [joint,hop,Hb.joint,hp]
    apply Prod.ext
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
  rw [he,←(h.leg _ (h.near hi).box).eq,(h.near hi).eq,hp]
  exact ⟨rfl,rfl⟩

theorem bound (hi : i ∈ I) : ‖p.holds r v i‖ ≤ p.height :=
  (h.near hi).small

theorem small (hi : i ∈ I) : ‖p.holds r v i‖ ≤ p.ρ/2 :=
  (h.bound hi).trans p.height_half

theorem clip (hi : i ∈ I) (hj : i+1 ∈ I) :
    p.clipE (edge (p.holds r v) i) = edge (p.holds r v) i :=
  p.clipE_eq (edge_norm (h.small hi) (h.small hj))

theorem sol : (p.ops r).Sol I (p.holds r v) where
  step {i} hi hj := by
    have he := congrArg (fun x => x.1.1) (h.legs hi hj).2
    let z := edge (p.holds r v) i
    change _ = z.1.1 + (r.u (p.clipE z) - (p.clipE z).1.1)
    rw [h.clip hi hj,add_sub_cancel,Roll.u]
    exact congrArg (· - r.z.1) he.symm
  side {i} hi hj hk := by
    have hi' : i-1+1 ∈ I := by rwa [sub_add_cancel]
    have he := (h.legs hj hi').2
    have hc := h.clip hj hi'
    rw [edge,sub_add_cancel] at he hc
    have hc' := h.clip hi hk
    rw [edge] at hc'
    have hx := p.clipX_eq ((norm_snd_le _).trans (h.small hi))
    simp only [ops,hc,hc',hx,Roll.send,Roll.rcv]
    have he' := (h.legs hi hk).1
    rw [edge] at he'
    rw [he,he',sub_self,add_zero]

end Stay

theorem Stay.full (h : p.Stay r univ v) (i) : v i = r.e := by
  have hz := h.stays_full h.sol (fun _ => h.bound (mem_univ _))
  have he := (h.legs (mem_univ i) (mem_univ _)).1
  have he0 : edge (p.holds r v) i = 0 := by rw [edge,hz,hz]; rfl
  rw [he0,Roll.atEdge,add_zero] at he
  rw [←h.seam_eq (mem_univ i),←he,h.seam]
/-! ### Oriented hops -/

def pick {α : Type} (s : End) (a b : α) := match s with
| .stable => a
| .unstable => b

/-- Edge array from a pair of consecutive points (in the staying direction). -/
def join (s : End) (x y : Q) : Edge :=
  (pick s x y, (pick s y x).2)

@[simp] theorem join_zero (s) : join s 0 0 = 0 := by cases s <;> rfl

theorem join_bd (s) (x y) : ‖join s x y‖ ≤ max ‖x‖ ‖y‖ := by
  cases s
  · exact max_le_max le_rfl (norm_snd_le y)
  · rw [max_comm]
    exact max_le_max le_rfl (norm_snd_le x)

theorem join_sub (s x y x' y') : join s x y - join s x' y' = join s (x-x') (y-y') := by
  cases s <;> rfl

theorem tends_join (s) {X Y x y} (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => join s (X i) (Y i)) l (𝓝 (join s x y)) := by
  cases s
  · exact hx.prodMk_nhds hy.snd_nhds
  · exact hy.prodMk_nhds hx.snd_nhds

def send (r : Roll) (s : End) (z : Edge) :=
  pick s (launch r.L) (land r.L) (r.atEdge z)

def recv (r : Roll) (s : End) (z : Edge) :=
  pick s (land r.L) (launch r.L) (r.atEdge z)

/-- Multiplier of virtual contact form. -/
def multiplier (r : Roll) (s : End) (z : Edge) :=
  pick s (r.m z) (r.m z)⁻¹
def beginTime (p : Board) (s : End) := pick s 0 p.c.p
def finish (p : Board) (s : End) := pick s p.c.p 0

structure Flight (p : Board) (r : Roll) (s : End) (a b : Hb.Phase) (M : ℝ) : Prop where
  pass : p.c.Passes r.g r.G (p.beginTime s) (p.finish s) a
  next : p.c.pass r.g r.G (p.beginTime s) (p.finish s) a = b
  freq : p.c.freq r.g r.G (p.beginTime s) (p.finish s) a = M⁻¹

namespace Good
variable (h : p.Good r) {z : Edge}
include h

theorem send_zero (s) : send r s 0 = knot r := by
  rw [send,Roll.atEdge,add_zero]
  cases s
  · rfl
  · exact h.fixed

theorem cd_send (s) (hz : p.Local z) : ContDiffAt ℝ 1 (send r s) z := by
  have hl := h.leg _ (r.box_atEdge hz)
  cases s
  · exact hl.cd_launch.comp z (contDiffAt_const.add contDiffAt_id)
  · exact hl.cd_land.comp z (contDiffAt_const.add contDiffAt_id)

theorem flight (s) (hz : p.Local z) :
    p.Flight r s (send r s z) (recv r s z) (multiplier r s z) := by
  have hl := h.leg _ (r.box_atEdge hz)
  have hp := h.hops _ (r.box_atEdge hz)
  have hf := hp.freq_lu p.good hl
  cases s
  · exact ⟨hp.passes,hl.eq,hf⟩
  · change p.Flight _ _ (land _ _) _ _
    rw [←hl.eq]
    exact ⟨hp.passes.rev p.good,hp.passes.pass_pass p.good,
      (hp.passes.rev_freq p.good).trans (congrArg Inv.inv hf)⟩

end Good

theorem Family.send (h : p.Family l R r) (s) {Z z} (hz : p.Local z)
    (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => send (R i) s (Z i)) l (𝓝 (send r s z)) := by
  cases s
  · exact h.launch (r.box_atEdge hz) (h.atEdge tz)
  · exact h.land (r.box_atEdge hz) (h.atEdge tz)

/-! ### An orbit in the band -/

structure Tail (p : Board) (r : Roll) (s : End) (k : ℤ) (q : Track) : Prop extends p.Good r where
  sol : (p.ops r).Sol (tail s k) q
  small {i : ℤ} : i ∈ tail s k → ‖q i‖ ≤ p.ρ/2
  bound (n) : ‖q (s.reach k n)‖ ≤ p.envelope n

theorem Trail.orbit (h : p.Trail r s k q c) : p.Tail r s k q :=
  ⟨h.toGood,h.sol,fun hi => (h.small hi).trans (by rarith [p.pos]),h.envelope⟩
theorem Stay.orbit (h : p.Stay r (tail s k) v) : p.Tail r s k (p.holds r v) :=
  ⟨h.toGood,h.sol,h.small,(h.stays_half h.sol (fun _ => h.bound)).1⟩

def spot (s : End) (k : ℤ) (q : Track) (n : ℕ) := q (s.reach k n)
def pair (s k q n) := join s (spot s k q n) (spot s k q (n+1))
def point (r s k q n) := send r s (pair s k q n)
def state (p : Board) (r : Roll) (s k q n) := p.c.seam r.g (point r s k q n)

@[simp] theorem spot_zero (s k q) : spot s k q 0 = q k := by rw [spot,End.reach_zero]

theorem up (k n) : End.stable.reach k (n+1) = End.stable.reach k n + 1 :=
  End.reach_add ..

theorem down (k n) : End.unstable.reach k (n+1) + 1 = End.unstable.reach k n := by
  rw [End.reach_add]
  exact sub_add_cancel ..

theorem pair_up (k q n) : pair .stable k q n = edge q (End.stable.reach k n) := by
  rw [pair,spot,spot,up]
  rfl

theorem pair_down (k q n) : pair .unstable k q n = edge q (End.unstable.reach k (n+1)) := by
  rw [edge,down]
  rfl

namespace Tail
variable (h : p.Tail r s k q) (n : ℕ)
include h

theorem spot_small : ‖spot s k q n‖ ≤ p.ρ/2 := h.small (reach_mem ..)

theorem loc : p.Local (pair s k q n) :=
  p.local_of_le ((join_bd ..).trans (max_le (h.spot_small _) (h.spot_small _)))

theorem land (hi : i ∈ tail s k) (hj : i+1 ∈ tail s k) :
    (land r.L (r.atEdge (edge q i))).1 = r.z + q (i+1) := by
  apply Prod.ext
  · rw [Prod.fst_add,step_eq h.sol hi hj (edge_norm (h.small hi) (h.small hj)),
      Roll.u,add_sub_cancel]
    rfl
  · rfl

theorem fst : (point r s k q n).1 = r.z + spot s k q n := by
  cases s
  · rfl
  · rw [point,pair_down,spot,←down k n]
    exact h.land (reach_mem ..) (by rw [down]; exact reach_mem ..)

theorem match_eq (he : i+1 = j)
    (hi : i ∈ tail s k) (hj : j ∈ tail s k) (hk : j+1 ∈ tail s k) :
    Hb.land r.L (r.atEdge (edge q i)) = launch r.L (r.atEdge (edge q j)) := by
  apply Prod.ext
  · subst j; exact h.land hi hj
  · obtain rfl : i = j-1 := by omega
    exact (side_eq h.sol hj ⟨hi,hk⟩ (edge_norm (h.small hi) (he.symm ▸ h.small hj))
      (edge_norm (h.small hj) (h.small hk))).symm

theorem next : recv r s (pair s k q n) = point r s k q (n+1) := by
  cases s
  · rw [point,pair_up,pair_up]
    exact h.match_eq (up ..).symm (reach_mem ..) (reach_mem ..)
      (by rw [←up]; exact reach_mem ..)
  · rw [point,pair_down,pair_down]
    exact (h.match_eq (down ..) (reach_mem ..) (reach_mem ..)
      (by rw [down]; exact reach_mem ..)).symm

theorem flight :
    p.Flight r s (point r s k q n) (point r s k q (n+1)) (multiplier r s (pair s k q n)) :=
  h.next n ▸ h.toGood.flight s (h.loc n)

theorem based : p.c.Based r.g (point r s k q n) := (h.flight n).pass.based

theorem grab_eq : p.grab r (p.state r s k q n) = spot s k q n := by
  rw [grab,phase,state,(h.based n).chart_seam p.good,h.fst,add_sub_cancel_left]

end Tail

theorem Stay.state_eq (h : p.Stay r (tail s k) v) (n) :
    p.state r s k (p.holds r v) n = v (s.reach k n) := by
  have he : point r s k (p.holds r v) n = p.phase r (v (s.reach k n)) := by
    cases s
    · rw [point,pair_up]
      exact (h.legs (reach_mem _ _ n) (by rw [←up _ n]; exact reach_mem ..)).1
    · rw [point,pair_down,←down k n]
      exact (h.legs (reach_mem _ _ (n+1)) (by rw [down]; exact reach_mem ..)).2
  rw [state,he,h.seam_eq (reach_mem ..)]
/-! ### Reading the orbit as a ray -/

def time (p : Board) (s : End) (n : ℕ) : ℝ := s.reach 0 n * p.c.p

@[simp] theorem time_zero (p : Board) (s : End) : p.time s 0 = 0 := by simp [time]

theorem between (p : Board) {t} (ht : 0 ≤ signed s t) :
    ∃ n, t ∈ uIcc 0 (p.time s n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (signed s t / p.c.p)
  have hh := (div_lt_iff₀ p.good.pos).mp hn
  refine ⟨n,?_⟩
  cases s
  · exact mem_uIcc_of_le ht (by simpa [time,End.reach,signed] using hh.le)
  · rw [uIcc_comm]
    refine mem_uIcc_of_le ?_ (neg_nonneg.mp ht)
    simp [time,End.reach]
    change -t < _ at hh
    rarith [hh]

section
variable [EndAPI]

omit [EndAPI] in
private theorem period_z (p : Board) {X : Type*} {f : V 4 → X}
    (hf : Function.Periodic f (tx p.c.p 0)) (i : ℤ) :
    Function.Periodic f (tx (i*p.c.p) 0) := by
  have he := tx_smul p.c.p (0 : V 3) i
  rw [smul_zero,Int.cast_smul_eq_zsmul] at he
  rw [he]
  exact hf.zsmul i

namespace Good
variable (h : p.Good r)
include h

theorem shift (i : ℤ) : shift (i*p.c.p) r.G = r.G :=
  funext (period_z p h.closed.per i)

theorem p_echo (i : ℤ) (a e b) :
    pRay r.G a e b = pRay r.G (a + i*p.c.p) e (b + i*p.c.p) := by
  simpa only [h.shift] using pRay_shift (i*p.c.p) r.G a e b

theorem through_echo (i : ℤ) {a e b} (he : Through r.G p.c.U a e b) :
    Through r.G p.c.U (a+i*p.c.p) e (b+i*p.c.p) := by
  have hp : Function.Periodic (· ∈ p.c.U) (tx p.c.p 0) := fun x => propext (p.good.echo x)
  exact (through_shift _ (fun x => (period_z p hp i x).symm.to_iff)).mp (by rwa [h.shift])

theorem step_echo {e} (he : Through r.G p.c.U (p.beginTime s) e (p.finish s)) (n) :
    Through r.G p.c.U (p.time s n) e (p.time s (n+1)) ∧
      pRay r.G (p.time s n) e (p.time s (n+1)) = pRay r.G (p.beginTime s) e (p.finish s) ∧
      ray r.G (p.time s n) e (p.time s (n+1)) = ray r.G (p.beginTime s) e (p.finish s) := by
  have : ∃ i : ℤ, p.time s n = p.beginTime s + i*p.c.p ∧ p.time s (n+1) = p.finish s + i*p.c.p := by
    cases s
    · refine ⟨_,(zero_add _).symm,?_⟩
      rw [time,up,Int.cast_add,Int.cast_one]
      change _ = p.c.p + _
      rarith
    · refine ⟨_,?_,(zero_add _).symm⟩
      rw [time,← down _ n,Int.cast_add,Int.cast_one]
      change _ = p.c.p + _
      rarith
  obtain ⟨i,a,b⟩ := this
  rw [a,b]
  exact ⟨h.through_echo _ he,(h.p_echo i ..).symm,by rw [←ray_shift,h.shift]⟩

end Good

namespace Tail
variable (h : p.Tail r s k q)
include h

theorem one (n) : Through r.G p.c.U (p.time s n) (p.state r s k q n) (p.time s (n+1)) ∧
    pRay r.G (p.time s n) (p.state r s k q n) (p.time s (n+1)) = p.state r s k q (n+1) := by
  have f := h.flight n
  obtain ⟨ha,hb,_⟩ := h.step_echo f.pass.seam_step n
  rw [←f.pass.seam_pass,f.next] at hb
  exact ⟨ha,hb⟩

theorem go (n) : Through r.G p.c.U 0 (p.state r s k q 0) (p.time s n) ∧
    pRay r.G 0 (p.state r s k q 0) (p.time s n) = p.state r s k q n := by
  induction n with
  | zero =>
    have ht := (h.one 0).1
    rw [time_zero] at ht ⊢
    rw [pRay_self]
    exact ⟨ht.sub left_mem_uIcc,normed_normed _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := h.one n
    rw [←ih.2] at a b
    have he := ih.1.trans (through_normed.mp a)
    rw [ih.1.lives.p_comp he.lives] at b
    exact ⟨he,b⟩

theorem ray {t} (ht : 0 ≤ signed s t) : Through r.G p.c.U 0 (p.state r s k q 0) t :=
  let ⟨n,hn⟩ := p.between ht
  (h.go n).1.sub hn

end Tail
end
/-! ### Tests at infinity -/

theorem Family.late {K : ι → ℤ} {Q : ι → Track}
    (h : p.Family l R r) (hQ : ∀ᶠ i in l, p.Tail (R i) s (K i) (Q i))
    {n} (hn : Tendsto n l atTop) :
    Tendsto (fun i => p.state (R i) s (K i) (Q i) (n i)) l (𝓝 r.e) := by
  have hz {n} (tn : Tendsto n l atTop) :
      Tendsto (fun i => spot s (K i) (Q i) (n i)) l (𝓝 0) :=
    squeeze_zero_norm' (hQ.mono (fun _ hi => hi.bound _)) (p.envelope_tends.comp tn)
  have tj := tends_join s (hz hn) (hz ((tendsto_add_atTop_nat 1).comp hn))
  rw [join_zero] at tj
  have ts := h.send s p.local_zero tj
  rw [h.good.send_zero] at ts
  rw [←h.good.seam]
  exact h.good.base.tends_seam p.good h.bg ts

private theorem test_cd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ℕ → E} {x : E} {f : E → F}
    (hf : ContDiffAt ℝ 1 f x) (tx : Tendsto X atTop (𝓝 x))
    (h : Tendsto (fun n : ℕ => (n:ℝ) * ‖X n-x‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ‖f (X n)-f x‖) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (hf.differentiableAt (by decide)).hasFDerivAt.isBigO_sub.bound
  have ht := h.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [tx.eventually hC] with n hn
  rarith [Nat.cast_nonneg (α := ℝ) n * hn]

namespace Tail
variable (h : p.Tail r s k q)
include h

theorem tends : Tendsto (p.state r s k q) atTop (𝓝 r.e) :=
  (h.family _).late (Eventually.of_forall (fun _ => h)) tendsto_id

theorem tends_spot : Tendsto (spot s k q) atTop (𝓝 0) :=
  squeeze_zero_norm h.bound p.envelope_tends

theorem fast_iff :
    Tendsto (fun n : ℕ => (n:ℝ)*‖p.state r s k q n - r.e‖) atTop (𝓝 0) ↔ Fast s k q := by
  constructor
  · intro hf
    have hc : ContDiffAt ℝ 1 (p.grab r) r.e :=
      (h.face.cd_chart p.good VSeam.smooth_one).fst.sub contDiffAt_const
    have ht := (test_cd hc h.tends hf).add h.tends_spot.norm
    simpa only [h.grab_eq,h.grab_zero,sub_zero,←add_one_mul,norm_zero,add_zero] using! ht
  intro hf
  have tj : Tendsto (pair s k q) atTop (𝓝 0) :=
    (join_zero s) ▸ tends_join s h.tends_spot (h.tends_spot.comp (tendsto_add_atTop_nat 1))
  have hc : ContDiffAt ℝ 1 (p.c.seam r.g ∘ send r s) 0 :=
    ContDiffAt.comp 0 (by rw [h.send_zero]; exact h.base.cd_seam p.good VSeam.smooth_one)
      (h.cd_send s p.local_zero)
  rw [show r.e = p.c.seam r.g (send r s 0) by rw [h.send_zero]; exact h.seam.symm]
  apply test_cd hc tj
  change Tendsto (fun n : ℕ => (n+1:ℝ)*‖spot s k q n‖) _ _ at hf
  have ht := hf.max (hf.comp (tendsto_add_atTop_nat 1))
  rw [max_self] at ht
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht
  rw [sub_zero]
  apply (mul_le_mul_of_nonneg_left (join_bd ..) (Nat.cast_nonneg n)).trans
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
  exact max_le_max (mul_le_mul_of_nonneg_right (by rarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by rarith) (norm_nonneg _))

variable [EndAPI]

theorem ends : EndsAt r.G s r.e 0 (p.state r s k q 0) := by
  rw [h.closed.endsAt_seam,←s.map_reach 0,tendsto_map'_iff]
  exact ⟨eventually_map.mpr (Eventually.of_forall (fun n => (h.go n).1.lives)),
    h.tends.congr (fun n => (h.go n).2.symm)⟩

theorem peel_iff : Peeled r.G s r.e 0 (p.state r s k q 0) ↔ ¬Fast s k q := by
  rw [h.closed.peeled_seam,and_iff_right h.ends,←s.map_reach 0,tendsto_map'_iff,
    tendsto_zero_iff_norm_tendsto_zero,←h.fast_iff]
  have he (n) : |(s.reach 0 n : ℝ)| = n := by cases s <;> simp [End.reach]
  simp only [Function.comp_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (dist_nonneg),
    he]
  have ht (n) : (s.reach 0 n : ℝ) * p.c.p = p.time s n := rfl
  simp only [ht,(h.go _).2,dist_eq_norm]

end Tail

variable [EndAPI]

namespace Stay
variable (h : p.Stay r (tail s k) v)
include h

omit [EndAPI] in
theorem initial : p.state r s k (p.holds r v) 0 = v k := by rw [h.state_eq,End.reach_zero]

theorem ends : EndsAt r.G s r.e 0 (v k) := h.initial ▸ h.orbit.ends

theorem peel_iff : Peeled r.G s r.e 0 (v k) ↔ ¬Fast s k (p.holds r v) := by
  rw [←h.orbit.peel_iff,h.initial]

theorem peel (hc : p.grab r (v k) ∈ p.cone s) : Peeled r.G s r.e 0 (v k) :=
  let ⟨_,g,_⟩ := h.trail h.sol hc
  h.peel_iff.mpr g.slow

theorem late (hp : Peeled r.G s r.e 0 (v k)) :
    ∀ᶠ i in s.towards, p.grab r (v i) ∈ p.cone s :=
  (h.stays_half h.sol (fun _ => h.bound)).2 (h.peel_iff.mp hp)

end Stay

theorem Good.ray_stay (h : p.Good r) {δ} (hr : p.Radius r δ)
    {t e} (he : ∀ i ∈ I, Lives r.G t e (i*p.c.p) ∧ dist (pRay r.G t e (i*p.c.p)) r.e < δ) :
    p.Stay r I (fun i => pRay r.G t e (i*p.c.p)) where
  toGood := h
  unit _ := normed_normed _
  step {i} hi hj := by
    rw [h.p_echo i 0,zero_add,show p.c.p+i*p.c.p = ↑(i+1)*p.c.p from by
      rw [Int.cast_add,Int.cast_one]; rarith]
    exact (he _ hi).1.p_comp (he _ hj).1
  near hi := hr _ (he _ hi).2

omit [EndAPI] in
private theorem tail_exists {P : ℤ → Prop} (h : ∀ᶠ i in s.towards, P i) :
    ∃ k, ∀ i ∈ tail s k, P i := by
  cases s
  · exact eventually_atTop.mp h
  · exact eventually_atBot.mp h

theorem Good.late (h : p.Good r) {t e} (he : Peeled r.G s r.e t e) :
    ∀ᶠ (i : ℤ) in s.towards, p.c.Facing r.g (pRay r.G t e (i*p.c.p)) ∧
      p.grab r (pRay r.G t e (i*p.c.p)) ∈ p.cone s := by
  obtain ⟨δ,hd,hr⟩ := h.radius
  obtain ⟨hl,ht⟩ := h.closed.endsAt_seam.mp (h.closed.peeled_seam.mp he).1
  obtain ⟨k,hk⟩ := tail_exists (hl.and (Metric.tendsto_nhds.mp ht δ hd))
  have g := h.ray_stay hr hk
  have hp : Peeled r.G s r.e 0 (pRay r.G t e (k*p.c.p)) := by
    rw [←h.closed.peeled_echo k,zero_add]
    exact he.along (hk _ (mem_tail s k)).1
  filter_upwards [s.eventually_later k,g.late hp] with i hi hg
  exact ⟨(g.near (mem_tail_iff.mpr hi)).face,hg⟩

/-! ### Local persistence for stays -/

variable (p)

structure Shelter (r : Roll) (δ : ℝ) : Prop where
  step {e} : dist e r.e ≤ δ → ∀ s, Through r.G p.c.U (p.beginTime s) e (p.finish s)

omit [EndAPI] in
theorem Good.shelter {p : Board} (h : p.Good r) : ∃ δ > 0, p.Shelter r δ := by
  have ht (s) : Through r.G p.c.U (p.beginTime s) r.e (p.finish s) := by
    have t := (h.flight s p.local_zero).pass.seam_step
    rw [h.send_zero] at t
    exact h.seam ▸ t
  have he (s) : ∀ᶠ e in 𝓝 r.e, Through r.G p.c.U (p.beginTime s) e (p.finish s) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      ((ht s).eventually p.good.op)
  obtain ⟨δ,hd,ht⟩ := Metric.mem_nhds_iff.mp ((he .stable).and (he .unstable))
  refine ⟨δ/2,half_pos hd,⟨fun {e} h s => ?_⟩⟩
  have he := ht (show e ∈ Metric.ball r.e δ from h.trans_lt (half_lt_self hd))
  cases s
  · exact he.1
  · exact he.2
theorem Family.enter {p : Board} [l.NeBot] {δ}
    (h : p.Family l R r) (hs : p.Shelter r δ) {S : ℝ}
    {I : ι → Set ℤ} {v : ι → ℤ → Phase3} {e} {k : ι → ℤ}
    (hv : ∀ᶠ i in l, Confined p.c.p S (R i).G r.e δ (I i) (v i))
    (hn : ∀ n, ∀ᶠ i in l, s.reach (k i) n ∈ I i)
    (tk : Tendsto (fun i => v i (k i)) l (𝓝 e))
    (hp : Peeled r.G s r.e 0 e) :
    ∃ n, ∀ᶠ i in l, p.grab (R i) (v i (s.reach (k i) n)) ∈ p.cone s := by
  have hk : ∀ᶠ i in l, k i ∈ I i := by simpa using hn 0
  have he : dist e r.e ≤ δ := le_of_tendsto (tk.dist tendsto_const_nhds)
    ((hv.and hk).mono (fun _ h => (h.1.stays h.2).le))
  let y (n) := pRay r.G 0 e (p.time s n)
  have ty (n) (ht : Through r.G p.c.U 0 e (p.time s n)) :
      Tendsto (fun i => v i (s.reach (k i) n)) l (𝓝 (y n)) := by
    have tx : Tendsto (fun i => pRay (R i).G 0 (v i (k i)) (p.time s n)) l (𝓝 (y n)) :=
      (cd_normed (n := 1) ht.lives.finish.2).continuousAt.tendsto.comp (h.act ht tk).1
    refine tx.congr' ?_
    filter_upwards [hv,hk,hn n] with i hv hk hn
    have ee := hv.arrive hk hn
    have hd : (s.reach (k i) n : ℝ) - k i = s.reach 0 n := by
      cases s <;> simp [End.reach]
    rw [hd] at ee
    exact ee
  have ht (n) : Through r.G p.c.U 0 e (p.time s n) := by
    induction n with
    | zero =>
      rw [time_zero]
      exact (hs.step he .stable).sub left_mem_uIcc
    | succ n ih =>
      have hm : dist (y n) r.e ≤ δ := le_of_tendsto ((ty n ih).dist tendsto_const_nhds)
        ((hv.and (hn n)).mono (fun _ h => (h.1.stays h.2).le))
      exact ih.trans (through_normed.mp (h.good.step_echo (hs.step hm s) n).1)
  have hl := h.good.late hp
  rw [←s.map_reach 0] at hl
  obtain ⟨n,hf,hc⟩ := (eventually_map.mp hl).exists
  exact ⟨n,(h.grab hf (ty n (ht n))).eventually ((p.cone_open s).eventually_mem hc)⟩

variable {p}

theorem Stay.peel_later {S} (h : p.Stay r (tail s k) v)
    (g : SeamChain p.c.p S r.G (tail s k) v)
    (hi : i ∈ tail s k) (hc : p.grab r (v i) ∈ p.cone s) :
    Peeled r.G s r.e 0 (v k) := by
  have hs : tail s i ⊆ tail s k := fun _ hj =>
    mem_tail_iff.mpr ((mem_tail_iff.mp hi).trans (mem_tail_iff.mp hj))
  have he := ((h.mono hs).peel hc).along (g.go hi (mem_tail ..)).lives
  rw [g.arrive hi (mem_tail ..)] at he
  rw [←h.closed.peeled_echo (k-i),zero_add,Int.cast_sub]
  exact he

theorem Family.localBridge {R : Hy Roll} (h : p.Family uf (@R) r)
    (S) {G : Hy Met} {b : Hy Phase3} (hG : Ev (R.G = G)) (hb : Ev (R.e = b)) :
    LocalBridge p.c.p S r.G r.e G b := by
  obtain ⟨δ,hd,hs⟩ := h.good.shelter
  obtain ⟨σ,hσ,hr⟩ := h.radius
  let a := min δ (σ/2)
  have ha : p.Shelter r a := ⟨fun he => hs.step (he.trans (min_le_left ..))⟩
  have move {I : Hy (Set ℤ)} {v : Hy (ℤ → Phase3)} (g : Ev (Confined p.c.p S G r.e a I v)) :
      Ev (Confined p.c.p S R.G r.e a I v) ∧ Ev (p.Stay R I v) := by
    have hg : Ev (Confined p.c.p S R.G r.e a I v) := by
      filter_upwards [hG,g] with _ e g
      rwa [e]
    refine ⟨hg,?_⟩
    filter_upwards [hg,h.ev,hr,Metric.tendsto_nhds.mp h.bridge _ (half_pos hσ)] with _ g h hr he
    refine ⟨h,fun hi => normed_eq (g.state hi).2,g.step,fun {i} hi => hr _ ?_⟩
    apply (dist_triangle_right _ _ r.e).trans_lt
    rarith [g.stays hi,he,(show a ≤ σ/2 from min_le_right ..)]
  refine ⟨a,lt_min hd (half_pos hσ),?_⟩
  constructor
  · intro v g
    filter_upwards [(move g).2,hb] with _ h e
    exact fun i => (h.full i).trans e
  · intro s k v g
    have eq (k) : s.tail k = tail s k := Set.ext (fun _ => mem_tail_iff.symm)
    have g' : Ev (Confined p.c.p S G r.e a (tail s k) v) := by
      filter_upwards [g] with _ g
      rwa [←eq]
    obtain ⟨gc,gs⟩ := move g'
    constructor
    · filter_upwards [gs,hG,hb] with _ g h e
      rw [←h,←e]
      exact g.ends
    intro e te pe
    obtain ⟨n,hn⟩ := h.enter ha gc
      (fun _ => Eventually.of_forall fun _ => reach_mem ..) te pe
    filter_upwards [gs,gc,hG,hb,hn] with _ g gc h e hn
    rw [←h,←e]
    exact g.peel_later gc.toSeamChain (reach_mem ..) hn
  · intro i j v e f len g te tf pe pf
    obtain ⟨gc,gs⟩ := move g
    have len' (n : ℤ) : Ev (n ≤ j-i) := len (eventually_ge_atTop _)
    obtain ⟨n,hn⟩ := h.enter (k := @i) ha gc (fun n => by
      filter_upwards [len' n] with _ h
      simp only [End.reach,mem_Icc]
      omega) te pe
    obtain ⟨m,hm⟩ := h.enter (k := @j) ha gc (fun n => by
      filter_upwards [len' n] with _ h
      simp only [End.reach,mem_Icc]
      omega) tf pf
    have bad : ∀ᶠ _ in uf, False := by
      filter_upwards [gs,hn,hm,len' (n+m)] with u g hn hm hh
      have hsub : Icc (End.stable.reach (@i u) n) (End.unstable.reach (@j u) m) ⊆ Icc (@i u) (@j u) :=
        Icc_subset_Icc (by simp [End.reach]) (by simp [End.reach])
      exact g.cannot_cross (by simp only [End.reach]; omega) (g.mono hsub).sol hn hm
    exact bad.exists.choose_spec

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band
