module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Stable
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The normalized far-strip equations

Main analytic part for the `SolveAPI` and `UpAPI` constructions
(variants of CLK W2 and W5).

* Subtract the reference and a solution of the linearized system,
  divide by a weight w, and evolve in
  logarithmic time; get `Cfg.EqAt` for the difference field u.
  See `Cfg.system` (checking the stable structure) and
  `Cfg.transfer` (return to original equation).
* Two sharpening steps on the normalized solution, for tiers 1
  and 2 respectively. `Cfg.estimates` gives pointwise bounds
  with RHS of the equation controlled in terms of powers of decay
  (rho) and norms of the same tier. `Cfg.sharpen` derives the
  bounds by transport, with a barrier exploiting integrability
  of root (= w^(1/24)) along the incoming transport direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set PDE Stable Est _root_.Filter Asymptotics
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

attribute [local irreducible] jnorm

abbrev E (ι : Type) := ι → ℝ

/-- Slots for a field and its angular derivatives, divided by
the assigned scales. -/
abbrev Slot (ι : Type) := E ι × (Fin 2 → E ι)

/-- Root weight, reference, linear solution. -/
abbrev Param (ι : Type) := ℝ × Slot ι × Slot ι

/-- Normalized field and auxiliary scalar. -/
abbrev U (ι : Type) := E ι × ℝ

abbrev Q (ι : Type) := ℝ × Param ι
abbrev Z (ι : Type) := Q ι × U ι
abbrev Pair (ι : Type) := Q ι × E ι

structure Cfg (ι : Type) [Fintype ι] extends Profile ι where
  d : Bool
  good : toProfile.Good d

variable {ι : Type} [Fintype ι]

namespace Cfg

variable (P : Cfg ι)

def factors := P.good.factors.some

def power (i) := if P.tier i = 0 then 1 else 2

def normD (i) := P.normalized P.d i

def speed (i : ι) : ℝ := if P.incoming i then 2 else 0

lemma power_bounds (i) : 1 ≤ P.power i ∧ P.power i ≤ 2 := by unfold power; split <;> decide

/-- Exponent for terms carrying a small root weight. -/
def aux (i) := if P.incoming i then P.tier i else P.power i

lemma aux_le (i) : P.aux i ≤ P.power i := by
  unfold aux power
  have := P.good.tier_le i
  split
  · split <;> omega
  · exact le_rfl

/-! ## Price of inserting a slot -/

def base (q : Q ι) (j) := q.1 ^ P.r j * q.2.2.1.1 j
def dir (q : Q ι) (j) := q.1 ^ P.tier j * q.2.2.2.1 j
def dx (q : Q ι) (a) (j) := q.1 ^ P.r j * q.2.2.1.2 a j
def dd (q : Q ι) (a) (j) := q.1 ^ P.tier j * q.2.2.2.2 a j

lemma compnt {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → ι → B} {n} (h : ContDiff ℝ n f) (i) : ContDiff ℝ n (fun x => f x i) :=
  contDiff_pi.mp h i

lemma cd_base : ContDiff ℝ ∞ P.base :=
  contDiff_pi.mpr fun i => (contDiff_fst.pow _).mul (compnt contDiff_snd.snd.fst.fst i)

lemma cd_dir : ContDiff ℝ ∞ P.dir :=
  contDiff_pi.mpr fun i => (contDiff_fst.pow _).mul (compnt contDiff_snd.snd.snd.fst i)

def rot (e : ℝ) (X : E ι) (i j) := ∑ k, X k * P.factors.R (e,X) k i j
def link (e : ℝ) (X : E ι) (i j) := P.factors.C (e,X) i j

lemma rot_cd (i j) : ContDiff ℝ ∞ (fun x : ℝ × E ι => P.rot x.1 x.2 i j) :=
  ContDiff.sum fun k _ => (compnt contDiff_snd k).mul
    (compnt (compnt (compnt P.factors.smooth_R k) i) j)

lemma link_cd (i j) : ContDiff ℝ ∞ (fun x : ℝ × E ι => P.link x.1 x.2 i j) :=
  compnt (compnt P.factors.smooth_C i) j

lemma rot_ne {e X i j} (h : P.rot e X i j ≠ 0) :
    P.incoming i = true ∧ P.incoming j = true ∧ P.tier i = P.tier j ∧
      ∃ k, X k ≠ 0 ∧ 1 ≤ P.r k := by
  obtain ⟨k,-,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hi,hj,t,r⟩ := P.factors.rot _ _ _ _ (right_ne_zero_of_mul hk)
  exact ⟨hi,hj,t,k,left_ne_zero_of_mul hk,r⟩

lemma rot_zero (p i j) : P.rot 0 (P.base (0,p)) i j = 0 := by
  by_contra h
  obtain ⟨k,hk,r⟩ := (P.rot_ne h).2.2.2
  exact hk (by simp [base, zero_pow (by omega : P.r k ≠ 0)])

lemma base_shift (p a) : P.base (0,p) (P.bIx a) = 0 := by
  simp [base, zero_pow (Nat.ne_of_gt (P.good.shift_r a))]

lemma link_ne {e X i j} (h : P.link e X i j ≠ 0) : P.tier i = 2 ∧ P.tier j = 1 :=
  P.factors.link _ _ _ h

def ang (e : ℝ) (X : E ι) (a : Fin 2) (v : E ι) (i) :=
  e ^ 8 * ∑ j, P.A a X i j * v j
    - P.speed i * (X (P.bIx a) * v i)

def bad (e : ℝ) (X v : E ι) (i) :=
  (∑ j, P.rot e X i j * v j) + e * ∑ j, P.link e X i j * v j

lemma cd_A (a i j) : ContDiff ℝ ∞ (fun X => P.A a X i j) :=
  compnt (compnt (P.good.smooth_A a) i) j

/-- Formally divide the bad and angular terms by the indicated power. -/
def price (r t : ι → ℕ) (s : Q ι → Slot ι) (z : Pair ι) (i) :=
  let e := z.1.1
  let X := z.2
  let w := s z.1
  (∑ j, P.rot e X i j * (e ^ (r j - t i) * w.1 j))
    + (∑ j, P.link e X i j * (e ^ (1 + r j - t i) * w.1 j))
    + ∑ a, (e ^ (8 - t i) * ∑ j, P.A a X i j * (e ^ r j * w.2 a j)
            - P.speed i * (X (P.bIx a) * (e ^ (r i - t i) * w.2 a i)))

lemma cd_price (r t : ι → ℕ) {s} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (P.price r t s) := by
  have q : ContDiff ℝ ∞ (fun z : Pair ι => z.1) := contDiff_fst
  have e := q.fst
  have c := e.prodMk contDiff_snd
  have w := hs.comp q
  refine contDiff_pi.mpr fun i => ((ContDiff.sum fun j _ =>
    ((P.rot_cd i j).comp c).mul ((e.pow _).mul (compnt w.fst j))).add
    (ContDiff.sum fun j _ => ((P.link_cd i j).comp c).mul ((e.pow _).mul (compnt w.fst j)))).add
      (ContDiff.sum fun a _ => ?_)
  have d := compnt w.snd a
  exact ((e.pow _).mul (ContDiff.sum fun j _ =>
    ((P.cd_A a i j).comp contDiff_snd).mul ((e.pow _).mul (compnt d j)))).sub
      (contDiff_const.mul ((compnt contDiff_snd _).mul ((e.pow _).mul (compnt d i))))

lemma price_eq (r t : ι → ℕ) (s : Q ι → Slot ι) (q : Q ι) (X i)
    (ht : t i ≤ 2) (hr : ∀ j, P.tier j ≤ r j)
    (hin : P.incoming i = true → ∀ j, P.incoming j = true → P.tier i = P.tier j → t i ≤ r j) :
    q.1 ^ t i * P.price r t s (q,X) i =
      P.bad q.1 X (fun j => q.1 ^ r j * (s q).1 j) i
      + ∑ a, P.ang q.1 X a (fun j => q.1 ^ r j * (s q).2 a j) i := by
  dsimp only [price,bad]
  rw [mul_add,mul_add]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne (P.rot q.1 X i j) 0 with h | h
      · simp only [h, zero_mul, mul_zero]
      obtain ⟨hi,hj,e,-⟩ := P.rot_ne h
      rw [mul_left_comm, ← mul_assoc (q.1 ^ _), ← pow_add,
        Nat.add_sub_of_le (hin hi j hj e)]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne (P.link q.1 X i j) 0 with h | h
      · simp only [h, zero_mul, mul_zero]
      have b : t i ≤ 1 + r j := by have := (P.link_ne h).2; have := hr j; omega
      rw [mul_left_comm, ← mul_assoc (q.1 ^ _), ← pow_add,
        Nat.add_sub_of_le b, pow_add, pow_one]
      rarith
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), ang]
  congr 1
  by_cases h : P.incoming i
  · rw [mul_left_comm, mul_left_comm (q.1 ^ _), ← mul_assoc (q.1 ^ _), ← pow_add,
      Nat.add_sub_of_le (hin h i h rfl)]
  · simp [speed,h]

def ok (z : Pair ι) :=
  P.price P.r P.power (fun q => q.2.2.1) z + P.factors.F (z.1.1,z.2)

def phase := P.price P.tier P.aux (fun q => q.2.2.2)

lemma cd_ok : ContDiff ℝ ∞ P.ok :=
  (P.cd_price _ _ contDiff_snd.snd.fst).add
    (P.factors.smooth_F.comp (contDiff_fst.fst.prodMk contDiff_snd))

lemma cd_phase : ContDiff ℝ ∞ P.phase :=
  P.cd_price _ _ contDiff_snd.snd.snd

lemma ok_eq (q : Q ι) (X i) :
    q.1 ^ P.power i * P.ok (q,X) i =
      P.bad q.1 X (P.base q) i + q.1 ^ P.power i * P.factors.F (q.1,X) i
      + ∑ a, P.ang q.1 X a (P.dx q a) i := by
  rw [ok, Pi.add_apply, mul_add, P.price_eq _ _ _ _ _ _
      (P.power_bounds i).2 P.good.tier_r
      (fun _ _ hj _ => (P.power_bounds i).2.trans (P.good.incoming_r _ hj))]
  exact add_right_comm ..

lemma phase_eq (q : Q ι) (X i) :
    q.1 ^ P.aux i * P.phase (q,X) i =
      P.bad q.1 X (P.dir q) i + ∑ a, P.ang q.1 X a (P.dd q a) i :=
  P.price_eq _ _ _ _ _ _ ((P.aux_le i).trans (P.power_bounds i).2) (fun _ => le_rfl)
    (fun hi _ _ e => by rw [aux,ite_eq_left hi,e])

lemma src_ok (q : Q ι) (X i) :
    (∑ a, P.ang q.1 X a (P.dx q a) i) + P.src q.1 X i =
      -P.damp i * X i + P.bad q.1 X (X - P.base q) i
        + q.1 ^ P.power i * P.ok (q,X) i := by
  have src : P.src q.1 X i = -P.damp i * X i + P.bad q.1 X X i
      + q.1 ^ P.power i * P.factors.F (q.1,X) i := by
    rw [P.factors.eq, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [add_assoc (-P.damp i * _)]
    rfl
  rw [P.ok_eq, src]
  simp only [bad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rarith

lemma bad_smul (e X) (r : ℝ) (v i) :
    P.bad e X (r • v) i = r * P.bad e X v i := by
  rw [bad, bad, mul_add, mul_left_comm r e, Finset.mul_sum _ _ r, Finset.mul_sum _ _ r]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r]

lemma bad_add (e X v w i) :
    P.bad e X (v+w) i = P.bad e X v i + P.bad e X w i := by
  simp only [bad, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rarith

/-! ## Taylor remainders -/

lemma sec {f : Pair ι → E ι} (hf : ContDiff ℝ ∞ f) :
    ∃ J : Pair ι → E ι →L[ℝ] E ι, ContDiff ℝ ∞ J ∧
      ∀ q X, f (q,X) = f (q,P.base q) + J (q,X) (X - P.base q) := by
  obtain ⟨S,c,h,-⟩ := smooth_secant hf
  let i := ContinuousLinearMap.inr ℝ (Q ι) (E ι)
  refine ⟨fun z => (S (z,z.1,P.base z.1)).comp i, ?_, ?_⟩
  · exact (c.comp (contDiff_id.prodMk
      (contDiff_fst.prodMk (P.cd_base.comp contDiff_fst)))).clm_comp contDiff_const
  · intro q X
    rw [add_comm, ← sub_eq_iff_eq_add, h, Prod.mk_sub_mk, sub_self]
    rfl

def J := (P.sec P.cd_ok).choose

lemma cdJ : ContDiff ℝ ∞ P.J := (P.sec P.cd_ok).choose_spec.1

def timbre (z : Pair ι) (i) :=
  P.phase z i + z.1.1 ^ (P.power i - P.aux i) * P.J z (P.dir z.1) i

lemma cd_timbre : ContDiff ℝ ∞ P.timbre :=
  contDiff_pi.mpr fun i => (compnt P.cd_phase i).add
    ((contDiff_fst.fst.pow _).mul (compnt (P.cdJ.clm_apply (P.cd_dir.comp contDiff_fst)) i))

def pr (i : ι) : E ι →L[ℝ] ℝ := ContinuousLinearMap.proj i

def diag (f : E ι) : E ι →L[ℝ] E ι :=
  ContinuousLinearMap.pi fun i => f i • pr i

def angle (e : ℝ) (X : E ι) (a : Fin 2) : E ι →L[ℝ] E ι :=
  ContinuousLinearMap.pi fun i =>
    e ^ 8 • (∑ j, P.A a X i j • pr j) - P.speed i • (X (P.bIx a) • pr i)

lemma angle_apply (e X a v i) : P.angle e X a v i = P.ang e X a v i := by
  simp [angle, ang, pr]

lemma ang_add (e X a v) (r : ℝ) (u i) :
    P.ang e X a (v + r • u) i = P.ang e X a v i + r * P.ang e X a u i := by
  rw [← P.angle_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      P.angle_apply, P.angle_apply]

def act (e : ℝ) (X : E ι) (d : Fin 2 → E ι) (i) :=
  (∑ a, P.ang e X a (d a) i) + P.src e X i + P.damp i * X i

/-- Decomposition after adding ordered perturbations, keeping
only reference and linear angular data in the angular derivative
slot. First-order term evaluated with “timbre” coefficients. -/
lemma master (q : Q ι) (l w : ℝ) (u : E ι) (i)
    {X} (h : X - P.base q = l • P.dir q + w • u) :
    P.act q.1 X (fun a => P.dx q a + l • P.dd q a) i =
      P.act q.1 (P.base q) (P.dx q) i
        + l * q.1 ^ P.aux i * P.timbre (q,X) i
        + w * (P.bad q.1 X u i + q.1 ^ P.power i * P.J (q,X) u i) := by
  have J : P.ok (q,X) = P.ok (q,P.base q) + P.J (q,X) (X - P.base q) :=
    (P.sec P.cd_ok).choose_spec.2 q X
  have b : P.bad q.1 (P.base q) 0 i = 0 := by simp [bad]
  simp only [act, P.ang_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_right_comm _ (l * _) (P.src ..), P.src_ok, P.src_ok, sub_self, b,
      J, h, P.bad_add, P.bad_smul, P.bad_smul, map_add, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, timbre]
  rw [mul_assoc l (q.1 ^ _), mul_add (q.1 ^ P.aux i), P.phase_eq,
      ← mul_assoc (q.1 ^ P.aux i), ← pow_add, Nat.add_sub_of_le (P.aux_le i)]
  rarith

/-- Read off from master: actual first variation uses timbre at
the base value. -/
lemma linear (q : Q ι) (l : ℝ) (i) :
    HasDerivAt (fun s : ℝ =>
      P.act q.1 (P.base q + (s*l) • P.dir q)
        (fun a => P.dx q a + (s*l) • P.dd q a) i)
      (l * q.1 ^ P.aux i * P.timbre (q,P.base q) i) 0 := by
  let x (s : ℝ) := P.base q + (s*l) • P.dir q
  have c : ContDiff ℝ ∞ (fun s => P.timbre (q,x s) i) :=
    (compnt P.cd_timbre i).comp (contDiff_const.prodMk
      (contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)))
  have h s : x s - P.base q = (s*l) • P.dir q + (0:ℝ) • 0 := by simp [x]
  simp_rw [← show ∀ s, x s = P.base q + (s*l) • P.dir q from fun s => rfl,
    fun s => P.master q _ _ _ i (h s), zero_mul, add_zero]
  exact (((((hasDerivAt_id' _).mul_const l).mul_const _).mul
    (c.differentiable (by simp) 0).hasDerivAt).const_add _).congr_deriv (by simp [x])

/-! ## The normalized system -/

/- Think of z as ((e,(root,referenceSlot,directionSlot)),(u,σ)).
The small σ is to access perturbation theory around zero (in which
the direction makes no contribution), without losing smoothness. -/

def amp (z : Z ι) := z.1.2.1 ^ 13 * z.2.2

def shift (z : Z ι) := z.2.2 • P.dir z.1 + z.1.2.1 ^ 11 • z.2.1

def field (z : Z ι) := P.base z.1 + z.1.2.1 ^ 13 • P.shift z

def pair (z : Z ι) := (z.1, P.field z)

lemma field_eq (z : Z ι) :
    P.field z - P.base z.1 = amp z • P.dir z.1 + z.1.2.1 ^ 24 • z.2.1 := by
  rw [field, add_sub_cancel_left, shift, smul_add, smul_smul, smul_smul, ← pow_add]; rfl

lemma field_zero (q) : P.field (q,0) = P.base q := by simp [field,shift]

lemma cd_shift : ContDiff ℝ ∞ P.shift :=
  (contDiff_snd.snd.smul (P.cd_dir.comp contDiff_fst)).add
    ((contDiff_fst.snd.fst.pow _).smul contDiff_snd.fst)

lemma cd_field : ContDiff ℝ ∞ P.field :=
  (P.cd_base.comp contDiff_fst).add ((contDiff_fst.snd.fst.pow _).smul P.cd_shift)

lemma cd_pair : ContDiff ℝ ∞ P.pair := contDiff_fst.prodMk P.cd_field

def hot (z : Z ι) := (P.sec P.cd_timbre).choose (P.pair z) (P.shift z)

lemma cd_hot : ContDiff ℝ ∞ P.hot :=
  ((P.sec P.cd_timbre).choose_spec.1.comp P.cd_pair).clm_apply P.cd_shift

lemma hot_zero (q) : P.hot (q,0) = 0 := by simp [hot,shift]

def nonlin (z : Z ι) (i) :=
  P.bad z.1.1 (P.field z) z.2.1 i +
    z.1.1 ^ P.power i * P.J (P.pair z) z.2.1 i +
    z.1.1 ^ P.aux i * (z.1.2.1 ^ 2 * z.2.2 * P.hot z i)

def source (z : Z ι) (i) := -P.normD i * z.2.1 i + P.nonlin z i

/-- Decomposition after substituting w and amp in master. Now
timbre is at the base; the difference term contributes via “hot”. -/
lemma full (z : Z ι) (i) :
    P.act z.1.1 (P.field z) (fun a => P.dx z.1 a + amp z • P.dd z.1 a) i =
      P.act z.1.1 (P.base z.1) (P.dx z.1) i +
        amp z * z.1.1 ^ P.aux i * P.timbre (z.1,P.base z.1) i +
        z.1.2.1 ^ 24 * P.nonlin z i := by
  have t : P.timbre (z.1,P.field z) = P.timbre (z.1,P.base z.1) + z.1.2.1 ^ 13 • P.hot z := by
    rw [(P.sec P.cd_timbre).choose_spec.2, field, add_sub_cancel_left, map_smul]
    rfl
  rw [P.master _ _ _ _ i (P.field_eq z), t, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      amp, nonlin, pair]
  rarith

lemma cd_source : ContDiff ℝ ∞ P.source := by
  have e : ContDiff ℝ ∞ (fun z : Z ι => z.1.1) := contDiff_fst.fst
  have v (i) : ContDiff ℝ ∞ (fun z : Z ι => z.2.1 i) := compnt contDiff_snd.fst i
  have c := e.prodMk P.cd_field
  exact contDiff_pi.mpr fun i =>
    (contDiff_const.mul (v i)).add
      ((((ContDiff.sum fun j _ => ((P.rot_cd i j).comp c).mul (v j)).add
        (e.mul (ContDiff.sum fun j _ => ((P.link_cd i j).comp c).mul (v j)))).add
          ((e.pow _).mul (compnt ((P.cdJ.comp P.cd_pair).clm_apply contDiff_snd.fst) i))).add
        ((e.pow _).mul (((contDiff_fst.snd.fst.pow _).mul contDiff_snd.snd).mul
          (compnt P.cd_hot i))))

lemma source_zero (q) : P.source (q,0) = 0 := by
  funext i
  simp [source, nonlin, bad]

lemma source_zero_e (p v i) :
    P.source ((0,p),v) i = -P.normD i * v.1 i +
      (∑ j, P.rot 0 (P.field ((0,p),v)) i j * v.1 j) +
      (0:ℝ) ^ P.aux i * (p.1 ^ 2 * v.2 * P.hot ((0,p),v) i) := by
  simp [source, nonlin, bad, add_assoc, zero_pow (Nat.ne_of_gt (P.power_bounds i).1)]

lemma lin_source (p v i) :
    HasDerivAt (fun t : ℝ => P.source ((0,p), t • v) i) (-P.normD i * v.1 i) 0 := by
  simp_rw [P.source_zero_e, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have z : ContDiff ℝ ∞ (fun t : ℝ => ((0,p), t • v) : ℝ → Z ι) :=
    contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have c := P.cd_field.comp z
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => t * x) x 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const x
  have R j : HasDerivAt (fun t : ℝ =>
      P.rot 0 (P.field ((0,p), t • v)) i j * (t * v.1 j)) 0 0 := by
    have r := (P.rot_cd i j).comp ((contDiff_const (c := 0)).prodMk c)
    exact (((r.differentiable (by simp) 0).hasDerivAt).mul (d _)).congr_deriv (by
      simp [P.field_zero, P.rot_zero])
  have h := ((compnt (P.cd_hot.comp z) i).differentiable (by simp) 0).hasDerivAt
  exact ((((d _).const_mul _).add (HasDerivAt.fun_sum (fun j _ => R j))).add
    ((((d _).const_mul _).mul h).const_mul _)).congr_deriv (by simp [P.hot_zero])

/-! ## Stability -/

def mat (a : Fin 3) (z : ℝ × E ι) : E ι →L[ℝ] E ι :=
  Fin.cases (diag fun i => -P.speed i) (P.angle z.1 z.2) a

lemma mat0 (z v i) : P.mat 0 z v i = -P.speed i * v i := rfl

lemma mat_succ (a : Fin 2) (z v i) :
    P.mat a.succ z v i = P.ang z.1 z.2 a v i := by
  rw [mat, Fin.cases_succ, P.angle_apply]

lemma mat_cd (a) : ContDiff ℝ ∞ (P.mat a) := by
  refine Fin.cases contDiff_const (fun a => ?_) a
  refine contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun i => ?_
  simp_rw [P.mat_succ]
  exact ((contDiff_fst.pow _).mul (ContDiff.sum fun j _ =>
    ((P.cd_A a i j).comp contDiff_snd).mul contDiff_const)).sub
      (contDiff_const.mul ((compnt contDiff_snd _).mul contDiff_const))

attribute [local irreducible] mat source
lemma mat_lin (a p) :
    P.mat a (0,P.base (0,p)) = P.mat a (0,P.base (0,0)) := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  refine Fin.cases ?_ (fun a => ?_) a
  · rw [P.mat0, P.mat0]
  · simp [P.mat_succ, ang, P.base_shift]

def D := diag fun i => -P.normD i

def g := diag fun i => if P.normD i = 0 then 1 else 0

lemma g_apply (v i) : P.g v i = if P.normD i = 0 then v i else 0 := by
  change (if P.normD i = 0 then 1 else 0) * v i = _
  split <;> simp

lemma frozen {i} (h : P.normD i = 0) : ¬ P.incoming i := fun hi =>
  (P.good.damp_pos i hi).ne' h

lemma g_mat (a z v) : P.g (P.mat a z v) = 0 := by
  funext i
  rw [g_apply]
  split
  · rename_i h
    have s : P.speed i = 0 := ite_eq_right (P.frozen h)
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [P.mat0, s]
    · simp [P.mat_succ, ang, s, P.good.zero i h]
  · rfl

lemma g_source (p v) : P.g (P.source ((0,p),v)) = 0 := by
  funext i
  rw [g_apply]
  split
  · rename_i h
    have r e X j : P.rot e X i j = 0 := by
      by_contra hr
      exact P.frozen h (P.rot_ne hr).1
    simp [P.source_zero_e, h, r, aux, P.frozen h, zero_pow (Nat.ne_of_gt (P.power_bounds i).1)]
  · rfl

lemma gap (f : ι → ℝ) : ∃ c > 0, ∀ i, 0 < f i → c ≤ f i := by
  let s := Finset.univ.filter fun i => 0 < f i
  have m (i) : i ∈ s ↔ 0 < f i := by simp [s]
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,u⟩ := s.exists_min_image f h
    exact ⟨_,(m i).mp hi,fun j hj => u j ((m j).mpr hj)⟩
  · exact ⟨1,one_pos,fun i hi => (h ⟨_,(m i).mpr hi⟩).elim⟩

def bw (i) := (gap P.weight).choose⁻¹ * P.weight i

lemma bw_ge (i) : 1 ≤ P.bw i := by
  rw [bw, ← div_eq_inv_mul, one_le_div (gap P.weight).choose_spec.1]
  exact (gap P.weight).choose_spec.2 i (P.good.weight_pos i)

def B : E ι →L[ℝ] E ι →L[ℝ] ℝ :=
  ∑ i, (P.bw i • pr i).smulRight (pr i)

lemma B_apply (v w) : P.B v w = ∑ i, P.bw i * v i * w i := by
  simp [B, pr]

lemma coercive (v) : ‖v‖^2 ≤ P.B v v := by
  obtain ⟨i,-,hi⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) ⟨P.FIx,Finset.mem_univ _⟩
  have h := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _)
  rw [P.B_apply]
  simp_rw [mul_assoc, ← pow_two]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact (le_mul_of_one_le_left (sq_nonneg _) (P.bw_ge i)).trans
    (Finset.single_le_sum (f := fun j => P.bw j * v j ^ 2)
      (fun j _ => mul_nonneg (zero_le_one.trans (P.bw_ge j)) (sq_nonneg _)) (Finset.mem_univ i))

lemma symm (v w) : P.B v w = P.B w v := by
  rw [P.B_apply, P.B_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma damp_B : ∃ c > 0, ∀ v,
    P.B v (P.D v) ≤ c * (P.B (P.g v) (P.g v) - P.B v v) := by
  obtain ⟨c,hc,g⟩ := gap P.normD
  refine ⟨c,hc,fun v => ?_⟩
  rw [P.B_apply, P.B_apply, P.B_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [P.g_apply, show _ = -P.normD i * v i from (rfl : P.D v i = _)]
  have h : 0 ≤ P.normD i := le_trans (by positivity) (P.good.damp_le i)
  split
  · rename_i hz; rw [hz]; rarith
  · rename_i hz
    rarith [g i (h.lt_of_ne' hz) * (zero_le_one.trans (P.bw_ge i)) * sq_nonneg (v i)]

lemma sym (a z) : IsSym P.B (P.mat a z) := by
  intro v w
  rw [P.B_apply, P.B_apply]
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.mat0, P.mat0]
    rarith
  · simp only [mat_succ, ang, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h : P.bw j * P.A a z.2 j i = P.bw i * P.A a z.2 i j := by
        rw [bw, bw, mul_assoc, P.good.sym, ← mul_assoc]
      rarith [h * (z.1 ^ 8 * v i * w j)]
    · exact Finset.sum_congr rfl fun i _ => by rarith

open ContinuousLinearMap in
-- Add a slot to carry σ (its RHS is identically zero)
def extended : U ι →L[ℝ] U ι →L[ℝ] ℝ :=
  let L : U ι →L[ℝ] E ι := fst ℝ _ _
  let s : U ι →L[ℝ] ℝ := snd ℝ _ _
  let b : U ι →L[ℝ] U ι →L[ℝ] ℝ := P.B.bilinearComp L L
  b + s.smulRight s

lemma coercive_extended (v) : ‖v‖^2 ≤ P.extended v v := by
  change (max ‖v.1‖ ‖v.2‖)^2 ≤ P.B v.1 v.1 + v.2 * v.2
  rcases le_total ‖v.1‖ ‖v.2‖ with h|h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    rarith [P.coercive v.1, sq_nonneg ‖v.1‖]
  · rw [max_eq_left h]
    rarith [P.coercive v.1, sq_nonneg v.2]

lemma smooth_A (a) :
    ContDiff ℝ ∞ (fun z : Z ι =>
      (P.mat a (z.1.1,P.field z)).prodMap (0 : ℝ →L[ℝ] ℝ)) :=
  contDiff_clm_apply_iff.mpr fun _ =>
    (((P.mat_cd a).comp (contDiff_fst.fst.prodMk P.cd_field)).clm_apply contDiff_const).prodMk
      contDiff_const
def system : Stable.System (Param ι) (U ι) where
  A a z := (P.mat a (z.1.1,P.field z)).prodMap 0
  F z := (P.source z,0)
  B := P.extended
  g := P.g.prodMap (ContinuousLinearMap.id ℝ _)
  D := P.D.prodMap 0
  smooth_A := P.smooth_A
  smooth_F := P.cd_source.prodMk contDiff_const
  symm v w := congrArg₂ (· + ·) (P.symm v.1 w.1) (mul_comm v.2 w.2)
  coercive := P.coercive_extended
  sym a z v w := congrArg₂ (· + ·) (P.sym a _ v.1 w.1)
    ((zero_mul w.2).trans (mul_zero v.2).symm)
  eq_zero q := Prod.ext (P.source_zero q) rfl
  g_A a z v := Prod.ext (P.g_mat a _ v.1) rfl
  g_F p v := Prod.ext (P.g_source p v) rfl
  lin_A a p := by rw [P.field_zero,P.field_zero,P.mat_lin]
  lin_F p v := (hasDerivAt_pi.mpr (P.lin_source p v)).prodMk (hasDerivAt_const _ _)
  damp := by
    obtain ⟨c,hc,h⟩ := P.damp_B
    refine ⟨c,hc,fun v => ?_⟩
    change P.B v.1 (P.D v.1) + v.2 * 0 ≤ c * (P.B (P.g v.1) (P.g v.1) + v.2 * v.2
      - (P.B v.1 v.1 + v.2 * v.2))
    rarith [h v.1]

/-! ## The two equations in logarithmic coordinates -/

def LogAt (X : V 4 → E ι) (y : V 4) : Prop :=
  ∀ i, pd 0 X y i + P.speed i * pd 1 X y i =
    (∑ a, P.ang (rho y) (X y) a (pd a.succ.succ X y) i) + P.src (rho y) (X y) i

end Cfg

def state (σ : ℝ) (p : V 4 → Param ι) (u : V 4 → E ι) (y : V 4) : Z ι :=
  ((rho y,p y),u y,σ)

namespace Cfg

attribute [local irreducible] mat source

variable (P : Cfg ι)

def EqAt (σ : ℝ) (p : V 4 → Param ι) (u : V 4 → E ι) (y : V 4) : Prop :=
  let z := state σ p u y
  ∀ i, pd 0 u y i + P.speed i * pd 1 u y i =
    (∑ a, P.ang z.1.1 (P.field z) a (pd a.succ.succ u y) i) + P.source z i

lemma of_system {p v y} (h : P.system.At p v y) (dv : DifferentiableAt ℝ v y) :
    P.EqAt (v y).2 p (fun x => (v x).1) y ∧ pd 0 (fun x => (v x).2) y = 0 := by
  let z : Z ι := ((rho y,p y),v y)
  change pd 0 v y = (∑ a, (P.mat a (z.1.1,P.field z) (pd a.succ v y).1, 0)) +
    (P.source z,0) at h
  constructor
  · intro i
    simp only [pd_fst dv]
    rw [h, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Fin.sum_univ_succ]
    simp only [mat0,mat_succ]
    rw [show (0 : Fin 3).succ = 1 from rfl]
    dsimp only [state,z]
    rarith
  · simp [pd_snd dv, h, Prod.snd_sum]

lemma stable [SymAPI] (k : ℕ) (hk : 12 ≤ k) (a : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ ε > 0, ∀ {p d δ σ}, 0 < δ → δ ≤ ε → ‖σ‖ ≤ δ →
      CBall (k+10) univ p B → CBall (k+10) univ d δ →
      ∃ u, CBall k (slab (Ioi (a-1))) u (C * δ) ∧
        slice u a = d ∧ ∀ y, a-1 < y 0 → P.EqAt σ p u y := by
  obtain ⟨C,hC,ε,he,h⟩ := P.system.solve k hk a hB
  refine ⟨C,hC,ε,he,fun {p d δ σ} hd de s hp cd => ?_⟩
  have ini := cd.prodMk (CBall.const _ _ σ)
  rw [max_eq_left s] at ini
  obtain ⟨v,cv,iv,ev⟩ := h hd de hp ini
  refine ⟨_,cv.fst,funext (fun x => congrArg Prod.fst (congrFun iv x)),fun y hy => ?_⟩
  have dv z (hz : a-1 < z 0) : DifferentiableAt ℝ v z :=
    (cv.contDiffAt _ hz).differentiableAt (by simp; omega)
  have g z hz := P.of_system (ev z hz) (dv z hz)
  have s0 : (v y).2 = σ := by
    have e t (ht : t ∈ Ioi (a-1)) : HasDerivAt (fun s => (v (tx s (sp y))).2) 0 t :=
      (hasDerivAt_tx_left (dv (tx t (sp y)) ht).snd).congr_deriv (g _ ht).2
    rw [← tx_sp y]
    exact (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun _ h => (e _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (e _ h).deriv) hy (show a-1 < a by rarith)).trans
        (congrArg Prod.snd (congrFun iv (sp y)))
  rw [← s0]
  exact (g y hy).1

/-! ## Returning to the original coordinates -/

lemma decay_eq (y : V 4) : η (fromLog y 0) = rho y := by
  rw [η, fromLog_zero, Y2s_s2Y]; rfl

lemma fromLog_diff (y) : DifferentiableAt ℝ fromLog y :=
  contDiff_fromLog.differentiable one_ne_zero y

lemma fromLog_pd (j y) :
    pd j fromLog y =
      (if j = 0 then -2 * fromLog y 0 else 1) • Pi.single j 1 := by
  funext i
  rw [← pd_apply (fromLog_diff y), Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have d := ((L.hasFDerivAt (x := y)).const_mul (-2)).exp.pd (i := j)
    change pd j (fun x => fromLog x 0) y = fromLog y 0 * (-2 * (Pi.single j 1 : V 4) 0) at d
    rw [d, Pi.single_apply]
    by_cases h : j = 0
    · rw [ite_eq_left h, ite_eq_left h.symm]; rarith
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; rarith
  · change pd j (fun x => x i.succ) y = _
    rw [pd_proj]
    by_cases h : j = 0
    · rw [h, ite_eq_right i.succ_ne_zero, mul_zero]
    · rw [ite_eq_right h, one_mul]

lemma log_pd {y} {X : V 4 → E ι} (h : DifferentiableAt ℝ X (fromLog y)) (j) :
    pd j (X ∘ fromLog) y =
      (if j = 0 then -2 * fromLog y 0 else 1) • pd j X (fromLog y) := by
  rw [pd_comp h (fromLog_diff y), fromLog_pd, map_smul]; rfl

lemma log_iff {y X} (h : DifferentiableAt ℝ X (fromLog y)) :
    P.LogAt (X ∘ fromLog) y ↔ P.At X (fromLog y) := by
  refine forall_congr' fun i => ?_
  simp only [Function.comp_apply, log_pd h, one_ne_zero, Fin.succ_ne_zero,
    ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul,
    ang, Finset.sum_sub_distrib, ← Finset.mul_sum, decay_eq, speed]
  split <;> constructor <;> intro e <;> rarith [e]

def lhs (X : V 4 → E ι) (y : V 4) (i) :=
  pd 0 X y i + P.speed i * pd 1 X y i + P.damp i * X y i

def angs (X : V 4 → E ι) (y : V 4) (a : Fin 2) := pd a.succ.succ X y

def Tangent (X L : V 4 → E ι) (y : V 4) : Prop :=
  ∀ i, HasDerivAt (fun s : ℝ =>
    P.act (rho y) (X y + s • L y)
      (fun a => angs X y a + s • angs L y a) i)
    (P.lhs L y i) 0

lemma tangent {X L : V 4 → E ι} {y}
    (hx : DifferentiableAt ℝ X (fromLog y)) (hl : DifferentiableAt ℝ L (fromLog y))
    (h : P.Lin X L (fromLog y)) :
    P.Tangent (X ∘ fromLog) (L ∘ fromLog) y := by
  let z := fromLog y
  let a := X ∘ fromLog
  let b := L ∘ fromLog
  intro i
  let r (s : ℝ) := P.residual (z 0) (X z + s • L z)
    (fun j => pd j X z + s • pd j L z) i
  have dr : HasDerivAt r 0 0 := hasDerivAt_pi.mp h i
  have e (s : ℝ) :
      P.act (rho y) (a y + s • b y) (fun j => angs a y j + s • angs b y j) i =
      P.lhs a y i + s * P.lhs b y i - r s := by
    simp only [act, ang, Finset.sum_sub_distrib, ← Finset.mul_sum, lhs, angs,
      a,b,Function.comp_apply, log_pd hx, log_pd hl, Fin.succ_ne_zero, one_ne_zero,
      ↓reduceIte, one_smul, r,z, Profile.residual, decay_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, speed]
    split <;> rarith
  change HasDerivAt (fun s : ℝ =>
    P.act (rho y) (a y + s • b y) (fun j => angs a y j + s • angs b y j) i)
    (P.lhs b y i) 0
  simp_rw [e]
  exact (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _ |>.sub dr).congr_deriv (by simp)

def ex (d : ℝ) (y : V 4) := Real.exp (rate P.d * y 1 / d)

lemma ex_deriv (d y v) :
    fderiv ℝ (P.ex d) y v = P.ex d y * (rate P.d * v 1 / d) := by
  let L : V 4 →L[ℝ] ℝ := (rate P.d / d) • ContinuousLinearMap.proj 1
  have l x : rate P.d * x 1 / d = L x := by
    change _ = rate P.d / d * x 1
    rarith
  unfold ex
  simp_rw [l]
  exact DFunLike.congr_fun L.hasFDerivAt.exp.fderiv v

def w (y : V 4) := wt P.d (y 1)

lemma w_pos (y) : 0 < P.w y := wt_pos ..

lemma cdw {m} : ContDiff ℝ m P.w :=
  (contDiff_wt _).comp (contDiff_apply ..)

lemma dw (y) : DifferentiableAt ℝ P.w y := P.cdw.differentiable one_ne_zero _

lemma w_add (y z) : P.w (y+z) = P.w y * P.w z := by
  rw [w, wt, Pi.add_apply, mul_add, add_div, Real.exp_add]; rfl
lemma w_deriv (y v) : fderiv ℝ P.w y v = P.w y * (rate P.d * v 1 / 2) := by
  exact P.ex_deriv _ _ _

lemma pd_w (i y) : pd i P.w y = if i = 1 then P.w y * (rate P.d / 2) else 0 := by
  rw [pd, w_deriv, Pi.single_apply]
  by_cases hi : i = 1
  · rw [ite_eq_left hi.symm, ite_eq_left hi, mul_one]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]; rarith

def tau (t : ℝ) := Real.exp (rate P.d * t / 48)
def root (y : V 4) := P.tau (y 1)

lemma root_pos (y) : 0 < P.root y := Real.exp_pos _

lemma cdroot {m} : ContDiff ℝ m P.root :=
  ((contDiff_const.mul (contDiff_apply ..)).div_const _).exp

lemma droot (y) : DifferentiableAt ℝ P.root y := P.cdroot.differentiable one_ne_zero _

lemma root_add (y z) : P.root (y+z) = P.root y * P.root z := by
  rw [root,tau,Pi.add_apply, mul_add, add_div, Real.exp_add]; rfl

lemma root_deriv (y v) : fderiv ℝ P.root y v = P.root y * (rate P.d * v 1 / 48) :=
  P.ex_deriv ..

lemma root_pow (y) : P.root y ^ 24 = P.w y := by
  rw [root,tau, ← Real.exp_nat_mul, w, wt]
  congr 1
  push_cast
  rarith

def scale (σ : ℝ) (y : V 4) := P.root y ^ 13 * σ

structure Match (X L : V 4 → E ι) (σ : ℝ) (p : Param ι) (y : V 4) : Prop where
  rt : p.1 = P.root y
  val : P.base (rho y,p) = X y
  dx : P.dx (rho y,p) = angs X y
  step : P.scale σ y • P.dir (rho y,p) = L y
  dd : ∀ a, P.scale σ y • P.dd (rho y,p) a = angs L y a

def addBack (X u : V 4 → E ι) (y : V 4) := X y + P.w y • u y

lemma full_act {X L : V 4 → E ι} {σ} {p : V 4 → Param ι} {y}
    (h : P.Match X L σ (p y) y)
    (hx : P.LogAt X y) (hl : P.Tangent X L y)
    (u : V 4 → E ι) :
    let z := state σ p u y
    P.field z = P.addBack (X+L) u y ∧
    ∀ i, P.act (rho y) (P.field z) (fun a => angs X y a + angs L y a) i =
      P.lhs X y i + P.lhs L y i + P.w y * P.nonlin z i := by
  have w : (p y).1 ^ 24 = P.w y := by rw [h.rt,P.root_pow]
  have a : amp (state σ p u y) = P.scale σ y := by simp only [amp,state,h.rt,scale]
  constructor
  · have e := P.field_eq (state σ p u y)
    rw [a] at e
    simp only [state,h.val,h.step,w] at e
    rw [addBack, Pi.add_apply, add_assoc]
    exact sub_eq_iff_eq_add'.mp e
  intro i
  have d := P.linear (rho y,p y) (P.scale σ y) i
  simp_rw [← smul_smul, h.step, h.dd] at d
  have e : P.lhs L y i = _ := (hl i).unique (by simpa only [h.val,h.dx] using d)
  have f := P.full (state σ p u y) i
  rw [a] at f
  simp only [state,h.dd,h.dx,w,h.val] at f
  have x : P.lhs X y i = P.act (rho y) (X y) (angs X y) i :=
    congrArg (· + _) (hx i)
  rw [x,e]
  exact f

lemma log_addBack {X L u : V 4 → E ι} {σ p y}
    (hX : DifferentiableAt ℝ X y) (hL : DifferentiableAt ℝ L y)
    (hu : DifferentiableAt ℝ u y)
    (h : P.Match X L σ (p y) y)
    (hx : P.LogAt X y) (hl : P.Tangent X L y)
    (eu : P.EqAt σ p u y) : P.LogAt (P.addBack (X+L) u) y := by
  obtain ⟨dz,f⟩ := P.full_act h hx hl u
  intro i
  have D j : pd j (P.addBack (X+L) u) y =
      pd j X y + pd j L y + (pd j P.w y • u y + P.w y • pd j u y) := by
    unfold addBack
    rw [pd_fun_add (hX.add hL) ((P.dw y).fun_smul hu), pd_fun_smul (P.dw y) hu, pd_add hX hL]
  have A (a : Fin 2) : pd a.succ.succ (P.addBack (X+L) u) y =
      pd a.succ.succ X y + pd a.succ.succ L y + P.w y • pd a.succ.succ u y := by
    have n : ∀ b : Fin 2, b.succ.succ ≠ 1 := by decide
    rw [D, P.pd_w, ite_eq_right (n a), zero_smul, zero_add]
  rw [← dz, D, D, P.pd_w, ite_eq_right (by decide), zero_smul, zero_add, P.pd_w, ite_eq_left rfl]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, P.ang_add,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have d : P.normD i = P.damp i + P.speed i * (rate P.d / 2) := by
    unfold normD Profile.normalized speed
    split <;> rarith
  have g : P.field (state σ p u y) i = X y i + L y i + P.w y * u y i := congrFun dz i
  have s := eu i
  simp only [source,state,d] at s
  have r := f i
  simp only [act,angs,lhs,g] at r
  dsimp only [state] at r ⊢
  rarith [r, s * P.w y]

def rebuild (X u : V 4 → E ι) := P.addBack (X ∘ fromLog) u ∘ toLog

lemma rebuild_fromLog (X u) :
    P.rebuild X u ∘ fromLog = P.addBack (X ∘ fromLog) u := by
  funext y
  simp only [rebuild, Function.comp_apply, toLog_fromLog]

lemma rebuild_cd {m y X u} (hx : ContDiffAt ℝ m X (fromLog y))
    (hu : ContDiffAt ℝ m u y) : ContDiffAt ℝ m (P.rebuild X u) (fromLog y) := by
  refine ContDiffAt.comp _ ?_ (contDiffAt_toLog (fromLog_pos y))
  rw [toLog_fromLog]
  exact (hx.comp _ contDiff_fromLog.contDiffAt).add (P.cdw.contDiffAt.smul hu)

lemma transfer {X L u : V 4 → E ι} {σ p y}
    (hX : ContDiffAt ℝ 1 X (fromLog y))
    (hL : ContDiffAt ℝ 1 L (fromLog y))
    (hu : ContDiffAt ℝ 1 u y)
    (h : P.Match (X ∘ fromLog) (L ∘ fromLog) σ (p y) y)
    (hx : P.At X (fromLog y)) (hl : P.Lin X L (fromLog y))
    (eu : P.EqAt σ p u y) :
    P.At (P.rebuild (X+L) u) (fromLog y) := by
  have x := hX.differentiableAt one_ne_zero
  have l := hL.differentiableAt one_ne_zero
  rw [← P.log_iff ((P.rebuild_cd (X := X+L) (hX.add hL) hu).differentiableAt one_ne_zero),
      P.rebuild_fromLog]
  exact P.log_addBack (x.comp _ (fromLog_diff y)) (l.comp _ (fromLog_diff y))
    (hu.differentiableAt one_ne_zero) h ((P.log_iff x).mpr hx) (P.tangent x l hl) eu

end Cfg

/-! ## Pointwise bounds for sharpening -/

section

variable {α F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : α → V 4} {n : ℕ} {r s : α → ℝ}

lemma jet_bound {f : α → V 4 → F} {C : ℝ}
    (c : ∀ a, ContDiffAt ℝ n (f a) (x a))
    (h : ∀ a, jnorm n (f a) (x a) ≤ C * r a) : Simple x n f r :=
  simple_iff.mpr ⟨c,.of_bound ‖C‖ (.of_forall fun a => by
    rw [Real.norm_of_nonneg (jnorm_nonneg ..), ← norm_mul]
    exact (h a).trans (Real.le_norm_self _))⟩

lemma jet_zero : Simple x n (fun _ _ => (0 : F)) r :=
  Jet.const (show n ≤ 2*n by omega) (isBigO_zero ..)

lemma jsum {f : ι → α → V 4 → F} (h : ∀ i, Simple x n (f i) r) :
    Simple x n (fun a y => ∑ i, f i a y) r := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (jet_zero (F := F))
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

lemma jmul {f g : α → V 4 → ℝ} (hf : Simple x n f r) (hg : Simple x n g s) :
    Simple x n (fun a y => f a y * g a y) (r*s) :=
  (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ)).app hg

lemma jet_le {f : α → V 4 → F}
    (c : ∀ a, ContDiffAt ℝ n (f a) (x a))
    (h : ∀ a, jnorm n (f a) (x a) ≤ r a) : Simple x n f r :=
  jet_bound c (C := 1) (fun a => (h a).trans (one_mul _).symm.le)

end

namespace Cfg

variable (P : Cfg ι)

def vec (i : ι) (z : Z ι) : V 4 :=
  tx 1 (tx (P.speed i) (fun a => P.speed i * P.field z (P.bIx a)))

def VField (i : ι) (σ : ℝ) (p : V 4 → Param ι) (u : V 4 → E ι) (y : V 4) :=
  P.vec i (state σ p u y)

def cvec (i : ι) : V 4 := tx 1 (tx (P.speed i) 0)

lemma cd_vec (i) : ContDiff ℝ ∞ (P.vec i) :=
  contDiff_const.tx (contDiff_const.tx (contDiff_pi.mpr fun _ =>
    contDiff_const.mul (compnt P.cd_field _)))

def cost (i) (y : V 4) := rho y + P.speed i * P.root y

lemma speed_bounds (i) : 0 ≤ P.speed i ∧ P.speed i ≤ 2 := by unfold speed; split <;> norm_num

lemma rho_cost (i y) : rho y ≤ P.cost i y :=
  le_add_of_nonneg_right (mul_nonneg (P.speed_bounds i).1 (P.root_pos y).le)

lemma cost_pos (i y) : 0 < P.cost i y := (rho_pos y).trans_le (P.rho_cost i y)

def op (i : ι) (σ : ℝ) (p : V 4 → Param ι) (u : V 4 → E ι) (y : V 4) :=
  fderiv ℝ (fun x => u x i) y (P.VField i σ p u y) + P.normD i * u y i

lemma op_eq {σ p u y} (hu : DifferentiableAt ℝ u y) (h : P.EqAt σ p u y) (i) :
    let z := state σ p u y
    P.op i σ p u y =
      P.nonlin z i + rho y ^ 8 * ∑ a, ∑ j, P.A a (P.field z) i j * pd a.succ.succ u y j := by
  intro z
  rw [op, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [smul_eq_mul, pd_apply hu]
  change 1 * pd 0 u y i + (P.speed i * pd 1 u y i +
    ∑ a, P.speed i * P.field z (P.bIx a) * pd a.succ.succ u y i) + _ = _
  simp_rw [mul_assoc (P.speed i), ← Finset.mul_sum]
  have e := h i
  simp only [source, ang, Finset.sum_sub_distrib, ← Finset.mul_sum, state] at e
  dsimp only [z,state]
  rarith [e]

/-- A point of a solution with overall bounds (u already small)
and with tier 1 bounds assumed sharpened if targeting tier 2. -/
structure Test (m t : ℕ) (a B N : ℝ) where
  σ : ℝ
  p : V 4 → Param ι
  u : V 4 → E ι
  y : V 4
  δ : ℝ
  M : ℝ
  y0 : a ≤ y 0
  d0 : 0 < δ
  sig : ‖σ‖ ≤ δ
  d1 : δ ≤ 1
  covers : rho y ^ t * δ ≤ M
  cp : ContDiffAt ℝ m p y
  bp : jnorm m p y ≤ B
  cu : ContDiffAt ℝ (↑(m+1 : ℕ)) u y
  bu : jnorm (m+1) u y ≤ δ
  weight : (fun x => (p x).1) =ᶠ[𝓝 y] P.root
  eqn : ∀ᶠ z in 𝓝 y, P.EqAt σ p u z
  same : ∀ i, P.tier i = t → jnorm m (fun z => u z i) y ≤ M
  lower : t = 2 → ∀ i, P.tier i = 1 → jnorm m (fun z => u z i) y ≤ N * (rho y * δ)

namespace Test

variable {P : Cfg ι} {m t : ℕ} {a B N : ℝ}
local notation "T" => P.Test m t a B N
local notation "JetT" => Simple (y : T → V 4) m

def z (q : T) := state q.σ q.p q.u

def r (q : T) := rho q.y

def c (i) (q : T) := P.cost i q.y

lemma rpos (q : T) : 0 < q.r := rho_pos _

lemma jp : JetT p 1 :=
  jet_bound cp (C := B) (fun q => q.bp.trans (mul_one _).symm.le)

lemma cu' (q : T) : ContDiffAt ℝ m q.u q.y :=
  q.cu.of_le (Nat.cast_le.mpr m.le_succ)

lemma cui (q : T) (i) : ContDiffAt ℝ m (fun x => q.u x i) q.y :=
  contDiffAt_pi.mp q.cu' i

lemma ju : JetT u δ := jet_le cu' (fun q => (jnorm_mono m.le_succ).trans q.bu)

lemma jd (j) : JetT (fun q => pd j q.u) δ :=
  jet_le (fun q => q.cu.pd _ (by rw [Nat.cast_add_one]))
    (fun q => (jnorm_pd (by simpa only [Nat.cast_add_one] using q.cu) _).trans q.bu)

lemma jr : JetT (fun _ => rho) r :=
  jet_bound (fun _ => rho_cd.contDiffAt) (C := jnorm m rho 0)
    (fun q => by rw [rho_norm, mul_comm]; exact le_rfl)

lemma jr1 : JetT (fun _ => rho) 1 :=
  jr.mono (top_one fun q => by
    rw [Real.norm_of_nonneg q.rpos.le]; exact decay_anti q.y0)

lemma M0 (q : T) : 0 < q.M := (mul_pos (pow_pos q.rpos _) q.d0).trans_le q.covers

lemma js : JetT (fun q _ => q.σ) δ :=
  jet_le (fun _ => contDiffAt_const) fun q => by rw [jnorm_const]; exact q.sig

lemma jz : JetT z 1 :=
  (jr1.prod jp).prod ((ju.prod js).mono (top_one fun q => by
    rw [Real.norm_of_nonneg q.d0.le]; exact q.d1))

def reset (z : Z ι) : Z ι := ((0,0,z.1.2.2),z.2)

lemma field_reset (z : Z ι) :
    P.field (reset z) = P.base (reset z).1 := by simp [field,reset]

lemma jroot {i} (hi : P.incoming i = true) :
    JetT (fun q x => (q.p x).1) (c i) := by
  have w : JetT (fun _ => P.root) (c i) := by
    refine jet_bound (C := jnorm m P.root 0) (fun _ => P.cdroot.contDiffAt) fun q => ?_
    rw [jnorm_char P.cdroot P.root_add, Real.norm_of_nonneg (P.root_pos q.y).le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (jnorm_nonneg ..)
    rw [c, cost, speed, ite_eq_left hi]
    rarith [P.root_pos q.y, rho_pos q.y]
  exact w.congr (fun q => q.weight)

lemma jcost {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i) {f : Z ι → F} (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, f (reset z) = 0) (out : (¬ P.incoming i) → ∀ z, f z = 0) :
    JetT (fun q x => f (q.z x)) (c i) := by
  by_cases hi : P.incoming i
  swap
  · simp_rw [out hi]; exact jet_zero
  have cd : ContDiff ℝ ∞ (reset (ι := ι)) :=
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst.snd.snd)).prodMk contDiff_snd
  have e : JetT (fun _ => rho) (c i) :=
    jr.mono (.of_norm_le fun q => by
      rw [Real.norm_of_nonneg q.rpos.le]; exact P.rho_cost _ _)
  have d : JetT (fun q x => q.z x - reset (q.z x)) (c i) := by
    have w' := jroot (P := P) (m := m) (t := t) (a := a) (B := B) (N := N) hi
    simp only [z,state,reset,Prod.mk_sub_mk, sub_self, sub_zero]
    -- inner Prod eta
    refine (e.prod ?_).prod jet_zero
    exact (w'.prod jet_zero).congr fun q => .of_forall fun x =>
      Prod.ext (sub_zero _) (sub_self _)
  simpa only [h,sub_zero] using d.diff jz (jz.comp cd) hf

lemma jvec (i) : JetT (fun q x => P.VField i q.σ q.p q.u x - P.cvec i) (c i) := by
  refine jcost i ((P.cd_vec i).sub (contDiff_const (c := P.cvec i))) ?_ ?_
  · intro zz
    rw [vec,cvec,field_reset]
    simp only [reset, P.base_shift, mul_zero]
    exact sub_self _
  · intro hi zz
    simp only [vec,cvec,speed,ite_eq_right hi,zero_mul]
    exact sub_self _

lemma jrot (i j) :
    JetT (fun q x => P.rot (q.z x).1.1 (P.field (q.z x)) i j) (c i) := by
  let f (z : Z ι) := P.rot z.1.1 (P.field z) i j
  refine jcost i (f := f) ((P.rot_cd i j).comp (contDiff_fst.fst.prodMk P.cd_field)) ?_ ?_
  · intro zz
    simp only [f,field_reset]
    exact P.rot_zero _ i j
  · intro hi zz; exact not_ne_iff.mp fun h => hi (P.rot_ne h).1

lemma jrot_sum {i} (hi : P.tier i = t) :
    JetT (fun q x => ∑ j, P.rot (q.z x).1.1 (P.field (q.z x)) i j * q.u x j) (c i * M) := by
  refine jsum fun j => ?_
  by_cases hj : P.tier j = t
  · exact jmul (jrot i j) (jet_le (fun q => q.cui j) fun q => q.same j hj)
  have h e X : P.rot e X i j = 0 :=
    not_ne_iff.mp fun h => hj ((P.rot_ne h).2.2.1.symm.trans hi)
  simp_rw [h,zero_mul]; exact jet_zero

lemma jlink_sum {i} (hi : P.tier i = t) :
    JetT (fun q x => rho x * ∑ j, P.link (q.z x).1.1 (P.field (q.z x)) i j * q.u x j)
      (r ^ 2 * δ) := by
  rw [pow_two, mul_assoc]
  refine jmul jr (jsum fun j => ?_)
  by_cases h : t = 2 ∧ P.tier j = 1
  · have ju' : JetT (fun q x => q.u x j) (r * δ) :=
      jet_bound (fun q => q.cui j) (C := N) (fun q => q.lower h.1 j h.2)
    rw [← one_mul (r * δ)]
    exact jmul (jz.comp ((P.link_cd i j).comp (contDiff_fst.fst.prodMk P.cd_field))) ju'
  have hz e X : P.link e X i j = 0 := by
    by_contra hh
    exact h (hi ▸ P.link_ne hh)
  simp_rw [hz,zero_mul]; exact jet_zero

lemma j2 : JetT (fun _ x => rho x ^ 2) (r ^ 2) := by
  simp_rw [pow_two]
  exact jmul jr jr

lemma jgood (i) : JetT
    (fun q x => rho x ^ 2 * P.J (P.pair (q.z x)) (q.u x) i) (r ^ 2 * δ) := by
  refine jmul j2 ?_
  rw [← one_mul (δ : T → ℝ)]
  exact ((jz.comp (P.cdJ.comp P.cd_pair)).app ju).clm (pr i)

lemma jangle (i) : JetT
    (fun q x => rho x ^ 8 * ∑ a, ∑ j, P.A a (P.field (q.z x)) i j * pd a.succ.succ q.u x j)
    (r ^ 2 * δ) := by
  refine jmul ?_ (jsum fun a => jsum fun j => ?_)
  · simp_rw [show 8 = 2 + 6 from rfl, pow_add]
    rw [← mul_one ((r : T → ℝ) ^ 2)]
    exact jmul j2 (jr1.comp (contDiff_id.pow 6))
  · rw [← one_mul (δ : T → ℝ)]
    exact jmul (jz.comp ((P.cd_A a i j).comp P.cd_field)) ((jd _).clm (pr j))

def rM (i) (q : T) := q.c i * q.M + q.r ^ 2 * q.δ

lemma parts (i) (q : T) : 0 < q.c i * q.M ∧ 0 < q.r ^ 2 * q.δ :=
  ⟨mul_pos (P.cost_pos i _) q.M0, mul_pos (pow_pos q.rpos _) q.d0⟩

lemma rM_pos (i) (q : T) : 0 < q.rM i := add_pos (parts i q).1 (parts i q).2

lemma jhot (i) {v : T → ℝ} (h : JetT (fun q x => (q.p x).1) v) :
    JetT (fun q x => (q.p x).1 ^ 2 * q.σ * P.hot (q.z x) i) (v * δ) := by
  have h2 : JetT (fun q x => (q.p x).1 ^ 2) v := by
    simp_rw [pow_two]
    rw [← mul_one v]
    exact jmul h (jp.comp contDiff_fst)
  rw [← mul_one (v * δ)]
  exact jmul (jmul h2 js) (jz.comp (compnt P.cd_hot i))

lemma jop (t0 : t ≠ 0) {i} (hi : P.tier i = t) :
    JetT (fun q => P.op i q.σ q.p q.u) (rM i) := by
  have s : (c i * M) =O[⊤] (rM i : T → ℝ) := .of_norm_le fun q => by
    rw [Pi.mul_apply]
    rw [Real.norm_of_nonneg (parts i q).1.le]; exact le_add_of_nonneg_right (parts i q).2.le
  have v : (r ^ 2 * δ) =O[⊤] (rM i : T → ℝ) := .of_norm_le fun q => by
    rw [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (parts i q).2.le]; exact le_add_of_nonneg_left (parts i q).1.le
  have h : JetT (fun q x =>
      rho x ^ P.aux i * ((q.p x).1 ^ 2 * q.σ * P.hot (q.z x) i)) (rM i) := by
    by_cases e : P.aux i = 2
    · rw [e]
      refine (jmul j2 ?_).mono v
      rw [← one_mul (δ : T → ℝ)]
      exact jhot i (jp.comp contDiff_fst)
    obtain ⟨d,b,l⟩ : P.incoming i = true ∧ P.aux i = 1 ∧ t = 1 := by
      simp only [aux,power,hi,t0,↓reduceIte] at e ⊢
      have := P.good.tier_le i
      split at e <;> rename_i k
      · rw [ite_eq_left k]; exact ⟨k,by omega,by omega⟩
      · contradiction
    simp_rw [b,pow_one]
    refine ((jmul jr (jhot i (jroot d))).mono ?_).mono s
    refine .of_norm_le fun q => ?_
    have g := P.cost_pos i q.y
    have e : q.r * q.δ ≤ q.M := by subst l; simpa only [r,pow_one] using q.covers
    simp only [Pi.mul_apply, c]
    rw [Real.norm_of_nonneg (mul_pos q.rpos (mul_pos (P.cost_pos _ _) q.d0)).le,
        mul_left_comm]
    exact mul_le_mul_of_nonneg_left e g.le
  refine ((((((jrot_sum hi).mono s).add ((jlink_sum hi).mono v)).add
    ((jgood i).mono v)).add h).add
    ((jangle i).mono v)).congr fun q => ?_
  filter_upwards [q.eqn, q.cu.eventually (by simp)] with x hx cx
  have pw : P.power i = 2 := ite_eq_right (hi.trans_ne t0)
  rw [P.op_eq (cx.differentiableAt (by simp)) hx, nonlin, pw]; rfl

lemma cv (i) (q : T) : ContDiffAt ℝ m (P.VField i q.σ q.p q.u) q.y :=
  (jz.comp (P.cd_vec i)).cd q

end Test

lemma unify {J : Type} [Finite J] {p : J → ℝ → Prop}
    (h : ∀ j, ∃ C > 0, ∀ D, C ≤ D → p j D) :
    ∃ D > 0, ∀ j, p j D := by
  choose c _ b using h
  obtain ⟨d,hd⟩ := (finite_range c).bddAbove
  exact ⟨max 1 d,lt_max_of_lt_left one_pos,fun j => b j _ ((hd (mem_range_self j)).trans
    (le_max_right ..))⟩

/-- Regional pointwise bounds on transport velocity and source.
Only same-tier costs and (for tier 2) tier 1 costs are charged
besides the overall bound δ. Proof by working with big-O jets
on the family of all test points at once. -/
lemma estimates (m t) (a B N) (t0 : t ≠ 0) :
    ∃ C > 0, ∀ i, P.tier i = t → ∀ q : P.Test m t a B N,
      jnorm m (fun x => P.VField i q.σ q.p q.u x - P.cvec i) q.y ≤ C * P.cost i q.y ∧
      jnorm m (P.op i q.σ q.p q.u) q.y ≤ C * (P.cost i q.y * q.M + rho q.y ^ 2 * q.δ) := by
  refine unify fun i => ?_
  by_cases hi : P.tier i = t
  swap
  · exact ⟨1,one_pos,fun _ _ h => (hi h).elim⟩
  obtain ⟨C,c,b⟩ := extract (simple_iff.mp (Test.jvec i)).2
    (fun q : P.Test m t a B N => (P.cost_pos i _).le)
  obtain ⟨D,_,d⟩ := extract (simple_iff.mp (Test.jop t0 hi)).2
    (fun q : P.Test m t a B N => (q.rM_pos i).le)
  refine ⟨max C D, lt_max_of_lt_left c, fun E h _ q => ⟨?_,?_⟩⟩
  · exact le_trans ((Real.le_norm_self _).trans (b q))
      (mul_le_mul_of_nonneg_right (max_le_iff.mp h).1 (P.cost_pos i q.y).le)
  · exact le_trans ((Real.le_norm_self _).trans (d q))
      (mul_le_mul_of_nonneg_right (max_le_iff.mp h).2 (q.rM_pos i).le)

/-! ## The sharpening argument -/

def cone (a L : ℝ) (z : V 4) : Set (V 4) :=
  {y | a ≤ y 0 ∧ y 1 ≤ z 1 ∧ ‖y - z‖ ≤ L * (z 0 - y 0)}

lemma cone_self {z : V 4} {a L} (h : a ≤ z 0) : z ∈ cone a L z :=
  ⟨h, le_rfl, by simp⟩

lemma cone_compact {a L : ℝ} (h : 0 ≤ L) (z) : IsCompact (cone a L z) := by
  refine (isCompact_closedBall z (L * (z 0 - a))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const (continuous_apply _)).inter
      ((isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le (continuous_id.sub continuous_const).norm
        (continuous_const.mul (continuous_const.sub (continuous_apply _)))))
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 _) h)

lemma enter {z y v : V 4} {a L} (h : y ∈ cone a L z) (ha : a < y 0)
    (v0 : v 0 = 1) (v1 : 0 ≤ v 1) (n : ‖v‖ ≤ L) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, y - t • v ∈ cone a L z := by
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with t ht
  simp only [cone, mem_ofPred, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0, mul_one]
  refine ⟨by rarith [ht.2], by rarith [ht.1 * v1, h.2.1], ?_⟩
  rw [sub_right_comm]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  rarith [h.2.2, ht.1 * n]

def barrier (t : ℕ) (a D δ H : ℝ) (y : V 4) :=
  D * δ * Real.exp ((-(t:ℝ)/8) * y 0 + H * (decay a + P.root y - rho y))

lemma barrier_eq (t a D δ H y) :
    P.barrier t a D δ H y =
      D * δ * rho y ^ t * Real.exp (H * (decay a + P.root y - rho y)) := by
  rw [barrier, Real.exp_add, ← mul_assoc, show rho y = Real.exp (-y 0 / 8) from rfl,
      ← Real.exp_nat_mul, show (-(t:ℝ)/8) * y 0 = (t:ℝ) * (-y 0 / 8) by rarith]

lemma barrier_deriv (t a D δ H y) :
    DifferentiableAt ℝ (P.barrier t a D δ H) y ∧
    ∀ v : V 4, v 0 = 1 →
      fderiv ℝ (P.barrier t a D δ H) y v =
        ((-(t:ℝ)/8) + H * (rho y / 8 + P.root y * (rate P.d * v 1 / 48))) *
        P.barrier t a D δ H y := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have l : HasFDerivAt (fun y => y 0) L y := L.hasFDerivAt
  have r : HasFDerivAt rho ((-rho y / 8) • L) y :=
    (decay_deriv _).comp_hasFDerivAt y l
  have d := ((l.const_mul (-(t:ℝ)/8)).add
    ((((P.droot y).hasFDerivAt.const_add (decay a)).sub r).const_mul H)).exp.const_mul (D * δ)
  refine ⟨d.differentiableAt, fun v hv => (DFunLike.congr_fun d.fderiv v).trans ?_⟩
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul,
    show L v = 1 from hv, P.root_deriv, barrier]
  simp only [Pi.add_apply, Pi.sub_apply]
  rarith

/-- Parameters giving sufficient barrier growth; α allows paying
for forcing of order rho² (by strict damping in tier 2). -/
lemma margin {k C : ℝ} (hk : 0 < k) (hC : 0 < C) {t : ℕ} (ht : t = 1 ∨ t = 2) :
    ∃ α > 0, ∃ H > 0, ∀ i, P.tier i = t → ∀ y,
      k * (C * P.cost i y + α * rho y ^ (2-t)) ≤
        (-(t:ℝ)/8) + H * (rho y / 8 + P.root y * (rate P.d * P.speed i / 48))
          + P.normD i := by
  obtain ⟨g,hg,h⟩ := gap fun i => P.normD i - 2 / 8
  let α := g / k
  have ha : 0 < α := div_pos hg hk
  refine ⟨α,ha,48*k*(C+α),by positivity,fun i hi y => ?_⟩
  have key : k * α * rho y ^ (2-t) ≤
      P.normD i - t / 8 + k * α * P.cost i y := by
    rcases ht with rfl|rfl
    · rw [show 2-1=1 from rfl, pow_one]
      have d : ((1:ℕ) : ℝ) / 8 ≤ P.normD i := hi ▸ P.good.damp_le i
      rarith [d, hk * ha * P.rho_cost i y]
    · have b := h i (sub_pos.mpr (P.good.damp_lt i hi))
      rw [Nat.sub_self, pow_zero, mul_one, show k * α = g by exact mul_div_cancel₀ _ hk.ne']
      rw [Nat.cast_ofNat]
      rarith [b, hg * P.cost_pos i y]
  have s := rate_ge P.d
  unfold cost at key ⊢
  rarith [key, hk * add_pos hC ha * P.root_pos y * (P.speed_bounds i).1 * s,
    hk * add_pos hC ha * rho_pos y]

lemma tau_mono : Monotone P.tau := by
  intro a b h
  rw [tau,tau,Real.exp_le_exp]
  rarith [rate_ge P.d * h,h]

def strip (a T : ℝ) : Set (V 4) := {y | a ≤ y 0 ∧ y 1 < T}

structure Run (m : ℕ) (a T B : ℝ) where
  σ : ℝ
  p : V 4 → Param ι
  u : V 4 → E ι
  δ : ℝ
  d0 : 0 < δ
  sig : ‖σ‖ ≤ δ
  d1 : δ ≤ 1
  bp : CBall m (strip a T) p B
  bu : CBall (m+1) (strip a T) u δ
  weight : ∀ y ∈ strip a T, (fun x => (p x).1) =ᶠ[𝓝 y] P.root
  eqn : ∀ y ∈ strip a T, ∀ᶠ x in 𝓝 y, P.EqAt σ p u x

namespace Run

variable {P : Cfg ι} {m : ℕ} {a T B : ℝ} (R : P.Run m a T B)

def norm (i) (y) := jnorm m (fun x => R.u x i) y

lemma bound (i) {y} (hy : y ∈ strip a T) : R.norm i y ≤ R.δ :=
  (jnorm_mono m.le_succ).trans
    ((jnorm_apply (R.bu.contDiffAt y hy) i).trans (R.bu.bound y hy))

def Tier (t : ℕ) (N : ℝ) :=
  ∀ i, P.tier i = t → ∀ y ∈ strip a T, R.norm i y ≤ N * (rho y ^ t * R.δ)

def test {t N} (h : t = 2 → R.Tier 1 N)
    {y} (hy : y ∈ strip a T) {M} (hM : rho y ^ t * R.δ ≤ M)
    (b : ∀ i, P.tier i = t → R.norm i y ≤ M) :
    P.Test m t a B N :=
  ⟨R.σ,R.p,R.u,y,R.δ,M,hy.1,R.d0,R.sig,R.d1,hM,R.bp.contDiffAt y hy,R.bp.bound y hy,
    R.bu.contDiffAt y hy,R.bu.bound y hy,R.weight y hy,R.eqn y hy,b,
    fun ht i hi => by simpa only [pow_one,norm] using h ht i hi y hy⟩

end Run

lemma sharpen_step (m a T B N) {t} (ht : t = 1 ∨ t = 2) :
    ∃ K > 0, ∀ R : P.Run m a T B, (t = 2 → R.Tier 1 N) → R.Tier t K := by
  obtain ⟨k,hk,mp⟩ := Transport.max_principle (Fin 4) m
  obtain ⟨C,hC,b⟩ := P.estimates m t a B N (by omega)
  have k0 : 0 < k := one_pos.trans_le hk
  obtain ⟨α,hα,H,hH,margin⟩ := P.margin k0 hC ht
  obtain ⟨D,d,d1,d2⟩ : ∃ D, 1 ≤ D ∧ 1 ≤ D * decay a ^ t ∧ C ≤ D * α := by
    refine ⟨max 1 (max (1 / decay a ^ t) (C / α)), le_max_left ..,
      (div_le_iff₀ (pow_pos (decay_pos a) t)).mp ?_, (div_le_iff₀ hα).mp ?_⟩
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have d0 : 0 < D := one_pos.trans_le d
  refine ⟨k * D * Real.exp (H * (decay a + P.tau T)), by positivity,
    fun R h i hi z hz => ?_⟩
  let φ := P.barrier t a D R.δ H
  have pos y : 0 < φ y := mul_pos (mul_pos d0 R.d0) (Real.exp_pos _)
  suffices R.norm i z ≤ k * φ z by
    refine this.trans ?_
    have w : P.root z ≤ P.tau T := P.tau_mono hz.2.le
    have e : Real.exp (H * (decay a + P.root z - rho z)) ≤
        Real.exp (H * (decay a + P.tau T)) :=
      Real.exp_le_exp.mpr (by rarith [hH * w, hH * rho_pos z])
    rw [show φ z = _ from P.barrier_eq ..]
    rarith [k0 * d0 * pow_pos (rho_pos z) t * R.d0 * e]
  obtain ⟨L,l0,l⟩ : ∃ L > 0, ∀ j, ‖P.cvec j‖ + C * (decay a + 2 * P.tau T) ≤ L :=
    unify fun _ => ⟨max 1 _,lt_max_of_lt_left one_pos,fun _ h => (le_max_right ..).trans h⟩
  have mem y (hy : y ∈ cone a L z) : y ∈ strip a T := ⟨hy.1, hy.2.1.trans_lt hz.2⟩
  have cd y := P.barrier_deriv t a D R.δ H y
  refine mp (u := fun j : {i // P.tier i = t} => fun y => R.u y j.val)
    (cone_compact l0.le z) (fun y _ => pos y) (fun y _ => (cd y).1)
    (fun j y hy => contDiffAt_pi.mp (R.bu.contDiffAt _ (mem y hy)) j.val)
    ?_ ⟨i,hi⟩ z (cone_self hz.1)
  rintro ⟨j,hj⟩ y hy
  clear mp
  have hy' := mem y hy
  have r := rho_pos y
  have g : rho y ≤ decay a := decay_anti hy.1
  have f : D * R.δ * rho y ^ t ≤ φ y := by
    rw [show φ y = _ from P.barrier_eq ..]
    exact le_mul_of_one_le_right (mul_pos (mul_pos d0 R.d0) (pow_pos r _)).le
      (Real.one_le_exp (by rarith [hH * g, hH * P.root_pos y]))
  rcases hy.1.eq_or_lt with e|e
  · left
    rw [show rho y = decay a from congrArg decay e.symm] at f
    exact (R.bound j hy').trans (le_trans (by rarith [d1 * R.d0]) f)
  right
  let q := R.test h hy' (le_max_left ..) fun i _ => (R.bound i hy').trans (le_max_right ..)
  let V := P.VField j R.σ R.p R.u
  have vc : jnorm m (fun x => V x - P.cvec j) y ≤ C * P.cost j y := (b j hj q).1
  have r2 := mul_pos hα (pow_pos r (2-t))
  refine ⟨V,P.cvec j,P.normD j,_, Test.cv j q, add_pos (mul_pos hC (P.cost_pos j y)) r2,
    enter hy e rfl (P.speed_bounds j).1 ?_, ?_,
    vc.trans (le_add_of_nonneg_right r2.le), fun M hM hu => ?_⟩
  · have n := (norm_le_jnorm ..).trans vc
    have w : P.root y ≤ P.tau T := P.tau_mono hy'.2.le
    unfold cost at n
    rarith [norm_le_norm_sub_add (V y) (P.cvec j), n, l j,
      hC * g, hC * (P.speed_bounds j).2 * P.root_pos y, hC * w]
  · unfold φ
    rw [(cd y).2 _ rfl, show V y 1 = P.speed j from rfl, ← add_mul]
    exact mul_le_mul_of_nonneg_right (margin j hj y) (pos y).le
  · have u : rho y ^ t * R.δ ≤ M := by rarith [d * R.d0 * pow_pos r t,f,hM]
    let q' := R.test h hy' u fun i hi => hu ⟨i,hi⟩
    refine (b j hj q').2.trans ?_
    change C * (P.cost j y * M + rho y ^ 2 * R.δ) ≤ _
    have rr : rho y ^ 2 = rho y ^ (2-t) * rho y ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rarith [r2 * f.trans hM, d2 * pow_pos r 2 * R.d0, rr * (D * α * R.δ)]

theorem sharpen (m a T B) :
    ∃ K > 0, ∀ R : P.Run m a T B, ∀ i y, y ∈ strip a T →
      R.norm i y ≤ K * (rho y ^ P.tier i * R.δ) := by
  obtain ⟨K,_,h⟩ := P.sharpen_step m a T B 0 (.inl rfl)
  obtain ⟨L,_,g⟩ := P.sharpen_step m a T B K (.inr rfl)
  refine ⟨max 1 (max K L),lt_max_of_lt_left one_pos,fun R i y hy => ?_⟩
  have h := h R (by simp)
  have u := P.good.tier_le i
  have p n := (mul_pos (pow_pos (rho_pos y) n) R.d0).le
  rcases show P.tier i = 0 ∨ P.tier i = 1 ∨ P.tier i = 2 from by omega with e|e|e <;> rw [e]
  · rw [pow_zero,one_mul]
    exact (R.bound i hy).trans (le_mul_of_one_le_left R.d0.le (le_max_left ..))
  · exact (h i e y hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (p 1))
  · exact (g R (fun _ => h) i e y hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (p 2))

end Cfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize
