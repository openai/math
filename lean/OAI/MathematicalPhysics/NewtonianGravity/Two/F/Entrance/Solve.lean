module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Drum

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join
import Mathlib.Analysis.Normed.Lp.lpSpace
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance

open Ul Pair Drum
open scoped Gauge Close FastNormed

/-! ## Finite assembly in ℓ∞ -/

abbrev Shelf (V : Type) [NormedAddCommGroup V] : Type := lp (fun _ : ℕ => V) ⊤

namespace Shelf

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def read (i : ℕ) : Shelf V →L[ℝ] V := lp.evalCLM ℝ _ ⊤ i

def write (n : ℕ) (v : ℕ → V) : Shelf V :=
  ∑ i ∈ Finset.range (n+1), lp.single ⊤ i (v i)

lemma written (n : ℕ) (v : ℕ → V) (i : ℕ) :
    read i (write n v) = if i ≤ n then v i else 0 := by
  change (write n v) i = _
  simp only [write, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_range, Nat.lt_succ_iff]

lemma assemble {n k : ℕ} {f : ℕ → X → V} {x : X}
    (h : ∀ i ≤ n, ContDiffAt ℝ k (f i) x) :
    let F y := write n (fun i => f i y)
    ContDiffAt ℝ k F x ∧
    ∃ i ≤ n, ‖iteratedFDeriv ℝ k F x‖ ≤ ‖iteratedFDeriv ℝ k (f i) x‖ := by
  intro F
  have hf : ContDiffAt ℝ k F x := by
    apply ContDiffAt.sum
    intro i hi
    let L : V →L[ℝ] Shelf V :=
      (lp.lsingle (E := fun _ : ℕ => V) (𝕜 := ℝ) ⊤ i).mkContinuous 1 (fun v => by
        rw [lp.lsingle_apply, lp.norm_single ENNReal.zero_lt_top, one_mul])
    exact L.contDiff.contDiffAt.comp x (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  obtain ⟨i, hi, hm⟩ := (Finset.range (n+1)).exists_max_image
    (fun i => ‖iteratedFDeriv ℝ k (f i) x‖) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  refine ⟨hf, i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  apply lp.norm_le_of_forall_le'
  intro j
  have e : read j ∘ F = if j ≤ n then f j else fun _ => 0 := by
    funext y
    simp only [Function.comp_apply, F, written]
    split <;> rfl
  have b : ‖iteratedFDeriv ℝ k (read j ∘ F) x‖ ≤ ‖iteratedFDeriv ℝ k (f i) x‖ := by
    rw [e]
    split
    · exact hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le ‹_›))
    · rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]; exact norm_nonneg _
  rw [(read j).iteratedFDeriv_comp_left hf le_rfl] at b
  exact ContinuousMultilinearMap.le_of_opNorm_le b v

lemma read_bound (i : ℕ) : ‖read (V := V) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact lp.norm_apply_le_norm (E := fun _ : ℕ => V) ENNReal.top_ne_zero x i

/-- Partial sum over the first i positive indices. -/
def through (i : ℕ) : Shelf V →L[ℝ] V :=
  ∑ j ∈ Finset.range i, read (j+1)

lemma through_bound (i : ℕ) : ‖through (V := V) i‖ ≤ i := by
  unfold through
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => read_bound (V := V) (j+1))).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

variable [World] {g : Gauge (Ul ℝ)}

@[ultra] def slot (i : Ul ℕ) : Ul (Shelf V →L[ℝ] V) := std read i

lemma slot_bound (i : Ul ℕ) : un (slot (V := V) i) ≼⟦g⟧ 1 :=
  g.of_le (un_nonneg _) (by transfer; exact read_bound _)

lemma through_zero : std (through (V := V)) 0 = 0 := by
  transfer
  rw [through, Finset.range_zero, Finset.sum_empty]

lemma through_next (i : Ul ℕ) :
    std (through (V := V)) (i+1) = std through i + slot (V := V) (i+1) := by
  transfer
  exact Finset.sum_range_succ ..

/-- Assemble hyperfinitely many coordinates with uniform jet estimates:
just need joint internality and the estimate at each slot. -/
lemma fill (n : Ul ℕ) (f : Ul (ℕ → X → V)) {x : Ul X} {w : Ul ℝ}
    (h : ∀ i ≤ n, Good g ⊤ (f i) x w) :
    ∃ F : Ul X → Ul (Shelf V), Good g ⊤ F x w ∧
      ∀ i ≤ n, ∀ y, slot (V := V) i ⋆ F y = f i y := by
  refine ⟨fun y => std write n (pack (fun i => f i y)), ?_, ?_⟩
  · let F (y : Ul X) := std write n (pack (fun i => f i y))
    intro y hy
    have hj (j : ℕ) :
        ucont j F y ∧ ∃ i ≤ n, un (uiterated j F y) ≤ un (uiterated j (f i) y) := by
      have hc : ∀ i ≤ n, ucont j (f i) y := fun i hi => (h i hi hy).cont j le_top
      unfold F
      transfer [hc]
      exact assemble
    refine ⟨⟨?_, fun j _ => (hj j).1⟩, fun j _ => ?_⟩
    · transfer; trivial
    · obtain ⟨i, hi, hb⟩ := (hj j).2
      exact (g.of_le (un_nonneg _) hb).trans ((h i hi hy).bound j le_top)
  · transfer
    intro i hi y
    rw [written, ite_eq_left hi]

end Shelf

namespace Drum

variable [World]
variable (d : Drum)

local notation "g" => d.c.l
local notation "δ" => d.step
local notation "ν" => (δ^4 : Ul ℝ)
local notation "ρ" => (δ^3 : Ul ℝ)
local notation "ζ" => (δ^9 : Ul ℝ)
local notation "β" => (δ^20 : Ul ℝ)

private lemma accumulate {V : Type} [NormedAddCommGroup V]
    {y : Ul ℕ → Ul V} (hy : Internal y) {w}
    (h0 : un (y 0) ≼⟦g⟧ w)
    (hd : ∀ i < d.N, un (y (i+1) - y i) ≼⟦g⟧ ν*w) :
    un (y d.N) ≼⟦g⟧ w := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨i, hi, he⟩ :
      ∃ i < d.N, un (y d.N - y 0) ≤ num d.N * un (y (i+1) - y i) := by
    transfer [d.posN]
    intro hn
    rename_i j
    generalize d.N.rep j = n at *
    generalize y.rep j = z
    obtain ⟨i, hi, hm⟩ := (Finset.range n).exists_max_image
      (fun i => ‖z (i+1) - z i‖) ⟨0, Finset.mem_range.mpr hn⟩
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    rw [← Finset.sum_range_sub z n]
    refine (norm_sum_le ..).trans ?_
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hm
  have e : num d.N * (ν * w) = w := by weigh d [d.count]
  refine Gauge.LE.nbound ?_ h0
  rw [← e]
  exact ((g).of_le (un_nonneg _) he).trans ((Gauge.LE.refl ..).mul (hd i hi))

/-! ## What we're solving for -/

@[expose] public section

/-- Scaled argument coordinates: t, h, k, exterior bindings (rescaled).
The base is t=0, h the first basis vector, and the rest zero. -/
@[ultra] def base : Ul Stage := Leg.atZero 0 (std e₁)

lemma base_bound : un base ≼⟦g⟧ 1 := by
  vgrade [] unfolding [base, Leg.atZero]

@[ultra] def gap (p q : Ul Stage) :=
  (d.ride q).snd.fst - (d.ride p).snd.snd

@[ultra] def wind := std (Wind.wb d.T.par) d.η

/-- Model for final center: planar part. -/
def leading (x : Ul Stage) :=
  d.star + ρ • (d.C ⋆ d.R d.N x.fst ⋆ (x.snd.fst.fst + d.shift x.fst)) +
    (ν*x.fst) • d.sway

/-- Model for final center: normal part. -/
def spinning (x : Ul Stage) :=
  ζ • (d.D ⋆ d.S d.N x.fst ⋆ (x.snd.fst.snd + d.twist x.snd.fst))

/-- Convert scaled arguments to physical leg arguments. -/
@[ultra] def input (x : Ul Stage) : Ul Stage :=
  pair (d.u x.fst) (pair (d.start x.snd.fst) (β • x.snd.snd))

/-- Itinerary with prescribed exterior data. p(i) is the full set of arguments of
constituent i (i < N). Include a p(N), with the final center and binding. -/
structure Itinerary (z : Ul Stage) (p : Ul ℕ → Ul Stage) : Prop where
  near : ∀ i ≤ d.N, p i ≈⟦g⟧ d.pier
  spin : ∀ i ≤ d.N, (p i).fst = z.fst
  start : (p 0).snd.fst = z.snd.fst
  first : (p 0).snd.snd.fst = z.snd.snd.fst
  last : (p d.N).snd.snd.fst = z.snd.snd.snd
  place : ∀ i < d.N, (d.ride (p i)).fst = (p (i+1)).snd.fst
  bind : ∀ i < d.N, (p i).snd.snd.snd = (p (i+1)).snd.snd.fst
  link : ∀ i, i+1 < d.N → (p (i+1)).snd.snd.fst = d.wind (d.gap (p i) (p (i+1)))

/-- Output of the solve. A smooth family of itineraries in scaled arguments,
with full leading-order behavior read at the end. -/
structure Score (P : Ul (ℕ → Stage → Stage)) : Prop where
  good : ∀ i ≤ d.N, Good g ⊤ (P i) base 1
  itinerary : ∀ x, x ≈⟦g⟧ base → d.Itinerary (d.input x) (fun i => P i x)
  planar : ∀ x, x ≈⟦g⟧ base → un ((P d.N x).snd.fst.fst - d.leading x) ≼⟦g⟧ δ^5
  normal : ∀ x, x ≈⟦g⟧ base → un ((P d.N x).snd.fst.snd - d.spinning x) ≼⟦g⟧ δ^12

end

/-!
## Unknowns, states and constituent arguments

One cell per time i. First field: increment in the state y of `place`
from time i−1 to time i, multiplied by N, or offset of the initial state
from the prescribed (h,k) if i=0. Second field: interior binding in units β
(if i≠0,N). Then `integrate` reads out states with a bounded linear operator;
`pose` gives arguments of all the constituents.
-/

abbrev Cell := State × ℝ
abbrev ArraySpace := Shelf Cell
abbrev Scene := Stage × ArraySpace

def ref : Ul Scene := pair base 0

lemma ref_bound : un ref ≼⟦g⟧ 1 := by
  vgrade [d.base_bound] unfolding [ref]

@[ultra] def get (i : Ul ℕ) (z : Ul Scene) :=
  Shelf.slot (V := Cell) i ⋆ z.snd

/-- The increment unknowns. -/
@[ultra] def inc (i : Ul ℕ) (z : Ul Scene) : Ul State :=
  (get i z).fst

lemma good_get (i : Ul ℕ) : Good g ⊤ (get i) ref 1 := by
  unfold get
  ujet!
  · exact Shelf.slot_bound i
  · exact d.ref_bound

@[ultra] def integrate (i : Ul ℕ) : Ul (ArraySpace →L[ℝ] Cell) :=
  Shelf.slot (V := Cell) 0 + ν • std Shelf.through i

@[ultra] def state (i : Ul ℕ) (z : Ul Scene) : Ul State :=
  z.fst.snd.fst + (d.integrate i ⋆ z.snd).fst

lemma bound_integrate {i} (hi : i ≤ d.N) : un (d.integrate i) ≼⟦g⟧ 1 := by
  have a : un (std (Shelf.through (V := Cell)) i) ≤ num i := by
    transfer; exact Shelf.through_bound _
  weigh d [Shelf.slot_bound («g» := g) (V := Cell) 0, ((g).of_le (un_nonneg _) a).trans
    (d.num_bound hi)] [integrate]

lemma good_state {i} (hi : i ≤ d.N) : Good g ⊤ (d.state i) ref 1 := by
  unfold state
  ujet! <;> vgrade [d.ref_bound, d.bound_integrate hi]

lemma state_zero (z) : d.state 0 z = z.fst.snd.fst + inc 0 z := by
  vgrade [Shelf.through_zero (V := Cell)] unfolding [state, integrate, inc, get]

lemma state_next (i z) :
    d.state (i+1) z = d.state i z + ν • inc (i+1) z := by
  vgrade [Shelf.through_next (V := Cell) i] unfolding [state, integrate, inc, get]

@[ultra] def tie (i : Ul ℕ) (z : Ul Scene) : Ul ℝ :=
  if i = 0 then z.fst.snd.snd.fst else if i = d.N then z.fst.snd.snd.snd else (get i z).snd

lemma good_tie (i : Ul ℕ) : Good g ⊤ (d.tie i) ref 1 := by
  unfold tie
  split_ifs <;> ujet! [d.good_get i] <;> exact d.ref_bound

@[ultra] def t_in (z : Ul Scene) := z.fst.fst

@[ultra] def ties (i : Ul ℕ) (z : Ul Scene) :=
  pair (d.tie i z) (d.tie (i+1) z)

def pose (i : Ul ℕ) (z : Ul Scene) :=
  d.embark i (t_in z) (d.state i z) (d.ties i z)

lemma good_t : Good g ⊤ t_in ref 1 := (Good.id d.ref_bound).fst.fst

lemma t_ref : t_in ref = 0 := by
  vgrade [] unfolding [t_in, ref, base, Leg.atZero]

lemma good_ties (i : Ul ℕ) : Good g ⊤ (d.ties i) ref 1 :=
  (d.good_tie _).pair (d.good_tie _)

lemma near_pose {i} (hi : i ≤ d.N) {z} (hz : z ≈⟦g⟧ ref) :
    d.pose i z ≈⟦g⟧ d.pier :=
  d.near_embark i (d.good_t hz).val.nreal (d.good_state hi hz).val (d.good_ties i hz).val

lemma good_pose {i} (hi : i ≤ d.N) : Good g ⊤ (d.pose i) ref 1 := by
  unfold pose embark
  ujet! [d.good_t, d.goodU, d.good_place hi d.good_t t_ref (d.good_state hi), d.good_ties i]
    <;> weigh d [t_ref]

lemma good_land {i} (hi : i ≤ d.N) :
    Good g ⊤ (fun z => d.ride (d.pose i z)) ref 1 :=
  (d.good_pose hi).post (d.goodRide.shift (d.near_pose hi .nrefl)) le_top

/-!
## Residual for a fixed-point problem

The update to cell i: for the increment, match center as in `Drum.adjust`;
for the internal binding, read out using the mesh and the phase gap.
Both have δ-small jets, via smooth interpolation.
-/

@[ultra] def prev : Ul (ℕ → ℕ) := std Nat.pred

def aim (i : Ul ℕ) (z : Ul Scene) :=
  if i = 0 then d.start z.fst.snd.fst else (d.ride (d.pose (prev i) z)).fst

lemma good_aim {i} (hi : i ≤ d.N) : Good g ⊤ (d.aim i) ref 1 := by
  unfold aim; split_ifs
  · exact d.good_start (Good.id d.ref_bound).fst.snd.fst
  · have hl : prev i ≤ d.N := by transfer [hi]; exact (Nat.pred_le _).trans
    exact (d.good_land hl).fst

def correct (i : Ul ℕ) (z : Ul Scene) :=
  d.adjust i (t_in z) (inc i z) (d.aim i z - (d.pose i z).snd.fst)

lemma rough_correct {i} (hi : i ≤ d.N) : Good g ⊤ (d.correct i) ref β⁻¹ :=
  d.rough_adjust hi d.good_t t_ref (d.good_get i).fst
    ((d.good_aim hi).sub (d.good_pose hi).snd.fst)

lemma root_size {z} (hz : z ≈⟦g⟧ ref) :
    un ((d.correct 0 z).fst - d.shift (t_in z)) ≼⟦g⟧ ρ ∧ un (d.correct 0 z).snd ≼⟦g⟧ ρ := by
  simp only [correct, aim, ite_true, pose, embark, snd_pair, fst_pair, state_zero]
  exact d.adjust_zero (d.good_t hz).val.nreal
    (hz.nbound d.ref_bound).vfst.vsnd.vfst (d.good_get 0 hz).val.vfst

lemma prev_next (i) : prev (i+1) = i := by transfer; rfl

lemma next_nonzero (i : Ul ℕ) : i+1 ≠ 0 := by transfer; exact Nat.succ_ne_zero _

lemma next_le {i j : Ul ℕ} : i+1 ≤ j ↔ i < j := by transfer; rfl

lemma step_size {z} (hz : z ≈⟦g⟧ ref) {i} (hi : i < d.N) :
    un (d.correct (i+1) z).fst ≼⟦g⟧ δ^2 ∧
      un ((d.correct (i+1) z).snd - d.twist (d.state i z)) ≼⟦g⟧ ρ := by
  simp only [correct, aim, ite_eq_right (next_nonzero i), prev_next, pose, embark,
    snd_pair, fst_pair, state_next]
  exact d.adjust_step i (d.good_t hz).val.nreal (d.good_state hi.le hz).val
    (d.good_ties i hz).val (d.good_get (i+1) hz).val.vfst

lemma good_correct {i} (hi : i ≤ d.N) : Good g ⊤ (d.correct i) ref δ := by
  refine (d.rough_correct hi).improve d.c.sl_small (-2) (by weigh d []) (fun z hz => ?_)
  rw [← pair_fst_snd (d.correct i z)]
  have h : i = 0 ∨ ∃ j, i = j+1 := by
    transfer; exact or_iff_not_imp_left.mpr Nat.exists_eq_add_one_of_ne_zero
  rcases h with rfl | ⟨j, rfl⟩
  · weigh d [d.root_size hz, (d.good_t hz).val] [shift]
  · weigh d [d.step_size hz (next_le.mp hi), (d.good_state (next_le.mp hi).le hz).val]
      [twist, rad, uarea]

def winding (i : Ul ℕ) (z : Ul Scene) :=
  β⁻¹ * d.wind (d.gap (d.pose (prev i) z) (d.pose i z))

lemma good_winding {i} (hi : i ≤ d.N) : Good g ⊤ (d.winding i) ref δ := by
  have hl : prev i ≤ d.N := by transfer [hi]; exact (Nat.pred_le _).trans
  let gap := fun z => d.gap (d.pose (prev i) z) (d.pose i z)
  have hg : Good g ⊤ gap ref 1 :=
    (d.good_land hi).snd.fst.sub (d.good_land hl).snd.snd
  have tiny : un d.η ≺⟦g⟧ 1 := by weigh d [d.norm]
  have law {z} (hz : z ≈⟦g⟧ ref) :=
    Tie.law d.ok.par_pos ((Good.const d.η).mono tiny.le) tiny (hg.shift hz)
  have sharp : Good g ⊤ (fun z => d.wind (gap z)) ref (δ^24) := by
    refine (law .nrefl).good.improve d.c.sl_small (-2) (by weigh d []) ?_
    intro z hz
    weigh d [d.fst, (law hz).size]
  exact ((Good.const _).mul sharp).mono (by weigh d [])

def update (i : Ul ℕ) (z : Ul Scene) : Ul Cell :=
  pair (d.correct i z) (d.winding i z)

/-!
All the coordinates of the residual are jointly internal, so
we can assemble them into ℓ∞.
-/

lemma pose_joint :
    ∃ f : Ul (ℕ → Scene → Stage), d.pose = fun i z => f i z := by
  refine ⟨pack (fun i => pack (d.pose i)), ?_⟩
  funext i z
  unfold pose
  transfer; rfl

lemma update_joint :
    ∃ f : Ul (ℕ → Scene → Cell), d.update = fun i z => f i z := by
  refine ⟨pack (fun i => pack (d.update i)), ?_⟩
  funext i z
  unfold update correct winding aim
  obtain ⟨p, hp⟩ := d.pose_joint
  rw [hp]
  transfer; rfl

/-! ## Implicit solve -/

/-- Solve for a fixed point in the second slot if the whole operator is δ-small. -/
private lemma fixed {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {A : Ul (X × V) → Ul V} {x : Ul X} (hx : un x ≼⟦g⟧ 1)
    (ha : Good g ⊤ A (pair x 0) δ) :
    ∃ p, Good g ⊤ p x 1 ∧
      ∀ y, y ≈⟦g⟧ x → pair y (p y) ≈⟦g⟧ pair x (0 : Ul V) ∧ p y = A (pair y (p y)) := by
  have hf : Good g ⊤ (fun z => z.snd - A z) (pair x 0) 1 := by
    ujet! [ha] <;> weigh d [hx]
  obtain ⟨p, hp⟩ := hf.implicit_id d.c.small_l le_top (by vgrade [])
    (by weigh d [ha.val])
    (fun v hv => by udiff [ha]; weigh d [ha.ud_le le_top (pair 0 v), hv])
  refine ⟨p, hp.good, fun y hy => ⟨hy.npair (hp.near hy), ?_⟩⟩
  simpa only [snd_pair] using sub_eq_zero.mp (hp.eqn hy)

structure Fit (z : Ul Scene) : Prop where
  near : z ≈⟦g⟧ ref
  size : un z.snd ≼⟦g⟧ δ
  cell : ∀ i ≤ d.N, get i z = d.update i z

lemma solved :
    ∃ s, Good g ⊤ s base 1 ∧
      ∀ x, x ≈⟦g⟧ base → d.Fit (pair x (s x)) := by
  obtain ⟨f, ef⟩ := d.update_joint
  have hf (i) (hi : i ≤ d.N) : Good g ⊤ (d.update i) ref δ :=
    (d.good_correct hi).pair (d.good_winding hi)
  rw [ef] at hf
  obtain ⟨A, ha, ea⟩ := Shelf.fill d.N f hf
  obtain ⟨s, hs, es⟩ := d.fixed d.base_bound ha
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨hn, he⟩ := es x hx
  refine ⟨hn, ?_, fun i hi => ?_⟩
  · rw [snd_pair, he]
    exact (ha hn).val
  · unfold get
    simp only [ef, ← ea i hi, snd_pair, ← he]

namespace Fit

variable {d} {z : Ul Scene} (h : d.Fit z)
include h

lemma inc_eq {i} (hi : i ≤ d.N) : inc i z = d.correct i z := by
  rw [inc, h.cell i hi, update, fst_pair]

lemma itinerary : d.Itinerary (d.input z.fst) (fun i => d.pose i z) := by
  have match_center (i) (hi : i ≤ d.N) : d.aim i z = (d.pose i z).snd.fst :=
    d.match_of_adjust (h.inc_eq hi)
  refine ⟨fun _ hi => d.near_pose hi h.near, fun i _ => ?_, ?_, ?_, ?_,
    fun i hi => ?_, fun i _ => ?_, fun i hi => ?_⟩
  · simp only [pose, embark, input, fst_pair, t_in]
  · simp only [input, snd_pair, fst_pair]
    simpa only [aim, ite_true] using (match_center 0 d.posN.le).symm
  · simp only [pose, embark, snd_pair, input, ufst_smul, ties, fst_pair, tie, ite_true]
  · simp only [pose, embark, snd_pair, input, ufst_smul, usnd_smul, ties, fst_pair, tie,
      ite_eq_right d.posN.ne', ite_true]
  · simpa only [aim, ite_eq_right (next_nonzero i), prev_next] using match_center _ (next_le.mpr hi)
  · vgrade [] unfolding [pose, embark, ties]
  · have b : d.tie (i+1) z =
        β⁻¹ * d.wind (d.gap (d.pose i z) (d.pose (i+1) z)) := by
      rw [tie, ite_eq_right (next_nonzero i), ite_eq_right hi.ne, h.cell _ hi.le, update, snd_pair,
        winding, prev_next]
    weigh d [b] [pose, embark, ties]

/-! ### Summing the leading terms -/

lemma close_state {i} (hi : i ≤ d.N) :
    un (d.state i z - z.fst.snd.fst) ≼⟦g⟧ δ := by
  weigh d [d.bound_integrate hi, h.size] [state]

lemma state_end_x :
    un ((d.state d.N z).fst - (z.fst.snd.fst.fst + d.shift (t_in z))) ≼⟦g⟧ δ^2 := by
  apply d.accumulate (y := fun i => (d.state i z).fst - _) (by transfer; trivial)
  · weigh d [d.state_zero z, h.inc_eq d.posN.le, d.root_size h.near]
  · intro i hi
    weigh d [d.state_next i z, h.inc_eq (next_le.mpr hi), d.step_size h.near hi]

lemma step_y {i} (hi : i < d.N) :
    un ((inc (i+1) z).snd - d.twist z.fst.snd.fst) ≼⟦g⟧ ρ := by
  weigh d [h.inc_eq (next_le.mpr hi), d.step_size h.near hi, h.close_state hi.le,
    h.near.nbound d.ref_bound] [twist, rad, uarea]

lemma state_end_y :
    un ((d.state d.N z).snd - (z.fst.snd.fst.snd + d.twist z.fst.snd.fst)) ≼⟦g⟧ ρ := by
  let residual (i) :=
    (d.state i z).snd - (z.fst.snd.fst.snd + (num i * ν) • d.twist z.fst.snd.fst)
  have e : num d.N * ν = 1 := by weigh d [d.count]
  suffices un (residual d.N) ≼⟦g⟧ ρ by simpa only [residual, e, one_smul]
  refine d.accumulate (by unfold residual; transfer; trivial) ?_ (fun i hi => ?_)
  · have n : num 0 = 0 := by transfer; exact Nat.cast_zero
    weigh d [d.state_zero z, h.inc_eq d.posN.le, d.root_size h.near, n] [residual]
  · have n : num (i+1) = num i + 1 := by transfer; exact Nat.cast_succ _
    weigh d [d.state_next i z, h.step_y hi, n] [residual]

lemma ending :
    un ((d.pose d.N z).snd.fst.fst - d.leading z.fst) ≼⟦g⟧ δ^5 ∧
    un ((d.pose d.N z).snd.fst.snd - d.spinning z.fst) ≼⟦g⟧ δ^12 := by
  have hr := d.reading d.N (d.good_t h.near).val.nreal (d.good_state le_rfl h.near).val
  unfold leading spinning
  rw [← t_in]
  weigh d [hr, h.state_end_x, h.state_end_y, d.bdR d.N (t_in z),
    d.bdS d.N (t_in z)] [pose, embark]

end Fit

public theorem score : ∃ P, d.Score P := by
  obtain ⟨s, hs, h⟩ := d.solved
  obtain ⟨p, ep⟩ := d.pose_joint
  obtain ⟨P, e⟩ : ∃ P : Ul (ℕ → Stage → Stage),
      ∀ i x, P i x = d.pose i (pair x (s x)) := by
    rw [ep]
    obtain ⟨_, rfl⟩ := hs.internal
    transfer
    exact ⟨_, fun i x => rfl⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [funext (e i)]
    exact ((Good.id d.base_bound).pair hs).post
      ((d.good_pose hi).shift (h _ .nrefl).near) le_top
  · intro x hx
    simpa only [e, fst_pair] using (h x hx).itinerary
  · intro x hx
    simpa only [e, fst_pair] using (h x hx).ending.1
  · intro x hx
    simpa only [e, fst_pair] using (h x hx).ending.2

end Drum
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
