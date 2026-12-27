module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Division limits in an infinitesimal extension

We use this in the local Lie comparison. A group `X` is approached by
a group `A` of lifts, with projection `π`. On the kernel we can read
off an additive value `δ`, bounded on bounded families. If division
points `x n` of `x 0` (a p-division tower) come with bounded
lifts `H n`, and `a` is another lift of `x 0`, consider

`anchored p a H = lim δ(a - p^n H n)`.

We prove a uniform convergence estimate. The limit is independent of
the bounded lifts except for the base point lift.

If `x 0 = 0`, take `a = 0`; the limit is canonical. Assuming uniform
bounded lifts exist for all Tate vectors this gives `division` from
the Tate module.

We describe boundedness via small families, avoiding some topological
or bornological subtleties. It suffices that bounded families form a
group and remain bounded under reindexing.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function Filter Topology

namespace BSD.P4.Periods
open BSD.Common

/-- A tangent measurement on the kernel of π. -/
structure TangentReading (A X B : Type)
    [AddCommGroup A] [AddCommGroup X] [NormedAddCommGroup B] where
  π : A →+ X
  δ : A → B
  sub {x y} : π x = 0 → π y = 0 → δ (x - y) = δ x - δ y
  bdd (ι : Type) : AddSubgroup (ι → A)
  comp {ι κ} {f : ι → A} : f ∈ bdd ι → ∀ g : κ → ι, f ∘ g ∈ bdd κ
  bound {ι} {f : ι → A} :
    f ∈ bdd ι → (∀ i, π (f i) = 0) → ∃ C : ℝ, ∀ i, ‖δ (f i)‖ ≤ C

namespace TangentReading

variable {A X B : Type} [AddCommGroup A] [AddCommGroup X] [NormedAddCommGroup B]
  (D : TangentReading A X B) (p : Nat.Primes)

@[simp] theorem zero : D.δ 0 = 0 := by simpa using D.sub (map_zero _) (map_zero _)

theorem add {x y} (hx : D.π x = 0) (hy : D.π y = 0) : D.δ (x + y) = D.δ x + D.δ y := by
  have h : D.π (x + y) = 0 := by rw [map_add, hx, hy, add_zero]
  rw [← sub_eq_iff_eq_add, ← D.sub h hy, add_sub_cancel_right]

theorem nsmul {x} (hx : D.π x = 0) (n : ℕ) : D.δ (n • x) = n • D.δ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, D.add (by simp [hx]) hx, ih, succ_nsmul]

theorem neg {x} (hx : D.π x = 0) : D.δ (-x) = -D.δ x := by
  rw [← zero_sub, D.sub (map_zero _) hx, zero, zero_sub]

private theorem scaled_bound [NormedSpace ℚ_[p] B] {x} (hx : D.π x = 0)
    {C : ℝ} (h : ‖D.δ x‖ ≤ C) (n : ℕ) :
    ‖D.δ (p.val ^ n • x)‖ ≤ C * ‖(p.val : ℚ_[p])‖ ^ n := by
  rw [D.nsmul hx, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Lifts of a division tower anchored at `a`. -/
structure Tower (a : A) (H : ℕ → A) : Prop where
  start : D.π (H 0) = D.π a
  step (n) : p.val • D.π (H (n+1)) = D.π (H n)

theorem Tower.proj_eq {D : TangentReading A X B} {p} {a H}
    (h : D.Tower p a H) (n : ℕ) :
    D.π (a - p.val ^ n • H n) = 0 := by
  rw [map_sub, map_nsmul, sub_eq_zero]
  induction n with
  | zero => simp [h.start]
  | succ n ih => rw [pow_succ, mul_smul, h.step, ih.symm]

theorem tower_zero {v : Tate p X} {H} (h : ∀ n, D.π (H n) = v n) :
    D.Tower p 0 H where
  start := by simp [h]
  step n := by simp [h]

def anchored (a : A) (H : ℕ → A) : B :=
  limUnder atTop (fun n => D.δ (a - p.val ^ n • H n))

variable [NormedSpace ℚ_[p] B]

private theorem family_step {ι : Type} {a : ι → A} {H : ι → ℕ → A}
    (hH : uncurry H ∈ D.bdd _) (ht : ∀ i, D.Tower p (a i) (H i)) :
    ∃ C : ℝ, ∀ i n,
      dist (D.δ (a i - p.val ^ n • H i n)) (D.δ (a i - p.val ^ (n+1) • H i (n+1))) ≤
        C * ‖(p.val : ℚ_[p])‖ ^ n := by
  let d (x : ι × ℕ) := p.val • H x.1 (x.2+1) - H x.1 x.2
  have hd : d ∈ D.bdd _ :=
    sub_mem
      (nsmul_mem (D.comp hH (fun x : ι × ℕ => (x.1, x.2+1))) p.val)
      hH
  have hd0 (x) : D.π (d x) = 0 := by
    dsimp only [d]
    rw [map_sub, map_nsmul, (ht x.1).step, sub_self]
  obtain ⟨C, hC⟩ := D.bound hd hd0
  refine ⟨C, fun i n => ?_⟩
  rw [dist_eq_norm, ← D.sub ((ht i).proj_eq _) ((ht i).proj_eq _)]
  rw [sub_sub_sub_cancel_left, pow_succ, mul_smul, ← smul_sub]
  exact D.scaled_bound p (hd0 (i,n)) (hC _) _

variable [CompleteSpace B]

theorem tendsto_anchored {a : A} {H : ℕ → A} (hH : H ∈ D.bdd _) (ht : D.Tower p a H) :
    Tendsto (fun n => D.δ (a - p.val ^ n • H n)) atTop (𝓝 (D.anchored p a H)) := by
  obtain ⟨C, hC⟩ := D.family_step p (a := fun _ : Unit => a) (H := fun _ => H)
    (D.comp hH Prod.snd) (fun _ => ht)
  exact (cauchySeq_of_le_geometric _ _ Padic.norm_p_lt_one (hC ())).tendsto_limUnder

theorem family_estimate {ι : Type} {a : ι → A} {H : ι → ℕ → A}
    (hH : uncurry H ∈ D.bdd _) (ht : ∀ i, D.Tower p (a i) (H i)) :
    ∃ C : ℝ, ∀ i n,
      dist (D.δ (a i - p.val ^ n • H i n)) (D.anchored p (a i) (H i)) ≤
        C * ‖(p.val : ℚ_[p])‖ ^ n := by
  obtain ⟨C, hC⟩ := D.family_step p hH ht
  refine ⟨C / (1 - ‖(p.val : ℚ_[p])‖), fun i n => ?_⟩
  rw [div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto _ _ Padic.norm_p_lt_one (hC i)
    (D.tendsto_anchored p (D.comp hH (Prod.mk i)) (ht i)) n

theorem family_bound {ι : Type} {a : ι → A} {H : ι → ℕ → A}
    (ha : a ∈ D.bdd _) (hH : uncurry H ∈ D.bdd _) (ht : ∀ i, D.Tower p (a i) (H i)) :
    ∃ C : ℝ, ∀ i, ‖D.anchored p (a i) (H i)‖ ≤ C := by
  obtain ⟨C, hC⟩ := D.family_estimate p hH ht
  let x i := a i - H i 0
  have hx : x ∈ D.bdd _ := sub_mem ha (D.comp hH (fun i => (i,0)))
  obtain ⟨C', hC'⟩ := D.bound hx (fun i => by simp [x, (ht i).start])
  refine ⟨C' + C, fun i => ?_⟩
  rw [← dist_zero_left]
  refine (dist_triangle _ (D.δ (x i)) _).trans (add_le_add ?_ ?_)
  · exact (dist_zero_left _).trans_le (hC' i)
  · simpa [x] using hC i 0

/-- Estimate allowing a different choice of lift at a level depending on `i`. -/
theorem family_error {ι : Type} {a : ι → A} {H : ι → ℕ → A}
    (hH : uncurry H ∈ D.bdd _) (ht : ∀ i, D.Tower p (a i) (H i))
    (j : ι → ℕ) {u : ι → A} (hu : u ∈ D.bdd _) (he : ∀ i, D.π (u i) = D.π (H i (j i))) :
    ∃ C : ℝ, ∀ i,
      dist (D.δ (a i - p.val ^ j i • u i)) (D.anchored p (a i) (H i)) ≤
        C * ‖(p.val : ℚ_[p])‖ ^ j i := by
  obtain ⟨C, hC⟩ := D.family_estimate p hH ht
  let x i := H i (j i) - u i
  have hx : x ∈ D.bdd _ := sub_mem (D.comp hH (fun i => (i,j i))) hu
  have hx0 (i) : D.π (x i) = 0 := by simp [x, he]
  obtain ⟨C', hC'⟩ := D.bound hx hx0
  refine ⟨C' + C, fun i => ?_⟩
  rw [add_mul]
  refine (dist_triangle ..).trans (add_le_add ?_ (hC i (j i)))
  have hu0 : D.π (a i - p.val ^ j i • u i) = 0 := by
    simpa only [map_sub, map_nsmul, he] using (ht i).proj_eq (j i)
  rw [dist_eq_norm, ← D.sub hu0 ((ht i).proj_eq _),
    sub_sub_sub_cancel_left, ← smul_sub]
  exact D.scaled_bound p (hx0 i) (hC' i) _

omit [NormedSpace ℚ_[p] B] [CompleteSpace B] in
private theorem tendsto_of_dist {f : ℕ → B} {b : B} {C : ℝ}
    (h : ∀ n, dist (f n) b ≤ C * ‖(p.val : ℚ_[p])‖ ^ n) :
    Tendsto f atTop (𝓝 b) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) h ?_
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p.val : ℚ_[p])) Padic.norm_p_lt_one
  simpa only [mul_zero] using ht.const_mul C

theorem tendsto_anchored_other {a : A} {H : ℕ → A}
    (hH : H ∈ D.bdd _) (ht : D.Tower p a H)
    {u : ℕ → A} (hu : u ∈ D.bdd _) (he : ∀ n, D.π (u n) = D.π (H n)) :
    Tendsto (fun n => D.δ (a - p.val ^ n • u n)) atTop (𝓝 (D.anchored p a H)) := by
  obtain ⟨C, hC⟩ := D.family_error p (a := fun _ => a) (H := fun _ => H)
    (D.comp hH Prod.snd) (fun _ => ht) id hu he
  exact tendsto_of_dist p hC

section

omit [NormedSpace ℚ_[p] B] [CompleteSpace B]

/-- Existence of lifts uniformly bounded over both the Tate element and the level. -/
@[expose] def HasLifts : Prop :=
  ∃ H : Tate p X → ℕ → A,
    uncurry H ∈ D.bdd _ ∧ ∀ v n, D.π (H v n) = v n

private def lifts : Tate p X → ℕ → A :=
  Classical.epsilon (fun H => uncurry H ∈ D.bdd _ ∧ ∀ v n, D.π (H v n) = v n)

private theorem lifts_spec (hl : D.HasLifts p) :
    uncurry (D.lifts p) ∈ D.bdd _ ∧ ∀ v n, D.π (D.lifts p v n) = v n :=
  Classical.epsilon_spec hl

/-- The **negative** limit of measured displacements after multiplying back. -/
def division (v : Tate p X) : B :=
  D.anchored p 0 (D.lifts p v)

theorem exists_lift (hl : D.HasLifts p) (v : Tate p X) :
    ∃ H ∈ D.bdd _, ∀ n, D.π (H n) = v n :=
  ⟨D.lifts p v, D.comp (D.lifts_spec p hl).1 (Prod.mk v), (D.lifts_spec p hl).2 v⟩

end

variable (hl : D.HasLifts p)
include hl

theorem division_bound : ∃ C : ℝ, ∀ v, ‖D.division p v‖ ≤ C :=
  D.family_bound p (zero_mem _) (D.lifts_spec p hl).1
    (fun v => D.tower_zero p ((D.lifts_spec p hl).2 v))

theorem tendsto_division (v : Tate p X) {H : ℕ → A}
    (hH : H ∈ D.bdd _) (he : ∀ n, D.π (H n) = v n) :
    Tendsto (fun n => D.δ (-(p.val ^ n • H n))) atTop (𝓝 (D.division p v)) := by
  obtain ⟨hb, hv⟩ := D.lifts_spec p hl
  have := D.tendsto_anchored_other p (D.comp hb (Prod.mk v))
    (D.tower_zero p (hv v)) hH (fun n => (he n).trans (hv _ n).symm)
  simp only [zero_sub] at this
  exact this

/-- The division estimate in a bounded family at any chosen levels. -/
theorem division_error {ι : Type} (v : ι → Tate p X) (j : ι → ℕ)
    {u : ι → A} (hu : u ∈ D.bdd _) (he : ∀ i, D.π (u i) = v i (j i)) :
    ∃ C : ℝ, ∀ i,
      ‖D.division p (v i) + D.δ (p.val ^ j i • u i)‖ ≤ C * ‖(p.val : ℚ_[p])‖ ^ j i := by
  obtain ⟨hb, hv⟩ := D.lifts_spec p hl
  obtain ⟨C, hC⟩ := D.family_error p (H := fun i => D.lifts p (v i))
    (D.comp hb (fun x : ι × ℕ => (v x.1, x.2)))
    (fun i => D.tower_zero p (hv (v i)))
    j hu (fun i => (he i).trans (hv _ _).symm)
  refine ⟨C, fun i => ?_⟩
  have h : D.π (p.val ^ j i • u i) = 0 := by rw [map_nsmul, he, Tate.pow_smul]
  specialize hC i
  rw [zero_sub, D.neg h, dist_comm, dist_eq_norm, sub_neg_eq_add] at hC
  exact hC

/-- Comparing two towers over the same starting point gives the division limit
for their difference, plus the relative displacement of base point lifts. -/
theorem anchored_sub
    {a : A} {H} (hH : H ∈ D.bdd _) (ht : D.Tower p a H)
    {b : A} {K} (hK : K ∈ D.bdd _) (hs : D.Tower p b K)
    (v : Tate p X) (hv : ∀ n, D.π (H n) - D.π (K n) = v n) :
    D.anchored p a H - D.anchored p b K = D.division p v + D.δ (a - b) := by
  have hk : ∀ n, D.π ((H - K) n) = v n := by intro n; rw [Pi.sub_apply, map_sub, hv]
  have hk0 (n) : D.π (-(p.val ^ n • (H - K) n)) = 0 := by
    rw [map_neg, map_nsmul, hk, Tate.pow_smul, neg_zero]
  have hab : D.π (a - b) = 0 := by rw [map_sub, ← ht.start, ← hs.start, hv, v.apply_zero]
  refine tendsto_nhds_unique
    ((D.tendsto_anchored p hH ht).sub (D.tendsto_anchored p hK hs))
    (((D.tendsto_division p hl v (sub_mem hH hK) hk).add_const (D.δ (a-b))).congr (fun n => ?_))
  rw [← D.sub (ht.proj_eq _) (hs.proj_eq _), ← D.add (hk0 _) hab, Pi.sub_apply, smul_sub]
  congr 1
  abel

theorem division_sub (v w : Tate p X) :
    D.division p (v - w) = D.division p v - D.division p w := by
  obtain ⟨hb, hv⟩ := D.lifts_spec p hl
  have hb' (x : Tate p X) : D.lifts p x ∈ D.bdd _ := D.comp hb (Prod.mk x)
  have ht (x) := D.tower_zero p (hv x)
  have h := D.anchored_sub p hl (hb' v) (ht _) (hb' w) (ht _) (v - w) (by simp [hv])
  rw [sub_self, zero, add_zero] at h
  exact h.symm

private def divisionAdd (hl : D.HasLifts p) : Tate p X →+ B :=
  AddMonoidHom.mk' (D.division p) (fun v w => by
    have h := D.division_sub p hl (v+w) w
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm)

theorem division_add (v w : Tate p X) :
    D.division p (v + w) = D.division p v + D.division p w :=
  map_add (D.divisionAdd p hl) v w

theorem continuous_division : Continuous (D.division p) := by
  let I := {x : Tate p X × ℕ // x.1 x.2 = 0}
  obtain ⟨C, hC⟩ := D.division_error p hl (fun x : I => x.1.1) (fun x => x.1.2)
    (zero_mem _) (fun x => (map_zero _).trans x.2.symm)
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  refine continuous_of_continuousAt_zero (D.divisionAdd p hl) ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  have h : Tendsto (fun n : ℕ => C * ‖(p.val : ℚ_[p])‖ ^ n) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg (p.val : ℚ_[p])) Padic.norm_p_lt_one
    simpa using ht.const_mul C
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  have hev : ∀ᶠ v : Tate p X in 𝓝 0, v n = 0 :=
    (Tate.continuous_iff.mp (continuous_id (X := Tate p X)) n).continuousAt
      (x := 0) |>.eventually (p := (· = 0)) (by simp [nhds_discrete])
  filter_upwards [hev] with v hv
  rw [dist_zero_right]
  change ‖D.division p v‖ < ε
  refine lt_of_le_of_lt ?_ hn
  simpa using hC ⟨(v,n), hv⟩

theorem division_smul (z : ℤ_[p]) (v : Tate p X) :
    D.division p (z • v) = (z : ℚ_[p]) • D.division p v := by
  induction z using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    exact isClosed_eq
      ((D.continuous_division p hl).comp (continuous_id.smul continuous_const))
      (continuous_subtype_val.smul continuous_const)
  | ih n =>
    rw [Nat.cast_smul_eq_nsmul, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
    exact map_nsmul (D.divisionAdd p hl) n v

section Naturality

variable {A' X' B' : Type} [AddCommGroup A'] [AddCommGroup X'] [NormedAddCommGroup B']
  [NormedSpace ℚ_[p] B'] [CompleteSpace B']
  (D' : TangentReading A' X' B')
  (f : A →+ A') (g : X →+ X') (b : B → B')
  (c : Continuous b)
  (hπ : ∀ x, D'.π (f x) = g (D.π x))
  (hδ : ∀ x, D.π x = 0 → D'.δ (f x) = b (D.δ x))
  (hb : ∀ H ∈ D.bdd ℕ, f ∘ H ∈ D'.bdd _)

include g c hπ hδ hb

omit hl in
theorem anchored_naturality {a : A} {H} (hH : H ∈ D.bdd _) (ht : D.Tower p a H) :
    D'.anchored p (f a) (f ∘ H) = b (D.anchored p a H) := by
  have ht' : D'.Tower p (f a) (f ∘ H) :=
    ⟨by rw [comp_apply, hπ, hπ, ht.start],
     fun n => by rw [comp_apply, comp_apply, hπ, hπ, ← map_nsmul, ht.step]⟩
  refine tendsto_nhds_unique
    ((D'.tendsto_anchored p (hb H hH) ht').congr ?_)
    (c.continuousAt.tendsto.comp (D.tendsto_anchored p hH ht))
  intro n
  rw [comp_apply, comp_apply, ← map_nsmul, ← map_sub, hδ _ (ht.proj_eq _)]

theorem division_naturality (hl' : D'.HasLifts p) (v : Tate p X) :
    D'.division p (Tate.map g v) = b (D.division p v) := by
  obtain ⟨H,hH,hv⟩ := D.exists_lift p hl v
  have hv' n : D'.π ((f ∘ H) n) = Tate.map g v n := by
    rw [comp_apply, hπ, hv, Tate.map_apply]
  refine tendsto_nhds_unique
    ((D'.tendsto_division p hl' _ (hb H hH) hv').congr ?_)
    (c.continuousAt.tendsto.comp (D.tendsto_division p hl _ hH hv))
  intro n
  rw [comp_apply, comp_apply, ← map_nsmul, ← map_neg]
  exact hδ _ (by rw [map_neg, map_nsmul, hv, Tate.pow_smul, neg_zero])

end Naturality
end TangentReading
end BSD.P4.Periods

end OAI.NumberTheory.BirchSwinnertonDyer
