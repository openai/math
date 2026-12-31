module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs

/-!
# Nonstandard estimates on weighted operators

* Testing on finite (internal) inputs.
* Duality, adjoint, change of weight.
* Schur and block estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Filter
open scoped Topology ComplexConjugate

open Micro Ultra

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop}

/-! ## Uniformization -/

section
variable {ι : Hy (Type*)} [Testable ι] [rel : GRel R b]
include rel

theorem Micro.Testable.uniformOn (s : [UIdx] → ι → Prop) (f g : [UIdx] → ι → ℝ)
    (h : ∀ i : ([UIdx] → ι), Ev (s i) → R (f i) (g i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s i → |f i| ≤ C * |g i|) := by
  rcases Testable.cases' (ι := ι) with hι | hι
  · obtain ⟨C, hC, hc, h⟩ := GRel.uniform s f g h
    exact ⟨C, hC, hc.mono fun hc => hc.le, h⟩
  · exact ⟨0, GRel.zero, .of_forall le_rfl, hι.mono fun _ i => isEmptyElim i⟩

theorem Micro.Testable.uniformOn_const (s : [UIdx] → ι → Prop) (f : [UIdx] → ι → ℝ) (c : Hy ℝ)
    (h : ∀ i : ([UIdx] → ι), Ev (s i) → R (f i) c) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s i → |f i| ≤ C) := by
  obtain ⟨d, hd, hd', h⟩ := uniformOn s f (fun _ => c) h
  exact ⟨_, GRel.scale hd c, hd'.mono fun hd => mul_nonneg hd (abs_nonneg _), h⟩

theorem Micro.Testable.uniformOn_mul (s : [UIdx] → ι → Prop) (f g : [UIdx] → ι → ℝ) (c : Hy ℝ)
    (h : ∀ i : ([UIdx] → ι), Ev (s i) → R (f i) (c * g i))
    (hg : Ev (∀ i, s i → 0 ≤ g i)) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s i → f i ≤ C * g i) := by
  obtain ⟨d, hd, hd', h⟩ := uniformOn s f (fun i => c * g i) h
  refine ⟨_, GRel.scale hd c, hd'.mono fun hd => mul_nonneg hd (abs_nonneg _), ?_⟩
  filter_upwards [h, hg] with _ h hg
  intro i hi
  simpa only [abs_mul, abs_of_nonneg (hg i hi), mul_assoc] using (le_abs_self _).trans (h i hi)

namespace Ultra.EvValid

variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  {p : Family (Gauge E)}

theorem uniformOn (hp : EvValid p) (s : Family (ι → Prop)) (x : Family (ι → E))
    (r : Family (ι → ℝ))
    (h : ∀ i : Family ι, Ev (s i) → GBound R p (x i) (r i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s i → p (x i) (C * |r i|)) := by
  rcases Testable.cases' (ι := ι) with hι | hι
  · obtain ⟨C, hC, hc, h⟩ := hp.uniform s x r h
    exact ⟨C, hC, hc.mono fun hc => hc.le, h⟩
  · exact ⟨0, GRel.zero, .of_forall le_rfl, hι.mono fun _ i => isEmptyElim i⟩

theorem uniformOn_mul (hp : EvValid p) (s : Family (ι → Prop)) (x : Family (ι → E))
    (r : Family (ι → ℝ)) (c : Hy ℝ)
    (h : ∀ i : Family ι, Ev (s i) → GBound R p (x i) (c * r i))
    (hr : Ev (∀ i, s i → 0 ≤ r i)) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s i → p (x i) (C * r i)) := by
  obtain ⟨d, hd, hd', h⟩ := hp.uniformOn s x (fun i => c * r i) h
  refine ⟨_, GRel.scale hd c, hd'.mono fun hd => mul_nonneg hd (abs_nonneg _), ?_⟩
  filter_upwards [h, hr] with _ h hr
  intro i hi
  simpa only [abs_mul, abs_of_nonneg (hr i hi), mul_assoc] using h i hi

theorem uniformMulAbs (hp : EvValid p) (x : Family (ι → E))
    (r : Family (ι → ℝ)) (c : Hy ℝ)
    (h : ∀ i : Family ι, GBound R p (x i) (c * r i)) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ i, p (x i) (C * |r i|)) := by
  obtain ⟨d, hd, hd', h⟩ := hp.uniformOn (fun _ => True) x (fun i => c * r i) (fun i _ => h i)
  exact ⟨_, GRel.scale hd c, hd'.mono fun hd => mul_nonneg hd (abs_nonneg _),
    h.mono fun h i => by simpa only [abs_mul, mul_assoc] using h i trivial⟩
end Ultra.EvValid

end
end

namespace Micro
open scoped FilterAll

open Ultra Filter
open scoped ComplexConjugate

variable {I J K L : Hy Type}
  {w w' : [UIdx] → Wt I} {z z' : [UIdx] → Wt J}
  {x : [UIdx] → Arr I} {T S : [UIdx] → Op I J}
  {r s c d : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

/-! ## Duality -/

section
variable {y : [UIdx] → Arr I}

private theorem rel_of_le [GRel R b] {a : Hy ℂ}
    (h : Ev (‖a‖ ≤ s)) (hs : R s r) : R ‖a‖ r :=
  GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _)) h)) hs

theorem RBall.pair [GRel R b] (hx : RBall R w⁻¹ x r) (hy : OBall b w y s) :
    R ‖pair x y‖ (r * s) :=
  let ⟨_, hx, hr⟩ := hx
  let ⟨_, hy, hs⟩ := hy
  rel_of_le (filter_all _i => (¡hx).pair_le ¡hy) (GRel.mul_left hr hs)

theorem RBall.pair_right [GRel R b] (hx : OBall b w⁻¹ x r) (hy : RBall R w y s) :
    R ‖Micro.pair x y‖ (r * s) :=
  let ⟨_, hx, hr⟩ := hx
  let ⟨_, hy, hs⟩ := hy
  rel_of_le (filter_all _i => (¡hx).pair_le ¡hy) (GRel.mul_right hr hs)

theorem RBall.pair_one [GRel R b] (hx : RBall R 1 x r) (hy : OBall b 1 y s) :
    R ‖Micro.pair x y‖ (r * s) :=
  RBall.pair (by simpa only [inv_one] using hx) hy

/-- Test the weighted bound on all internal finite-support dual inputs. -/
theorem RBall.of_dual [GRel R b]
    (h : ∀ y : ([UIdx] → Arr I), Ev (FinSupp y) → Ev (Ball w⁻¹ y 1) → R ‖Micro.pair y x‖ r) :
    RBall R w x r := by
  obtain ⟨c, hc, _, h⟩ := Testable.uniformOn_const
    (fun y => FinSupp y ∧ Ball w⁻¹ y 1) (fun y => ‖Micro.pair y x‖) r
    fun y hy => h y (hy.mono And.left) (hy.mono And.right)
  exact ⟨c, h.mono fun h => Ball.of_dual fun y hy uy => (le_abs_self _).trans (h y ⟨hy, uy⟩), hc⟩

theorem rBall_iff_dual [GRel R b] :
    RBall R w x r ↔
      ∀ y : ([UIdx] → Arr I), Ev (FinSupp y) → Ev (Ball w⁻¹ y 1) → R ‖pair y x‖ r :=
  ⟨fun hx _ _ hy => by simpa only [one_mul] using RBall.pair_right (.of_ball hy) hx, RBall.of_dual⟩

theorem RBall.shift (hx : RBall R w x r) (w' : [UIdx] → Wt I) :
    RBall R w' (weightOp (w / w') x) r :=
  let ⟨_, hx, hr⟩ := hx
  ⟨_, filter_all _i => (¡hx).shift _, hr⟩

theorem rBall_weightOp_iff : RBall R w (weightOp w' x) r ↔ RBall R (w * w') x r := by
  change (∃ s : Hy ℝ, Ev (Ball _ _ s) ∧ _) ↔ (∃ s : Hy ℝ, Ev (Ball _ _ s) ∧ _)
  simp only [ball_weightOp_iff]

theorem RBall.weight (hx : RBall R w x r) :
    RBall R 1 (weightOp w x) r :=
  rBall_weightOp_iff.mpr (by simpa only [one_mul] using hx)

theorem RBall.wpair [GRel R b] (hx : RBall R w x r) (hy : OBall b w y s) :
    R ‖wpair w x y‖ (r * s) :=
  hx.weight.pair_one hy.weight

end

/-! ### Unit-cost contractions -/

theorem RBall.mapBall {y : [UIdx] → Arr J} (hx : RBall R w x r)
    (h : Ev (∀ a, Ball w x a → Ball z y a)) :
    RBall R z y r :=
  GBound.map hx h

theorem RBall.proj (hx : RBall R w x r) (s : [UIdx] → Set I) :
    RBall R w (projOp s x) r :=
  hx.mapBall (.of_forall fun _ h => h.proj _)

theorem RBall.part (hx : RBall R w x r) (p : [UIdx] → I → J) (j : [UIdx] → J) :
    RBall R w (partOp p j x) r :=
  hx.proj _

theorem RBall.star (hx : RBall R w x r) :
    RBall R w (star x) r :=
  hx.mapBall (.of_forall fun _ h => h.star)

theorem oBall_unit (w : [UIdx] → Wt I) (i : [UIdx] → I) :
    OBall b w (unit i) (w i) :=
  .of_ball (.of_forall (ball_unit _ _))

theorem oBd_id (w : [UIdx] → Wt I) : OBd b w w LinearMap.id 1 :=
  .of_ball (.of_forall Bd.id)

theorem oBd_projOp (w : [UIdx] → Wt I) (s : [UIdx] → Set I) :
    OBd b w w (projOp s) 1 :=
  .of_ball (.of_forall (bd_projOp w s))

theorem oBd_weightOp (w w' : [UIdx] → Wt I) :
    OBd b (w' * w) w' (weightOp w) 1 :=
  .of_ball (.of_forall (bd_weightOp _ _))

theorem oBd_reindex (w : [UIdx] → Wt I) {f : [UIdx] → J → I}
    (hf : Ev (Function.Injective f)) :
    OBd b w (w.pull f) (reindexOp f) 1 :=
  .of_ball (hf.mono fun h => bd_reindex _ h)

theorem RBall.reindex (hx : RBall R w x r) {f : [UIdx] → J → I}
    (hf : Ev (Function.Injective f)) :
    RBall R (w.pull f) (reindexOp f x) r :=
  hx.mapBall (hf.mono fun h _ hx => hx.reindex h)

theorem RBall.wmono_ev (hx : RBall R w x r) (h : Ev (w' ≤ w)) :
    RBall R w' x r :=
  hx.mapBall (h.mono fun h _ hx => hx.wmono h)

theorem RBd.mapBd {u : [UIdx] → Wt K} {v : [UIdx] → Wt L} {U : [UIdx] → Op K L}
    (hT : RBd R w z T c)
    (h : Ev (∀ a, Bd w z T a → Bd u v U a)) :
    RBd R u v U c :=
  GBound.map hT h

theorem RBd.wmono_ev (hT : RBd R w z T c)
    (hw : Ev (w ≤ w')) (hz : Ev (z' ≤ z)) :
    RBd R w' z' T c :=
  hT.mapBd (filter_all _i => fun _ h => h.wmono ¡hw ¡hz)

theorem rBd_weightOp_comp_iff :
    RBd R w z (weightOp z' ∘ₗ T) c ↔ RBd R w (z * z') T c := by
  change (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _) ↔ (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _)
  simp only [bd_weightOp_comp_iff]

theorem rBd_comp_weightOp_iff :
    RBd R w z (T ∘ₗ weightOp w') c ↔ RBd R (w / w') z T c := by
  change (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _) ↔ (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _)
  simp only [bd_comp_weightOp_iff]

theorem rBd_normalizeOp_iff :
    RBd R 1 1 (normalizeOp w z T) c ↔ RBd R w z T c := by
  change (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _) ↔ (∃ s : Hy ℝ, Ev (Bd _ _ _ s) ∧ _)
  simp only [bd_normalizeOp_iff]

/-! ## Finite tests -/

theorem RBd.adj (hT : RBd R w z T c) : RBd R z⁻¹ w⁻¹ (adj T) c :=
  hT.mapBd (.of_forall fun _ h => h.adj)

theorem RBd.wadj (hT : RBd R w z T c) : RBd R z w (wadj w z T) c :=
  hT.mapBd (.of_forall fun _ h => h.wadj)

/-- Test bound up to losses. Unlike `RBd`, only deals with the matrix coefficients. -/
def RTestBd (R : Hy ℝ → Hy ℝ → Prop) (w : [UIdx] → Wt I) (z : [UIdx] → Wt J)
    (T : [UIdx] → Op I J) (c : Hy ℝ) : Prop :=
  ∃ d : Hy ℝ, Ev (TestBd w z T d) ∧ R d c

theorem RBd.test (hT : RBd R w z T c) : RTestBd R w z T c :=
  let ⟨_, hT, hc⟩ := hT
  ⟨_, filter_all _i => (¡hT).test, hc⟩

theorem RTestBd.bd (h : RTestBd R w z T c) (hT : Ev (ByRows w T)) : RBd R w z T c :=
  let ⟨_, h, hc⟩ := h
  ⟨_, filter_all _i => (¡h).bd ¡hT, hc⟩

theorem rBd_liftK_iff : RBd R w z (liftK (mat T)) c ↔ RTestBd R w z T c := by
  change (∃ d : Hy ℝ, Ev (Bd _ _ _ d) ∧ _) ↔ _
  simp only [bd_liftK_mat_iff, RTestBd]

theorem rBd_adj_iff : RBd R z⁻¹ w⁻¹ (adj T) c ↔ RTestBd R w z T c := by
  change (∃ d : Hy ℝ, Ev (Bd _ _ _ d) ∧ _) ↔ _
  simp only [bd_adj_iff, RTestBd]

theorem rBd_test_iff (hT : Ev (ByRows w T)) : RBd R w z T c ↔ RTestBd R w z T c :=
  ⟨RBd.test, fun h => h.bd hT⟩

theorem RBd.of_adj (hT : Ev (ByRows w T)) (h : RBd R z⁻¹ w⁻¹ (Micro.adj T) c) :
    RBd R w z T c :=
  (rBd_adj_iff.mp h).bd hT

theorem RTestBd.adj (h : RTestBd R w z T c) : RBd R z⁻¹ w⁻¹ (adj T) c :=
  rBd_adj_iff.mpr h

theorem RTestBd.congr (h : RTestBd R w z T c) (hs : Ev (∀ j i, mat T j i = mat S j i)) :
    RTestBd R w z S c :=
  let ⟨_, h, hc⟩ := h
  ⟨_, filter_all _i => (¡h).congr ¡hs, hc⟩

theorem RBd.congr_mat (h : RBd R w z T c) (hS : Ev (ByRows w S))
    (hs : Ev (∀ j i, mat T j i = mat S j i)) :
    RBd R w z S c :=
  (h.test.congr hs).bd hS

section
variable [rel : GRel R b]
include rel

theorem RTestBd.trans (hT : RTestBd R w z T c) (h : c ≲[b] d) :
    RTestBd R w z T d :=
  rBd_adj_iff.mp (hT.adj.trans h)

theorem RTestBd.trans_base (hT : RTestBd R w z T c) (h : c ≲ d) :
    RTestBd R w z T d :=
  hT.trans (b.of_bound h)

theorem RTestBd.ap (hT : RTestBd R w z T c)
    (hx : Ev (FinSupp x)) (ux : OBall b w x r) :
    RBall R z (T x) (c * r) :=
  let ⟨d, hT, hc⟩ := hT
  let ⟨s, ux, hr⟩ := ux
  ⟨d * s, filter_all _i => (¡hT).ap ¡hx ¡ux, GRel.mul_left hc hr⟩

theorem RTestBd.ap_one (hT : RTestBd R w z T c)
    (hx : Ev (FinSupp x)) (ux : OBall b w x 1) :
    RBall R z (T x) c := by
  simpa only [mul_one] using hT.ap hx ux

theorem RTestBd.of_test
    (h : ∀ x : ([UIdx] → Arr I), Ev (FinSupp x) → Ev (Ball w x 1) → RBall R z (T x) c) :
    RTestBd R w z T c := by
  obtain ⟨_, hc, _, h⟩ := (wg_evValid z).uniform_const
    (fun x => FinSupp x ∧ Ball w x 1) (fun x => T x) c
    fun x hx => h x (hx.mono And.left) (hx.mono And.right)
  exact ⟨_, h.mono (fun h x hx ux => h x ⟨hx, ux⟩), hc⟩

theorem RBd.of_test (hT : Ev (ByRows w T))
    (h : ∀ x : ([UIdx] → Arr I), Ev (FinSupp x) → Ev (Ball w x 1) → RBall R z (T x) c) :
    RBd R w z T c :=
  (RTestBd.of_test h).bd hT

theorem RTestBd.of_pair
    (h : ∀ x : ([UIdx] → Arr I), ∀ y : ([UIdx] → Arr J),
      Ev (FinSupp x) → Ev (FinSupp y) → Ev (Ball w x 1) → Ev (Ball z⁻¹ y 1) →
      R ‖pair y (T x)‖ c) :
    RTestBd R w z T c :=
  .of_test fun x hx ux => .of_dual fun y hy => h x y hx hy ux

theorem RBd.of_pair (hT : Ev (ByRows w T))
    (h : ∀ x : ([UIdx] → Arr I), ∀ y : ([UIdx] → Arr J),
      Ev (FinSupp x) → Ev (FinSupp y) → Ev (Ball w x 1) → Ev (Ball z⁻¹ y 1) →
      R ‖pair y (T x)‖ c) :
    RBd R w z T c :=
  (RTestBd.of_pair h).bd hT

theorem RTestBd.mat_le (h : RTestBd R w z T c) (j : [UIdx] → J) (i : [UIdx] → I) :
    R (z j * ‖mat T j i‖) (c * w i) :=
  (h.ap (.of_forall (FinSupp.unit i)) (oBall_unit w i)).coord j

theorem RBd.mat_le (h : RBd R w z T c) (j : [UIdx] → J) (i : [UIdx] → I) :
    R (z j * ‖mat T j i‖) (c * w i) :=
  h.test.mat_le j i

theorem rBd_diagOp [Testable I] {a : [UIdx] → Arr I}
    (h : ∀ i : ([UIdx] → I), R (w' i * ‖a i‖) (c * w i)) :
    RBd R w w' (diagOp a) c := by
  obtain ⟨d, hd, hd', h⟩ := Testable.uniform_mul (fun i => w' i * ‖a i‖) (fun i => w i) c h
    (.of_forall w.nonneg)
  exact ⟨d, filter_all _i => bd_diagOp ¡hd' ¡h, hd⟩

theorem rBd_diagOp_iff [Testable I] {a : [UIdx] → Arr I} :
    RBd R w w' (diagOp a) c ↔ ∀ i : ([UIdx] → I), R (w' i * ‖a i‖) (c * w i) :=
  ⟨fun h i => by simpa [mat_diagOp] using h.mat_le i i, rBd_diagOp⟩

end

section
variable [Testable I] [Testable J] [rel : GRel R b]
include rel

private theorem change_uniform
    (h : ∀ j : ([UIdx] → J), ∀ i : ([UIdx] → I), Ev (mat T j i ≠ 0) →
      R (z' j / z j) (d * (w' i / w i))) :
    ∃ d' : Hy ℝ, R d' d ∧
      Ev (∀ c, TestBd w z T c → TestBd w' z' T (c * d')) := by
  obtain ⟨d', hd, hd', h⟩ := Testable.uniformOn_mul
    (fun p : J × I => mat T p.1 p.2 ≠ 0)
    (fun p => z' p.1 / z p.1) (fun p => w' p.2 / w p.2) d (fun p => h p.1 p.2)
    (.of_forall fun _ _ => div_nonneg (w'.nonneg _) (w.nonneg _))
  exact ⟨_, hd, filter_all _i => fun _ ht => ht.change ¡hd' fun j i => (¡h) (j,i)⟩

theorem RTestBd.change_mul (ht : RTestBd R w z T c)
    (h : ∀ j : ([UIdx] → J), ∀ i : ([UIdx] → I), Ev (mat T j i ≠ 0) →
      z' j / z j ≲[b] d * (w' i / w i)) :
    RTestBd R w' z' T (c * d) :=
  let ⟨c', ht, hc⟩ := ht
  let ⟨d', hd, h⟩ := change_uniform h
  ⟨c'*d', filter_all _i => (¡h) _ ¡ht, GRel.mul_left hc hd⟩

theorem RTestBd.change_mul_right (ht : RTestBd b.Bound w z T c)
    (h : ∀ j : ([UIdx] → J), ∀ i : ([UIdx] → I), Ev (mat T j i ≠ 0) →
      R (z' j / z j) (d * (w' i / w i))) :
    RTestBd R w' z' T (c * d) :=
  let ⟨c', ht, hc⟩ := ht
  let ⟨d', hd, h⟩ := change_uniform h
  ⟨c'*d', filter_all _i => (¡h) _ ¡ht, GRel.mul_right hc hd⟩

theorem RTestBd.change (ht : RTestBd R w z T c)
    (h : ∀ j : ([UIdx] → J), ∀ i : ([UIdx] → I), Ev (mat T j i ≠ 0) →
      z' j / z j ≲[b] w' i / w i) :
    RTestBd R w' z' T c := by
  have h' : RTestBd R w' z' T (c * 1) :=
    ht.change_mul fun j i hi => by simpa only [one_mul] using h j i hi
  simpa only [mul_one] using h'

end

/-! ## Blocks -/

theorem RBall.parts (hx : RBall R w x r) (p : Family (I → J)) :
    RBall R 1 (fun j => ↑(wnorm w (partOp p j x))) r :=
  hx.mapBall (.of_forall fun _ h => h.parts p)

theorem rBall_iff_parts (p : Family (I → J)) :
    RBall R w x r ↔ Ev (∀ j, Fits w (partOp p j x)) ∧
      RBall R 1 (fun j => ↑(wnorm w (partOp p j x))) r :=
  ⟨fun hx => ⟨hx.fits.mono (fun h => h.part p), hx.parts p⟩,
    fun ⟨h, hb⟩ => hb.mapBall (h.mono fun h _ => Ball.of_parts fun j => (h j).self)⟩

section
variable [Testable J] [rel : GRel R b] {p : Family (I → J)} {a : Family (J → ℝ)}
include rel

private theorem part_dom
    (h : ∀ j : Family J, RBall R w (partOp p j x) (c * a j)) :
    Ev (∀ j, Fits w (partOp p j x)) ∧
    ∀ j : Family J, R ((1 : Wt J) j * ‖(↑(wnorm w (partOp p j x)) : ℂ)‖)
      (c * ((1 : Wt J) j * ‖(↑(a j) : ℂ)‖)) := by
  refine ⟨Testable.ev_all (fun j => (h j).fits), fun j => ?_⟩
  simpa [abs_of_nonneg (wnorm_nonneg ..)] using
    GRel.post (h j).norm ((Budget.Bound.refl c).mul (b.of_bound (abs_same (a j)).2))

theorem RBall.of_parts_mul
    (h : ∀ j : Family J, RBall R w (partOp p j x) (c * a j))
    (ha : OBall b 1 (fun j => ↑(a j)) r) :
    RBall R w x (c * r) :=
  (rBall_iff_parts p).mpr ⟨(part_dom h).1, ha.dom_mul_left (part_dom h).2⟩

theorem RBall.of_parts_right_mul
    (h : ∀ j : Family J, OBall b w (partOp p j x) (c * a j))
    (ha : RBall R 1 (fun j => ↑(a j)) r) :
    RBall R w x (c * r) :=
  (rBall_iff_parts p).mpr ⟨(part_dom h).1, ha.dom_mul (part_dom h).2⟩

theorem RBall.of_parts
    (h : ∀ j : Family J, RBall R w (partOp p j x) (a j))
    (ha : OBall b 1 (fun j => ↑(a j)) r) :
    RBall R w x r := by
  simpa only [one_mul] using RBall.of_parts_mul (p := p) (c := 1)
    (fun j => by simpa only [one_mul] using h j) ha

theorem RBall.of_parts_right
    (h : ∀ j : Family J, OBall b w (partOp p j x) (a j))
    (ha : RBall R 1 (fun j => ↑(a j)) r) :
    RBall R w x r := by
  simpa only [one_mul] using RBall.of_parts_right_mul (p := p) (c := 1)
    (fun j => by simpa only [one_mul] using h j) ha

end

/-! ### Fiber -/

theorem RBall.inj (hx : RBall R w x r) (k : Family K) :
    RBall R w.fiber (inj k x) r :=
  hx.mapBall (.of_forall fun _ h => h.inj k)

theorem RBall.pr {x : Family (Arr (I × K))} (hx : RBall R w.fiber x r) (k : Family K) :
    RBall R w (pr k x) r :=
  hx.mapBall (.of_forall fun _ h => h.pr k)

theorem oBd_pr (w : Family (Wt I)) (k : Family K) :
    OBd b w.fiber w (pr k) 1 :=
  .of_ball (.of_forall (bd_pr w k))

theorem oBd_inj (w : Family (Wt I)) (k : Family K) :
    OBd b w w.fiber (inj k) 1 :=
  .of_ball (.of_forall (bd_inj w k))

theorem RBd.entry {T : Family (Op (I × K) (J × L))}
    (h : RBd R w.fiber z.fiber T c) (l : Family L) (k : Family K) :
    RBd R w z (entry T l k) c :=
  h.mapBd (.of_forall fun _ h => h.entry l k)

/-! #### Fixed finite fiber -/

section
variable {A B : Type} [Finite A] [Finite B] [rel : GRel R b]
include rel

theorem RBall.of_pr {x : Family (Arr (I × A))}
    (h : ∀ a : A, RBall R w (Micro.pr a x) r) :
    RBall R w.fiber x r := by
  let := Fintype.ofFinite A
  simpa only [sum_inj_pr] using
    RBall.sum (t := Finset.univ) (fun a _ => (h a).inj a)

theorem rBall_fiber_iff {x : Family (Arr (I × A))} :
    RBall R w.fiber x r ↔ ∀ a : A, RBall R w (pr a x) r :=
  ⟨fun h a => h.pr a, RBall.of_pr⟩

theorem RBd.of_entry {T : Family (Op (I × A) (J × B))}
    (h : ∀ (j : B) (i : A), RBd R w z (Micro.entry T j i) c) :
    RBd R w.fiber z.fiber T c := by
  let := Fintype.ofFinite A
  refine .of_ap_one fun x hx => .of_pr fun j => ?_
  simp only [pr_eq_sum_entry]
  exact RBall.sum fun i _ => (h j i).ap_one (hx.pr i)

theorem rBd_fiber_iff {T : Family (Op (I × A) (J × B))} :
    RBd R w.fiber z.fiber T c ↔ ∀ (j : B) (i : A), RBd R w z (entry T j i) c :=
  ⟨fun h j i => h.entry j i, RBd.of_entry⟩

omit [Finite A] in
theorem rBd_block_iff [Fintype A] {F : Family (B → A → Op I J)} :
    RBd R w.fiber z.fiber (block F) c ↔ ∀ (j : B) (i : A), RBd R w z (F j i) c := by
  simp only [rBd_fiber_iff, entry_block]

omit [Finite A] in
theorem rBd_mmulOp_iff [Testable I] [Fintype A] {M : Family (I → Matrix B A ℂ)} :
    RBd R w.fiber w'.fiber (mmulOp M) c ↔
      ∀ (j : B) (i : A) (k : Family I), R (w' k * ‖M k j i‖) (c * w k) := by
  simp only [rBd_fiber_iff, entry_mmulOp, rBd_diagOp_iff]

end

/-! #### Secondary blocks -/

section
variable {P Q : Hy Type}

theorem RBall.bpr {x : Family (Arr (I × P × K))} (hx : RBall R w.fiber x r) (i : Family P) :
    RBall R w.fiber (bpr i x) r :=
  hx.mapBall (.of_forall fun _ h => h.bpr i)

theorem RBall.binj {x : Family (Arr (I × K))} (hx : RBall R w.fiber x r) (i : Family P) :
    RBall R w.fiber (binj i x) r :=
  hx.mapBall (.of_forall fun _ h => h.binj i)

theorem RBd.bentry {T : Family (Op (I × P × K) (J × Q × L))}
    (h : RBd R w.fiber z.fiber T c) (j : Family Q) (i : Family P) :
    RBd R w.fiber z.fiber (bentry T j i) c :=
  h.mapBd (.of_forall fun _ h => h.bentry j i)

variable {A B : Type} [Finite A] [Finite B] [rel : GRel R b]
include rel

theorem RBall.of_bpr {x : Family (Arr (I × A × K))}
    (h : ∀ i : A, RBall R w.fiber (Micro.bpr i x) r) :
    RBall R w.fiber x r := by
  let := Fintype.ofFinite A
  simpa only [sum_binj_bpr] using
    RBall.sum (t := Finset.univ) (fun i _ => (h i).binj i)

theorem RBd.of_bentry {T : Family (Op (I × A × K) (J × B × L))}
    (h : ∀ (j : B) (i : A), RBd R w.fiber z.fiber (Micro.bentry T j i) c) :
    RBd R w.fiber z.fiber T c := by
  let := Fintype.ofFinite A
  refine .of_ap_one fun x hx => .of_bpr fun j => ?_
  simp only [bpr_eq_sum_bentry]
  exact RBall.sum fun i _ => (h j i).ap_one (hx.bpr i)

theorem rBd_bentry_iff {T : Family (Op (I × A × K) (J × B × L))} :
    RBd R w.fiber z.fiber T c ↔
      ∀ (j : B) (i : A), RBd R w.fiber z.fiber (bentry T j i) c :=
  ⟨fun h j i => h.bentry j i, RBd.of_bentry⟩

omit [Finite A] in
theorem rBd_bblock_iff [Fintype A] {F : Family (B → A → Op (I × K) (J × L))} :
    RBd R w.fiber z.fiber (bblock F) c ↔
      ∀ (j : B) (i : A), RBd R w.fiber z.fiber (F j i) c := by
  simp only [rBd_bentry_iff, bentry_bblock]

end

/-! ## Schur -/

/-- Schur bound on absolute values. -/
def RSchur (R : Hy ℝ → Hy ℝ → Prop) (m : Family (J → I → ℝ)) (c : Hy ℝ) : Prop :=
  ∃ d : Hy ℝ, Ev (Schur (fun j i => |m j i|) d) ∧ R d c

abbrev OSchur (b : Budget) := RSchur (I := I) (J := J) b.Bound

section
variable {m n : Family (J → I → ℝ)}

theorem rSchur_iff : RSchur R m c ↔ RBd R 1 1 (liftK fun j i => ↑|m j i|) c := by
  change (∃ d : Hy ℝ, Ev (Schur _ d) ∧ _) ↔ (∃ d : Hy ℝ, Ev (Bd _ _ _ d) ∧ _)
  simp only [schur_iff (fun _ _ => abs_nonneg _)]

namespace RSchur

theorem mk_pos {d : Hy ℝ} (h : Ev (Schur m d)) (hc : R d c) :
    RSchur R m c :=
  ⟨_, h.mono (fun h => h.of_le (fun _ _ => abs_nonneg _)
    (fun j i => (abs_of_nonneg (h.pos j i)).le)), hc⟩

theorem of_pos (h : Ev (Schur m c)) : OSchur b m c :=
  mk_pos h (.refl _)

theorem of_abs (h : Ev (Schur (fun j i => |m j i|) c)) : OSchur b m c :=
  ⟨_, h, .refl _⟩

theorem flip (h : RSchur R m c) : RSchur R (fun i j => m j i) c :=
  let ⟨_, h, hc⟩ := h
  ⟨_, h.mono (fun h => h.flip), hc⟩

theorem reindex (h : RSchur R m c) {f : Family (K → I)} {g : Family (L → J)}
    (hf : Ev (Function.Injective f)) (hg : Ev (Function.Injective g)) :
    RSchur R (fun l k => m (g l) (f k)) c :=
  let ⟨_, h, hc⟩ := h
  ⟨_, filter_all _i => (¡h).reindex ¡hf ¡hg, hc⟩

variable [rel : GRel R b]
include rel

theorem trans (h : RSchur R m c) (hd : c ≲[b] d) :
    RSchur R m d :=
  let ⟨_, h, hc⟩ := h
  ⟨_, h, GRel.post hc hd⟩

theorem trans_base (h : RSchur R m c) (hd : c ≲ d) :
    RSchur R m d :=
  h.trans (b.of_bound hd)

theorem le (h : RSchur R m c) (j : Family J) (i : Family I) : R (m j i) c := by
  obtain ⟨_, h, hc⟩ := h
  exact GRel.pre (b.of_bound ((abs_same _).2.trans (.of_le (.of_forall (abs_nonneg _))
    (filter_all _k => (¡h).le j i)))) hc

theorem add (hm : RSchur R m c) (hn : RSchur R n c) :
    RSchur R (fun j i => m j i + n j i) c :=
  let ⟨_, hm, hc⟩ := hm
  let ⟨_, hn, hd⟩ := hn
  ⟨_, (filter_all _k => ((¡hm).add ¡hn).of_le (fun _ _ => abs_nonneg _)
    (fun _ _ => abs_add_le ..)), GRel.add hc hd⟩

theorem of_row_col [Testable I] [Testable J]
    (hrow : ∀ (j : Family J) (p : Family (Finset I)), R (∑ i ∈ p, |m j i|) c)
    (hcol : ∀ (i : Family I) (q : Family (Finset J)), R (∑ j ∈ q, |m j i|) c) :
    RSchur R m c := by
  obtain ⟨a, ha, ha', hrow⟩ := Testable.uniformOn_const (fun _ => True)
    (fun p : J × Finset I => ∑ i ∈ p.2, |m p.1 i|) c (fun p _ => hrow p.1 p.2)
  obtain ⟨d, hd, hd', hcol⟩ := Testable.uniformOn_const (fun _ => True)
    (fun p : I × Finset J => ∑ j ∈ p.2, |m j p.1|) c (fun p _ => hcol p.1 p.2)
  refine ⟨a+d, ?_, GRel.add ha hd⟩
  filter_upwards [ha', hd', hrow, hcol] with _ ha hd hrow hcol
  exact .of_row_col (fun _ _ => abs_nonneg _) (add_nonneg ha hd)
    (fun j p => (le_abs_self _).trans ((hrow (j,p) trivial).trans (le_add_of_nonneg_right hd)))
    (fun i q => (le_abs_self _).trans ((hcol (i,q) trivial).trans (le_add_of_nonneg_left ha)))

theorem of_sq
    (h : ∀ (p : Family (Finset I)) (q : Family (Finset J)), R (√(∑ j ∈ q, ∑ i ∈ p, (m j i)^2)) c) :
    RSchur R m c := by
  obtain ⟨d, hd, hd', h⟩ := Testable.uniformOn_const (fun _ => True)
    (fun s : Finset I × Finset J => √(∑ j ∈ s.2, ∑ i ∈ s.1, (m j i)^2)) c
    (fun s _ => h s.1 s.2)
  refine ⟨d, ?_, hd⟩
  filter_upwards [hd', h] with _ hd h
  refine .of_sq (fun _ _ => abs_nonneg _) hd (fun q p => ?_)
  simpa only [sq_abs] using (Real.sqrt_le_iff.mp ((le_abs_self _).trans (h (p,q) trivial))).2

theorem sub [∀ [UIdx], AddGroup I] {a : Family (I → ℝ)}
    (h : ∀ p : Family (Finset I), R (∑ i ∈ p, |a i|) c) :
    RSchur R (fun j i => a (j-i)) c := by
  obtain ⟨d, hd, _, h⟩ := Testable.uniformOn_const (fun _ => True)
    (fun p => ∑ i ∈ p, |a i|) c (fun p _ => h p)
  exact ⟨d, h.mono (fun h => Schur.sub (fun _ => abs_nonneg _)
    (fun p => (le_abs_self _).trans (h p trivial))), hd⟩

theorem ap_abs {a : Family (I → ℝ)} (h : RSchur R m c)
    (ha : OBall b 1 (fun i => ↑(a i)) r) :
    RBall R 1 (fun j => ↑(∑' i, |m j i| * a i)) (c * r) :=
  let ⟨c', h, hc⟩ := h
  let ⟨s, ha, hr⟩ := ha
  ⟨c' * s, filter_all _k => (¡h).ap ¡ha, GRel.mul_left hc hr⟩

theorem ap_abs_right {a : Family (I → ℝ)} (h : OSchur b m c)
    (ha : RBall R 1 (fun i => ↑(a i)) r) :
    RBall R 1 (fun j => ↑(∑' i, |m j i| * a i)) (c * r) :=
  let ⟨c', h, hc⟩ := h
  let ⟨s, ha, hr⟩ := ha
  ⟨c' * s, filter_all _k => (¡h).ap ¡ha, GRel.mul_right hc hr⟩

theorem comp_abs {m' : Family (K → J → ℝ)} (h' : RSchur R m' d) (h : OSchur b m c) :
    RSchur R (fun k i => ∑' j, |m' k j| * |m j i|) (d*c) :=
  let ⟨d', h', hd⟩ := h'
  let ⟨c', h, hc⟩ := h
  mk_pos (d := d' * c') (filter_all _k => (¡h').comp ¡h) (GRel.mul_left hd hc)

end RSchur

theorem rTestBd_of_schur_abs
    (h : RSchur R (fun j i => z j * ‖mat T j i‖ / w i) c) :
    RTestBd R w z T c := by
  obtain ⟨d, h, hc⟩ := h
  exact ⟨d, h.mono (fun h => TestBd.of_schur h
    (fun j i => (div_le_iff₀ (w.pos i)).mp (le_abs_self _))), hc⟩

variable [Testable I] [Testable J] [rel : GRel R b]
include rel

private theorem schur_dom
    (h : ∀ (j : Family J) (i : Family I), R (n j i) (d * m j i)) :
    ∃ d' : Hy ℝ, R d' d ∧ Ev (∀ c, Schur (fun j i => |m j i|) c →
      Schur (fun j i => |n j i|) (d' * c)) := by
  obtain ⟨C, hC, hc, h⟩ := Testable.uniform (fun p : J × I => n p.1 p.2)
    (fun p => d * m p.1 p.2) (fun p => h p.1 p.2)
  refine ⟨_, GRel.scale hC d, ?_⟩
  filter_upwards [hc, h] with _ hc h
  intro c hm
  exact (hm.mul (mul_nonneg hc (abs_nonneg _))).of_le
    (fun _ _ => abs_nonneg _) (fun j i => by simpa only [abs_mul, mul_assoc] using h (j,i))

theorem RSchur.dom_mul (hm : RSchur R m c)
    (h : ∀ (j : Family J) (i : Family I), n j i ≲[b] d * m j i) :
    RSchur R n (d * c) :=
  let ⟨_, hm, hc⟩ := hm
  let ⟨_, hd, h⟩ := schur_dom h
  ⟨_, filter_all _k => (¡h) _ ¡hm, GRel.mul_right hd hc⟩

theorem RSchur.dom_mul_left (hm : OSchur b m c)
    (h : ∀ (j : Family J) (i : Family I), R (n j i) (d * m j i)) :
    RSchur R n (d * c) :=
  let ⟨_, hm, hc⟩ := hm
  let ⟨_, hd, h⟩ := schur_dom h
  ⟨_, filter_all _k => (¡h) _ ¡hm, GRel.mul_left hd hc⟩

theorem RSchur.dom (hm : RSchur R m c)
    (h : ∀ (j : Family J) (i : Family I), n j i ≲[b] m j i) :
    RSchur R n c := by
  simpa only [one_mul] using hm.dom_mul (n := n) (d := 1)
    (fun j i => by simpa only [one_mul] using h j i)

theorem RTestBd.of_schur (hm : RSchur R m c)
    (h : ∀ (j : Family J) (i : Family I), z j * ‖mat T j i‖ / w i ≲[b] m j i) :
    RTestBd R w z T c :=
  rTestBd_of_schur_abs (hm.dom h)

theorem RTestBd.of_schur_mul (hm : OSchur b m c)
    (h : ∀ (j : Family J) (i : Family I), R (z j * ‖mat T j i‖ / w i) (d * m j i)) :
    RTestBd R w z T (d * c) :=
  rTestBd_of_schur_abs (hm.dom_mul_left h)

end

theorem oSchur_geometric {r : ℝ} (hr : 0 ≤ r) (h : r < 1)
    {f : Family (I → ℤ)} {g : Family (J → ℤ)}
    (hf : Ev (Function.Injective f)) (hg : Ev (Function.Injective g)) :
    OSchur b (fun j i => r ^ (g j - f i).natAbs) 1 :=
  .mk_pos (filter_all _k => Schur.geometric hr h ¡hf ¡hg) (b.of_bound (.const _))

/-- Indicator matrix of a relation. -/
def edgeMass {I J : Type} (P : J → I → Prop) (j : J) (i : I) : ℝ :=
  {i | P j i}.indicator (fun _ => 1) i

theorem rSchur_edgeMass [Testable I] [Testable J] [GRel R b] {P : Family (J → I → Prop)}
    (hrow : ∀ (j : Family J) (p : Family (Finset I)),
      Ev (∀ i ∈ p, P j i) → R p.card c)
    (hcol : ∀ (i : Family I) (q : Family (Finset J)),
      Ev (∀ j ∈ q, P j i) → R q.card c) :
    RSchur R (edgeMass P) c := by
  classical
  apply RSchur.of_row_col
  · intro j p
    simpa [edgeMass, Set.indicator_apply, apply_ite abs, ← Finset.sum_filter] using
      hrow j (p.filter (P j)) (.of_forall fun _ hi => (Finset.mem_filter.mp hi).2)
  · intro i q
    simpa [edgeMass, Set.indicator_apply, apply_ite abs, ← Finset.sum_filter] using
      hcol i (q.filter (fun j => P j i)) (.of_forall fun _ hj => (Finset.mem_filter.mp hj).2)

/-! ## Block Schur -/

section
variable {p : Family (I → K)} {q : Family (J → L)}
  {m : Family (L → K → ℝ)}

theorem RBd.tile (h : RBd R w z T c) (p : Family (I → K)) (q : Family (J → L))
    (l : Family L) (k : Family K) :
    RBd R w z (tile p q T l k) c :=
  h.mapBd (.of_forall fun _ h => h.tile p q l k)

theorem RTestBd.tile (h : RTestBd R w z T c) (p : Family (I → K)) (q : Family (J → L))
    (l : Family L) (k : Family K) :
    RTestBd R w z (tile p q T l k) c :=
  let ⟨_, h, hc⟩ := h
  ⟨_, filter_all _i => (¡h).tile p q l k, hc⟩

theorem rTestBd_tile [GRel R b] {l : Family L} {k : Family K}
    (h : ∀ (x : Family (Arr I)) (y : Family (Arr J)),
      Ev (FinSupp x) → Ev (FinSupp y) → Ev (Ball w x 1) → Ev (Ball z⁻¹ y 1) →
      Ev (partOp p k x = x) → Ev (partOp q l y = y) → R ‖pair y (T x)‖ c) :
    RTestBd R w z (tile p q T l k) c := by
  refine .of_pair fun x y hx hy ux uy => ?_
  simpa only [tile, LinearMap.comp_apply, partOp, pair_projOp] using
    h _ _ (hx.mono fun h => h.part p k) (hy.mono fun h => h.part q l)
      (ux.mono fun h => h.part p k) (uy.mono fun h => h.part q l)
      (.of_forall (part_idem ..)) (.of_forall (part_idem ..))

theorem rTestBd_uniform {α : Hy (Type*)} [Testable α] [GRel R b]
    (A : Family (α → Op I J)) (m : Family (α → ℝ)) (c : Hy ℝ)
    (h : ∀ a : Family α, RTestBd R w z (A a) (c * m a)) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ a, TestBd w z (A a) (C * |m a|)) := by
  obtain ⟨C, hC, hc, h⟩ := (opGauge_evValid z⁻¹ w⁻¹).uniformMulAbs
    (fun a => adj (A a)) m c (fun a => (h a).adj)
  exact ⟨C, hC, hc, h.mono fun h a => bd_adj_iff.mp (h a)⟩

variable [Testable K] [Testable L] [rel : GRel R b]
include rel

private theorem tiles_uniform
    (h : ∀ (l : Family L) (k : Family K), RTestBd R w z (tile p q T l k) (d * m l k)) :
    ∃ D : Hy ℝ, R D d ∧ Ev (∀ c, Schur (fun l k => |m l k|) c → TestBd w z T (D * c)) := by
  obtain ⟨D, hD, hd, h⟩ := rTestBd_uniform (fun s : L × K => tile p q T s.1 s.2)
    (fun s => m s.1 s.2) d (fun s => h s.1 s.2)
  exact ⟨D, hD, filter_all _i => fun _ hm => TestBd.of_parts (hm.mul ¡hd) (fun l k => (¡h) (l,k))⟩

theorem RTestBd.of_parts_mul (hm : OSchur b m c)
    (h : ∀ (l : Family L) (k : Family K), RTestBd R w z (Micro.tile p q T l k) (d * m l k)) :
    RTestBd R w z T (d * c) :=
  let ⟨_, hd, h⟩ := tiles_uniform h
  let ⟨_, hm, hc⟩ := hm
  ⟨_, filter_all _i => (¡h) _ ¡hm, GRel.mul_left hd hc⟩

theorem RTestBd.of_parts_mul_right (hm : RSchur R m c)
    (h : ∀ (l : Family L) (k : Family K),
      RTestBd b.Bound w z (Micro.tile p q T l k) (d * m l k)) :
    RTestBd R w z T (d * c) :=
  let ⟨_, hd, h⟩ := tiles_uniform h
  let ⟨_, hm, hc⟩ := hm
  ⟨_, filter_all _i => (¡h) _ ¡hm, GRel.mul_right hd hc⟩

theorem RTestBd.of_parts (hm : RSchur R m c)
    (h : ∀ (l : Family L) (k : Family K),
      RTestBd b.Bound w z (Micro.tile p q T l k) (m l k)) :
    RTestBd R w z T c := by
  simpa only [one_mul] using RTestBd.of_parts_mul_right (p := p) (q := q) (d := 1) (T := T) hm
    (fun l k => by simpa only [one_mul] using h l k)

theorem RBd.of_parts (hT : Ev (ByRows w T)) (hm : RSchur R m c)
    (h : ∀ (l : Family L) (k : Family K),
      RTestBd b.Bound w z (Micro.tile p q T l k) (m l k)) :
    RBd R w z T c :=
  (RTestBd.of_parts hm h).bd hT

theorem RTestBd.of_edges {P : Family (L → K → Prop)}
    (hm : OSchur b (edgeMass P) c)
    (hs : Ev (∀ j i, mat T j i ≠ 0 → P (q j) (p i)))
    (h : ∀ (l : Family L) (k : Family K), Ev (P l k) →
      RTestBd R w z (Micro.tile p q T l k) d) :
    RTestBd R w z T (d * c) := by
  refine .of_parts_mul (p := p) (q := q) hm fun l k => ?_
  by_cases hk : Ev (P l k)
  · exact (h l k hk).trans_base ⟨1, one_pos, hk.mono fun hk => by simp [edgeMass, hk]⟩
  · refine ⟨0, ?_, GRel.zero⟩
    filter_upwards [hs, ev_not.mpr hk] with _ hs hk
    exact testBd_tile_zero fun j i hj hi =>
      not_ne_iff.mp (fun hm => hk (hj ▸ hi ▸ hs j i hm))

end

/-! ## Differentiation and Sobolev weights -/

variable {n : ℕ}

private theorem common {f : Family (Fin n → Arr I)} [GRel R b]
    (hx : RBall R w x r) (hf : ∀ i : Fin n, RBall R w (f i) r) :
    ∃ a : Hy ℝ, R a r ∧ Ev (Ball w x a ∧ ∀ i, Ball w (f i) a) := by
  suffices ∀ s : Finset (Fin n), ∃ a : Hy ℝ, R a r ∧
      Ev (Ball w x a ∧ ∀ i ∈ s, Ball w (f i) a) from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, hx, ha⟩ := hx
    exact ⟨a, ha, hx.mono fun hx => ⟨hx, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨d, hi, hd⟩ := hf i
    refine ⟨a+d, GRel.add ha hd, ?_⟩
    filter_upwards [h, hi] with _ h hi
    have had := le_add_of_nonneg_right (a := a) hi.nonneg
    refine ⟨h.1.mono had, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi.mono (le_add_of_nonneg_left h.1.nonneg)
    · exact (h.2 j hj).mono had

private theorem gain_one [GRel R b] {f : Family (Fin n → Arr I)}
    (hx : RBall R w x r) (hf : ∀ i : Fin n, RBall R w (f i) r)
    (h : Ev (∀ a, Ball w x a → (∀ i, Ball w (f i) a) →
      Ball w' x (√(1+n) * a))) :
    RBall R w' x r := by
  obtain ⟨a, ha, hx⟩ := common hx hf
  exact ⟨_, filter_all _i => (¡h) _ (¡hx).1 (¡hx).2,
    GRel.pre (b.of_bound (.const_mul _ .rfl)) ha⟩

private theorem gain_sq (n : ℕ) (a : ℝ) :
    a^2 + (∑ _i : Fin n, a^2) ≤ (√(1+n) * a)^2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp [add_mul]

section
variable {w : Family (Wt (Λ n))} {x : Family (Arr (Λ n))}

theorem RBall.diffOp (hx : RBall R (w * sob 1) x r) (i : Hy (Fin n)) :
    RBall R w (diffOp i x) r :=
  hx.mapBall (.of_forall fun _ => (bd_diffOp w i).ap_same)

theorem RBall.diffOp_sob {s : Hy ℝ} (hx : RBall R (sob (s+1)) x r) (i : Hy (Fin n)) :
    RBall R (sob s) (Micro.diffOp i x) r :=
  hx.mapBall (.of_forall fun _ => (bd_diffOp_sob s i).ap_same)

theorem RBall.diffsOp_sob {s : Hy ℝ} (l : Hy (List (Fin n))) (hx : RBall R (sob (s+l.length)) x r) :
    RBall R (sob s) (diffsOp l x) r :=
  hx.mapBall (.of_forall fun _ => (bd_diffsOp_sob s l).ap_same)

theorem RBall.sob_mono {s t : Hy ℝ} (hx : RBall R (sob t) x r) (h : Ev (s ≤ t)) :
    RBall R (sob s) x r :=
  hx.wmono_ev (h.mono fun h => Micro.sob_mono h)

theorem RBall.of_diffOp [GRel R b] (hx : RBall R w x r)
    (h : ∀ i : Fin n, RBall R w (Micro.diffOp i x) r) :
    RBall R (w * sob 1) x r :=
  gain_one hx h (.of_forall fun _ hx h =>
    hx.of_diffOp h (mul_nonneg (Real.sqrt_nonneg _) hx.nonneg) (gain_sq ..))

theorem RBall.of_diffOp_sob [GRel R b] {s : Hy ℝ} (hx : RBall R (sob s) x r)
    (h : ∀ i : Fin n, RBall R (sob s) (Micro.diffOp i x) r) :
    RBall R (sob (s+1)) x r := by
  simpa only [sob_add] using hx.of_diffOp h

theorem rBall_sob_succ [GRel R b] {s : Hy ℝ} :
    RBall R (sob (s+1)) x r ↔
      RBall R (sob s) x r ∧ ∀ i : Fin n, RBall R (sob s) (diffOp i x) r :=
  ⟨fun h => ⟨h.sob_mono (.of_forall (le_add_of_nonneg_right zero_le_one)), fun i => h.diffOp_sob i⟩,
    fun h => h.1.of_diffOp_sob h.2⟩

end

section
variable {w : Family (Wt (Λ n × I))} {x : Family (Arr (Λ n × I))}

theorem RBall.vdiffOp (hx : RBall R (w * vsob 1) x r) (i : Hy (Fin n)) :
    RBall R w (vdiffOp i x) r :=
  hx.mapBall (.of_forall fun _ => (bd_vdiffOp w i).ap_same)

theorem RBall.vdiffOp_sob {s : Hy ℝ} (hx : RBall R (vsob (s+1)) x r) (i : Hy (Fin n)) :
    RBall R (vsob s) (Micro.vdiffOp i x) r :=
  hx.mapBall (.of_forall fun _ => (bd_vdiffOp_sob s i).ap_same)

theorem RBall.vdiffsOp_sob {s : Hy ℝ} (l : Hy (List (Fin n))) (hx : RBall R (vsob (s+l.length)) x r) :
    RBall R (vsob s) (vdiffsOp l x) r :=
  hx.mapBall (.of_forall fun _ => (bd_vdiffsOp_sob s l).ap_same)

theorem RBall.vsob_mono {s t : Hy ℝ} (hx : RBall R (vsob t) x r) (h : Ev (s ≤ t)) :
    RBall R (vsob s) x r :=
  hx.wmono_ev (h.mono fun h => Micro.vsob_mono h)

theorem RBall.of_vdiffOp [GRel R b] (hx : RBall R w x r)
    (h : ∀ i : Fin n, RBall R w (Micro.vdiffOp i x) r) :
    RBall R (w * vsob 1) x r :=
  gain_one hx h (.of_forall fun _ hx h =>
    hx.of_vdiffOp h (mul_nonneg (Real.sqrt_nonneg _) hx.nonneg) (gain_sq ..))

theorem RBall.of_vdiffOp_sob [GRel R b] {s : Hy ℝ} (hx : RBall R (vsob s) x r)
    (h : ∀ i : Fin n, RBall R (vsob s) (Micro.vdiffOp i x) r) :
    RBall R (vsob (s+1)) x r := by
  simpa only [vsob_add] using hx.of_vdiffOp h

theorem rBall_vsob_succ [GRel R b] {s : Hy ℝ} :
    RBall R (vsob (s+1)) x r ↔
      RBall R (vsob s) x r ∧ ∀ i : Fin n, RBall R (vsob s) (vdiffOp i x) r :=
  ⟨fun h => ⟨h.vsob_mono (.of_forall (le_add_of_nonneg_right zero_le_one)), fun i => h.vdiffOp_sob i⟩,
    fun h => h.1.of_vdiffOp_sob h.2⟩

end

/-! ## Little-oh propagated to all lower levels -/

theorem Ball.of_mid {I : Type} {x : Arr I} {w v u : Wt I} {r s : ℝ}
    (h : Ball w x r) (g : Ball v x s) (hu : ∀ i, (u i)^2 ≤ w i * v i) :
    Ball u x (√(r*s)) := by
  refine ⟨Real.sqrt_nonneg _, fun t => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg h.nonneg g.nonneg)]
  have cs := (Real.sum_mul_le_sqrt_mul_sqrt t _ _).trans
    (mul_le_mul (h.sqrt_le t) (g.sqrt_le t) (Real.sqrt_nonneg _) h.nonneg)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) cs
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

private theorem little_sqrt {a : Hy ℝ} (ha : Ev (0 ≤ a))
    (h : a ≺₀[b] r*r) : √a ≺₀[b] r := by
  rcases h with h | h
  · exact .inl (h.mono fun h => by simp [h])
  · refine .inr fun hr => h ((hr.mul hr).trans (b.of_bound ?_))
    exact ⟨1, one_pos, ha.mono fun ha => by
      change |√a * √a| ≤ 1 * |a|
      rw [Real.mul_self_sqrt ha, one_mul]⟩

theorem RBall.little_mid (h : RBall b.Little w x r) (g : OBall b w' x r)
    {u : Family (Wt I)} (hu : Ev (∀ i, (u i)^2 ≤ w i * w' i)) :
    RBall b.Little u x r :=
  let ⟨a, h, ha⟩ := h
  let ⟨d, g, hd⟩ := g
  ⟨√(a*d), filter_all _i => (¡h).of_mid ¡g ¡hu,
    little_sqrt (filter_all _i => mul_nonneg (¡h).nonneg (¡g).nonneg) (GRel.mul_left ha hd)⟩

/-- For weak-nullness at level `s`, little-oh at any one lower
level suffices. -/
theorem RBall.little_lower (p : Family (I → Λ n)) {s t u : ℝ}
    (h : RBall b.Little ((sob t).pull p) x r) (g : OBall b ((sob s).pull p) x r)
    (hu : u < s) :
    RBall b.Little ((sob u).pull p) x r := by
  let v (k : ℕ) := s + (t-s) * (1/2)^k
  have hv (k) : RBall b.Little ((sob (v k)).pull p) x r := by
    induction k with
    | zero => simpa [v] using h
    | succ k ih =>
      refine ih.little_mid g (.of_forall fun i => ?_)
      rw [Wt.pull_apply, Wt.pull_apply, Wt.pull_apply, sq,
        ← Wt.mul_apply, ← sob_add, ← Wt.mul_apply, ← sob_add,
        show v (k+1) + v (k+1) = v k + s by dsimp [v]; rw [pow_succ]; ring]
  have ht : Tendsto v atTop (nhds s) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (t-s)).const_add s
  obtain ⟨k, hk⟩ := (ht.eventually (le_mem_nhds hu)).exists
  exact (hv k).wmono_ev (.of_forall fun i => Micro.sob_mono hk (p i))

theorem RBall.little_vsob_lower {x : Family (FSeq n I)} {s t u : ℝ}
    (h : RBall b.Little (vsob t) x r) (g : OBall b (vsob s) x r) (hu : u < s) :
    RBall b.Little (vsob u) x r :=
  RBall.little_lower Prod.fst h g hu

end Micro

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
