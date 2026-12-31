module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bounds on infinite matrices

Using `Micro.Bd` (weighted ℓ² operator norm bound).
See `Matrix` for the underlying conventions (`T x`, `T ⊚ S`, `T†`).

* `MBd w z T c`: operator from weight `w` to weight `z`, bound `c`.
  `MMaps w z T`: such a bound exists. For the numeric operator norm,
  use `bdNorm w z T.run`. Pairing-adjoint and algebraic identities
  under weight compatibility.
* Coefficient topology; weak compactness. Infinite sums,
  including Neumann series.
* Nonstandard `RMB R w z T c` and `OMB b w z T c`: bound of size `R`
  (resp. big-O with budget `b`) relative to `c`.

For example, given `h : MBd z v S d` and `k : MBd w z T c`, one has
`h.mul k : MBd w v (S ⊚ T) (d * c)`. If `hx : Fits w x`,
`h.maps.mul_ap k.maps hx` gives `(S ⊚ T) x = S (T x)`.

These predicates are abbreviations (`Bd w z T.run c`, etc.); we don't
repeat the entire API. So dot notation often finds the underlying lemma
(e.g. `k.ap`). Use `k.bd` to get to that API explicitly. When rewriting,
remember `rw` typically requires the exact predicate name.

Finally, two useful general tools:
* `MBd.comm_diag`: the norm cost to commute with a diagonal frequency
  marker is bounded in terms of the bandwidth measured by that marker.
* `GraphIBP`: a weak integration-by-parts condition for an unbounded
  matrix, shown in particular for banded first-order operators. This
  lets us handle domains in commutator formulas, even for Neumann series.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Charge FilterAll
open Micro Filter
open scoped ComplexConjugate Topology

section ClassicalBounds

variable {I J K L : Type} {w w' : Wt I} {z z' : Wt J} {v : Wt K} {u : Wt L}
variable {T S : MatOp I J} {U : MatOp J K} {c d : ℝ}
variable {x : Arr I} {y : Arr J} {α : Type*}

theorem MatOp.run_rsmul (T : MatOp I J) (a : ℝ) : (a • T).run = a • T.run :=
  LinearMap.ext fun x => MatOp.smul_ap T x a

theorem MatOp.byRows (T : MatOp I J) (w : Wt I) : ByRows w T.run := T.produces.byRows

namespace MBd

theorem bd (h : MBd w z T c) : Bd w z T.run c := h

theorem maps (h : MBd w z T c) : MMaps w z T := h.bd.maps

@[charge_adjust]
theorem mono (h : MBd w z T c) (le : c ≤ d) : MBd w z T d := h.bd.mono le

theorem wmono (h : MBd w z T c) (hw : w ≤ w') (hz : z' ≤ z) : MBd w' z' T c :=
  h.bd.wmono hw hz

theorem of_test (h : TestBd w z T.run c) : MBd w z T c :=
  h.bd (T.byRows _)

theorem of_pair
    (h : ∀ x y, FinSupp x → FinSupp y → Ball w x 1 → Ball z⁻¹ y 1 → ‖pair y (T x)‖ ≤ c) :
    MBd w z T c :=
  of_test (.of_pair h)

theorem get_le (h : MBd w z T c) (j i) : z j * ‖T.get j i‖ ≤ c * w i := by
  rw [← T.mat_run]
  exact h.mat_le j i

theorem get_le' (h : MBd w z T c) (j i) : ‖T.get j i‖ ≤ c * w i / z j :=
  (le_div_iff₀' (z.pos j)).mpr (h.get_le j i)

theorem col (h : MBd w z T c) (i) : Ball z (T.col i) (c * w i) := by
  rw [← T.ap_unit]
  exact h.ap (ball_unit w i)

/-- Change of weights estimated just on the support of the matrix. -/
theorem change (h : MBd w z T c) (hd : 0 ≤ d)
    (le : ∀ j i, T.get j i ≠ 0 → z' j / z j ≤ d * (w' i / w i)) :
    MBd w' z' T (c * d) :=
  of_test (h.test.change hd (by rw [T.mat_run]; exact le))

@[charge_rule]
theorem zero : MBd w z 0 0 := by rw [MBd, MatOp.run_zero]; exact Bd.zero

@[charge_rule]
theorem add (h : MBd w z T c) (k : MBd w z S d) : MBd w z (T + S) (c + d) := by
  rw [MBd, MatOp.run_add]; exact h.bd.add k

@[charge_rule]
theorem neg (h : MBd w z T c) : MBd w z (-T) c := by
  rw [MBd, MatOp.run_neg]; exact h.bd.neg

@[charge_rule]
theorem sub (h : MBd w z T c) (k : MBd w z S d) : MBd w z (T - S) (c + d) := by
  rw [MBd, MatOp.run_sub]; exact h.bd.sub k

theorem sum {s : Finset α} {f : α → MatOp I J} {a : α → ℝ}
    (h : ∀ i ∈ s, MBd w z (f i) (a i)) :
    MBd w z (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  rw [MBd, MatOp.run_sum]; exact Bd.sum h

@[charge_rule]
theorem sum_const {s : Finset α} {f : α → MatOp I J}
    (h : ∀ i ∈ s, MBd w z (f i) c) :
    MBd w z (∑ i ∈ s, f i) (s.card * c) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum h

@[charge_rule]
theorem smul (h : MBd w z T c) (a : ℂ) : MBd w z (a • T) (‖a‖ * c) := by
  rw [MBd, MatOp.run_smul]; exact h.bd.smul a

@[charge_rule]
theorem rsmul (h : MBd w z T c) (a : ℝ) : MBd w z (a • T) (|a| * c) := by
  rw [MBd, MatOp.run_rsmul]; exact h.bd.rsmul a

@[charge_rule]
theorem one : MBd w w 1 1 := by
  rw [MBd, MatOp.run_one]; exact Bd.id

@[charge_rule]
theorem dag (h : MBd w z T c) : MBd z⁻¹ w⁻¹ (T†) c := by
  rw [MBd, MatOp.run_dag]; exact h.bd.adj

@[charge_rule low]
theorem dag_one (h : MBd 1 1 T c) : MBd 1 1 (T†) c := by
  simpa only [inv_one] using h.dag

theorem of_dag (h : MBd z⁻¹ w⁻¹ (T†) c) : MBd w z T c := by
  simpa only [inv_inv, MatOp.dag_dag] using h.dag

end MBd

theorem mbd_pack_iff {A : Op I J} :
    MBd w z (MatOp.pack A) c ↔ TestBd w z A c := by
  rw [MBd, MatOp.run_eq, MatOp.pack_get]
  exact bd_liftK_mat_iff

namespace MBd

@[charge_rule]
theorem pack {A : Op I J} (h : Bd w z A c) : MBd w z (MatOp.pack A) c :=
  mbd_pack_iff.mpr h.test

@[charge_rule]
theorem mul (h : MBd z v U d) (k : MBd w z T c) : MBd w v (U ⊚ T) (d * c) := by
  rw [MatOp.mul_eq]; exact pack (h.bd.comp k)

@[charge_rule]
theorem pow {A : MatOp I I} (h : MBd w w A c) (n : ℕ) : MBd w w (A ^ n) (c ^ n) := by
  induction n with
  | zero => rw [MatOp.pow_zero, pow_zero]; exact one
  | succ n ih => rw [MatOp.pow_succ, pow_succ']; exact h.mul ih

theorem diag {f : Arr I} (hc : 0 ≤ c) (h : ∀ i, w' i * ‖f i‖ ≤ c * w i) :
    MBd w w' (MatOp.diag f) c :=
  pack (bd_diagOp hc h)

@[charge_rule]
theorem proj (w : Wt I) (s : Set I) : MBd w w (MatOp.proj s) 1 :=
  pack (bd_projOp w s)

@[charge_rule]
theorem weight (w w' : Wt I) : MBd (w' * w) w' (MatOp.weight w) 1 :=
  pack (bd_weightOp w w')

@[charge_rule]
theorem reindex (w : Wt I) {f : J → I} (hf : Function.Injective f) :
    MBd w (w.pull f) (MatOp.reindex f) 1 :=
  pack (bd_reindex w hf)

@[charge_rule]
theorem pr (w : Wt I) (j : J) : MBd w.fiber w (MatOp.pr j) 1 :=
  pack (bd_pr w j)

@[charge_rule]
theorem inj (w : Wt I) (j : J) : MBd w w.fiber (MatOp.inj j) 1 :=
  pack (bd_inj w j)

end MBd

namespace MMaps

theorem maps (h : MMaps w z T) : Maps w z T.run := h

theorem self (h : MMaps w z T) : MBd w z T (bdNorm w z T.run) := h.maps.self

theorem wmono (h : MMaps w z T) (hw : w ≤ w') (hz : z' ≤ z) : MMaps w' z' T :=
  h.maps.wmono hw hz

theorem col (h : MMaps w z T) (i) : Fits z (T.col i) := (h.self.col i).fits

@[charge_rule]
theorem zero : MMaps w z 0 := MBd.zero.maps

@[charge_rule]
theorem add (h : MMaps w z T) (k : MMaps w z S) : MMaps w z (T + S) :=
  (h.self.add k.self).maps

@[charge_rule]
theorem neg (h : MMaps w z T) : MMaps w z (-T) := h.self.neg.maps

@[charge_rule]
theorem sub (h : MMaps w z T) (k : MMaps w z S) : MMaps w z (T - S) :=
  (h.self.sub k.self).maps

@[charge_rule]
theorem sum {s : Finset α} {f : α → MatOp I J}
    (h : ∀ i ∈ s, MMaps w z (f i)) : MMaps w z (∑ i ∈ s, f i) :=
  (MBd.sum fun i hi => (h i hi).self).maps

@[charge_rule]
theorem smul (h : MMaps w z T) (a : ℂ) : MMaps w z (a • T) := (h.self.smul a).maps

@[charge_rule]
theorem rsmul (h : MMaps w z T) (a : ℝ) : MMaps w z (a • T) := (h.self.rsmul a).maps

@[charge_rule]
theorem one : MMaps w w 1 := MBd.one.maps

@[charge_rule]
theorem dag (h : MMaps w z T) : MMaps z⁻¹ w⁻¹ (T†) := h.self.dag.maps

@[charge_rule]
theorem pack {A : Op I J} (h : Maps w z A) : MMaps w z (MatOp.pack A) :=
  (MBd.pack h.self).maps

@[charge_rule]
theorem mul (h : MMaps z v U) (k : MMaps w z T) : MMaps w v (U ⊚ T) :=
  (h.self.mul k.self).maps

@[charge_rule]
theorem pow {A : MatOp I I} (h : MMaps w w A) (n : ℕ) : MMaps w w (A ^ n) :=
  (h.self.pow n).maps

end MMaps

/-! ## Algebra identities -/

theorem MatOp.pack_ap {A : Op I J} (h : Maps w z A) (hx : Fits w x) :
    pack A x = A x := by
  rw [run_pack]; exact h.adj_adj hx

theorem MatOp.pack_mul {A : Op I J} {B : Op J K} (h : Maps z v B) (k : Maps w z A) :
    pack B ⊚ pack A = pack (B ∘ₗ A) :=
  ext_col fun i => by
    rw [mul_col, pack_col, pack_col, LinearMap.comp_apply]
    exact pack_ap h (k.ap (ball_unit w i).fits)

namespace MMaps

theorem law (h : MMaps w z T) (hx : Fits w x) (hy : Fits z⁻¹ y) :
    pair (T x) y = pair x (T† y) := by
  rw [MatOp.run_dag]; exact (h.maps.pair_adj hx hy).symm

theorem law' (h : MMaps w z T) (hx : Fits w x) (hy : Fits z⁻¹ y) :
    pair y (T x) = pair (T† y) x := by
  rw [MatOp.run_dag]; exact (h.maps.pair_adj_left hx hy).symm

theorem hasSum_ap (h : MMaps w z T) (hx : Fits w x) (j) :
    HasSum (fun i => T.get j i * x i) (T x j) := by
  rw [← T.mat_run]
  exact h.maps.hasSum hx j

theorem hasSum_mul (h : MMaps z v U) (k : MMaps w z T) (l i) :
    HasSum (fun j => U.get l j * T.get j i) ((U ⊚ T).get l i) := by
  rw [MatOp.mul_get]
  exact h.hasSum_ap (k.col _) _

theorem mul_ap (h : MMaps z v U) (k : MMaps w z T) (hx : Fits w x) :
    (U ⊚ T) x = U (T x) :=
  MatOp.mul_ap_of_pair fun l => (k.law' hx (h.dag.col l)).symm

theorem mul_assoc {V : MatOp K L} (g : MMaps v u V) (h : MMaps z v U) (k : MMaps w z T) :
    (V ⊚ U) ⊚ T = V ⊚ U ⊚ T :=
  MatOp.ext_col fun i => by
    rw [MatOp.mul_col, MatOp.mul_col, MatOp.mul_col, g.mul_ap h (k.col i)]

variable {A : MatOp I I}

theorem pow_add (h : MMaps w w A) (m n : ℕ) : A ^ (m + n) = A ^ m ⊚ A ^ n := by
  induction m with
  | zero => rw [zero_add, MatOp.pow_zero, MatOp.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, MatOp.pow_succ, MatOp.pow_succ, ih, h.mul_assoc (h.pow m) (h.pow n)]

theorem pow_succ' (h : MMaps w w A) (n : ℕ) : A ^ (n+1) = A ^ n ⊚ A := by
  rw [h.pow_add, MatOp.pow_one]

theorem dag_pow (h : MMaps w w A) (n : ℕ) : (A ^ n)† = A† ^ n := by
  induction n with
  | zero => rw [MatOp.pow_zero, MatOp.pow_zero, MatOp.dag_one]
  | succ n ih =>
    rw [h.pow_succ', MatOp.dag_mul, ih, MatOp.pow_succ]

theorem sum_pow_mul_sub (h : MMaps w w A) (n : ℕ) :
    (∑ k ∈ Finset.range n, A ^ k) ⊚ (1 - A) = 1 - A ^ n := by
  rw [MatOp.sum_mul]
  simp only [MatOp.mul_sub, MatOp.mul_one, ← h.pow_succ']
  rw [Finset.sum_range_sub', MatOp.pow_zero]

end MMaps

/-! ## Fiberwise estimates -/

section

variable {A : MatOp (I × K) (J × L)}

@[charge_rule]
theorem MBd.entry (h : MBd w.fiber z.fiber A c) (l k) :
    MBd w z (A.entry l k) c := by
  rw [MatOp.entry_eq]
  simpa only [mul_one, one_mul] using (MBd.pr z l).mul (h.mul (MBd.inj w k))

@[charge_rule]
theorem MMaps.entry (h : MMaps w.fiber z.fiber A) (l k) :
    MMaps w z (A.entry l k) :=
  (h.self.entry l k).maps

theorem MMaps.entry_ap (h : MMaps w.fiber z.fiber A) (l k) (hx : Fits w x) :
    A.entry l k x = Micro.entry A.run l k x := by
  rw [MatOp.entry_eq, (MatOp.RowFin.pr _).mul_ap, h.mul_ap (MBd.inj _ _).maps hx,
    MatOp.run_inj_mat, MatOp.run_pr]
  rfl

variable [Fintype K]

theorem MMaps.pr_ap (h : MMaps w.fiber z.fiber A)
    {a : Arr (I × K)} (ha : Fits w.fiber a) (l) :
    pr l (A a) = ∑ k, A.entry l k (pr k a) := by
  simp only [h.entry_ap _ _ (ha.pr _)]
  exact pr_eq_sum_entry _ _ _

theorem MMaps.entry_mul (h : MMaps w.fiber z.fiber A)
    {M N : Type} {B : MatOp (M × N) (I × K)} {r : Wt (M × N)}
    (g : MMaps r w.fiber B) (l n) :
    (A ⊚ B).entry l n = ∑ k, A.entry l k ⊚ B.entry k n :=
  MatOp.entry_mul_of_pr l n fun _ => h.pr_ap (g.col _) l

variable [Fintype L]

theorem MBd.of_entry {a : L → K → ℝ} (h : ∀ l k, MBd w z (A.entry l k) (a l k)) :
    MBd w.fiber z.fiber A (∑ l, ∑ k, a l k) := by
  rw [← MatOp.sum_inj_entry_pr A]
  exact .sum fun l _ => .sum fun k _ => by
    simpa only [mul_one, one_mul] using (MBd.inj z l).mul ((h l k).mul (MBd.pr w k))

theorem MBd.of_entry' (h : ∀ l k, MBd w z (A.entry l k) c) :
    MBd w.fiber z.fiber A (Fintype.card L * Fintype.card K * c) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using MBd.of_entry h

theorem MMaps.of_entry (h : ∀ l k, MMaps w z (A.entry l k)) : MMaps w.fiber z.fiber A :=
  (MBd.of_entry fun l k => (h l k).self).maps

@[charge_rule]
theorem MBd.block {B : L → K → MatOp I J} (h : ∀ l k, MBd w z (B l k) c) :
    MBd w.fiber z.fiber (MatOp.block B) (Fintype.card L * Fintype.card K * c) :=
  .of_entry' h

theorem MBd.mmul {M : I → Matrix L K ℂ} (hc : 0 ≤ c)
    (h : ∀ i l k, w' i * ‖M i l k‖ ≤ c * w i) :
    MBd w.fiber w'.fiber (MatOp.mmul M) (Fintype.card L * Fintype.card K * c) := by
  rw [MBd, MatOp.run_mmul]; exact bd_mmulOp hc h

end

/-! ## Topology

We topologize matrices by coefficients, as appropriate for weak limits.
-/

namespace MatOp
open Topology

instance : TopologicalSpace (MatOp I J) := .induced get inferInstance

theorem isInducing_get : IsInducing (get : MatOp I J → _) := ⟨rfl⟩

theorem continuous_get : Continuous (get : MatOp I J → _) := isInducing_get.continuous

theorem isEmbedding_get : IsEmbedding (get : MatOp I J → _) := ⟨isInducing_get, get_inj⟩

instance : T2Space (MatOp I J) := isEmbedding_get.t2Space

instance : IsTopologicalAddGroup (MatOp I J) where
  continuous_add := isInducing_get.continuous_iff.mpr
    ((continuous_get.comp continuous_fst).add (continuous_get.comp continuous_snd))
  continuous_neg := isInducing_get.continuous_iff.mpr continuous_get.neg

instance {R : Type*} [TopologicalSpace R] [SMul R ℂ] [ContinuousSMul R ℂ] :
    ContinuousSMul R (MatOp I J) :=
  isInducing_get.continuousSMul continuous_id rfl

theorem continuous_mk : Continuous (mk : _ → MatOp I J) :=
  isInducing_get.continuous_iff.mpr continuous_id

theorem continuous_eval (j i) : Continuous (fun T : MatOp I J => T.get j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp continuous_get)

theorem continuous_dag : Continuous (dag : MatOp I J → _) :=
  isInducing_get.continuous_iff.mpr
    (continuous_pi fun i => continuous_pi fun j => (continuous_eval j i).star)

theorem continuous_col (i) : Continuous (fun T : MatOp I J => T.col i) :=
  continuous_pi fun j => continuous_eval j i

end MatOp

theorem isCompact_mbd (w : Wt I) (z : Wt J) (c : ℝ) :
    IsCompact {T | MBd w z T c} := by
  rw [MatOp.isInducing_get.isCompact_iff]
  have he : MatOp.get '' {T | MBd w z T c} = {M | Bd w z (liftK M) c} := by
    ext M
    simp only [MBd, MatOp.run_eq, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨⟨M⟩, h, rfl⟩⟩
  rw [he]
  exact isCompact_mat w z c

theorem isClosed_mbd (w : Wt I) (z : Wt J) (c : ℝ) :
    IsClosed {T | MBd w z T c} := (isCompact_mbd w z c).isClosed

section

variable {l : Filter α} {f : α → MatOp I J}

namespace MatOp

theorem tendsto_iff : Tendsto f l (𝓝 T) ↔
    ∀ j i, Tendsto (fun a => (f a).get j i) l (𝓝 (T.get j i)) :=
  isInducing_get.tendsto_nhds_iff.trans
    (tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds))

theorem tendsto_iff_mat : Tendsto f l (𝓝 T) ↔
    ∀ j i, Tendsto (fun a => mat (f a).run j i) l (𝓝 (mat T.run j i)) := by
  simp only [mat_run, tendsto_iff]

theorem tendsto_iff_col : Tendsto f l (𝓝 T) ↔
    ∀ i, Tendsto (fun a => (f a).col i) l (𝓝 (T.col i)) := by
  simp only [tendsto_iff, tendsto_pi_nhds, col_apply]
  exact forall_comm

end MatOp

theorem MBd.of_tendsto₂ [l.NeBot] {r : α → ℝ}
    (hf : Tendsto f l (𝓝 T)) (hr : Tendsto r l (𝓝 c)) (hb : ∀ᶠ a in l, MBd w z (f a) (r a)) :
    MBd w z T c :=
  Bd.of_tendsto₂ (A := fun a => (f a).run) (T.byRows _) (MatOp.tendsto_iff_mat.mp hf) hr hb

theorem MBd.of_tendsto [l.NeBot]
    (hf : Tendsto f l (𝓝 T)) (hb : ∀ᶠ a in l, MBd w z (f a) c) : MBd w z T c :=
  .of_tendsto₂ hf tendsto_const_nhds hb

namespace MatOp

theorem tendsto_dag (hf : Tendsto f l (𝓝 T)) :
    Tendsto (fun a => (f a)†) l (𝓝 (T†)) :=
  (continuous_dag.tendsto T).comp hf

theorem tendsto_ap (hf : Tendsto f l (𝓝 T)) (hb : ∀ᶠ a in l, MBd w z (f a) c)
    {g : α → Arr I} (hg : WTendsto w g l x) (hx : Fits w x) :
    Tendsto (fun a => f a (g a)) l (𝓝 (T x)) :=
  tendsto_apply_entries (A := fun a => (f a).run) hb (T.byRows _)
    (tendsto_iff_mat.mp hf) hg hx

theorem tendsto_ap_const (hf : Tendsto f l (𝓝 T)) (hb : ∀ᶠ a in l, MBd w z (f a) c)
    (hx : Fits w x) : Tendsto (fun a => f a x) l (𝓝 (T x)) :=
  tendsto_ap hf hb .const hx

theorem tendsto_ap_finSupp (hf : Tendsto f l (𝓝 T)) (hx : FinSupp x) :
    Tendsto (fun a => f a x) l (𝓝 (T x)) :=
  hx.tendsto_apply (tendsto_iff_mat.mp hf)

theorem tendsto_mul_const (hf : Tendsto f l (𝓝 T)) (hb : ∀ᶠ a in l, MBd w z (f a) c)
    {A : MatOp K I} (ha : MMaps v w A) :
    Tendsto (fun a => f a ⊚ A) l (𝓝 (T ⊚ A)) :=
  tendsto_iff_col.mpr fun k => by
    simp only [mul_col]
    exact tendsto_ap_const hf hb (ha.col k)

theorem tendsto_const_mul (h : MMaps z v U)
    (hf : Tendsto f l (𝓝 T)) (hb : ∀ᶠ a in l, MBd w z (f a) c) :
    Tendsto (fun a => U ⊚ f a) l (𝓝 (U ⊚ T)) :=
  tendsto_iff_col.mpr fun i => by
    simp only [mul_col]
    exact h.maps.tendsto (tendsto_iff_col.mp hf i) (hb.mono fun _ ha => ha.col i)

theorem hasSum_iff : HasSum f T ↔
    ∀ j i, HasSum (fun a => (f a).get j i) (T.get j i) := by
  simp only [HasSum, tendsto_iff, sum_get]

theorem summable_iff : Summable f ↔ ∀ j i, Summable (fun a => (f a).get j i) :=
  ⟨fun h j i => (hasSum_iff.mp h.hasSum j i).summable,
    fun h => ⟨⟨fun j i => ∑' a, (f a).get j i⟩, hasSum_iff.mpr fun j i => (h j i).hasSum⟩⟩

end MatOp

namespace MBd

variable {r : α → ℝ}

theorem summable (h : ∀ a, MBd w z (f a) (r a)) (hr : Summable r) : Summable f :=
  MatOp.summable_iff.mpr fun j i =>
    Summable.of_norm_bounded ((hr.mul_right (w i)).div_const (z j))
      fun a => (h a).get_le' j i

theorem of_hasSum (h : ∀ a, MBd w z (f a) (r a)) (hf : HasSum f T) (hr : HasSum r c) :
    MBd w z T c :=
  of_tendsto₂ hf hr (.of_forall fun _ => MBd.sum fun a _ => h a)

theorem tsum (h : ∀ a, MBd w z (f a) (r a)) (hr : Summable r) :
    MBd w z (∑' a, f a) (∑' a, r a) :=
  of_hasSum h (summable h hr).hasSum hr.hasSum

end MBd
end

/-! ## Neumann series -/

namespace MBd

variable {A : MatOp I I}

theorem hasSum_neumann (h : MBd w w A c) (hc : c < 1) :
    HasSum (fun n : ℕ => A ^ n) A.neumann :=
  MatOp.hasSum_iff.mpr fun j i => by
    rw [MatOp.neumann_get]
    have hs := summable h.pow (hasSum_geometric_of_lt_one h.nonneg hc).summable
    exact (MatOp.summable_iff.mp hs j i).hasSum

theorem neumann (h : MBd w w A c) (hc : c < 1) :
    MBd w w A.neumann (1 - c)⁻¹ :=
  of_hasSum h.pow (h.hasSum_neumann hc) (hasSum_geometric_of_lt_one h.nonneg hc)

theorem sum_pow (h : MBd w w A c) (hc : c < 1) (s : Finset ℕ) :
    MBd w w (∑ n ∈ s, A ^ n) (1 - c)⁻¹ :=
  (sum (s := s) fun n _ => h.pow n).mono (by
    have hg := hasSum_geometric_of_lt_one h.nonneg hc
    rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum s fun _ _ => pow_nonneg h.nonneg _)

theorem tendsto_neumann (h : MBd w w A c) (hc : c < 1) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, A ^ k) atTop (𝓝 A.neumann) :=
  (h.hasSum_neumann hc).tendsto_sum_nat

theorem tendsto_pow (h : MBd w w A c) (hc : c < 1) :
    Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0) :=
  (h.hasSum_neumann hc).summable.tendsto_atTop_zero

theorem mul_neumann (h : MBd w w A c) (hc : c < 1) :
    (1 - A) ⊚ A.neumann = 1 :=
  tendsto_nhds_unique
    (MatOp.tendsto_const_mul (MMaps.one.sub h.maps) (h.tendsto_neumann hc)
      (.of_forall fun _ => h.sum_pow hc _)) (by
      simpa only [MatOp.sub_mul_sum_pow, sub_zero] using (h.tendsto_pow hc).const_sub 1)

theorem neumann_mul (h : MBd w w A c) (hc : c < 1) :
    A.neumann ⊚ (1 - A) = 1 :=
  tendsto_nhds_unique
    (MatOp.tendsto_mul_const (h.tendsto_neumann hc)
      (.of_forall fun _ => h.sum_pow hc _) (MMaps.one.sub h.maps)) (by
      simpa only [h.maps.sum_pow_mul_sub, sub_zero] using (h.tendsto_pow hc).const_sub 1)

theorem dag_neumann (h : MBd w w A c) (hc : c < 1) :
    A.neumann† = A†.neumann :=
  tendsto_nhds_unique (MatOp.tendsto_dag (h.tendsto_neumann hc)) (by
    simpa only [MatOp.dag_sum, h.maps.dag_pow] using h.dag.tendsto_neumann hc)

theorem neumann_tail (h : MBd w w A c) (hc : c < 1) (n : ℕ) :
    A.neumann - ∑ k ∈ Finset.range n, A ^ k = A ^ n ⊚ A.neumann := by
  have hs := h.sum_pow hc (Finset.range n)
  apply sub_eq_iff_eq_add'.mpr
  calc
    _ = (1 - A ^ n) ⊚ A.neumann + A ^ n ⊚ A.neumann := by
      rw [MatOp.sub_mul, MatOp.one_mul, sub_add_cancel]
    _ = _ := by
      rw [← h.maps.sum_pow_mul_sub n, hs.maps.mul_assoc (MMaps.one.sub h.maps)
        (h.neumann hc).maps, h.mul_neumann hc, MatOp.mul_one]

theorem neumann_sub_sum (h : MBd w w A c) (hc : c < 1) (n : ℕ) :
    MBd w w (A.neumann - ∑ k ∈ Finset.range n, A ^ k) (c ^ n * (1 - c)⁻¹) := by
  rw [h.neumann_tail hc n]
  exact (h.pow n).mul (h.neumann hc)

theorem neumann_half (h : MBd w w A (1 / 2)) : MBd w w A.neumann 2 :=
  (h.neumann (by norm_num)).mono (by norm_num)

end MBd
end ClassicalBounds

/-! ## Nonstandard estimates -/

open Ultra

attribute [charge_unfold] OBall OMB
attribute [charge_adjust] RBall.trans
attribute [charge_rule] RBall.add RBall.neg RBall.sub RBall.sum RBall.smul RBall.rsmul

variable {I J K : Hy Type} {α : Type*}
variable {w w' : [UIdx] → Wt I} {z z' : [UIdx] → Wt J} {v : [UIdx] → Wt K}
variable {T S : [UIdx] → MatOp I J} {U : [UIdx] → MatOp J K}
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {c d : Hy ℝ}

namespace RMB

theorem rbd (h : RMB R w z T c) : RBd R w z T.run c := h

theorem congr (h : RMB R w z T c) (he : Ev (T = S)) : RMB R w z S c :=
  h.rbd.congr (filter_all _ => congrArg MatOp.run ¡he)

theorem maps (h : RMB R w z T c) : Ev (MMaps w z T) := h.rbd.maps

theorem mono {b' : Budget} (h : OMB b w z T c) (le : b ≤ b') : OMB b' w z T c :=
  RBd.mono h le

theorem of_mbd (h : Ev (MBd w z T c)) : OMB b w z T c :=
  RBd.of_ball h

@[charge_rule]
theorem dag (h : RMB R w z T c) : RMB R (z⁻¹) (w⁻¹) (T†) c :=
  let ⟨t, h, le⟩ := h
  ⟨t, filter_all _ => MBd.dag ¡h, le⟩

@[charge_rule low]
theorem dag_one (h : RMB R 1 1 T c) : RMB R 1 1 (T†) c := by
  simpa only [inv_one] using h.dag

theorem of_dag (h : RMB R (z⁻¹) (w⁻¹) (T†) c) : RMB R w z T c := by
  simpa only [inv_inv, MatOp.dag_dag] using h.dag

@[charge_rule]
theorem pack {A : [UIdx] → Op I J} (h : RBd R w z A c) :
    RMB R w z (MatOp.pack A) c :=
  let ⟨t, h, le⟩ := h
  ⟨t, filter_all _ => MBd.pack ¡h, le⟩

@[charge_rule]
theorem neg (h : RMB R w z T c) : RMB R w z (-T) c := by
  simp only [RMB, MatOp.run_neg]; exact h.rbd.neg

@[charge_rule]
theorem one : OMB b w w 1 1 := of_mbd (.of_forall MBd.one)

theorem wmono_ev (h : RMB R w z T c) (hw : Ev (w ≤ w')) (hz : Ev (z' ≤ z)) :
    RMB R w' z' T c :=
  let ⟨t, h, le⟩ := h
  ⟨t, filter_all _ => MBd.wmono ¡h ¡hw ¡hz, le⟩

variable [rel : GRel R b]
include rel

@[charge_adjust]
theorem trans (h : RMB R w z T c) (le : c ≲[b] d) : RMB R w z T d :=
  h.rbd.trans le

theorem trans_base (h : RMB R w z T c) (le : c ≲ d) : RMB R w z T d :=
  h.rbd.trans_base le

theorem trans_rel (h : OMB b w z T c) (le : R c d) : RMB R w z T d :=
  RBd.trans_rel h le

theorem bound (h : RMB R w z T c) : OMB b w z T c := h.rbd.bound

theorem out (h : RMB R w z T c) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (MBd w z T (C * |c|)) :=
  h.rbd.out

theorem iff : RMB R w z T c ↔ Ev (MMaps w z T) ∧ R (bdNorm w z T.run) c := RBd.iff

@[charge_rule]
theorem rball_zero : RBall R w 0 0 := RBall.zero

theorem zero : RMB R w z 0 c := by
  simp only [RMB, MatOp.run_zero]; exact RBd.zero

@[charge_rule]
theorem zero_zero : RMB R w z 0 0 := zero

@[charge_rule]
theorem add (h : RMB R w z T c) (k : RMB R w z S c) : RMB R w z (T + S) c := by
  simp only [RMB, MatOp.run_add]; exact h.rbd.add k

@[charge_rule]
theorem sub (h : RMB R w z T c) (k : RMB R w z S c) : RMB R w z (T - S) c := by
  simp only [RMB, MatOp.run_sub]; exact h.rbd.sub k

@[charge_rule]
theorem sum {s : Finset α} {f : [UIdx] → α → MatOp I J}
    (h : ∀ i ∈ s, RMB R w z (f i) c) : RMB R w z (∑ i ∈ s, f i) c := by
  simp only [RMB, MatOp.run_sum]
  exact RBd.sum h

@[charge_rule]
theorem smul (h : RMB R w z T c) {a : Hy ℂ} (ha : ‖a‖ ≲[b] d) :
    RMB R w z (a • T) (d * c) := by
  simp only [RMB, MatOp.run_smul]; exact h.rbd.smul ha

@[charge_rule]
theorem rsmul (h : RMB R w z T c) {a : Hy ℝ} (ha : a ≲[b] d) :
    RMB R w z (a • T) (d * c) := by
  simp only [RMB, MatOp.run_rsmul]; exact h.rbd.rsmul ha

@[charge_rule]
theorem ap (h : RMB R w z T c) {x : [UIdx] → Arr I} (hx : OBall b w x d) :
    RBall R z (T x) (c * d) :=
  h.rbd.ap hx

@[charge_rule]
theorem mul (h : RMB R z v U d) (k : OMB b w z T c) :
    RMB R w v (U ⊚ T) (d * c) := by
  simp only [MatOp.mul_eq]
  exact pack (h.rbd.comp k)

theorem mul_right (h : OMB b z v U d) (k : RMB R w z T c) :
    RMB R w v (U ⊚ T) (d * c) := by
  simp only [MatOp.mul_eq]
  exact pack (RBd.comp_right h k)

theorem col (h : RMB R w z T c) (i : [UIdx] → I) :
    RBall R z (T.col i) (c * w i) := by
  simp only [← MatOp.ap_unit]
  exact h.ap (RBall.of_ball (.of_forall (ball_unit w i)))

theorem get_le (h : RMB R w z T c) (j : [UIdx] → J) (i : [UIdx] → I) :
    R (z j * ‖T.get j i‖) (c * w i) :=
  (h.col i).coord j

theorem of_test
    (h : ∀ x : [UIdx] → Arr I, Ev (FinSupp x) → Ev (Ball w x 1) → RBall R z (T x) c) :
    RMB R w z T c := by
  obtain ⟨d, hd, _, k⟩ := (wg_evValid z).uniform_const
    (fun x => FinSupp x ∧ Ball w x 1) (fun x => T x) c
    (fun x hx => h x (hx.mono And.left) (hx.mono And.right))
  refine ⟨d, ?_, hd⟩
  filter_upwards [k] with _ hk
  exact MBd.of_test fun x hx ux => hk x ⟨hx, ux⟩

theorem of_pair
    (h : ∀ (x : [UIdx] → Arr I) (y : [UIdx] → Arr J),
      Ev (FinSupp x) → Ev (FinSupp y) → Ev (Ball w x 1) → Ev (Ball z⁻¹ y 1) →
        R (‖pair y (T x)‖) c) :
    RMB R w z T c := by
  obtain ⟨C, hc, _, k⟩ := GRel.uniform
    (fun p => FinSupp p.1 ∧ FinSupp p.2 ∧ Ball w p.1 1 ∧ Ball z⁻¹ p.2 1)
    (fun p : Arr I × Arr J => ‖pair p.2 (T p.1)‖) (fun _ => c)
    (fun p hp => h p.1 p.2 (hp.mono And.left) (hp.mono fun h => h.2.1)
      (hp.mono fun h => h.2.2.1) (hp.mono fun h => h.2.2.2))
  refine ⟨C * |c|, ?_, GRel.scale hc c⟩
  filter_upwards [k] with _ hk
  exact MBd.of_pair fun x y hx hy ux uy =>
    (le_abs_self _).trans (hk (x, y) ⟨hx, hy, ux, uy⟩)

variable [Testable I]

theorem diag {f : [UIdx] → Arr I} (h : ∀ i : [UIdx] → I, R (w' i * ‖f i‖) (c * w i)) :
    RMB R w w' (MatOp.diag f) c :=
  let ⟨d, hd, hd', h⟩ := Testable.uniform_mul
    (fun i => w' i * ‖f i‖) (fun i => w i) c h (.of_forall w.nonneg)
  ⟨d, filter_all _ => MBd.diag ¡hd' ¡h, hd⟩

variable [Testable J]

theorem wmono (h : RMB R w z T c)
    (hw : ∀ i : [UIdx] → I, w i ≲[b] w' i)
    (hz : ∀ j : [UIdx] → J, z' j ≲[b] z j) :
    RMB R w' z' T c :=
  h.rbd.wmono hw hz

private theorem uniform_change
    (h : ∀ (j : [UIdx] → J) (i : [UIdx] → I), Ev (T.get j i ≠ 0) →
      R (z' j / z j) (d * (w' i / w i))) :
    ∃ e : Hy ℝ, R e d ∧ Ev (0 ≤ e) ∧
      Ev (∀ j i, T.get j i ≠ 0 → z' j / z j ≤ e * (w' i / w i)) := by
  rcases Testable.cases' (ι := J × I) with ne | he
  · obtain ⟨C, hc, hc', k⟩ := GRel.uniform
      (fun p : J × I => T.get p.1 p.2 ≠ 0)
      (fun p => z' p.1 / z p.1) (fun p => d * (w' p.2 / w p.2))
      (fun p => h p.1 p.2)
    refine ⟨C * |d|, GRel.scale hc d, hc'.mono (fun h => mul_nonneg h.le (abs_nonneg _)), ?_⟩
    filter_upwards [k] with _ hk
    intro j i hne
    have hh : |z' j / z j| ≤ C * |d * (w' i / w i)| := hk (j, i) hne
    rw [abs_mul, abs_of_pos (div_pos (w'.pos i) (w.pos i)), ← mul_assoc] at hh
    exact (le_abs_self _).trans hh
  · exact ⟨0, GRel.zero, .of_forall le_rfl, he.mono fun he j i => (he.false (j, i)).elim⟩

theorem change (h : RMB R w z T c)
    (le : ∀ (j : [UIdx] → J) (i : [UIdx] → I), Ev (T.get j i ≠ 0) →
      z' j / z j ≲[b] d * (w' i / w i)) :
    RMB R w' z' T (c * d) :=
  let ⟨e, he, he', k⟩ := uniform_change le
  let ⟨t, ht, hl⟩ := h
  ⟨t * e, filter_all _ => MBd.change ¡ht ¡he' ¡k, GRel.mul_left hl he⟩

theorem change_rel (h : OMB b w z T c)
    (le : ∀ (j : [UIdx] → J) (i : [UIdx] → I), Ev (T.get j i ≠ 0) →
      R (z' j / z j) (d * (w' i / w i))) :
    RMB R w' z' T (c * d) :=
  let ⟨e, he, he', k⟩ := uniform_change le
  let ⟨t, ht, hl⟩ := h
  ⟨t * e, filter_all _ => MBd.change ¡ht ¡he' ¡k, GRel.mul_right hl he⟩

end RMB

namespace RMB

@[charge_rule]
theorem proj (w : [UIdx] → Wt I) (s : [UIdx] → Set I) :
    OMB b w w (MatOp.proj s) 1 :=
  of_mbd (.of_forall (MBd.proj _ _))

@[charge_rule]
theorem weight (w w' : [UIdx] → Wt I) :
    OMB b (w' * w) w' (MatOp.weight w) 1 :=
  of_mbd (.of_forall (MBd.weight _ _))

@[charge_rule]
theorem pr (w : [UIdx] → Wt I) (j : [UIdx] → J) :
    OMB b w.fiber w (MatOp.pr j) 1 :=
  of_mbd (.of_forall (MBd.pr _ _))

@[charge_rule]
theorem inj (w : [UIdx] → Wt I) (j : [UIdx] → J) :
    OMB b w w.fiber (MatOp.inj j) 1 :=
  of_mbd (.of_forall (MBd.inj _ _))

@[charge_rule]
theorem entry {L : Hy Type} {A : [UIdx] → MatOp (I × K) (J × L)}
    (h : RMB R w.fiber z.fiber A c) (l : [UIdx] → L) (k : [UIdx] → K) :
    RMB R w z (A.entry l k) c :=
  let ⟨t, h, le⟩ := h
  ⟨t, filter_all _ => MBd.entry ¡h l k, le⟩

variable {F G : Type} [Fintype F] [Fintype G]
variable [rel : GRel R b]
include rel

theorem of_entry {A : [UIdx] → MatOp (I × F) (J × G)}
    (h : ∀ (l : G) (k : F), RMB R w z (A.entry l k) c) :
    RMB R w.fiber z.fiber A c := by
  refine congr ?_ (.of_forall (MatOp.sum_inj_entry_pr A))
  exact sum fun l _ => sum fun k _ => by
    simpa only [mul_one, one_mul] using (inj (b := b) z l).mul_right ((h l k).mul (pr w k))

@[charge_rule]
theorem block {B : [UIdx] → G → F → MatOp I J} (h : ∀ (l : G) (k : F), RMB R w z (B l k) c) :
    RMB R w.fiber z.fiber (MatOp.block B) c :=
  of_entry h

theorem mmul [Testable I] {M : [UIdx] → I → Matrix G F ℂ}
    (h : ∀ (l : G) (k : F) (i : [UIdx] → I), R (w' i * ‖M i l k‖) (c * w i)) :
    RMB R w.fiber w'.fiber (MatOp.mmul M) c :=
  of_entry fun l k => by simp only [MatOp.entry_mmul]; exact diag (h l k)

end RMB

section

variable {A : [UIdx] → MatOp I I}

@[charge_rule]
theorem RMB.pow (h : OMB b w w A c) (n : ℕ) : OMB b w w (A ^ n) (c ^ n) := by
  induction n with
  | zero => simp only [MatOp.pow_zero, pow_zero]; exact RMB.one
  | succ n ih => simp only [MatOp.pow_succ, pow_succ']; exact h.mul ih

theorem RMB.epsilon {ε : ℝ} (h : RMB b.Little w z T 1) (he : 0 < ε) :
    Ev (MBd w z T ε) := by
  obtain ⟨t, ht, le⟩ := h
  have he' : Ev (t ≤ ε) := by
    rcases le with h|h
    · exact h.mono fun heq => le_trans (le_of_eq heq) he.le
    · have : Ev (|t| < ε) := by simpa only [abs_one, mul_one] using h.strict.lt_mul he
      exact this.mono fun h => (le_abs_self _).trans h.le
  exact filter_all _ => MBd.mono ¡ht ¡he'

theorem RMB.half (h : RMB b.Little w z T 1) : Ev (MBd w z T (1 / 2)) :=
  h.epsilon (by norm_num)

theorem RMB.neumann (h : RMB b.Little w w A 1) : OMB b w w A.neumann 1 :=
  ⟨2, filter_all _ => MBd.neumann_half ¡(h.half), b.of_bound (.const _)⟩

theorem RMB.neumann_mul (h : RMB b.Little w w A 1) : Ev (A.neumann ⊚ (1 - A) = 1) :=
  h.half.mono fun h => h.neumann_mul (by norm_num)

theorem RMB.mul_neumann (h : RMB b.Little w w A 1) : Ev ((1 - A) ⊚ A.neumann = 1) :=
  h.half.mono fun h => h.mul_neumann (by norm_num)

end

/-! ## Ready and weights -/

def wtDom (w : [UIdx] → Wt I) (x : [UIdx] → Arr I) : Prop := Ev (Fits w x)

theorem TestDom.wtDom (w : [UIdx] → Wt I) : TestDom (wtDom w) where
  fin h := filter_all _ => (¡h).fits _
  congr hx he := filter_all _ => (congrArg (Fits w) ¡he).mp ¡hx
  add hx hy := filter_all _ => (¡hx).add ¡hy
  smul c hx := filter_all _ => (¡hx).smul c

theorem Ready.of_mmaps (h : Ev (MMaps 1 1 T)) : Ready (wtDom 1) (wtDom 1) T where
  left := .wtDom _
  right := .wtDom _
  ap hx := filter_all _ => (¡h).ap ¡hx
  adj hy := filter_all _ => mmapsDag (¡h) |>.ap ¡hy
  law hx hy := filter_all _ => (¡h).law ¡hx ((congrArg (fun w => Fits w _) inv_one).mpr ¡hy)
where
  mmapsDag {A B : Type} {X : MatOp A B} (hx : MMaps 1 1 X) : MMaps 1 1 (X†) := by
    simpa only [inv_one] using hx.dag

attribute [charge_rule] Ready.zero Ready.one Ready.add Ready.neg Ready.sub
    Ready.smul Ready.rsmul Ready.sum Ready.dag Ready.mul Ready.pow

end

/-! ## Banded matrices and weak integrations by parts -/

open Micro Filter
open scoped ComplexConjugate Topology

variable {I J : Type} {T : MatOp I J}
variable {w : Wt I} {z : Wt J} {c d : ℝ}

namespace MBd

private theorem pair_deriv {F : ℂ → MatOp I J} {t : ℂ}
    {x : Arr I} {y : Arr J} (hx : FinSupp x) (hy : FinSupp y)
    (h : ∀ j i, HasDerivAt (fun s => (F s).get j i) (T.get j i) t) :
    HasDerivAt (fun s => pair y (F s x)) (pair y (T x)) t := by
  simp_rw [hy.pair_eq_sum_left, hx.apply_eq_sum, MatOp.mat_run]
  exact HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _
    (HasDerivAt.fun_sum fun i _ => (h j i).mul_const _)

/-- Cauchy estimate for derivatives of entire matrix families, coefficientwise. -/
private theorem cauchy {F F' : ℂ → MatOp I J} {r : ℝ}
    (h : ∀ t j i, HasDerivAt (fun s => (F s).get j i) ((F' t).get j i) t)
    (hr : 0 < r) (hb : ∀ t : ℂ, ‖t‖ = r → MBd w z (F t) c) :
    MBd w z (F' 0) (c / r) := by
  apply of_pair
  intro x y hx hy ux uy
  rw [← (pair_deriv hx hy (h 0)).deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (Differentiable.diffContOnCl fun t => (pair_deriv hx hy (h t)).differentiableAt)
  intro t ht
  exact (hb t (by simpa only [Metric.mem_sphere, dist_zero_right] using ht)).test.pair_le hx ux uy

theorem diag_twist {f : Arr I} {g : Arr J}
    (h : MBd w z T c) (hd : 0 ≤ d) (hf : ∀ i, f i ≠ 0)
    (hg : ∀ j, g j ≠ 0)
    (le : ∀ j i, T.get j i ≠ 0 → ‖g j‖ * ‖f i‖ ≤ d) :
    MBd w z (MatOp.diag g ⊚ T ⊚ MatOp.diag f) (c * d) := by
  let w' : Wt I := ⟨fun i => w i / ‖f i‖, fun i => div_pos (w.pos i) (norm_pos_iff.mpr (hf i))⟩
  let z' : Wt J := ⟨fun j => z j * ‖g j‖, fun j => mul_pos (z.pos j) (norm_pos_iff.mpr (hg j))⟩
  have h1 : MBd w' z' T (c * d) := by
    apply h.change hd
    intro j i hji
    change z j * ‖g j‖ / _ ≤ _ * (w i / ‖f i‖ / w i)
    rw [mul_div_cancel_left₀ _ (z.pos j).ne', div_right_comm, div_self (w.pos i).ne',
      ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (norm_pos_iff.mpr (hf i))).mpr (le j i hji)
  have h2 : MBd w w' (MatOp.diag f) 1 := diag zero_le_one fun i => by
    change w i / ‖f i‖ * _ ≤ _
    rw [one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hf i))]
  have h3 : MBd z' z (MatOp.diag g) 1 := diag zero_le_one fun _ => by
    rw [one_mul]
  simpa only [one_mul, mul_one] using h3.mul (h1.mul h2)

/-- A banded matrix has a controlled commutator with a diagonal marker.
In fact the bandwidth is measured entirely by that marker. Use `change` for a
holomorphic family of conjugations, then the Cauchy formula. -/
theorem comm_diag {f : Arr I} {g : Arr J}
    (h : MBd w z T c) (hd : 0 ≤ d)
    (le : ∀ j i, T.get j i ≠ 0 → ‖g j - f i‖ ≤ d) :
    MBd w z (MatOp.diag g ⊚ T - T ⊚ MatOp.diag f) (c * Real.exp 1 * d) := by
  rcases hd.eq_or_lt with rfl|hd
  · have hz : MatOp.diag g ⊚ T = T ⊚ MatOp.diag f := by
      ext j i
      rw [MatOp.diag_mul_get, MatOp.mul_diag_get]
      by_cases hi : T.get j i = 0
      · rw [hi, zero_mul, mul_zero]
      · rw [sub_eq_zero.mp (norm_le_zero_iff.mp (le j i hi)), mul_comm]
    rw [hz, sub_self, mul_zero]
    exact zero
  let F (t : ℂ) :=
    MatOp.diag (fun j => Complex.exp (t * g j)) ⊚
      T ⊚ MatOp.diag (fun i => Complex.exp (-(t * f i)))
  have h0 : F 0 = T := by
    ext j i
    simp only [F, MatOp.diag_mul_get, MatOp.mul_diag_get, zero_mul, neg_zero,
      Complex.exp_zero, one_mul, mul_one]
  have get (j i) (t) : (F t).get j i = Complex.exp (t * (g j - f i)) * T.get j i := by
    rw [mul_sub, sub_eq_add_neg, Complex.exp_add]
    unfold F
    rw [MatOp.diag_mul_get, MatOp.mul_diag_get, ← mul_assoc, mul_right_comm]

  rw [← h0, ← div_inv_eq_mul]
  apply cauchy (F := F) (F' := fun t => MatOp.diag g ⊚ F t - F t ⊚ MatOp.diag f)
    _ (inv_pos.mpr hd)
  · intro t ht
    apply h.diag_twist (Real.exp_pos _).le (fun _ => Complex.exp_ne_zero _) (fun _ => Complex.exp_ne_zero _)
    intro j i hi
    rw [← norm_mul, ← Complex.exp_add, ← sub_eq_add_neg, ← mul_sub, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, ht]
    exact (mul_le_mul_of_nonneg_left (le j i hi) (inv_pos.mpr hd).le).trans
      (le_of_eq (inv_mul_cancel₀ hd.ne'))
  · intro t j i
    simp only [MatOp.sub_get, MatOp.diag_mul_get, MatOp.mul_diag_get, get]
    apply ((((hasDerivAt_id' t).mul_const (g j - f i)).cexp).mul_const _).congr_deriv
    ring

end MBd

variable {G : MatOp I I} {H : MatOp J J} {x y : Arr I}

/-- Pairing law on graph domains with no further regularity assumed.
A typical case is a symmetric banded first-order operator; see `GraphIBP.band`. -/
def GraphIBP (G : MatOp I I) : Prop :=
  ∀ ⦃x y⦄, Fits 1 x → Fits 1 y → Fits 1 (G x) → Fits 1 (G† y) →
    pair (G x) y = pair x (G† y)

namespace GraphIBP

theorem law' (h : GraphIBP G)
    (hx : Fits 1 x) (hy : Fits 1 y) (hx' : Fits 1 (G x)) (hy' : Fits 1 (G† y)) :
    pair y (G x) = pair (G† y) x := by
  rw [← conj_pair, h hx hy hx' hy', conj_pair]

theorem dag (h : GraphIBP G) : GraphIBP G† := by
  rw [GraphIBP, MatOp.dag_dag]
  exact fun _ _ hy hx hy' hx' => (h.law' hx hy hx' hy').symm

private theorem inv_one_fits (hx : Fits 1 x) : Fits (1 : Wt I)⁻¹ x := by
  rw [inv_one]; exact hx

private theorem tendsto_pair_ap {α : Type*} {l : Filter α}
    {A : α → MatOp I I} {B : MatOp I I}
    (ht : Tendsto A l (𝓝 B)) (hb : ∀ᶠ a in l, MBd 1 1 (A a) c)
    (hx : Fits 1 x) (hy : Fits 1 y) :
    Tendsto (fun a => pair (A a x) y) l (𝓝 (pair (B x) y)) :=
  (inv_one_fits hy).tendsto_pair' (MatOp.tendsto_ap_const ht hb hx)
    (hb.mono fun _ h => h.ap hx.self)

/-- Diagonal regularization criterion: it suffices to have cutoffs sending
weight 1 to a stronger domain, with uniformly bounded commutator. -/
theorem of_diag {α : Type*} {l : Filter α} [l.NeBot] {f : α → Arr I}
    (h : MMaps w 1 G)
    (ht : ∀ i, Tendsto (fun a => f a i) l (𝓝 1))
    (hb : ∀ᶠ a in l, MBd 1 1 (MatOp.diag (f a)) c)
    (hm : ∀ᶠ a in l, MMaps 1 w (MatOp.diag (f a)))
    (hk : ∀ᶠ a in l, MBd 1 1 (G ⊚ MatOp.diag (f a) - MatOp.diag (f a) ⊚ G) d) :
    GraphIBP G := by
  let C (a) := MatOp.diag (f a)
  let K (a) := G ⊚ C a - C a ⊚ G
  have hC : Tendsto C l (𝓝 1) := MatOp.tendsto_iff.mpr fun j i => by

    simpa only [C, MatOp.diag_get, MatOp.one_get, one_mul] using (ht j).mul_const (unit i j)
  have hK : Tendsto K l (𝓝 0) := MatOp.tendsto_iff.mpr fun j i => by
    simpa only [K, C, MatOp.sub_get, MatOp.diag_mul_get, MatOp.mul_diag_get,
      MatOp.zero_get, mul_one, one_mul, sub_self] using
      ((ht i).const_mul (G.get j i)).sub ((ht j).mul_const (G.get j i))
  intro x y hx hy hx' hy'
  have tl := (tendsto_pair_ap hK hk hx hy).add (tendsto_pair_ap hC hb hx' hy)
  have tr := tendsto_pair_ap hC hb hx hy'
  simp only [MatOp.zero_ap, MatOp.one_ap, pair_zero_left, zero_add] at tl tr
  refine tendsto_nhds_unique (tl.congr' ?_) tr
  filter_upwards [hm] with a ha
  dsimp only [K, C]
  rw [MatOp.sub_ap, MatOp.mul_diag_ap, MatOp.diag_mul_ap, pair_sub_left,
    sub_add_cancel]
  exact h.law (ha.ap hx) (inv_one_fits hy)

/-- If the commutator with the weight matrix has the same order bound. -/
theorem of_comm_weight (h : MMaps w 1 G)
    (hk : MMaps w 1 (MatOp.weight w ⊚ G - G ⊚ MatOp.weight w)) :
    GraphIBP G := by
  let l := 𝓝[>] (0 : ℝ)
  have hp : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  let f (r : ℝ) (i : I) := ((1 + r * w i : ℝ) : ℂ)⁻¹
  have ht (i) : Tendsto (fun r => f r i) l (𝓝 1) := by
    have ht' : Tendsto id l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hs : Tendsto (fun r => ((1 + r * w i : ℝ) : ℂ)) l (𝓝 1) := by
      simpa only [id, zero_mul, add_zero, Complex.ofReal_one] using
        (((ht'.mul_const (w i)).const_add 1).ofReal)
    simpa only [inv_one] using hs.inv₀ one_ne_zero
  have hw {r : ℝ} (hr : 0 < r) (i) : 0 < 1 + r * w i := add_pos one_pos (mul_pos hr (w.pos i))
  have hn {r} (hr : 0 < r) (i) : ‖f r i‖ = (1 + r * w i)⁻¹ := by
    unfold f; rw [norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hw hr i)]
  have hb {r} (hr : 0 < r) : MBd 1 1 (MatOp.diag (f r)) 1 :=
    .diag zero_le_one fun i => by
      simpa only [Wt.one_apply, one_mul, hn hr] using inv_le_one_of_one_le₀
        (le_add_of_nonneg_right (mul_pos hr (w.pos i)).le)

  have hm {r} (hr : 0 < r) : MBd 1 w (MatOp.diag (f r)) r⁻¹ :=
    .diag (inv_pos.mpr hr).le fun i => by
      rw [hn hr, Wt.one_apply, mul_one, ← div_eq_mul_inv]
      apply (div_le_iff₀ (hw hr i)).mpr
      rw [inv_mul_eq_div]
      exact (le_div_iff₀' hr).mpr (le_add_of_nonneg_left zero_le_one)
  obtain ⟨d, hk⟩ := hk
  refine of_diag (d := d) h ht (hp.mono fun _ => hb) (hp.mono fun _ hr => (hm hr).maps) ?_
  filter_upwards [hp] with r hr
  have he (i) : (1 + r * (w i : ℂ)) ≠ (0 : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
      (Complex.ofReal_ne_zero.mpr (hw hr i).ne')
  have hi : G ⊚ MatOp.diag (f r) - MatOp.diag (f r) ⊚ G =
      r • (MatOp.diag (f r) ⊚ (MatOp.weight w ⊚ G - G ⊚ MatOp.weight w) ⊚ MatOp.diag (f r)) := by
    ext j i
    simp only [MatOp.weight_eq, MatOp.smul_get, MatOp.sub_get, MatOp.mul_diag_get,
      MatOp.diag_mul_get, f, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul]
    field_simp [he i, he j]
    ring
  rw [hi]
  simpa only [one_mul, abs_of_pos hr, mul_left_comm r d, mul_inv_cancel₀ hr.ne', mul_one] using
    ((hb hr).mul (MBd.mul hk (hm hr))).rsmul r

/-- Criterion for first-order operators banded in a frequency weight. -/
theorem band (h : MMaps w 1 G) (d : ℝ)
    (hband : ∀ j i, G.get j i ≠ 0 → |w j - w i| ≤ d) :
    GraphIBP G :=
  of_comm_weight h (by
    rw [MatOp.weight_eq]
    exact (h.self.comm_diag (abs_nonneg d) (fun j i hi => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hband j i hi).trans (le_abs_self _))).maps)

/-- Extend a matrix commutator formula to graph-domain inputs.
The output weight can be arbitrarily weak: it is the rows on the input
side for which we need square summability. -/
theorem comm_ap (hG : GraphIBP G) (hH : H.RowFin)
    (h : MMaps 1 z T) (hk : MMaps 1 z (H ⊚ T - T ⊚ G))
    (hx : Fits 1 x) (hx' : Fits 1 (G x)) :
    H (T x) = T (G x) + (H ⊚ T - T ⊚ G) x := by
  have he : (T ⊚ G) x = T (G x) := by
    apply MatOp.mul_ap_of_pair
    intro j
    rw [← hG.law' hx _ hx']
    · have hy := hk.dag.col j
      rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.sub_col,
        MatOp.mul_col, MatOp.mul_col] at hy
      simpa only [inv_one, sub_sub_cancel] using
        (h.dag.ap ((hH j).fits _)).sub hy
    · simpa only [inv_one] using h.dag.col j
  rw [MatOp.sub_ap, he, hH.mul_ap, add_sub_cancel]

end GraphIBP

theorem MatOp.RowFin.continuous (h : T.RowFin) : Continuous (fun a => T a) :=
  continuous_pi fun j => continuous_iff_continuousAt.mpr fun a => by
    simp only [MatOp.ap_eq]
    exact (h j).tendsto_pair tendsto_id

namespace GraphIBP

variable {A : MatOp I I}

/-- The inverse of `1 - A` preserves the graph domain if `A` is
a contraction with bounded commutator. -/
theorem neumann_fits (hG : GraphIBP G) (row : G.RowFin)
    (h : MBd 1 1 A c) (hc : c < 1) (hk : MMaps 1 1 (G ⊚ A - A ⊚ G))
    (hx : Fits 1 x) (hx' : Fits 1 (G x)) :
    Fits 1 (G (A.neumann x)) := by
  obtain ⟨d, hd⟩ := hk
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hx'
  let p (n : ℕ) := ∑ k ∈ Finset.range n, A ^ k
  have hp (n) : MBd 1 1 (p n) (1 - c)⁻¹ := h.sum_pow hc _
  let R := s + d * ((1 - c)⁻¹ * r)
  have pos := sub_pos.mpr hc
  have nn : 0 ≤ R := add_nonneg hs.nonneg (mul_nonneg hd.nonneg
    (mul_nonneg (inv_pos.mpr pos).le hr.nonneg))
  have ht : Tendsto (fun n => p n x) atTop (𝓝 (A.neumann x)) :=
    MatOp.tendsto_ap_const (h.tendsto_neumann hc) (.of_forall hp) hr.fits
  refine ⟨R / (1 - c), Ball.of_tendsto ((row.continuous.tendsto _).comp ht)
    (.of_forall ?_)⟩

  intro n
  change Ball _ (G (p n x)) _
  induction n with
  | zero =>
    simpa only [p, Finset.sum_range_zero, MatOp.zero_ap, map_zero] using
      Ball.zero_of_nonneg (w := (1 : Wt I)) (div_nonneg nn pos.le)
  | succ n ih =>
    have he : p (n + 1) = A ⊚ p n + 1 := by
      unfold p
      rw [MatOp.mul_sum, Finset.sum_range_succ', MatOp.pow_zero]
      simp only [MatOp.pow_succ]
    rw [he, MatOp.add_ap, h.maps.mul_ap (hp n).maps hr.fits, MatOp.one_ap, map_add,
      hG.comm_ap row h.maps hd.maps ((hp n).ap hr).fits ih.fits]
    refine (((h.ap ih).add (hd.ap ((hp n).ap hr))).add hs).mono ?_
    rw [add_assoc, add_comm _ s]
    change c * (R / (1 - c)) + R ≤ _
    apply le_of_eq

    rw [← eq_sub_iff_add_eq', ← one_sub_mul, mul_div_cancel₀ R pos.ne']

theorem neumann_ap (hG : GraphIBP G) (row : G.RowFin)
    (h : MBd 1 1 A c) (hc : c < 1) (hk : MMaps 1 1 (G ⊚ A - A ⊚ G))
    (hx : Fits 1 x) (hx' : Fits 1 (G x)) :
    G (A.neumann x) =
      A.neumann (G x) + A.neumann ((G ⊚ A - A ⊚ G) (A.neumann x)) := by
  have hg := hG.neumann_fits row h hc hk hx hx'
  have hn := (h.neumann hc).maps
  have ha := MMaps.one.sub h.maps
  have he : (1 - A) (G (A.neumann x)) = G x + (G ⊚ A - A ⊚ G) (A.neumann x) := by
    have hu : G ((1 - A) (A.neumann x)) = G x := by
      rw [← ha.mul_ap hn hx, h.mul_neumann hc, MatOp.one_ap]
    rw [← hu, MatOp.sub_ap, MatOp.sub_ap, MatOp.one_ap, MatOp.one_ap, map_sub,
      hG.comm_ap row h.maps hk (hn.ap hx) hg, ← sub_sub, sub_add_cancel]
  rw [← map_add, ← he, ← hn.mul_ap ha hg, h.neumann_mul hc, MatOp.one_ap]

/-- Commutator of the inverse. -/
theorem comm_neumann (hG : GraphIBP G) (row : G.RowFin) (col : G.ColFin)
    (h : MBd 1 1 A c) (hc : c < 1) (hk : MMaps 1 1 (G ⊚ A - A ⊚ G)) :
    G ⊚ A.neumann - A.neumann ⊚ G = A.neumann ⊚ (G ⊚ A - A ⊚ G) ⊚ A.neumann :=
  MatOp.ext_col fun i => by
    simp only [MatOp.sub_col, MatOp.mul_col]
    have hx := (ball_unit (1 : Wt I) i).fits
    have hx' : Fits 1 (G (unit i)) := by rw [MatOp.ap_unit]; exact (col i).fits _
    exact sub_eq_iff_eq_add'.mpr (by
      simpa only [MatOp.ap_unit] using hG.neumann_ap row h hc hk hx hx')

end GraphIBP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
