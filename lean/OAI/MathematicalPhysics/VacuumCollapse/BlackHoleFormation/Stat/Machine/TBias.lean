module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.Tile
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Analytic normalization theorem

The bias solving the machine normalization equation exists uniquely
and is real analytic in the potential. We prove this via a nonlinear
Poisson equation, which serves for the linearization too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine

set_option autoImplicit false
noncomputable section
open scoped StableAttractors.Price

@[expose] public section

/-!
## Function spaces with decay of variations

Banach algebras used for analytic pressure. No topology required on
the index set; just relations at different scales.
-/

open Filter Set
open scoped Topology

structure Decay (α : Type) where
  rel : ℕ → α → α → Prop
  wt : ℕ → ℝ
  nn : ∀ n, 0 ≤ wt n

namespace Decay

variable {α : Type} {D : Decay α} {f g : α → ℝ} {r s : ℝ}

structure Bound (D : Decay α) (f : α → ℝ) (r : ℝ) : Prop where
  nn : 0 ≤ r
  val : ∀ a, |f a| ≤ r / 2
  diff : ∀ {n a b}, D.rel n a b → |f a - f b| ≤ r * D.wt n

theorem Bound.const (D : Decay α) (c : ℝ) : D.Bound (fun _ => c) (2 * |c|) :=
  ⟨by price only, fun _ => by price only, fun {n} _ _ _ => by price only [D.nn n]⟩

theorem Bound.add (hf : D.Bound f r) (hg : D.Bound g s) :
    D.Bound (fun a => f a + g a) (r+s) :=
  ⟨add_nonneg hf.nn hg.nn,
    fun a => by price only [hf.val a, hg.val a],
    fun e => by price only [hf.diff e, hg.diff e]⟩

theorem Bound.smul (hf : D.Bound f r) (c : ℝ) :
    D.Bound (fun a => c * f a) (|c| * r) :=
  ⟨mul_nonneg (abs_nonneg _) hf.nn, fun a => by price only [hf.val a],
    fun e => by price only [hf.diff e]⟩

theorem Bound.neg (hf : D.Bound f r) : D.Bound (fun a => -f a) r := by
  simpa using hf.smul (-1)

theorem Bound.mul (hf : D.Bound f r) (hg : D.Bound g s) :
    D.Bound (fun a => f a * g a) (r*s) := by
  refine ⟨mul_nonneg hf.nn hg.nn,
    fun a => by price only [hf.val a, hg.val a], ?_⟩
  intro n a b e
  price only [hf.val a, hg.val b, hf.diff e, hg.diff e]

theorem Bound.mono (hf : D.Bound f r) (h : r ≤ s) : D.Bound f s :=
  ⟨hf.nn.trans h, fun a => (hf.val a).trans (by price only [h]),
    fun e => (hf.diff e).trans (mul_le_mul_of_nonneg_right h (D.nn _))⟩

def alg (D : Decay α) : Subalgebra ℝ (α → ℝ) where
  carrier := {f | ∃ r, D.Bound f r}
  add_mem' := by rintro f g ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
  mul_mem' := by rintro f g ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.mul hg⟩
  algebraMap_mem' c := ⟨_, Bound.const D c⟩

def Space (D : Decay α) : Type := D.alg

instance : CommRing D.Space := inferInstanceAs (CommRing D.alg)
instance : Algebra ℝ D.Space := inferInstanceAs (Algebra ℝ D.alg)
instance : CoeFun D.Space (fun _ => α → ℝ) := ⟨fun f => f.1⟩

namespace Space

@[ext] theorem ext {f g : D.Space} (h : ∀ a, f a = g a) : f = g :=
  Subtype.ext (funext h)

variable (f g : D.Space) (a : α)

theorem add_apply : (f+g) a = f a + g a := rfl
theorem sub_apply : (f-g) a = f a - g a := rfl
theorem smul_apply (c : ℝ) : (c • f) a = c * f a := rfl
theorem one_apply : (1 : D.Space) a = 1 := rfl
theorem zero_apply : (0 : D.Space) a = 0 := rfl

theorem bound_lim {ι : Type} {l : Filter ι} [NeBot l]
    {f : ι → α → ℝ} {r : ι → ℝ} {f₀ : α → ℝ} {r₀ : ℝ}
    (hf : ∀ a, Tendsto (f · a) l (𝓝 (f₀ a))) (hr : Tendsto r l (𝓝 r₀))
    (h : ∀ᶠ i in l, D.Bound (f i) (r i)) : D.Bound f₀ r₀ :=
  ⟨ge_of_tendsto hr (h.mono fun _ b => b.nn),
    fun a => le_of_tendsto_of_tendsto (hf a).abs (hr.div_const _) (h.mono fun _ b => b.val a),
    fun e => le_of_tendsto_of_tendsto ((hf _).sub (hf _)).abs (hr.mul_const _)
      (h.mono fun _ b => b.diff e)⟩

def raw := sInf {r | D.Bound f r}

theorem least : IsLeast {r | D.Bound f r} f.raw := by
  have bdd : BddBelow {r | D.Bound f r} := ⟨0, fun _ h => h.nn⟩
  have cl : IsClosed {r | D.Bound f r} := by
    apply isClosed_iff_clusterPt.mpr
    intro r hr
    have : (𝓝[{r | D.Bound f r}] r).NeBot := hr
    exact bound_lim (l := 𝓝[{r | D.Bound f r}] r) (f := fun _ => f) (fun _ => tendsto_const_nhds)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin
  exact ⟨cl.csInf_mem f.2 bdd, fun _ h => csInf_le bdd h⟩

theorem valid : D.Bound f f.raw := f.least.1
def rn (D : Decay α) : RingNorm D.Space where
  toFun := raw
  map_zero' := by
    apply le_antisymm _ (valid _).nn
    simpa only [abs_zero, mul_zero] using (0 : D.Space).least.2 (Bound.const D 0)
  add_le' f g := (f+g).least.2 (f.valid.add g.valid)
  neg' f := by
    refine le_antisymm ((-f).least.2 f.valid.neg) ?_
    simpa only [neg_neg] using (- -f).least.2 (-f).valid.neg
  mul_le' f g := (f*g).least.2 (f.valid.mul g.valid)
  eq_zero_of_map_eq_zero' f hf := ext fun a => by
    rw [zero_apply]
    price only [f.valid.val a, hf]

instance : NormedCommRing D.Space where
  toNormedRing := (rn D).toNormedRing
  mul_comm := mul_comm

theorem bound : D.Bound f ‖f‖ := f.valid
theorem norm_le {r : ℝ} (h : D.Bound f r) : ‖f‖ ≤ r := f.least.2 h

instance : NormedAlgebra ℝ D.Space where
  norm_smul_le c f := (c • f).norm_le (f.bound.smul c)

theorem abs_le : |f a| ≤ ‖f‖ := by price only [f.bound.val a]

def evalAlg (D : Decay α) (a : α) : D.Space →ₐ[ℝ] ℝ where
  toFun f := f a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

end Space

def eval (D : Decay α) (a : α) : D.Space →L[ℝ] ℝ :=
  (Space.evalAlg D a).toLinearMap.mkContinuous 1 fun f => (f.abs_le a).trans (one_mul _).ge

theorem eval_apply (a : α) (f : D.Space) : D.eval a f = f a := rfl

instance : CompleteSpace D.Space := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have limits (a : α) : ∃ x, Tendsto (fun n => f n a) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete ((D.eval a).uniformContinuous.comp_cauchySeq hf)
  choose x hx using limits
  have step (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, D.Bound (fun a => f n a - x a) ε := by
    obtain ⟨N, h⟩ := Metric.cauchySeq_iff.mp hf ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    refine Space.bound_lim (fun a => tendsto_const_nhds.sub (hx a)) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (f n - f m).bound.mono (by rw [← dist_eq_norm]; exact (h n hn m hm).le)
  obtain ⟨n, hn⟩ := (step 1 one_pos).exists
  have mem := (f n).bound.add hn.neg
  simp only [← sub_eq_add_neg, sub_sub_cancel] at mem
  refine ⟨⟨x, _, mem⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [step _ (half_pos hε)] with n hn
  erw [dist_eq_norm]
  exact (Space.norm_le _ hn).trans_lt (half_lt_self hε)

theorem exp_apply (f : D.Space) (a : α) :
    NormedSpace.exp f a = Real.exp (f a) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ D.Space
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (Space.evalAlg D a) (D.eval a).continuous f

end Decay

/-! ### States and edges of a machine -/

open Finset
variable (M : Machine)

def root : M.state := Classical.choice M.inhabited

def digits (a : M.state) := Finset.range (M.step a).size

abbrev child (a : M.state) (i : ℕ) := (M.step a).child i

abbrev width (a : M.state) (i : ℕ) := (M.step a).width i

def θ := M.fade.choose_spec.choose

lemma θ_pos : 0 < M.θ := M.fade.choose_spec.choose_spec.1
lemma θ_lt : M.θ < 1 := M.fade.choose_spec.choose_spec.2.1
lemma θn (n : ℕ) : 0 ≤ M.θ ^ n := pow_nonneg M.θ_pos.le _

lemma digits_nonempty (a : M.state) : (M.digits a).Nonempty :=
  ⟨0, mem_range.mpr (M.step a).size_pos⟩

lemma count (a : M.state) : ((M.digits a).card : ℝ) ≤ 1/M.p := by
  apply (le_div_iff₀ M.p_pos).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun _ hi => (M.width_bound a (mem_range.mp hi)).1).trans
    (M.step a).sum_width.le

def states : Decay M.state := ⟨M.sync, (M.θ ^ ·), M.θn⟩

/-- We allow invalid digits for convenience, with no sync relations on them. -/
def edges : Decay (M.state × ℕ) :=
  ⟨fun n x y => M.sync n x.1 y.1 ∧ x.2 ∈ M.digits x.1 ∧ x.2 = y.2, (M.θ ^ ·), M.θn⟩

abbrev Node := M.states.Space
abbrev Edge := M.edges.Space

variable {M} {n : ℕ} {a b : M.state} {i : ℕ}

lemma sync_digits (e : M.sync n a b) : M.digits a = M.digits b := by
  rw [digits, digits, M.size_eq e]

lemma node_diff (h : M.Node) (e : M.sync n a b) :
    |h a - h b| ≤ ‖h‖ * M.θ ^ n := h.bound.diff e

lemma edge_diff (f : M.Edge) (e : M.sync n a b) (hi : i ∈ M.digits a) :
    |f (a, i) - f (b, i)| ≤ ‖f‖ * M.θ ^ n := f.bound.diff ⟨e, hi, rfl⟩

variable (M)

lemma cob_bound (h : M.Node) :
    M.edges.Bound (fun x => h (M.child x.1 x.2) - h x.1 - h M.root) (3 * ‖h‖) := by
  refine ⟨by price only, fun x => ?_, ?_⟩
  · price only [h.bound.val (M.child x.1 x.2), h.bound.val x.1, h.bound.val M.root]
  rintro n ⟨a, i⟩ ⟨b, j⟩ ⟨e, hi, hij⟩
  obtain rfl : i = j := hij
  have d := node_diff h (M.sync_child e i (mem_range.mp hi))
  rw [pow_succ] at d
  change _ ≤ _ * M.θ ^ n
  dsimp only [child] at *
  price only [d, node_diff h e, M.θ_lt, M.θn n]

set_option backward.isDefEq.respectTransparency.types false in
/-- Destination minus source, then subtract the value at root. -/
def cob : M.Node →L[ℝ] M.Edge :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨_, _, M.cob_bound h⟩
      map_add' := fun _ _ => Decay.Space.ext fun x => by
        simp only [Decay.Space.add_apply]
        price only
      map_smul' := fun _ _ => Decay.Space.ext fun x => by
        simp only [RingHom.id_apply, Decay.Space.smul_apply, mul_sub] }
    3 (fun h => Decay.Space.norm_le _ (M.cob_bound h))

set_option backward.isDefEq.respectTransparency.types false in
lemma cob_apply (h : M.Node) (a : M.state) (i : ℕ) :
    M.cob h (a, i) = h (M.child a i) - h a - h M.root := rfl

lemma sum_abs_bound {a : M.state} {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ M.digits a, |f i| ≤ C) :
    |∑ i ∈ M.digits a, f i| ≤ 1 / M.p * C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (M.count a) hC

lemma aggregate_bound (f : M.Edge) :
    M.states.Bound (fun a => ∑ i ∈ M.digits a, f (a, i)) (1 / M.p * ‖f‖) where
  nn := by price only [M.p_pos]
  val a := by
    rw [mul_div_assoc]
    exact M.sum_abs_bound (by price only) fun i _ => f.bound.val _
  diff e := by
    rw [← sync_digits e, ← sum_sub_distrib, mul_assoc]
    exact M.sum_abs_bound (mul_nonneg (norm_nonneg _) (M.θn _)) (fun i hi => edge_diff f e hi)

set_option backward.isDefEq.respectTransparency.types false in
/-- Sum over the valid digits. -/
def aggregate : M.Edge →L[ℝ] M.Node :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨_, _, M.aggregate_bound f⟩
      map_add' := fun _ _ => Decay.Space.ext fun _ => by
        simp only [Decay.Space.add_apply, sum_add_distrib]
      map_smul' := fun _ _ => Decay.Space.ext fun _ => by
        simp only [RingHom.id_apply, Decay.Space.smul_apply, mul_sum] }
    (1 / M.p) (fun f => Decay.Space.norm_le _ (M.aggregate_bound f))

lemma aggregate_apply (f : M.Edge) (a : M.state) :
    M.aggregate f a = ∑ i ∈ M.digits a, f (a, i) := rfl

/-! ### Basic potentials -/

open Real

variable {M}

lemma bounded_log (hi : i ∈ M.digits a) :
    log (M.width a i) ∈ Set.Icc (log M.p) (log (1 - M.p)) := by
  obtain ⟨hl, hu⟩ := M.width_bound a (mem_range.mp hi)
  exact ⟨log_le_log M.p_pos hl, log_le_log (M.p_pos.trans_le hl) hu⟩

lemma log_distance {x y p : ℝ} (hp : 0 < p) (hx : p ≤ x) (hy : p ≤ y) :
    |log x - log y| ≤ |x-y| / p := by
  have side {x y : ℝ} (hx : p ≤ x) (hy : p ≤ y) : log x - log y ≤ |x-y| / p := by
    have hx' := hp.trans_le hx
    have hy' := hp.trans_le hy
    rw [← log_div hx'.ne' hy'.ne']
    refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [div_sub_one hy'.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hp hy
  rw [abs_sub_le_iff]
  exact ⟨side hx hy, by rw [abs_sub_comm]; exact side hy hx⟩

variable (M)

/-- Build a potential given bounds on valid digits. -/
def potential (v : M.state → ℕ → ℝ) (B L : ℝ)
    (small : ∀ a i, i ∈ M.digits a → |v a i| ≤ B)
    (fade : ∀ n a b i, M.sync n a b → i ∈ M.digits a →
      |v a i - v b i| ≤ L * M.θ ^ n) : M.Edge :=
  ⟨fun x => if x.2 ∈ M.digits x.1 then v x.1 x.2 else 0, 2 * |B| + |L|, by
    refine ⟨by price only, ?_, ?_⟩
    · rintro ⟨a, i⟩
      dsimp
      split
      · price only [small a i ‹_›]
      · price only
    · rintro n ⟨a, i⟩ ⟨b, j⟩ ⟨e, hi, hij⟩
      obtain rfl : i = j := hij
      dsimp
      rw [ite_eq_left hi, ite_eq_left (sync_digits e ▸ hi)]
      exact (fade n a b i e hi).trans
        (mul_le_mul_of_nonneg_right (by price only) (M.θn _))⟩

def cost : M.Edge :=
  M.potential (fun a i => M.score (M.child a i) - M.score a)
    M.score_step.choose M.fade.choose
    (fun a i hi => M.score_step.choose_spec a i (mem_range.mp hi))
    (fun n a b i e hi => (M.fade.choose_spec.choose_spec.2.2 n a b e i (mem_range.mp hi)).2)

def lengthPot : M.Edge :=
  M.potential (fun a i => log (M.width a i))
    (-log M.p) (M.fade.choose / M.p)
    (fun _ _ hi => by price only [bounded_log hi, log_neg M.q_pos M.q_lt])
    (fun n a b i e hi => by
      have hi' : i ∈ M.digits b := sync_digits e ▸ hi
      apply (log_distance M.p_pos (M.width_bound a (mem_range.mp hi)).1
        (M.width_bound b (mem_range.mp hi')).1).trans
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (M.fade.choose_spec.choose_spec.2.2 n a b e i (mem_range.mp hi)).1 M.p_pos.le)

variable {M}

lemma cost_apply (hi : i ∈ M.digits a) :
    M.cost (a, i) = M.score (M.child a i) - M.score a := ite_eq_left hi

lemma lengthPot_apply (hi : i ∈ M.digits a) :
    M.lengthPot (a, i) = log (M.width a i) := ite_eq_left hi

end

/-!
## A nonlinear Poisson equation

Monotone translation-equivariant operators defined row by row, on the
states of a machine. We prove existence of an additive eigenfunction,
in the decay space, by the vanishing discount method. The two
applications are a log sum exp and its linearization.
-/

section

open Filter Set
open scoped Topology

attribute [local instance] Machine.inhabited

structure Rule (M : Machine) where
  row : M.state → (ℕ → ℝ) → ℝ
  comp : ∀ a x y c, (∀ i ∈ M.digits a, x i ≤ y i + c) → row a x ≤ row a y + c
  D : ℝ
  zero : ∀ a, |row a (fun _ => 0)| ≤ D
  p : ℝ
  pos : 0 < p
  lower : ∀ a x, (∀ i ∈ M.digits a, 0 ≤ x i) →
    ∀ i ∈ M.digits a, p * x i - D ≤ row a x
  L : ℝ
  nonneg : 0 ≤ L
  fade : ∀ n a b, M.sync n a b → ∀ x R, 0 ≤ R → (∀ i ∈ M.digits a, |x i| ≤ R) →
    |row a x - row b x| ≤ L * (1+R) * M.θ ^ n

namespace Rule

variable {M : Machine} (A : M.Rule)

/-- Additive eigenproblem normalized by taking the unknown constant equal
to the value at root. -/
def Solution (h : M.Node) : Prop :=
  ∀ a, A.row a (fun i => h (M.child a i)) = h a + h M.root

lemma D_nn : 0 ≤ A.D := (abs_nonneg _).trans (A.zero M.root)

lemma close (a : M.state) {x y : ℕ → ℝ} {c : ℝ}
    (h : ∀ i ∈ M.digits a, |x i - y i| ≤ c) : |A.row a x - A.row a y| ≤ c :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr
    (A.comp _ _ _ _ fun i hi => by price only [h i hi]),
    sub_le_iff_le_add'.mpr (A.comp _ _ _ _ fun i hi => by price only [h i hi])⟩

lemma shift (a : M.state) (x : ℕ → ℝ) (c : ℝ) :
    A.row a (fun i => x i - c) = A.row a x - c :=
  le_antisymm (A.comp a _ x (-c) fun _ _ => le_rfl)
    (sub_le_iff_le_add.mpr (A.comp a _ _ c fun _ _ => by rw [sub_add_cancel]))

/-- Comparing eigenvalues. -/
lemma compare (B : M.Rule) {h g : M.Node} (s : A.Solution h) (t : B.Solution g)
    {d : ℝ} (le : ∀ a x, A.row a x ≤ B.row a x + d) :
    h M.root ≤ g M.root + d := by
  let m := ⨆ a, h a - g a
  have bdd : BddAbove (range fun a => h a - g a) := by
    refine ⟨‖h‖ + ‖g‖, ?_⟩
    rintro _ ⟨a, rfl⟩
    price only [h.abs_le a, g.abs_le a]
  have new : m ≤ m + g M.root - h M.root + d := by
    refine ciSup_le fun a => ?_
    have comp := A.comp a (fun i => h (M.child a i)) (fun i => g (M.child a i)) m
      (fun _ _ => sub_le_iff_le_add'.mp (le_ciSup bdd _))
    price only [s a, t a, comp, le a (fun i => g (M.child a i))]
  price only [new]

/-! ### Range estimate

If h has residual bounded by D, then
* from a high state one child must remain high;
* from a state near the bottom, **every** child remains near the bottom
  (up to a fixed factor and an error proportional to D).

Starting high, we align phases with a state arbitrarily near the bottom.
Two steps allow synchronizing high to low; we can continue for any fixed n,
getting the following estimate in terms of variation at age n.
-/

def Approx (h : M.state → ℝ) : Prop :=
  ∀ a, |A.row a (fun i => h (M.child a i)) - h a| ≤ A.D

lemma bound_at (n : ℕ) :
    ∃ K, ∀ (h : M.state → ℝ) (v : ℝ), A.Approx h → BddBelow (range h) →
      |h M.root| ≤ A.D →
      (∀ a b, M.sync n a b → |h a - h b| ≤ v) →
      ∀ a, |h a| ≤ K * A.D + v := by
  let C := 2 * A.D
  let B := A.p⁻¹ + 1
  have c : 0 ≤ C := mul_nonneg zero_le_two A.D_nn
  have bpos : 0 < B := add_pos (inv_pos.mpr A.pos) one_pos
  refine ⟨1 + 2 * (M.period + 2 + n + B ^ (n+2) : ℝ), ?_⟩
  intro h v approx bdd start near
  let m := iInf h
  let low (b : M.state) := h b - m + C
  have floor (b) : m ≤ h b := ciInf_le bdd b

  have high (a) : ∃ i ∈ M.digits a, h a ≤ h (M.child a i) + C := by
    obtain ⟨i, hi, top⟩ := Finset.exists_max_image _ (fun i => h (M.child a i))
      (M.digits_nonempty a)
    have comp := A.comp a (fun i => h (M.child a i)) (fun _ => 0) (h (M.child a i))
      (fun j hj => by simpa using top j hj)
    exact ⟨i, hi, by unfold C; price only [approx a, comp, A.zero a]⟩

  have stay (b) {i} (hi : i ∈ M.digits b) : low (M.child b i) ≤ B * low b := by
    have lb := A.lower b (fun j => h (M.child b j) - m)
      (fun _ _ => sub_nonneg.mpr (floor _)) i hi
    rw [A.shift] at lb
    unfold low C B
    price only [lb, approx b, floor b, A.pos]

  have align (a b) :
      ∃ x, M.phase x % M.period = M.phase b % M.period ∧
        h a ≤ h x + M.period * C := by
    have advance (k : ℕ) :
        ∃ x, M.phase x % M.period = (M.phase a + k) % M.period ∧
          h a ≤ h x + k * C := by
      induction k with
      | zero => exact ⟨a, rfl, by simp⟩
      | succ k ih =>
        obtain ⟨x, ex, hx⟩ := ih
        obtain ⟨i, hi, ge⟩ := high x
        refine ⟨M.child x i, (M.phase_step _ _ (Finset.mem_range.mp hi)).trans ?_, ?_⟩
        · rw [← Nat.mod_add_mod, ex, Nat.mod_add_mod]; rfl
        · rw [Nat.cast_succ]
          price only [ge, hx]
    have lt := Nat.mod_lt (M.phase a) M.period_pos
    let k := (M.period - M.phase a % M.period + M.phase b) % M.period
    obtain ⟨x, ex, hx⟩ := advance k
    refine ⟨x, ex.trans ?_, hx.trans ?_⟩
    · unfold k
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, ← Nat.add_assoc,
        Nat.add_sub_of_le lt.le, Nat.add_mod_left]
    · price only [c, show k < M.period from Nat.mod_lt _ M.period_pos]

  have follow (k t : ℕ) (age : t+k = n) (a b) (e : M.sync t a b) :
      h a ≤ m + k * C + v + B ^ k * low b := by
    induction k generalizing t a b with
    | zero =>
      rw [Nat.add_zero] at age
      rw [age] at e
      rw [pow_zero, Nat.cast_zero]
      unfold low
      price only [near _ _ e, c]
    | succ k ih =>
      obtain ⟨i, hi, ge⟩ := high a
      have e' : M.sync (t+1) (M.child a i) (M.child b i) :=
        M.sync_child e i (Finset.mem_range.mp hi)
      have next := ih _ (by omega) _ _ e'
      have hb := stay b (i := i) (sync_digits e ▸ hi)
      rw [Nat.cast_succ, pow_succ]
      price only [ge, next, hb, bpos]

  have pair (a b) :
      h a ≤ m + (M.period + 2 + n : ℝ) * C + v + B ^ (n+2) * low b := by
    obtain ⟨x, ex, hx⟩ := align a b
    obtain ⟨i, hi, h1⟩ := high x
    obtain ⟨j, hj, h2⟩ := high (M.child x i)
    obtain ⟨r, hr, s, hs, e⟩ := M.imitate x b ex
      i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have h3 := follow n 0 (zero_add _) (M.child (M.child x i) j) (M.child (M.child b r) s) e
    rw [pow_succ, pow_succ]
    price only [hx, h1, h2, h3, stay b (Finset.mem_range.mpr hr),
      stay (M.child b r) (Finset.mem_range.mpr hs), bpos]

  have gap (a) :
      h a ≤ m + (M.period + 2 + n : ℝ) * C + v + B ^ (n+2) * C := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt
      (show m < m + ε / (B ^ (n+2)) by price only [bpos, hε])
    have p := pair a b
    unfold low at p
    have hb' := (lt_div_iff₀' (pow_pos bpos (n+2))).mp (sub_lt_iff_lt_add'.mpr hb)
    rw [mul_add, add_comm (_ * (_ - _)), ← add_assoc] at p
    exact p.trans (add_le_add le_rfl hb'.le)

  intro a
  have u := gap a
  have v' := gap M.root
  unfold C at u v'
  price only [floor a, floor M.root, start, u, v']

/-- Rigidity in the homogeneous case. -/
lemma rigid (zero : A.D = 0) (h : M.Node) (s : A.Solution h) : h = 0 := by
  have z : A.Solution 0 := by
    intro a
    simp only [Decay.Space.zero_apply, add_zero]
    price only [zero, A.zero a]
  have start : h M.root = 0 := by
    have le : ∀ a x, A.row a x ≤ A.row a x + 0 := fun _ _ => (add_zero _).ge
    have p := A.compare A s z le
    have q := A.compare A z s le
    simp only [Decay.Space.zero_apply] at p q
    price only [p, q]
  have ap : A.Approx h := fun a => by rw [s, start, add_zero, sub_self, abs_zero, zero]
  have bdd : BddBelow (range h) := by
    refine ⟨-‖h‖, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (abs_le.mp (h.abs_le a)).1
  refine Decay.Space.ext fun a => ?_
  have tend : Tendsto (fun n : ℕ => ‖h‖ * M.θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.θ_pos.le M.θ_lt).const_mul ‖h‖
  rw [Decay.Space.zero_apply]
  suffices |h a| ≤ 0 by price only [this]
  apply ge_of_tendsto' tend
  intro n
  obtain ⟨K, bd⟩ := A.bound_at n
  simpa only [zero, mul_zero, zero_add] using bd h (‖h‖ * M.θ ^ n) ap bdd
    (by rw [start, abs_zero, zero]) (fun _ _ e => node_diff h e) a

/-! ### Vanishing discount -/

/-- We recenter already at β < 1; this normalization lets β = 1
recover Solution. -/
def Discount (β : ℝ) (h : M.state → ℝ) : Prop :=
  ∀ a, A.row a (fun i => β * h (M.child a i)) = h a + β * h M.root

variable {β : ℝ}

/-- Solve by monotonicity in a box; recover β-independent
bounds on root and residual. -/
lemma discounted (nn : 0 ≤ β) (lt : β < 1) :
    ∃ h, A.Discount β h ∧ A.Approx h ∧ |h M.root| ≤ A.D ∧
      ∃ R, ∀ a, |h a| ≤ R := by
  let T := A.D / (1 - β)
  have t : 0 ≤ T := div_nonneg A.D_nn (sub_pos.mpr lt).le
  have eq : (1 - β) * T = A.D := mul_div_cancel₀ _ (sub_pos.mpr lt).ne'
  let X := M.state → Icc (-T) T
  let val (f : X) (a) := A.row a (fun i => β * f (M.child a i))
  have bound (f : X) (a) : val f a ∈ Icc (-T) T := by
    have e : |val f a - A.row a (fun _ => 0)| ≤ β * T :=
      A.close _ fun i _ => by price only [(f (M.child a i)).2, nn]
    price only [A.zero a, e, eq]
  let F : X →o X := {
    toFun := fun f a => ⟨_, bound f a⟩
    monotone' := by
      intro f g h a
      change val f a ≤ val g a
      refine le_trans (A.comp a _ _ 0 fun i _ => ?_) (show val g a + 0 ≤ _ from (add_zero _).le)
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (h _) nn }
  let : Fact (-T ≤ T) := ⟨by price only [t]⟩
  let g (a) := (OrderHom.lfp F a : ℝ)
  have fix (a) : A.row a (fun i => β * g (M.child a i)) = g a :=
    congrArg (fun f : X => (f a : ℝ)) F.map_lfp
  have bd (a) : |g a| ≤ T := abs_le.mpr (OrderHom.lfp F a).2
  have small (a) : |g a - β * g a| ≤ A.D := by price only [bd a, lt, eq]
  refine ⟨fun a => g a - β * g M.root, ?_, ?_, small _, 2*T,
    fun a => by price only [bd a, bd M.root, nn, lt]⟩
  · intro a
    simp only [mul_sub]
    rw [A.shift, fix]
    price only
  · intro a
    rw [A.shift, sub_sub_sub_cancel_right]
    conv_lhs => rhs; rhs; rw [← fix]
    exact A.close a fun i _ => small _

def E := A.L / (1 - M.θ)

lemma E_nn : 0 ≤ A.E := div_nonneg A.nonneg (sub_pos.mpr M.θ_lt).le

/-- Propagate differences along synchronizing digits.
This turns decay in the row operator into decay for h. -/
lemma variation (nn : 0 ≤ β) (lt : β < 1) {h} (eq : A.Discount β h)
    {R} (bd : ∀ a, |h a| ≤ R) (n a b) (e : M.sync n a b) :
    |h a - h b| ≤ A.E * (1+R) * M.θ ^ n := by
  have r := (abs_nonneg _).trans (bd a)
  let v (n : ℕ) := A.E * (1+R) * M.θ ^ n
  have vnn (n) : 0 ≤ v n := mul_nonneg
    (mul_nonneg A.E_nn (add_nonneg zero_le_one r)) (M.θn _)
  have recu (n) : v (n+1) + A.L * (1+R) * M.θ ^ n = v n := by
    have : (1-M.θ) * A.E = A.L := mul_div_cancel₀ _ (sub_pos.mpr M.θ_lt).ne'
    unfold v
    rw [← this, pow_succ]
    price only
  have tend := ((tendsto_pow_atTop_nhds_zero_of_lt_one nn lt).mul_const (2*R)).const_add (v n)
  rw [zero_mul, add_zero] at tend
  apply ge_of_tendsto' tend
  intro k
  change |h a - h b| ≤ v n + β ^ k * (2*R)
  clear tend
  induction k generalizing n a b with
  | zero =>
    rw [pow_zero]
    price only [bd a, bd b, vnn n]
  | succ k ih =>
    let row (a i) := β * h (M.child a i)
    have p : |A.row a (row a) - A.row a (row b)| ≤ β * (v (n+1) + β ^ k * (2*R)) :=
      A.close a fun i hi => by
        unfold row
        rw [← mul_sub, abs_mul, abs_of_nonneg nn]
        exact mul_le_mul_of_nonneg_left (ih _ _ _ (M.sync_child e i (Finset.mem_range.mp hi))) nn
    have q := A.fade n a b e (row b) R r (fun i _ => by
      unfold row
      price only [bd (M.child b i), nn, lt])
    unfold row at p q
    rw [eq] at p q
    rw [pow_succ]
    price only [p, q, recu n, vnn (n+1), lt]

lemma uniform :
    ∃ C, ∀ β ∈ Ico (0 : ℝ) 1, ∃ h, A.Discount β h ∧ M.states.Bound h C := by
  -- Choose age m at which the sync variation sees only half of the range.
  have tend : Tendsto (fun n : ℕ => A.E * M.θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.θ_pos.le M.θ_lt).const_mul A.E
  obtain ⟨m, small⟩ := (tend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by price only))).exists
  change A.E * M.θ ^ m < 1 / 2 at small
  obtain ⟨K, k⟩ := A.bound_at m
  let S := 2 * K * A.D + 1
  let C := max (2*S) (A.E * (1+S))
  have c₁ : 2*S ≤ C := le_max_left _ _
  have c₂ : A.E * (1+S) ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  rintro β ⟨nn, lt⟩
  obtain ⟨h, eq, ap, start, T, raw⟩ := A.discounted nn lt
  let R := ⨆ a, |h a|
  have bd (a) : |h a| ≤ R := le_ciSup (f := fun a => |h a|) ⟨T, by
    rintro _ ⟨b, rfl⟩; exact raw b⟩ a
  have r : 0 ≤ R := (abs_nonneg _).trans (bd M.root)
  have boost : R ≤ K * A.D + A.E * (1+R) * M.θ ^ m :=
    ciSup_le <| k h _ ap
      ⟨-R, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (bd a)).1⟩
      start (A.variation nn lt eq bd m)
  have improved : R ≤ S := by
    unfold S
    price only [small, boost, r]
  have good (a) : |h a| ≤ S := (bd a).trans improved
  exact ⟨h, eq, by price only [r, improved, c₁],
    fun a => (good a).trans (by price only [c₁]),
    fun e => (A.variation nn lt eq good _ _ _ e).trans
      (mul_le_mul_of_nonneg_right c₂ (M.θn _))⟩

lemma tendsto (a) {u : ℝ → ℕ → ℝ} {l : Filter ℝ} {x : ℕ → ℝ}
    (h : ∀ i, Tendsto (u · i) l (𝓝 (x i))) :
    Tendsto (fun z => A.row a (u z)) l (𝓝 (A.row a x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : ∀ᶠ z in l, ∀ i ∈ M.digits a, dist (u z i) (x i) < ε/2 :=
    (eventually_all_finset _).mpr fun i _ => Metric.tendsto_nhds.mp (h i) _ (half_pos hε)
  filter_upwards [e] with z hz
  rw [Real.dist_eq]
  exact (A.close a fun i hi => (hz i hi).le).trans_lt (half_lt_self hε)

/-- Pointwise compactness gives an undiscounted solution. -/
lemma solve : ∃ h, A.Solution h := by
  obtain ⟨C, sol⟩ := A.uniform
  choose! h eq bd using sol
  let l := Ultrafilter.of (𝓝[<] (1 : ℝ))
  have near : ∀ᶠ β in (l : Filter ℝ), β ∈ Ico (0 : ℝ) 1 :=
    Ultrafilter.of_le _ (Ico_mem_nhdsLT zero_lt_one)
  have limβ : Tendsto (fun β => β) l (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have lim (a) : ∃ x, Tendsto (h · a) l (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := -(C/2)) (b := C/2)).ultrafilter_le_nhds
      (l.map (h · a)) (le_principal_iff.mpr <| show ∀ᶠ β in (l : Filter ℝ), _ from
        near.mono fun _ hb => abs_le.mp ((bd _ hb).val a))
    exact ⟨x, hx⟩
  choose g hg using lim
  refine ⟨⟨g, _, Decay.Space.bound_lim hg tendsto_const_nhds
    (near.mono fun _ => bd _)⟩, fun a => ?_⟩
  have mul (b) : Tendsto (fun β => β * h β b) l (𝓝 (g b)) := by
    simpa only [one_mul] using limβ.mul (hg b)
  exact tendsto_nhds_unique_of_eventuallyEq
    (A.tendsto a (fun i => mul (M.child a i))) ((hg a).add (mul M.root))
    (near.mono fun _ hb => eq _ hb a)

end Rule
end

/-!
## Bias and pressure

We solve the normalization equation for an arbitrary edge potential v.
The weights
  exp(v + h(destination) - h(source) - k)
should sum to one at each source. Here k, the pressure, is the value
at the root of the unknown h (the bias).

Apply the Rule theory first to log-sum-exp for existence, then to the
linearized operator; use the implicit function theorem for analyticity.
-/

open Filter Finset Real
open scoped Topology

variable {M : Machine}

section Log

variable {s : Finset ℕ}

def lse (s : Finset ℕ) (x : ℕ → ℝ) := log (∑ i ∈ s, exp (x i))

lemma lse_exp (hs : s.Nonempty) (x : ℕ → ℝ) :
    exp (lse s x) = ∑ i ∈ s, exp (x i) :=
  exp_log (sum_pos (fun _ _ => exp_pos _) hs)

lemma lse_compare (hs : s.Nonempty) {x y : ℕ → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, x i ≤ y i + c) : lse s x ≤ lse s y + c := by
  rw [← exp_le_exp, exp_add, lse_exp hs, lse_exp hs, sum_mul]
  exact sum_le_sum fun i hi => by rw [← exp_add, exp_le_exp]; exact h i hi

lemma lse_lower {i} (hi : i ∈ s) (x : ℕ → ℝ) : x i ≤ lse s x := by
  rw [← exp_le_exp, lse_exp ⟨i, hi⟩]
  exact single_le_sum (fun _ _ => (exp_pos _).le) hi

def nonlinear (v : M.Edge) : M.Rule where
  row a x := lse (M.digits a) (fun i => v (a,i) + x i)
  comp a x y _ h := lse_compare (M.digits_nonempty a)
    fun i hi => by price only [h i hi]
  D := ‖v‖ + 1/M.p
  p := 1
  pos := zero_lt_one
  lower a x _ i hi := le_trans (by price only [v.abs_le (a,i), M.p_pos]) (lse_lower hi _)
  L := ‖v‖
  nonneg := norm_nonneg v
  zero a := by
    simp only [add_zero]
    rw [abs_le]
    constructor
    · obtain ⟨i, hi⟩ := M.digits_nonempty a
      exact le_trans (by price only [v.abs_le (a,i), M.p_pos]) (lse_lower hi _)
    · rw [← exp_le_exp, lse_exp (M.digits_nonempty a), add_comm, exp_add]
      calc
        _ ≤ ∑ _i ∈ M.digits a, exp ‖v‖ :=
          sum_le_sum fun i _ => exp_le_exp.mpr (abs_le.mp (v.abs_le (a,i))).2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          price only [M.count a, add_one_le_exp (1/M.p)]
  fade n a b e x R r _ := by
    rw [← sync_digits e, abs_sub_le_iff]
    constructor <;> apply sub_le_iff_le_add'.mpr <;>
      apply lse_compare (M.digits_nonempty a) <;>
      intro i hi <;> price only [edge_diff v e hi, r, M.θn n]

end Log

def weights (v : M.Edge) (h : M.Node) : M.Edge :=
  NormedSpace.exp (v + M.cob h)

def equation (x : M.Edge × M.Node) : M.Node :=
  M.aggregate (weights x.1 x.2)

lemma weights_apply (v : M.Edge) (h : M.Node) (a : M.state) (i : ℕ) :
    weights v h (a,i) =
      exp (v (a,i) + (h (M.child a i) - h a - h M.root)) := by
  rw [weights, Decay.exp_apply, Decay.Space.add_apply, cob_apply]

lemma Sol_zero (A : M.Rule) (h : M.Node) :
    A.Solution h ↔ ∀ a, A.row a (fun i => M.cob h (a,i)) = 0 := by
  unfold Rule.Solution
  simp only [cob_apply, A.shift, sub_sub, sub_eq_zero]

lemma equation_iff (v : M.Edge) (h : M.Node) :
    equation (v,h) = 1 ↔ ∀ a, ∑ i ∈ M.digits a, weights v h (a,i) = 1 :=
  ⟨fun e a => congrArg (fun f : M.Node => f a) e, fun t => Decay.Space.ext t⟩

lemma solution_iff (v : M.Edge) (h : M.Node) :
    (nonlinear v).Solution h ↔ equation (v,h) = 1 := by
  rw [Sol_zero, equation_iff]
  apply forall_congr'
  intro a
  rw [← exp_eq_exp, exp_zero]
  simp only [nonlinear, lse_exp (M.digits_nonempty a), cob_apply, weights_apply]

public def bias (v : M.Edge) : M.Node := (nonlinear v).solve.choose

lemma bias_solution (v : M.Edge) : (nonlinear v).Solution (bias v) :=
  (nonlinear v).solve.choose_spec

lemma bias_equation (v : M.Edge) : equation (v, bias v) = 1 :=
  (solution_iff ..).mp (bias_solution v)

public lemma bias_compare (v w : M.Edge) {d : ℝ}
    (le : ∀ a, ∀ i ∈ M.digits a, v (a,i) ≤ w (a,i) + d) :
    bias v M.root ≤ bias w M.root + d := by
  apply Rule.compare _ _ (bias_solution v) (bias_solution w)
  intro a x
  exact lse_compare (M.digits_nonempty a) (fun i hi => by price only [le a i hi])

/-! ### The linearized equation -/

def prob (v : M.Edge) := weights v (bias v)

lemma prob_sum (v : M.Edge) (a) :
    ∑ i ∈ M.digits a, prob v (a,i) = 1 :=
  (equation_iff ..).mp (bias_equation v) a

lemma prob_lo (v : M.Edge) (a) (i) :
    exp (-‖v + M.cob (bias v)‖) ≤ prob v (a,i) := by
  rw [prob, weights, Decay.exp_apply, exp_le_exp]
  exact (abs_le.mp (Decay.Space.abs_le ..)).1

lemma prob_nn (v : M.Edge) (a) (i) : 0 ≤ prob v (a,i) :=
  (exp_pos _).le.trans (prob_lo ..)

def linear (v : M.Edge) (y : M.Node) : M.Rule where
  row a x := (∑ i ∈ M.digits a, prob v (a,i) * x i) - y a
  D := ‖y‖
  zero a := by
    simp only [mul_zero, sum_const_zero, zero_sub, abs_neg]
    exact y.abs_le a
  p := exp (-‖v + M.cob (bias v)‖)
  pos := exp_pos _
  comp a x z c hx := by
    have le := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (prob_nn v a i))
    simp only [mul_add, sum_add_distrib, ← sum_mul, prob_sum, one_mul] at le
    price only [le]
  lower a x hx i hi := by
    apply sub_le_sub _ (abs_le.mp (y.abs_le a)).2
    exact (mul_le_mul_of_nonneg_right (prob_lo ..) (hx i hi)).trans
      (single_le_sum (fun j hj => mul_nonneg (prob_nn v a j) (hx j hj)) hi)
  L := ‖y‖ + 1 / M.p * ‖prob v‖
  nonneg := by price only [M.p_pos]
  fade n a b e x R r hx := by
    rw [← sync_digits e, sub_sub_sub_comm, ← sum_sub_distrib]
    apply (abs_sub _ _).trans
    have s := M.sum_abs_bound (C := ‖prob v‖ * M.θ ^ n * R)
      (f := fun i => prob v (a,i) * x i - prob v (b,i) * x i)
      (by price only [M.θn n, r]) (a := a)
      (fun i hi => by price only [hx i hi, edge_diff (prob v) e hi])
    apply (add_le_add s (node_diff y e)).trans
    price only [r, M.θn n, M.p_pos]

lemma ker (v : M.Edge) (g : M.Node)
    (h : ∀ a, ∑ i ∈ M.digits a, prob v (a,i) * M.cob g (a,i) = 0) : g = 0 := by
  apply (linear v 0).rigid (show ‖(0 : M.Node)‖ = 0 from norm_zero)
  rw [Sol_zero]
  simpa only [linear, Decay.Space.zero_apply, sub_zero] using h

/-- Two solutions would give a multiplicative ratio; after the eigenvalues
are seen to agree, this ratio minus one belongs to the linear kernel. -/
lemma bias_unique {v : M.Edge} {h : M.Node} (s : equation (v,h) = 1) :
    h = bias v := by
  have t := (solution_iff ..).mpr s
  have root : h M.root = bias v M.root := by
    have le : ∀ a x, (nonlinear v).row a x ≤ (nonlinear v).row a x + 0 :=
      fun _ _ => (add_zero _).ge
    price only [Rule.compare _ _ t (bias_solution v) le, Rule.compare _ _ (bias_solution v) t le]
  let r := NormedSpace.exp (h - bias v)
  have r_apply (a) : r a = exp (h a - bias v a) := Decay.exp_apply _ _
  have one : r M.root = 1 := by rw [r_apply, root, sub_self, exp_zero]
  have k : r - 1 = 0 := by
    apply ker v
    intro a
    have ratio (i) : prob v (a,i) * r (M.child a i) = weights v h (a,i) * r a := by
      rw [prob, weights_apply, weights_apply, r_apply, r_apply, ← exp_add, ← exp_add, exp_eq_exp]
      price only [root]
    simp only [cob_apply, Decay.Space.sub_apply, Decay.Space.one_apply, one, sub_self, sub_zero,
      sub_sub_sub_cancel_right, mul_sub, ratio, sum_sub_distrib, ← sum_mul, prob_sum,
      (equation_iff ..).mp s a]
  refine Decay.Space.ext fun a => ?_
  rw [← sub_eq_zero, ← exp_eq_exp, exp_zero, ← r_apply, sub_eq_zero.mp k]
  rfl

open scoped ContDiff

public lemma analytic_solve {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : E × F → F} (x : E × F) (a : AnalyticAt ℝ P x)
    (inv : Function.Bijective (fderiv ℝ P x ∘L .inr ℝ E F)) :
    ∃ g : E → F, AnalyticAt ℝ g x.1 ∧ g x.1 = x.2 ∧
      ∀ᶠ y in 𝓝 x.1, P (y, g y) = P x := by
  have cd : ContDiffAt ℝ ω P x := a.contDiffAt
  have nz : (ω : ℕ∞ω) ≠ 0 := by simp
  have i : (fderiv ℝ P x ∘L .inr ℝ E F).IsInvertible :=
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.mpr inv.1) (LinearMap.range_eq_top.mpr inv.2), rfl⟩
  exact ⟨_, (cd.contDiffAt_implicitFunction nz i).analyticAt,
    cd.implicitFunction_apply_self nz i, cd.eventually_apply_implicitFunction nz i⟩

def exponentMap (M : Machine) : M.Edge × M.Node →L[ℝ] M.Edge :=
  .fst ℝ _ _ + M.cob ∘L .snd ℝ _ _

lemma linearization (v : M.Edge) (g : M.Node) (a : M.state) :
    fderiv ℝ equation (v, bias v) (0,g) a =
      ∑ i ∈ M.digits a, prob v (a,i) * M.cob g (a,i) := by
  change fderiv ℝ (M.aggregate ∘ NormedSpace.exp ∘ exponentMap M) _ _ _ = _
  rw [(M.aggregate.hasFDerivAt.comp _
    (hasFDerivAt_exp.comp _ (exponentMap M).hasFDerivAt)).fderiv]
  change M.aggregate (prob v * (0 + M.cob g)) a = _
  rw [zero_add]
  rfl

public lemma analytic_bias (v : M.Edge) : AnalyticAt ℝ bias v := by
  have an : AnalyticAt ℝ equation (v, bias v) :=
    (M.aggregate.analyticAt _).comp ((NormedSpace.exp_analytic _).comp ((exponentMap M).analyticAt _))
  have inv : Function.Bijective (fderiv ℝ equation (v, bias v) ∘L .inr ℝ _ _) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro g eq
      change fderiv ℝ equation (v, bias v) (0,g) = 0 at eq
      apply ker v
      intro a
      rw [← linearization, eq]
      rfl
    · intro y
      obtain ⟨g, sol⟩ := (linear v y).solve
      refine ⟨g, Decay.Space.ext fun a => ?_⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, linearization]
      exact sub_eq_zero.mp ((Sol_zero ..).mp sol a)
  obtain ⟨g, ag, -, ev⟩ := analytic_solve _ an inv
  apply ag.congr
  filter_upwards [ev] with y hy
  exact bias_unique (hy.trans (bias_equation v))

public lemma bias_mass (v : M.Edge) (a) :
    ∑ i ∈ M.digits a,
      exp (v (a,i) + bias v (M.child a i) - bias v a - bias v M.root) = 1 := by
  simpa only [prob, weights_apply, add_sub_assoc] using prob_sum v a

public lemma bias_lengthPot (M : Machine) : bias M.lengthPot = 0 := by
  symm
  apply bias_unique
  rw [equation_iff]
  intro a
  simp only [weights_apply, Decay.Space.zero_apply, sub_self, add_zero]
  refine Eq.trans ?_ (M.step a).sum_width
  apply sum_congr rfl
  intro i hi
  rw [lengthPot_apply hi, exp_log ((M.step a).width_pos (mem_range.mp hi))]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine
