module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weighted recurrences

Background definitions for exponential dichotomy without spectral calculus. `p` is
a gauge defining the state space on which we look for homogeneous solutions with
specified growth. `q` will be a (possibly stronger) regularity for right-hand sides,
allowing a derivative loss. Rates are logarithmic (positive for forward growth).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green

set_option autoImplicit false

public section

noncomputable section

open Real (exp)
open Ultra

variable {E : Type}

@[expose] def weight (r : ℝ) (n : ℤ) : ℝ := exp (n * r)

@[expose] def window (p : Gauge E) (r : ℝ) (I : Set ℤ) : Gauge (ℤ → E) :=
  ⟨fun x M => 0 ≤ M ∧ ∀ n ∈ I, p (x n) (M * weight r n)⟩

/-- Exponential weight, past (including zero). -/
abbrev past (p : Gauge E) (r : ℝ) := window p r (Set.Iic 0)

/-- Exponential weight, whole line. -/
abbrev full (p : Gauge E) (r : ℝ) := window p r Set.univ

variable [AddCommGroup E] [Module ℝ E]

@[expose] def advance (k : ℤ) : Module.End ℝ (ℤ → E) where
  toFun x n := x (n + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Recurrence residual; indexed by the *target* index. -/
@[expose] def defect (A : Module.End ℝ E) : Module.End ℝ (ℤ → E) where
  toFun x n := x n - A (x (n - 1))
  map_add' x y := by
    funext n; simp only [Pi.add_apply, map_add, add_sub_add_comm]
  map_smul' a x := by
    funext n; simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

theorem defect_apply (A : Module.End ℝ E) (x : ℤ → E) (n : ℤ) :
    defect A x n = x n - A (x (n - 1)) := rfl

theorem defect_succ (A : Module.End ℝ E) (x : ℤ → E) (n : ℤ) :
    defect A x (n + 1) = x (n + 1) - A (x n) := by
  rw [defect_apply, add_sub_cancel_right]

/-- Endpoints of past homogeneous histories. -/
@[expose] def Past (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ x, (past p r).mem x ∧ defect A x = 0 ∧ x 0 = v}

/-- Forward bounded at the rate. -/
@[expose] def Stable (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ C, ∀ n : ℕ, p ((A ^ n) v) (C * weight r n)}

/-- No two-sided homogeneous orbit bounded at the rate. -/
@[expose] def Gap (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Prop :=
  Disjoint (Past p A r) (Stable p A r)

structure Projects (p : Gauge E) (A : Module.End ℝ E) (r : ℝ)
    (π : Module.End ℝ E) : Prop where
  mem (x : E) : π x ∈ Past p A r
  fixes : ∀ ⦃x⦄, x ∈ Past p A r → π x = x
  kill : ∀ ⦃x⦄, x ∈ Stable p A r → π x = 0

/-- Algebraic projection killing Stable. -/
def proj (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Module.End ℝ E :=
  Classical.epsilon (Projects p A r)

theorem proj_of_exists {p : Gauge E} {A : Module.End ℝ E} {r : ℝ}
    (h : ∃ π, Projects p A r π) : Projects p A r (proj p A r) :=
  Classical.epsilon_spec h

/-- Past-space frame. Think of the n-dimensional slow bundle. -/
structure Frame (E : Type) [AddCommGroup E] [Module ℝ E] (n : ℕ) where
  emb : (Fin n → ℝ) →ₗ[ℝ] E
  get : E →ₗ[ℝ] (Fin n → ℝ)
  action : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)

structure Frames (p : Gauge E) (A : Module.End ℝ E) (r : ℝ)
    {n : ℕ} (f : Frame E n) : Prop where
  left : ∀ x, f.get (f.emb x) = x
  range_emb : LinearMap.range f.emb = Past p A r
  action : ∀ x, f.emb (f.action x) = A (f.emb x)
  kill : ∀ x ∈ Stable p A r, f.get x = 0

/-- Past compactness: endpoints of unit histories with vanishing
residual (in q) are precompact (in p). One family of operators. -/
@[expose] def CompactPast (p q : Gauge E) (A : Hy (Module.End ℝ E)) (r : ℝ) : Prop :=
  ∀ x : Hy (ℤ → E), x ≲g[past p r] 1 → defect A x ≺₀g[past q r] 1 →
    ∃ v : E, q.mem v ∧ x 0 - v ≺₀g[p] 1

/-- Clean strictly above rate `r`. -/
structure Clean (p q : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Prop where
  vp : p.Valid
  vq : q.Valid
  sep : p.Separated
  complete : p.Complete
  down : (q.op p).mem id
  bound : (p.op p).mem A
  upper : (q.op q).mem A
  cp : CompactPast p q A r

/-- A perturbation tending to a clean operator, with uniform compactness. -/
structure CleanLimit (p q : Gauge E) (A : Module.End ℝ E) (r : ℝ)
    (A' : Hy (Module.End ℝ E)) : Prop where
  clean : Clean p q A r
  ev : Ev (Clean p q A' r)
  bound : (fun x => A' x) ≲g[p.op p] 1
  near : ∀ ⦃v : E⦄, q.mem v → A' v - A v ≺₀g[p] 1
  cp : CompactPast p q A' r

/-! ## Elementary weighted-space operations -/

section Weight

omit [AddCommGroup E] [Module ℝ E]

variable {r s : ℝ}

theorem w_pos (r : ℝ) (n : ℤ) : 0 < weight r n := Real.exp_pos _

theorem w_nn (r : ℝ) (n : ℤ) : 0 ≤ weight r n := (w_pos ..).le

theorem w_add (r : ℝ) (m n : ℤ) :
    weight r (m + n) = weight r m * weight r n := by
  rw [weight, Int.cast_add, add_mul, Real.exp_add]; rfl

@[simp] theorem w_zero (r : ℝ) : weight r 0 = 1 := by
  rw [weight, Int.cast_zero, zero_mul, Real.exp_zero]

theorem w_neg (r : ℝ) (m : ℤ) : weight r (-m) = (weight r m)⁻¹ := by
  rw [weight, Int.cast_neg, neg_mul, Real.exp_neg]; rfl

theorem w_mul (r s : ℝ) (n : ℤ) :
    weight r n * weight s n = weight (r + s) n := by
  rw [weight, weight, weight, mul_add, Real.exp_add]

theorem w_past (hrs : r ≤ s) {n : ℤ} (hn : n ≤ 0) : weight s n ≤ weight r n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrs (Int.cast_nonpos.mpr hn))

theorem w_future (hrs : r ≤ s) {n : ℤ} (hn : 0 ≤ n) : weight r n ≤ weight s n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs (by exact_mod_cast hn))

end Weight

section Spaces

variable {p q : Gauge E} {r s : ℝ} {I J : Set ℤ} {x : ℤ → E} {M : ℝ}

theorem valid (hp : p.Valid) (r : ℝ) (I : Set ℤ) : (window p r I).Valid where
  nonneg _ _ h := h.1
  zero := ⟨le_rfl, fun _ _ => by simpa only [Pi.zero_apply, zero_mul] using hp.zero⟩
  mono _ _ _ h hle := ⟨h.1.trans hle, fun n hn =>
    hp.mono (h.2 n hn) (mul_le_mul_of_nonneg_right hle (w_nn r n))⟩
  add _ _ _ _ hx hy := ⟨add_nonneg hx.1 hy.1, fun n hn =>
    by rw [add_mul]; exact hp.add (hx.2 n hn) (hy.2 n hn)⟩
  smul a _ _ hx := ⟨mul_nonneg (abs_nonneg _) hx.1, fun n hn =>
    by rw [mul_assoc]; exact hp.smul a (hx.2 n hn)⟩
  closed _ _ h := ⟨le_of_forall_gt_imp_ge_of_dense (fun _ h' => (h _ h').1), fun n hn =>
    hp.closed fun t ht => by
      simpa only [div_mul_cancel₀ t (w_pos r n).ne'] using
        (h _ ((lt_div_iff₀ (w_pos r n)).mpr ht)).2 n hn⟩

theorem past_valid (hp : p.Valid) (r : ℝ) : (past p r).Valid := valid hp _ _

theorem full_valid (hp : p.Valid) (r : ℝ) : (full p r).Valid := valid hp _ _

theorem past_mono (hp : p.Valid) (hrs : r ≤ s) (hx : past p s x M) : past p r x M :=
  ⟨hx.1, fun _ hn => hp.mono (hx.2 _ hn)
    (mul_le_mul_of_nonneg_left (w_past hrs hn) hx.1)⟩

@[simp] theorem advance_apply (k : ℤ) (x : ℤ → E) (n : ℤ) :
    advance k x n = x (n + k) := rfl

theorem defect_advance (A : Module.End ℝ E) (k : ℤ) (x : ℤ → E) :
    defect A (advance k x) = advance k (defect A x) := by
  funext n
  rw [defect_apply, advance_apply, advance_apply, advance_apply,
    defect_apply, sub_add_eq_add_sub]

theorem window_advance (hx : window p r J x M) (k : ℤ) (hi : ∀ n ∈ I, n + k ∈ J) :
    window p r I (advance k x) (M * weight r k) :=
  ⟨mul_nonneg hx.1 (w_nn ..), fun n hn => by
    rw [advance_apply, mul_right_comm, mul_assoc, ← w_add]
    exact hx.2 _ (hi n hn)⟩

omit [AddCommGroup E] [Module ℝ E]

theorem restrict_window (hx : window p r J x M) (hi : I ⊆ J) : window p r I x M :=
  ⟨hx.1, fun _ hn => hx.2 _ (hi hn)⟩

theorem op_window {D : ℝ} (h : p.op q id D) :
    (window p r I).op (window q r I) id D :=
  ⟨h.1, fun _ _ hx => ⟨mul_nonneg h.1 hx.1, fun _ hn =>
    by rw [mul_assoc]; exact h.2 (hx.2 _ hn)⟩⟩

theorem full_at (hx : full p r x M) (n : ℤ) : p (x n) (M * weight r n) :=
  hx.2 n trivial

theorem past_end (hx : past p r x M) : p (x 0) M := by
  simpa only [w_zero, mul_one] using hx.2 0 Set.self_mem_Iic

end Spaces

variable {p : Gauge E} {A : Module.End ℝ E} {r s : ℝ} {v : E}

theorem mem_past (hp : p.Valid) :
    v ∈ Past p A r ↔ ∃ x, (past p r).mem x ∧ defect A x = 0 ∧ x 0 = v := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem => assumption
  | zero => exact ⟨0, (past_valid hp r).zero_mem, map_zero _, rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨x, hx, hx', rfl⟩ := ih
    obtain ⟨y, hy, hy', rfl⟩ := jh
    exact ⟨_, (past_valid hp r).add_mem hx hy, by rw [map_add, hx', hy', add_zero], rfl⟩
  | smul a _ _ ih =>
    obtain ⟨x, hx, hx', rfl⟩ := ih
    exact ⟨_, (past_valid hp r).smul_mem a hx, by rw [map_smul, hx', smul_zero], rfl⟩

theorem mem_stable (hp : p.Valid) :
    v ∈ Stable p A r ↔ ∃ C, ∀ n : ℕ, p ((A ^ n) v) (C * weight r n) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem => assumption
  | zero => exact ⟨0, fun n => by simpa using hp.zero⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a, h⟩ := ih
    obtain ⟨b, j⟩ := jh
    exact ⟨a + b, fun n => by rw [map_add, add_mul]; exact hp.add (h n) (j n)⟩
  | smul c _ _ ih =>
    obtain ⟨a, h⟩ := ih
    exact ⟨|c| * a, fun n => by rw [map_smul, mul_assoc]; exact hp.smul c (h n)⟩

theorem past_anti (hp : p.Valid) (hrs : r ≤ s) : Past p A s ≤ Past p A r := by
  intro v hv
  obtain ⟨x, ⟨C, hx⟩, hx', rfl⟩ := (mem_past hp).mp hv
  exact (mem_past hp).mpr ⟨x, ⟨C, past_mono hp hrs hx⟩, hx', rfl⟩

theorem stable_mono (hp : p.Valid) (hrs : r ≤ s) : Stable p A r ≤ Stable p A s := by
  intro v hv
  obtain ⟨C, hx⟩ := (mem_stable hp).mp hv
  have hC : 0 ≤ C := by simpa using hp.nonneg (hx 0)
  exact (mem_stable hp).mpr ⟨C, fun n =>
    hp.mono (hx n) (mul_le_mul_of_nonneg_left (w_future hrs (Int.natCast_nonneg n)) hC)⟩

theorem past_mem (hp : p.Valid) (hv : v ∈ Past p A r) : p.mem v := by
  obtain ⟨x, ⟨_, hx⟩, _, rfl⟩ := (mem_past hp).mp hv
  exact ⟨_, past_end hx⟩

variable {x : ℤ → E}

theorem homogeneous_iff : defect A x = 0 ↔ ∀ n, x (n + 1) = A (x n) := by
  constructor
  · intro h n
    rw [← sub_eq_zero, ← defect_succ, h]
    rfl
  · intro h
    funext n
    rw [defect_apply, ← h, sub_add_cancel, sub_self]
    rfl

theorem forward (hx : defect A x = 0) (m : ℤ) (n : ℕ) : x (m + n) = (A ^ n) (x m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, ← add_assoc, homogeneous_iff.mp hx, ih]
    rfl

theorem forward_zero (hx : defect A x = 0) (n : ℕ) : x n = (A ^ n) (x 0) := by
  simpa only [zero_add] using forward hx 0 n

theorem full_stable (hp : p.Valid) (hx : (past p r).mem x) (hom : defect A x = 0) :
    (full p r).mem x ↔ x 0 ∈ Stable p A r := by
  rw [mem_stable hp]
  constructor
  · rintro ⟨C, hb⟩
    exact ⟨C, fun n => forward_zero hom n ▸ full_at hb _⟩
  · rintro ⟨C, hb⟩
    obtain ⟨M, h⟩ := hx
    refine ⟨max M C, h.1.trans (le_max_left ..), fun n _ => ?_⟩
    obtain hn | hn := le_total n 0
    · exact ((past_valid hp r).mono h (le_max_left ..)).2 n hn
    lift n to ℕ using hn
    rw [forward_zero hom]
    exact hp.mono (hb _) (mul_le_mul_of_nonneg_right (le_max_right ..) (w_nn ..))

theorem gap_iff (hp : p.Valid) :
    Gap p A r ↔ ∀ x, (full p r).mem x → defect A x = 0 → x = 0 := by
  rw [Gap, Submodule.disjoint_def]
  constructor
  · rintro h x ⟨C, hx⟩ hom
    funext n
    let y := advance n x
    have hb := window_advance (I := Set.univ) hx n (fun _ _ => trivial)
    have hy : (past p r).mem y := ⟨_, restrict_window hb (Set.subset_univ _)⟩
    have hy' : defect A y = 0 := by rw [defect_advance, hom, map_zero]
    have := h _ ((mem_past hp).mpr ⟨y, hy, hy', rfl⟩) ((full_stable hp hy hy').mp ⟨_, hb⟩)
    simpa only [Pi.zero_apply, y, advance_apply, zero_add] using this
  · intro h v hv hv'
    obtain ⟨x, hx, hom, rfl⟩ := (mem_past hp).mp hv
    rw [h x ((full_stable hp hx hom).mpr hv') hom]; rfl

theorem Frames.injective {n : ℕ} {f : Frame E n} (h : Frames p A r f) :
    Function.Injective f.emb := Function.LeftInverse.injective h.left

theorem Frames.emb_get {n : ℕ} {f : Frame E n} (h : Frames p A r f)
    (hv : v ∈ Past p A r) : f.emb (f.get v) = v := by
  rw [← h.range_emb] at hv
  obtain ⟨x, rfl⟩ := hv
  rw [h.left]

/-! ## Taking algebraic inverses -/

section Factor

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Module ℝ F] [Module ℝ G]

theorem exists_factor (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G)
    (h : f.ker ≤ g.ker) : ∃ l : F →ₗ[ℝ] G, ∀ x, l (f x) = g x := by
  let b := f.ker.liftQ g h
  obtain ⟨l, hl⟩ := (b.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨l, fun x => ?_⟩
  have h' : f x ∈ f.range := ⟨_, rfl⟩
  calc l (f x)
    _ = b (f.quotKerEquivRange.symm ⟨_, h'⟩) := LinearMap.congr_fun hl ⟨_, h'⟩
    _ = g x := by rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl

/-- Try factoring `g` through `f` on `X`. -/
def factorOn (X : E → Prop) (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) : F →ₗ[ℝ] G :=
  Classical.epsilon fun l => ∀ x, X x → l (f x) = g x

theorem factorOn_apply (X : Submodule ℝ E) (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G)
    (h : ∀ x ∈ X, f x = 0 → g x = 0)
    {x : E} (hx : x ∈ X) : factorOn (· ∈ X) f g (f x) = g x := by
  have hex : ∃ l : F →ₗ[ℝ] G, ∀ x ∈ X, l (f x) = g x := by
    obtain ⟨l, hl⟩ := exists_factor (f.domRestrict X) (g.domRestrict X)
      (fun x => h x x.property)
    exact ⟨l, fun x hx => hl ⟨x, hx⟩⟩
  exact Classical.epsilon_spec hex x hx

end Factor

/-- The Green operator is characterized by recovering every sequence `x`
of controlled growth from its defect. Thus no choice of right-hand-side
regularity is needed for the definition. -/
def green (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) : Module.End ℝ (ℤ → E) :=
  factorOn (full p r).mem (defect A) LinearMap.id

theorem green_defect (hp : p.Valid) (h : Gap p A r) (hx : (full p r).mem x) :
    green p A r (defect A x) = x :=
  factorOn_apply (full_valid hp r).dom (defect A) LinearMap.id ((gap_iff hp).mp h) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green
