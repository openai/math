module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Size

/-!
# Tape size and footprint

See `Page` for conventions. Use `Page.gauge` for the raw seminorm,
`Page.ink` when the gauge should track support as well.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page

set_option autoImplicit false
noncomputable section

open Set
open scoped FastInstances Weyl.Fast

def gauge (k : ℕ) : Gauge Page :=
  ⟨fun p r => Weyl.size k p ≤ r⟩

def ink (k : ℕ) (R : ℝ) : Gauge Page :=
  ⟨fun p r => In R p ∧ Weyl.size k p ≤ r⟩

variable {R R' : ℝ} {p q : Page} {θ : Turf}

theorem ann_mono (hR : 0 < R) (hle : R ≤ R') : ann R ⊆ ann R' := fun _ hx =>
  ⟨(inv_anti₀ hR hle).trans hx.1,
    hx.2.trans hle⟩

theorem box_mono (hR : 0 < R) (hle : R ≤ R') : box R ⊆ box R' :=
  inter_subset_inter (ann_mono hR hle) (fun _ hx => le_trans hx hle)

theorem isClosed_ann (R : ℝ) : IsClosed (ann R) :=
  isClosed_Icc.preimage
    ((continuous_pi fun i : Fin 2 => continuous_apply i.succ).norm)

theorem isClosed_box (R : ℝ) : IsClosed (box R) :=
  (isClosed_ann R).inter (isClosed_le (continuous_apply 0).abs continuous_const)

theorem norm_le_of_mem_box {x : V 3} (hx : x ∈ box R) : ‖x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonempty]
  refine Fin.cases hx.2 ?_
  exact (pi_norm_le_iff_of_nonempty (fun i : Fin 2 => x i.succ)).mp hx.1.2

theorem isCompact_box (R : ℝ) : IsCompact (box R) :=
  (isCompact_closedBall (0 : V 3) R).of_isClosed_subset (isClosed_box R) (fun _ hx =>
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (norm_le_of_mem_box hx)))

def supported (K : Set (V 3)) : Submodule ℝ Page where
  carrier := {p | Function.support p ⊆ K}
  zero_mem' := fun _ hx => (hx rfl).elim
  add_mem' {p q} hp hq :=
    (Function.support_add p q).trans (union_subset hp hq)
  smul_mem' a _ hp _ hx := hp (fun he => hx (congrArg (a • ·) he |>.trans (smul_zero a)))

theorem tsupport_dv (m : ℕ) (p : Page) : tsupport (Weyl.Dv m p) ⊆ tsupport p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_comm, Weyl.Dv_add, Weyl.Dv_one, funext (Weyl.D1_apply _ _)]
    exact (tsupport_fderiv_apply_subset ℝ _).trans ih

theorem tsupport_long (θ : Turf) (p : Page) : tsupport (long θ p) ⊆ tsupport p :=
  tsupport_dv ..

theorem In.tsupp (hp : In R p) : tsupport p ⊆ ann R :=
  closure_minimal hp (isClosed_ann _)

theorem In.mono (hp : In R p) (hR : 0 < R) (hle : R ≤ R') : In R' p :=
  subset_trans hp (ann_mono hR hle)

@[simp] theorem in_zero (R) : In R 0 := (supported _).zero_mem

theorem In.add (hp : In R p) (hq : In R q) : In R (p + q) := (supported _).add_mem hp hq

theorem In.smul (hp : In R p) (a : ℝ) : In R (a • p) := (supported _).smul_mem a hp

theorem In.neg (hp : In R p) : In R (-p) := (supported _).neg_mem hp

theorem In.sub (hp : In R p) (hq : In R q) : In R (p - q) := (supported _).sub_mem hp hq

theorem in_sum {ι : Type*} {s : Finset ι} {p : ι → Page}
    (hp : ∀ i ∈ s, In R (p i)) : In R (∑ i ∈ s, p i) :=
  (supported _).sum_mem hp

theorem In.dv (hp : In R p) (m : ℕ) : In R (Weyl.Dv m p) :=
  subset_trans subset_closure ((tsupport_dv ..).trans hp.tsupp)

theorem In.long (hp : In R p) (θ : Turf) : In R (Page.long θ p) :=
  hp.dv _

@[simp] theorem built_zero (θ) : Built θ 0 :=
  ⟨1, zero_lt_one, 0, (supported _).zero_mem, (map_zero _).symm⟩

theorem Built.add (hp : Built θ p) (hq : Built θ q) : Built θ (p + q) := by
  obtain ⟨U, hu, a, ha, rfl⟩ := hp
  obtain ⟨V, hv, b, hb, rfl⟩ := hq
  exact ⟨_, hu.trans_le (le_max_left U V), a + b, (supported _).add_mem
    (ha.trans (box_mono hu (le_max_left ..)))
    (hb.trans (box_mono hv (le_max_right ..))), (map_add ..).symm⟩

theorem Built.smul (hp : Built θ p) (c : ℝ) : Built θ (c • p) := by
  obtain ⟨R, hr, a, ha, rfl⟩ := hp
  exact ⟨R, hr, c • a, (supported _).smul_mem c ha, (map_smul ..).symm⟩

def builtSubmodule (θ : Turf) : Submodule ℝ Page where
  carrier := {p | Built θ p}
  zero_mem' := built_zero θ
  add_mem' := Built.add
  smul_mem' c _ h := Built.smul h c

theorem built_sum {ι : Type*} {s : Finset ι} {p : ι → Page}
    (hp : ∀ i ∈ s, Built θ (p i)) : Built θ (∑ i ∈ s, p i) :=
  (builtSubmodule θ).sum_mem hp

theorem Built.neg (hp : Built θ p) : Built θ (-p) := (builtSubmodule _).neg_mem hp

theorem Built.sub (hp : Built θ p) (hq : Built θ q) : Built θ (p - q) :=
  (builtSubmodule _).sub_mem hp hq

theorem Built.exists_box (hp : Built θ p) : ∃ R, 0 < R ∧ tsupport p ⊆ box R := by
  obtain ⟨R, hr, a, ha, rfl⟩ := hp
  exact ⟨R, hr, (tsupport_long ..).trans (closure_minimal ha (isClosed_box _))⟩

theorem Built.exists_in (hp : Built θ p) : ∃ R, 0 < R ∧ In R p := by
  obtain ⟨R, hr, h⟩ := hp.exists_box
  exact ⟨R, hr, subset_trans subset_closure (h.trans inter_subset_left)⟩

theorem Built.compact (hp : Built θ p) : HasCompactSupport p := by
  obtain ⟨R, _, h⟩ := hp.exists_box
  exact (isCompact_box R).of_isClosed_subset (isClosed_tsupport _) h

theorem gauge_valid (k) : (gauge k).Valid where
  nonneg _ _ h := (Weyl.size_nonneg _ _).trans h
  mono _ _ _ h he := le_trans h he
  closed _ _ h := le_of_forall_gt_imp_ge_of_dense h
  zero := (map_zero _).le
  add _ _ _ _ h₁ h₂ := (map_add_le_add ..).trans (add_le_add h₁ h₂)
  smul a _ _ h := (map_smul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg a))

theorem ink_valid (k R) : (ink k R).Valid where
  nonneg _ _ h := (gauge_valid k).nonneg h.2
  mono _ _ _ h he := ⟨h.1, (gauge_valid k).mono h.2 he⟩
  closed _ _ h := ⟨(h _ (lt_add_one _)).1,
    (gauge_valid k).closed (fun _ he => (h _ he).2)⟩
  zero := ⟨in_zero _, (gauge_valid k).zero⟩
  add _ _ _ _ h₁ h₂ := ⟨h₁.1.add h₂.1, (gauge_valid k).add h₁.2 h₂.2⟩
  smul a _ _ h := ⟨h.1.smul a, (gauge_valid k).smul a h.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page
