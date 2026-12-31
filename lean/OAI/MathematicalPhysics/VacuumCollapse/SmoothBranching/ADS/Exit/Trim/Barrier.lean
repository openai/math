module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim.Stop
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Retention by barriers

We retain θ(t) ≤ Ω in the compact evolution, where θ(t) = R⁻⁴ e^{Ht}.
Here R is the exit depth. This lies above negligible CEFE errors
and below slab points we'd like to keep (through the quiet tip).
To prove outflow at the threshold we get a timelikeness estimate
for dΩ - H Ω dt by the tractor norm equation; no high derivative
control is needed. At the quiet tip, even H = 0 suffices.

In a finite window we have also the model top. This can be
raised in threshold with t (even with tiny slope), to allow us to
discard marker boundary out that side. We use strictness of this top
to handle the perturbed metric.

We show retention by these inequalities gives the required past condition
for discharging to exact vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Cartan Ultra

/-! ## Tractor norm equation -/

section
variable {k : ℕ∞ω} {f : Rig} {p : V 4}

def J (f : Rig) (p : V 4) := pair (Y (f.B p)) (f.I p)
def n (f : Rig) (p : V 4) : V 4 := fun i => pair (e (f.B p) i) (f.I p)
def sq (f : Rig) (p : V 4) := pair (f.I p) (f.I p)
def err (f : Rig) (p : V 4) := cov f.Ω p - n f p

lemma pair_X : pair X (f.I p) = f.Ω p := pair_X_left _

lemma norm_n (r : f.Regular k p) :
    bil (f.g p)⁻¹ (n f p) (n f p) = sq f p - 2 * f.Ω p * J f p := by
  rw [sq, r.good_B.basis.expansion, pair_X, ← r.metric_B]
  simp only [bil, Matrix.mulVec, dotProduct, Finset.mul_sum, n, J, metric]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

lemma grad_eq : f.grad p = (f.g p)⁻¹ *ᵥ cov f.Ω p := rfl

lemma err_apply (low : k ≠ 0) (r : f.Regular k p) (i) :
    err f p i = D f.A f.I p i 0 := by
  have h := pd_pair_D (r.good_A.sk i) (differentiableAt_const X) (r.cd_I.differentiableAt low)
  rw [D_const] at h
  simp only [pair_X_left] at h
  change pd i f.Ω p = _ at h
  change pd i f.Ω p - pair (f.B p i *ᵥ X) (f.I p) = _
  rw [r.same_e, h, add_sub_cancel_left]

lemma cov_eq (low : k ≠ 0) (h : f.Exact k p) : cov f.Ω p = n f p :=
  sub_eq_zero.mp (funext fun i => (err_apply low h.toRegular i).trans (by rw [h.parallel low]; rfl))

lemma abs_sq : |sq f p| ≤ f.defect p := by
  rw [sq, Rig.I, CEFE.Tcr.pair_vec]
  exact le_add_of_nonneg_left (norm_nonneg _)

lemma err_bound (low : k ≠ 0) (r : f.Regular k p) : ‖err f p‖ ≤ f.defect p := by
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  let S := CEFE.unsplitAt f.raw p 0
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : (S.E i).vec = D f.A f.I p i :=
    CEFE.E_vec (r.cd_raw.differentiableAt low) _ _
  rw [err_apply low r, ← h]
  exact (norm_fst_le _).trans ((norm_le_pi_norm S.E i).trans (norm_fst_le _))

lemma cont_J (r : f.Regular k p) : ContinuousAt (J f) p :=
  (cd_pair (cd_Y r.cd_B r.good_B.det) r.cd_I).continuousAt

lemma dual_norm {g : Mat 4 4} (s : Sliced g) (v : V 4) :
    bil g (g⁻¹ *ᵥ v) (g⁻¹ *ᵥ v) = bil g⁻¹ v v := by
  rw [bil, mulVec_inv_mulVec₀ s.det_ne, dotProduct_comm]
  rfl

lemma time_ne {g : Mat 4 4} (s : Sliced g) {v : V 4} (h : bil g v v < 0) : v 0 ≠ 0 := by
  intro e
  have n : v ≠ 0 := by rintro rfl; simp [bil] at h
  exact (s.causal_pos (s.causal_iff.mpr ⟨h.le,e.ge⟩) n).ne' e

lemma grad_ne (low : k ≠ 0) (h : f.Exact k p)
    (pos : 0 < f.Ω p) (good : 0 < J f p) :
    f.grad p 0 ≠ 0 := by
  apply time_ne h.sliced
  rw [grad_eq, cov_eq low h, dual_norm h.sliced, norm_n h.toRegular, sq, h.norm_I]
  exact sub_neg.mpr (by positivity)

/-- Tilted normal. -/
def tilt (f : Rig) (p : V 4) (H : ℝ) := cov f.Ω p - (H * f.Ω p) • Pi.single (0 : Fin 4) (1:ℝ)

def adj (f : Rig) (p : V 4) (H : ℝ) :=
  (f.Ω p)⁻¹ • err f p - H • Pi.single (0 : Fin 4) (1:ℝ)

lemma tilt_norm (r : f.Regular k p) (pos : 0 < f.Ω p) (H : ℝ) :
    (f.Ω p)⁻¹ * bil (f.g p)⁻¹ (tilt f p H) (tilt f p H) =
      (f.Ω p)⁻¹ * sq f p - 2 * J f p +
        bil (f.g p)⁻¹ (adj f p H) (n f p + tilt f p H) := by
  have e : adj f p H = (f.Ω p)⁻¹ • (tilt f p H - n f p) := by
    rw [adj, tilt, sub_right_comm, smul_sub, smul_smul, mul_comm H, ← mul_assoc,
      inv_mul_cancel₀ pos.ne', one_mul, err]
  rw [e, bil_smul_left, bil_add_right, bil_sub_left, bil_sub_left,
    r.sliced.isSymm.inv.bil_comm (tilt _ _ _) (n _ _), norm_n r]
  field_simp
  ring

lemma tilt_time (s : Sliced (f.g p)) {H : ℝ} (h : 0 < H)
    (pos : 0 < f.Ω p) (sign : 0 ≤ f.grad p 0)
    (neg : bil (f.g p)⁻¹ (tilt f p H) (tilt f p H) < 0) :
    (Cone.ofSlice (f.g p)).time ((f.g p)⁻¹ *ᵥ tilt f p H) := by
  refine ⟨(dual_norm s _).trans_lt neg, ?_⟩
  rw [tilt, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, ← grad_eq,
    Matrix.mulVec_single_one, Pi.smul_apply]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos h pos) s.inv_neg).trans_le sign)

end

/-! ## Standard preparation -/

def WellTilted (m : Model) (H : ℝ) : Prop :=
  0 < H ∧ ∀ p ∈ m.K, m.f.Ω p = 0 → 0 < J m.f p + H * m.f.grad p 0

structure Hood (m : Model) (k : ℕ∞ω) (ρ : ℝ) (B C : Set (V 4)) : Prop where
  op : IsOpen B
  covers {p} : m.Tip p → p ∈ B
  branch {p} : p ∈ m.K → p ∈ closure B → 0 < p 0 ∧ (¬m.Tip p → 0 < m.f.grad p 0)
  compact : IsCompact C
  inside : m.K ⊆ interior C
  exact_ {p} : p ∈ C → m.f.Exact k p
  gap {p} : p ∈ C → (∃ d > 0, ∀ᶠ q in 𝓝 p, d < m.w q) ∨
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k m.w q)
  thick : C ⊆ Metric.thickening ρ m.K
  detects {p} : p ∈ C → 0 ≤ p 0 → 0 ≤ m.f.Ω p → 0 ≤ m.w p →
    (p ∈ B → 0 ≤ m.f.grad p 0) → p ∈ m.K

section
variable {m : Model} {k : ℕ∞ω} (v : m.Valid k) (c : m.Coast k) {p : V 4}

include v

lemma one_le : 1 ≤ k := le_trans (by decide) v.low
lemma low_ne : k ≠ 0 := (zero_lt_one.trans_le (one_le v)).ne'
lemma grad_cont (mem : p ∈ m.K) : ContinuousAt m.f.grad p :=
  ((v.exact_mem mem).cd_grad (j := 0) (by simpa using one_le v)).continuousAt

lemma Ω_tip (h : m.Tip p) : m.f.Ω p = 0 := h.2.symm ▸ (v.cone h.1).Ω_zero

include c

lemma tip_info (mem : p ∈ m.K) (h : m.Tip p) :
    0 < J m.f p ∧ m.f.grad p = 0 := by
  obtain ⟨x,hx,rfl⟩ := c.cover mem (Ω_tip v h)
  have z := (c.tip hx).mp h
  have M := (c.margin hx).self_of_nhds
  have e := M.ξ
  rw [z, zero_smul, add_zero] at e
  rw [J, ← e, Lace.ξ, pair_smul_right, M.field.good_B.basis.unit', mul_one,
    M.grad, z, neg_zero, zero_mul, zero_smul]
  exact ⟨M.lam,rfl⟩

lemma local_tilt (mem : p ∈ m.K) (z : m.f.Ω p = 0) :
    0 ≤ m.f.grad p 0 ∧ ∃ H : ℝ, 0 < J m.f p + H * m.f.grad p 0 := by
  by_cases t : m.Tip p
  · obtain ⟨a,b⟩ := tip_info v c mem t
    rw [b, Pi.zero_apply]
    exact ⟨le_rfl,0,by simpa using a⟩
  · have h := (v.scri mem t z).1
    refine ⟨h.le,(1 - J m.f p) / m.f.grad p 0,?_⟩
    rw [div_mul_cancel₀ _ h.ne', add_sub_cancel]
    exact zero_lt_one

lemma exists_tilt : ∃ H, WellTilted m H := by
  obtain ⟨H,h⟩ := exists_near (atTop (α := ℝ))
  suffices e : Ev (WellTilted m H) by
    obtain ⟨i,a⟩ := e.exists_point
    exact ⟨_,a⟩
  refine (h.ev (eventually_gt_atTop 0)).and (ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ev_imp.mpr fun z => ?_)
  obtain ⟨q,mq,nq⟩ := v.compact.exists_near hx
  have r := (v.exact_mem mq).toRegular
  obtain ⟨_,s,good⟩ := local_tilt v c mq
    ((nq.map_nhds r.cd_Ω.continuousAt).eq_of_const z)
  have l := (nq.map_nhds (cont_J r)).add
    ((Near.const s).mul ((nq.map_nhds (grad_cont v mq)).apply 0))
  filter_upwards [(Near.const 0).ev_lt l good, h.ev (eventually_ge_atTop s), hx,z] with i pos le mem e
  exact pos.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right le (local_tilt v c mem e).1))

lemma branch_nhds :
    ∃ B, IsOpen B ∧ (∀ p, m.Tip p → p ∈ B) ∧
      ∀ p ∈ m.K, p ∈ closure B → 0 < p 0 ∧ (¬m.Tip p → 0 < m.f.grad p 0) := by
  by_cases q : m.quiet = true
  · have cone := v.cone q
    have vm := cone.vertex
    have j := cont_J (v.exact_mem vm).toRegular
    have jp := j.eventually (lt_mem_nhds (tip_info v c vm ⟨q,rfl⟩).1)
    have tp := ((continuous_apply 0).continuousAt (x := m.v)).eventually (lt_mem_nhds cone.time_pos)
    obtain ⟨t,n,cl,sub⟩ := exists_mem_nhds_isClosed_subset ((tp.and jp).and cone.cone_iff)
    refine ⟨interior t,isOpen_interior,?_,fun p mem h => ?_⟩
    · rintro _ ⟨_,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr n
    · obtain ⟨⟨a,b⟩,i⟩ := sub (closure_minimal interior_subset cl h)
      refine ⟨a,fun nt => ?_⟩
      rcases (v.Ω_nonneg mem).eq_or_lt with z|pos
      · exact (v.scri mem nt z.symm).1
      · exact lt_of_le_of_ne (i.mp mem).2
          (grad_ne (low_ne v) (v.exact_mem mem) pos b).symm
  · refine ⟨_,isOpen_empty,fun p h => (q h.1).elim,?_⟩
    simp

def Stable (m : Model) (k : ℕ∞ω) (p : V 4) : Prop :=
  (∃ d > 0, ∀ᶠ q in 𝓝 p, d < m.w q) ∨ (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k m.w q)

lemma exists_hood {ρ : ℝ} (pos : 0 < ρ) :
    ∃ B C, Hood m k ρ B C := by
  obtain ⟨B,op,cov,br⟩ := branch_nhds v c
  let S := {p | m.f.Exact k p ∧ Stable m k p ∧ p ∈ Metric.thickening ρ m.K ∧
    (0 ≤ p 0 → 0 ≤ m.f.Ω p → 0 ≤ m.w p →
      (p ∈ B → 0 ≤ m.f.grad p 0) → p ∈ m.K)}
  have sub : m.K ⊆ interior S := by
    intro p mem
    apply mem_interior_iff_mem_nhds.mpr
    refine (v.exact_ mem).and (Eventually.and ?_
      (Eventually.and (Metric.isOpen_thickening.mem_nhds (v.mem_room mem pos).1) ?_))
    · rcases (v.w_nonneg mem).eq_or_lt with z|p
      · exact (v.cd_w mem z.symm).eventually_nhds.mono fun _ => Or.inr
      · obtain ⟨d,a,b⟩ := v.gap mem p
        exact b.eventually_nhds.mono fun _ h => Or.inl ⟨_,a,h⟩
    · by_cases t : m.Tip p
      · obtain ⟨q,rfl⟩ := t
        filter_upwards [(v.cone q).cone_iff, op.mem_nhds (cov _ ⟨q,rfl⟩)] with x i b
        exact fun _ h _ g => i.mpr ⟨h,g b⟩
      · exact (v.local_iff mem t).mono fun _ i a b c _ => i.mpr ⟨a,b,c⟩
  obtain ⟨C,compact,inside,h⟩ := exists_compact_between v.compact isOpen_interior sub
  replace h : C ⊆ S := h.trans interior_subset
  exact ⟨_,_,{
    op := op
    covers := cov _
    branch := br _
    compact := compact
    inside := inside
    exact_ := fun m => (h m).1
    gap := fun m => (h m).2.1
    thick := fun _ m => (h m).2.2.1
    detects := fun m => (h m).2.2.2
  }⟩

end

/-! ## Gate -/

def floorR (R : ℝ) := R⁻¹ ^ 4
def threshold (R H : ℝ) (p : V 4) := floorR R * Real.exp (H * p 0)

lemma cd_threshold {R H : ℝ} : ContDiff ℝ 1 (threshold R H) := by
  unfold threshold
  fun_prop

structure Gate (m : Model) (B C : Set (V 4)) (H ε R : ℝ) (f : Rig) (p : V 4) : Prop where
  hood : p ∈ C
  nonneg : 0 ≤ p 0
  high : threshold R H p ≤ f.Ω p
  top : ε * p 0 ≤ m.w p
  branch : p ∈ B → 0 ≤ f.grad p 0

def kept (m : Model) (B C : Set (V 4)) (H ε R : ℝ) (f : Rig) : Set (V 4) :=
  {p | Gate m B C H ε R f p}

section
variable {m : Model} {B C : Set (V 4)} {H ε R : ℝ} {f : Rig} {p : V 4}

lemma Gate.above (h : Gate m B C H ε R f p) (pos : 0 < H) :
    floorR R ≤ f.Ω p :=
  le_trans (le_mul_of_one_le_right (by unfold floorR; positivity)
    (Real.one_le_exp (mul_nonneg pos.le h.nonneg))) h.high

lemma compact_kept
    (compact : IsCompact C) (op : IsOpen B)
    (reg : ∀ q ∈ C, 0 ≤ q 0 →
      ContinuousAt f.Ω q ∧ ContinuousAt f.grad q ∧
        (ContinuousAt m.w q ∨ ε * q 0 ≤ m.w q)) :
    IsCompact (kept m B C H ε R f) := by
  let K := kept m B C H ε R f
  have sub : K ⊆ C := fun _ h => h.hood
  refine compact.of_isClosed_subset (isClosed_of_closure_subset ?_) sub
  intro p hp
  have : (𝓝[K] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have le {F G : V 4 → ℝ} (a : ContinuousAt F p) (b : ContinuousAt G p) :
      (∀ᶠ q in 𝓝[K] p, F q ≤ G q) → F p ≤ G p :=
    le_of_tendsto_of_tendsto a.continuousWithinAt.tendsto b.continuousWithinAt.tendsto
  have k : ∀ᶠ q in 𝓝[K] p, q ∈ K := self_mem_nhdsWithin
  have m := closure_minimal sub compact.isClosed hp
  have t : ContinuousAt (· 0) p := (continuous_apply 0).continuousAt
  have a : 0 ≤ p 0 := le continuousAt_const t (k.mono fun _ h => h.nonneg)
  obtain ⟨c,g,w⟩ := reg p m a
  refine ⟨m,a,le cd_threshold.continuous.continuousAt c (k.mono fun _ h => h.high),?_,fun b => ?_⟩
  · exact w.elim (fun h => le (continuousAt_const.mul t) h (k.mono fun _ h => h.top)) id
  · apply le continuousAt_const (continuousAt_pi.mp g 0)
    filter_upwards [k, mem_nhdsWithin_of_mem_nhds (op.mem_nhds b)] with q k b
    exact k.branch b

lemma threshold_cov (cd : ContDiffAt ℝ 1 f.Ω p) (e : threshold R H p = f.Ω p) :
    cov (f.Ω - threshold R H) p = tilt f p H := by
  let T : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have d : HasFDerivAt (threshold R H) ((H * f.Ω p) • T) p := by
    have h := ((T.hasFDerivAt (x := p)).const_mul H).exp.const_mul (floorR R)
    rw [← e, mul_comm, threshold, mul_smul, mul_smul]
    exact h
  ext i
  have a := cd.differentiableAt_one.hasFDerivAt
  simp only [tilt, Pi.sub_apply, cov, pd, (a.sub d).fderiv]
  by_cases z : i = 0
  · subst i
    simp [T]
  · simp [T, z, Ne.symm z]

def Outflow (f : Rig) (p : V 4) (v : V 4) : Prop :=
  (Cone.ofSlice (f.g p)).time ((f.g p)⁻¹ *ᵥ v)

lemma prior_high (hg : Healthy f.g p) (cd : ContDiffAt ℝ 1 f.Ω p)
    (high : threshold R H p ≤ f.Ω p)
    (out : threshold R H p = f.Ω p → Outflow f p (tilt f p H)) :
    ∀ᶠ q in prior f.g p, threshold R H q ≤ f.Ω q := by
  rcases high.eq_or_lt with e|l
  · have b := prior_barrier hg (cd.sub cd_threshold.contDiffAt)
      ((threshold_cov cd e).symm ▸ out e)
    exact b.mono fun _ h => sub_nonneg.mp ((sub_nonneg.mpr high).trans h)
  · exact (((cd_threshold.continuous.continuousAt.eventually_lt cd.continuousAt l).mono
      fun _ h => h.le).filter_mono prior_le)

lemma prior_top (hg : Healthy f.g p) (top : ε * p 0 ≤ m.w p)
    (pos : 0 ≤ ε) (cd : ContDiffAt ℝ 1 m.w p) (out : Outflow f p (cov m.w p)) :
    ∀ᶠ q in prior f.g p, ε * q 0 ≤ m.w q := by
  filter_upwards [prior_time hg.sliced, prior_barrier hg cd out] with q a b
  exact (mul_le_mul_of_nonneg_left a pos).trans (top.trans b)

lemma prior_gate (inside : p ∈ interior C) (pos : 0 < p 0)
    (branch : ∀ᶠ q in 𝓝 p, q ∈ B → 0 ≤ f.grad q 0)
    (high : ∀ᶠ q in prior f.g p, threshold R H q ≤ f.Ω q)
    (top : ∀ᶠ q in prior f.g p, ε * q 0 ≤ m.w q) :
    ∀ᶠ q in prior f.g p, q ∈ kept m B C H ε R f := by
  have t : ∀ᶠ q in 𝓝 p, 0 ≤ q 0 := (continuous_apply 0).continuousAt (le_mem_nhds pos)
  have c : ∀ᶠ q in 𝓝 p, q ∈ C := mem_interior_iff_mem_nhds.mp inside
  filter_upwards [c.filter_mono prior_le, t.filter_mono prior_le, high, top,
    branch.filter_mono prior_le] with q a b c d e
  exact ⟨a,b,c,d,e⟩

end

/-! ## Asymptotic setting -/

set_option genSizeOf false
set_option genInjectivity false

/-- Inputs and standard choices. -/
structure Lab where
  m : Model
  b : Bend
  k : ℕ∞ω
  j : ℕ∞ω
  ρ : ℝ
  a : ℝ
  δ : ℝ
  z : Depth
  f : Hy Rig
  μ : Hy ℝ
  X : Hy (V 4 → V 4)
  blend : Blend m k ρ z f
  strict : m.Strict
  bend : b.Ok m
  retain : Retain m ρ z f μ
  pier : Pier m j ρ a z f X
  high : 1 ≤ j
  margin : 0 < a
  gap : 0 < δ
  coast : m.Coast k
  r : Rail
  rail : ∀ p ∈ m.K, r.Works m.f.g p
  H : ℝ
  tilted : WellTilted m H
  B : Set (V 4)
  C : Set (V 4)
  hood : Hood m k ρ B C

namespace Lab
open scoped FilterAll
variable (l : Lab)

abbrev R : Hy ℝ := l.z.R

lemma valid : l.m.Valid l.k := l.blend.valid
lemma one : 1 ≤ l.k := one_le l.valid

lemma pos : Ev (0 < l.R) := l.z.positive

lemma huge : Near atTop l.R := by
  refine near_atTop.mpr fun a => ?_
  filter_upwards [((Bound.const a).trans_strict l.z.gap.strict).lt, l.pos] with i lt pos
  exact (le_abs_self _).trans ((lt.trans_eq (abs_of_pos pos)).le)

lemma tiny : Near (𝓝 0) l.R⁻¹ := tendsto_inv_atTop_zero.comp l.huge.tendsto

lemma floor_pos : Ev (0 < floorR l.R) :=
  l.pos.mono fun p => pow_pos (inv_pos.mpr p) _

lemma floor_tiny : Near (𝓝 0) (floorR l.R) := by
  simpa only [floorR, zero_pow (by decide : 4 ≠ 0)] using l.tiny.pow 4

lemma strict_floor {a : Hy ℝ} (h : a ≺[l.z.large] 1) :
    a ≺ floorR l.R := by
  have ok : l.z.large.ok (l.R ^ 4) := by
    refine ⟨4,.const _,?_⟩
    change Ev (|l.R ^ 4| ≤ max 2 l.R ^ (4 : ℝ))
    filter_upwards [l.huge.ev (eventually_ge_atTop 2), l.pos] with i ge pos
    rw [max_eq_right ge, Real.rpow_ofNat, abs_of_pos (pow_pos pos _)]
  have k : 1 ≲[l.z.large] floorR l.R := by
    apply l.z.large.of_at ok
    filter_upwards [l.pos, l.floor_pos] with i p q
    rw [abs_one, abs_of_pos q, floorR, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ p.ne')]
  exact fun g => h (k.trans (l.z.large.of_bound g))

lemma near_zero {E : Type*} [SeminormedAddCommGroup E] {x : Hy E}
    (h : ‖x‖ ≺ 1) : Near (𝓝 0) x :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr h).tendsto

lemma near_close {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E} {a : E}
    (hy : Near (𝓝 a) y) (h : ‖x-y‖ ≺ 1) : Near (𝓝 a) x := by
  simpa using (near_zero h).add hy

lemma near_scaled {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {s : Hy ℝ} (high : Ev (floorR l.R ≤ s)) (tiny : ‖x‖ ≺ floorR l.R) :
    Near (𝓝 0) (s⁻¹ • x) := by
  have a : Near (𝓝 0) (‖x‖ / s) :=
    (tiny.trans_bound (Bound.of_le (l.floor_pos.mono fun p => p.le) high)).little.littleO.tendsto_div_nhds_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have b : Near (𝓝 0) ‖s⁻¹ • x‖ := by
    apply a.congr
    filter_upwards [l.floor_pos, high] with i pos h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pos.le.trans h)), div_eq_inv_mul]
  exact b.tendsto

variable {x : Hy (V 4)} {p : V 4}

lemma threshold_tiny (hx : Near (𝓝 p) x) : Near (𝓝 0) (threshold l.R l.H x) := by
  simpa only [zero_mul, threshold] using l.floor_tiny.mul
    (((Near.const l.H).mul (hx.apply 0)).map_nhds Real.continuous_exp.continuousAt)

lemma enough (hx : Near (𝓝 p) x) :
    Ev (threshold l.R l.H x ≤ l.R⁻¹ ^ 3) := by
  let E : Hy ℝ := Real.exp (l.H * x 0)
  have z : Near (𝓝 0) (l.R⁻¹ * E) := by
    simpa only [zero_mul,E] using l.tiny.mul
      (((Near.const l.H).mul (hx.apply 0)).map_nhds Real.continuous_exp.continuousAt)
  filter_upwards [z.ev_lt (.const _) zero_lt_one, l.pos] with i lt pos
  rw [threshold, floorR, pow_succ, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr pos.le) _) lt.le

lemma cubic : Ev (floorR l.R ≤ l.R⁻¹ ^ 3) := by
  simpa [threshold] using l.enough (Near.const 0)

lemma inside (hx : Near (𝓝 p) x) (m : p ∈ l.m.K) :
    Ev (x ∈ interior l.C) :=
  hx.open isOpen_interior (l.hood.inside m)

lemma room (mem : Ev (x ∈ l.C)) (time : Ev (0 ≤ x 0)) :
    Ev (x ∈ l.m.Room l.ρ) :=
  filter_all _ => ⟨l.hood.thick ¡mem,Or.inl ¡time⟩

/-! ## Limit calculations -/

structure Probe (x : Hy (V 4)) (p : V 4) : Prop where
  near : Near (𝓝 p) x
  room : Ev (x ∈ l.m.Room l.ρ)
  valid : l.m.f.Exact l.k p

lemma probe (near : Near (𝓝 p) x) (mem : p ∈ l.m.K) (time : Ev (0 ≤ x 0)) :
    l.Probe x p :=
  ⟨near,l.room ((l.inside near mem).mono fun h => interior_subset h) time,l.valid.exact_mem mem⟩

lemma probe_scri (near : Near (𝓝 p) x) (mem : p ∈ l.m.K) (zero : l.m.f.Ω p = 0) :
    l.Probe x p :=
  ⟨near,near.mem (mem_interior_iff_mem_nhds.mp
    (l.valid.interior_room mem zero l.blend.pos)),l.valid.exact_mem mem⟩

lemma health (room : Ev (x ∈ l.m.Room l.ρ)) : Ev (Healthy l.f.g x) :=
  (l.blend.regular x room).mono fun r => ⟨r.self_of_nhds.cd_g.continuousAt,r.mono fun _ h => h.sliced⟩

lemma regular (room : Ev (x ∈ l.m.Room l.ρ)) : Ev (l.f.Regular l.k x) :=
  (l.blend.regular x room).mono fun r => r.self_of_nhds

lemma grad_continuous (room : Ev (x ∈ l.m.Room l.ρ)) : Ev (ContinuousAt l.f.grad x) :=
  (l.regular room).mono fun r => (r.cd_grad (j := 0) (by simpa using l.one)).continuousAt

namespace Probe
variable {l} (h : l.Probe x p)
include h

lemma reg : Ev (l.f.Regular l.k x) := l.regular h.room

lemma B : Near (𝓝 (l.m.f.B p)) (l.f.B x) :=
  near_close (h.near.map_nhds h.valid.cd_B.continuousAt) (l.blend.near_B _ h.room)

lemma I : Near (𝓝 (l.m.f.I p)) (l.f.I x) :=
  near_close (h.near.map_nhds h.valid.cd_I.continuousAt) (l.blend.near_I _ h.room)

lemma Ω : Near (𝓝 (l.m.f.Ω p)) (l.f.Ω x) := h.I.apply 0

lemma g : Near (𝓝 (l.m.f.g p)) (l.f.g x) := by
  rw [← h.valid.metric_B]
  exact (h.B.map_nhds (cd_metric (k := 0) contDiffAt_id).continuousAt).congr
    (h.reg.mono fun r => r.metric_B)

lemma inv : Near (𝓝 (l.m.f.g p)⁻¹) (l.f.g x)⁻¹ :=
  h.g.tendsto.matrix_inv h.valid.sliced.det_ne

lemma near_J : Near (𝓝 (J l.m.f p)) (J l.f x) := by
  have y : Near (𝓝 (Y (l.m.f.B p))) (Y (l.f.B x)) :=
    h.B.map_nhds (cd_Y (k := 0) contDiffAt_id h.valid.good_B.det).continuousAt
  exact (Near.const tau).tendsto.bil y.tendsto h.I.tendsto

lemma near_n : Near (𝓝 (cov l.m.f.Ω p)) (n l.f x) := by
  rw [cov_eq (low_ne l.valid) h.valid]
  have en := h.B.map_nhds (cd_e (k := 0) contDiffAt_id).continuousAt
  exact near_pi.mpr fun i => (Near.const tau).tendsto.bil (en.apply i).tendsto h.I.tendsto

lemma works (mem : p ∈ l.m.K) : Ev (l.r.Works l.f.g x) := by
  have v := (h.near.map_nhds l.r.vel_cd.continuous.continuousAt).tendsto
  exact (h.g.tendsto.bil v v).eventually (gt_mem_nhds (l.rail p mem))

lemma err_small : ‖err l.f x‖ ≺[l.z.large] 1 :=
  fun k => l.blend.defect x h.room (k.trans (l.z.large.of_bound
    (Bound.of_le (.of_forall (norm_nonneg _)) (h.reg.mono fun r => err_bound (low_ne l.valid) r))))

lemma sq_small : ‖sq l.f x‖ ≺[l.z.large] 1 :=
  fun k => l.blend.defect x h.room (k.trans (l.z.large.of_bound
    (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall abs_sq))))

lemma near_cov : Near (𝓝 (cov l.m.f.Ω p)) (cov l.f.Ω x) := near_close h.near_n h.err_small.strict

lemma grad : Near (𝓝 (l.m.f.grad p)) (l.f.grad x) :=
  h.inv.tendsto.matrix_mulVec h.near_cov.tendsto

lemma tilt_neg (zero : l.m.f.Ω p = 0) (high : Ev (floorR l.R ≤ l.f.Ω x))
    (H : ℝ) (good : 0 < J l.m.f p + H * l.m.f.grad p 0) :
    Ev (bil (l.f.g x)⁻¹ (tilt l.f x H) (tilt l.f x H) < 0) := by
  let dt : V 4 := Pi.single 0 1
  have t : Near (𝓝 (cov l.m.f.Ω p)) (tilt l.f x H) := by
    simpa [zero, tilt, dt] using h.near_cov.sub (((Near.const H).mul h.Ω).smul (.const dt))
  have a : Near (𝓝 (-(H • dt))) (adj l.f x H) := by
    simpa [adj, dt] using
      (l.near_scaled high (l.strict_floor h.err_small)).sub (.const (H • dt))
  have b : Near (𝓝 (- (2 * (H * l.m.f.grad p 0))))
      (bil (l.f.g x)⁻¹ (adj l.f x H) (n l.f x + tilt l.f x H)) := by
    have u := h.inv.tendsto.bil a.tendsto (h.near_n.add t).tendsto
    rw [bil_neg_left, bil_add_right, bil_smul_left, show dt = Pi.single 0 1 from rfl,
      bil_single_left, ← grad_eq, ← two_mul] at u
    exact u
  have s : Near (𝓝 0) ((l.f.Ω x)⁻¹ * sq l.f x) := l.near_scaled high (l.strict_floor h.sq_small)
  have k := ((s.sub ((Near.const 2).mul h.near_J)).add b).ev_lt (.const 0) (by linarith only [good])
  filter_upwards [h.reg,k,l.floor_pos,high] with i r neg p le
  have pos := p.trans_le le
  rw [← tilt_norm r pos] at neg
  exact neg_of_mul_neg_right neg (inv_nonneg.mpr pos.le)

lemma grad_pos (pos : 0 < l.m.f.grad p 0) : Ev (0 < l.f.grad x 0) :=
  (Near.const 0).ev_lt (h.grad.apply 0) pos

/-- The branch sign cannot switch. Includes the quiet vertex regime. -/
lemma sign_ne (mem : p ∈ l.m.K) (zero : l.m.f.Ω p = 0)
    (high : Ev (floorR l.R ≤ l.f.Ω x)) :
    Ev (l.f.grad x 0 ≠ 0) := by
  by_cases t : l.m.Tip p
  · have jp := (tip_info l.valid l.coast mem t).1
    filter_upwards [h.reg,h.tilt_neg zero high 0 (by simpa)] with i r neg
    apply time_ne r.sliced
    rw [grad_eq, dual_norm r.sliced]
    simpa [tilt] using neg
  · exact (h.grad_pos (l.valid.scri mem t zero).1).mono fun p => p.ne'

lemma tilt_out (mem : p ∈ l.m.K) (zero : l.m.f.Ω p = 0)
    (high : Ev (floorR l.R ≤ l.f.Ω x)) (sign : Ev (0 ≤ l.f.grad x 0)) :
    Ev (Outflow l.f x (tilt l.f x l.H)) :=
  filter_all _ => tilt_time (¡h.reg).sliced l.tilted.1 ((¡l.floor_pos).trans_le ¡high)
    ¡sign ¡(h.tilt_neg zero high _ (l.tilted.2 _ mem zero))

lemma top_out (mem : p ∈ l.m.K) (zero : l.m.w p = 0) :
    Ev (ContDiffAt ℝ 1 l.m.w x ∧ Outflow l.f x (cov l.m.w x)) := by
  have c := (l.valid.cd_w mem zero).mono fun _ w => w.of_le l.one
  refine (h.near.ev c).and ?_
  have g : Near (𝓝 (l.m.topGrad p)) ((l.f.g x)⁻¹ *ᵥ cov l.m.w x) :=
    h.inv.tendsto.matrix_mulVec
      (h.near.map_nhds (continuousAt_cov c.self_of_nhds)).tendsto
  exact ev_and.mpr ⟨(h.g.tendsto.bil g.tendsto g.tendsto).eventually
    (gt_mem_nhds (l.strict mem zero)),
    (Near.const 0).ev_lt (g.apply 0) (l.valid.top mem zero).1⟩

end Probe

/-! ## Retention -/

abbrev K (ε : Hy ℝ) : Hy (Set (V 4)) := kept l.m l.B l.C l.H ε l.R l.f

structure Small (ε : Hy ℝ) : Prop where
  pos : Ev (0 < ε)
  tiny : Near (𝓝 0) ε

variable {ε : Hy ℝ} (s : Small ε)

include s

lemma Small.lower {w : V 4 → ℝ}
    (h : Near (𝓝 p) x) (gap : ∃ d > 0, ∀ᶠ q in 𝓝 p, d < w q) :
    Ev (∀ᶠ q in 𝓝 x, ε * q 0 ≤ w q) := by
  obtain ⟨d,pos,g⟩ := gap
  have e := (s.tiny.mul (h.apply 0)).ev_lt (.const d) (by simpa)
  filter_upwards [e,h.ev g.eventually_nhds] with i lt g
  have c : ContinuousAt (fun q => ε * q 0) x :=
    (continuous_const.mul (continuous_apply _)).continuousAt
  filter_upwards [c.eventually (gt_mem_nhds lt),g] with q a b
  exact (a.trans b).le

lemma lower (h : Near (𝓝 p) x) (mem : p ∈ l.m.K) (pos : 0 < l.m.w p) :
    Ev (ε * x 0 ≤ l.m.w x) :=
  (s.lower h (l.valid.gap mem pos)).mono fun e => e.self_of_nhds

lemma compact : Ev (IsCompact (l.K ε)) := by
  refine Ev.mp ?_ (.of_forall (compact_kept l.hood.compact l.hood.op))
  refine ev_forall.mpr fun x => ev_imp.mpr fun m => ev_imp.mpr fun t => ?_
  have r := l.room m t
  refine ((l.regular r).mono fun g => g.cd_Ω.continuousAt).and ((l.grad_continuous r).and ?_)
  obtain ⟨p,c,h⟩ := l.hood.compact.exists_near m
  rcases l.hood.gap c with g|g
  · exact (s.lower h g).mono fun e => Or.inr e.self_of_nhds
  · exact (h.ev g).mono fun w => Or.inl w.continuousAt

omit s

structure InGate (ε : Hy ℝ) (x : Hy (V 4)) : Prop extends Small ε where
  kept : Ev (x ∈ l.K ε)

namespace InGate
variable {l} (h : l.InGate ε x)
include h

lemma mem : Ev (x ∈ l.C) := h.kept.mono fun m => m.hood
lemma time : Ev (0 ≤ x 0) := h.kept.mono fun m => m.nonneg
lemma high : Ev (floorR l.R ≤ l.f.Ω x) := h.kept.mono fun m => m.above l.tilted.1
lemma Ω : Ev (0 < l.f.Ω x) := filter_all _ => (¡l.floor_pos).trans_le ¡h.high
lemma room : Ev (x ∈ l.m.Room l.ρ) := l.room h.mem h.time
lemma healthy : Ev (Healthy l.f.g x) := l.health h.room

lemma branch (near : Near (𝓝 p) x) (b : p ∈ l.B) : Ev (0 ≤ l.f.grad x 0) :=
  filter_all _ => (¡h.kept).branch ¡(near.open l.hood.op b)

lemma w : Ev (0 ≤ l.m.w x) :=
  filter_all _ => (mul_nonneg (¡h.pos).le ¡h.time).trans (¡h.kept).top

lemma limit : ∃ p ∈ l.m.K, l.Probe x p := by
  obtain ⟨p,c,n⟩ := l.hood.compact.exists_near h.mem
  have a : l.Probe x p := ⟨n,h.room,l.hood.exact_ c⟩
  refine ⟨_, l.hood.detects c ((Near.const 0).le (n.apply 0) h.time)
    ((Near.const 0).le a.Ω (h.Ω.mono fun z => z.le)) ?_
    (fun b => (Near.const 0).le (a.grad.apply 0) (h.branch n b)),a⟩
  rcases l.hood.gap c with ⟨d,pos,g⟩|g
  · exact (pos.trans g.self_of_nhds).le
  · exact (Near.const 0).le (n.map_nhds g.self_of_nhds.continuousAt) h.w

lemma rail : Ev (l.r.Works l.f.g x) := by
  obtain ⟨p,m,a⟩ := h.limit
  exact a.works m

lemma sign (a : l.Probe x p) (m : p ∈ l.m.K) (zero : l.m.f.Ω p = 0) :
    Ev (0 < l.f.grad x 0) := by
  by_cases t : l.m.Tip p
  · exact filter_all _ => lt_of_le_of_ne ¡(h.branch a.near (l.hood.covers t))
      (¡(a.sign_ne m zero h.high)).symm
  · exact a.grad_pos (l.valid.scri m t zero).1

lemma branch_free : Ev (∀ᶠ q in 𝓝 x, q ∈ l.B → 0 ≤ l.f.grad q 0) := by
  obtain ⟨p,m,a⟩ := h.limit
  by_cases b : p ∈ closure l.B
  · have z : Ev (0 < l.f.grad x 0) := by
      by_cases t : l.m.Tip p
      · exact h.sign a m (Ω_tip l.valid t)
      · exact a.grad_pos ((l.hood.branch m b).2 t)
    filter_upwards [z,l.grad_continuous h.room] with i pos c
    filter_upwards [(continuousAt_pi.mp c 0).eventually (lt_mem_nhds pos)] with q pos _
    exact pos.le
  · have e : ∀ᶠ q in 𝓝 p, q ∉ closure l.B := isClosed_closure.isOpen_compl.mem_nhds b
    filter_upwards [a.near.ev e.eventually_nhds] with i e
    exact e.mono fun _ n m => (n (subset_closure m)).elim

lemma down : Ev (0 < x 0 → ∀ᶠ q in prior l.f.g x, q ∈ l.K ε) := by
  obtain ⟨p,m,a⟩ := h.limit
  have top : Ev (∀ᶠ q in prior l.f.g x, ε * q 0 ≤ l.m.w q) := by
    rcases (l.valid.w_nonneg m).eq_or_lt with z|pos
    · filter_upwards [h.healthy,h.kept,h.pos,a.top_out m z.symm] with i g k pos t
      exact prior_top g k.top pos.le t.1 t.2
    · exact (h.toSmall.lower a.near (l.valid.gap m pos)).mono fun e => e.filter_mono prior_le
  have out : Ev (threshold l.R l.H x = l.f.Ω x → Outflow l.f x (tilt l.f x l.H)) := by
    refine ev_imp.mpr fun eq => ?_
    have z := ((l.threshold_tiny a.near).eq_of_eq a.Ω eq).symm
    exact a.tilt_out m z h.high ((h.sign a m z).mono fun pos => pos.le)
  exact filter_all _ => fun pos => prior_gate ¡(l.inside a.near m) pos ¡h.branch_free
    (prior_high ¡h.healthy ((¡a.reg).cd_Ω.of_le l.one) (¡h.kept).high ¡out) ¡top

end InGate

include s

lemma on_gate {P : Hy (V 4 → Prop)} (h : ∀ p : Hy (V 4), l.InGate ε p → Ev (P p)) :
    Ev (∀ p ∈ l.K ε, P p) :=
  ev_forall.mpr fun p => ev_imp.mpr fun m => h p ⟨s,m⟩

lemma base : Ev (Base l.f.g (l.K ε)) :=
  filter_all _ => ⟨¡(l.compact s),
    ¡(l.on_gate s fun _ => InGate.healthy),
    ¡(l.on_gate s fun _ => InGate.time),
    ¡(l.on_gate s fun _ => InGate.down)⟩

lemma works : Ev (∀ p ∈ l.K ε, l.r.Works l.f.g p) :=
  l.on_gate s fun _ => InGate.rail

lemma sound : Ev (∀ p ∈ l.K ε, Sound l.m l.k l.ρ l.f l.μ p) := by
  obtain ⟨a,tiny,r⟩ := l.retain
  have cond : Ev (∀ p ∈ l.K ε, p ∈ l.m.Room l.ρ ∧ 0 ≤ p 0 ∧ a ≤ l.f.Ω p) := by
    refine l.on_gate s fun _ h => h.room.and (h.time.and ?_)
    filter_upwards [h.high,(l.strict_floor tiny).lt,l.floor_pos] with i high lt pos
    exact (le_abs_self _).trans ((lt.trans_eq (abs_of_pos pos)).le.trans high)
  refine l.on_gate s fun _ h => ?_
  exact filter_all _ => ⟨¡(l.blend.regular _ h.room),¡h.room,¡h.Ω,
    (¡r).2.2 _ (¡(l.base s)).compact ¡cond (¡(l.base s)).down _ ¡h.kept⟩

omit s

lemma μ_pos : Ev (0 < l.μ) := by
  obtain ⟨_,_,r⟩ := l.retain
  exact r.left

/-! ## Separation in standard projections -/

lemma no_tip {m : Model} (fin : m.quiet = false) : ¬m.Tip p :=
  fun t => Bool.false_ne_true (fin.symm.trans t.1)

lemma transverse (hp : p ∈ l.m.K) (t : ¬l.m.Tip p) (z : l.m.f.Ω p = 0) :
    fderiv ℝ l.m.f.Ω p (l.r.vel p) < 0 := by
  have s := (l.valid.exact_mem hp).sliced
  obtain ⟨pos,null⟩ := l.valid.scri hp t z
  have n : l.m.f.grad p ≠ 0 := fun e => pos.ne' (congrFun e 0)
  have b := s.good.bil_time_causal (l.rail p hp).time
    (s.causal_iff.mpr ⟨null.le,pos.le⟩) n
  rw [Cone.ofSlice_g, grad_eq, bil, mulVec_inv_mulVec₀ s.det_ne, dotProduct_comm, cov_dot] at b
  exact b

variable [RailAPI] {q : V 4}

lemma vertical (hp : p ∈ l.m.K) {t} (ht : t ∈ Icc 0 (p 0)) : l.r.atT p t ∈ l.m.K :=
  RailAPI.vertical l.valid.compact.isClosed
    (fun _ h => (l.valid.exact_mem h).cd_g.continuousAt)
    (fun _ h => (l.valid.exact_ h).mono fun _ g => g.sliced)
    (RailAPI.model_down l.valid) l.rail hp ht

lemma scri_last (hp : p ∈ l.m.K) (t : ¬l.m.Tip p) (z : l.m.f.Ω p = 0)
    (hq : q ∈ l.m.K) (e : l.r.proj q = l.r.proj p) :
    q 0 ≤ p 0 := by
  by_contra! lt
  have r := Rail.atT_of_proj_eq e
  have c := ((l.valid.exact_mem hp).cd_Ω.differentiableAt (low_ne l.valid)).hasFDerivAt
  have d := c.comp_hasDerivAt_of_eq _ (l.r.hasDerivAt_atT q (p 0)) r.symm
  rw [r] at d
  apply (l.transverse hp t z).not_ge
  apply ge_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr lt)] with s hs
  rw [Function.comp_apply, Function.comp_apply, r,z,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) (l.valid.Ω_nonneg (l.vertical hq
    ⟨add_nonneg (l.valid.time_nonneg hp) hs.1.le,by linarith only [hs.2]⟩))

lemma proj_inj (fin : l.m.quiet = false) (hp : p ∈ l.m.K) (hq : q ∈ l.m.K)
    (zp : l.m.f.Ω p = 0) (zq : l.m.f.Ω q = 0) (e : l.r.proj p = l.r.proj q) :
    p = q := by
  have a := (l.scri_last hq (no_tip fin) zq hp e).antisymm
    (l.scri_last hp (no_tip fin) zp hq e.symm)
  exact (l.r.atT_self p).symm.trans ((congrArg _ a).trans (Rail.atT_of_proj_eq e))

lemma proj_lt (hp : p ∈ l.m.K) (pos : 0 < p 0) : rad (l.r.proj p) < l.m.R := by
  have b := l.vertical hp (left_mem_Icc.mpr pos.le)
  rw [Rail.atT_zero] at b
  refine (l.valid.bottom b).lt_of_ne fun e => ?_
  have m : tx 0 (l.r.proj p) ∈ l.m.Rim := ⟨rfl,by simpa using e⟩
  exact pos.not_ge (l.scri_last b (l.valid.rim_not_tip m) (l.valid.rim_Ω m) hp
    (l.r.proj_bottom _).symm)

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim
