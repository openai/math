module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout.OutwardEmitSnout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2Past

/-!
# Emissions: linear inversion via seams with prescribed reading

Our basic linear solver uses a shooting argument and compactness.
Consider homogeneous solutions at the seams (period steps), ending
at time zero. A seam solution x must obey a recurrence
`x(k+1) = A(k) x(k)`, where `A(k)` is the step map. The step
merely advances Cauchy data by one period. We seek solutions
controlled with weights in the shop's state norm, satisfying
`L x(0) = z` (readout). This file sets up:

* the finite-shot and ancient problems at seams;
* existence, given a priori estimates, by finite shooting with
  n-dimensional input and passage to the limit;
* reduction of the wave problem to the seam problem;
* the correspondences for periodic perturbations.

Then it supplies the crucial estimate itself.
In brief, one must exclude homogeneous recurrence solutions x
of weighted cost one with tiny readout (or even approximate
solutions with tiny weighted error). On windows we obtain
a shadow y in the frozen model, via the linear-wave compactness
theory of the main proof. Here is the argument:

* On the past, shadow around the head. Readout zero
  implies y(0) = 0 by injectivity on the past subspace.
  Thus y extends as a full solution, hence y = 0 by the gap.
  Cold then gives that x was high-order tiny at all
  finite indices.
* At infinitely negative centers (with magnification by the local
  weight), the shadow is a full solution, hence zero; again
  the values are high-order tiny (compared with the local weight).
  Thus the past case.
* On an infinitely long segment ending at zero, impose
  that at the starting seam x belongs to a finite-dimensional shot
  space: this is a subspace of the frozen past subspace there.
  At that seam (again magnifying), we have high-order
  approximation to the shadow, this time simply by finite
  dimensionality (and continuous linear coordinates
  on the shot space).
  Hence y(0) belongs to the past subspace but is also stable;
  thus y(0) = 0 and x is high-order tiny (compared with weight)
  at the start. So by extending by zero we reduce to the past case!

This corresponds to “Uniform inversion on the actual half-line”
in PRS VI.D.1 (including the use there of both full-line and
half-line frozen models), but without having to stabilize, work on
ℓ², or prove adjoint estimates. We directly solve the homogeneous
problem with asymptotic condition and prescribed readout; that's all
we'll need, thanks to secant identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Extensions.Matrix

open Ha Ground Ultra Set Topology

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Node (I : Type) := Phase (I → ℝ)
abbrev Shot (I : Type) (n : ℕ) := V n →ₗ[ℝ] Node I

variable {I : Type} [Fintype I] {n : ℕ}

abbrev step (l : Machine I) (c : Shop) (P : ℝ) (k : ℤ) :=
  (l.advance (k * P)).monoMap c P

/-- Seam recurrence. Use on downward slabs (D an interval ending at zero). -/
def Orbit (l : Machine I) (c : Shop) (P : ℝ) (D : Set ℤ) (x : ℤ → Node I) : Prop :=
  ∀ k ∈ D, k < 0 → x (k + 1) = step l c P k (x k)

def cost (c : Shop) (s : ℝ) (w : ℤ → ℝ) (D : Set ℤ) : Gauge (ℤ → Node I) :=
  ⟨fun x B => 0 ≤ B ∧ ∀ k ∈ D, c.state s 0 (x k) (B * w k)⟩

def Estimate (l : Machine I) (c : Shop) (P s : ℝ) (w : ℤ → ℝ) (L : Reading I n)
    (D : Set ℤ) (adm : (ℤ → Node I) → Prop) (C : ℝ) : Prop :=
  ∀ x, adm x → Orbit l c P D x → (cost c s w D).mem x →
    cost c s w D x (C * ‖L (x 0)‖)

def Solves (l : Machine I) (c : Shop) (P s : ℝ) (w : ℤ → ℝ) (L : Reading I n)
    (D : Set ℤ) (C : ℝ) : Prop :=
  ∀ y, ∃ x, Orbit l c P D x ∧ L (x 0) = y ∧ cost c s w D x (C * ‖y‖)

/-- Both solvability and estimate on the past half-line, at seams. -/
structure Seam (l : Machine I) (c : Shop) (P s : ℝ) (w : ℤ → ℝ)
    (L : Reading I n) (C : ℝ) : Prop where
  solve : Solves l c P s w L (Iic 0) C
  estimate : Estimate l c P s w L (Iic 0) (fun _ => True) C

/-- Basic hypotheses for the step. -/
structure Grid (l : Machine I) (c : Shop) (P s : ℝ) : Prop where
  period : 0 < P
  level : 20 < s
  periodic : c.Periodic P
  aligned : l.Aligned P
  can : l.Can c s (Iic 0)

variable {l : Machine I} {c : Shop} {P r s β : ℝ} {w : ℤ → ℝ} {L : Reading I n}
  {A C C' : ℝ} {D D' : Set ℤ} {adm : (ℤ → Node I) → Prop} {a k : ℤ}

theorem Weight.cost_valid (hw : Weight w) (hd : D ⊆ Iic 0) :
    (cost (I := I) c s w D).Valid where
  nonneg _ _ h := h.1
  zero := ⟨le_rfl, fun _ _ => by rw [zero_mul]; exact Shop.state_valid.zero⟩
  mono _ _ _ hx h := ⟨hx.1.trans h, fun _ hi => Shop.state_valid.mono (hx.2 _ hi)
    (mul_le_mul_of_nonneg_right h (hw.pos _ (hd hi)).le)⟩
  add _ _ _ _ hx hy := ⟨add_nonneg hx.1 hy.1, fun _ hi => by
    rw [add_mul]
    exact Shop.state_valid.add (hx.2 _ hi) (hy.2 _ hi)⟩
  smul b _ _ hx := ⟨mul_nonneg (abs_nonneg _) hx.1, fun _ hi => by
    rw [mul_assoc]
    exact Shop.state_valid.smul b (hx.2 _ hi)⟩
  closed _ _ h := ⟨le_of_forall_gt_imp_ge_of_dense fun _ ht => (h _ ht).1,
    fun _ hi => Shop.state_valid.closed fun t ht => by
      have hp := hw.pos _ (hd hi)
      simpa only [div_mul_cancel₀ t hp.ne'] using (h _ ((lt_div_iff₀ hp).mpr ht)).2 _ hi⟩

theorem Estimate.mono (h : Estimate l c P s w L D adm C)
    (hw : Weight w) (hd : D ⊆ Iic 0) (hC : C ≤ C') :
    Estimate l c P s w L D adm C' :=
  fun x ha ho hm => (hw.cost_valid hd).mono (h x ha ho hm)
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem Solves.mono (h : Solves l c P s w L D C)
    (hw : Weight w) (hd : D ⊆ Iic 0) (hC : C ≤ C') :
    Solves l c P s w L D C' := fun y =>
  (h y).imp fun _ ⟨ho, he, hb⟩ => ⟨ho, he, (hw.cost_valid hd).mono hb
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

theorem Solves.restrict (h : Solves l c P s w L D C) (hd : D' ⊆ D) :
    Solves l c P s w L D' C := fun y =>
  (h y).imp fun _ ⟨ho, he, hb, hx⟩ =>
    ⟨fun i hi => ho i (hd hi), he, hb, fun i hi => hx i (hd hi)⟩

theorem step_maps : MapsTo (· + k * P) (Icc 0 P) (slab P k) :=
  fun _ ht => ⟨le_add_of_nonneg_left ht.1, by push_cast; linarith only [ht.2]⟩

namespace Grid

theorem state (h : Grid l c P s) (t : ℝ) (k : ℤ) :
    c.state (E := I → ℝ) t (k * P) = c.state t 0 := by
  simpa only [zero_add] using (h.periodic.state t).int_mul k 0

variable [RunAPI]

theorem step_can (h : Grid l c P s) (hk : k < 0) :
    (l.advance (k * P)).Can c s (Icc 0 P) := by
  rw [← (h.periodic.int_mul k).advance]
  exact h.can.advance (h.aligned.int_mul _) (fun _ ht => slab_past h.period hk (step_maps ht))

theorem step_bound (h : Grid l c P s) (hk : k < 0) (hr : 20 ≤ r) (hrs : r ≤ s) :
    ((c.state r 0).op (c.state r 0)).mem (step l c P k) := by
  have hc := (h.step_can hk).of_le hrs
  obtain ⟨B, hb⟩ := hc.estimate h.period Machine.aligned_zero (le_trans (by norm_num) hr)
  refine ⟨B, hb.nonneg, ?_⟩
  intro x A hx
  obtain ⟨hu, hi⟩ := hc.ready.solve h.period Machine.aligned_zero
    ⟨_, Shop.state_of_le hx hr⟩ Shop.force_valid.zero_mem
  have he := hc.ready.eq_cycle h.period Machine.aligned_zero hu hi
  have hw := hb.hom hu (A := A) (by rw [hi]; exact hx.2)
  have hp := right_mem_Icc.mpr h.period.le
  have hst : c.state (E := I → ℝ) r P = c.state r 0 := by simpa using h.state r 1
  rw [← hst, step, Machine.monoMap, ← he]
  exact ⟨hu.fits _ hp, hw.pair _ hp⟩

theorem step_mem (h : Grid l c P s) (hk : k < 0) {x : Node I} (hx : (c.state s 0).mem x) :
    (c.state s 0).mem (step l c P k x) := by
  obtain ⟨_, _, hb⟩ := h.step_bound hk h.level.le le_rfl
  obtain ⟨_, hx⟩ := hx
  exact ⟨_, hb hx⟩

end Grid

/-! ## Shooting -/

theorem cost_mem_finite {x : ℤ → Node I}
    (hw : Weight w) (hd : D ⊆ Iic 0) (hfin : D.Finite)
    (hx : ∀ i ∈ D, (c.state s 0).mem (x i)) :
    (cost c s w D).mem x := by
  obtain ⟨B, hb⟩ := (hfin.image (fun i => (c.state s 0).norm (x i) / w i)).bddAbove
  exact ⟨max 0 B, le_max_left .., fun i hi => Shop.state_valid.ball_iff.mpr
    ⟨hx i hi, (div_le_iff₀ (hw.pos _ (hd hi))).mp
      ((hb (mem_image_of_mem _ hi)).trans (le_max_right ..))⟩⟩

/-- Start at the leftmost seam in a prescribed range. -/
def fired (a : ℤ) (J : Shot I n) (x : ℤ → Node I) := x a ∈ LinearMap.range J

theorem transfer (l : Machine I) (c : Shop) (P : ℝ) (a : ℤ) :
    ∃ F : ℤ → Module.End ℝ (Node I), F a = 1 ∧
      ∀ i ≥ a, F (i + 1) = step l c P i * F i := by
  let f : ℕ → Module.End ℝ (Node I) :=
    Nat.rec 1 fun n A => step l c P (a + n) * A
  refine ⟨fun i => f (i - a).toNat, by beta_reduce; rw [sub_self]; rfl, fun i hi => ?_⟩
  beta_reduce
  rw [show (i + 1 - a).toNat = (i - a).toNat + 1 by omega]
  change step l c P (a + _) * _ = _
  rw [show a + (i - a).toNat = i by omega]

/-- A priori estimates with n-dimensional input at a ⇒ terminal solvability. -/
theorem shoot [RunAPI] [StateAPI]
    (g : Grid l c P s) (hw : Weight w) (ha : a ≤ 0)
    (J : Shot I n) (hJ : ∀ y, (c.state s 0).mem (J y)) (hj : Function.Injective J)
    (h : Estimate l c P s w L (Icc a 0) (fired a J) C) :
    Solves l c P s w L (Icc a 0) C := by
  obtain ⟨F, h0, hF⟩ := transfer l c P a
  let x (y : V n) (i : ℤ) := F i (J y)
  let f := L.comp ((F 0).comp J)
  have stepper (y : V n) {i} (hi : a ≤ i) :
      x y (i + 1) = step l c P i (x y i) := by unfold x; rw [hF i hi]; rfl
  have orb (y : V n) : Orbit l c P (Icc a 0) (x y) := fun _ hi _ => stepper y hi.1
  have start (y : V n) : x y a = J y := by unfold x; rw [h0]; rfl
  have bound (y : V n) : cost c s w (Icc a 0) (x y) (C * ‖f y‖) := by
    apply h _ ⟨y, (start y).symm⟩ (orb y)
    apply cost_mem_finite hw Icc_subset_Iic_self (finite_Icc ..)
    rintro i ⟨hi, hi'⟩
    induction i, hi using Int.leInduction with
    | base => rw [start]; exact hJ y
    | succ i hi ih =>
        rw [stepper y hi]
        exact g.step_mem hi' (ih (by omega))
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    have hm := (bound y).2 a ⟨le_rfl, ha⟩
    rw [hy, norm_zero, mul_zero, zero_mul, start] at hm
    exact hj ((Shop.state_sep hm).trans (map_zero J).symm)
  intro z
  obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.mp hinj z
  exact ⟨_, orb y, rfl, bound y⟩

/-! ## Passage to a compact limit of longer and longer solutions -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {x : Hy E} {u v : E}

theorem approx_map (hp : p.Valid) (hq : q.Valid)
    {f : E →ₗ[ℝ] F} (hf : (p.op q).mem f)
    (hx : x - u ≺₀g[p] 1) :
    f x - f u ≺₀g[q] 1 := by
  simpa only [one_mul, map_sub] using ((hp.op hq).bound_const hf).apply_right hx

theorem approx_unique (hp : p.Valid) (h : p.Separated)
    (hu : x - u ≺₀g[p] 1) (hv : x - v ≺₀g[p] 1) : u = v :=
  sub_eq_zero.mp (h (hp.tendsto_unique (hp.tendsto_uf_iff.mpr hu) (hp.tendsto_uf_iff.mpr hv)))

end

theorem sep {E : Type} [NormedAddCommGroup E] : (Gauge.ofNorm (E := E)).Separated :=
  fun _ h => norm_le_zero_iff.mp h

theorem Bounded.op (h : Bounded L) (hs : 20 ≤ s) :
    ((Phase.gauge s).op Gauge.ofNorm).mem L := by
  obtain ⟨_, hp, hb⟩ := h
  exact ⟨_, hp.le, fun _ _ hx => hb (Phase.gauge_of_le hx hs)⟩

theorem Deep.exists_le (i : Hy ℤ) : ∃ a : Hy ℤ, Deep a ∧ Ev (a ≤ i) := by
  refine ⟨min i (-↑UIdx.index), fun j => ?_, .of_forall (min_le_left ..)⟩
  filter_upwards [ev_index (-j).toNat] with _ h
  omega

theorem solves_past [RunAPI] [StateAPI] (g : Grid l c P s)
    (hp : 0 < C) (hL : Bounded L)
    (h : ∀ a ≤ 0, Solves l c P s w L (Icc a 0) C) :
    Solves l c P s w L (Iic 0) C := by
  intro y
  -- A solution on an infinitely long segment with the same cost.
  obtain ⟨a, ha, ha0⟩ := Deep.exists_le 0
  have hx : Ev (∃ x, Orbit l c P (Icc a 0) x ∧ L (x 0) = y ∧
      cost c s w (Icc a 0) x (C * ‖y‖)) := by
    filter_upwards [ha0] with _ ha0 using h a ha0 y
  obtain ⟨x, hx⟩ := ev_exists.mp hx
  -- Compact embedding into state 20; take limits at all past seams.
  have ex (i : ℤ) (hi : i ≤ 0) :
      ∃ z : Node I, c.state s 0 z (C * ‖y‖ * w i) ∧ x i - z ≺₀g[c.state 20 0] 1 := by
    have hb : Ev (c.state s 0 (x i) (C * ‖y‖ * w i)) := by
      filter_upwards [hx, ha i] with _ hx hai using hx.2.2.2 i ⟨hai, hi⟩
    obtain ⟨z, hz, ht⟩ := (StateAPI.state_compact g.can.ready.shop g.level.le g.level
      (A := C * ‖y‖ * w i) (t := 0)).lim
      (u := ultra) (f := fun j => @x j i) hb
    exact ⟨z, hz, Shop.state_valid.tendsto_uf_iff.mp ht⟩
  choose! z hz close using ex
  refine ⟨z, ?_, ?_, mul_nonneg hp.le (norm_nonneg _), hz⟩
  · intro i _ hi
    apply approx_unique Shop.state_valid Shop.state_sep (close (i + 1) hi)
    apply (approx_map Shop.state_valid Shop.state_valid
      (g.step_bound hi le_rfl g.level.le) (close i hi.le)).congr
    filter_upwards [hx, ha i] with _ hx hai
    rw [hx.1 i ⟨hai, hi.le⟩ hi]
  · have e : L (x 0) - L (z 0) ≺₀g[Gauge.ofNorm] 1 :=
      approx_map Phase.gauge_valid Gauge.ofNorm_valid (hL.op le_rfl)
        ((close 0 le_rfl).map (.of_forall fun _ h => h.2))
    apply approx_unique Gauge.ofNorm_valid sep e
    apply Gauge.ofNorm_valid.evValid.zero.congr
    filter_upwards [hx] with _ hx
    rw [hx.2.1, sub_self]

/-! ## Stationary case -/

theorem step_stationary (hp : l.Periodic P) (k : ℤ) :
    step l c P k = l.monoMap c P := by rw [step, (hp.int_mul k).advance]

/-- Endpoints are exactly the past subspace for exponential weights. -/
theorem past_iff (hp : l.Periodic P) {u : Node I} :
    u ∈ past l c P s β ↔
      ∃ x, Orbit l c P (Iic 0) x ∧ (cost c s (Green.weight (β * P)) (Iic 0)).mem x ∧
        x 0 = u := by
  unfold past
  rw [Green.mem_past Shop.state_valid]
  constructor
  · rintro ⟨x, hx, hom, rfl⟩
    exact ⟨x, fun i _ _ => by rw [step_stationary hp, Green.homogeneous_iff.mp hom], hx, rfl⟩
  · rintro ⟨x, hx, ⟨B, hB, hb⟩, rfl⟩
    have step' (i) (hi : i < 0) : x (i + 1) = l.monoMap c P (x i) := by
      rw [hx i hi.le hi, step_stationary hp]
    obtain ⟨z, hz, hom⟩ := extend_past step'
    exact ⟨z, ⟨B, hB, fun i hi => by rw [hz i hi]; exact hb i hi⟩, hom, hz 0 le_rfl⟩

theorem Seam.bijOn [StateAPI] (hp : l.Periodic P)
    (h : Seam l c P s (Green.weight (β * P)) L C) :
    BijOn L (past l c P s β) univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro u hu v hv he
    have hsub := (past l c P s β).sub_mem hu hv
    obtain ⟨x, ho, hm, hx⟩ := (past_iff hp).mp hsub
    have hb := (h.estimate x trivial ho hm).2 0 self_mem_Iic
    rw [hx, map_sub, he, sub_self, norm_zero, mul_zero, zero_mul] at hb
    exact sub_eq_zero.mp (Shop.state_sep hb)
  · intro y _
    obtain ⟨x, ho, he, hb⟩ := h.solve y
    exact ⟨_, (past_iff hp).mpr ⟨x, ho, ⟨_, hb⟩, rfl⟩, he⟩

theorem weight_exp {a : ℝ} (ha : 0 ≤ a) : Weight (Green.weight a) where
  zero := Green.w_zero a
  pos _ _ := Green.w_pos ..
  mono _ _ _ _ h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) ha)

theorem rate_exp {b : Hy ℝ} (hb : Near (𝓝 β) b) (i : Hy ℤ) :
    Rate P (Green.weight (b * P)) i β := by
  have h : ContinuousAt (fun x => Real.exp (x * P)) β :=
    (continuousAt_id.mul continuousAt_const).rexp
  intro j _
  apply (hb.map h).congr
  apply Ev.of_forall
  intro _
  beta_reduce
  rw [Green.w_add, mul_div_cancel_left₀ _ (Green.w_pos ..).ne', Green.weight,
    Int.cast_one, one_mul]

/-- The walk hypotheses in the stationary perturbation for persistence. -/
theorem walk_stationary [DecidableEq I] {m : Hy (Machine I)} {b : Hy ℝ}
    (hs : 22 ≤ s) (hr : s ≤ r + 1) (h : Frozen l c P r s β)
    (hL : Bounded L) (hbij : BijOn L (past l c P s β) univ)
    (hm : ∀ [UIdx], m.Post c P r) (hu : l.Upper c P r s m (Icc 0 P))
    (hb : Near (𝓝 β) b) (hb' : Ev (0 ≤ b)) :
    Walk c P r s m (Green.weight (b * P)) L := by
  have center (i : Hy ℤ) : Center c P r s m (Green.weight (b * P)) i l β := by
    obtain ⟨a, ha, _⟩ := Deep.exists_le 0
    refine ⟨h, ⟨-a, fun j => ?_, fun k _ => ?_⟩, rate_exp hb i⟩
    · filter_upwards [ha (-j)] with _ hj using le_neg.mpr hj
    · have e : (fun [UIdx] => m.advance (k * P)) = @m :=
        funext fun _ => (hm.periodic.int_mul k).advance
      rwa [e]
  refine ⟨hs, hr, hL, .of_forall (hm.ready.mono (subset_univ _)),
    .of_forall hm.periodic.aligned, ?_, ⟨_, _, center 0, hbij.injOn⟩,
    fun i _ => ⟨_, _, center i, L, hL, hbij.surjOn⟩⟩
  filter_upwards [hb'] with _ hb0 using
    weight_exp (mul_nonneg hb0 h.post.stationary.pos.le)

/-! ## Putting together estimates and shooting -/

section

variable [DecidableEq I] {m : Hy (Machine I)} {v : Hy (ℤ → ℝ)}

theorem Walk.station (h : Walk c P r s m v L) :
    ∃ l : Machine I, l.Stationary c P :=
  let ⟨l, _, hc, _⟩ := h.head
  ⟨l, hc.frozen.post.stationary⟩

theorem Walk.period (h : Walk c P r s m v L) : 0 < P :=
  h.station.choose_spec.pos

theorem Walk.grid (h : Walk c P r s m v L) : Ev (Grid m c P s) := by
  filter_upwards [h.ready, h.aligned] with _ hr ha using ⟨h.period,
    lt_of_lt_of_le (by norm_num) h.level, h.station.choose_spec.periodic_shop,
    ha, hr.can (.inl h.high)⟩

theorem Walk.seam [RunAPI] [StateAPI] (h : Walk c P r s m v L)
    (hpast : ∃ C : ℝ, Ev (Estimate m c P s v L (Iic 0) (fun _ => True) C))
    (hshot : ∀ a : Hy ℤ, Deep a →
      ∃ J : Shot I n, (∀ y, (c.state s 0).mem (J y)) ∧ Function.Injective J ∧
        ∃ C : ℝ, Ev (Estimate m c P s v L (Icc a 0) (fired a J) C)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Seam m c P s v L C) := by
  obtain ⟨C, hc⟩ := hpast
  let D (n : ℕ) := max C ((n : ℝ) + 1)
  suffices ∃ k, Ev (∀ b, Solves m c P s v L (Icc b 0) (D k)) by
    obtain ⟨n, hn⟩ := this
    have hp : 0 < D n := by unfold D; positivity
    refine ⟨D n, hp, ?_⟩
    filter_upwards [hn, hc, h.grid, h.weight] with _ hn hc hg hw using
      ⟨solves_past hg hp h.bound (fun a _ => hn a),
        hc.mono hw (Subset.refl _) (le_max_left ..)⟩
  apply uniformize (fun k b => Solves m c P s v L (Icc b 0) (D k))
  · filter_upwards [h.weight] with _ hw b i j hij hi
    exact hi.mono hw Icc_subset_Iic_self (max_le_max le_rfl (by gcongr))
  · intro b
    obtain ⟨a, ha, hab⟩ := Deep.exists_le b
    obtain ⟨J, hJ, hj, B, hb⟩ := hshot a ha
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have hD : B ≤ D k := le_max_of_le_right (hk.le.trans (le_add_of_nonneg_right zero_le_one))
    refine ⟨k, ?_⟩
    filter_upwards [hb, hab, h.grid, h.weight, ha 0] with _ hb hab hg hw ha0
    exact ((shoot hg hw ha0 J hJ hj hb).mono hw Icc_subset_Iic_self hD).restrict
      (Icc_subset_Icc_left hab)

end

/-! ## Returning to waves: gluing the seam solution -/

theorem edge_mono (hp : 0 < P) {i j : ℤ} (h : i ≤ j) :
    (i : ℝ) * P ≤ j * P :=
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) hp.le

theorem edge_nonpos (hp : 0 < P) (h : k ≤ 0) : (k : ℝ) * P ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h) hp.le

/-- Truncation to a finite strip from a seam through a positive time z. -/
structure Strip where
  a : ℤ
  past : a ≤ 0
  z : ℝ
  pos : 0 < z
  top : z < 2

namespace Strip

def T (d : Strip) (P : ℝ) := Icc ((d.a : ℝ) * P) d.z

theorem span (d : Strip) (hp : 0 < P) : (d.a : ℝ) * P < d.z :=
  lt_of_le_of_lt (edge_nonpos hp d.past) d.pos

theorem left (d : Strip) (hp : 0 < P) : (d.a : ℝ) * P ∈ d.T P :=
  ⟨le_rfl, (d.span hp).le⟩

theorem sub (d : Strip) : d.T P ⊆ arena :=
  fun _ h => lt_of_le_of_lt h.2 d.top

def meet (d e : Strip) : Strip :=
  ⟨max d.a e.a, max_le d.past e.past, min d.z e.z, lt_min d.pos e.pos,
    lt_of_le_of_lt (min_le_left ..) d.top⟩

theorem meet_set (d e : Strip) (hp : 0 < P) :
    (d.meet e).T P = d.T P ∩ e.T P := by
  have em : Monotone (fun i : ℤ => (i : ℝ) * P) := fun _ _ => edge_mono hp
  unfold T
  rw [Icc_inter_Icc, ← em.map_max]
  rfl

theorem cover (hp : 0 < P) {t : ℝ} (ht : t ∈ arena) :
    ∃ d : Strip, d.T P ∈ 𝓝 t := by
  obtain ⟨z, hz, hz2⟩ := exists_between (max_lt (show (0 : ℝ) < 2 by norm_num) ht)
  obtain ⟨k, hk, hkt⟩ := exists_slab hp (show min (t - 1) 0 ≤ 0 from min_le_right ..)
  refine ⟨⟨k, hk.le, z, (lt_of_le_of_lt (le_max_left ..) hz), hz2⟩,
    Icc_mem_nhds ?_ (lt_of_le_of_lt (le_max_right ..) hz)⟩
  exact lt_of_le_of_lt (hkt.1.trans (min_le_left ..)) (sub_one_lt _)

end Strip

section

/-- Solution on a finite strip, starting with the seam state there. -/
def Piece (l : Machine I) (c : Shop) (P s : ℝ) (x : ℤ → Node I)
    (d : Strip) (u : Ground (I → ℝ)) : Prop :=
  l.Sol c s (d.T P) 0 u ∧ u.pair (d.a * P) = x d.a

variable {x : ℤ → Node I} {u v : Ground (I → ℝ)} {d e : Strip}

variable [RunAPI]

theorem Grid.step_pair (g : Grid l c P s) (hk : k < 0)
    (h : l.Sol c s (slab P k) 0 u) :
    u.pair ((k + 1 : ℤ) * P) = step l c P k (u.pair (k * P)) := by
  have hv := (h.of_le g.level.le).advance
    (g.can.ready.mono (slab_past g.period hk))
    (g.aligned.int_mul k) step_maps (Delay.window_Icc Machine.aligned_zero)
  rw [(g.periodic.int_mul k).advance] at hv
  have he := (g.step_can hk).ready.eq_cycle g.period Machine.aligned_zero hv rfl
  rw [pair_advance, pair_advance, zero_add, add_comm P] at he
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
  exact he

theorem Piece.pair (h : Piece l c P s x d u)
    (g : Grid l c P s) (hx : Orbit l c P (Iic 0) x)
    (hk : d.a ≤ k) (hk' : k ≤ 0) : u.pair (k * P) = x k := by
  induction k, hk using Int.leInduction with
  | base => exact h.2
  | succ k hk ih =>
      have sub : slab P k ⊆ d.T P := Icc_subset_Icc
        (edge_mono g.period hk) ((edge_nonpos g.period hk').trans d.pos.le)
      have hk0 : k ≤ 0 := by omega
      rw [g.step_pair hk' (h.1.mono sub), ih hk0, hx k hk0 hk']

theorem Piece.compat (hu : Piece l c P s x d u) (hv : Piece l c P s x e v)
    (g : Grid l c P s) (hc : l.Can c s arena) (hx : Orbit l c P (Iic 0) x) :
    EqOn u v (d.T P ∩ e.T P) := by
  let f := d.meet e
  have hT : f.T P = d.T P ∩ e.T P := d.meet_set e g.period
  rw [← hT]
  have hi := (hu.pair g hx (le_max_left ..) f.past).trans
    (hv.pair g hx (le_max_right ..) f.past).symm
  exact ((hc.ready.mono f.sub).runs (f.span g.period) (g.aligned.int_mul _)).unique
    ((hu.1.of_le g.level.le).mono (hT.subset.trans inter_subset_left))
    ((hv.1.of_le g.level.le).mono (hT.subset.trans inter_subset_right)) hi

theorem Piece.congr (hu : Piece l c P s x d u)
    (g : Grid l c P s) (hc : l.Can c s arena)
    (hv : v.Class 2 (d.T P)) (he : EqOn u v (d.T P)) :
    Piece l c P s x d v := by
  have hs := Span.Icc (d.span g.period)
  have h1 : v.Class 1 (d.T P) := hv.of_le (by decide)
  have hp {t} (ht : t ∈ d.T P) := hu.1.class_one.pair_congr h1 hs he ht
  refine ⟨⟨hu.1.wave.imp (fun _ h => Wave_congr h hs h1 he), ?_, hv, ?_⟩,
    (hp (d.left g.period)).symm.trans hu.2⟩
  · intro t ht
    change c.Fits t (v.pair t).1 ∧ c.Fits t (v.pair t).2
    rw [← hp ht]
    exact hu.1.fits t ht
  · intro t ht
    have hw := (hc.ready.mono d.sub).op_congr
      (Delay.window_Icc (g.aligned.int_mul d.a)) hu.1.smooth hv
      (hu.1.smooth.j2_congr hv hs he)
    rw [← hw ht]
    exact hu.1.eqn _ ht

/-- Realize a solution locally, by compatibility of strip solutions. -/
theorem Grid.pieces (g : Grid l c P s) (hc : l.Can c s arena)
    (hx : Orbit l c P (Iic 0) x) (hm : ∀ i ≤ 0, (c.state s 0).mem (x i)) :
    ∃ u, ∀ d, Piece l c P s x d u := by
  have each (d : Strip) : ∃ u, Piece l c P s x d u := by
    have hd : (c.state s (d.a * P)).mem (x d.a) := by rw [g.state]; exact hm _ d.past
    exact ⟨_, (hc.mono d.sub).solve (d.span g.period) (g.aligned.int_mul _)
      g.level.le hd Shop.force_valid.zero_mem⟩
  choose v hv using each
  have ext (t : ℝ) : ∃ f, ∀ d, t ∈ d.T P → v d t = f := by
    by_cases ht : t ∈ arena
    · obtain ⟨e, he⟩ := Strip.cover g.period ht
      exact ⟨v e t, fun d hd =>
        (hv d).compat (hv e) g hc hx ⟨hd, mem_of_mem_nhds he⟩⟩
    · exact ⟨0, fun d hd => (ht (d.sub hd)).elim⟩
  choose u hu using ext
  refine ⟨u, fun d => (hv d).congr g hc ?_ (fun _ ht => hu _ _ ht)⟩
  intro t ht y
  obtain ⟨e, he⟩ := Strip.cover g.period (d.sub ht)
  apply ((hv e).1.smooth _ (mem_of_mem_nhds he) y).congr_of_eventuallyEq
  have hty : Filter.Tendsto (fun z => z 0) (𝓝 (tx t y)) (𝓝 t) := by
    simpa only [tx_zero] using (continuous_apply 0).tendsto (tx t y)
  filter_upwards [hty he] with z hz
  exact congrFun (hu _ _ hz).symm _

end

/-- A price bound on short intervals. -/
structure Fare (l : Machine I) (c : Shop) (P s M : ℝ) : Prop where
  pos : 0 < M
  estimate {a t : ℝ} : a < t → t < 2 → l.Aligned a → t - a ≤ max P 2 →
    l.Estimate c s a t M

variable {M : ℝ}

/-- Price the global solution from strip solutions with cost controlled on seams. -/
theorem Grid.bill (g : Grid l c P s) (hf : Fare l c P s M) (hw : Weight w)
    {x : ℤ → Node I} {u : Ground (I → ℝ)}
    (hx : cost c s w (Iic 0) x A)
    (hu : ∀ d, Piece l c P s x d u) :
    l.Sol c s arena 0 u ∧ u.pair 0 = x 0 ∧ weighted P w (Wave s) u (M * A) := by
  have short (i : ℤ) (hi : i ≤ 0) (t : ℝ) (ht : i * P < t) (ht' : t < 2)
      (hlen : t - i * P ≤ max P 2) :
      Wave s (Icc (i * P) t) u (M * A * w i) := by
    let d : Strip := ⟨i, hi, max 1 t, by positivity, max_lt (by norm_num) ht'⟩
    have hu0 : u.pair (i * P) = x i := (hu d).2
    have sub : Icc (i * P) t ⊆ d.T P := Icc_subset_Icc_right (le_max_right ..)
    rw [mul_assoc]
    exact (hf.estimate ht ht' (g.aligned.int_mul i) hlen).hom
      (((hu d).1.of_le g.level.le).mono sub)
      (by rw [hu0]; exact (hx.2 i hi).2)
  have hb (i : ℤ) (hi : i < 0) : Wave s (slab P i) u (M * A * w i) := by
    refine short i hi.le _ (slab_lt g.period i) (past_arena (edge_nonpos g.period hi)) ?_
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left]
    exact le_max_left ..
  have cover {t} (ht : t ∈ arena) : ∃ d : Strip, t ∈ d.T P :=
    (Strip.cover g.period ht).imp fun _ h => mem_of_mem_nhds h
  have h2 : u.Class 2 arena := fun _ ht =>
    let ⟨d, hd⟩ := cover ht
    (hu d).1.smooth _ hd
  have hA := mul_nonneg hf.pos.le hx.1
  have wave : Wave s arena u (M * A) := by
    refine ⟨hA, h2.of_le (by decide), fun t ht => ?_⟩
    rcases le_or_gt t 0 with h | h
    · obtain ⟨i, hi, hit⟩ := exists_slab g.period h
      exact Phase.gauge_valid.mono ((hb i hi).pair t hit)
        (mul_le_of_le_one_right hA (hw.le_one hi.le))
    · have est := short 0 le_rfl t
      rw [Int.cast_zero, zero_mul, sub_zero, hw.zero, mul_one] at est
      exact (est h ht ((show t < 2 from ht).le.trans (le_max_right ..))).pair t ⟨h.le, le_rfl⟩
  refine ⟨⟨⟨_, wave⟩, ?_, h2, ?_⟩, ?_, wave, hb⟩
  · intro t ht
    obtain ⟨d, hd⟩ := cover ht
    exact (hu d).1.fits t hd
  · intro t ht
    obtain ⟨d, hd⟩ := cover ht
    exact (hu d).1.eqn t hd
  · simpa only [Int.cast_zero, zero_mul] using (hu ⟨0, le_rfl, 1, zero_lt_one, by norm_num⟩).2

theorem Seam.ancient [RunAPI]
    (h : Seam l c P s w L C) (hp : 0 < C)
    (g : Grid l c P s) (hc : l.Can c s arena) (hf : Fare l c P s M) (hw : Weight w) :
    Ancient l c P s w L (M * C) where
  pos := mul_pos hf.pos hp
  solve y := by
    obtain ⟨x, ho, he, hb⟩ := h.solve y
    obtain ⟨u, hu⟩ := g.pieces hc ho (fun i hi => ⟨_, hb.2 i hi⟩)
    obtain ⟨hs, hx, hcost⟩ := g.bill hf hw hb hu
    exact ⟨u, hs, by rw [hx, he], _, hcost⟩
  estimate {u} hu hm := by
    let x (i : ℤ) := u.pair (i * P)
    have ho : Orbit l c P (Iic 0) x := fun i _ hi =>
      g.step_pair hi (hu.mono ((slab_past g.period hi).trans past_arena))
    have hx : (cost c s w (Iic 0)).mem x := by
      obtain ⟨B, ha, hb⟩ := hm
      refine ⟨B, Wave_valid.nonneg ha, fun i (hi : i ≤ 0) => ?_⟩
      have ht := past_arena (edge_nonpos g.period hi)
      rw [← g.state s i]
      refine ⟨hu.fits _ ht, ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · rw [hw.zero, mul_one]
        exact ha.pair _ ht
      · exact (hb i hi).pair _ ⟨le_rfl, (slab_lt g.period i).le⟩
    have hb := h.estimate x trivial ho hx
    obtain ⟨_, he, hb'⟩ := g.bill hf hw hb (u := u) (fun d => ⟨hu.mono d.sub, rfl⟩)
    rw [he, mul_assoc]
    exact hb'

variable {m : Hy (Machine I)} {v : Hy (ℤ → ℝ)}
section
variable [DecidableEq I]

theorem Walk.bare (h : Walk c P r s m v L) : Ev m.Bare := by
  obtain ⟨l, b, hc, _⟩ := h.head
  obtain ⟨R, hR, hu⟩ := hc.near
  exact (hu (-1) ((hR 1).mono fun h => ⟨by simpa using h, by decide⟩)).change.bare

theorem Walk.ancient [RunAPI] (h : Walk c P r s m v L)
    (hm : Ev (m.NoDelay ∧ m.damp = 0))
    (hr : ∃ K : ℝ, Ev (m.Regular c r arena K))
    (hs : ∃ C : ℝ, 0 < C ∧ Ev (Seam m c P s v L C)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Ancient m c P s v L C) := by
  obtain ⟨C, hC, hs⟩ := hs
  obtain ⟨K, hr⟩ := hr
  obtain ⟨M, hM⟩ := RunAPI.price I c.st .actual 0 r s K (max P 2)
    (le_trans (by norm_num) h.level) zero_lt_one
  refine ⟨max M 1 * C, by positivity, ?_⟩
  filter_upwards [hs, hr, hm, h.weight, h.grid, h.bare] with _ hs hr hm hw g hb
  apply hs.ancient hC g (hr.ready.can (.inl h.high)) _ hw
  refine ⟨by positivity, ?_⟩
  intro a t hat ht ha hn
  exact (hM (hr.mono (fun _ hu => lt_of_le_of_lt hu.2 ht)) hat ha (.inl h.high) hn
    (fun h => (h hm.1).elim) rfl hb.1 hm.2).mono hat.le (le_max_left ..)
end

/-! ## Towards the estimate: normalization -/

/-- Failure witness after normalization. -/
theorem failure (hC : 0 ≤ C) (hw : Weight w) (hD : D ⊆ Iic 0)
    (hsm : ∀ x, adm x → ∀ b : ℝ, adm (b • x))
    (h : ¬ Estimate l c P s w L D adm C) :
    ∃ x, adm x ∧ Orbit l c P D x ∧ C * ‖L (x 0)‖ < 1 ∧
      cost c s w D x 1 ∧ ¬ cost c s w D x (1 / 2) := by
  have g := hw.cost_valid (I := I) (c := c) (s := s) hD
  unfold Estimate at h
  push Not at h
  obtain ⟨x, ha, ho, hm, hb⟩ := h
  let B := (cost c s w D).norm x
  have hlt : C * ‖L (x 0)‖ < B :=
    lt_of_not_ge fun hle => hb (g.ball_iff.mpr ⟨hm, hle⟩)
  have hp : 0 < B := (mul_nonneg hC (norm_nonneg _)).trans_lt hlt
  refine ⟨_, hsm x ha B⁻¹, fun i hi hi' => ?_, ?_, ?_, fun hb => ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, map_smul, ho i hi hi']
  · rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_left_comm, inv_mul_lt_iff₀ hp, mul_one]
    exact hlt
  · have h := g.smul B⁻¹ (g.ball_iff.mpr ⟨hm, le_refl B⟩)
    rwa [abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'] at h
  · have h := g.smul B hb
    rw [smul_inv_smul₀ hp.ne', abs_of_pos hp] at h
    have : B ≤ B * (1 / 2) := (g.ball_iff.mp h).2
    linarith only [this, hp]

/-- An approximate normalized orbit. -/
structure Under (m : Hy (Machine I)) (c : Shop) (P s : ℝ) (v : Hy (ℤ → ℝ))
    (L : Reading I n) (T : Hy (Set ℤ)) (x : Hy (ℤ → Node I)) : Prop where
  domain : Ev (T ⊆ Iic 0)
  bill : Ev (cost c s v T x 1)
  read : L (x 0) ≺₀g[Gauge.ofNorm] 1
  error (k : Hy ℤ) (hk : Ev (k ∈ T)) (hk' : Ev (k < 0)) :
    x (k + 1) - step m c P k (x k) ≺₀g[c.state s 0] v (k + 1)

variable {T : Hy (Set ℤ)} {x : Hy (ℤ → Node I)}

theorem estimate_via {p : Hy ((ℤ → Node I) → Prop)}
    (hw : Ev (Weight v)) (hT : Ev (T ⊆ Iic 0))
    (hsm : Ev (∀ x, p x → ∀ b : ℝ, p (b • x)))
    (h : ∀ x : Hy (ℤ → Node I), Under m c P s v L T x → Ev (p x) →
      Ev (cost c s v T x (1 / 2))) :
    ∃ C : ℝ, Ev (Estimate m c P s v L T p C) := by
  by_contra hd
  obtain ⟨N, hN, hn⟩ := overspill
    (fun N => ¬ Estimate m c P s v L T p N)
    (fun N => ev_not.mpr fun h => hd ⟨N, h⟩)
  obtain ⟨x, hx⟩ := ev_exists.mp ((hw.and (hT.and (hsm.and hn))).mono
    fun ⟨a, b, c, d⟩ => failure (Nat.cast_nonneg _) a b c d)
  apply (ev_not.mp (hx.mono fun hx => hx.2.2.2.2))
  apply h x _ (hx.mono fun hx => hx.1)
  refine ⟨hT, hx.mono fun hx => hx.2.2.2.1, ?_, fun k hk hk' => ?_⟩
  · apply Gauge.ofNorm_valid.evValid.little_one.mpr
    intro e he
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / e)
    filter_upwards [hx, hN (Filter.eventually_ge_atTop B)] with _ hx hn
    have hne : 1 < N * e := (div_lt_iff₀ he).mp (hB.trans_le (Nat.cast_le.mpr hn))
    exact (lt_of_mul_lt_mul_left (hx.2.2.1.trans hne) (Nat.cast_nonneg _)).le
  · apply Shop.state_valid.evValid.zero.congr
    filter_upwards [hx, hk, hk'] with _ hx hk hk'
    rw [hx.2.1 k hk hk', sub_self]

/-! ## Local weight control -/

variable {i a : Hy ℤ}

theorem Rate.ratio (hr : Rate P v i β) (hw : Ev (Weight v))
    (hi : Ev (i ≤ 0)) (j : ℤ) (hj : Ev (i + j ≤ 0)) :
    Near (𝓝 (Green.weight (β * P) j)) (v (i + j) / v i) := by
  have step (k : ℤ) :
      Green.weight (β * P) (k + 1) =
        Green.weight (β * P) k * Real.exp (β * P) := by
    rw [Green.w_add]; simp [Green.weight]
  induction j using Int.inductionOn' (b := 0) with
  | zero =>
    rw [Green.w_zero]
    apply (Near.const _).congr
    filter_upwards [hi, hw] with _ hi hw
    rw [add_zero, div_self (hw.pos _ hi).ne']
  | succ k _ ih =>
    have hk : Ev (i + k < 0) := hj.mono fun h => by omega
    rw [step]
    apply ((ih (hk.mono fun h => h.le)).mul (hr k hk)).congr
    filter_upwards [hk, hw] with _ hk hw
    rw [mul_comm, div_mul_div_cancel₀ (hw.pos _ hk.le).ne', add_assoc]
  | pred k hk ih =>
    have h : Ev (i + k ≤ 0) := hi.mono fun hi => add_nonpos hi hk
    have hk' : Ev (i + (k - 1) < 0) := h.mono fun h => by omega
    rw [(eq_div_iff (Real.exp_pos _).ne').mpr (step (k - 1)).symm, sub_add_cancel]
    apply ((ih h).div (hr _ hk') (Real.exp_pos _).ne').congr
    filter_upwards [h, hw] with _ h hw
    rw [add_assoc, sub_add_cancel, div_div_eq_mul_div, div_mul_eq_mul_div,
        div_right_comm, mul_comm, mul_div_cancel_right₀ _ (hw.pos _ h).ne']

theorem scaled_tiny {d e : Hy ℝ} {a : ℝ} {u : Hy (Node I)}
    (hn : Near (𝓝 a) (e / d)) (ha : 0 < a) (hd : Ev (0 < d)) :
    (d⁻¹ • u ≺₀g[c.state s 0] 1) ↔ (u ≺₀g[c.state s 0] e) := by
  constructor
  · intro h
    have hde : d * 1 ≲ e := by
      refine ⟨(a / 2)⁻¹, by positivity, ?_⟩
      filter_upwards [hn (lt_mem_nhds (half_lt_self ha)), hd] with _ he hd
      rw [mul_one, abs_of_pos hd, le_inv_mul_iff₀ (by positivity)]
      exact ((lt_div_iff₀ hd).mp he).le.trans (le_abs_self _)
    refine ((Shop.state_valid.evValid.smul (.refl d) h).trans_base hde).congr ?_
    filter_upwards [hd] with _ hd using smul_inv_smul₀ hd.ne' u
  · intro h
    apply (Shop.state_valid.evValid.smul (.refl d⁻¹) h).trans_base
    obtain ⟨C, hC, hb⟩ := hn.bounded
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb] with _ hb
    rw [mul_comm, ← div_eq_mul_inv, abs_one, mul_one]
    exact hb.le

/-! ## Extracting a frozen shadow -/

section
variable [DecidableEq I]

/-- The shadow in a frozen model, in the frame magnified at center i. -/
theorem Under.shadow [PastAPI] (hx : Under m c P s v L T x)
    (h : Walk c P r s m v L) (hc : Center c P r s m v i l β)
    (hi : Ev (i ≤ 0)) (Z : Set ℤ) (hz : ∀ j ∈ Z, Ev (i + j ∈ T)) :
    ∃ y : ℤ → Node I, (Green.window (c.state s 0) (β * P) Z).mem y ∧
      (∀ j ∈ Z, j + 1 ∈ Z → y (j + 1) = l.monoMap c P (y j)) ∧
      (∀ j ∈ Z, (v i)⁻¹ • x (i + j) - y j ≺₀g[c.state (s - 1) 0] 1) ∧
      (Iic 0 ⊆ Z → (∀ j ≤ 0, y j = 0) →
        ∀ j ≤ 0, x (i + j) ≺₀g[c.state s 0] v (i + j)) := by
  have hp : Ev (0 < v i) := (hi.and h.weight).mono fun ⟨hi, hw⟩ => hw.pos _ hi
  have hj (j) (hj : j ∈ Z) : Ev (i + j ≤ 0) :=
    ((hz j hj).and hx.domain).mono fun ⟨hj, hp⟩ => hp hj
  have ratio (j) (hj' : j ∈ Z) :=
    hc.rate.ratio h.weight hi j (hj j hj')
  obtain ⟨R, hR, hu⟩ := hc.near
  let X : Hy (ℤ → Node I) := fun j => (v i)⁻¹ • x (i + j)
  let F : Hy (ℤ → Machine I) := fun j => m.advance ((i + j : ℤ) * P)
  let W : Hy (Set ℤ) := {j | |j| ≤ R ∧ i + j < 0}
  have hF (j : Hy ℤ) (hj : Ev (j ∈ W)) : l.Upper c P r s (F j) (Icc 0 P) := by
    apply hu
    filter_upwards [hj] with _ hj
    rw [add_sub_cancel_left]
    exact hj
  have hmat : Ev (∀ j ∈ W, j + 1 ∈ W → He.Match P (F j).w (F (j + 1)).w) := by
    apply Ev.of_forall
    intro _ j _ _
    change (m.w (P + (i + j : ℤ) * P)).a = (m.w (0 + (i + (j + 1) : ℤ) * P)).a
    rw [← add_assoc]
    push_cast
    ring_nf
  have hb (j) (hj : j ∈ Z) :
      Ev (c.state s 0 (X j) (2 * Green.weight (β * P) j)) := by
    have lt : Green.weight (β * P) j < 2 * Green.weight (β * P) j :=
      lt_mul_of_one_lt_left (Green.w_pos ..) (by norm_num)
    filter_upwards [hx.bill, hz j hj, hp, ratio j hj (gt_mem_nhds lt)] with _ hx hj hp hr
    refine Shop.state_valid.mono (Shop.state_valid.smul _ (hx.2 _ hj)) ?_
    rw [one_mul, abs_of_pos (inv_pos.mpr hp), mul_comm, ← div_eq_mul_inv]
    exact le_of_lt hr
  have herr (j) (hj₁ : j ∈ Z) (hj₂ : j + 1 ∈ Z) :
      Ev (j ∈ W) ∧ X (j + 1) - (F j).monoMap c P (X j) ≺₀g[Phase.gauge s] 1 := by
    have hj0 : Ev (i + j < 0) := (hj _ hj₂).mono fun h => by omega
    refine ⟨(hR |j|).and hj0, ?_⟩
    unfold X
    simp only [map_smul, ← smul_sub, ← add_assoc]
    have hn := ratio _ hj₂
    simp only [← add_assoc] at hn
    exact ((scaled_tiny hn (Green.w_pos ..) hp).mpr (hx.error _ (hz j hj₁) hj0)).map
      (.of_forall fun _ h => h.2)
  obtain ⟨y, hy, hom, close, tiny⟩ :=
    PastAPI.shadow hc.frozen.post h.level h.high hc.frozen.cold hF hmat hb herr
  refine ⟨y, ⟨2, by norm_num, hy⟩, hom, close, fun hz hy j hj => ?_⟩
  exact (scaled_tiny (ratio j (hz hj)) (Green.w_pos ..) hp).mp (tiny hz hy j hj)

end

theorem Bounded.state (h : Bounded L) (hs : 20 ≤ s) :
    ((c.state s 0).op Gauge.ofNorm).mem L := by
  obtain ⟨C, hp, hb⟩ := h.op hs
  exact ⟨C, hp, fun _ _ hx => hb hx.2⟩

/-! ## Excluding past approximate kernels -/

section
variable [DecidableEq I] [PastAPI]

theorem Under.past_standard (hx : Under m c P s v L (Iic 0) x)
    (h : Walk c P r s m v L) (j : ℤ) (hj : j ≤ 0) :
    x j ≺₀g[c.state s 0] v j := by
  obtain ⟨l, β, hc, hinj⟩ := h.head
  obtain ⟨y, hy, step, close, tiny⟩ := hx.shadow h hc (.of_forall le_rfl)
    (Iic 0) (fun i hi => Ev.of_forall (by rw [zero_add]; exact hi))
  simp only [zero_add] at close tiny
  have low : x 0 - y 0 ≺₀g[c.state (s - 1) 0] 1 := by
    apply (close 0 self_mem_Iic).congr
    filter_upwards [h.weight] with _ hw
    rw [hw.zero, inv_one, one_smul]
  have hL : L (y 0) = 0 := by
    apply approx_unique Gauge.ofNorm_valid sep
      (approx_map Shop.state_valid Gauge.ofNorm_valid
        (h.bound.state (by linarith only [h.level])) low)
    simpa only [sub_zero] using hx.read
  -- Extend the past recurrence; at zero both past and stable.
  obtain ⟨z, e, hom⟩ := extend_past fun i hi => step i hi.le hi
  have hb : (Green.past (c.state s 0) (β * P)).mem z := by
    obtain ⟨B, hB, hb⟩ := hy
    exact ⟨B, hB, fun i hi => by rw [e i hi]; exact hb i hi⟩
  have hp : z 0 ∈ past l c P s β := (Green.mem_past Shop.state_valid).mpr ⟨z, hb, hom, rfl⟩
  have hz0 : z 0 = 0 := hinj hp (past l c P s β).zero_mem (by rw [e 0 le_rfl, hL, map_zero])
  have hf := (Green.full_stable Shop.state_valid hb hom).mpr
    (by rw [hz0]; exact Submodule.zero_mem _)
  have hz := (Green.gap_iff Shop.state_valid).mp hc.frozen.gap z hf hom
  exact tiny (Subset.refl _) (fun i hi => by rw [← e i hi, hz]; rfl) j hj

theorem Under.past (hx : Under m c P s v L (Iic 0) x)
    (h : Walk c P r s m v L) :
    Ev (cost c s v (Iic 0) x (1 / 2)) := by
  refine ev_and.mpr ⟨.of_forall (by norm_num), ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_⟩
  have tiny : x i ≺₀g[c.state s 0] v i := by
    rcases deep_or hi with hd | ⟨j, hj, e⟩
    · obtain ⟨l, β, hc, -⟩ := h.tail i hd
      have hz (j) (_ : j ∈ (univ : Set ℤ)) : Ev (i + j ∈ Iic 0) :=
        (hd (-j)).mono fun h => (add_le_add_left h j).trans (neg_add_cancel _).le
      obtain ⟨y, hy, step, -, tiny⟩ := hx.shadow h hc hi univ hz
      have he := (Green.gap_iff Shop.state_valid).mp hc.frozen.gap y hy
        (Green.homogeneous_iff.mpr fun j => step j trivial trivial)
      simpa only [add_zero] using tiny (subset_univ _) (by rw [he]; intros; rfl) 0 le_rfl
    · apply Shop.state_valid.evValid.little_iff.mpr
      intro d hd
      filter_upwards [e, Shop.state_valid.evValid.little_iff.mp (hx.past_standard h j hj) d hd]
        with _ e ht
      rwa [e]
  filter_upwards [Shop.state_valid.evValid.little_iff.mp tiny (1 / 2) (by norm_num), h.weight, hi]
    with _ ht hw hi
  rwa [abs_of_pos (hw.pos _ hi)] at ht

end

/-! ## The left-end shot -/

variable {K : Reading I n} {J : Shot I n}

theorem shot (hK : SurjOn K (past l c P s β) univ) :
    ∃ J : Shot I n, Function.LeftInverse K J ∧ ∀ y, J y ∈ past l c P s β := by
  let F := past l c P s β
  have surj : Function.Surjective (K.domRestrict F) := by
    intro y
    obtain ⟨x, hx, e⟩ := hK (mem_univ y)
    exact ⟨⟨x, hx⟩, e⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property _ LinearMap.id surj
  exact ⟨F.subtype.comp g, LinearMap.congr_fun hg, fun y => (g y).property⟩

theorem shot_bound (h : ∀ y, (c.state s 0).mem (J y)) :
    (Gauge.ofNorm.op (c.state s 0)).mem J := by
  let e := Pi.basisFun ℝ (Fin n)
  choose B hb using fun i => h (e i)
  have hp (i) := Shop.state_valid.nonneg (hb i)
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hp i), ?_⟩
  intro y A hy
  rw [← e.sum_repr y, map_sum, mul_comm, Finset.mul_sum]
  apply Shop.state_valid.sum
  intro i _
  rw [map_smul]
  apply Shop.state_valid.mono (Shop.state_valid.smul _ (hb i))
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm y i).trans hy) (hp i)

/-- Low approximation to a stable value, in the range of the shot,
forces smallness even at high order. -/
theorem shot_tiny [StateAPI] (hK : Bounded K)
    (he : Function.LeftInverse K J) (hJ : ∀ y, J y ∈ past l c P s β)
    (hs : 22 ≤ s)
    (hg : Green.Gap (c.state s 0) (l.monoMap c P) (β * P))
    {u : Hy (Node I)} (hu : Ev (u ∈ LinearMap.range J)) {y : Node I}
    (hy : y ∈ Green.Stable (c.state s 0) (l.monoMap c P) (β * P))
    (hc : u - y ≺₀g[c.state (s - 1) 0] 1) :
    u ≺₀g[c.state s 0] 1 := by
  have high : u - J (K y) ≺₀g[c.state s 0] 1 := by
    have low := approx_map Shop.state_valid Gauge.ofNorm_valid
      (hK.state (by linarith only [hs])) hc
    have hb := shot_bound (fun y => Green.past_mem Shop.state_valid (hJ y))
    apply (approx_map Gauge.ofNorm_valid Shop.state_valid hb low).congr
    filter_upwards [hu] with _ hu
    obtain ⟨z, hz⟩ := hu
    rw [← hz, he z]
  have ey : y = J (K y) :=
    approx_unique Shop.state_valid Shop.state_sep hc
      (high.map (.of_forall fun _ h => Shop.state_of_le h (sub_le_self _ zero_le_one)))
  have hp : y ∈ past l c P s β := by rw [ey]; exact hJ _
  have hz := Submodule.disjoint_def.mp hg y hp hy
  rw [← ey, hz] at high
  simpa only [sub_zero] using high

section
variable [DecidableEq I] [PastAPI]

theorem Under.start [StateAPI] (hx : Under m c P s v L (Icc a 0) x)
    (h : Walk c P r s m v L) (ha : Deep a) (hc : Center c P r s m v a l β)
    (hK : Bounded K) (he : Function.LeftInverse K J) (hJ : ∀ y, J y ∈ Snout.past l c P s β)
    (hu : Ev (fired a J x)) :
    x a ≺₀g[c.state s 0] v a := by
  have hz (j : ℤ) (hj : 0 ≤ j) : Ev (a + j ∈ Icc a 0) := by
    filter_upwards [ha (-j)] with _ haj using ⟨by omega, by omega⟩
  obtain ⟨y, ⟨B, -, hb⟩, step, close, -⟩ := hx.shadow h hc (ha 0) (Ici 0) hz
  have stable : y 0 ∈ Green.Stable (c.state s 0) (l.monoMap c P) (β * P) := by
    have steps (j : ℕ) : y j = (l.monoMap c P ^ j) (y 0) := by
      induction j with
      | zero => rw [Nat.cast_zero, pow_zero]; rfl
      | succ j ih => rw [Nat.cast_succ, step _ (Int.natCast_nonneg _)
          (add_nonneg (Int.natCast_nonneg _) zero_le_one), ih, pow_succ']; rfl
    exact (Green.mem_stable Shop.state_valid).mpr
      ⟨B, fun j => by rw [← steps]; exact hb _ (Int.natCast_nonneg _)⟩
  specialize close 0 self_mem_Ici
  simp only [add_zero] at close
  have hp : Ev (0 < v a) := ((ha 0).and h.weight).mono fun ⟨ha, hw⟩ => hw.pos _ ha
  have hn : Near (𝓝 1) (v a / v a) :=
    (Near.const _).congr (hp.mono fun hp => (div_self hp.ne').symm)
  apply (scaled_tiny hn zero_lt_one hp).mp
  refine shot_tiny hK he hJ h.level hc.frozen.gap ?_ stable close
  exact hu.mono fun hu => Submodule.smul_mem _ _ hu

/-- Extend by zero to the past, incurring only a small error. -/
theorem Under.shot (hx : Under m c P s v L (Icc a 0) x)
    (h : Walk c P r s m v L) (ha : Ev (a ≤ 0))
    (ht : x a ≺₀g[c.state s 0] v a) :
    Ev (cost c s v (Icc a 0) x (1 / 2)) := by
  let X : Hy (ℤ → Node I) := fun i => if a ≤ i then x i else 0
  suffices hx' : Under m c P s v L (Iic 0) X by
    filter_upwards [hx'.past h] with _ hx
    exact ⟨hx.1, fun i hi => by simpa only [X, ite_eq_left hi.1] using hx.2 i hi.2⟩
  refine ⟨.of_forall id, ?_, hx.read.congr (ha.mono fun ha => ?_), ?_⟩
  · filter_upwards [hx.bill, h.weight] with _ hx hw
    refine ⟨hx.1, fun i hi => ?_⟩
    unfold X
    split
    · exact hx.2 i ⟨by assumption, hi⟩
    · exact Shop.state_valid.mono Shop.state_valid.zero (by simpa using (hw.pos i hi).le)
  · rw [show X 0 = x 0 from ite_eq_left ha]
  · intro k hk hk'
    by_cases ha : Ev (a ≤ k)
    · apply (hx.error k (ha.and hk) hk').congr
      filter_upwards [ha] with _ ha
      simp only [X, ite_eq_left ha, ite_eq_left (ha.trans (le_add_of_nonneg_right zero_le_one))]
    · apply Shop.state_valid.evValid.little_iff.mpr
      intro d hd
      filter_upwards [ev_not.mpr ha, Shop.state_valid.evValid.little_iff.mp ht d hd]
        with _ ha ht
      rw [show X k = 0 from ite_eq_right ha, map_zero, sub_zero]
      unfold X
      split
      · rwa [show k + 1 = a by omega]
      · exact Shop.state_valid.mono Shop.state_valid.zero (by positivity)

/-! ## Both solves -/

theorem Walk.seams [RunAPI] [StateAPI] (h : Walk c P r s m v L) :
    ∃ C : ℝ, 0 < C ∧ Ev (Seam m c P s v L C) := by
  apply h.seam
  · exact estimate_via h.weight (.of_forall id) (.of_forall fun _ _ _ => trivial)
      (fun _ hx _ => hx.past h)
  · intro a ha
    obtain ⟨l, β, hc, K, hK, hs⟩ := h.tail a ha
    obtain ⟨J, he, hJ⟩ := shot hs
    refine ⟨J, fun y => Green.past_mem Shop.state_valid (hJ y), he.injective, ?_⟩
    refine estimate_via h.weight (.of_forall fun hi => hi.2) ?_ (fun x hx hu => ?_)
    · apply Ev.of_forall
      intro _ x hx b
      exact Submodule.smul_mem _ b hx
    · exact hx.shot h (ha 0) (hx.start h ha hc hK he hJ hu)

end

public theorem api [PastAPI] [RunAPI] [StateAPI] : API where
  solve h hm hr := h.ancient hm hr h.seams
  persist hs hr h hL hbij hm hu hb hb' := by
    obtain ⟨_, _, he⟩ := (walk_stationary hs hr h hL hbij hm hu hb hb').seams
    exact he.mono fun he => he.bijOn hm.periodic

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Snout.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout
