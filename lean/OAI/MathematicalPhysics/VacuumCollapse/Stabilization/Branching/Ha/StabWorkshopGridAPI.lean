module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Exponential stability on a grid of period slabs

Auxiliary theory to use after a decay estimate for seam-to-seam homogeneous
evolution has been obtained. No periodicity assumption.
See also `S2` for the stability engine itself.

* `Machine.Power`: bound for homogeneous evolution between grid
  points. Use with well-posedness.
* `Machine.Price`: uniform IVP estimate on individual period slabs.
* `Machine.Grid`: both, including qualitative well-posedness and the
  requirement that grid points are aligned for the delay channels, if any.
  The rate can have either sign.
* `GridAPI`: consequences including estimates with persistent source and
  the retarded solution on the full time line for a decaying grid.
* `Machine.Trail`: ancient trajectory.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Machine

/-- Exponential estimate between grid points. Rate per unit time. -/
def Power (l : Machine I) (c : Shop) (P s : ℝ) (T : Set ℝ) (α C : ℝ) : Prop :=
  ∀ ⦃i j : ℤ⦄, i < j → Icc (i * P) (j * P) ⊆ T → ∀ ⦃x : Phase (I → ℝ)⦄ ⦃A : ℝ⦄,
    (c.state 20 (i * P)).mem x → Phase.gauge s x A →
    Phase.gauge s (l.cycle c (i * P) (j * P) x) (C * Real.exp (α * (j * P - i * P)) * A)

/-- Estimate on every period slab in T. -/
def Price (l : Machine I) (c : Shop) (P s : ℝ) (T : Set ℝ) (C : ℝ) : Prop :=
  ∀ i : ℤ, Icc (i * P) ((i + 1) * P) ⊆ T →
    l.Estimate c.erase s (i * P) ((i + 1) * P) C

/-- Grid of priced period slabs with a rate estimate for their compositions. -/
structure Grid (l : Machine I) (c : Shop) (P s : ℝ) (T : Set ℝ) (α C : ℝ) : Prop where
  period : 0 < P
  aligned : l.Aligned P
  level : 1 ≤ s
  can : l.Can c s T
  price : l.Price c P s T C
  power : l.Power c P s T α C

/-- A past solution with rate. -/
structure Trail (l : Machine I) (c : Shop) (s α : ℝ) (u : Ground (I → ℝ)) : Prop where
  smooth : u.Class 2 (Iic 0)
  fits : c.FitsOn (Iic 0) u
  eqn : l.Eqn c (Iic 0) 0 u
  bound : ∃ B, ∀ t ≤ 0, Phase.gauge s (u.pair t) (B * Real.exp (α * t))

def NoTrail (l : Machine I) (c : Shop) (s α : ℝ) : Prop :=
  ∀ ⦃u⦄, l.Trail c s α u → EqOn u 0 (Iic 0)

/-- Cost factor for weighted estimates from the grid bounds. -/
def toll (P α C : ℝ) : ℝ :=
  4 * max C 1 ^ 3 * Real.exp (2 * |α| * P)

end Machine

open Machine in
class GridAPI : Prop where
  /-- Prefix prices also hold (not specific to grids). -/
  estimate_left {I : Type} [Fintype I] {l : Machine I} {c : Shop} {s r a z z' C : ℝ} :
    l.Estimate c.erase s a z C → l.Ready c r (Icc a z) → l.Aligned a → a < z' → z' ≤ z →
    l.Estimate c.erase s a z' C

  /-- Duhamel type bound from a grid. -/
  weigh {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s : ℝ} {T : Set ℝ}
      {α C : ℝ} (h : l.Grid c P s T α C) {i j : ℤ} {z : ℝ}
      {f u : Ground (I → ℝ)} {A : ℝ} {d : ℝ → ℝ}
      (hT : Icc (i * P) (j * P) ⊆ T) (hz : i * P ≤ z) (hj : z ≤ j * P)
      (hu : l.Sol c 20 (Icc (i * P) z) f u) (hx : Phase.gauge s (u.pair (i * P)) A)
      (hf : (c.erase.force (max s 20) (Icc (i * P) z)).mem f)
      (hd : ContinuousOn d (Icc (i * P) z))
      (hb : ∀ t ∈ Icc (i * P) z, TorBall (sob (s - 1)) (f t) (d t)) :
    Phase.gauge s (u.pair z) (toll P α C *
      (Real.exp (α * (z - i * P)) * A + ∫ t in i * P..z, Real.exp (α * (z - t)) * d t))

  /-- Constant/exponential forcing majorant version. -/
  weigh_exp {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s : ℝ} {T : Set ℝ}
      {α C : ℝ} (h : l.Grid c P s T α C) {i j : ℤ} {z : ℝ}
      {f u : Ground (I → ℝ)} {A B β : ℝ}
      (hT : Icc (i * P) (j * P) ⊆ T) (hz : i * P ≤ z) (hj : z ≤ j * P)
      (hu : l.Sol c 20 (Icc (i * P) z) f u) (hx : Phase.gauge s (u.pair (i * P)) A)
      (hf : (c.erase.force (max s 20) (Icc (i * P) z)).mem f)
      (hβ : α < β)
      (hb : ∀ t ∈ Icc (i * P) z, TorBall (sob (s - 1)) (f t) (B * Real.exp (β * t))) :
    Phase.gauge s (u.pair z) (toll P α C *
      (Real.exp (α * (z - i * P)) * A + B * Real.exp (β * z) / (β - α)))

  noTrail {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s s' α C β : ℝ}
      (h : l.Grid c P s (Iic 0) α C) (hβ : α < β) (hs : 20 ≤ s') (hs' : s ≤ s') :
    l.NoTrail c s' β

  /-- Decay on bounded ancient solutions under an exponential force bound. -/
  weigh_past {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s : ℝ}
      {α C : ℝ} {j : ℤ} (h : l.Grid c P s (Iic (j * P)) α C) (hα : α < 0)
      {f u : Ground (I → ℝ)} {z B β : ℝ} (hz : z ≤ j * P)
      (hu : l.Sol c (max s 20) (Iic z) f u)
      (hf : (c.erase.force (max s 20) (Iic z)).mem f)
      (hβ : α < β)
      (hb : ∀ t ≤ z, TorBall (sob (s - 1)) (f t) (B * Real.exp (β * t))) :
    Phase.gauge s (u.pair z) (toll P α C * (B * Real.exp (β * z) / (β - α)))

  zero_past {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s : ℝ}
      {α C : ℝ} {j : ℤ} (h : l.Grid c P s (Iic (j * P)) α C) (hα : α < 0)
      {u : Ground (I → ℝ)} {z : ℝ} (hz : z ≤ j * P)
      (hu : l.Sol c (max s 20) (Iic z) 0 u) :
    EqOn u 0 (Iic z)

  exists_sol {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s : ℝ}
      {α C : ℝ} (h : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
      {f : Ground (I → ℝ)} (hf : (c.force s univ).mem f) :
    ∃ u, l.Sol c s univ f u

namespace Machine

variable {l : Machine I} {c : Shop} {P s : ℝ} {T T' : Set ℝ} {α β C C' : ℝ}

theorem Power.restrict (h : l.Power c P s T α C) (hT : T' ⊆ T) : l.Power c P s T' α C :=
  fun _ _ hij hi => h hij (hi.trans hT)

theorem Price.restrict (h : l.Price c P s T C) (hT : T' ⊆ T) : l.Price c P s T' C :=
  fun i hi => h i (hi.trans hT)

theorem Grid.restrict (h : l.Grid c P s T α C) (hT : T' ⊆ T) : l.Grid c P s T' α C :=
  ⟨h.period, h.aligned, h.level, h.can.mono hT, h.price.restrict hT, h.power.restrict hT⟩

theorem Power.mono (h : l.Power c P s T α C) (hC : C ≤ C') : l.Power c P s T α C' := by
  intro i j hij hi x A hm hx
  exact Phase.gauge_valid.mono (h hij hi hm hx) (by have := Phase.gauge_valid.nonneg hx; gcongr)

theorem Power.rate (h : l.Power c P s T α C) (hp : 0 < P) (hα : α ≤ β) :
    l.Power c P s T β C := by
  intro i j hij hi x A hm hx
  have he := h hij hi Shop.state_valid.zero_mem
    (Phase.gauge_valid.mono Phase.gauge_valid.zero zero_le_one)
  have hc := Phase.gauge_valid.nonneg he
  rw [mul_one, mul_nonneg_iff_of_pos_right (Real.exp_pos _)] at hc
  refine Phase.gauge_valid.mono (h hij hi hm hx) ?_
  have hij' : 0 ≤ j * P - i * P := sub_nonneg.mpr (by gcongr)
  have := Phase.gauge_valid.nonneg hx; gcongr

theorem Price.mono (h : l.Price c P s T C) (hp : 0 < P) (hC : C ≤ C') : l.Price c P s T C' :=
  fun i hi => (h i hi).mono (by rw [add_mul, one_mul]; linarith) hC

theorem Grid.mono (h : l.Grid c P s T α C) (hC : C ≤ C') : l.Grid c P s T α C' :=
  ⟨h.period, h.aligned, h.level, h.can, h.price.mono h.period hC, h.power.mono hC⟩

theorem Grid.rate (h : l.Grid c P s T α C) (hα : α ≤ β) : l.Grid c P s T β C :=
  ⟨h.period, h.aligned, h.level, h.can, h.price, h.power.rate h.period hα⟩

variable {u v f g : Ground (I → ℝ)} {s' : ℝ}

theorem Trail.of_le (h : l.Trail c s α u) (hs : s' ≤ s) : l.Trail c s' α u :=
  ⟨h.smooth, h.fits, h.eqn, h.bound.imp fun _ h t ht => Phase.gauge_of_le (h t ht) hs⟩

theorem Trail.rate (h : l.Trail c s α u) (hβ : β ≤ α) : l.Trail c s β u := by
  obtain ⟨B, hb⟩ := h.bound
  have hB : 0 ≤ B := by simpa using Phase.gauge_valid.nonneg (hb 0 le_rfl)
  refine ⟨h.smooth, h.fits, h.eqn, B, fun t ht => Phase.gauge_valid.mono (hb t ht) ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hβ ht)) hB

theorem NoTrail.rate (h : l.NoTrail c s α) (hα : α ≤ β) : l.NoTrail c s β :=
  fun _ hu => h (hu.rate hα)

theorem NoTrail.of_le (h : l.NoTrail c s α) (hs : s ≤ s') : l.NoTrail c s' α :=
  fun _ hu => h (hu.of_le hs)

theorem trail_zero_iff :
    l.Trail c s 0 u ↔ l.Sol c s (Iic 0) 0 u := by
  constructor
  · intro h
    obtain ⟨B, hb⟩ := h.bound
    simp only [zero_mul, Real.exp_zero, mul_one] at hb
    exact ⟨⟨B, Phase.gauge_valid.nonneg (hb 0 le_rfl), h.smooth.of_le (by decide), hb⟩,
      h.fits, h.smooth, h.eqn⟩
  · intro h
    obtain ⟨B, hb⟩ := h.wave
    exact ⟨h.smooth, h.fits, h.eqn, B, fun t ht => by simpa using hb.pair t ht⟩

theorem noTrail_zero_iff :
    l.NoTrail c s 0 ↔ ∀ u, l.Sol c s (Iic 0) 0 u → EqOn u 0 (Iic 0) := by
  simp only [NoTrail, trail_zero_iff]

variable [GridAPI]

theorem Grid.noTrail (h : l.Grid c P s T α C)
    (hβ : α < β) (hs : 20 ≤ s') (hs' : s ≤ s') (hT : Iic 0 ⊆ T) :
    l.NoTrail c s' β :=
  GridAPI.noTrail (h.restrict hT) hβ hs hs'

theorem Grid.exists_sol (h : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
    (hf : (c.force s univ).mem f) : ∃ u, l.Sol c s univ f u :=
  GridAPI.exists_sol h hα hs hf

theorem Grid.zero_past (h : l.Grid c P s univ α C) (hα : α < 0) {z : ℝ}
    (hu : l.Sol c (max s 20) (Iic z) 0 u) :
    EqOn u 0 (Iic z) :=
  GridAPI.zero_past (h.restrict (subset_univ _)) hα
    ((div_le_iff₀ h.period).mp (Int.le_ceil _)) hu

theorem Grid.unique_past (h : l.Grid c P s univ α C) (hα : α < 0) {z : ℝ}
    (hu : l.Sol c (max s 20) (Iic z) f u) (hv : l.Sol c (max s 20) (Iic z) f v) :
    EqOn u v (Iic z) := by
  have huv := hu.sub hv
  rw [sub_self] at huv
  intro t ht
  exact sub_eq_zero.mp (h.zero_past hα huv ht)

theorem Grid.unique (h : l.Grid c P s univ α C) (hα : α < 0)
    (hu : l.Sol c (max s 20) univ f u) (hv : l.Sol c (max s 20) univ f v) :
    u = v :=
  funext fun t => h.unique_past hα (hu.mono (subset_univ _)) (hv.mono (subset_univ _))
    (mem_Iic.mpr (le_refl t))

theorem Grid.weigh_global (h : l.Grid c P s univ α C) (hα : α < 0)
    (hu : l.Sol c (max s 20) univ f u)
    (hf : (c.erase.force (max s 20) univ).mem f)
    {B : ℝ} (hβ : α < β)
    (hb : ∀ t, TorBall (sob (s - 1)) (f t) (B * Real.exp (β * t))) (t : ℝ) :
    Phase.gauge s (u.pair t) (toll P α C * (B * Real.exp (β * t) / (β - α))) :=
  GridAPI.weigh_past (h.restrict (subset_univ _)) hα
    ((div_le_iff₀ h.period).mp (Int.le_ceil _))
    (hu.mono (subset_univ _)) (Shop.force_mem_mono hf (subset_univ _)) hβ (fun t _ => hb t)

theorem Grid.wave (h : l.Grid c P s univ α C) (hα : α < 0)
    (hu : l.Sol c (max s 20) univ f u)
    (hf : (c.erase.force (max s 20) univ).mem f)
    {B : ℝ} (hb : WS (s - 1) 0 univ f B) :
    Wave s univ u (toll P α C / (-α) * B) := by
  have hp (t : ℝ) : Phase.gauge s (u.pair t) (toll P α C / (-α) * B) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    simpa using h.weigh_global hα hu hf (B := B) hα
      (fun t => by simpa using (WS_zero_iff.mp hb).2 t trivial) t
  exact ⟨Phase.gauge_valid.nonneg (hp 0), hu.class_one, fun t _ => hp t⟩

theorem Grid.solve (h : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
    {B : ℝ} (hf : c.force s univ f B) :
    ∃ u, l.Sol c s univ f u ∧ Wave s univ u (toll P α C / (-α) * B) := by
  obtain ⟨u, hu⟩ := h.exists_sol hα hs ⟨_, hf⟩
  refine ⟨u, hu, h.wave hα ?_ ?_ hf.ws⟩
  · rw [max_eq_left hs]
    exact hu
  · rw [max_eq_left hs]
    exact Shop.force_mem_erase ⟨_, hf⟩

omit [GridAPI] in
/-- Linear right inverse along full-time solutions at level s, used
when a decaying grid at the level makes this the unique (and retarded)
solver. -/
irreducible_def retard (l : Machine I) (c : Shop) (s : ℝ) :
    Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  chooseLin (l.Sol c s univ)

omit [GridAPI] in
theorem Sol.retard (hu : l.Sol c s univ f u) :
    l.Sol c s univ f (l.retard c s f) := by
  rw [retard_def]
  exact chooseLin_spec (R := l.Sol c s univ) Sol.zero
    (fun _ _ _ _ h h' => h.add h') (fun a _ _ h => h.smul a) f u hu

theorem Grid.retard (h : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
    (hf : (c.force s univ).mem f) : l.Sol c s univ f (l.retard c s f) := by
  obtain ⟨_, hu⟩ := h.exists_sol hα hs hf
  exact hu.retard

theorem Grid.retard_eq (h : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
    (hu : l.Sol c s univ f u) : l.retard c s f = u :=
  have he : max s 20 ≤ s := max_le le_rfl hs
  h.unique hα (hu.retard.of_le he) (hu.of_le he)

end Machine

namespace Machine

/-- A grid with standard bounds, strictly better than rate α. -/
def Brisk (l : Hy (Machine I)) (c : Hy Shop) (P s : ℝ) (T : Hy (Set ℝ)) (α : ℝ) :
    Prop :=
  ∃ β : ℝ, β < α ∧ ∃ C : ℝ, Ev (l.Grid c P s T β C)

variable {l : Hy (Machine I)} {c : Hy Shop} {P s s' α : ℝ}
  {f u : Hy (Ground (I → ℝ))} {b : Budget} {R : Hy ℝ → Hy ℝ → Prop}
  [GRel R b] {d : Hy ℝ} [GridAPI]

omit [GridAPI] in
theorem Brisk.rate {T : Hy (Set ℝ)} (h : Brisk l c P s T α)
    {β : ℝ} (hβ : α ≤ β) : Brisk l c P s T β :=
  h.imp fun _ h => ⟨lt_of_lt_of_le h.1 hβ, h.2⟩

theorem Brisk.noTrail (h : Brisk l c P s univ α) (hs : 20 ≤ s') (hs' : s ≤ s') :
    Ev (l.NoTrail c s' α) := by
  obtain ⟨_, hα, _, h⟩ := h
  filter_upwards [h] with _ h using h.noTrail hα hs hs' (subset_univ _)

theorem Brisk.retard (h : Brisk l c P s univ 0) (hs : 20 ≤ s)
    (hf : Ev ((c.force s univ).mem f)) : Ev (l.Sol c s univ f (l.retard c s f)) := by
  obtain ⟨_, hβ, _, h⟩ := h
  filter_upwards [h, hf] with _ h hf using h.retard hβ hs hf

include b
theorem Brisk.wave (h : Brisk l c P s univ 0)
    (hu : Ev (l.Sol c (max s 20) univ f u))
    (hf : Ev ((c.erase.force (max s 20) univ).mem f))
    (hb : GBound R (WS (s - 1) 0 univ) f d) : GBound R (Wave s univ) u d := by
  obtain ⟨β, hβ, C, h⟩ := h
  obtain ⟨B, hb, hd⟩ := hb
  refine ⟨toll P β C / (-β) * B, ?_, ?_⟩
  · filter_upwards [h, hu, hf, hb] with _ h hu hf hb using h.wave hβ hu hf hb
  · simpa only [one_mul] using GRel.mul_right (b.of_bound (.const (toll P β C / (-β)))) hd

theorem Brisk.retard_wave (h : Brisk l c P s univ 0) (hs : 20 ≤ s)
    (hf : GBound R (c.force s univ) f d) :
    GBound R (Wave s univ) (l.retard c s f) d := by
  apply h.wave (f := f)
  · rw [max_eq_left hs]
    exact h.retard hs hf.mem
  · rw [max_eq_left hs]
    filter_upwards [hf.mem] with _ h using Shop.force_mem_erase h
  · exact hf.map (.of_forall fun _ h => h.ws)

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
