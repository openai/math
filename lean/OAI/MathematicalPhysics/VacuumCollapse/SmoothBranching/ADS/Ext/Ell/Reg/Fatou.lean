module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fatou lemma in Hölder spaces

The standard part inherits the bounds of an internal function,
including on a half-space (then we can extend it).

Also includes a Taylor estimate with Hölder remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false

noncomputable section

open Set Filter Ultra
open scoped Topology ContDiff

@[expose] public section
open Extensions

/-! ## Standard part -/

section

variable {E : Type*} [TopologicalSpace E] [Nonempty E]

def st (x : Hy E) : E := limUnder uf @x

def shadow {X : Type*} (u : Hy (X → E)) (x : X) : E := st (u x)

theorem st_eq [T2Space E] {x : Hy E} {a : E} (h : Near (𝓝 a) x) : st x = a :=
  h.tendsto.limUnder_eq

theorem st_mem [T2Space E] {x : Hy E} {s : Set E} (hs : IsCompact s)
    (hx : Ev (x ∈ s)) :
    st x ∈ s ∧ Near (𝓝 (st x)) x := by
  obtain ⟨a, ha, ht⟩ := hs.ultrafilter_le_nhds' (ultra.map @x) hx
  rw [st_eq (x := @x) (a := a) ht]
  exact ⟨ha, ht⟩

end

section
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem near_st_of_le {x : Hy E} {C : ℝ} (h : Ev (‖x‖ ≤ C)) :
    Near (𝓝 (st x)) x :=
  (st_mem (x := @x) (isCompact_closedBall (0:E) C) (by simpa using h)).2

theorem near_st {x : Hy E} (h : ‖x‖ ≲ 1) : Near (𝓝 (st x)) x := by
  obtain ⟨c, _, hx⟩ := h
  apply near_st_of_le (C := c)
  simpa using hx

end

/-! ## Taylor estimates -/

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α C : ℝ} {s : Set (V n)} {x y : V n}

theorem norm_clm_le (L : V n →L[ℝ] E) (h : ∀ i, ‖L (Pi.single i 1)‖ ≤ C) :
    ‖L‖ ≤ n * C :=
  (norm_clm_le_sum L).trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem taylor_estimate (hα : 0 ≤ α) (hC : 0 ≤ C) (hs : Convex ℝ s)
    {f : V n → E} (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hp : ∀ z ∈ s, ∀ i, ‖pd i f z - pd i f x‖ ≤ C * dist z x ^ α)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ n * C * dist y x ^ α * dist y x := by
  rw [mul_assoc (n : ℝ), dist_eq_norm]
  refine (hs.inter (convex_closedBall x (dist y x))).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z hz.1) (fun z hz => norm_clm_le _ (fun i => (hp z hz.1 i).trans ?_))
    ⟨hx, Metric.mem_closedBall_self dist_nonneg⟩ ⟨hy, Metric.mem_closedBall.mpr le_rfl⟩
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hz.2 hα) hC

namespace HB
variable {f : V n → E}

theorem nonneg (h : HB α k s f C) (hx : x ∈ s) : 0 ≤ C :=
  (norm_nonneg _).trans (h.val x hx)

theorem differentiableAt (h : HB α (k+1) s f C) :
    ∀ z ∈ s, DifferentiableAt ℝ f z :=
  fun z hz => (h.cd z hz).differentiableAt (by simp)

theorem norm_fderiv (h : HB α (k+1) s f C) (hx : x ∈ s) :
    ‖fderiv ℝ f x‖ ≤ n * C :=
  norm_clm_le _ (fun i => (h.pd i).val x hx)

theorem taylor (h : HB α (k+1) s f C) (hα : 0 ≤ α) (hs : Convex ℝ s)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ n * C * dist y x ^ α * dist y x :=
  taylor_estimate hα (h.nonneg hx) hs h.differentiableAt
    (fun z hz i => (h.pd i).diff z hz x hx) hx hy

end HB

theorem tendsto_holder_zero {X : Type*} [PseudoMetricSpace X] {a : X}
    {I : Type*} {l : Filter I} {p : I → X} (hp : Tendsto p l (𝓝 a))
    (hα : 0 < α) (C : ℝ) :
    Tendsto (fun i => C * dist (p i) a ^ α) l (𝓝 0) := by
  simpa only [mul_zero] using
    ((tendsto_iff_dist_tendsto_zero.mp hp).rpow_const_nhds_zero hα).const_mul C

/-! ## Standard part on a convex set -/

variable {g : V n → E} {u : Hy (V n → E)}

section

variable [FiniteDimensional ℝ E]

private theorem here (h : Ev (HB α k s u C)) (hx : x ∈ s) :
    Near (𝓝 (shadow u x)) (u x) := by
  have := FiniteDimensional.proper_real E
  exact near_st_of_le (h.mono fun h => h.val x hx)

private theorem there (hα : 0 < α) (h : Ev (HB α k s u C))
    (hx : x ∈ s) {z : Hy (V n)} (hz : Halo x z) (hz' : Ev (z ∈ s)) :
    Near (𝓝 (shadow u x)) (u z) := by
  have h0 : Near (𝓝 0) (u z - u x) := by
    refine squeeze_zero_norm' ?_
      (tendsto_holder_zero ((halo_std x z).mp hz).tendsto hα C)
    filter_upwards [h, hz'] with _ h hz' using h.diff z hz' x hx
  simpa only [Near, sub_add_cancel, zero_add] using h0.tendsto.add (here h hx).tendsto

private theorem here' (h : Ev (HB α (k+1) s u C)) (hx : x ∈ s) :
    Near (𝓝 (shadow (fderiv ℝ u) x)) (fderiv ℝ u x) := by
  have := FiniteDimensional.proper_real (V n →L[ℝ] E)
  exact near_st_of_le (h.mono fun h => h.norm_fderiv hx)

private theorem here_eval (h : Ev (HB α (k+1) s u C)) (hx : x ∈ s) (v : V n) :
    Near (𝓝 (shadow (fderiv ℝ u) x v)) (fderiv ℝ u x v) :=
  (here' h hx).map (ContinuousLinearMap.apply ℝ E v).continuous.continuousAt

private theorem hasF (hα : 0 < α) (hs : Convex ℝ s)
    (h : Ev (HB α (k+1) s u C)) (hx : x ∈ s) :
    HasFDerivWithinAt (shadow u) (shadow (fderiv ℝ u) x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin, (tendsto_holder_zero
    (Filter.tendsto_id'.mpr nhdsWithin_le_nhds) hα (n * C)).eventually
      (ge_mem_nhds hc)] with y hy hcy
  refine le_of_tendsto (((here h hy).tendsto.sub (here h hx).tendsto).sub
    (here_eval h hx _).tendsto).norm ?_
  rw [← dist_eq_norm]
  exact h.mono fun h => (h.taylor hα.le hs hx hy).trans
    (mul_le_mul_of_nonneg_right hcy dist_nonneg)

private theorem agrees (hα : 0 < α) (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (h : Ev (HB α (k+1) s u C)) (i : Fin n) :
    EqOn (pdWithin s i (shadow u)) (shadow (pd i u)) s := by
  intro x hx
  rw [pdWithin, (hasF hα hs h hx).fderivWithin (hs' x hx)]
  exact (st_eq (x := pd i u x)
    (here_eval h hx _).tendsto).symm

theorem contDiffOn_shadow (hα : 0 < α) (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (h : Ev (HB α k s u C)) :
    ContDiffOn ℝ k (shadow u) s := by
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_
      (tendsto_holder_zero (tendsto_id'.mpr nhdsWithin_le_nhds) hα C))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_of_tendsto ((here h hy).tendsto.sub (here h hx).tendsto).norm
      (h.mono fun h => h.diff y hy x hx)
  | succ k ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_pdWithin (by simp)
      (fun _ hx => (hasF hα hs h hx).differentiableWithinAt) fun i => ?_
    exact (ih (h.mono fun h => h.pd i)).congr fun _ hx => agrees hα hs hs' h i hx

theorem near_shadow_pdsWithin (hα : 0 < α) (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (h : Ev (HB α k s u C)) (hx : x ∈ s)
    {z : Hy (V n)} (hz : Halo x z) (hz' : Ev (z ∈ s))
    (l : List (Fin n)) (hl : l.length ≤ k) :
    Near (𝓝 (pdsWithin s l (shadow u) x)) (pds l u z) := by
  induction l using List.reverseRecOn generalizing u k with
  | nil => exact there hα h hx hz hz'
  | append_singleton l i ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      rw [pdsWithin_append]
      change Near (𝓝 (pdsWithin s l (pdWithin s i (shadow u)) x)) _
      rw [(agrees hα hs hs' h i).pdsWithin l hx]
      simp_rw [pds_append]
      exact ih (h.mono fun h => h.pd i) (by simpa using hl)

end

/-- The jets through k are standard parts, also for moving points. -/
def JetShadow (k : ℕ) (s : Set (V n)) (u : Hy (V n → E)) (g : V n → E) : Prop :=
  ∀ x ∈ s, ∀ y : Hy (V n), Halo x y → Ev (y ∈ s) →
  ∀ l : List (Fin n), l.length ≤ k →
    Near (𝓝 (pds l g x)) (pds l u y)

namespace JetShadow

theorem at_self (h : JetShadow k s u g) (hx : x ∈ s)
    (l : List (Fin n)) (hl : l.length ≤ k) :
    Near (𝓝 (pds l g x)) (pds l u x) :=
  h x hx x (.refl _) (.of_forall hx) l hl

theorem eq (h : JetShadow k s u g) (hx : x ∈ s)
    (l : List (Fin n)) (hl : l.length ≤ k) :
    pds l g x = shadow (pds l u) x :=
  (st_eq (h.at_self hx l hl)).symm

end JetShadow

theorem near_state_of_pds {y : Hy (V n)}
    (h : ∀ l : List (Fin n), l.length ≤ 2 →
      Near (𝓝 (pds l g x)) (pds l u y)) :
    Near (𝓝 (state g x)) (state u y) := by
  have h₁ : Near (𝓝 (grad g x)) (grad u y) :=
    tendsto_pi_nhds.mpr fun i => h [i] (by simp)
  have h₂ : Near (𝓝 (hess g x)) (hess u y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h [i, j] le_rfl
  exact (h [] (by simp)).tendsto.prodMk_nhds (h₁.tendsto.prodMk_nhds h₂.tendsto)

theorem JetShadow.near_state (h : JetShadow 2 s u g) (hx : x ∈ s)
    {y : Hy (V n)} (hy : Halo x y) (hy' : Ev (y ∈ s)) :
    Near (𝓝 (state g x)) (state u y) :=
  near_state_of_pds (h x hx y hy hy')

section

variable [FiniteDimensional ℝ E]

theorem fatou_of_ext (hα : 0 < α) (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (h : Ev (HB α k s u C))
    (hd : ∀ x ∈ s, ContDiffAt ℝ k g x) (he : EqOn g (shadow u) s) :
    HB α k s g C ∧ JetShadow k s u g := by
  have hg : JetShadow k s u g := by
    intro x hx z hz hz' l hl
    rw [← pdsWithin_eq_pds hs' hx ((hd x hx).of_le (by exact_mod_cast hl)),
      he.pdsWithin l hx]
    exact near_shadow_pdsWithin hα hs hs' h hx hz hz' l hl
  refine ⟨⟨hd, ?_, ?_⟩, hg⟩
  · intro l hl x hx
    exact le_of_tendsto (hg.at_self hx l hl).tendsto.norm
      (h.mono fun h => h.bound l hl x hx)
  · intro l hl x hx y hy
    exact le_of_tendsto
      ((hg.at_self hx l hl).tendsto.sub (hg.at_self hy l hl).tendsto).norm
      (h.mono fun h => h.holder l hl x hx y hy)

theorem fatou_open (hα : 0 < α) (hs : Convex ℝ s) (hs' : IsOpen s)
    (h : Ev (HB α k s u C)) :
    HB α k s (shadow u) C ∧ JetShadow k s u (shadow u) :=
  fatou_of_ext hα hs hs'.uniqueDiffOn h
    (fun _ hx => (contDiffOn_shadow hα hs hs'.uniqueDiffOn h).contDiffAt (hs'.mem_nhds hx))
    (fun _ _ => rfl)

open Metric

theorem HC.fatou (h : HAt α k x u) (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ C, HB α k (ball x r) (shadow u) C ∧
      JetShadow k (ball x r) u (shadow u) := by
  obtain ⟨r, hr, C, _, hb⟩ := hAt_iff.mp h
  exact ⟨r, hr, C, fatou_open hα (convex_ball ..) isOpen_ball hb⟩

theorem HC.contDiffAt_shadow (h : HAt α k x u) (hα : 0 < α) :
    ContDiffAt ℝ k (shadow u) x :=
  let ⟨_, hr, _, hb, _⟩ := h.fatou hα
  hb.cd x (mem_ball_self hr)

theorem HC.near_shadow_pds (h : HAt α k x u) (hα : 0 < α)
    {z : Hy (V n)} (hz : Halo x z) (l : List (Fin n)) (hl : l.length ≤ k) :
    Near (𝓝 (pds l (shadow u) x)) (pds l u z) :=
  let ⟨_, hr, _, _, hj⟩ := h.fatou hα
  hj x (mem_ball_self hr) z hz (hz.ball hr) l hl

theorem HC.near_shadow_state (h : HAt α 2 x u) (hα : 0 < α)
    {z : Hy (V n)} (hz : Halo x z) :
    Near (𝓝 (state (shadow u) x)) (state u z) :=
  near_state_of_pds (h.near_shadow_pds hα hz)

end

end

@[expose] public section

/-! ## Half-space -/

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : V n}

def halfExt (ν : Fin n) (u : V n → E) (x : V n) : E :=
  Seeley.line (fun t => u (Function.update x ν t)) (x ν)

theorem halfExt_eq (ν : Fin n) (u : V n → E) :
    EqOn (halfExt ν u) u (half ν) := by
  intro x hx
  simp only [halfExt, Seeley.line, ite_eq_left (show 0 ≤ x ν from hx), Function.update_eq_self]

variable {ν : Fin n} {α C : ℝ} {u : Hy (V n → E)} {s : Set (V n)}

theorem contDiffAt_halfExt [Seeley.Theory] {m : ℕ∞ω} (hm : m ≤ ∞)
    (hx : x ∈ half ν) {f : V n → E}
    (hf : ContDiffWithinAt ℝ m f (half ν) x) :
    ContDiffAt ℝ m (halfExt ν f) x := by
  let g : V n × ℝ → V n := fun p => Function.update p.1 ν p.2
  have hd : ContDiff ℝ m g := by
    refine contDiff_pi.mpr fun i => ?_
    by_cases h : i = ν
    · simpa only [g, h, Function.update_self] using contDiff_snd
    · simp only [g, Function.update_of_ne h]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hmps : MapsTo g (univ ×ˢ Ici 0) (half ν) := by
    intro p hp
    simpa only [half, mem_ofPred_eq, g, Function.update_self] using (show 0 ≤ p.2 from hp.2)
  have he : ContDiffAt ℝ m (Seeley.extend (f ∘ g)) (x, x ν) := by
    apply Seeley.contDiffAt_extend hm
    rw [Seeley.touch_nonneg hx]
    rintro _ rfl
    have hf' : ContDiffWithinAt ℝ m f (half ν) (g (x, x ν)) := by
      simpa only [g, Function.update_eq_self] using hf
    exact hf'.comp _ hd.contDiffWithinAt hmps
  exact he.comp x (f := fun y => (y, y ν)) (by fun_prop)

theorem uniqueDiffOn_inter_half (hs : IsOpen s) (ν : Fin n) :
    UniqueDiffOn ℝ (s ∩ half ν) := by
  rw [inter_comm]
  exact (uniqueDiffOn_half ν).inter hs

variable [FiniteDimensional ℝ E]

theorem shadow_half (hα : 0 < α) (hs : Convex ℝ s) (hs' : IsOpen s)
    (h : Ev (HB α k (s ∩ half ν) u C)) (hx : x ∈ s ∩ half ν) :
    ContDiffWithinAt ℝ k (shadow u) (half ν) x :=
  (contDiffOn_shadow hα (hs.inter (convex_half _))
      (uniqueDiffOn_inter_half hs' ν) h _ hx).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hs'.mem_nhds hx.1)) self_mem_nhdsWithin)

open Metric

theorem HC.contDiffWithinAt_shadow
    (h : HC α k (halfHalo ν x) u 1) (hα : 0 < α) (hx : x ∈ half ν) :
    ContDiffWithinAt ℝ k (shadow u) (half ν) x := by
  obtain ⟨_, hr, _, _, h⟩ := hc_halo_on_iff.mp h
  exact shadow_half hα (convex_ball ..) isOpen_ball h ⟨mem_ball_self hr, hx⟩

variable [Seeley.Theory]

theorem fatou_half (hα : 0 < α) (hs : Convex ℝ s) (hs' : IsOpen s)
    (h : Ev (HB α k (s ∩ half ν) u C)) :
    HB α k (s ∩ half ν) (halfExt ν (shadow u)) C ∧
      JetShadow k (s ∩ half ν) u (halfExt ν (shadow u)) :=
  fatou_of_ext hα (hs.inter (convex_half _)) (uniqueDiffOn_inter_half hs' ν) h
    (fun _ hx => contDiffAt_halfExt (WithTop.coe_le_coe.mpr le_top) hx.2 (shadow_half hα hs hs' h hx))
    (fun _ hx => halfExt_eq _ _ hx.2)

theorem HC.fatou_half (h : HC α k (halfHalo ν x) u 1) (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ C, HB α k (ball x r ∩ half ν) (halfExt ν (shadow u)) C ∧
      JetShadow k (ball x r ∩ half ν) u (halfExt ν (shadow u)) := by
  obtain ⟨r, hr, _, _, h⟩ := hc_halo_on_iff.mp h
  exact ⟨r, hr, _, Reg.fatou_half hα (convex_ball ..) isOpen_ball h⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
