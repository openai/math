module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded.Weighted
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The retarded ratio and its dual witness

Stabilization ([V] L). On a moving window with outflow, consider the
supremal cost of retarded propagation (zero initial data). Targets need
not be solvable: this ratio is defined by testing the estimate on all
trial fields. Finiteness at fixed parameters is easy by the elementary
energy estimate; the issue is the polynomial bound in the big parameter.
We are free to use suitable weights on both sides, as long as they
vary by at most a polynomial factor. We use a common weight on
solutions and sources.

Here we give a criterion: if the polynomial bound fails there is a
witness linear functional of cost at most one (on sources continuous
on the closure) which

* attests against a smooth compactly supported source in the window
  interior,
* nearly annihilates waves of all retarded trials, at negligible cost
  times their spacetime H¹ norm (both sides in the weighted norms).

Proof: finite sharp (ordinary) ratio `L`. If the estimate fails, `L`
itself grows super-polynomially, so take negligible parameter
`ε = 1/L`. For just the charge and wave bounds (not
attestation), we can demand dual equality on any given trial, by
Hahn–Banach: the sharp estimate says we can price an attained source
`Pu` at `ε` times the trial energy norm `Y(u)` without violating the
source price bound. More precisely:

* choose a near-extremizing trial;
* take a supporting functional for `Y` there; by definition of
  `L` we may read this as a functional on the source subspace,
  with norm at most `L`;
* multiply by `ε` and extend as a unit dual on sources.

See `supporting_price` (abstract lemma) and `DeskOK.price` for the
Lean implementation. Then get the smooth attesting source by
density (`DeskOK.dual`): the cost norm only sees the interior, as slice faces
are null. The resulting criterion is `wins`.

This duality argument efficiently handles approximate solvability;
we use it both for the node case (next file) and, more elementarily,
for the nonfocus case (here).

Use surgery to build the approximate inverse, with an exponential
weight. See `mend`. Input: a `Parcel` giving access to packet
mending and a comparison (ambient) equation. The key points:

* Work on the special operator supplied with mending (agrees with
  ours on the relevant supports), so we can test arbitrary trials on
  our opening.
* Ambient solve: roll our smooth test in space and use the periodic
  comparison equation (simple bounded coefficients). For unit
  sources the weighted periodic energy estimate gives solutions with
  standard energy and principal bounds in the same norm
  (`Ambient.parametrices`).
* Correct the solve by surgery (`Mend.correction`). This gives
  an approximate solve in the exact norm tested by the functional,
  with polynomial cost in the spacetime H¹ norm (weight included).
  Thus a dual witness could not attest (`Mend.epsilon`).

Finally, assemble patch estimates on short slabs via cone localization
and compactness (`Routes.cover`). At a prospective first bad time,
this will advance polynomial gains from any sufficiently close
standard lead time. With the long-strip gain (directly from a parcel),
this reduces `BothGains` to a patch criterion at nodes, the points
not covered by surgery (`Routes.close`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded

set_option autoImplicit false

open scoped Dominance
open Set Filter
open scoped Topology

open Wave Wave.Energy Aug ER Focus MeasureTheory
open scoped Accelerate FastAdditive

@[expose] public section

abbrev Eqn := LinearEq IdS

section Ordinary
variable {W : Set Space} {w : Space → ℝ}

/-! ## The retarded ratio -/

variable {r t : ℝ} {p : Eqn} {u v : TenF}

/-- Retarded trial on a window `W`, lead time `r`: regular on the closure
with zero first jet on its bottom face. -/
structure Start (r : ℝ) (W : Set Space) (u : TenF) : Prop where
  reg : COn 2 u (closure W)
  start : ∀ x ∈ closure W, x 0 = r → first u x = 0

lemma first_add {x : Space} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    first (u+v) x = first u x + first v x := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [first_some, Pi.add_apply]
    exact pd_add _ (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide))

lemma first_smul {x : Space} (hu : CAt 2 u x) (r : ℝ) :
    first (r • u) x = r • first u x := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [first_some, Pi.smul_apply]
    unfold pd
    rw [fderiv_const_smul (hu.differentiableAt (by decide))]
    rfl

namespace Start
variable (hu : Start r W u)

lemma zero : Start r W 0 := ⟨fun _ _ => contDiffAt_const, fun _ _ _ => first_zero _⟩

include hu

lemma add (hv : Start r W v) : Start r W (u+v) := by
  refine ⟨fun x h => (hu.reg x h).add (hv.reg x h), fun x h e => ?_⟩
  rw [first_add (hu.reg x h) (hv.reg x h), hu.start x h e, hv.start x h e, add_zero]

lemma smul (c : ℝ) : Start r W (c • u) := by
  refine ⟨fun x h => contDiffAt_const.smul (hu.reg x h), fun x h e => ?_⟩
  rw [first_smul (hu.reg x h), hu.start x h e, smul_zero]

lemma fst : ContinuousOn (first u) (closure W) :=
  fun x h => (first_reg (n := 1) (hu.reg x h)).continuousAt.continuousWithinAt

lemma res (hp : ContinuousOn p (closure W)) :
    ContinuousOn (residual p u) (closure W) :=
  residual_cts isClosed_closure hu.reg hp

lemma y_add (hw : Charge w W) (hv : Start r W v) :
    wn w W (first (u+v)) ≤ wn w W (first u) + wn w W (first v) :=
  (wn_congr hw.meas (fun _ h =>
    first_add (hu.reg _ (subset_closure h)) (hv.reg _ (subset_closure h)))).trans_le
      (hw.add hu.fst hv.fst)

lemma y_smul (hw : Charge w W) (c : ℝ) :
    wn w W (first (c • u)) = |c| * wn w W (first u) := by
  rw [← wn_smul]
  exact wn_congr hw.meas (fun _ h => first_smul (hu.reg _ (subset_closure h)) c)

end Start

/-- Basic setup to define the ratio: positive duration, outflow,
a priori coefficient bounds, and regularity of our weight. -/
structure DeskOK (p : Eqn) (r t : ℝ) (W : Set Space) (w : Space → ℝ) : Prop where
  lt : r < t
  opening : Opening r t W p
  budget : ∃ M, Budget p (closure W) M
  charge : Charge w W

lemma area_of_window (h : Energy.Window (Icc r t) W) : Area W :=
  ⟨h.measurable measurableSet_Icc, h.bounded.isCompact_closure⟩

lemma closure_regular (h : Energy.Window (Icc r t) W) (hrt : r < t) :
    closure (interior W) = closure W :=
  Subset.antisymm (closure_mono interior_subset) (closure_minimal
    (h.thick hrt) isClosed_closure)

lemma closure_strip (h : Energy.Window (Icc r t) W) :
    closure W ⊆ {x | x 0 ∈ Icc r t} :=
  closure_minimal h.sub (isClosed_Icc.preimage (continuous_apply _))

lemma ae_ne_time (t : ℝ) : ∀ᵐ x : Space ∂volume, x 0 ≠ t := by
  simp only [ae_iff, not_not, Ne]
  exact Measure.pi_eval_preimage_null (α := fun _ : Fin 4 => ℝ)
    (fun _ => volume) (i := 0) (measure_singleton t)

/-- Unrestricted trial norm ratio, defined by infimizing admissible constants. -/
def ratio (p : Eqn) (r : ℝ) (W : Set Space) (w : Space → ℝ) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∀ u, Start r W u →
    wn w W (first u) ≤ L * wn w W (residual p u)}

namespace DeskOK
variable (h : DeskOK p r t W w)
include h

lemma cts : ContinuousOn p (closure W) := h.budget.choose_spec.cts

lemma ae_inside : ∀ᵐ x ∂(volume.restrict W), x ∈ interior W := by
  filter_upwards [ae_restrict_mem h.charge.meas, ae_restrict_of_ae (ae_ne_time r),
    ae_restrict_of_ae (ae_ne_time t)] with x hx hr ht
  have win := h.opening.window
  have hn := win.nhds x hx
  obtain ⟨ha, hb⟩ := win.sub hx
  have hh : slab (Icc r t) ∈ 𝓝 x := (continuous_apply _).continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (ha.lt_of_ne (Ne.symm hr)) (hb.lt_of_ne ht))
  rw [nhdsWithin_eq_nhds.mpr hh] at hn
  exact mem_interior_iff_mem_nhds.mpr hn

lemma finite_unweighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Start r W u →
      norm2 (volume.restrict W) (first u) ≤ C * norm2 (volume.restrict W) (residual p u) := by
  obtain ⟨M, hm⟩ := h.budget
  refine ⟨Real.sqrt (feeExp IdS M |t - r|), Real.sqrt_nonneg _, fun u hu => ?_⟩
  have hw := h.opening.window
  have he := (hm.est h.lt.le hw (Subset.refl _) h.opening.escapes hu.reg).energy
  have hz : sliceSq W (first u) r = 0 := by
    unfold sliceSq
    rw [setIntegral_congr_fun
      (hw.cut_open (left_mem_Icc.mpr h.lt.le)).measurableSet
      (g := fun _ => 0)]
    · simp
    · intro y hy
      simp [hu.start _ (subset_closure hy) (by simp)]
  rw [hz, zero_add] at he
  unfold norm2
  rw [← Real.sqrt_mul' _ (integral_nonneg fun _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (le_add_of_nonneg_left (show 0 ≤ sliceSq W (first u) t from
    integral_nonneg (fun _ => sq_nonneg _))).trans he

lemma glb : IsGLB {L | 0 ≤ L ∧ ∀ u, Start r W u →
    wn w W (first u) ≤ L * wn w W (residual p u)} (ratio p r W w) := by
  apply isGLB_csInf
  · obtain ⟨C, hc, he⟩ := h.finite_unweighted
    obtain ⟨a, ha, hlo⟩ := h.charge.compact.exists_forall_le' h.charge.cts h.charge.pos
    obtain ⟨b, hhi⟩ := h.charge.compact.exists_bound_of_continuousOn h.charge.cts
    have hb := abs_nonneg b
    refine ⟨|b| * C * a⁻¹, mul_nonneg (mul_nonneg hb hc) (inv_nonneg.mpr ha.le), fun u hu => ?_⟩
    have hbound (x) (hx : x ∈ W) :=
      And.intro (hlo x (subset_closure hx)) ((le_abs_self _).trans (
        (hhi x (subset_closure hx)).trans (le_abs_self b)))
    rw [mul_assoc, mul_assoc]
    refine (h.charge.bounds hu.fst hb hbound).2.trans (mul_le_mul_of_nonneg_left ?_ hb)
    exact (he u hu).trans (mul_le_mul_of_nonneg_left
      ((le_inv_mul_iff₀ ha).mpr (h.charge.bounds (hu.res h.cts) hb hbound).1) hc)
  · exact ⟨0, fun _ hj => hj.1⟩

lemma nn : 0 ≤ ratio p r W w := h.glb.2 (fun _ hj => hj.1)

lemma best (hu : Start r W u) :
    wn w W (first u) ≤ ratio p r W w * wn w W (residual p u) :=
  (isClosed_le continuous_const (continuous_id.mul continuous_const)).closure_subset
    (closure_mono (fun _ hm => hm.2 u hu) (h.glb.mem_closure h.glb.nonempty))

lemma attain (hL : 0 < ratio p r W w) :
    ∃ u, Start r W u ∧ wn w W (residual p u) ≤ 9/10 ∧
      (6/10) * ratio p r W w ≤ wn w W (first u) := by
  have hbad : ¬ ∀ u, Start r W u →
      wn w W (first u) ≤ 2/3 * ratio p r W w * wn w W (residual p u) := by
    intro he
    have : ratio p r W w ≤ 2/3 * ratio p r W w := h.glb.1 ⟨by positivity, he⟩
    exact (mul_lt_of_lt_one_left hL (by norm_num : (2 : ℝ)/3 < 1)).not_ge this
  push Not at hbad
  obtain ⟨u, hu, hlt⟩ := hbad
  have hp : 0 < wn w W (residual p u) := by
    by_contra hn
    have bad := hlt.trans_le (h.best hu)
    rw [le_antisymm (not_lt.mp hn) (wn_nn ..), mul_zero, mul_zero] at bad
    exact lt_irrefl _ bad
  refine ⟨_, hu.smul ((9/10) / wn w W (residual p u)), ?_, ?_⟩
  · rw [wn_congr h.charge.meas (g := ((9/10) / wn w W (residual p u)) • residual p u)
      (fun _ hx => residual_smul p (hu.reg _ (subset_closure hx)) _), wn_smul,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']
  · rw [hu.y_smul h.charge, abs_of_pos (by positivity), div_mul_eq_mul_div (9/10 : ℝ),
      le_div_iff₀ hp]
    linear_combination (9/10) * hlt.le

end DeskOK

/-! ## Dualization -/

/-- Dualizing an estimate `c Y(trial) ≤ Z(force)`, where `Y` and `Z` are
seminorms and trials map linearly to forces. Given a trial `u`, construct
a dual on forces that supports `c Y` at `u` and is bounded by `Z`. -/
lemma supporting_price {T D : Type} [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (q : T →ₗ[ℝ] D) (Y : Seminorm ℝ T) (Z : Seminorm ℝ D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, c * Y v ≤ Z (q v)) (u : T) :
    ∃ ℓ : D →ₗ[ℝ] ℝ,
      (∀ f, |ℓ f| ≤ Z f) ∧ (∀ v, |ℓ (q v)| ≤ c * Y v) ∧ ℓ (q u) = c * Y u := by
  -- Support `Y` at `u`...
  let : SeminormedAddCommGroup T := Y.toSeminormedAddCommGroup
  let : NormedSpace ℝ T := ⟨fun r x => (Y.smul' r x).le⟩
  obtain ⟨g, hg, hu⟩ := exists_dual_vector'' ℝ u
  let p := c • g.toLinearMap
  have hb (v) : |p v| ≤ c * Y v := by
    change |c * g v| ≤ _
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      ((g.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hg)) hc
  -- ... hence support on forces in the submodule coming from trials.
  have hk : q.ker ≤ p.ker := fun v (hv : q v = 0) =>
    abs_nonpos_iff.mp (((hb v).trans (h v)).trans_eq (by rw [hv, map_zero]))
  let l := (q.ker.liftQ p hk).comp q.quotKerEquivRange.symm.toLinearMap
  have eq v : l (q.rangeRestrict v) = p v := by
    change q.ker.liftQ p hk (q.quotKerEquivRange.symm ⟨_, _⟩) = _
    rw [q.quotKerEquivRange_symm_apply_image]
    rfl
  -- Extend.
  obtain ⟨ℓ, he, hz⟩ := Module.Dual.exists_extension_of_le_seminorm q.range l
    (p := Z) (q.surjective_rangeRestrict.forall.mpr fun v => by rw [eq]; exact (hb v).trans (h v))
  have agrees v : ℓ (q v) = p v := (he _).trans (eq v)
  exact ⟨ℓ, hz, fun v => agrees v ▸ hb v,
    (agrees u).trans (congrArg (c * ·) hu)⟩

abbrev Functional := TenF →ₗ[ℝ] ℝ

/-- Dual witness at parameter `ε`. A unit dual on continuous-on-closure sources,
which charges waves little and attests against a smooth interior source.
(By linearity it in fact only reads the closure: see `Dual.localize`.) -/
structure Dual (p : Eqn) (r : ℝ) (W : Set Space) (w : Space → ℝ)
    (ε : ℝ) (φ : Functional) : Prop where
  bound : ∀ f, ContinuousOn f (closure W) → |φ f| ≤ wn w W f
  wave : ∀ v, Start r W v → |φ (residual p v)| ≤ ε * wn w W (first v)
  attest : ∃ f, Cpt f ∧ tsupport f ⊆ interior W ∧ wn w W f ≤ 1 ∧ 1/2 ≤ φ f

namespace DeskOK
variable (h : DeskOK p r t W w)
include h

/-- Price a trial `u` in a tight dual inequality. Take forces continuous
on the closed window, and a graph requiring only local equality. Thus we
needn't deal with quotient spaces or bundle the PDE as a linear map. -/
lemma price (hu : Start r W u) (hL : 0 < ratio p r W w) :
    let ε := (ratio p r W w)⁻¹
    ∃ φ : Functional,
      (∀ f, ContinuousOn f (closure W) → |φ f| ≤ wn w W f) ∧
      (∀ v, Start r W v → |φ (residual p v)| ≤ ε * wn w W (first v)) ∧
      φ (residual p u) = ε * wn w W (first u) := by
  intro ε
  let D : Submodule ℝ TenF :=
    { carrier := {f | ContinuousOn f (closure W)}
      zero_mem' := continuousOn_const
      add_mem' := ContinuousOn.add
      smul_mem' := fun _ _ hf => continuousOn_const.smul hf }
  let G : Submodule ℝ (TenF × TenF) :=
    { carrier := {v | Start r W v.1 ∧ EqOn (residual p v.1) v.2 (closure W)}
      zero_mem' := ⟨Start.zero, fun x _ => residual_zero p x⟩
      add_mem' := fun hv hw => ⟨hv.1.add hw.1, fun x hx =>
        (residual_add _ (hv.1.reg x hx) (hw.1.reg x hx)).trans
          (congrArg₂ (· + ·) (hv.2 hx) (hw.2 hx))⟩
      smul_mem' := fun c _ hv => ⟨hv.1.smul c, fun x hx =>
        (residual_smul _ (hv.1.reg x hx) _).trans
          (congrArg (c • ·) (hv.2 hx))⟩ }
  let q : G →ₗ[ℝ] D := ((LinearMap.snd ℝ TenF TenF).domRestrict G).codRestrict D
    (fun v => (v.2.1.res h.cts).congr v.2.2.symm)
  let Y : Seminorm ℝ G := Seminorm.of (fun v => wn w W (first v.val.1))
    (fun v v' => v.2.1.y_add h.charge v'.2.1)
    (fun c v => v.2.1.y_smul h.charge c)
  let Z : Seminorm ℝ D := Seminorm.of (fun f => wn w W f.val)
    (fun f g => h.charge.add f.2 g.2)
    (fun c f => wn_smul ..)
  let trial (v) (hv : Start r W v) : G :=
    ⟨(v, residual p v), hv, fun _ _ => rfl⟩
  obtain ⟨ℓ, hz, hy, he⟩ := supporting_price q Y Z (inv_nonneg.mpr hL.le)
    (fun v => ((inv_mul_le_iff₀ hL).mpr (h.best v.2.1)).trans_eq
      (wn_congr h.charge.meas (v.2.2.mono subset_closure)))
    (trial u hu)
  obtain ⟨φ, hφ⟩ := ℓ.exists_extend
  have eq (f) (hf : ContinuousOn f (closure W)) : φ f = ℓ ⟨f, hf⟩ :=
    LinearMap.congr_fun hφ ⟨_, hf⟩
  refine ⟨φ, fun f hf => ?_, fun v hv => ?_, (eq _ (hu.res h.cts)).trans he⟩
  · rw [eq _ hf]
    exact hz _
  · rw [eq _ (hv.res h.cts)]
    exact hy (trial v hv)

lemma dual (hL : 0 < ratio p r W w) :
    ∃ φ, Dual p r W w (ratio p r W w)⁻¹ φ := by
  obtain ⟨u, hu, hfu, hy⟩ := h.attain hL
  obtain ⟨φ, hb, hw, hu'⟩ := h.price hu hL
  refine ⟨φ, hb, hw, ?_⟩
  have he : (6 : ℝ)/10 ≤ φ (residual p u) := by
    rwa [hu', le_inv_mul_iff₀ hL, mul_comm]
  have hc := hu.res h.cts
  obtain ⟨g, hg, hs, hd⟩ := h.charge.smooth hc h.ae_inside (show 0 < (1 : ℝ)/10 by norm_num)
  have cg := hg.smooth.continuous.continuousOn (s := closure W)
  refine ⟨g, hg, hs, ?_, ?_⟩
  · have h0 := h.charge.add (cg.sub hc) hc
    rw [sub_add_cancel] at h0
    linear_combination h0 + hd.le + hfu
  · have h0 := (abs_le.mp (hb _ (cg.sub hc))).1
    rw [map_sub] at h0
    linear_combination hd.le + h0 + he

end DeskOK

lemma Dual.localize {ε : ℝ} {φ : Functional} (h : Dual p r W w ε φ)
    (hm : MeasurableSet W) (he : EqOn u v (closure W)) :
    φ u = φ v := by
  have e : EqOn (u-v) 0 (closure W) := fun _ hx => sub_eq_zero.mpr (he hx)
  have hb := h.bound _ (continuousOn_const.congr e)
  rw [map_sub, wn_congr hm (e.mono subset_closure), wn_zero] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

lemma DeskOK.raw (h : DeskOK p r t W w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : ∀ x ∈ W, a ≤ w x ∧ w x ≤ b)
    (hu : Start r W u) :
    ‖sqOn W (first u)‖ ≤ (ratio p r W w * (b/a))^2 * sqOn W (residual p u) := by
  have h1 := (h.charge.bounds hu.fst hb hab).1.trans (h.best hu)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.charge.bounds (hu.res h.cts) hb hab).2 h.nn)
  rw [Real.norm_of_nonneg (sqOn_nonneg ..), sqOn, sqOn, ← norm2_sq, ← norm2_sq,
    ← mul_pow]
  refine pow_le_pow_left₀ (norm2_nonneg ..) ((mul_le_mul_iff_right₀ ha).mp (h2.trans_eq ?_)) 2
  rw [mul_assoc, mul_left_comm a, ← mul_assoc a, mul_div_cancel₀ _ ha.ne']

end Ordinary

section
variable {K : Scale} {p : ℋ Eqn} {r t : ℋ ℝ} {W : ℋ (Set Space)}
  {w : ℋ (Space → ℝ)} {u : ℋ TenF}

/-- Failure case: cost-normalized dual attesting on a compact smooth
source, nearly annihilating waves. -/
def Failure (K : Scale) (p : ℋ Eqn) (r : ℋ ℝ) (W : ℋ (Set Space))
    (w : ℋ (Space → ℝ)) : Prop :=
  ∃ (ε : ℋ ℝ) (φ : ℋ Functional), K.Negl ε ∧ Ev (Dual p r W w ε φ)

/-- No obstruction ⇒ polynomial retarded estimate, given polynomial
weight variation. -/
theorem wins
    (h : Ev (DeskOK p r t W w))
    {a b : ℋ ℝ} (hab : Ev (0 < a ∧ 0 ≤ b ∧ ∀ x ∈ W, a ≤ w x ∧ w x ≤ b))
    (hm : K.Modt (b/a))
    (hgood : ¬ Failure K p r W w)
    (hu : Ev (Start r W u)) :
    Loss K (sqOn W (first u)) (sqOn W (residual p u)) := by
  suffices hr : K.Modt (ratio p r W w) by
    refine Loss.mk (c := (ratio p r W w * (b/a))^2) (by dominance only [hr, hm]) ?_
    evt [h, hab, hu] with h hab hu
    exact h.raw hab.1 hab.2.1 hab.2.2 hu
  by_contra hs
  have hn : K.Negl ((ratio p r W w)⁻¹) := by
    by_contra ht
    obtain ⟨_, ht⟩ := Scale.not_negl_iff.mp ht
    exact hs ⟨_, by simpa using ht.inv⟩
  have hz : Ev (ratio p r W w ≠ 0) := by
    refine Ev.not_iff.mpr fun he => hs ?_
    dominance only [he]
  have he : Ev (∃ φ, Dual p r W w (ratio p r W w)⁻¹ φ) := by
    evt [h, hz] with h hz
    exact h.dual (h.nn.lt_of_ne hz.symm)
  obtain ⟨φ, hφ⟩ := Ev.exists_iff.mp he
  exact hgood ⟨_, φ, hn, hφ⟩

end

end

open Train (room late princWP)
open scoped Real

/-! ## The ambient solve -/

def wt (d : ℝ) (x : Space) := Real.exp (-d * x 0)

namespace Ambient

open Torus

def box (r t : ℝ) := {x : Space | x 0 ∈ Icc r t ∧ X.tail x ∈ cube 3}

variable {r t : ℝ}

lemma area : Area (box r t) := by
  refine ⟨(measurableSet_Icc.preimage (measurable_pi_apply _)).inter
    ((measurableSet_cube _).preimage (by fun_prop)), ?_⟩
  apply Bornology.IsBounded.isCompact_closure
  apply ((isCompact_Icc.prod (isCompact_closedBall (0:X 3) π)).image
    (show Continuous (fun x => X.cons x.1 x.2) by fun_prop)).isBounded.subset
  exact fun x hx => ⟨(x 0, X.tail x), ⟨hx.1, cube_subset_ball _ hx.2⟩, by simp⟩

lemma clos : closure (box r t) ⊆ slab (Icc r t) :=
  closure_minimal (fun _ h => h.1) (isClosed_Icc.preimage (continuous_apply _))

lemma cube_room : room r t 2 ⊆ box r t :=
  fun _ hx => ⟨hx.1, mem_cube_of_lt (((norm_le_len _).trans hx.2).trans_lt
    (lt_trans (by norm_num) Real.pi_gt_three))⟩

lemma room_mono : room r t 1 ⊆ room r t 2 :=
  fun _ hx => ⟨hx.1, le_trans (Cyl.tube_mem.mp hx.2) (by norm_num)⟩

def repeatSpace (f : TenF) : TenF :=
  fun x => roll (slice f (x 0)) (X.tail x)

variable {f : TenF}

lemma slice_repeat (t : ℝ) : slice (repeatSpace f) t = roll (slice f t) := by
  funext x; simp [repeatSpace, slice]

lemma spatial_repeat (t : ℝ) : Per (slice (repeatSpace f) t) :=
  slice_repeat t ▸ per_roll (slice f t)

lemma repeat_good (hf : Cpt f) (hs : tsupport f ⊆ box r t) :
    COn 3 (repeatSpace f) univ ∧ EqOn (repeatSpace f) f (box r t) := by
  have hsup (a : ℝ) : Function.support (slice f a) ⊆ cube 3 := by
    intro x hx
    have he := (hs (show X.cons a x ∈ tsupport f from subset_tsupport f hx)).2
    simpa using he
  constructor
  · intro x _
    refine contDiffAt_roll (f := fun y : Space => slice f (y 0)) (isBounded_cube 3)
      (.of_forall fun _ => hsup _) X.continuous_tail.continuousAt fun k => ?_
    exact (hf.smooth.of_le (by decide)).contDiffAt.comp
      (f := fun y => X.cons (y 0) (X.tail y + step k)) x (by fun_prop)
  · intro x hx
    rw [repeatSpace, roll_eqOn_cube (hsup _) hx.2]
    simp [slice]

lemma later (hrt : r < t) (hf : Cpt f) (hs : tsupport f ⊆ interior (box r t)) :
    ∃ b ∈ Ioc r t, EqOn (repeatSpace f) 0 (slab (Icc r b)) := by
  have h (x) (hx : x ∈ tsupport f) : r < x 0 := by
    have h : Icc r t ∈ 𝓝 (x 0) := by
      have hn : ContinuousAt (fun a => X.cons a (X.tail x)) (x 0) := by fun_prop
      have hs : (box r t) ∈ 𝓝 (X.cons (x 0) (X.tail x)) := by
        simpa using mem_interior_iff_mem_nhds.mp (hs hx)
      filter_upwards [hn.eventually hs] with a ha
      exact ha.1
    exact (show x 0 ∈ Ioo r t by simpa using mem_interior_iff_mem_nhds.mpr h).1
  obtain ⟨c, hc, hl⟩ := hf.supp.exists_forall_le' (continuous_apply _ |>.continuousOn) h
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hc hrt)
  refine ⟨b, ⟨hb, le_trans hb'.le (min_le_right ..)⟩, ?_⟩
  intro x hx
  have he : slice f (x 0) = (0 : X 3 → Ten ℝ) := by
    funext y
    by_contra hn
    exact not_lt_of_ge (hl _ (subset_tsupport f (show X.cons (x 0) y ∈ Function.support f from hn)))
      (hx.2.trans_lt (hb'.trans_le (min_le_left ..)))
  simp [repeatSpace, he, roll]

variable {q : Eqn} {M : ℝ}

lemma solve (hq : Budget q univ M) (hrt : r < t)
    (hr : COn 6 q univ) (hs : ∀ t, Per (slice q t))
    (hf : Cpt f) (hb : tsupport f ⊆ box r t) :
    ∃ v, LSol 4 (Icc r t) q (repeatSpace f) v ∧ ydata v r = 0 := by
  have hv : q.Valid .raw (Icc r t) ((4 : ℕ):ℝ) :=
    LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc
      ⟨r, ⟨le_rfl, hrt.le⟩, t, ⟨hrt.le, le_rfl⟩, hrt.ne⟩ (k := 6) (by decide) (fun x _ => hr x trivial)
      (fun t _ => hs t) (fun x _ => hq.reg.good x trivial) (by norm_num) (by norm_num)
  apply hv.cauchy hrt (left_mem_Icc.mpr hrt.le) le_rfl
  · exact ⟨Torus.has_zero _, Torus.has_zero _⟩
  · exact hPath_slice (fun x _ => (repeat_good hf hb).1 x trivial)
      (fun t _ => spatial_repeat t)

variable {v : TenF}

lemma early_zero (hq : Budget q univ M) (hrt : r < t)
    (hf : Cpt f) (hs : tsupport f ⊆ interior (box r t))
    (hv : LSol 4 (Icc r t) q (repeatSpace f) v) (hd : ydata v r = 0) :
    ∃ b ∈ Ioc r t, EqOn (first v) 0 (slab (Icc r b)) := by
  obtain ⟨b, hb, he⟩ := later hrt hf hs
  have hsub : slab (Icc r b) ⊆ slab (Icc r t) := fun _ h => ⟨h.1, h.2.trans hb.2⟩
  have hlow := hq.cts.snd
  have hqv : Quiet q.wp v (pd 0 v) (slab (Icc r b)) := by
    refine .of_linear (hq.reg.mono (subset_univ _)) (hlow.mono (subset_univ _))
      (fun x h => hv.smooth x (hsub h)) (fun x h => ?_)
    simp [hv.eqn x (hsub h), he h]
  refine ⟨b, hb, fun x hx => ?_⟩
  let R := 3*M*|x 0-r| + 1
  have hs : closure (cone r b (X.tail x) R (3*M)) ⊆ slab (Icc r b) := by
    intro y hy
    change y 0 ∈ Icc r b
    simpa only [uIcc_of_le hb.1.le] using (cone_closure_bound hy).1
  apply (hqv.mono hs).cone_zero
  · exact fun _ _ _ => speed_timelike (hq.reg.good _ trivial) hq.one (hq.cost.coeff _ trivial)
  · exact fun y _ => ⟨congrFun (congrArg Prod.fst hd) y, congrFun (congrArg Prod.snd hd) y⟩
  exact subset_closure ⟨by rwa [uIcc_of_le hb.1.le], by simp [R]⟩

def feeM := fee IdS

lemma sq_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (W : Set Space) (g : Space → E) :
    wn (wt d) W g ^ 2 = ∫ x in W, Real.exp (-(2*d) * x 0) * ‖g x‖^2 := by
  rw [wn_sq]
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [norm_smul, mul_pow]
    congr 1
    rw [wt, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

lemma ewCharge (d : ℝ) {W} (h : Area W) : Charge (wt d) W :=
  ⟨h, (by unfold wt; fun_prop), fun _ _ => Real.exp_pos _⟩

lemma box_res (hf : Cpt f) (hb : tsupport f ⊆ box r t)
    (hv : LSol 4 (Icc r t) q (repeatSpace f) v) :
    EqOn (residual q v) f (box r t) := by
  intro x hx
  change pds [0, 0] v x - (q x).acc v x = f x
  rw [hv.eqn x hx.1, (repeat_good hf hb).2 hx]
  abel

lemma periodic (hq : Budget q univ M) (hrt : r < t)
    (hs : ∀ t, Per (slice q t))
    (hf : Cpt f) (hb : tsupport f ⊆ box r t)
    (hv : LSol 4 (Icc r t) q (repeatSpace f) v)
    (hz : ∀ y, first v (X.cons r y) = 0)
    (hn : wn (wt (feeM M)) (box r t) f ≤ 1) :
    wn (wt (feeM M)) (box r t) (first v) ≤ Real.sqrt (feeM M) := by
  have hfee : 0 < feeM M := fee_pos hq.one
  have hc := residual_cts (show IsClosed (slab (Icc r t)) from
    isClosed_Icc.preimage (continuous_apply _)) hv.smooth (hq.cts.mono (subset_univ _))
  have h := estimate_periodic hrt.le (hq.reg.mono (subset_univ _)) hv.smooth
    (fun x hx => (hv.smooth x hx).pd 0 (by decide))
    (fun t _ x n => congrArg Prod.fst (hs t x n))
    (fun t ht => (hv.path.has t ht).1.per) (fun t ht => (hv.path.has t ht).2.per)
    hq.one (hq.cost.mono (subset_univ _)) hc.norm (fun _ _ => hq.error _ trivial)
    (L := 2*feeM M) (le_mul_of_one_le_left hfee.le one_le_two)
  dsimp only at h
  have h0 : (∫ y in cube 3, ‖first v (X.cons r y)‖ ^ 2) = 0 := by simp [hz]
  change (∫ y in cube 3, ‖jet v (pd 0 v) (X.cons r y)‖^2) = 0 at h0
  rw [h0, mul_zero, zero_add] at h
  have h1 : wn (wt (feeM M)) (box r t) (first v)^2 ≤
      feeM M * wn (wt (feeM M)) (box r t) (residual q v)^2 := by
    rw [sq_exp, sq_exp]
    refine le_trans ?_ h
    exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _))
  rw [wn_congr area.meas (box_res hf hb hv)] at h1
  apply Real.le_sqrt_of_sq_le
  refine h1.trans (mul_le_of_le_one_right hfee.le ?_)
  simpa using pow_le_pow_left₀ (wn_nn ..) hn 2

lemma princ (hq : Budget q univ M)
    (hf : Cpt f) (hb : tsupport f ⊆ box r t)
    (hv : LSol 4 (Icc r t) q (repeatSpace f) v) (d : ℝ) :
    wn (wt d) (room r t 2) (princWP q.wp v) ≤
      M * wn (wt d) (box r t) (first v) + wn (wt d) (box r t) f := by
  have hm0 := zero_le_one.trans hq.one
  have hmed : MeasurableSet (room r t 2) :=
    (measurableSet_Icc.preimage (measurable_pi_apply _)).inter (Cyl.tube_closed _).measurableSet
  let F (x) := ‖wt d x • first v x‖
  let G (x) := ‖wt d x • f x‖
  have hc := ewCharge d (area (r := r) (t := t))
  have hF : MemLp (M • F) 2 (volume.restrict (box r t)) :=
    (hc.mem (f := first v) (fun x hx =>
      (first_reg (n := 1) (hv.smooth x (clos hx))).continuousAt.continuousWithinAt)).norm.const_smul M
  have hG : MemLp G 2 (volume.restrict (box r t)) :=
    (hc.mem hf.smooth.continuous.continuousOn).norm
  have hfg := norm2_add_le hF hG
  rw [norm2_smul, Real.norm_of_nonneg hm0] at hfg
  unfold G F at hfg
  rw [norm2_norm, norm2_norm] at hfg
  refine le_trans ?_ hfg
  have hle := Measure.restrict_mono (μ := volume) (cube_room (r := r) (t := t)) le_rfl
  refine le_trans ?_ (norm2_mono_measure hle (hF.add hG))
  apply norm2_mono_ae ((hF.add hG).mono_measure hle)
  filter_upwards [ae_restrict_mem hmed] with x hx
  simp only [F, G, norm_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he : ‖princWP q.wp v x‖ ≤ M * ‖first v x‖ + ‖f x‖ := by
    have h := hq.error v (show x ∈ univ from trivial)
    rw [norm_error_time, box_res hf hb hv (cube_room hx)] at h
    exact h
  apply le_trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [mul_add, mul_left_comm _ M]
  exact le_abs_self _

lemma source_norm {W : Set Space} (hs : tsupport f ⊆ W)
    (hd : W ⊆ box r t) (d : ℝ) :
    wn (wt d) (box r t) f = wn (wt d) W f := by
  have h : Function.support (fun x => ‖wt d x • f x‖^2) ⊆ W := by
    intro x hx
    refine hs (subset_tsupport f (fun e => hx ?_))
    simp [e]
  unfold wn norm2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact fun _ hx => Function.notMem_support.mp (fun e => hx (h e))
  · exact fun _ hx => Function.notMem_support.mp (fun e => hx (hd (h e)))

def cost (M : ℝ) := Real.sqrt (feeM M) + (M * Real.sqrt (feeM M) + 1)

/-- Weighted approximate inverse, first step: solve exactly for the
comparison operator. -/
lemma parametrices (hq : Budget q univ M) (hrt : r < t)
    (hr : COn 6 q univ) (hs : ∀ t, Per (slice q t))
    (hf : Cpt f) (hb : tsupport f ⊆ interior (box r t))
    (hn : wn (wt (feeM M)) (box r t) f ≤ 1) :
    ∃ v, COn 2 v (room r t 2) ∧ late r (room r t 2) v ∧
      EqOn (residual q v) f (room r t 2) ∧
      wn (wt (feeM M)) (room r t 2) (first v) ≤ cost M ∧
      wn (wt (feeM M)) (room r t 2) (princWP q.wp v) ≤ cost M := by
  have hb' := hb.trans interior_subset
  obtain ⟨v, hv, hd⟩ := solve hq hrt hr hs hf hb'
  obtain ⟨b, hbr, he⟩ := early_zero hq hrt hf hb hv hd
  have hz (y) : first v (X.cons r y) = 0 :=
    he (by change X.cons r y 0 ∈ Icc r b; simpa using hbr.1.le)
  have hL := periodic hq hrt hs hf hb' hv hz hn
  have hm0 := zero_le_one.trans hq.one
  refine ⟨v, (fun x hx => hv.smooth x hx.1), ⟨b, hbr.1, ?_⟩,
    (box_res hf hb' hv).mono cube_room, ?_, ?_⟩
  · intro x hx hle
    exact congrFun (he ⟨hx.1.1, hle⟩) none
  · have hc : ContinuousOn (first v) (closure (box r t)) := fun x hx =>
      (first_reg (n := 1) (hv.smooth x (clos hx))).continuousAt.continuousWithinAt
    exact ((ewCharge _ area).restrict hc cube_room).trans
      (hL.trans (le_add_of_nonneg_right (by positivity)))
  · refine (princ hq hf hb' hv _).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hL hm0) hn).trans ?_)
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end Ambient

section Locality
variable {W : Set Space} {p q : Eqn} {r t : ℝ} {u : TenF}
  (hw : Energy.Window (Icc r t) W) (hrt : r < t) (hu : COn 2 u (closure W))
include hw hrt hu

lemma start_late (hl : late r (closure W) u) : Start r W u := by
  obtain ⟨b, hb, hl⟩ := hl
  have hd := closure_regular hw hrt
  refine ⟨hu, fun x hx he => ?_⟩
  have hs := (first_reg (n := 1) (hu x hx)).continuousAt
  by_contra hn
  obtain ⟨y, ⟨hy, hf⟩, hi⟩ := mem_closure_iff_nhds.mp (hd.symm ▸ hx)
    _ (inter_mem ((continuous_apply 0).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (he.trans_lt hb))) (hs.eventually_ne hn))
  have hz : u =ᶠ[𝓝 y] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hy)]
      with z hz hle using hl z (subset_closure hz) hle.le
  exact hf ((first_congr hz).trans (first_zero y))

/-- Changing coefficients off support doesn't affect the wave on a window.
Work first in the interior, using openness of coefficient disagreement. -/
lemma change_residual (hp : ContinuousOn p (closure W)) (hq : ContinuousOn q (closure W))
    (he : ∀ x ∈ W, u x ≠ 0 → p x = q x) :
    EqOn (residual p u) (residual q u) (closure W) := by
  refine EqOn.of_subset_closure ?_ (residual_cts isClosed_closure hu hp)
    (residual_cts isClosed_closure hu hq) (interior_subset.trans subset_closure)
    (closure_regular hw hrt).ge
  intro x hx
  by_cases hn : p x = q x
  · rw [residual, residual, hn]
  have hw := mem_interior_iff_mem_nhds.mp hx
  have hc := mem_of_superset hw subset_closure
  have hz : u =ᶠ[𝓝 x] 0 := by
    filter_upwards [hw, (hp.prodMk hq).continuousAt hc |>.eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with y hy h
    exact not_not.mp (fun hn => h (he y hy hn))
  rw [residual_congr _ hz, residual_congr _ hz, residual_zero, residual_zero]

end Locality

/-! ## Surgery: obstruction contradicts mending -/

open Ambient

namespace Mend

variable {p q : Eqn} {b g : TenF} {d s : Frozen} {ps : Finset Train.Packet}
  {W : Set Space} {k H M r t : ℝ} (h : Packing k H M r t W p q b g d s ps)
include h

lemma ok : DeskOK p r t W (wt (feeM M)) :=
  ⟨h.frame.duration, h.opening, h.finite,
   ewCharge _ (area_of_window h.opening.window)⟩

/-- Weighted approximate inverse, second step: correct by mending.
The correction `y` is supplied with agreement properties; we check the
residual estimate for the special operator `p` by locality and by
restricting from the closure (no need to discuss lateral boundary measure). -/
lemma correction {f : TenF} (hf : Cpt f) (hs : tsupport f ⊆ interior W)
    (hn : wn (wt (feeM M)) W f ≤ 1)
    (hcan : Train.CanMend k H) (hm : feeM M ≤ H) (hc : Ambient.cost M ≤ H) :
    ∃ v y, Start r W v ∧ Start r W y ∧
      wn (wt (feeM M)) W (first v) ≤ Ambient.cost M ∧
      wn (wt (feeM M)) W (first y) ≤ k ∧
      wn (wt (feeM M)) W (residual p y + (residual p v - f)) ≤ 1/10 := by
  have h0 := ok h
  have hb := h.frame.area.trans room_mono
  have bx := subset_closure.trans (hb.trans cube_room)
  have hn' : wn (wt (feeM M)) (Ambient.box r t) f ≤ 1 :=
    (source_norm (hs.trans interior_subset) bx _).trans_le hn
  obtain ⟨v, hv, hl, he, hL, hP⟩ := parametrices h.ambient h0.lt h.reg h.spatial hf
    (hs.trans (interior_mono bx)) hn'
  have hv' : COn 2 v (closure W) := fun x hx => hv x (hb hx)
  have xv : Start r W v := by
    obtain ⟨a, ha, hl⟩ := hl
    exact start_late h.opening.window h0.lt hv' ⟨a, ha, fun _ hx => hl _ (hb hx)⟩
  have herr := (xv.res h0.cts).sub (xv.res (h.ambient.cts.mono (subset_univ _)))
  obtain ⟨y, hy, hyL, hyS, hyB, hyE⟩ := hcan h.frame ⟨(fee_pos h.ambient.one).le, hm⟩
    hv hl (hL.trans hc) (hP.trans hc) herr (h.diff v) (h.away v)
  have xy := start_late h.opening.window h0.lt hy hyL
  have hyx : EqOn (s.linF g y) (residual p y) (closure W) := by
    have hp (x) (hx : x ∈ W) (hn : y x ≠ 0) : p x = s.eWave g x := by
      obtain ⟨v, hv, hx'⟩ := hyS _ (subset_closure hx) hn
      exact h.family x (subset_closure hx) _ hv hx'
    intro x hx
    rw [← h.residual_model x hx y (hy _ hx)]
    exact (change_residual h.opening.window h0.lt hy h0.cts h.family_cts hp hx).symm
  refine ⟨v, y, xv, xy, ?_, ?_, ?_⟩
  · have hr : IsClosed (room r t 2) := (isClosed_Icc.preimage (continuous_apply _)).inter
      (Cyl.tube_closed _)
    have hc := ewCharge (feeM M) (W := room r t 2)
      ⟨hr.measurableSet, Ambient.area.compact.of_isClosed_subset
        isClosed_closure (closure_mono cube_room)⟩
    refine (hc.restrict ?_ (subset_closure.trans hb)).trans hL
    rw [hr.closure_eq]
    exact fun x hx => (first_reg (n := 1) (hv x hx)).continuousAt.continuousWithinAt
  · refine (h0.charge.close.restrict ?_ subset_closure).trans hyB
    simpa only [closure_closure] using xy.fst
  · refine (h0.charge.close.restrict ?_ subset_closure).trans ?_
    · rw [closure_closure]
      exact (xy.res h0.cts).add ((xv.res h0.cts).sub hf.smooth.continuous.continuousOn)
    · change wn (wt (feeM M)) _ _ ≤ _ at hyE
      refine Eq.trans_le (wn_congr isClosed_closure.measurableSet ?_) hyE
      intro x hx
      simp only [Pi.add_apply, Pi.sub_apply, hyx hx, he (hb hx)]

lemma epsilon (hcan : Train.CanMend k H) (hm : feeM M ≤ H) (hc : Ambient.cost M ≤ H)
    {φ : Functional} {ε : ℝ} (hφ : Dual p r W (wt (feeM M)) ε φ) :
    4/10 ≤ |ε| * (Ambient.cost M + k) := by
  obtain ⟨f, hf, hs, hn, ha⟩ := hφ.attest
  obtain ⟨v, y, xv, xy, hv, hy, he⟩ := correction h hf hs hn hcan hm hc
  have hp := (ok h).cts
  have hh := (hφ.bound _ ((xy.res hp).add
    ((xv.res hp).sub hf.smooth.continuous.continuousOn))).trans he
  rw [map_add, map_sub] at hh
  rw [mul_add]
  have h1 : φ (residual p v) ≤ |ε| * Ambient.cost M :=
    (abs_le.mp (hφ.wave v xv)).2.trans (mul_le_mul (le_abs_self _) hv (wn_nn ..) (abs_nonneg _))
  have h2 : φ (residual p y) ≤ |ε| * k :=
    (abs_le.mp (hφ.wave y xy)).2.trans (mul_le_mul (le_abs_self _) hy (wn_nn ..) (abs_nonneg _))
  linear_combination h1 + h2 + ha + (abs_le.mp hh).1

end Mend

variable {K : Scale} {a : ℋ Eqn} {r t : ℋ ℝ} {W S : ℋ (Set Space)} {u : ℋ TenF}

/-- Local polynomial retarded gain with support restriction `S`,
for durations up to order log(K). -/
public lemma mend (h : Parcel K a r t W S) (ha : Ev (ContinuousOn a (closure W)))
    {R : ℝ} (ht : Ev (t ≤ r + R * Real.log K.val))
    (hu : Ev (Start r W u)) (hs : Ev (∀ x ∈ W, u x ≠ 0 → x ∈ S)) :
    Loss K (sqOn W (first u)) (sqOn W (residual a u)) := by
  obtain ⟨M, H, hH, hcan, h⟩ := h
  obtain ⟨p, h⟩ := Ev.exists_iff.mp h
  let d := feeM M
  have hd : 0 < d := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h.exists
    exact fee_pos h.ambient.one
  have hp : Ev (DeskOK p r t W (wt d)) := by
    evt [h] with h
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h
    exact Mend.ok h
  have good : ¬ Failure K p r W (wt d) := by
    rintro ⟨ε, φ, he, hφ⟩
    have hlo : Ev (4/10 ≤ |ε| * (Ambient.cost M + K.val)) := by
      evt [h, hcan, hH d, hH (Ambient.cost M), hφ] with h hc hd hm hφ
      obtain ⟨_, _, _, _, _, _, _, h⟩ := h
      exact Mend.epsilon h hc hd hm hφ
    dominance
  have hab : Ev (0 < Real.exp (-d*t) ∧ 0 ≤ Real.exp (-d*r) ∧
      ∀ x ∈ W, Real.exp (-d*t) ≤ wt d x ∧ wt d x ≤ Real.exp (-d*r)) := by
    evt [hp] with hp
    refine ⟨Real.exp_pos _, (Real.exp_pos _).le, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hp.opening.window.sub hx
    have he := neg_nonpos.mpr hd.le
    exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h2 he),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 he)⟩
  have hi : Ev (‖Real.exp (-d*r) / Real.exp (-d*t)‖ ≤ K.val ^ (R*d)) := by
    evt [ht] with ht
    rw [← Real.exp_sub, Real.rpow_def_of_pos K.pos, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    linear_combination d * ht
  have he := wins hp hab (by dominance only [hi]) good hu
  apply Loss.congr he (Ev.all rfl)
  evt [h, hp, ha, hu, hs] with h hp ha hu hs
  obtain ⟨_, _, _, _, _, _, he, _⟩ := h
  have he' := change_residual hp.opening.window hp.lt hu.reg ha hp.cts
    (fun x hx hn => he ⟨subset_closure hx, hs x hx hn⟩)
  exact setIntegral_congr_fun hp.charge.meas
    (fun x hx => by simp only [he' (subset_closure hx)])

/-! ## From patches to the whole period -/

/-- A local gain criterion at a point of a time slice.
For a sufficiently close standard lead `r` and a short duration,
retarded gain holds locally on any opening in this patch. -/
@[expose] public def Patch (K : Scale) (s : Stage) (a : ℋ Eqn) (z : Space) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (t : ℋ ℝ),
    0 ≤ r → (r = 0 ∨ r < z 0) → z 0 - δ < r → Ev (r < t ∧ t < z 0 + δ) →
    ∀ W : ℋ (Set Space), Ev (Opening r t W a) →
      Ev (closure W ⊆ s.D ∩ Metric.closedBall z δ) →
      ∀ u : ℋ TenF, Ev (Start r W u) →
        Loss K (sqOn W (first u)) (sqOn W (residual a u))

variable {s : Stage}

def strip (s : Stage) (r t : ℝ) := spaceTime s.slice (Icc r t)

/-- The local gain assembles over finite covers. -/
def PiecePay (K : Scale) (s : Stage) (a : ℋ Eqn) (r t : ℋ ℝ)
    (V : Set Space) : Prop :=
  ∀ u : ℋ TenF, Trial s a r t u →
    Ev (∀ x ∈ s.slab {r}, first u x = 0) →
    Loss K (sqOn (strip s r t ∩ V) (first u)) (bulk s r t (residual a u))

namespace PiecePay
variable {U V : Set Space}

lemma mono (h : PiecePay K s a r t V) (hs : U ⊆ V) : PiecePay K s a r t U := by
  intro u hu hz
  refine Loss.trans (loss_le ?_) (h u hu hz)
  evt [hu.int_first] with hi
  exact ⟨sqOn_nonneg .., sqOn_mono (inter_subset_inter_right _ hs)
    (hi.mono_set inter_subset_left)⟩

lemma empty (he : Ev (strip s r t ∩ V = ∅)) : PiecePay K s a r t V := by
  intro u hu hz
  apply loss_le
  evt [he] with he
  refine ⟨sqOn_nonneg .., ?_⟩
  simpa [he, sqOn] using bulk_nonneg s r t (residual a u)

lemma union (h : PiecePay K s a r t U) (g : PiecePay K s a r t V) :
    PiecePay K s a r t (U ∪ V) := by
  intro u hu hz
  refine Loss.join (h u hu hz) (g u hu hz) ?_
  evt [hu.int_first] with hi
  refine ⟨sqOn_nonneg .., ?_⟩
  unfold sqOn strip
  rw [inter_union_distrib_left,
    ← integral_add_measure (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left)]
  exact integral_mono_measure (Measure.restrict_union_le _ _)
    (.of_forall fun _ => sq_nonneg _)
    (Integrable.add_measure (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left))

lemma via (hin : Ev (strip s r t ∩ V ⊆ W))
    (hout : Ev (W ⊆ strip s r t))
    (hg : ∀ u : ℋ TenF, Ev (Start r W u) →
      Loss K (sqOn W (first u)) (sqOn W (residual a u))) : PiecePay K s a r t V := by
  intro u hu hz
  have hs : Ev (Start r W u) := by
    evt [hout, hu.reg, hz] with h hr hz
    have hs := (closure_mono h).trans (space_closed hu.stage)
    exact ⟨fun _ hx => hr _ (hs hx), fun _ hx he => hz _ ⟨(hs hx).1, he⟩⟩
  refine Loss.trans (loss_le ?_) ((Loss.trans (hg u hs)) (loss_le ?_))
  · evt [hin, hout, hu.int_first] with hi ho hn
    exact ⟨sqOn_nonneg .., sqOn_mono hi (hn.mono_set ho)⟩
  · evt [hout, hu.int] with ho hn
    exact ⟨sqOn_nonneg .., sqOn_mono ho hn⟩

end PiecePay

def lens (s : Stage) (r t : ℝ) (z : Space) (R c : ℝ) :=
  strip s r t ∩ cone r t (X.tail z) R c

lemma lens_open {a : Eqn} {r t M c : ℝ} (h : Invoice s a M)
    (hspeed : ∀ x ∈ s.D, ∀ v, Timelike (a.wp x).metric dtCov v →
      ‖X.tail v‖ ≤ c * v 0)
    (hrt : r < t) (z R) : Opening r t (lens s r t z R c) a := by
  let C := cone r t (X.tail z) R c
  have hw : Energy.Window (Icc r t) C := by
    rw [← uIcc_of_le hrt.le]
    exact cone_window
  have hw' := space_window (r := r) (t := t) h.stage
  refine ⟨hw'.inter (fun x hx => nhdsWithin_mono x hw'.sub (hw.nhds x hx.2)), ?_⟩
  intro x hx hn v hv
  have hx' : x ∈ closure (strip s r t) :=
    closure_mono inter_subset_left hx
  by_cases hm : x ∈ strip s r t
  · have hxm := space_closed h.stage hx'
    filter_upwards [self_mem_nhdsWithin] with t ht htx
    exact hn ⟨hm, cone_ray (.inl ⟨hrt.le, rfl⟩) (le_of_lt ht)
      ((uIcc_of_le hrt.le).symm ▸ hxm.2) (hspeed x hxm.1 v hv) htx.2⟩
  · filter_upwards [space_escapes h.stage h.barrier x hx' hm v hv] with _ hh
    exact fun hx => hh hx.1

/-- In short steps around `z`, the lens of radius `δ` is trapped
between a fixed neighborhood and the closed ball (within the strip). -/
lemma sandwich (hs : s.Valid) {z : Space} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 z, ∀ᶠ r in 𝓝 (z 0), z 0 - δ < r ∧ ∀ t > r, t < z 0 + δ →
      strip s r t ∩ U ⊆ lens s r t z δ c ∧
      closure (lens s r t z δ c) ⊆ s.D ∩ Metric.closedBall z δ := by
  have f : Continuous fun p : Space × ℝ =>
      ‖X.tail p.1 - X.tail z‖ + c * |p.1 0 - p.2| := by fun_prop
  obtain ⟨U, hu, V, hv, h⟩ := mem_nhds_prod_iff.mp
    ((f.continuousAt (x := (z, z 0))).preimage_mem_nhds (t := Iio δ) (Iio_mem_nhds (by simpa)))
  refine ⟨U, hu, ?_⟩
  filter_upwards [hv, lt_mem_nhds (sub_lt_self (z 0) hδ)] with r hr hr'
  refine ⟨hr', fun t hrt ht => ⟨fun x hx => ⟨hx.1, ?_, @h (x, r) ⟨hx.2, hr⟩⟩, fun x hx => ?_⟩⟩
  · rw [uIcc_of_le hrt.le]
    exact (spaceTime_subset _ _ hx.1).2
  · -- Closure stays in the ball.
    have hm := space_closed hs (closure_mono inter_subset_left hx)
    have hd := (cone_closure_bound (closure_mono inter_subset_right hx)).2
    refine ⟨hm.1, Metric.mem_closedBall.mpr ?_⟩
    rw [cone_dist, max_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, (le_add_of_nonneg_right (mul_nonneg hc (abs_nonneg _))).trans hd⟩
    · linear_combination hr'.le + hm.2.1
    · linear_combination hm.2.2 + ht.le

namespace Routes

variable {c : Source.Config} {j : Job c} (h : Route j K a)
include h

lemma lenses :
    ∃ v : ℝ, 0 ≤ v ∧ Ev (∀ r t : ℝ, r < t → ∀ z R,
      Opening r t (lens j.base.toStage r t z R v) a) := by
  obtain ⟨N, hN, hb⟩ := ordinary_M (D := j.D.wedge)
    (P := fun x N => ‖a.wp x‖ ≤ N)
    (Ev.all (fun _ _ _ h h' => h'.trans h)) (by
      intro x hx
      obtain ⟨e, _, hc⟩ := h.compact x hx
      exact ⟨‖e‖+1, (hc.post continuous_norm.continuousAt).ev
        (Iic_mem_nhds (lt_add_one _))⟩)
  obtain ⟨_, _, hi⟩ := h.charged
  refine ⟨3*N, mul_nonneg (by norm_num) (zero_le_one.trans hN), ?_⟩
  evt [hi, hb] with hi hb
  exact fun _ _ => lens_open hi (fun x hx _ =>
    speed_timelike (hi.reg.good _ hx) hN (hb _ hx))

/-- Local estimates around the slice of time `q` give an estimate over
the period slab, for lead close-enough to `q` and end infinitesimally
near `q`. We induct on compact covers. In the local step on that slice
use a cone window (`sandwich`);
off it the estimate is vacuous (disjoint time neighborhoods). -/
lemma cover {q : ℝ} (hc : Cv t q)
    (hp : ∀ z ∈ j.D.wedge, z 0 = q → Patch K j.base.toStage a z) :
    ∀ᶠ r in 𝓝 q, 0 ≤ r → (r = 0 ∨ r < q) → Ev (r < t) →
      PiecePay K j.base.toStage a r t (j.base.slab (Icc 0 j.root.L)) := by
  let s := j.base.toStage
  have hs : s.Valid := h.charged.stage
  obtain ⟨v, hv, hl⟩ := lenses h
  refine (hs.compact_slab (isCompact_Icc (a := 0) (b := j.root.L))).induction_on
    (p := fun V => ∀ᶠ r in 𝓝 q, 0 ≤ r → (r = 0 ∨ r < q) → Ev (r < t) →
      PiecePay K s a r t V) ?_ ?_ ?_ ?_
  · exact .of_forall fun _ _ _ _ => .empty (Ev.all (inter_empty _))
  · exact fun _ _ hm ih => ih.mono fun _ ih hr ho ht => (ih hr ho ht).mono hm
  · exact fun _ _ h g => h.mp (g.mono fun _ g h hr ho ht => (h hr ho ht).union (g hr ho ht))
  · intro z hz
    by_cases ht : z 0 = q
    · obtain ⟨δ, hδ, hpatch⟩ := hp z hz.1 ht
      subst q
      obtain ⟨U, hu, hh⟩ := sandwich hs (z := z) hv hδ
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hu, hh.mono fun r hh hr ho ht => ?_⟩
      have ht' := ht.and (hc.ev (Iio_mem_nhds (lt_add_of_pos_right (z 0) hδ)))
      have hx := ht'.mono fun h => hh.2 _ h.1 h.2
      refine PiecePay.via (hx.mono And.left) (Ev.all (fun hx => hx.1))
        (hpatch r t hr ho hh.1 ht' _ ?_ (hx.mono And.right))
      evt [hl, ht] with hl ht
      exact hl _ _ ht _ _
    · obtain ⟨U, hu, V, hv, hd⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr ht)
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := (nhds_basis_Ioo _).mem_iff.mp hv
      have hn := (continuous_apply 0).continuousAt.preimage_mem_nhds hu
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hn, ?_⟩
      filter_upwards [lt_mem_nhds hx] with r hr _ _ _
      apply PiecePay.empty
      evt [hc.ev (Iio_mem_nhds hy)] with ht
      exact eq_empty_iff_forall_notMem.mpr fun _ hw => disjoint_left.mp hd hw.2
        (hxy (Icc_subset_Ioo hr ht (spaceTime_subset _ _ hw.1).2))

end Routes

/-- Supply the node patches; all other patches and the long strip
come from surgery. -/
@[expose] public def Nodes {c : Source.Config} (j : Job c) (K : Scale) (a : ℋ Eqn) : Prop :=
  ∀ z ∈ j.nodes, z 0 ∈ Icc 0 j.root.L →
    Earlier K j.base.toStage a (z 0) → Patch K j.base.toStage a z

lemma paid_refl (he : Ev (r = t)) : Paid K s a r t S := by
  intro u _ _ _
  apply loss_le
  evt [he] with he
  have hm : volume.restrict (spaceTime s.slice (Icc r t)) = 0 := by
    rw [Measure.restrict_eq_zero]
    apply measure_mono_null _ (ae_iff.mp (ae_ne_time t))
    intro x hx
    have hi := (spaceTime_subset _ _ hx).2
    simpa using (show x 0 = t by rw [he] at hi; exact le_antisymm hi.2 hi.1)
  simp [bulk, sqOn, hm]

namespace Routes

variable {c : Source.Config} {j : Job c} (h : Route j K a)
include h

lemma regular {z : Space} (hz : z ∈ j.D.wedge) (hn : z ∉ j.nodes) :
    Patch K j.base.toStage a z := by
  obtain ⟨δ, hδ, hp⟩ := h.patch z hz hn
  refine ⟨δ, hδ, fun r t _ _ hr ht W ho hw u hu => ?_⟩
  have parcel := hp r t (ht.mono fun ht => ⟨hr, ht⟩) W ho hw
  refine mend parcel ?_ (R := 1) ?_ hu (Ev.all ?_)
  · evt [hw, h.charged.cts] with hw hc
    exact hc.mono (hw.trans inter_subset_left)
  · evt [ht, K.large (Real.exp (δ+δ))] with ht hk
    have := (Real.le_log_iff_exp_le K.pos).mpr hk
    linear_combination hr.le + ht.2.le + this
  · exact fun _ _ _ => trivial

lemma paid_step (hn : Nodes j K a) {q : ℝ} (hq : q ∈ Icc 0 j.root.L)
    (he : Earlier K j.base.toStage a q) (ht : Ev (t ∈ Icc 0 j.root.L)) (hc : Cv t q) :
    ∃ r ∈ Icc 0 j.root.L, (r = 0 ∨ r < q) ∧ Paid K j.base.toStage a r t univ := by
  have hp : ∀ z ∈ j.D.wedge, z 0 = q → Patch K j.base.toStage a z := by
    intro z hz hq'
    subst q
    by_cases e : z ∈ j.nodes
    · exact hn _ e hq he
    exact regular h hz e
  have hg : q ∈ closure {r | 0 ≤ r ∧ r ≤ q ∧ (r = 0 ∨ r < q)} := by
    rcases hq.1.eq_or_lt with e|e
    · exact subset_closure ⟨hq.1, le_rfl, .inl e.symm⟩
    refine closure_mono (s := Ico 0 q) ?_ ?_
    · exact fun _ h => ⟨h.1, h.2.le, .inr h.2⟩
    rw [closure_Ico e.ne]
    exact ⟨e.le, le_rfl⟩
  obtain ⟨r, hp, hr, hrq, ho⟩ := mem_closure_iff_nhds.mp hg _ (cover h hc hp)
  have hrt : Ev (r ≤ t) := by
    rcases ho with e|e
    · rw [e]; exact ht.mono And.left
    exact hc.ev (Ici_mem_nhds e)
  refine ⟨r, ⟨hr, hrq.trans hq.2⟩, ho, ?_⟩
  by_cases e : Ev (r = t)
  · exact paid_refl e
  have htd : Ev (r < t) := by
    evt [hrt, Ev.not_iff.mpr e] with hrt he
    exact hrt.lt_of_ne he
  intro u hu _ hz
  have hs := hp hr ho htd u
    ⟨h.charged.stage, hrt, h.charged.cts, hu⟩ hz
  refine Loss.congr hs ?_ (Ev.all rfl)
  evt [ht] with ht
  unfold strip
  rw [inter_eq_left.mpr ((spaceTime_subset _ _).trans
    (slab_mono (Icc_subset_Icc hr ht.2)))]
  rfl

/-- Gain both estimates once the patch criterion at nodes is proved. -/
public lemma close (hn : Nodes j K a) : BothGains j K a := by
  have hs := run_period h.charged (fun _ hq he _ => paid_step h hn hq he)
  refine ⟨fun _ _ => period_gain h.charged h.periodic hs, ?_⟩
  obtain ⟨w, hw, hp⟩ := h.long
  refine ⟨w, hw, fun R r t hrt ht => Paid.gain ?_ h.charged (Ev.all (le_refl r)) hrt⟩
  by_cases e : Ev (r = t)
  · exact paid_refl e
  have hl : Ev (r < t) := by
    evt [hrt, Ev.not_iff.mpr e] with hrt he
    exact hrt.lt_of_ne he
  have hcl := h.charged.stage
  intro u hu hs hz
  apply mend (hp r t hl) _ ht
  · evt [hu, hz] with hu hz
    exact ⟨fun _ hx => hu _ (space_closed hcl hx),
      fun _ hx he => hz _ ⟨(space_closed hcl hx).1, he⟩⟩
  · exact hs.mono fun hs x hx => hs x (spaceTime_subset _ _ hx)
  · exact h.charged.cts.mono fun hc => hc.mono ((space_closed hcl).trans (fun _ h => h.1))

end Routes

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded
