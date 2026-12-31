module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Fold estimates and alignment of longitudinal shifts

In particular:

* The sharp sizes of the horizontal and vertical stretches
  are stable on each residual ball.
* Longitudinal alignment with jet bounds: see the general `Align` results here.
* The sharp distance after folding, at any two places joined by a
  sufficiently short vertical and arbitrary horizontal shift.
* Lifting a point (and even an analytic disc) in the narrowest
  transverse width.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic.Wind
open Set Filter Metric Topology
open scoped FastCol

section Alignment

/-!
## Aligning shifts through variable stretch

Solve `f(x + d v) - f(x) = t` when the `v` derivative `g` is large,
with relative jet controlled on residual balls. `d` has jet
of amplitude `‖g x‖⁻¹` at sharp unit width, on all variables
(including the parameter `t`). In spatial variables there is a
factor `t`, factored out to get `ease`; see the Lipschitz
consequence `lip_adjust`.

Factor the LHS as `d * avg(x, d)`. Then all positive-derivative
losses of `f` beyond its vertical derivative are irrelevant.
-/

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

local macro "J " : term => `(JetBound (Set.ofPred fun v => ‖v‖ ≤ 1))
local macro "D" : term => `((Set.ofPred fun t : 𝓡 => ‖t‖ < 1))

omit [Scale] [NormedSpace 𝓡 X] [Model X X₀] in
theorem residual_open {U : Set X} (h : ∀ x ∈ U, ∀ y, ‖y - x‖ < 1 → y ∈ U) : IsOpen U :=
  Metric.isOpen_iff.mpr fun x hx => ⟨1, one_pos, fun y hy =>
    h x hx y (by rwa [← dist_eq_norm])⟩

private theorem open_D : IsOpen D := isOpen_lt continuous_norm continuous_const

omit [Model X X₀] in
theorem residual_segment {x y : X} (hy : ‖y - x‖ < 1) {s : 𝓡} (hs : s ∈ Icc 0 1) :
    ‖x + s • (y - x) - x‖ < 1 :=
  mem_ball_iff_norm.mp (seg_ball (mem_ball_iff_norm.mpr hy) hs)

/-- Sharp amplitude constant on residual balls, by relative jet control. -/
theorem residual_stable [ModelVectorSpace X X₀] {U : Set X} {F : X → 𝓡} {x y : X}
    (hr : ∀ x ∈ U, ∀ y, ‖y - x‖ < 1 → y ∈ U) (hf : RegularOn F U)
    (hj : ∀ x ∈ U, J F x ‖F x‖) (hx : x ∈ U) (hy : ‖y - x‖ < 1) :
    ‖F y‖ = ‖F x‖ :=
  let hm t ht := hr x hx _ (residual_segment hy (s := t) ht)
  (chord_stable hf (residual_open hr) hm fun t ht _ hB _ hb =>
    (((hj _ (hm t ht)).mono hb).unit_dirDerivWithin _).norm.trans_lt
      (mul_lt_of_lt_one_left hB hy)).1

/-- Vertical alignment hypotheses. -/
structure Align (U : Set X) (v : X) (f : X → 𝓡) : Prop where
  close : ∀ x ∈ U, ∀ y, ‖y - x‖ < 1 → y ∈ U
  unit : ‖v‖ ≤ 1
  reg : RegularOn f U
  fast : ∀ x ∈ U, 1 ≤ ‖dirDerivWithin univ v f x‖
  jet : ∀ x ∈ U, J (dirDerivWithin univ v f) x ‖dirDerivWithin univ v f x‖

/-- Input adjustment for an output shift through `f`. See `Align.works`. -/
def adjust (v : X) (f : X → 𝓡) (x : X) (t : 𝓡) : 𝓡 :=
  Classical.epsilon fun d => ‖d‖ < 1 ∧ f (x + d • v) - f x = t

namespace Align
variable {U : Set X} {v : X} {f : X → 𝓡} {x y : X} {d t : 𝓡}
    (h : Align U v f)

-- Explicit parameter h keeps v/f/U inferred consistently.
/-- Gap, before solving for the adjustment. -/
def gap (_ : Align U v f) (p : X × 𝓡) := f (p.1 + p.2 • v) - f p.1

local macro "g" : term => `(dirDerivWithin univ v f)

include h

theorem isOpen : IsOpen U := residual_open h.close

theorem pos (hx : x ∈ U) : 0 < ‖g x‖ := one_pos.trans_le (h.fast _ hx)

theorem ne (hx : x ∈ U) : g x ≠ 0 := norm_pos_iff.mp (h.pos hx)

theorem slide_near (x) (hd : ‖d‖ < 1) : ‖x + d • v - x‖ < 1 :=
  mem_ball_iff_norm.mp (step_ball_small one_pos h.unit hd)

theorem slide (hx : x ∈ U) (hd : ‖d‖ < 1) : x + d • v ∈ U :=
  h.close _ hx _ (h.slide_near x hd)

theorem reg_g : RegularOn g U :=
  h.reg.cds_univ h.isOpen [v]

variable [ModelVectorSpace X X₀]

theorem stable (hx : x ∈ U) (hy : ‖y - x‖ < 1) : ‖g y‖ = ‖g x‖ :=
  residual_stable h.close h.reg_g h.jet hx hy

theorem reg_gap : RegularOn h.gap (U ×ˢ D) :=
  (h.reg.comp (by fun_prop) (fun _ hp => h.slide hp.1 hp.2)).sub
    h.reg.liftLeft

omit [ModelVectorSpace X X₀] in
private theorem segment (hd : ‖d‖ < 1) {s : 𝓡} (hs : s ∈ uIcc 0 1) (x) :
    ‖x + s • d • v - x‖ < 1 := by
  rw [uIcc_of_le zero_le_one] at hs
  simpa using residual_segment (h.slide_near x hd) hs

/-- The average vertical derivative. -/
def avg (_ : Align U v f) (p : X × 𝓡) := intervalIntegral 0 1 fun s => g (p.1 + s • p.2 • v)

private theorem avg_reg_aux : RegularOn (fun z => g (z.1.1 + z.2 • z.1.2 • v))
    ((U ×ˢ D) ×ˢ uIcc (0 : 𝓡) 1) :=
  h.reg_g.comp (by fun_prop) (fun _ hz => h.close _ hz.1.1 _ (h.segment hz.1.2 hz.2 _))

omit [ModelVectorSpace X X₀] in
theorem avg_zero (x) : h.avg (x, 0) = g x := by simp [avg]

theorem factor (hx : x ∈ U) (hd : ‖d‖ < 1) :
    h.gap (x, d) = d * h.avg (x, d) := by
  have hm s (hs : s ∈ uIcc (0 : 𝓡) 1) := h.close _ hx _ (h.segment hd hs x)
  have hn := h.avg_reg_aux.ni.holdLeft (x := (x, d)) ⟨hx, hd⟩
  dsimp only at hn
  change f (x + d • v) - f x = d • intervalIntegral 0 1 (fun s => g (x + s • d • v))
  rw [← intervalIntegral_dirDerivWithin_segment h.reg.ni h.reg.diff
    (fun _ => hm _), ← intervalIntegral_smul hn d]
  apply intervalIntegral_congr
  intro s hs
  beta_reduce
  rw [dirDerivWithin_smul_dir, dirDerivWithin, fderivWithin_of_mem_nhds (h.isOpen.mem_nhds (hm s hs)),
      dirDerivWithin, fderivWithin_univ]

variable [FiniteDimensional 𝓡 X]

theorem avg_reg : RegularOn h.avg (U ×ˢ D) :=
  h.avg_reg_aux.intervalIntegral_const_open (h.isOpen.prod open_D)

/-- Averaging preserves the jet bound, jointly even in the slide size. -/
theorem avg_jet (hx : x ∈ U) (hd : ‖d‖ < 1) : J h.avg (x, d) ‖g x‖ := by
  rw [show ‖g x‖ = ‖(1 : 𝓡) - 0‖ * ‖g x‖ by simp]
  apply JetBound.ci (x := (x, d)) h.avg_reg_aux (h.isOpen.prod open_D) ⟨hx, hd⟩
  intro s hs
  have hj := varJet (x, d)
  rw [← h.stable hx (h.segment hd hs x)]
  exact (hj.fst.add_same ((JetBound.const_of (col_unit_le' hs)).smul_one_left
    ((hj.snd.cjet hd.le).smul_one_left (JetBound.const_of h.unit))).toOffset).feed
      (h.jet _ (h.close _ hx _ (h.segment hd hs x)))

theorem avg_near (hx : x ∈ U) (hd : ‖d‖ < 1) :
    ‖h.avg (x, d) - g x‖ < ‖g x‖ := by
  rw [← h.avg_zero x]
  have hr := h.avg_reg.holdLeft hx
  refine (hr.lip_unit open_D (fun t ht => ?_) (fun z hz =>
    (CJetOffset.const_unit x |>.prod_same (varJet z)).feed (h.avg_jet hx hz))).trans_lt ?_
  · have H := residual_segment (x := 0) (y := d) (by simpa) ht
    simpa only [mem_ofPred_eq, sub_zero] using H
  · rw [sub_zero, h.avg_zero]
    exact mul_lt_of_lt_one_left (h.pos hx) hd

theorem norm_avg (hx : x ∈ U) (hd : ‖d‖ < 1) :
    ‖h.avg (x, d)‖ = ‖g x‖ :=
  um_eq_of_near (h.avg_near hx hd)

theorem avg_ne (hx : x ∈ U) (hd : ‖d‖ < 1) : h.avg (x, d) ≠ 0 :=
  norm_pos_iff.mp ((h.pos hx).trans_eq (h.norm_avg hx hd).symm)

theorem norm_gap (hx : x ∈ U) (hd : ‖d‖ < 1) :
    ‖h.gap (x, d)‖ = ‖d‖ * ‖g x‖ := by
  rw [h.factor hx hd, norm_mul, h.norm_avg hx hd]

theorem jet_gap (hx : x ∈ U) (hd : ‖d‖ < 1) : J h.gap (x, d) ‖g x‖ := by
  refine (((varJet (x, d)).snd.cjet hd.le).mul_one_left (h.avg_jet hx hd)).congr ?_
  filter_upwards [(h.isOpen.prod open_D).mem_nhds
    (show (x, d) ∈ U ×ˢ D from ⟨hx, hd⟩)] with z hz
  exact h.factor hz.1 hz.2

theorem gap_inj (hx : x ∈ U) {e} (hd : ‖d‖ < 1) (he : ‖e‖ < 1)
    (eq : h.gap (x, d) = h.gap (x, e)) : d = e := by
  have hz := um_sub_lt he hd
  have h0 : h.gap (x + d • v, e - d) = 0 := by
    have eq' : f (x + d • v) = f (x + e • v) := sub_left_inj.mp eq
    dsimp only [gap]
    rw [sub_smul, ← add_sub_assoc, add_right_comm x, add_sub_cancel_right, eq', sub_self]
  rw [h.factor (h.slide hx hd) hz] at h0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (h.avg_ne (h.slide hx hd) hz))).symm

/-! For near internality, solve the scalar fixed point
`u = g(x) / avg(x, t * u/g(x))`
on `[0, 2]`, getting `d = t * u/g(x)`. -/

section solve
local macro "K" : term => `(Icc (0 : 𝓡) 2)

omit h [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
private theorem fixed {F : X × 𝓡 → 𝓡} (hF : NearlyInternalOn F (U ×ˢ K)) (hm : MapsTo F (U ×ˢ K) K)
    (hu : ∀ x ∈ U, ∀ y ∈ K, ∀ z ∈ K, y = F (x, y) → z = F (x, z) → y = z) :
    ∃ u, NearlyInternalOn u U ∧ ∀ x ∈ U, u x ∈ K ∧ u x = F (x, u x) := by
  let A (p : X × 𝓡) := p.2 - F p
  have ha : NearlyInternalOn A (U ×ˢ K) := NearlyInternalOn.id.snd.sub hF
  have hex x (hx : x ∈ U) : ∃ y ∈ K, y = F (x, y) := by
    have hn : NearlyInternalOn (fun y => A (x, y)) K := ha.holdLeft hx
    rw [← uIcc_of_le zero_le_two] at hn ⊢
    obtain ⟨y, hy, eq, -⟩ := hn.hit (c := 0)
      (sub_nonpos.mpr (hm (x := (x, 0)) ⟨hx, le_rfl, zero_le_two⟩).1)
      (sub_nonneg.mpr (hm (x := (x, 2)) ⟨hx, zero_le_two, le_rfl⟩).2)
    exact ⟨y, hy, sub_eq_zero.mp eq⟩
  choose! u hu₁ hu₂ using hex
  refine ⟨u, ha.root_kSet kSet_Icc hu₁ ?_, fun _ hx => ⟨hu₁ _ hx, hu₂ _ hx⟩⟩
  intro x hx y hy
  exact sub_eq_zero.trans ⟨fun e => hu x hx y hy _ (hu₁ _ hx) e (hu₂ _ hx), by
    rintro rfl
    exact hu₂ _ hx⟩

private theorem ratio_mem (hx : x ∈ U) (hd : ‖d‖ < 1) :
    g x / h.avg (x, d) ∈ K := by
  let z := g x / h.avg (x, d)
  have hz : ‖z - 1‖ < 1 := by
    unfold z
    rw [div_sub_one (h.avg_ne hx hd), norm_div, norm_sub_rev,
      h.norm_avg hx hd, div_lt_one (h.pos hx)]
    exact h.avg_near hx hd
  have hs : |z - 1| ≤ 1 := le_of_not_gt fun e =>
    hz.not_ge (norm_one.symm.le.trans (norm_le_norm_of_abs_le_abs (by simpa using e.le)))
  change 0 ≤ z ∧ z ≤ 2
  rw [abs_le] at hs
  constructor <;> linarith

private theorem solve : ∃ δ : X × 𝓡 → 𝓡, NearlyInternalOn δ (U ×ˢ D) ∧
    ∀ p ∈ U ×ˢ D, ‖δ p‖ < 1 ∧ h.gap (p.1, δ p) = p.2 := by
  let S := (U ×ˢ D) ×ˢ K
  let d (z : (X × 𝓡) × 𝓡) := z.1.2 * z.2 / g z.1.1
  have hs {z} (hz : z ∈ S) : ‖d z‖ < 1 := by
    unfold d
    rw [norm_div, norm_mul, div_lt_one (h.pos hz.1.1)]
    exact ((mul_le_of_le_one_right (norm_nonneg _)
      (by simpa using norm_mono hz.2.1 hz.2.2)).trans_lt hz.1.2).trans_le (h.fast _ hz.1.1)
  have hn : NearlyInternalOn (fun z => g z.1.1) S :=
    h.reg_g.ni.comp NearlyInternalOn.id.fst.fst (fun _ hz => hz.1.1)
  have hd : NearlyInternalOn d S :=
    (NearlyInternalOn.id.fst.snd.mul NearlyInternalOn.id.snd).div hn (fun _ hz => h.ne hz.1.1)
  let F (z : (X × 𝓡) × 𝓡) := g z.1.1 / h.avg (z.1.1, d z)
  have hF : NearlyInternalOn F S :=
    hn.div (h.avg_reg.ni.comp (NearlyInternalOn.id.fst.fst.prod hd) (fun _ hz => ⟨hz.1.1, hs hz⟩))
      (fun _ hz => h.avg_ne hz.1.1 (hs hz))
  have hf {z} (hz : z ∈ S) (he : z.2 = F z) : h.gap (z.1.1, d z) = z.1.2 := by
    rw [h.factor hz.1.1 (hs hz)]
    change z.1.2 * z.2 / g z.1.1 * h.avg (z.1.1, d z) = _
    rw [div_mul_eq_mul_div, div_eq_iff (h.ne hz.1.1), mul_assoc,
      (eq_div_iff (h.avg_ne hz.1.1 (hs hz))).mp he]
  have he {p y z} (hy : (p, y) ∈ S) (hz : (p, z) ∈ S)
      (ey : y = F (p, y)) (ez : z = F (p, z)) : y = z := by
    have hdz := h.gap_inj hy.1.1 (hs hy) (hs hz) ((hf hy ey).trans (hf hz ez).symm)
    refine ey.trans (Eq.trans ?_ ez.symm)
    unfold F
    rw [hdz]
  obtain ⟨u, hu, ef⟩ := fixed hF (fun _ hz => h.ratio_mem hz.1.1 (hs hz))
    (fun _ hp _ hy _ hz => he ⟨hp, hy⟩ ⟨hp, hz⟩)
  have hm {p} (hp : p ∈ U ×ˢ D) : (p, u p) ∈ S := ⟨hp, (ef _ hp).1⟩
  exact ⟨_, hd.comp (NearlyInternalOn.id.prod hu) (fun _ => hm),
    fun _ hp => ⟨hs (hm hp), hf (hm hp) (ef _ hp).2⟩⟩
end solve

local macro "δ" : term => `(adjust v f)

theorem fix_gap (hx : x ∈ U) (hd : ‖d‖ < 1) : δ x (h.gap (x, d)) = d := by
  have he : ‖δ x (h.gap (x, d))‖ < 1 ∧ h.gap (x, δ x (h.gap (x, d))) = h.gap (x, d) :=
    Classical.epsilon_spec (p := fun e => ‖e‖ < 1 ∧ h.gap (x, e) = h.gap (x, d)) ⟨d, hd, rfl⟩
  exact h.gap_inj hx he.1 hd he.2

theorem works (hx : x ∈ U) (ht : ‖t‖ < 1) : ‖δ x t‖ < 1 ∧ h.gap (x, δ x t) = t := by
  obtain ⟨_, _, hs⟩ := h.solve
  exact Classical.epsilon_spec (p := fun e => ‖e‖ < 1 ∧ h.gap (x, e) = t)
    ⟨_, hs (x, t) ⟨hx, ht⟩⟩

theorem ni_adjust : NearlyInternalOn (Function.uncurry δ) (U ×ˢ D) := by
  obtain ⟨d, hn, hs⟩ := h.solve
  exact hn.congr fun p hp => ((congrArg (δ p.1) (hs p hp).2).symm.trans
    (h.fix_gap hp.1 (hs p hp).1))

/-! Use the implicit function theorem and the gap jet bound to first
recover a crude jet bound for the adjustment. -/

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
private theorem deriv_gap (hx : x ∈ U) (hd : ‖d‖ < 1) :
    deriv (fun a => h.gap (x, a)) d = g (x + d • v) := by
  have hf := h.reg.regAt (h.isOpen.mem_nhds (h.slide hx hd))
  exact ((hasDerivAt_dirDerivWithin_comp hf.diff (dc_affine ..)).sub_const (f x)).deriv

theorem reg_adjust : RegularOn (Function.uncurry δ) (U ×ˢ D) := by
  have s := (h.isOpen.prod open_D).uniqueDiffOn (𝕜 := 𝓡)
  refine h.reg_gap.implicit RegularOn.id.fst h.ni_adjust s s
    (RegularOn.id.snd.congr fun _ hp => (h.works hp.1 hp.2).2) ?_
  rintro ⟨x, t⟩ hp
  have hd := (h.works hp.1 hp.2).1
  refine ⟨(eventually_mem_set.mpr (open_D.mem_nhds hd)).mono fun _ hy => ⟨hp.1, hy⟩,
    bijective_fderiv_of_deriv_ne ?_⟩
  rw [Function.uncurry, h.deriv_gap hp.1 hd]
  exact h.ne (h.slide hp.1 hd)

private theorem jet_weak (hx : x ∈ U) (ht : ‖t‖ < 1) :
    J (Function.uncurry δ) (x, t) 1 := by
  have ho := h.isOpen.prod open_D
  have hn := ho.mem_nhds (show (x, t) ∈ U ×ˢ D from ⟨hx, ht⟩)
  have hd := (h.works hx ht).1
  have hc : J (fun p => h.gap (p.1, δ p.1 p.2)) (x, t) ‖g x‖ :=
    (((varJet (x, t)).snd.cjet ht.le).mono (h.fast _ hx)).congr
      ((eventually_mem_set.mpr hn).mono fun _ hp => (h.works hp.1 hp.2).2)
  have hi (w) : ‖w‖ ≤ ‖g x‖⁻¹ * ‖dirDerivWithin univ (0, w) h.gap (x, δ x t)‖ := by
    have hr := h.reg_gap.regAt
      (ho.mem_nhds (show (x, δ x t) ∈ U ×ˢ D from ⟨hx, hd⟩))
    rw [← hr.dirDerivWithin_right w, dirDerivWithin_as_smul_deriv, h.deriv_gap hx hd, norm_smul,
      h.stable hx (h.slide_near _ hd), mul_comm ‖w‖, inv_mul_cancel_left₀ (h.pos hx).ne']
  have hj := PositiveOrderJetBound.implicit_ball (F := h.gap) (h.reg_adjust.regAt hn)
    (varJet (x, t)).fst.toMap (h.jet_gap hx hd).map hc.map hi (norm_nonneg _) (by positivity)
    (e := 1) one_pos le_rfl (by rw [one_mul, inv_mul_cancel₀ (h.pos hx).ne'])
  rw [one_pow, one_mul] at hj
  exact hj.cjet hd.le

/-- The regular factor remaining upon removing the explicit factor t. -/
def ease (h : Align U v f) (p : X × 𝓡) := (h.avg (p.1, adjust v f p.1 p.2))⁻¹

theorem reg_ease : RegularOn h.ease (U ×ˢ D) :=
  (h.avg_reg.comp (RegularOn.id.fst.prod h.reg_adjust)
    (fun _ hp => ⟨hp.1, (h.works hp.1 hp.2).1⟩)).inv
      (fun _ hp => h.avg_ne hp.1 (h.works hp.1 hp.2).1)

theorem ease_zero (hx : x ∈ U) : h.ease (x, 0) = (g x)⁻¹ := by
  have he := h.fix_gap hx (show ‖(0 : 𝓡)‖ < 1 by simp)
  rw [show h.gap (x, 0) = 0 by simp [gap]] at he
  dsimp [ease]
  rw [he, h.avg_zero]

theorem adjust_eq (hx : x ∈ U) (ht : ‖t‖ < 1) :
    δ x t = t * h.ease (x, t) := by
  obtain ⟨hd, e⟩ := h.works hx ht
  rw [h.factor hx hd] at e
  exact (eq_mul_inv_iff_mul_eq₀ (h.avg_ne hx hd)).mpr e

theorem norm_ease (hx : x ∈ U) (ht : ‖t‖ < 1) : ‖h.ease (x, t)‖ = ‖g x‖⁻¹ :=
  (norm_inv _).trans (congrArg Inv.inv (h.norm_avg hx (h.works hx ht).1))

theorem norm_adjust (hx : x ∈ U) (ht : ‖t‖ < 1) : ‖δ x t‖ = ‖g x‖⁻¹ * ‖t‖ := by
  rw [h.adjust_eq hx ht, norm_mul, h.norm_ease hx ht, mul_comm]

/-- Bootstrap: `jet_weak` suffices as input for the formula using `avg`. -/
theorem jet_ease (hx : x ∈ U) (ht : ‖t‖ < 1) : J h.ease (x, t) ‖g x‖⁻¹ := by
  have hd := (h.works hx ht).1
  exact (((varJet (x, t)).fst.prod_same (h.jet_weak hx ht).toOffset).feed
    (h.avg_jet hx hd)).inv (h.avg_ne hx hd) (h.norm_avg hx hd).ge

theorem jet_adjust (hx : x ∈ U) (ht : ‖t‖ < 1) :
    J (Function.uncurry δ) (x, t) ‖g x‖⁻¹ := by
  refine (((varJet (x, t)).snd.cjet ht.le).mul_one_left (h.jet_ease hx ht)).congr ?_
  filter_upwards [(h.isOpen.prod open_D).mem_nhds
    (show (x, t) ∈ U ×ˢ D from ⟨hx, ht⟩)] with _ hp
  exact h.adjust_eq hp.1 hp.2

theorem lip_adjust (hx : x ∈ U) (ht : ‖t‖ < 1) (hy : ‖y - x‖ < 1) :
    ‖δ y t - δ x t‖ ≤ ‖g x‖⁻¹ * ‖t‖ * ‖y - x‖ := by
  rw [h.adjust_eq hx ht, h.adjust_eq (h.close _ hx _ hy) ht,
    ← mul_sub, norm_mul, mul_comm _ ‖t‖, mul_assoc, mul_comm _ ‖y - x‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hr : RegularOn (fun z => h.ease (z, t)) {z | ‖z - x‖ < 1} :=
    (h.reg_ease.holdRight ht).mono fun _ hz => h.close _ hx _ hz
  refine hr.lip_unit (isOpen_lt (by fun_prop) continuous_const)
    (fun _ hs => residual_segment hy hs) (fun z hz => ?_)
  rw [← h.stable hx hz]
  exact ((varJet z).prod_same (.const_unit t)).feed (h.jet_ease (h.close _ hx _ hz) ht)

end Align

end Alignment

/-! ## Lifts and deck shifts -/

variable [Scale]

@[simp] theorem shift_zero (p : AsymptoticVector3) : shift 0 p = p := by simp [shift]

theorem shift_asymptoticUnitVec (n : 𝓡) (x : AsymptoticVector3) :
    shift n x = x + n • asymptoticUnitVec 2 := by rw [shift, smul_asymptoticUnitVec_two]

theorem shift_add (a b : 𝓡) (p : AsymptoticVector3) : shift (a + b) p = shift a (shift b p) := by
  rw [shift_asymptoticUnitVec, add_smul, add_comm
    (a • _), ← add_assoc, ← shift_asymptoticUnitVec, ← shift_asymptoticUnitVec]

theorem shift_commute (a b : 𝓡) (p : AsymptoticVector3) : shift a (shift b p) = shift b (shift a p) :=
  add_right_comm ..

@[simp] theorem shift_z (a : 𝓡) (p : AsymptoticVector3) : shift a p 2 = p 2 + a := rfl
@[simp] theorem hor_shift (a : 𝓡) (p : AsymptoticVector3) : hor (shift a p) = hor p := by simp [shift]

theorem Same.refl (p : AsymptoticVector3) : Same p p := ⟨0, cInt.zero_mem, shift_zero p⟩

theorem Same.symm {p q} (h : Same p q) : Same q p := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨-n, cInt.neg_mem hn, by rw [← shift_add, neg_add_cancel, shift_zero]⟩

theorem Same.trans {p q r} (h : Same p q) (h' : Same q r) : Same p r := by
  obtain ⟨m, hm, rfl⟩ := h
  obtain ⟨n, hn, rfl⟩ := h'
  exact ⟨n + m, cInt.add_mem hn hm, shift_add ..⟩

theorem Repeats.periodic_asymptoticUnitVec {Y : Type*} {f : AsymptoticVector3 → Y} (hf : Repeats f) :
    Function.Periodic f (asymptoticUnitVec 2) := fun x => by
  simpa only [shift_asymptoticUnitVec, one_smul] using hf 1 (one_mem _) x

theorem Same.same_hor {x y} (h : Same x y) : hor y = hor x := by
  obtain ⟨n, _, rfl⟩ := h
  exact hor_shift _ _

theorem Same.strip_mem {x y} (h : Same x y) {a} (hx : x ∈ strip a) : y ∈ strip a := by
  obtain ⟨n, _, rfl⟩ := h
  exact shift_mem_strip _ hx

theorem Repeats.on_same {Y : Type*} {f : AsymptoticVector3 → Y} (hf : Repeats f)
    {x y} (h : Same x y) : f x = f y := by
  obtain ⟨n, hn, rfl⟩ := h
  exact (hf _ hn _).symm

/-! ## Fold estimates -/

namespace Fold
variable (F : Fold)

@[simp] theorem hor_apply (p : AsymptoticVector3) :
    hor (F p) = F.h (p 2) • hor p + F.c (p 2) := hor_mk3 ..

@[simp] theorem apply_z (p : AsymptoticVector3) : F p 2 = F.f (p 2) := rfl

theorem subset_box (Z : Set 𝓡) : Z ⊆ box Z := fun z hz => ⟨z, hz, by simp⟩

@[simp] theorem box_univ : box univ = univ := univ_subset_iff.mp (subset_box _)

theorem close_box {Z} (x) (hx : x ∈ box Z) (y) (hy : ‖y - x‖ < 1) : y ∈ box Z :=
  let ⟨a, ha, hx⟩ := hx
  ⟨a, ha, um_trans_lt hy hx⟩

namespace Good
variable {F : Fold} {Z : Set 𝓡} (h : F.Good Z)
include h

theorem reg : Regular F := by
  have hz : Regular (fun p : AsymptoticVector3 => p 2) := RegularOn.id.apply 2
  exact ((((h.regular_h.after hz).smul (RegularOn.id.clm hor)).add
    (h.regular_c.after hz)).prod (h.regular_f.after hz)).clm pair3.toContinuousLinearMap

theorem dirDerivWithin_apply (p v : AsymptoticVector3) :
    dirDerivWithin univ v F p = mk3
      (dirDerivWithin univ (v 2) F.h (p 2) • hor p + F.h
        (p 2) • hor v + dirDerivWithin univ (v 2) F.c (p 2))
      (F.g (p 2) * v 2) := by
  have j := HasRegularDerivAlongAt.id (x := p) (v := v)
  have z := j.apply 2
  have a := z.after F.h (h.regular_h.regAt univ_mem)
  have c := z.after F.c (h.regular_c.regAt univ_mem)
  have b := z.after F.f (h.regular_f.regAt univ_mem)
  rw [mul_comm, g, ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
  exact ((((a.smul (j.clm hor)).add c).prod b).clm pair3.toContinuousLinearMap).eqn

theorem dirDerivWithin_horizontal (p : AsymptoticVector3) {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ v F p = F.h (p 2) • v := by
  apply ext_hor <;> simp [h.dirDerivWithin_apply, hv, dirDerivWithin_zero_dir]

/-- Block-triangular Jacobian. -/
theorem det (p : AsymptoticVector3) :
    (jacobianWithin univ F p).det = F.h (p 2) ^ 2 * F.g (p 2) := by
  have col (i : Fin 3) (hi : i ≠ 2) : dirDerivWithin univ
    (asymptoticUnitVec i) F p = F.h (p 2) • asymptoticUnitVec i :=
    h.dirDerivWithin_horizontal p (Pi.single_eq_of_ne hi.symm _)
  have row : dirDerivWithin univ (asymptoticUnitVec 2) F p 2 = F.g
    (p 2) := by simp [h.dirDerivWithin_apply, asymptoticUnitVec]
  simp only [Matrix.det_fin_three, jacobianWithin, Matrix.of_apply,
    col 0 (by decide), col 1 (by decide), row]
  simp [asymptoticUnitVec, sq, mul_assoc]

variable {z w d τ : 𝓡}

private theorem al : Align (box Z) 1 F.f :=
  ⟨close_box, norm_one.le, h.regular_f.mono (subset_univ _), h.fast, h.g_jet⟩

theorem h_small (hz : z ∈ box Z) : ‖F.h z‖ ≤ 1 := by
  refine le_of_not_gt fun hb => ?_
  have hm := h.match_norm _ hz
  have h2 : 1 < ‖F.h z‖ ^ 2 := one_lt_pow₀ hb (by decide)
  exact (lt_of_lt_of_le h2 (le_mul_of_one_le_right (sq_nonneg _) (h.fast _ hz))).ne hm.symm

theorem g_eq (hz : z ∈ box Z) (hd : ‖w - z‖ < 1) :
    ‖F.g w‖ = ‖F.g z‖ := h.al.stable hz hd

theorem h_eq (hz : z ∈ box Z) (hd : ‖w - z‖ < 1) :
    ‖F.h w‖ = ‖F.h z‖ := residual_stable close_box
      (h.regular_h.mono (subset_univ _)) h.h_jet hz hd

theorem f_diff (hz : z ∈ box Z) (hd : ‖w - z‖ < 1) :
    ‖F.f w - F.f z‖ = ‖F.g z‖ * ‖w - z‖ := by
  rw [mul_comm]
  simpa only [Align.gap, smul_eq_mul, mul_one, add_sub_cancel] using! h.al.norm_gap hz hd

omit h in
private theorem delta_eq : F.delta = adjust 1 F.f := by
  ext; simp [delta, adjust]

theorem delta_fix (hz : z ∈ box Z) (hd : ‖d‖ < 1) :
    F.delta z (F.f (z + d) - F.f z) = d := by
  rw [delta_eq]; simpa [Align.gap] using h.al.fix_gap hz hd

theorem f_delta (hz : z ∈ box Z) (ht : ‖τ‖ < 1) :
    F.f (z + F.delta z τ) = F.f z + τ := by
  rw [delta_eq, add_comm _ τ, ← sub_eq_iff_eq_add]
  simpa [Align.gap] using (h.al.works hz ht).2

theorem norm_delta (hz : z ∈ box Z) (ht : ‖τ‖ < 1) :
    ‖F.delta z τ‖ = ‖F.g z‖⁻¹ * ‖τ‖ := by
  rw [delta_eq]; exact h.al.norm_adjust hz ht

theorem delta_reg :
    RegularOn (Function.uncurry F.delta) (box Z ×ˢ {t | ‖t‖ < 1}) := by
  rw [delta_eq]; exact h.al.reg_adjust

/-- Adjustment with all-order joint control. -/
theorem delta_jet (hz : z ∈ box Z) (ht : ‖τ‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (Function.uncurry F.delta) (z, τ) ‖F.g z‖⁻¹ := by
  rw [delta_eq]; exact h.al.jet_adjust hz ht

theorem delta_diff (hz : z ∈ box Z) (ht : ‖τ‖ < 1) (hd : ‖w - z‖ < 1) :
    ‖F.delta w τ - F.delta z τ‖ ≤ ‖F.g z‖⁻¹ * ‖τ‖ * ‖w - z‖ := by
  rw [delta_eq]; exact h.al.lip_adjust hz ht hd

theorem deriv_delta (hz : z ∈ box Z) :
    deriv (F.delta z) 0 = (F.g z)⁻¹ := by
  let S : Set 𝓡 := {t | ‖t‖ < 1}
  have hs : S ∈ 𝓝 0 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hr := h.al.reg_ease.holdLeft hz
  have e : F.delta z =ᶠ[𝓝 0] fun t => t * h.al.ease (z, t) := by
    rw [delta_eq]
    filter_upwards [hs] with _ ht
    exact h.al.adjust_eq hz ht
  rw [e.deriv_eq]
  simpa [h.al.ease_zero hz, g] using!
    ((hasDerivAt_id' (0 : 𝓡)).mul (hr.regAt hs).diff.hasDerivAt).deriv

theorem radius_pos (hz : z ∈ box Z) : 0 < ‖F.g z‖⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans_le (h.fast _ hz))

theorem radius_small (hz : z ∈ box Z) : ‖F.g z‖⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (h.fast _ hz)

theorem h_unit (hz : z ∈ box Z) :
    JetBound {v | ‖v‖ ≤ 1} F.h z 1 :=
  (h.h_jet z hz).mono (h.h_small hz)

variable {p q : AsymptoticVector3}

private theorem hor_lip (hz : z ∈ box Z) {a : AsymptoticVector2} (ha : ‖a‖ ≤ 1) (hd : ‖w - z‖ < 1) :
    ‖(F.h w • a + F.c w) - (F.h z • a + F.c z)‖ ≤ ‖F.g z‖ * ‖w - z‖ := by
  let S := {x | ‖x - z‖ < 1}
  have hr : RegularOn (fun x => F.h x • a + F.c x) S :=
    ((h.regular_h.smul (.const a)).add h.regular_c).mono (subset_univ _)
  rw [mul_comm, show ‖F.g z‖ = 1 / ‖F.g z‖⁻¹ by simp]
  refine hr.lip_of_cjet (isOpen_lt (by fun_prop) continuous_const)
    (fun _ ht => residual_segment hd ht) (h.radius_pos hz) ?_
  intro x hx
  have hz' := close_box z hz x hx
  rw [← h.g_eq hz hx]
  have j := (h.h_unit hz').mono_set (P' := {v | ‖v‖ ≤ ‖F.g x‖⁻¹})
    (fun _ hv => le_trans hv (h.radius_small hz'))
  exact ((j.smul_one_left (.const_of ha)).add_same
    (h.c_jet _ hz')).mono_set (fun _ hv => mem_closedBall_zero_iff.mp hv)

/-- Sharp distance formula. (Proof even works for vertical shift `<1`.) -/
theorem diff (hp : p 2 ∈ box Z) (hb : ‖hor p‖ ≤ 1)
    (hd : ‖q 2 - p 2‖ < ‖F.g (p 2)‖⁻¹) :
    ‖F q - F p‖ = max (‖F.h (p 2)‖ * ‖q - p‖) (‖F.g (p 2)‖ * ‖q 2 - p 2‖) := by
  have : IsUltrametricDist AsymptoticVector2 := ModelVectorSpace.ultraDist
  have hd' := hd.trans_le (h.radius_small hp)
  have he : ‖hor (F q - F p) - F.h (q 2) • hor (q - p)‖ ≤
      ‖F.g (p 2)‖ * ‖q 2 - p 2‖ := by
    rw [map_sub, map_sub, smul_sub, hor_apply, hor_apply]
    convert h.hor_lip hp hb hd' using 2
    abel
  rw [norm_asymptoticVector3, Pi.sub_apply, apply_z, apply_z, h.f_diff hp hd', um_max_eq he,
    norm_smul, h.h_eq hp hd', norm_asymptoticVector3 (q - p), Pi.sub_apply,
    mul_max_of_nonneg _ _ (norm_nonneg _), max_assoc]
  rw [max_eq_right (mul_le_mul_of_nonneg_right
    ((h.h_small hp).trans (h.fast _ hp)) (norm_nonneg _))]

/-! ### Analytic lifts -/

theorem disc_delta (hz : z ∈ box Z) : Disc (F.delta z) := by
  have mem {t : 𝓡} : t ∈ ball 0 1 ↔ ‖t‖ < 1 := mem_ball_zero_iff
  have r := h.delta_reg.holdLeft hz
  have a := rigOn_ball_of_cjet one_pos (r.mono fun _ ht => mem.mp ht)
    (fun y hy => ((CJetOffset.const_unit z).prod_same (varJet y)).feed
      (h.delta_jet hz (mem.mp hy)))
  exact a Disc.id (fun _ => mem.mpr)

theorem rig_c (hz : z ∈ box Z) :
    RigOn F.c (ball z (‖F.g z‖⁻¹)) :=
  rigOn_ball_of_cjet (h.radius_pos hz) (h.regular_c.mono (subset_univ _))
    (A := 1) fun y hy => by
      have d := (mem_ball_iff_norm.mp hy).trans_le (h.radius_small hz)
      rw [← h.g_eq hz d]
      exact h.c_jet y (close_box _ hz _ d)

theorem rig_f (hz : z ∈ box Z) :
    RigOn F.f (ball z 1) :=
  rigOn_ball_of_cjet zero_lt_one (h.regular_f.mono (subset_univ _))
    (A := max ‖F.g z‖ ‖F.f z‖) fun y hy => by
      have j := ((CJetOffset.const_unit z).prod_same ((varJet y).sub_const z)).feed
        (w := h.al.gap) (h.al.jet_gap hz (mem_ball_iff_norm.mp hy))
      simpa [Align.gap] using! j.add (JetBound.const (F.f z))

theorem rig_h (hz : z ∈ box Z) :
    RigOn F.h (ball z 1) :=
  rigOn_ball_of_cjet zero_lt_one (h.regular_h.mono (subset_univ _))
    (A := 1) fun _ hy =>
      h.h_unit (close_box _ hz _ (mem_ball_iff_norm.mp hy))

theorem delta_near (hz : z ∈ box Z) (ht : ‖τ‖ < 1) :
    ‖F.delta z τ‖ < ‖F.g z‖⁻¹ :=
  (h.norm_delta hz ht).trans_lt (mul_lt_of_lt_one_right (h.radius_pos hz) ht)

/-- Lift an analytic disc. The transverse cost is the inverse
width even in the three-dimensional norm, by `diff`. -/
theorem fill_disc (hp : p 2 ∈ box Z) (hb : ‖hor p‖ ≤ 1)
    {r : ℝ} (hr : r ≤ 1) {y : 𝓡 → AsymptoticVector3} (dy : Disc y)
    (hy : ∀ t, ‖t‖ < 1 → ‖y t - F p‖ < r * ‖F.h (p 2)‖) :
    ∃ q : 𝓡 → AsymptoticVector3, Disc q ∧ ∀ t, ‖t‖ < 1 →
      ‖q t - p‖ < r ∧ ‖q t 2 - p 2‖ < ‖F.g (p 2)‖⁻¹ ∧ F (q t) = y t := by
  let u t := y t 2 - F.f (p 2)
  have hu t (ht : ‖t‖ < 1) : ‖u t‖ < 1 :=
    (norm_le_pi_norm (y t - F p) 2).trans_lt <| (hy t ht).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (h.h_small hp))

  let z t := p 2 + F.delta (p 2) (u t)
  have dz : Disc z :=
    (Disc.const _).add <| (h.disc_delta hp).compose_open ((dy.apply 2).sub (.const _)) hu
  have hd t (ht : ‖t‖ < 1) : ‖z t - p 2‖ < ‖F.g (p 2)‖⁻¹ := by
    rw [show z t - p 2 = F.delta (p 2) (u t) from add_sub_cancel_left ..]
    exact h.delta_near hp (hu t ht)
  have near t ht := (hd t ht).trans_le (h.radius_small hp)

  let q t := mk3 ((F.h (z t))⁻¹ • (hor (y t) - F.c (z t))) (z t)
  refine ⟨q, ?_, fun t ht => ?_⟩
  · have c := h.rig_c hp dz (fun t ht => mem_ball_iff_norm.mpr (hd t ht))
    have a := h.rig_h hp dz (fun t ht => mem_ball_iff_norm.mpr (near t ht))
    have b t ht := h.h_eq hp (near t ht)
    exact Disc.mk3 ((a.inv_of_norm_le (fun t ht => (b t ht).trans_le (b 0 (by simp)).ge)).smul
      ((dy.map hor).sub c)) dz
  · have nz := (h.h_pos _ (close_box _ hp _ (near t ht))).ne'
    have e : F (q t) = y t := by
      apply ext_hor
      · unfold q
        rw [hor_apply, mk3_two, hor_mk3, smul_inv_smul₀ nz, sub_add_cancel]
      · exact (h.f_delta hp (hu t ht)).trans (add_sub_cancel ..)
    refine ⟨?_, hd t ht, e⟩
    have lt := hy t ht
    rw [← e, h.diff hp hb (q := q t) (hd t ht), mul_comm r, max_lt_iff] at lt
    exact lt_of_mul_lt_mul_left lt.1 (norm_nonneg _)

theorem fill (hp : p 2 ∈ box Z) (hb : ‖hor p‖ ≤ 1)
    {y : AsymptoticVector3} (hy : ‖y - F p‖ < ‖F.h (p 2)‖) :
    ∃ q, ‖q - p‖ < 1 ∧ ‖q 2 - p 2‖ < ‖F.g (p 2)‖⁻¹ ∧ F q = y := by
  obtain ⟨_, _, e⟩ := h.fill_disc hp hb le_rfl (.const y) (fun _ _ => by rwa [one_mul])
  exact ⟨_, e 0 (by simp)⟩

end Good
end Fold

/-! ## Related estimates for leaf flights -/

namespace Leaf

theorem rig_disp (T : Leaf) (x : AsymptoticVector3) :
    RigOn (fun t => T.disp t x) (ball 0 1) := by
  refine rigOn_ball_of_cjet one_pos ?_ (fun t ht => T.jet t (by simpa using ht) x)
  exact T.reg.comp (RegularOn.id.prod (.const x)) fun _ ht => by simpa using ht

theorem bdisc_disp (T : Leaf) (x : AsymptoticVector3) : BDisc (fun t => T.disp t x) 1 :=
  (T.rig_disp x Disc.id fun _ ht => by simpa).bdisc fun _ ht => (T.small _ ht x).trans ht.le

theorem lip_time (T : Leaf) (x : AsymptoticVector3) {u v} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖T.disp u x - T.disp v x‖ ≤ ‖u - v‖ := by
  simpa using (T.bdisc_disp x).norm_sub_le hu hv

/-- Straight flights with no horizontal displacement. -/
def upright : Leaf where
  disp t _ := mk3 0 t
  reg := by exact RegOn.mk3 (RegularOn.const _) RegularOn.id.fst
  axial _ _ _ := rfl
  small _ _ _ := by simp
  lip _ _ _ _ := by rw [sub_self, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  jet _ h _ := by exact CJet.mk3_same (JetBound.zero zero_le_one) (JetBound.id_box h.le)

end Leaf

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
