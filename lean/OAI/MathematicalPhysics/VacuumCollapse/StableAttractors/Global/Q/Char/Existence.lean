module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQCharBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Point
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Uniform characteristic existence

See `Base`, `Iterate`,
`Point` for previous steps.

* Angular integration via L² probes. Each energy is δ² plus
  sum over the allowed words of angular integrals of pointwise powers.
  At a probe with density b², each word jet is therefore controlled by
  b×sqrt(energy), separately for the two components. Also at any
  fixed shift (angular translation-invariance), and its difference
  quotient as well when an extra derivative in the energy is available
  (FTC average; Minkowski on probes). Exactly the `Packet` hypothesis.
* Thus the pointwise spending estimates give planar energy inequalities
  by summation (`spend`, refunds average to zero). `recovered`: control the low
  energies by δ² by induction on number of planar letters allowed,
  using the incoming point estimates (and induction) to provide
  the boundary control needed for `uniform_two_level`.
* Angular Sobolev step via two derivatives. This finishes the bootstrap
  improvement; hence existence (`Trial.top`) and uniform control of
  solutions to difference systems.
* Pass to limit at fixed input system on the full box or wedge: always
  along an ultrafilter, now for compactness rather than uniformity.
  Via cutoff near quaternion zero this is jet compactness on a closed
  convex set, obtaining a genuine limit with converging jets at any
  nearstandard point. This gives angular derivative approximation
  directly and preserves the bounds.
* Underspill produces the needed final uniformity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped VPrice

@[expose] public section

/-- For purposes of the final theorem, exhaust triangles toward
positive q infinity, ignoring the final q coordinate. -/
def Zone.world (D : Zone) := if D.tri then wedge D.pEnd else D.set

end

open MeasureTheory Set Filter Real
open scoped Quaternion Topology

/-! ## Difference quotients in L² -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma diff_integral [CompleteSpace E] {s : Set Plane} {f : Shell → E}
    (hf : COn 1 f (tube s))
    {y : Shell} (hy : y ∈ tube s)
    (i : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    diffAng h i f y = ∫ t in (0 : ℝ)..1, dang i f (roll i (2*h*t-h) y) := by
  have hc : Continuous (fun t : ℝ => dang i f (roll i (2*h*t-h) y)) :=
    (cont_dang hf i).comp_continuous (by fun_prop) (fun _ => roll_mem _ _ hy)
  have hd (t : ℝ) :
      HasDerivAt (fun u => f (roll i (2*h*u-h) y))
        ((2*h) • dang i f (roll i (2*h*t-h) y)) t :=
    (hasDerivAt_roll_comp i _ _ (hf _ (roll_mem _ _ hy)).diff1).scomp t
      (by simpa using ((hasDerivAt_id' t).const_mul (2*h)).sub_const h)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) ((continuous_const.smul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul, mul_one, two_mul, add_sub_cancel_right,
    mul_zero, zero_sub, ← two_mul] at he
  rw [diffAng, ← he, inv_smul_smul₀ (mul_ne_zero (by norm_num) hh)]

lemma probe_sphere : ∀ᶠ q in lProbe σ, Ev (q.x ∈ sphere) :=
  LProbe.ae (Ev.all ae_sphere)

lemma probe_tube {z : ℋ Plane} {s : ℋ (Set Plane)} (hz : Ev (z ∈ s)) :
    ∀ᶠ q in lProbe σ, Ev ((z, q.x) ∈ tube s) :=
  probe_sphere.mono fun _ h => hz.and h

lemma probe_diff [CompleteSpace E] {z : ℋ Plane} {s : ℋ (Set Plane)} {h A : ℋ ℝ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℋ (Shell → V)} (hz : Ev (z ∈ s)) (hh : Ev (0 < h))
    (hf : Ev (COn 1 f (tube s))) (i : Fin 3) (P : V →L[ℝ] E)
    (hp : ∀ t : ℋ ℝ, ∀ j, ∀ᶠ q in lProbe σ,
      P (pd (.inr j) f (roll i t (z, q.x))) ≪₀ A*q.b) :
    ∀ᶠ q in lProbe σ, diffAng h i (P ∘ f) (z, q.x) ≪₀ A*q.b := by
  have hpf : Ev (COn 1 (P ∘ f) (tube s)) :=
    hf.mono fun h _ hx => (h _ hx).clm P
  let g : ℋ (ℝ → ℍ[ℝ] → E) := fun t x => dang i (P ∘ f) (roll i (2*h*t-h) (z, x))
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hm : Ev (AEStronglyMeasurable (Function.uncurry g) (μ.prod σ)) := by
    evt [hpf, hz]
    have hc : ContinuousOn (Function.uncurry g) (Prod.snd ⁻¹' sphere) :=
      (cont_dang hpf i).comp (by apply Continuous.continuousOn; fun_prop)
        (fun _ hx => roll_mem _ _ ⟨hz, hx⟩)
    have ha : ∀ᵐ y ∂μ.prod σ, y ∈ (Prod.snd ⁻¹' sphere) :=
      Measure.quasiMeasurePreserving_snd.ae ae_sphere
    have hs := hc.aestronglyMeasurable (μ := μ.prod σ)
      (compact_sphere.measurableSet.preimage measurable_snd)
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at hs
  have hd (t : ℋ ℝ) : ∀ᶠ q in lProbe σ, g t q.x ≪₀ A*q.b := by
    filter_upwards [eventually_all.mpr (hp (2*h*t-h)), probe_tube hz] with q hp hq
    refine dang_dom (hq.mono fun h => (roll_mem _ _ h).2) (fun j => (hp j).congr ?_) _
    evt [hq, hf]
    exact (pds_clm P [.inr j] (hf _ (roll_mem _ _ hq))).symm
  filter_upwards [probe_tube hz, LProbe.mean (G := ordinary) hm (w := fun _ => A)
    (Ev.all aestronglyMeasurable_const) (Eventually.of_forall fun _ => hd _)] with q hq hi
  apply hi.congr
  evt [hq, hpf, hh]
  rw [diff_integral hpf hq i hh.ne', intervalIntegral.integral_of_le zero_le_one]

/-! ## The energies -/

def list (m n : ℕ) := (finite_fits m n).toFinset

variable {m n : ℕ} {w : Word} {δ : ℋ ℝ} {z : ℋ Plane}

lemma mem_list : w ∈ list m n ↔ Fits m n w := Set.Finite.mem_toFinset _

/-- Energy at a word level, for a family of densities. -/
def energy (δ : ℝ) (m n : ℕ) (e : Word → Shell → ℝ) (y : Plane) :=
  δ^2 + ∑ w ∈ list m n, avg (e w) y

/-- Basic hypotheses for working with energies. -/
def Good (s : ℋ (Set Plane)) (m n : ℕ) (e : ℋ (Word → Shell → ℝ)) : Prop :=
  Ev (∀ w ∈ list m n, COn 1 (e w) (tube s) ∧ ∀ x ∈ tube s, 0 ≤ e w x)

namespace Good

variable {s : ℋ (Set Plane)} {e : ℋ (Word → Shell → ℝ)}
  (h : Good s m n e)

include h

lemma smooth : Ev (COn 1 (energy δ m n e) s) := by
  unfold Good at h
  evt [h]
  intro y hy
  exact (CAt.const _).add (ContDiffAt.sum (fun w hw => smooth_avg (h w hw).1 _ hy))

lemma pd_eq (hz : Ev (z ∈ s)) (i : Unit ⊕ Unit) :
    Ev (pd i (energy δ m n e) z = ∑ w ∈ list m n, pd i (avg (e w)) z) := by
  unfold Good at h
  evt [h, hz]
  have he (w) (hw : w ∈ list m n) := (smooth_avg (h w hw).1 _ hz).diff1
  unfold energy
  rw [pd_add _ (differentiableAt_const _) (DifferentiableAt.fun_sum he),
    pd_const, zero_add, pd_sum _ he]

lemma pd_upper (hz : Ev (z ∈ s)) (i : Unit ⊕ Unit) {r : ℋ ℝ}
    (hu : ∀ w, Fits m n w → Upper (pd i (avg (e w)) z) r) :
    Upper (pd i (energy δ m n e) z) r :=
  (Upper.sum (list m n) (fun w hw => hu w (mem_list.mp hw))).congr
    ((h.pd_eq hz i).mono fun h => h.symm)

lemma div_upper {f : ℋ (Word → Shell → ℝ)} (hf : Good s m n f)
    (hz : Ev (z ∈ s)) {r : ℋ ℝ}
    (hu : ∀ w, Fits m n w → Upper (dp (avg (e w)) z + dq (avg (f w)) z) r) :
    Upper (dp (energy δ m n e) z + dq (energy δ m n f) z) r := by
  apply (Upper.sum (list m n) (fun w hw => hu w (mem_list.mp hw))).congr
  evt [h.pd_eq (δ := δ) hz (.inl ()), hf.pd_eq (δ := δ) hz (.inr ())] with h hf
  unfold dp dq; rw [h, hf, Finset.sum_add_distrib]

lemma nn_avg (hz : Ev (z ∈ s)) :
    Ev (∀ w ∈ list m n, 0 ≤ avg (e w) z) := by
  unfold Good at h
  evt [h, hz]
  exact fun w hw => avg_nonneg (fun _ hg => (h w hw).2 _ ⟨hz, hg⟩)

lemma floor (hz : Ev (z ∈ s)) : Ev (δ^2 ≤ energy δ m n e z) :=
  (h.nn_avg hz).mono fun h => le_add_of_nonneg_right (Finset.sum_nonneg h)

lemma nn (hz : Ev (z ∈ s)) : Ev (0 ≤ energy δ m n e z) :=
  (h.floor hz).mono fun h => (sq_nonneg _).trans h

lemma mono {m'} (hz : Ev (z ∈ s)) (hm : m' ≤ m) :
    Ev (energy δ m' n e z ≤ energy δ m n e z) := by
  evt [h.nn_avg hz] with hh
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun w hw _ => hh w hw))
  exact fun _ hw => mem_list.mpr ((mem_list.mp hw).mono hm le_rfl)

lemma part (hz : Ev (z ∈ s)) (hw : Fits m n w) :
    avg (e w) z ≪₀ energy δ m n e z := by
  apply Gauge.Dom.of_le
  evt [h.nn_avg hz] with hh
  rw [Real.norm_of_nonneg (hh w (mem_list.mpr hw))]
  exact (Finset.single_le_sum hh (mem_list.mpr hw)).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _))

lemma probe (hz : Ev (z ∈ s)) (hw : Fits m n w)
    (i : Fin 3) (t : ℋ ℝ) :
    ∀ᶠ q in lProbe σ,
      e w (roll i t (z, q.x)) ≪₀ (√(energy δ m n e z) * q.b)^2 := by
  let f : ℋ (ℍ[ℝ] → ℝ) := fun g => e w (roll i t (z, g))
  have hp : ordinary.OneProbe σ f (energy δ m n e z) := by
    apply Gauge.OneProbe.of_integral
    · unfold Good at h
      evt [h, hz]
      exact (int_slice (avg_roll_cont (h _ (mem_list.mpr hw)).1.continuousOn i t) hz).norm
    · apply (h.part hz hw).congr
      unfold Good at h
      evt [h, hz]
      rw [← avg_roll _ _ i t]
      exact integral_congr_ae (ae_sphere.mono fun g hg =>
        (Real.norm_of_nonneg ((h w (mem_list.mpr hw)).2 _
          (roll_mem i t (show (z, g) ∈ tube s from ⟨hz, hg⟩)))).symm)
  filter_upwards [hp] with q hq
  apply hq.congr_right
  evt [h.nn (δ := δ) hz] with hn
  rw [mul_pow, Real.sq_sqrt hn]

end Good

lemma avg_probe {e : ℋ (Shell → ℝ)} {r : ℋ ℝ}
    (hp : ∀ᶠ q in lProbe σ, e (z, q.x) ≪₀ r*q.b^2) :
    avg e z ≪₀ r :=
  Gauge.OneProbe.integral hp

lemma energy_init {e : ℋ (Word → Shell → ℝ)}
    (he : ∀ w, Fits m n w → ∀ᶠ q in lProbe σ, e w (z, q.x) ≪₀ δ^2*q.b^2) :
    energy δ m n e z ≪₀ δ^2 :=
  Gauge.Dom.refl.add (Gauge.Dom.sum _ fun w hw => avg_probe (he w (mem_list.mp hw)))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Trial

def rowA (p : Trial ι κ) (w : Word) := powerA (pds w p.v)
def rowB (p : Trial ι κ) (w : Word) := powerB p.medium (pds w p.v)

def potA (p : Trial ι κ) (δ : ℝ) (m n : ℕ) := energy δ m n p.rowA
def potB (p : Trial ι κ) (δ : ℝ) (m n : ℕ) := energy δ m n p.rowB

end Trial

lemma dom_of_squares {u : ℋ (Vec ι)} {a : ℋ ℝ}
    (h : squares u ≪₀ a^2) : u ≪₀ a :=
  Gauge.Dom.of_norm (Gauge.probe_dom_of_sq (h.mono_left (by
    evt []
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (squares_nn _)]
    exact norm_sq_le_squares _)))

variable [DecidableEq ι] [DecidableEq κ] {l : ℕ} {p : ℋ (Trial ι κ)}
    {d : State ι κ} {r M : ℝ}

namespace Active
open scoped Dominance

variable (H : Active l p d δ r M)

include H

lemma f_pos : Ev (∀ x ∈ tube p.D.set, 0 ≤ (p.medium x).f) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨a, ha, hh⟩ := (H.cross_f hx).2.2
  exact hh.mono fun h => ha.le.trans h

lemma reg_word (hm : m ≤ l+4) :
    Ev (∀ w ∈ list m n, COn 1 (pds w p.v) (tube p.D.set)) := by
  evt [H.regV] with hv
  intro w hw x hx
  exact (hv _ hx).pds w (by
    have := (mem_list.mp hw).length
    exact_mod_cast (by omega : 1+w.length ≤ l+6))

lemma goodA (hm : m ≤ l+4) (n) : Good p.D.set m n p.rowA := by
  unfold Good
  evt [H.reg_word (n := n) hm] with hv
  exact fun w hw => ⟨con_A (hv _ hw), fun _ _ => squares_nn _⟩

lemma goodB (hm : m ≤ l+4) (n) : Good p.D.set m n p.rowB := by
  unfold Good
  evt [H.reg_word (n := n) hm, H.reg₂, H.f_pos] with hv hc hf
  exact fun w hw => ⟨con_B hc (hv _ hw), fun _ hx => mul_nonneg (hf _ hx) (squares_nn _)⟩

lemma nnA (hm : m ≤ l+4) (n) (hz : Ev (z ∈ p.D.set)) :
    Ev (0 ≤ p.potA δ m n z) := (H.goodA hm n).nn hz

lemma nnB (hm : m ≤ l+4) (n) (hz : Ev (z ∈ p.D.set)) :
    Ev (0 ≤ p.potB δ m n z) := (H.goodB hm n).nn hz

lemma probe (hm : m ≤ l+4) (hz : Ev (z ∈ p.D.set))
    (hw : Fits m n w) (i : Fin 3) (t : ℋ ℝ) :
    ∀ᶠ q in lProbe σ, Sized (pds w p.v (roll i t (z, q.x)))
      (√(p.potA δ m n z)*q.b) (√(p.potB δ m n z)*q.b) := by
  filter_upwards [(H.goodA hm n).probe (δ := δ) hz hw i t,
    (H.goodB hm n).probe (δ := δ) hz hw i t, probe_tube hz] with q ha hb hx
  refine ⟨dom_of_squares ha, dom_of_squares (Gauge.Dom.trans ?_ hb)⟩
  obtain ⟨b, hb, hf⟩ := (H.cross_f (hx.mono (roll_mem i t))).2.2
  refine ⟨b⁻¹, ?_⟩
  evt [hf]
  unfold Trial.rowB powerB
  rw [abs_mul]
  rw [Real.norm_eq_abs, le_inv_mul_iff₀ hb]
  exact mul_le_mul_of_nonneg_right (hf.trans (le_abs_self _)) (abs_nonneg _)

lemma probe_slope (hm : m ≤ l+4) (hz : Ev (z ∈ p.D.set))
    (hw : Fits m n w) (hc : cost w < m) (i : Fin 3) :
    ∀ᶠ q in lProbe σ, Sized (diffAng p.h i (pds w p.v) (z, q.x))
      (√(p.potA δ m n z)*q.b) (√(p.potB δ m n z)*q.b) := by
  have hd := H.step.mono fun h => h.1
  have hv := H.reg₁ (hw.cost.trans hm)
  have hw' (j : Fin 4) : Fits m n (.inr j :: w) :=
    ⟨by simpa [planar], by simpa [planar] using hw.planes⟩
  have ha := probe_diff (A := √(p.potA δ m n z)) hz hd hv i (ContinuousLinearMap.fst ..)
    (fun t j => (H.probe hm hz (hw' j) i t).mono fun _ h => h.left)
  have hb := probe_diff (A := √(p.potB δ m n z)) hz hd hv i (ContinuousLinearMap.snd ..)
    (fun t j => (H.probe hm hz (hw' j) i t).mono fun _ h => h.right)
  filter_upwards [ha, hb] with q ha hb using ⟨ha, hb⟩

lemma packet (hm : m ≤ l+4) (n) (hz : Ev (z ∈ p.D.set)) :
    ∀ᶠ q in lProbe σ, Packet m n p (z, q.x) δ
      (√(p.potA δ m n z)*q.b) (√(p.potB δ m n z)*q.b) := by
  have hp (t : ℋ ℝ) := (eventually_all_finite (finite_fits m n)).mpr
    (fun w hw => eventually_all.mpr (fun i => H.probe hm hz hw i t))
  have hs := (eventually_all_finite (finite_fits m n)).mpr
    (fun w hw => eventually_all.mpr (fun hc =>
      eventually_all.mpr (H.probe_slope hm hz hw hc)))
  filter_upwards [hp 0, hp p.h, hp (-p.h), hs, LProbe.one_le σ] with q hh hp hn hs hb
  have h0 : Ev (0 ≤ q.b) := hb.mono fun h => zero_le_one.trans h
  refine ⟨h0.mono (mul_nonneg (sqrt_nonneg _)),
    h0.mono (mul_nonneg (sqrt_nonneg _)), ?_,
    fun w hw => by simpa using hh w hw 0, hp, hn, hs⟩
  have h : Ev (δ^2 ≤ p.potA δ m n z) := (H.goodA hm n).floor hz
  dominance only [h, hb]

/-! ## Planar energy inequalities -/

open Zone

omit H in
private lemma aw (y : Shell) : wtA y = slow y.1 := rfl

omit H in
private lemma bw (y : Shell) : wtB y = fast y.1 := rfl

/-- One-sided budget through the probe average. `e` absorbs any angular refund
here (see `avg_high`, `avg_low`). -/
lemma spend {e : ℋ (Shell → ℝ)} {y a : ℋ ℝ} (hz : Ev (z ∈ p.D.set)) (hw : cost w ≤ l+4)
    (he : ∀ [Cur], COn 1 p.medium (tube p.D.set) → COn 1 (pds w p.v) (tube p.D.set) →
      z ∈ p.D.set → avg e z = y)
    (hp : ∀ᶠ q in lProbe σ, Upper (e (z, q.x)) (a*q.b^2)) :
    Upper y a := by
  refine Upper.of_dom (avg_probe (z := z) (e := fun u => max (e u) 0) hp) ?_
  evt [hz, H.reg₁ hw, H.reg₂] with hz hv hc
  rw [← he hc hv hz]
  unfold avg
  by_cases h : Integrable (fun g => e (z, g)) σ
  · exact integral_mono h (h.sup (integrable_zero ..)) (fun _ => le_max_left ..)
  · rw [integral_undef h]
    exact integral_nonneg fun _ => le_max_right ..

lemma high_div (n) (hz : Ev (z ∈ p.D.set)) :
    Upper (dp (p.potA δ (l+4) n) z + dq (p.potB δ (l+4) n) z)
      (slow z * √(p.potA δ (l+4) n z) *
        (√(p.potA δ (l+4) n z) + √(p.potB δ (l+4) n z))
        + fast z * p.potB δ (l+4) n z) := by
  apply (H.goodA le_rfl n).div_upper (H.goodB le_rfl n) hz
  intro w hw
  refine H.spend hz hw.cost (fun hc hu => avg_high (h := p.h) hc hu) ?_
  filter_upwards [probe_tube hz, H.packet le_rfl n hz] with q hx hp
  apply Gauge.Dom.congr_right (H.spend_high hx hp hw)
  evt [H.nnB le_rfl n hz] with hb
  simp only [aw, bw, mul_pow, sq_sqrt hb]
  ring

lemma low_dp (n) (hz : Ev (z ∈ p.D.set)) :
    Upper (dp (p.potA δ (l+3) n) z)
      (slow z * (p.potA δ (l+3) n z + p.potB δ (l+3) n z)
        + fast z * p.potB δ (l+4) n z) := by
  have hm : l+3 ≤ l+4 := by omega
  apply (H.goodA hm n).pd_upper hz
  intro w hw
  refine H.spend hz (hw.cost.trans hm) (fun hc hu => avg_low (h := p.h) hc hu) ?_
  filter_upwards [probe_tube hz, H.packet hm n hz, H.packet le_rfl n hz] with q hx hp hi
  apply Gauge.Dom.congr_right (H.spend_lowA hx hp hw hi)
  evt [H.nnA hm n hz, H.nnB hm n hz, H.nnB le_rfl n hz] with ha hb hb'
  simp only [aw, bw, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hb']
  ring

lemma low_dq (n) (hz : Ev (z ∈ p.D.set)) :
    Upper (dq (p.potB δ (l+3) n) z)
      (fast z * (p.potA δ (l+4) n z + p.potB δ (l+3) n z)) := by
  have hm : l+3 ≤ l+4 := by omega
  apply (H.goodB hm n).pd_upper hz
  intro w hw
  refine H.spend hz (hw.cost.trans hm) (fun hc hu hz => (dq_avg (con_B hc hu) hz).symm) ?_
  filter_upwards [probe_tube hz, H.packet hm n hz, H.packet le_rfl n hz] with q hx hp hi
  have hf : Ev (p.potA δ (l+3) n z ≤ p.potA δ (l+4) n z) :=
    (H.goodA le_rfl n).mono hz hm
  apply Gauge.Dom.congr_right (H.spend_lowB hx hp hw hi (by dominance only [hf, H.nnA hm n hz]))
  evt [H.nnA le_rfl n hz, H.nnB hm n hz] with ha hb
  simp only [bw, mul_pow, sq_sqrt ha, sq_sqrt hb]
  ring

/-! ## Recovery from incoming data -/

lemma start_pair (n) (hm : m ≤ l+4)
    (hs : ∀ y : ℋ Plane, Ev (y ∈ p.D.set) →
      ∀ᶠ q in lProbe σ, 0 < n → Load (l+3) (n-1) p (y, q.x) (δ*q.b)) :
    UPair p.D (p.potA δ m n) (p.potB δ m n) δ := by
  refine ⟨(H.goodA hm n).smooth, (H.goodB hm n).smooth,
    fun _ => H.nnA hm n, fun _ => H.nnB hm n, ?_, ?_⟩
  · intro y hy
    refine energy_init fun w hw => ?_
    have ht := hy.mono fun h => h.1
    filter_upwards [probe_tube ht, LProbe.one_le σ, hs y ht] with q hx hb hs
    have he : Ev ((y, q.x) ∈ Edge.first.face p.D) := hx.and (hy.mono fun h => h.2)
    have hδ : δ ≪₀ δ*q.b := by dominance only [hb]
    exact (dom_squares (H.incomingA he (hw.mono hm le_rfl) hδ hs)).trans
      (by dominance only)
  · intro y hy
    refine energy_init fun w hw => ?_
    have ht := hy.mono fun h => h.1
    filter_upwards [probe_tube ht, LProbe.one_le σ, hs y ht] with q hx hb hs
    have he : Ev ((y, q.x) ∈ Edge.second.face p.D) := hx.and (hy.mono fun h => h.2)
    have hδ : δ ≪₀ δ*q.b := by dominance only [hb]
    exact (H.f_dom hx).qunitmul ((dom_squares
      (H.incomingB he (hw.mono hm le_rfl) hδ hs)).trans (by dominance only))

/-- Close the low-energy recovery induction, giving the probe hypothesis
with budget `δ*b` at every point: preceding planar order gives incoming
control for `start_pair`, hence planar estimates control low energies;
plug back into the packet. -/
lemma recovered (n) (hz : Ev (z ∈ p.D.set)) :
    ∀ᶠ q in lProbe σ, Load (l+3) n p (z, q.x) (δ*q.b) := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    have hm : l+3 ≤ l+4 := by omega
    have start {m} (h : m ≤ l+4) := H.start_pair n h
      (fun _ hy => eventually_all.mpr fun hn => ih (n-1) (by omega) hy)
    obtain ⟨ha, hb⟩ := uniform_two_level (start le_rfl) (start hm) H.end_le
      (fun y hy => H.A_le (x := (y, 1)) (hy.and (Ev.all norm_one)))
      (fun _ => H.high_div n) (fun _ => H.low_dp n) (fun _ => H.low_dq n) z hz
    filter_upwards [H.packet hm n hz] with q hp
    exact hp.load_of (by dominance only [ha, H.nnA hm n hz])
      (by dominance only [hb, H.nnB hm n hz])

end Active

/-! ## Angular Sobolev step -/

section
variable {a : ℋ ℝ}

private lemma ob_rot {k : ℕ∞} {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (hx : x ≪₀ 1) (hf : OB (k+1) f x a) (i j) :
    OB k (StableAttractors.rot i j f) x a :=
  let hp (i : Fin 4) : OB k (fun y => y i) x 1 :=
    (ob_id k hx).clm (ContinuousLinearMap.proj i)
  ((hp i).qsmul (hf.qpd j le_rfl)).sub ((hp j).qsmul (hf.qpd i le_rfl))

private lemma dom_lap {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (hx : x ≪₀ 1) (hf : OB 2 f x a) :
    angLap f x ≪₀ a := by
  have h (i j) := (ob_rot (k := 0) hx (ob_rot (k := 1) hx hf i j) i j).val
  have hv := Gauge.Dom.sum Finset.univ (fun i _ =>
    Gauge.Dom.sum Finset.univ (fun j _ => h i j))
  exact ((Gauge.Dom.const (1/2 : ℝ)).smul hv).congr_right (Ev.all (one_mul _))

lemma sobolev [CompleteSpace E] {f : ℋ (ℍ[ℝ] → E)} {x : ℋ ℍ[ℝ]}
    (hf : Ev (COn 2 f sphere))
    (hp : ∀ᶠ q in lProbe σ, OB 2 f q.x (a*q.b))
    (hx : Ev (x ∈ sphere)) : f x ≪₀ a := by
  let u : ℋ (X 4 → E) := f ∘ quatCoord.symm
  let v : ℋ (X 4 → ℝ) := fun y => ‖u y‖ ^ 2 + ‖angLap u y‖ ^ 2
  have hv : ordinary.OneProbe σ (fun g => v (quatCoord g)) (a^2) := by
    filter_upwards [probe_sphere, hp] with q hq hp
    have hd := compact_dom compact_sphere hq quatCoord.continuous.continuousOn
    have hu : OB 2 u (quatCoord q.x) (a*q.b) := by
      apply ((ob_id 2 hd).clm quatCoord.symm.toContinuousLinearMap).qthen
      simpa using hp
    exact ((hu.val.norm.pow 2).add ((dom_lap hd hu).norm.pow 2)).congr_right
      (Ev.all (mul_pow _ _ _))
  obtain ⟨C, hC, hs⟩ := Harm.sobolev (d := 4) (by decide) le_rfl
  refine Gauge.Dom.of_norm (Gauge.probe_dom_of_sq
    (((Gauge.Dom.const C).qunitmul hv.integral).mono_left ?_))
  evt [hx, hf]
  have hu : COn 2 u (shell 4) := fun y hy =>
    (hf _ ((norm_quatCoord_symm y).trans hy)).comp y quatCoord.symm.contDiff.contDiffAt
  rw [Real.norm_of_nonneg (sq_nonneg _), integral_σ]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hh := hs hu _ ((len_quatCoord x).trans hx)
  rw [show u (quatCoord x) = f x from by simp [u]] at hh
  exact hh.trans (le_abs_self _)

end

lemma cost_angles (v : List (Fin 4)) : cost (v.map Sum.inr) = v.length := by
  induction v with
  | nil => rfl
  | cons i v ih => simp [ih, planar]

lemma Active.point (H : Active l p d δ r M)
    (hw : cost w ≤ l+1)
    {x : ℋ Shell} (hx : Ev (x ∈ tube p.D.set)) : pds w p.v x ≪₀ δ := by
  have hz := hx.mono fun h => h.1
  have hv : Ev (COn 2 (pds w p.v) (tube p.D.set)) := H.regV.mono fun h _ hx =>
    (h _ hx).pds w (by
      have := length_le_cost w; exact_mod_cast (by omega : 2+w.length ≤ l+6))
  let f : ℋ (ℍ[ℝ] → State ι κ) := fun g => pds w p.v (x.1, g)
  have hf : Ev (COn 2 f sphere) := by
    evt [hv, hz]
    exact fun g hg => (hv (x.1, g) ⟨hz, hg⟩).comp g (contDiffAt_const.prodMk contDiffAt_id)
  refine sobolev hf ?_ (hx.mono fun h => h.2)
  filter_upwards [probe_sphere, H.recovered (l+3) hz] with q hq h
  refine Gauge.Sym.of_one_cost (UCAt.of_ev ((hf.and hq).mono fun h => h.1 _ h.2)) ?_
  intro v hl _
  have hc : cost ((v.map Sum.inr)++w) ≤ l+3 := by
    rw [cost_append, cost_angles]; have : v.length ≤ 2 := by exact_mod_cast hl
    omega
  apply (h.here _ ⟨hc, (Nat.le_add_left ..).trans hc⟩).congr
  evt [hq, hz, hv]
  rw [pds_append]
  exact (pds_right _ ((hv (x.1, q.x) ⟨hz, hq⟩).lower hl)).symm

/-! ## Bootstrap improvement -/

lemma Active.improve (H : Active l p d δ r M) {B : ℋ ℝ} (hB : ¬ B ≪₀ 1) :
    Ev (Check l p.D p.v (r/2) ∧ Check l p.D p.v (|B| * |δ|)) := by
  simp only [Check, ← forall_and]
  refine (eventually_all_finite (finite_cost l)).mpr ?_
  intro w hw
  change cost w ≤ l at hw
  refine Ev.forall_imp.mpr fun x hx => ?_
  have h := H.point (hw.trans (Nat.le_add_right ..)) hx
  have hd := h.cv_zero H.small.cv
  exact Ev.and
    (hd.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact half_pos H.tame.radius)))
    (h.factor_big hB)

/-- Difference solution (t=1) and the two a priori bounds. -/
structure Approx (l : ℕ) (D : Zone) (c : System ι κ) (a : Shell → Vec ι)
    (b : Shell → Vec κ) (h r R : ℝ) (v : Section ι κ) : Prop where
  sol : Trial.Solution (l+6) ⟨D, c, a, b, h, 1, v⟩
  check : Check l D v r
  bound : Check l D v R

lemma approximate
    {D : ℋ Zone} {c : ℋ (System ι κ)}
    {a : ℋ (Shell → Vec ι)} {b : ℋ (Shell → Vec κ)} {h B : ℋ ℝ}
    (hl : 8 ≤ l) (hd : Ev D.Thick) (hM : Ev (D.pEnd ≤ M))
    (hδ : Small δ) (hc : Tame (l+8) c D.set d δ r)
    (ha : ∀ x : ℋ Shell, Ev (x ∈ Edge.first.face D) → OB (l+8) a x δ)
    (hb : ∀ x : ℋ Shell, Ev (x ∈ Edge.second.face D) → OB (l+8) b x δ)
    (hh : Ev (0 < h ∧ h ≤ 1)) (hB : ¬ B ≪₀ 1) :
    Ev (∃ v, Approx l D c a b h r (|B| * |δ|) v) := by
  have hi : Ev (∀ t v, Trial.Solution (l+6) ⟨D, c, a, b, h, t, v⟩ → Check l D v r →
      Check l D v (r/2) ∧ Check l D v (|B| * |δ|)) := by
    refine Ev.forall_iff.mpr fun t => Ev.forall_imp.mpr fun v hs => Ev.imp_iff.mpr fun hv => ?_
    have H : Active l ⟨D, c, a, b, h, t, v⟩ d δ r M :=
      ⟨hl, hd, hM, hδ, hc, ha, hb, hs, hv⟩
    exact H.improve hB
  have ha' : Ev (COn (l+8 : ℕ) a (Edge.first.face D)) :=
    Ev.forall_imp.mpr fun x hx => (ha x hx).uc _ (by simp)
  have hb' : Ev (COn (l+8 : ℕ) b (Edge.second.face D)) :=
    Ev.forall_imp.mpr fun x hx => (hb x hx).uc _ (by simp)
  have hr := hc.radius
  evt [hd, hc.reg, ha', hb', hh, hi] with hd hc ha hb hh hi
  obtain ⟨v, hs, hv⟩ := Trial.top hd hr hc ha hb hh (fun _ _ hs hv => (hi _ _ hs hv).1)
  exact ⟨v, hs, hv, (hi _ _ hs hv).2⟩

/-! ## Compactness on the radial shell -/

lemma radial_limit [ProperSpace E]
    {k : ℕ} {s : Set Plane} (hc : IsClosed s) (hv : Convex ℝ s)
    (f : ℋ (Shell → E)) (hr : Ev (Radial f))
    (hf : ∀ x : ℋ Shell, Ev (x ∈ tube s) → x ≪₀ 1 → OB (k+1) f x 1) :
    ∃ g : Shell → E, Radial g ∧ COn k g (tube s) ∧
      ∀ x : ℋ Shell, Ev (x ∈ tube s) → ∀ y, Cv x y → CvJet k f x g y := by
  let χ (x : Shell) := Real.smoothTransition (2*‖x.2‖ - 1)
  let F : ℋ (Shell → E) := fun x => χ x • f (rad x)
  have hF (x : ℋ Shell) (hx : Ev (x ∈ s ×ˢ univ)) (hb : x ≪₀ 1) :
      OB (k+1) F x 1 := by
    obtain ⟨y, hy⟩ := hb.exists_cv
    by_cases he : y.2 = 0
    · have hh : OB (k+1) (fun _ => (0 : E)) x 1 := Gauge.Sym.const Gauge.Dom.zero
      refine hh.congr ?_
      have hn : ∀ᶠ z : Shell in 𝓝 y, ‖z.2‖ < 1/2 :=
        continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by norm_num [he]))
      evt [hy.ev (eventually_eventually_nhds.mpr hn)] with hx
      filter_upwards [hx] with z hz
      simp [F, χ, Real.smoothTransition.zero_of_nonpos (by vprice : 2*‖z.2‖-1 ≤ 0)]
    have hz : CAt (k+1) χ y := Real.smoothTransition.contDiff.contDiffAt.comp y
      (((CAt.const _).mul (contDiffAt_snd.norm ℝ he)).sub (CAt.const _))
    have hd := CvJet.fixed (k := k+1) (contDiffAt_rad he) hy
    have hn : Ev (x.2 ≠ 0) := hy.snd_nhds.eventually (eventually_ne_nhds he)
    exact (CvJet.fixed hz hy).sym.qsmul (hd.sym.qthen
      (hf _ ((hx.and hn).mono fun h => rad_mem h.1.1 h.2) hd.val.dom))
  obtain ⟨G, hG, h⟩ := jet_limit (E := Shell) (hc.prod isClosed_univ) (hv.prod (convex_univ ..)) F hF
  refine ⟨radial G, radial_radial G, COn.radial (fun _ hx => hG _ ⟨hx.1, trivial⟩), ?_⟩
  intro x hx y hy
  have hne := (tube_wide _ (hy.mem_closed (isClosed_tube hc) hx)).2
  have hd := CvJet.fixed (k := k) (contDiffAt_rad hne) hy
  have hj := (h (rad x) (hx.mono fun h => ⟨h.1, trivial⟩) _ hd.val).comp hd
  refine hj.congr ?_ EventuallyEq.rfl
  evt [hr, hx]
  have hn : ∀ᶠ z : Shell in 𝓝 x, z.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_ne_nhds (tube_wide _ hx).2)
  filter_upwards [hn] with z hz
  have he := (rad_mem (mem_univ _) hz).2
  norm_num [F, χ, he, hr.rad]

lemma cv_diffAng {s : Set Plane} {f : ℋ (Shell → E)} {g : Shell → E}
    {h : ℋ ℝ} {x : Shell} (hx : x ∈ tube s)
    (hh : Cv h 0) (hne : Ev (0 < h))
    (hg : CAt 1 g x)
    (hf : ∀ y : ℋ Shell, Ev (y ∈ tube s) → Cv y x → CvJet 1 f y g x)
    (i : Fin 3) :
    Cv (diffAng h i f x) (dang i g x) := by
  let R := fun t => roll i t x
  have hr : CAt 1 R 0 := by unfold R CAt; fun_prop
  have hz : R 0 = x := roll_zero _ _
  have hu (t : ℋ ℝ) (ht : Cv t 0) :
      CvJet 1 (f ∘ R) t (g ∘ R) 0 := by
    have hR := CvJet.fixed hr ht
    refine CvJet.comp ?_ hR
    have hy := hR.val
    rw [hz] at hy ⊢
    exact hf (R t) (Ev.all (roll_mem i _ hx)) hy
  have hn : Cv (-h) 0 := by simpa using hh.neg
  have hv : Cv ((2*h)⁻¹ • (h - -h)) 1 :=
    Cv.congr_ev cv_const (by evt [hne]; rw [sub_neg_eq_add, ← two_mul,
      smul_eq_mul, inv_mul_cancel₀ (ne_of_gt (by positivity))])
  have hd : HasDerivAt (g ∘ R) (dang i g x) 0 := hasDerivAt_roll_zero i hg.diff1
  rw [← hd.deriv, deriv]
  exact CvJet.secant hu hn hh hv

/-! ## Exhaustion and passage to limit -/

namespace Zone
variable (D : Zone)

lemma closed_world : IsClosed D.world := by
  rw [world]; split
  · exact (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.add continuous_snd))
  · exact D.closed

lemma convex_world : Convex ℝ D.world := by
  rw [world]; split
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · exact (convex_Iic D.pEnd) hx.1 hy.1 ha hb hab
    · change 0 ≤ a*x.1 + b*y.1 + (a*x.2 + b*y.2)
      rw [add_add_add_comm, ← mul_add, ← mul_add]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  · exact D.convex

def stage (j : ℕ) : Zone :=
  ⟨D.tri, D.pEnd, if D.tri then max D.qEnd j else D.qEnd⟩

lemma stage_sub (j : ℕ) : (D.stage j).set ⊆ D.world := by
  rw [world]; split
  · exact fun _ hx => ⟨hx.1.2, sum_nonneg hx⟩
  · rename_i h; simp only [stage, ite_eq_right h]; exact Subset.rfl

lemma stage_thick (hd : D.Thick) (j : ℕ) : (D.stage j).Thick :=
  have he : D.qEnd ≤ (D.stage j).qEnd := by
    by_cases h : D.tri <;> simp [stage, h]
  ⟨(D.start_anti he).trans_lt hd.1, hd.2.trans_le he⟩

lemma cover {x : ℋ Shell} (hx : Ev (x ∈ tube D.world)) (hb : x ≪₀ 1) :
    Ev (x ∈ tube (D.stage Cur.n).set) := by
  rw [world] at hx
  split at hx
  · rename_i he
    obtain ⟨C, _, hb⟩ := hb.qfst.qsnd.qbound
    have hn : Ev (C ≤ Cur.n) :=
      (tendsto_natCast_atTop_atTop.comp follows_n).eventually (eventually_ge_atTop C)
    evt [hx, hb, hn]
    refine ⟨⟨⟨?_, hx.1.1⟩, ?_, ?_⟩, hx.2⟩
    · simp only [stage, start, ite_eq_left he]
      vprice [hx.1.2]
    · simp only [stage, start, ite_eq_left he]
      vprice [hx.1.2]
    · simp only [stage, ite_eq_left he]
      exact le_max_of_le_right ((le_abs_self _).trans (hb.trans hn))
  · rename_i he; simpa only [stage, ite_eq_right he]

end Zone

def mesh (j : ℕ) := (1/2 : ℝ)^j

lemma mesh_ok (j : ℕ) : 0 < mesh j ∧ mesh j ≤ 1 :=
  ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

lemma mesh_cv : Cv (mesh Cur.n) 0 :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp follows_n

structure Result (k : ℕ) (D : Zone) (c : System ι κ) (a : Shell → Vec ι)
    (b : Shell → Vec κ) (R : ℝ) (g : Section ι κ) : Prop where
  radial : Radial g
  reg : COn k g (tube D.world)
  bound : ∀ x ∈ tube D.world, ∀ w : Word, w.length ≤ k → ‖pds w g x‖ ≤ R
  pde : ∀ x ∈ tube D.world, PDEAt 1 c g x ∧
    (x.1.1 = D.start x.1.2 → (g x).1 = a x) ∧
    (x.1.2 = D.start x.1.1 → (g x).2 = b x)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Here `D,c` and all system inputs are ordinary, fixed. -/
lemma take_limit {k : ℕ} (hk : 1 ≤ k) (hl : 2*(k+1) ≤ l)
    {D : Zone} {c : System ι κ} {a : Shell → Vec ι}
    {b : Shell → Vec κ} {R : ℝ}
    (hc : ∀ y ∈ tube D.world ×ˢ Metric.closedBall 0 r, ContinuousAt c y)
    (h : ∀ j, ∃ v, Approx l (D.stage j) c a b (mesh j) r R v) :
    ∃ g, Result k D c a b R g := by
  choose v hv using h
  let f : ℋ (Section ι κ) := v Cur.n
  have hr : Ev (Radial f) := Ev.all (hv Cur.n).sol.radial

  -- Extract a limit retaining the bound.
  have hw (w : Word) (hn : w.length ≤ k+1) : cost w ≤ l :=
    (cost_le w).trans ((Nat.mul_le_mul_left 2 hn).trans hl)
  have hf (y : ℋ Shell) (hy : Ev (y ∈ tube D.world)) (hb : y ≪₀ 1) :
      OB (k+1) f y 1 := by
    have hz := D.cover hy hb
    refine Gauge.Sym.of_one_cost (UCAt.of_ev ?_) ?_
    · evt [hz]
      exact ((hv Cur.n).sol.reg _ (tube_wide _ hz)).lower
        (by exact_mod_cast (by omega : k+1 ≤ l+6))
    · intro w hn _
      refine ⟨R, ?_⟩
      evt [hz]
      rw [abs_one, mul_one]
      exact (hv Cur.n).bound w (hw w (by exact_mod_cast hn)) y hz
  obtain ⟨g, hg, hreg, hcv⟩ := radial_limit D.closed_world D.convex_world f hr hf
  have cover (x) (hx : x ∈ tube D.world) := D.cover (Ev.all hx) (Gauge.Dom.const _)
  refine ⟨g, hg, hreg, ?_, ?_⟩
  · intro x hx w hn
    refine le_of_tendsto ((hcv x (Ev.all hx) x cv_const).cv w (by exact_mod_cast hn)).norm ?_
    exact (cover x hx).mono fun h => (hv Cur.n).bound w (hw w (by omega)) _ h

  -- Pointwise PDE: each argument of the RHS converges.
  intro x hx
  have hk' : (1 : ℕ∞) ≤ k := by exact_mod_cast hk
  have hj := hcv x (Ev.all hx) x cv_const
  have hn : ‖g x‖ ≤ r := le_of_tendsto hj.val.norm
    ((cover x hx).mono fun h => (hv Cur.n).check [] (Nat.zero_le _) x h)
  have hm : Cv (c (x, f x)) (c (x, g x)) :=
    Cv.post (cv_const.prodMk_nhds hj.val)
      (hc _ ⟨hx, mem_closedBall_zero_iff.mpr hn⟩)
  have hd : Cv (slopeJet (mesh Cur.n) f x) (fun i => dang i g x) :=
    tendsto_pi_nhds.mpr (cv_diffAng hx mesh_cv (Ev.all (mesh_ok _).1)
      ((hreg x hx).lower hk') (fun y hy hv => (hcv y hy x hv).lower hk'))
  have hrhs := Cv.post (hm.prodMk_nhds hd)
    (contDiff_rhs (n := 1)).continuous.continuousAt
  have hp (e : Edge) : Cv (pd e.idx f x) (pd e.idx g x) :=
    hj.cv [e.idx] (by simpa using hk')
  have he : ((du g x).1, (dy g x).2) = (c (x, g x)).rhs (fun i => dang i g x) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hp .first).fst_nhds.prodMk_nhds (hp .second).snd_nhds) hrhs ?_
    refine (cover x hx).mono ?_
    intro _ hz
    have h := (hv Cur.n).sol.eqn x (tube_wide _ hz)
    simp only [Trial.rhs, Trial.medium, rad_eq hx.2, sub_self, zero_smul, sub_zero] at h
    exact h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  refine ⟨⟨h1, (one_smul ℝ _).trans h2⟩, ?_, ?_⟩
  -- Boundary values pass more directly.
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq hj.val.fst_nhds tendsto_const_nhds
      ((cover x hx).mono ?_)
    intro _ hz
    simpa only [one_smul, rad_eq hx.2] using
      (hv Cur.n).sol.fst x (tube_wide _ hz) h
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq hj.val.snd_nhds tendsto_const_nhds
      ((cover x hx).mono ?_)
    intro _ hz
    simpa only [one_smul, rad_eq hx.2] using
      (hv Cur.n).sol.snd x (tube_wide _ hz) h

lemma tame_sub {c : ℋ (System ι κ)} {s t : ℋ (Set Plane)}
    (hc : Tame n c s d δ r)
    (ht : Ev (t ⊆ s)) :
    Tame n c t d δ r := by
  have hs {x : ℋ Shell} (hx : Ev (x ∈ tube t)) : Ev (x ∈ tube s) :=
    (ht.and hx).mono fun h => tube_mono h.1 h.2
  exact ⟨hc.radius, hc.d_nonneg, fun x hx => hc.bounds x (hs hx),
    fun x hx => hc.small x (hs hx), fun x hx => hc.f_y x (hs hx)⟩

/-- Uniform existence on thick boxes, and on wedges (where `D.qEnd`
just needs to ensure an initial thick triangle). -/
public theorem exists_solution {k n : ℕ} (hk : 1 ≤ k) (hn : 2*k+48 ≤ n)
    {D : ℋ Zone} (hd : Ev D.Thick) {M : ℝ} (hM : Ev (D.pEnd ≤ M))
    {δ : ℋ ℝ} (hδ : Small δ)
    {c : ℋ (System ι κ)} {d : State ι κ} {r : ℝ}
    (hc : Tame n c D.world d δ r)
    {a : ℋ (Shell → Vec ι)} {b : ℋ (Shell → Vec κ)}
    (ha : ∀ x : ℋ Shell, Ev (x ∈ tube D.world ∧ x.1.1 = D.start x.1.2) → OB n a x δ)
    (hb : ∀ x : ℋ Shell, Ev (x ∈ tube D.world ∧ x.1.2 = D.start x.1.1) → OB n b x δ) :
    ∃ v : ℋ (Section ι κ),
      (Ev (Radial v ∧ ∀ x ∈ tube D.world, PDEAt 1 c v x ∧
        (x.1.1 = D.start x.1.2 → (v x).1 = a x) ∧
        (x.1.2 = D.start x.1.1 → (v x).2 = b x))) ∧
      ∀ x : ℋ Shell, Ev (x ∈ tube D.world) → OB k v x δ := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l+8 := ⟨n-8, by omega⟩
  push_cast at ha hb
  -- First allow any infinite multiplier in the bound.
  -- Use underspill only *after* the limit in each fixed system.
  have big (B : ℋ ℝ) (hB : ¬ B ≪₀ 1) (_ : Ev (1 ≤ B)) :
      Ev (∃ g, Result k D c a b (|B| * |δ|) g) := by
    have happ : Ev (∀ j, ∃ v, Approx l (D.stage j) c a b (mesh j) r (|B| * |δ|) v) := by
      refine Ev.forall_iff.mpr fun j => ?_
      refine approximate (by omega)
        (hd.mono fun h => D.stage_thick h j) hM hδ
        (tame_sub hc (Ev.all (fun hx => D.stage_sub j hx))) ?_ ?_ (Ev.all (mesh_ok _)) hB
      · exact fun x hx => ha x (hx.mono fun h => ⟨tube_mono (D.stage_sub j) h.1, h.2⟩)
      · exact fun x hx => hb x (hx.mono fun h => ⟨tube_mono (D.stage_sub j) h.1, h.2⟩)
    evt [hc.reg, happ] with hc happ
    exact take_limit hk (by omega) (fun _ hx => (hc _ hx).continuousAt) happ
  obtain ⟨B, hB, h⟩ := Gauge.Dom.underspill
    (p := fun B => ∃ g, Result k D c a b (|B| * |δ|) g) big
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp (h.mono fun h => h.2)
  refine ⟨g, hg.mono (fun h => ⟨h.radial, h.pde⟩), ?_⟩
  intro x hx
  refine Gauge.Sym.of_one_cost (UCAt.of_ev ((hg.and hx).mono fun h => h.1.reg _ h.2)) ?_
  intro w hw _
  have hh : B*δ ≪₀ δ := hB.qunitmul Gauge.Dom.refl
  apply hh.mono_left
  evt [hg, hx]
  rw [Real.norm_eq_abs, abs_mul]
  exact hg.bound _ hx w (by exact_mod_cast hw)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
