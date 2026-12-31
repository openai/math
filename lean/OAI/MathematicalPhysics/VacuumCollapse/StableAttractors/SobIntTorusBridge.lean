module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntRepresentation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound

-- internal

/-!
# Integer Sobolev norms: torus vs intrinsic

On periodic fields, `MemH` of an oversized cube captures all derivatives,
including across the seams of the fundamental cube. Given membership,
even the interior norm on the fundamental cube is an equivalent norm.

In detail (first complex fields):

* Given torus data of integer order n, represent the data and each
  derivative word in L² (`jet_repr`). This gives intrinsic membership
  on bounded sets (`memH_reprD`) and we bound the cost (`readCost`).
* Conversely, given a periodic field in `MemH` on the oversized
  cube `Ω`, each word applied to its coefficients has an L²
  representative there — hence a genuine L² Fourier series. For this
  last step (`represented_has`), we use that there exists a test in
  the oversized cube whose periodization is 1: window the representative
  with that test and periodize the product. Uniqueness on the fundamental
  cube then gives control by intrinsic derivatives there (`MemH.bd_fc`,
  `writeCost`).

For continuous vector fields with finite-dimensional fiber we transfer
these estimates via an Auerbach basis (reading) and the definition of
the norm by dual projections (writing). In particular `has_nat_iff_hAt`:
for a periodic field, torus membership is equivalent to being intrinsically
Sobolev locally.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Torus

variable {d n : ℕ} {s : Set (X d)} {u v : D d} {f g : X d → ℂ}
  {r R : ℝ}

def readCost (d n : ℕ) (R : ℝ) : ℝ := /-impl-/
  √(hWords d n).card *
    (restrict_Lp (E := ℂ) (s := Metric.closedBall (0 : X d) R) Metric.isBounded_closedBall).choose

lemma readCost_nonneg (d n : ℕ) (R : ℝ) : 0 ≤ readCost d n R := /-impl-/
  mul_nonneg (Real.sqrt_nonneg _)
    (restrict_Lp Metric.isBounded_closedBall).choose_spec.1.le

def writeCost (d n : ℕ) : ℝ := /-impl-/ (d+1 : ℝ)^n

lemma writeCost_nonneg (d n : ℕ) : 0 ≤ writeCost d n := /-impl-/ pow_nonneg (by positivity) _

-- begin internal

private lemma lp_repr (hs : Bornology.IsBounded s) (u : D d) :
    MemLp (reprD u) 2 (volIn s) :=
  (per_reprD u).memLp_restrict (memLp_reprD u) (hs.subset interior_subset)

private lemma jet_repr (hu : (tor d).Has (n : ℝ) u) (hs : Bornology.IsBounded s) :
    WJet n s (reprD u) (fun w => reprD (dps w u)) := by
  have h (w : List (Fin d)) (hw : w.length ≤ n) : (tor d).Has 0 (dps w u) :=
    (hu.dps w).lower (sub_nonneg.mpr (by exact_mod_cast hw))
  refine ⟨EventuallyEq.rfl, lp_repr hs _, fun w hw i => ?_⟩
  exact (repIn_dp_iff (repIn_reprD (h w hw.le))
    (lp_repr hs _) (lp_repr hs _) i).mp (repIn_reprD (h (i::w) hw))

-- end internal

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.memH_reprD (hu : (tor d).Has (n : ℝ) u)
    (hs : Bornology.IsBounded s) : MemH n (reprD u) s := /-impl-/
  (jet_repr hu hs).mem

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.ae_dps (hu : (tor d).Has (n : ℝ) u)
    (hs : Bornology.IsBounded s) {w : List (Fin d)} (hw : w.length ≤ n) :
    reprD (dps w u) =ᵐ[volIn s] wpds s w (reprD u) := /-impl-/
  ((jet_repr hu hs).ae hw).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.hNorm_reprD (hu : (tor d).Bd (n : ℝ) u r)
    (hs : s ⊆ Metric.closedBall 0 R) :
    hNorm n (reprD u) s ≤ readCost d n R * r := /-impl-/ by
  rw [readCost, mul_assoc]
  apply hNorm_bound
  intro w hw
  have hb : (tor d).Bd 0 (Torus.dps w u) r :=
    (hu.dps w).lower (sub_nonneg.mpr (by exact_mod_cast hw))
  rw [← mae_lp (hu.has.ae_dps (Metric.isBounded_closedBall.subset hs) hw)]
  have sp := (restrict_Lp (E := ℂ) (s := Metric.closedBall (0 : X d) R)
    Metric.isBounded_closedBall).choose_spec
  obtain ⟨hm, hle⟩ := sp.2 (per_reprD (Torus.dps w u)) (memLp_reprD _)
  rw [norm_reprD hb.has, ← lpNorm_two_eq_sqrt hm] at hle
  exact (mono_measure_lp hm (Measure.restrict_mono (interior_subset.trans hs) le_rfl)).trans
    (hle.trans (mul_le_mul_of_nonneg_left hb.norm_le sp.1.le))

-- begin internal

private abbrev Ω (d : ℕ) := Metric.ball (0 : X d) (2 * π)

private lemma subΩ : cube d ⊆ Ω d :=
  (cube_subset_ball d).trans (Metric.closedBall_subset_ball (by linarith [Real.pi_pos]))

private lemma represented_has (h : RepIn u f (Ω d)) (hf : MemLp f 2 (volIn (Ω d))) :
    (tor d).Has 0 u := by
  have cover : univ ⊆ cell (Ω d) := by
    rw [cell, Metric.isOpen_ball.interior_eq, ← orbit_cube d]
    exact orbit_mono subΩ
  have one : Test (1 : X d → ℂ) := ⟨fun _ _ => rfl, contDiff_const⟩
  obtain ⟨b, hb, cb, sb, eb⟩ := one.exists_roll ((subset_univ _).trans cover)
  have sp : Function.support (b * f) ⊆ interior (Ω d) :=
    (Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans sb)
  have lb (p) : MemLp b p (volIn (Ω d)) :=
    (hb.continuous.memLp_of_hasCompactSupport cb).restrict _
  have mg : MemLp (b * f) 2 volume := by
    rw [← indicator_eq_self.mpr sp, memLp_indicator_iff_restrict isOpen_interior.measurableSet]
    exact (lb ⊤).mul hf
  have hi : Integrable (b * f) :=
    (integrableOn_iff_integrable_of_support_subset sp).mp ((lb 2).integrable_mul hf)
  have eq : u = fc (roll (b * f)) := by
    funext k
    have hw := test_wave (-k)
    have he := h (wave (lat (-k)) * b) (hw.2.mul hb) cb.mul_left
      (tsupport_mul_subset_right.trans sb)
    have hroll : roll (wave (lat (-k)) * b) = wave (lat (-k)) :=
      (hw.1.mul_roll b).trans (by rw [eb]; simp)
    rw [hroll, fc_wave, pair_single, neg_neg, mul_one] at he
    rw [fc_roll hi, he, lat_neg]
    simp only [Pi.mul_apply, ft, mul_assoc]
  rw [eq]
  exact has_fc (memLp_roll Metric.isBounded_ball (sp.trans interior_subset) mg)

private lemma μle : μ d ≤ volIn (cube d) := by
  rw [volIn, interior_cube, ← Measure.restrict_congr_set (cube_ae_ball d)]
  exact μ_le_restrict d

private lemma lpμ (hf : MemH n f (Ω d)) : MemLp f 2 (μ d) :=
  (hf.mono subΩ).lp.mono_measure μle

-- end internal

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MemH.bd_fc (hf : MemH n f (Metric.ball 0 (2 * π))) (hp : Per f) :
    (tor d).Bd n (fc f) (writeCost d n * hNorm n f (cube d)) := /-impl-/ by
  rw [← zero_add (n : ℝ)]
  apply bd_of_dps
  intro w hw
  have hm := lpμ hf
  have hu := represented_has ((repIn_fc hp hm).dps hf hw) (hf.lp_wpds hw)
  have hc := hf.mono subΩ
  have hr := lp_repr (isBounded_cube d) (dps w (fc f))
  have he := (repIn_reprD hu).unique ((repIn_fc hp hm).dps hc hw) hr (hc.lp_wpds hw)
  refine HScale.bd_iff.mpr ⟨hu, ?_⟩
  rw [← norm_reprD hu, ← lpNorm_two_eq_sqrt (memLp_reprD _)]
  apply (mono_measure_lp hr μle).trans
  rw [mae_lp he]
  exact lpNorm_wpds_le _ _ hw

-- begin internal

private lemma repr_ae (hp : Per f) (hm : MemLp f 2 (μ d)) (hs : Bornology.IsBounded s) :
    reprD (fc f) =ᵐ[volIn s] f :=
  (repIn_reprD (has_fc hm)).unique (repIn_fc hp hm) (lp_repr hs _)
    (hp.memLp_restrict hm (hs.subset interior_subset))

-- end internal

lemma memH_periodic_iff (hp : Per f) :
    MemH n f (Metric.ball 0 (2 * π)) ↔ MemLp f 2 (μ d) ∧ (tor d).Has n (fc f) := /-impl-/ by
  constructor
  · exact fun hf => ⟨lpμ hf, (hf.bd_fc hp).has⟩
  · rintro ⟨hf, h⟩
    exact (h.memH_reprD Metric.isBounded_ball).congr (repr_ae hp hf Metric.isBounded_ball)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {h : X d → E}

-- begin internal

private lemma toMem (hh : Bd (n : ℝ) h r) (hs : s ⊆ Metric.closedBall 0 R) :
    MemH n h s ∧ hNorm n h s ≤ (Module.finrank ℝ E * readCost d n R) * r := by
  have hb := Metric.isBounded_closedBall.subset hs
  let L i := Complex.ofRealCLM.comp (Auer.proj E i)
  let M i := (Auer.incl E i).comp Complex.reCLM
  have bd (i) : (tor d).Bd n (fc (L i ∘ h)) r := hh.proj_unit (Auer.proj_le E i)
  have hm (i) := (bd i).has.memH_reprD hb
  have he (i) := repr_ae (hh.has.per.comp (L i))
    (memLp_μ ((L i).continuous.comp hh.has.cont) 2) hb
  obtain ⟨hmh, hb'⟩ := memH_of_decomp M (fun i => (hm i).congr (he i))
    (fun x => (Auer.sum (h x)).symm)
  refine ⟨hmh, hb'.trans ((Finset.sum_le_sum (g := fun _ => readCost d n R * r)
    (fun i _ => ?_)).trans_eq (by simp [mul_assoc]))⟩
  have hM : ‖M i‖ ≤ 1 := (M i).opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (Auer.norm_incl_le E i z.re).trans (Complex.abs_re_le_norm z)
  rw [← (hm i).norm_congr (he i)]
  exact (mul_le_of_le_one_left (hNorm_nonneg ..) hM).trans ((bd i).hNorm_reprD hs)

-- end internal

lemma Has.hOn (hh : Has (n : ℝ) h) (hs : Bornology.IsBounded s) :
    HOn n h s := /-impl-/ by
  obtain ⟨_, hr⟩ := hs.subset_closedBall 0
  exact ⟨(toMem hh.bd hr).1, hh.cont.continuousOn⟩

lemma Has.hAt (hh : Has (n : ℝ) h) (x : X d) : HAt n h x := /-impl-/
  ⟨_, Metric.ball_mem_nhds x one_pos, hh.hOn Metric.isBounded_ball⟩

lemma Bd.hNorm_le (hh : Bd (n : ℝ) h r) (hs : s ⊆ Metric.closedBall 0 R) :
    hNorm n h s ≤ (Module.finrank ℝ E * readCost d n R) * r := /-impl-/
  (toMem hh hs).2

-- begin internal

private lemma toBd (hh : HOn n h (Ω d)) (hp : Per h) :
    Bd n h (writeCost d n * hNorm n h (cube d)) := by
  refine bd_of_proj hp ?_ ?_
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨k, hk, _⟩ := existsUnique_cube x
    have hc := hh.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (subΩ hk))
    have he : h = h ∘ (· + step k) := funext fun y => (hp y k).symm
    rw [he]
    exact hc.comp (f := (· + step k)) (continuousAt_id.add continuousAt_const)
  · intro L hL
    let M := Complex.ofRealCLM.comp L
    have hM : ‖M‖ ≤ 1 :=
      M.opNorm_le_bound zero_le_one fun y => by
        simpa [M] using L.le_of_opNorm_le hL y
    apply ((hh.mem.clm M).bd_fc (hp.comp M)).mono
    apply mul_le_mul_of_nonneg_left _ (writeCost_nonneg ..)
    exact ((hh.mem.mono subΩ).norm_clm M).trans (mul_le_of_le_one_left (hNorm_nonneg ..) hM)

-- end internal

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HOn.torus (hh : HOn n h (Metric.ball 0 (2 * π))) (hp : Per h) :
    Has n h := /-impl-/
  (toBd hh hp).has

lemma has_nat_iff :
    Has (n : ℝ) h ↔ Per h ∧ HOn n h (Metric.ball 0 (2 * π)) := /-impl-/
  ⟨fun hh => ⟨hh.per, hh.hOn Metric.isBounded_ball⟩, fun h => h.2.torus h.1⟩

lemma has_nat_iff_hAt :
    Has (n : ℝ) h ↔ Per h ∧ ∀ x, HAt n h x := /-impl-/ by
  refine ⟨fun hh => ⟨hh.per, hh.hAt⟩, fun hh => has_nat_iff.mpr ⟨hh.1, ?_⟩⟩
  exact (hOn_of_hAt (isCompact_closedBall _ _) (fun x _ => hh.2 x)).mono Metric.ball_subset_closedBall

lemma Has.hnorm_le (hh : Has (n : ℝ) h) :
    hnorm n h ≤ writeCost d n * hNorm n h (cube d) := /-impl-/
  (toBd (hh.hOn Metric.isBounded_ball) hh.per).le

variable (E) in
lemma torus_bd_contDiff (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃h : X d → E⦄ ⦃r : ℝ⦄,
      Per h → ContDiff ℝ n h →
      (∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ cube d, ‖pds w h x‖ ≤ r) →
      Bd n h (C * r) := /-impl-/ by
  let s := interior (cube d)
  refine ⟨writeCost d n * (√(hWords d n).card * √(volume.real s)),
    mul_nonneg (writeCost_nonneg ..) (by positivity), ?_⟩
  intro h r hp hc hb
  have hh : HOn n h (Ω d) :=
    (COn.hOn (fun _ _ => hc.contDiffAt) (isCompact_closedBall _ _)).mono Metric.ball_subset_closedBall
  have hr : 0 ≤ r :=
    (norm_nonneg _).trans (hb [] (Nat.zero_le _) 0 (mem_cube_of_lt (by simpa using Real.pi_pos)))
  have hs : volume s ≠ ⊤ := ((isBounded_cube d).subset interior_subset).measure_lt_top.ne
  apply (toBd hh hp).mono
  rw [mul_assoc (writeCost d n)]
  exact mul_le_mul_of_nonneg_left
    (hNorm_jet (fun _ _ => hc.contDiffAt) hs
      (fun w hw x hx => hb w hw x (interior_subset hx)) hr).2 (writeCost_nonneg ..)

end Torus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
