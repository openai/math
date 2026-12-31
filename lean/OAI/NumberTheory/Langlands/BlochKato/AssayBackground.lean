module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.AssayMove
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-! # Background variation on passive charts -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory Filter
open scoped Topology RealInnerProductSpace

private lemma abs_sum {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |∑ i, f i| ≤ ∑ i, g i :=
  (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => h _)

private lemma weight {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Measurable h) {C : ℝ} (hb : ∀ z, |h z| ≤ C) :
    |(∫ z, f z * h z ∂μ) - ∫ z, g z * h z ∂μ| ≤ (∫ z, |f z - g z| ∂μ) * C := by
  have bd (a) (z) : ‖a * h z‖ ≤ |a| * C := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)
  have hi (u) (hu : Integrable u μ) : Integrable (fun z => u z * h z) μ :=
    (hu.abs.mul_const C).mono' (hu.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun z => bd _ _)
  rw [← integral_sub (hi _ hf) (hi _ hg), ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hf.sub hg).abs.mul_const C) (Eventually.of_forall ?_)
  intro z; dsimp; rw [← sub_mul]; exact bd _ _

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  {F : Fan} {L : Lottery}

lemma Pickup.vec_sq_le (v : Pickup G F L) (B : Surface G) :
    ‖B.score.vec v.f‖ ^ 2 ≤ v.charge B := by
  refine le_add_of_nonneg_right (L.avg_nonneg fun k => Finset.sum_nonneg fun p _ =>
    integral_nonneg fun z => ?_)
  rw [Curve.pair_self]; exact sq_nonneg _

lemma Engine.Works.paired (h : E.Works) {Y Z : Lab finiteKit} (e : Gate (Y.prod Z) A)
    {x y} (hx : x ∈ (E.free Y).dom) (hy : y ∈ (E.free Z).dom) :
    push e (x ⊗ₑ y) ∈ (E.free A).dom := by
  rw [DegreePair.mem_dom_iff_side] at *
  exact fun j => ((h.remote_only j).law.push_mem ..).mpr
    (((h.remote_only j).adds.dom ..).mpr ⟨hx j, hy j⟩)

lemma Engine.Sound.bg_bound (h : E.Sound) {v : Pickup G F L} {t : Tilts G F L A}
    (good : ∀ p ∈ F.primes, p ∈ B.good)
    (hv : v.Valid B t) {C q : ℝ} (hc : v.charge B ≤ q) (hn : 0 ≤ C)
    (hb : ∀ k p z j, |(v.curve k p z).curv j| ≤ C)
    {Y Z : Lab finiteKit} (e : Gate (Y.prod Z) A)
    {x y a b} (hx : ((E.free Y).mix 1 1).SlopeLe x a) (hy : ((E.free Z).mix 1 1).SlopeLe y b) :
    |E.background v (push e (x ⊗ₑ y)) - E.background v (push e (x ⊗ₑ 0))| ≤
      (100 * Real.sqrt q +
        ∑ p : F.primes, ∑ j : F.mesh.Index, 100 * Real.sqrt j * logPrime p * C) *
      (b * dist y 0) := by
  rw [Engine.background, Engine.background, add_mul, add_sub_add_comm]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← inner_sub_left]
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [← dist_eq_norm]
    exact (mul_le_mul (h.background.spectral hx hy e)
      (Real.le_sqrt_of_sq_le ((v.vec_sq_le B).trans hc)) (norm_nonneg _)
      (dist_nonneg.trans (h.background.spectral hx hy e))).trans_eq (by ring)
  · simp only [Pickup.read, ← Lottery.avg_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine L.abs_avg_le (fun k => abs_sum fun p => abs_sum fun j => ?_)
    have hp := good _ p.property
    have hr := F.mesh.pos _ j.property

    have z : 0 ∈ (E.free Z).dom := ⟨h.free.h.zero_mem _, h.free.v.zero_mem _⟩
    exact (weight (h.energy.dark hp hr (h.paired e hx.mem hy.mem))
      (h.energy.dark hp hr (h.paired e hx.mem z)) (hv.meas ..) (fun z => hb _ _ z _)).trans
      ((mul_le_mul_of_nonneg_right (h.background.dark hp hr hx hy e) hn).trans_eq (by ring))

end

namespace Assay

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : UFrame I} {E : ∀ i, Engine (B i)}
  {P : ∀ i, Plan (E i).remote (A i)} {c : ∀ i, Chart (E i).X (A i) V}
  {F : Fan} {T : ∀ i, Tilts (G i) F (P i).both (A i)}
  {lam rate : ℝ} {g : Bool → V} {net : ℝ}

lemma Loaded.reading (h : Loaded U E P c lam rate) (a : Aim U E P c T g net)
    {s w q} (v : AimSensor U E P c T s w q) :
    Deriv U (fun i x => (E i).background (s i) ((c i).pt x) +
      (E i).signal (P i) (T i) (s i) ((c i).pt x)) w := by
  obtain ⟨C, hc⟩ := v.bounded
  let M := 100 * Real.sqrt (q+1) +
    ∑ p : F.primes, ∑ j : F.mesh.Index, 100 * Real.sqrt j * logPrime p * |C|
  let o := fun i => push (c i).e ((c i).y ⊗ₑ 0)
  have quiet (x) : Tendsto (fun i => (E i).background (s i) ((c i).pt x) -
      (E i).background (s i) (o i)) U.f (𝓝 0) := by
    obtain ⟨b, hs, -, hd⟩ := h.flat.quiet x
    have lim := hd.const_mul M
    rw [mul_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [h.sound, a.allows, v.valid, v.charge _ (lt_add_one _), hc, h.regular a, hs]
      with i hi ht hv hq hb hr hs
    exact hi.bg_bound ht.good hv hq (abs_nonneg C)
      (fun _ _ _ _ => (hb ..).trans (le_abs_self C)) (c i).e hr.choose_spec hs
  refine v.response.transfer fun x => ?_
  have lim := (quiet x).sub (quiet 0)
  rw [sub_self] at lim
  refine lim.congr fun i => ?_
  ring

end Assay
end OAI.NumberTheory.Langlands.BlochKato
