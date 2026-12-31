module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene.MicroClassicalTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave.MicroClassicalWKB
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalOscillate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Response at high transverse frequency

Internal file for `Crossing`, continuing `Trace`.

For fixed transverse covector ξ ≠ 0, we examine a moment `response`
(cosine pairing against w after inserting the weight) at frequency
`(σ, 0, kξ)` with k large.

* When |σ| ≪ k, WKB elliptic substitution with the transposed PDE
  gives the leading term, a Fourier moment on the source line
  weighted by the inverse principal symbol, and even decay as
  |σ| grows in this regime.
* For |σ| comparable or larger, wavefront control already
  gives rapid decay.
* Dominated convergence thus also gives asymptotics after restricting
  to s = 0 by Fourier inversion (`Good.inverse_sample`).
* We also need control after parameter derivatives; we keep these
  throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Classical ContDiff Accelerate FastAdditive

open Real TransWave

-- Include a (normalized) frequency in the parameter.

abbrev P := Plane × Pt

/-! ### Oscillatory integrals of smooth families -/

section Smooth

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E I] [Fintype I] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
  {U : Set P} {a : P × E → ℝ}

include I

private lemma one_pw :
    PWOn (fun _ : Unit => fun _ => (1 : ℝ)) U (Set.univ : Set E) :=
  fun _ _ _ _ => pwAt_fixed (Eventually.of_forall fun _ => contDiffAt_const)

lemma integral_smooth (o : IsOpen U) (ha : TestFamily U Set.univ a) :
    COn ⊤ (fun p => ∫ x, a (p, x)) U := by
  simpa [probe, seq] using (((one_pw.probe_action o isOpen_univ).test_family o ha).smooth ((), 0))

lemma osc_smooth (o : IsOpen U) (ha : TestFamily U Set.univ a)
    {ψ : P × E → ℝ} (hc : ContDiff ℝ ∞ ψ) (t : ℝ) :
    COn ⊤ (fun p => ∫ x, cos (ψ (p, x) + t) * a (p, x)) U := by
  apply integral_smooth o (a := fun z => cos (ψ z + t) * a z)
  obtain ⟨S, c, hS, s⟩ := ha.supp
  exact ⟨fun x hx => (hc.add contDiff_const).cos.contDiffAt.mul (ha.smooth x hx),
    S, c, hS, fun p hp x hx => s p hp x (right_ne_zero_of_mul hx)⟩

lemma osc_rapid (o : IsOpen U) (ha : TestFamily U Set.univ a)
    {K} (cK : IsCompact K) (hK : K ⊆ U)
    {ψ : P × E → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hf : ∀ p ∈ K, ∀ x, Axes.tr (fderiv ℝ (fun y => ψ (p, y)) x) 1 ≠ 0)
    (w : List (Fin 2 ⊕ Fin 4)) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k t, (1 + |k|) ^ m * |pds w
      (fun p => ∫ x, cos (k * ψ (p, x) + t) * a (p, x)) p| ≤ C := by
  let i := ContinuousLinearMap.id ℝ ℝ
  obtain ⟨S, c, hS, s⟩ := ha.supp
  have A : TestFamily U S (fun z => a z • i) := by
    refine ⟨fun z hz => (ha.smooth z hz).smul contDiffAt_const, S, c, Set.Subset.rfl, ?_⟩
    intro p hp x hx
    exact s p hp x (fun h => hx (by rw [h, zero_smul]))
  obtain ⟨C, b⟩ := one_pw.oscillate_rapid o isOpen_univ .rep cK hK c hS
    (fun _ _ => hc.contDiffAt)
    (fun p hp x _ => ⟨hf p hp x, (uniform_const 1 (p, x)).not_front⟩) w A m
  exact ⟨C, fun p hp k t => by
    simpa [seq, opRead, i] using b p hp () 0 k t⟩

end Smooth

variable {ι : Type} [Fintype ι] (S : Scene ι)

/-! ### Setting up WKB on the enlarged parameter space -/

def waveP : TransWave 3 P ι where
  a i j z := S.a i j (z.1.1, z.2)
  b i z := S.b i (z.1.1, z.2)
  c z := S.c (z.1.1, z.2)

def fieldP : Unit → 𝒲 (P × Pt → Col ι) := fun _ => fun z => S.w (z.1.1, z.2)
def amp (z : P × Pt) := S.h (z.1.1, z.2)
def phase (z : P × Pt) := z.1.2 ⬝ᵥ z.2

lemma phase_grad (z) : grad phase z = z.1.2 := grad_plane Prod.snd z
lemma phase_smooth : ContDiff ℝ ∞ phase := by
  unfold phase
  simp only [← Axes.dot_pi, ← Axes.dotL_apply]
  exact ((Axes.dotL Pt).contDiff.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd

def poly (v : Plane) (x ζ : Pt) := ∑ i, ∑ j, S.a i j (v, x) * ζ i * ζ j
lemma ham_phase (z) : S.waveP.ham phase z = S.poly z.1.1 z.2 z.1.2 := by
  rw [ham, phase_grad]; rfl

/-- The principal polynomial at contact on pure transverse covectors. -/
def principal (ξ : Plane) := S.poly 0 0 (freq ξ 0)

/-- A patch on the lifted parameter space; `U` for parameters, `A` common compact
support for amplitudes (especially our survey amplitude `S.amp`). -/
structure Box (U : Set P) (A : Set Pt) : Prop extends S.Good where
  op : IsOpen U
  proj : ∀ p ∈ U, p.1 ∈ S.V
  compact : IsCompact A
  sub : A ⊆ S.D
  amp_test : TestFamily U A S.amp

variable {S} {U : Set P} {A : Set Pt}

lemma Good.box (h : S.Good) : ∃ A, Box S (S.V ×ˢ Set.univ) A := by
  obtain ⟨A, c, s, t⟩ := h.h.supp
  refine ⟨A, h, h.Vopen.prod isOpen_univ, fun _ hp => hp.1, c, s, ?_, A, c, Set.Subset.rfl,
    fun _ hp => t _ hp.1⟩
  intro z hz
  exact (h.h.smooth (z.1.1, z.2) ⟨hz.1.1, trivial⟩).comp z
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

lemma Box.mono (b : Box S U A) {U' : Set P} (o : IsOpen U') (sub : U' ⊆ U) : Box S U' A := by
  obtain ⟨K, c, s, t⟩ := b.amp_test.supp
  exact ⟨b.toGood, o, fun p hp => b.proj p (sub hp), b.compact, b.sub,
    fun z hz => b.amp_test.smooth z ⟨sub hz.1, trivial⟩, K, c, s, fun p hp => t p (sub hp)⟩

lemma Box.lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Box S U A) {f : Plane × Pt → E} (hf : COn ⊤ f (S.V ×ˢ S.D)) :
    COn ⊤ (fun z => f (z.1.1, z.2)) (U ×ˢ S.D) := fun z hz =>
  (hf (z.1.1, z.2) ⟨b.proj z.1 hz.1, hz.2⟩).comp z
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

lemma Box.patch (b : Box S U A) : S.waveP.Patch phase U S.D A :=
  ⟨b.op, b.Dopen, b.compact, b.sub, fun i j => b.lift (b.a i j),
    fun i => b.lift (b.b i), b.lift b.c, fun _ _ => phase_smooth.contDiffAt⟩

lemma Box.pw (b : Box S U A) : PWOn S.fieldP U S.D :=
  pw_lift (ρ := Prod.fst) b.field b.op (fun _ _ => contDiffAt_fst)
    (fun p hp => b.proj p hp) Set.Subset.rfl

variable {α : P × Pt → Col ι} {p : P}

/-- Bridge for reading the same moment, differentiated in the original parameters.
Used in both frequency regimes, with different normalizations of the phase direction. -/
lemma Box.response (b : Box S U A) (hp : p ∈ U) {k σ : ℝ} {ξ}
    (e : k • p.2 = freq ξ σ) (t : ℝ) (l) :
    pds (l.map Sum.inl) (moment S.fieldP phase S.amp k t ()) p =
      pds l (S.response ξ t σ) p.1 := by
  rcases p with ⟨v, ζ⟩
  have c := b.patch.moment_smooth b.pw b.amp_test k t () _ hp
  rw [← pds_left l (CAt.lower c le_top)]
  apply congrArg (fun f => pds l f v)
  funext
  simp [moment, dotPair, osc, amp, fieldP, phase, Scene.response, density, pair, probe, tone,
    ← e, Axes.smul_dot, Axes.dot_pi]

lemma Box.dot_test (b : Box S U A) (ha : TestFamily U A α)
    {f : Plane × Pt → Col ι} (hf : COn ⊤ f (S.V ×ˢ S.D)) :
    TestFamily U Set.univ (fun z : P × Pt => f (z.1.1, z.2) ⬝ᵥ α z) := by
  refine ⟨?_, A, b.compact, Set.subset_univ _, ?_⟩
  · intro z hz
    by_cases h : z.2 ∈ A
    · simp only [← Axes.dot_pi]
      exact ((Axes.contDiff_dot ∞).comp_contDiffAt z
        ((b.lift hf z ⟨hz.1, b.sub h⟩).prodMk (ha.smooth z hz)) :)
    · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [(b.op.prod b.compact.isClosed.isOpen_compl).eventually_mem ⟨hz.1, h⟩]
        with ⟨p, x⟩ hp
      rw [amp_zero ha hp.1 hp.2, dotProduct_zero]
  · intro p hp x hx
    by_contra h
    exact hx (by rw [amp_zero ha hp h, dotProduct_zero])

variable (S) in
def filament (α : P × Pt → Col ι) (z : P × ℝ) :=
  S.g (z.1.1, ray z.2) ⬝ᵥ α (z.1, ray z.2)

lemma Box.thread (b : Box S U A) (ha : TestFamily U A α) :
    TestFamily U Set.univ (S.filament α) := by
  obtain ⟨c, K, hK, _, s⟩ := b.dot_test ha b.g
  refine ⟨?_, _, hK.image (continuous_apply 0), Set.subset_univ _, ?_⟩
  · intro z hz
    have cr : ContDiff ℝ ∞ ray :=
      coord.contDiff.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have t := (c (z.1, ray z.2) ⟨hz.1, trivial⟩).comp z
      (contDiff_fst.prodMk (cr.comp contDiff_snd)).contDiffAt
    exact t
  · exact fun p hp x hx => ⟨ray x, s p hp _ hx, rfl⟩

lemma phase_ray (p s) : phase (p, ray s) = p.2 0 * s := by
  simp [phase, ray, place, X.dot_tail]

variable (S)

-- Ordinary bulk source and line source after testing with WKB.

def bulk (α : P × Pt → Col ι) (k t : ℝ) (p : P) :=
  ∫ x, cos (k * phase (p, x) + t) * (S.f (p.1, x) ⬝ᵥ α (p, x))
def threadMoment (α : P × Pt → Col ι) (σ t : ℝ) (p : P) :=
  ∫ s, cos (σ * s + t) * S.filament α (p, s)

variable {S}

lemma Box.op_eq (b : Box S U A) (ha : TestFamily U A α)
    (hp : p ∈ U) (k t : ℝ) :
    S.waveP.opMoment S.fieldP phase α k t () p =
      S.bulk α k t p + S.threadMoment α (k * p.2 0) t p := by
  have a := ((b.patch.osc_amp ha k t).test hp).mono b.sub
  refine (b.eqn _ (b.proj p hp) _ a).trans ?_
  simp [bulk, threadMoment, osc, phase_ray, mul_assoc, filament]

lemma Box.thread_smooth (b : Box S U A) (ha : TestFamily U A α) (σ t) :
    COn ⊤ (S.threadMoment α σ t) U :=
  osc_smooth b.op (b.thread ha) (contDiff_const.mul contDiff_snd) t

abbrev ix (l : List (Fin 2)) : List (Fin 2 ⊕ Fin 4) := l.map Sum.inl

/-- Result of applying the equation with an arbitrary oscillatory amplitude,
for derivatives in the original parameters. The filament term only sees frequency
`σ = k * p.2 0` and we may hold it fixed through these derivatives. -/
lemma Box.pds_op (b : Box S U A) (ha : TestFamily U A α)
    (hp : p ∈ U) (k t : ℝ) (l) :
    pds (ix l) (S.waveP.opMoment S.fieldP phase α k t ()) p =
      pds (ix l) (S.bulk α k t) p + pds (ix l) (S.threadMoment α (k * p.2 0) t) p := by
  have cf : CAt ⊤ (S.bulk α k t) p :=
    osc_smooth b.op (b.dot_test ha b.f) (contDiff_const.mul phase_smooth) t p hp
  let g (p : P) := S.threadMoment α (k * p.2 0) t p
  have cg : CAt ⊤ g p :=
    osc_smooth b.op (b.thread ha) (ψ := fun z => k * z.1.2 0 * z.2)
      (by fun_prop) t p hp
  rw [pds_congr _ ((b.op.eventually_mem hp).mono (fun p hp => b.op_eq ha hp k t)
      : _ =ᶠ[𝓝 p] fun p => S.bulk α k t p + g p),
    pds_add _ (CAt.lower cf le_top) (CAt.lower cg le_top)]
  congr 1
  obtain ⟨v, ζ⟩ := p
  exact (pds_left l (CAt.lower cg le_top)).symm.trans
    (pds_left l (CAt.lower (b.thread_smooth ha (k * ζ 0) t _ hp) le_top))

/-! ### Small ratio |σ|/k

Take enlarged parameter (v, ζ), phase ζ·x so that σ = kζ₀. On an elliptic
patch around the transverse direction. Keep the weight `(1+|σ|)^2` through
the WKB recursion; estimates for both source terms have enough decay.
-/

structure Cone (S : Scene ι) (U : Set P) (A : Set Pt) (K : Set P) : Prop
    extends Box S U A where
  ell : ∀ z ∈ U ×ˢ A, S.waveP.ham phase z ≠ 0
  grad_ne : ∀ p ∈ K, p.2 ≠ 0
  small : ∀ p ∈ K, |p.2 0| ≤ 1
  cK : IsCompact K
  hK : K ⊆ U

namespace Cone

variable {K : Set P} (b : Cone S U A K)
include b

lemma bulk_rapid (ha : TestFamily U A α) (l) :
    ∃ C, ∀ p ∈ K, ∀ k t, (1 + |k|) ^ 2 * |pds (ix l) (S.bulk α k t) p| ≤ C :=
  osc_rapid b.op (b.toBox.dot_test ha b.f) b.cK b.hK phase_smooth
    (fun p hp x => by rw [grad_tr (p, x), phase_grad]; exact b.grad_ne p hp) _ _

lemma line_rapid (ha : TestFamily U A α) (l) :
    ∃ C, ∀ p ∈ K, ∀ σ t, (1 + |σ|) ^ 2 * |pds (ix l) (S.threadMoment α σ t) p| ≤ C :=
  osc_rapid b.op (b.toBox.thread ha) b.cK b.hK (ψ := Prod.snd) contDiff_snd
    (fun p hp x => by simp [Axes.tr_id]) _ _

def weight (p : P) (k : ℝ) := (1 + |k * p.2 0|) ^ 2

lemma weight_le (hp : p ∈ K) (k : ℝ) : weight p k ≤ (1 + |k|) ^ 2 := by
  rw [weight, abs_mul]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg k) (b.small p hp)

lemma op_bound (l) (ha : TestFamily U A α) :
    ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a, weight p k *
      |pds (ix l) (S.waveP.opMoment S.fieldP phase α k t a) p| ≤ C := by
  obtain ⟨B, Bb⟩ := b.bulk_rapid ha l
  obtain ⟨C, Cb⟩ := b.line_rapid ha l
  refine ⟨B + C, fun p hp k _ t _ => ?_⟩
  rw [b.toBox.pds_op ha (b.hK hp)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (b.weight_le hp k)
    (abs_nonneg _)).trans (Bb _ hp _ _)) (Cb _ hp _ _)

end Cone

variable (S)

/-- Amplitude divided by principal polynomial on the phase gradient. -/
def lead := S.waveP.divide phase S.amp

variable {S} {K : Set P}

lemma Cone.lead_test (b : Cone S U A K) : TestFamily U A S.lead :=
  b.toBox.patch.divide_amp b.amp_test b.ell

variable {ξ : Plane}

def aim (ξ : Plane) (r : ℝ) : P := (0, freq ξ r)

lemma aim_cont (ξ) : Continuous (aim ξ) := by
  unfold aim freq
  fun_prop

lemma freq_ne (hξ : ξ ≠ 0) (r) : freq ξ r ≠ 0 := by
  intro e
  have : ((r, ξ), (0 : ℝ)) = 0 := coord.injective (e.trans (map_zero coord).symm)
  exact hξ (congrArg (fun z => z.1.2) this)

lemma Good.cone (h : S.Good) (hξ : ξ ≠ 0) :
    ∃ U A K, Cone S U A K ∧ ∃ δ > 0, ∀ r, |r| ≤ δ → aim ξ r ∈ K := by
  let B := S.V ×ˢ (Set.univ : Set Pt)
  obtain ⟨A, b⟩ := h.box
  have a : aim ξ 0 ∈ B := ⟨h.V0, trivial⟩
  let H := {z | S.waveP.ham phase z ≠ 0}
  have s : {aim ξ 0} ×ˢ A ⊆ interior H := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    obtain rfl : p = _ := hp
    rw [mem_interior_iff_mem_nhds]
    apply (b.patch.ham_smooth _ ⟨a, b.sub hx⟩).continuousAt.eventually_ne
    rw [ham_phase]
    exact h.elliptic (0, x) ⟨h.V0, b.sub hx⟩ (freq ξ 0) (freq_ne hξ 0) rfl rfl
  obtain ⟨V, W, o, _, v, w, e⟩ :=
    generalized_tube_lemma isCompact_singleton b.compact isOpen_interior s
  let U := B ∩ V
  have b' : Box S U A := b.mono (b.op.inter o) Set.inter_subset_left
  have h0 : aim ξ ⁻¹' U ∩ Metric.closedBall 0 1 ∈ 𝓝 0 :=
    inter_mem ((aim_cont ξ).continuousAt (b'.op.mem_nhds ⟨a, v rfl⟩))
      (Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨δ, d, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h0
  refine ⟨U, A, _, ⟨b', ?_, ?_, ?_, (isCompact_closedBall (0 : ℝ) δ).image (aim_cont ξ), ?_⟩,
    δ, d, fun r hr => ⟨r, ?_, rfl⟩⟩
  · exact fun z hz => interior_subset (e ⟨hz.1.2, w hz.2⟩)
  · rintro _ ⟨r, hr, rfl⟩
    exact freq_ne hξ r
  · rintro _ ⟨r, hr, rfl⟩
    change |r| ≤ 1
    simpa [Metric.mem_closedBall] using (sub hr).2
  · rintro _ ⟨r, hr, rfl⟩
    exact (sub hr).1
  · simpa [Metric.mem_closedBall] using hr

lemma smul_freq (k r) (ξ) : (k : ℝ) • freq ξ r = freq (k • ξ) (k * r) := by
  simp [freq, ← map_smul]

variable (S)

def scaled (ξ : Plane) (t : ℝ) (l) (σ k : ℝ) :=
  k ^ 2 * pds l (S.response (k • ξ) t σ) 0

def first (t : ℝ) (l) (σ : ℝ) (p : P) :=
  -pds (ix l) (S.threadMoment S.lead σ t) p

variable {S}

-- From an error bound for the substitution (`x` scaled response, `y`
-- bulk, `z` filament), and bulk decay. Drop bulk and drop the weight.

private lemma drop_bulk {x y z w k N B : ℝ} (hk : 0 < k) (hw : 1 ≤ w)
    (e : w * k * |x + (y + z)| ≤ N) (f : (1 + |k|) ^ 2 * |y| ≤ B) :
    k * |x - -z| ≤ N + B := calc
  _ = k * |x + (y + z) - y| := by congr 2; ring
  _ ≤ k * (|x + (y + z)| + |y|) := by gcongr; apply abs_sub
  _ ≤ _ := by
    rw [mul_add]
    refine add_le_add (le_trans ?_ e) (le_trans ?_ f)
    · gcongr; exact le_mul_of_one_le_left hk.le hw
    · gcongr
      rw [abs_of_pos hk]
      nlinarith only [hk]

-- Crude bound with weight, and a leading term expansion (estimating here
-- without weight; the bulk source counts as lower order).

lemma Cone.low (b : Cone S U A K) (ξ t l) :
    ∃ C, ∀ k, 1 ≤ k → ∀ σ, aim ξ (σ / k) ∈ K →
      (1 + |σ|) ^ 2 * |S.scaled ξ t l σ k| ≤ C ∧
      k * |S.scaled ξ t l σ k - S.first t l σ (aim ξ (σ / k))| ≤ C := by
  obtain ⟨⟨M, m⟩, ⟨N, n⟩⟩ := b.toBox.patch.elliptic_substitution b.toBox.pw b.ell b.cK b.hK
    (ix l) weight (by
      refine ⟨2, 4, fun p hp k hk => ⟨sq_nonneg _, (b.weight_le hp k).trans ?_⟩⟩
      rw [abs_of_pos (zero_lt_one.trans_le hk)]
      nlinarith only [hk]) (fun α => b.op_bound l) b.amp_test
  obtain ⟨B, a⟩ := b.bulk_rapid b.lead_test l
  refine ⟨max M (N + B), fun k hk σ hp => ?_⟩
  let p := aim ξ (σ / k)
  have pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have e : k * p.2 0 = σ := mul_div_cancel₀ σ pos.ne'
  have f : k • p.2 = freq (k • ξ) σ := by
    change k • freq _ _ = _
    rw [smul_freq, mul_div_cancel₀ σ pos.ne']
  have g := b.toBox.response (b.hK hp) f t l
  constructor
  · specialize m p hp k hk t ()
    rw [g, weight, e] at m
    rw [scaled, abs_mul, abs_of_nonneg (sq_nonneg k), ← mul_assoc]
    exact m.trans (le_max_left _ _)
  · specialize n p hp k hk t ()
    rw [g, ← lead, b.toBox.pds_op b.lead_test (b.hK hp), e] at n
    apply le_trans _ (le_max_right _ _)
    have : 1 ≤ weight p k := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    exact drop_bulk pos this n (a p hp k t)

lemma Good.tendsto_scaled (h : S.Good) (hξ : ξ ≠ 0) (t l σ) :
    Tendsto (S.scaled ξ t l σ) atTop (𝓝 (S.first t l σ (aim ξ 0))) := by
  obtain ⟨U, A, K, b, δ, d, s⟩ := h.cone hξ
  have g : Tendsto (fun k => σ / k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have c : ContinuousAt (S.first t l σ) (aim ξ 0) := by
    have u := b.hK (s 0 (by simpa using d.le))
    have v := b.toBox.thread_smooth b.lead_test σ t _ u
    exact (CAt.pds (l := ⊤) v _ le_top).continuousAt.neg
  have zero : Tendsto (fun k => S.scaled ξ t l σ k - S.first t l σ (aim ξ (σ / k)))
      atTop (𝓝 0) := by
    obtain ⟨C, p⟩ := b.low ξ t l
    apply squeeze_zero_norm' (a := fun k => C / k) _ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 1, g.abs.eventually_le_const (by simpa using d)]
      with k hk r
    rw [Real.norm_eq_abs, le_div_iff₀' (zero_lt_one.trans_le hk)]
    exact (p _ hk _ (s _ r)).2
  simpa using zero.add (c.tendsto.comp ((aim_cont ξ).continuousAt.tendsto.comp g))

/-! ### Complementary regime

Rapid decay with frequency parameter `R = k + |σ|`, since the normalized
covector ζ stays away from ζ₀ = 0 and hence clear of wavefront.
-/

lemma Good.avoid (h : S.Good) (p : P) (hp : p.1 ∈ S.V) (x) (hx : x ∈ S.D)
    (e1 : p.2 1 = 0) (e0 : p.2 0 ≠ 0) :
    grad phase (p, x) ≠ 0 ∧ ¬IPWF S.fieldP p x (grad phase (p, x)) := by
  rw [phase_grad]
  constructor
  · exact fun e => e0 (congrFun e 0)
  · have a := h.field _ hp x hx
    exact not_lift (ρ := Prod.fst) a (Eventually.of_forall fun _ => contDiffAt_fst)
      fun f => e0 (h.front _ hp x hx _ e1 (f.rep a)).2

private lemma high_ratios {δ : ℝ} (d : 0 < δ) :
    ∃ J : Set (ℝ × ℝ), IsCompact J ∧ (∀ z ∈ J, z.2 ≠ 0) ∧
      ∀ k σ, 0 < k → δ ≤ |σ / k| → (k / (k + |σ|), σ / (k + |σ|)) ∈ J := by
  let I := Set.Icc (-1 : ℝ) 1 ∩ {r | δ ≤ |r| * (δ + 1)}
  have cI : IsCompact I := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_id.abs.mul continuous_const))
  refine ⟨Set.Icc 0 1 ×ˢ I, isCompact_Icc.prod cI, ?_, fun k σ hk hσ => ?_⟩
  · rintro z ⟨_, _, hr⟩ e
    change δ ≤ |z.2| * (δ + 1) at hr
    rw [e, abs_zero, zero_mul] at hr
    exact d.not_ge hr
  rw [abs_div, abs_of_pos hk, le_div_iff₀ hk] at hσ
  have p : 0 < k + |σ| := by positivity
  refine ⟨⟨div_nonneg hk.le p.le, (div_le_one p).mpr (by simp)⟩, abs_le.mp ?_, ?_⟩
  · rw [abs_div, abs_of_pos p, div_le_one p]
    exact le_add_of_nonneg_left hk.le
  · change δ ≤ |σ / (k + |σ|)| * (δ + 1)
    rw [abs_div, abs_of_pos p, div_mul_eq_mul_div, le_div_iff₀ p]
    linarith only [hσ]

lemma Good.high (h : S.Good) (ξ t l) {δ : ℝ} (d : 0 < δ) :
    ∃ C, ∀ k, 1 ≤ k → ∀ σ, δ ≤ |σ / k| → (1 + |σ|) ^ 2 * |S.scaled ξ t l σ k| ≤ C := by
  obtain ⟨A, b⟩ := h.box
  obtain ⟨J, cJ, nz, mem⟩ := high_ratios d
  let f (z : ℝ × ℝ) := aim (z.1 • ξ) z.2
  let K := f '' J
  have cK : IsCompact K := cJ.image (by unfold f aim freq; fun_prop)
  have hK : K ⊆ S.V ×ˢ Set.univ := by rintro _ ⟨z, _, rfl⟩; exact ⟨h.V0, trivial⟩
  obtain ⟨C, g⟩ := moment_rapid b.pw b.op h.Dopen cK hK b.compact b.sub b.patch.phase (by
    rintro _ ⟨z, hz, rfl⟩ x hx
    exact h.avoid _ h.V0 _ (b.sub hx) rfl (nz z hz)) b.amp_test (ix l) 4
  refine ⟨C, fun k hk σ hσ => ?_⟩
  let R := k + |σ|
  have a : k ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have kpos := zero_lt_one.trans_le hk
  have pos := kpos.trans_le a
  let p := f (k / R, σ / R)
  have hp : p ∈ K := ⟨_, mem _ _ kpos hσ, rfl⟩
  specialize g p hp R (hk.trans a) t ()
  have e : R • p.2 = freq (k • ξ) σ := by
    change R • freq ((k / R) • ξ) (σ / R) = _
    rw [smul_freq, smul_smul, mul_div_cancel₀ k pos.ne', mul_div_cancel₀ σ pos.ne']
  rw [b.response (hK hp) e] at g
  rw [scaled, abs_mul, abs_of_nonneg (sq_nonneg k), ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) g
  rw [show R ^ 4 = R ^ 2 * R ^ 2 by ring]
  have : 1 + |σ| ≤ R := add_le_add_left hk _
  gcongr

lemma Good.bound_scaled (h : S.Good) (hξ : ξ ≠ 0) (t l) :
    ∃ C, ∀ k, 1 ≤ k → ∀ σ, |S.scaled ξ t l σ k| ≤ C * (1 + σ ^ 2)⁻¹ := by
  obtain ⟨U, A, K, b, δ, d, s⟩ := h.cone hξ
  obtain ⟨C, c⟩ := b.low ξ t l
  obtain ⟨B, g⟩ := h.high ξ t l d
  refine ⟨max C B, fun k hk σ => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity : 0 < 1 + σ ^ 2)]
  have : 1 + σ ^ 2 ≤ (1 + |σ|) ^ 2 := by linarith only [sq_abs σ, abs_nonneg σ]
  apply le_trans (mul_le_mul_of_nonneg_right this (abs_nonneg _))
  rcases le_total |σ / k| δ with a | a
  · exact (c k hk σ (s _ a)).1.trans (le_max_left _ _)
  · exact (g k hk σ a).trans (le_max_right _ _)

/-! ### Dominated convergence to get the asymptotic after restricting -/

lemma Inverse.mul {x : ℝ} {f} (h : Inverse x f) (r : ℝ) :
    Inverse (r * x) (fun σ => r * f σ) :=
  ⟨continuous_const.mul h.ct, h.int.const_mul _, by rw [h.eq, integral_const_mul]; ring⟩

variable (S) in
def asymp (ξ : Plane) (t : ℝ) (l) := (2 * π)⁻¹ * ∫ σ : ℝ,
  2⁻¹ * (S.first t l σ (aim ξ 0) + S.first t l (-σ) (aim ξ 0))

/-- Leading limit of the kernel moment and its parameter derivatives. -/
lemma Good.tendsto_sample (h : S.Good) (hξ : ξ ≠ 0) (t l) :
    Tendsto (fun k => k ^ 2 * pds l (S.sample (k • ξ) t) 0) atTop (𝓝 (S.asymp ξ t l)) := by
  let F k (σ : ℝ) := 2⁻¹ * (S.scaled ξ t l σ k + S.scaled ξ t l (-σ) k)
  have H (k) : Inverse (k ^ 2 * pds l (S.sample (k • ξ) t) 0) (F k) := by
    convert! (h.inverse_sample (k • ξ) t l).mul (k ^ 2) using 1
    funext
    unfold F scaled
    ring
  simp_rw [fun k => (H k).eq, asymp]
  obtain ⟨C, c⟩ := h.bound_scaled hξ t l
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun k => (H k).ct.aestronglyMeasurable) _
    (integrable_inv_one_add_sq.const_mul C)
  · exact Eventually.of_forall fun σ => tendsto_const_nhds.mul
      ((h.tendsto_scaled hξ t l σ).add (h.tendsto_scaled hξ t l (-σ)))
  · filter_upwards [eventually_ge_atTop 1] with k hk
    apply Eventually.of_forall
    intro σ
    have a := abs_le.mp (c _ hk σ)
    have b := abs_le.mp (c _ hk (-σ))
    rw [neg_sq] at b
    unfold F
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [a, b]

variable (S) in
def sent := S.g (0, 0) ⬝ᵥ S.h (0, 0)

/-- For cosine with no phase shift, no derivatives: explicit limit by a
second Fourier inversion, this time on the filament. -/
lemma Good.asymp_zero (h : S.Good) (hξ : ξ ≠ 0) :
    S.asymp ξ 0 [] = - (S.sent / S.principal ξ) := by
  obtain ⟨U, A, K, b, δ, d, s⟩ := h.cone hξ
  let p := aim ξ 0
  have hp : p ∈ U := b.hK (s 0 (by simpa using d.le))
  let f x := S.filament S.lead (p, x)
  have hf : Test Set.univ f := (b.toBox.thread b.lead_test).test hp
  have e (σ) : 2⁻¹ * (S.first 0 [] σ (aim ξ 0) + S.first 0 [] (-σ) (aim ξ 0)) =
      - probe f (fun s => cos (σ * s)) := by
    simp only [first, ix, List.map_nil, pds_nil, threadMoment, add_zero, neg_mul, cos_neg,
      probe, smul_eq_mul, f, p]
    ring
  simp_rw [asymp, e, integral_neg, mul_neg, ← (Scene.inverse hf).eq]
  have ray_zero : ray 0 = 0 := map_zero coord
  simp only [f, p, aim, filament, ray_zero, lead, divide, ham_phase, amp, dotProduct_smul,
    smul_eq_mul, sent, principal]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene
