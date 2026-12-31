module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut

import Mathlib.LinearAlgebra.CrossProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# An equal-power incoming-data cube

See Aa1 and Iq1.3. Analytic construction part;
the geometric comparison is in `Radar`.

## Signal and compact-time toolkit
* A compactly supported self-marking signal (`Drum`), with pulse
  moments, equal power and recognition principle via `Echo`.
  It codes the Hilbert cube without infinitely many time slots:
  instead read different coordinates on different generators.
* The relative openness statement and compact-time helpers.
* Tunable signal payments in the quiet interval; an optional
  variant `slot` for prescribing the energy in a single slot.
* `coded_cube`, truncating with fixed memory, paying energy exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter TopologicalSpace
open scoped Topology _root_.ContDiff lp

/-! ## Encoding the Hilbert cube in a smooth scalar function

We use bumps on the t-axis; here t will denote a spatial direction
cosine in a probe family, not time. As in the manuscript's polarization
paragraph, a countable series with tiny coefficients suffices. For
tracking derivatives later we want even the parameter-dependence smooth;
we work on an ambient normed space. -/

theorem bumps {a b : ℝ} (h : a < b) :
    ∃ (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ), (∀ i,
      Function.support (f i) ⊆ Ioo a b ∧ HasCompactSupport (f i) ∧
      ContDiff ℝ ∞ (f i) ∧ x i ∈ Ioo a b ∧ f i (x i) = 1) ∧
      ∀ i j, i ≠ j → f i (x j) = 0 := by
  obtain ⟨u, m, r, _⟩ := exists_seq_strictMono_tendsto' h
  choose x hx using fun i => nonempty_Ioo.mpr (m (Nat.lt_succ_self i))
  choose f hs hk hd _ val using fun i =>
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds (hx i))
  refine ⟨f, x, ?_, ?_⟩
  · intro i
    have sub := Ioo_subset_Ioo (r i).1.le (r (i+1)).2.le
    exact ⟨(subset_tsupport _).trans ((hs i).trans sub), hk i, hd i, sub (hx i), val i⟩
  · intro i j ne
    by_contra hz
    obtain ⟨ha, hb⟩ := hs i (subset_tsupport _ hz)
    rcases lt_or_gt_of_ne ne with l|l
    · exact hb.not_ge ((m.monotone l).trans (hx j).1.le)
    · exact ha.not_ge ((hx j).2.le.trans (m.monotone l))

-- Diagonal bump series trick (cf. IsOpen.exists_contDiff_support_eq).

theorem interpolate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (h : a < b) (y : ℕ → E) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ ∀ i, ∃ t ∈ Ioo a b, ∃ r : ℝ, 0 < r ∧ F t = r • y i := by
  obtain ⟨f, x, hf, off⟩ := bumps h
  let g i t := f i t • y i
  have hg i : ContDiff ℝ ∞ (g i) := (hf i).2.2.1.smul contDiff_const
  have small i : ∃ r : ℝ, 0 < r ∧ ∀ j : Fin (i+1), ∀ t,
      ‖iteratedFDeriv ℝ j (r • g i) t‖ ≤ (1/2 : ℝ) ^ i := by
    refine (eventually_mem_nhdsWithin.and (eventually_all.mpr fun j => ?_) :
      ∀ᶠ _ in 𝓝[>] (0 : ℝ), _).exists
    have hk : HasCompactSupport (g i) := (hf i).2.1.smul_right
    have le : (j : ℕ) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : ((j : ℕ) : ℕ∞) ≤ ⊤)
    obtain ⟨B, hb⟩ := ((hg i).continuous_iteratedFDeriv le).norm.bddAbove_range_of_hasCompactSupport
      (hk.iteratedFDeriv _).norm
    have t : Tendsto (fun r : ℝ => ‖r‖ * B) (𝓝[>] 0) (𝓝 0) := by
      have u : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using u.norm.mul_const B
    filter_upwards [t.eventually (ge_mem_nhds (show (0:ℝ) < (1/2)^i by positivity))] with r hr z
    rw [iteratedFDeriv_const_smul_apply ((hg i).of_le le).contDiffAt, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hb (mem_range_self z)) (norm_nonneg r)).trans hr
  choose r pos hr using small
  refine ⟨fun t => ∑' i, (r i • g i) t, ?_, fun i =>
    ⟨x i, (hf i).2.2.2.1, r i, pos i, ?_⟩⟩
  · refine contDiff_tsum_of_eventually (f := fun i => r i • g i)
      (v := fun _ i => (1/2)^i) (fun i => (hg i).const_smul (r i))
      (fun _ _ => summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    intro j _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop j] with i hi
    exact hr i ⟨j, Nat.lt_succ_of_le hi⟩
  · dsimp only
    rw [tsum_eq_single i]
    · simp only [Pi.smul_apply, g, (hf i).2.2.2.2, one_smul]
    · intro j ne; simp only [Pi.smul_apply, g, off j i ne, zero_smul, smul_zero]

/-- A normed vector space admitting the Hilbert cube with enough coordinates to
separate points (we use ℓ∞). -/
structure Encoding where
  Space : Type
  [group : NormedAddCommGroup Space]
  [module' : NormedSpace ℝ Space]
  coords : ℕ → Space →L[ℝ] ℝ
  separates : ∀ x y, (∀ i, coords i x = coords i y) → x = y
  embeds : ∃ f : HilbertCube → Space, Continuous f ∧ Function.Injective f

opaque encoding : Encoding := {
  Space := lp (fun _ : ℕ => ℝ) ⊤
  coords := lp.evalCLM ℝ _ _
  separates _ _ h := lp.ext (funext h)
  embeds := by
    let := metrizableSpaceMetric HilbertCube
    have h := kuratowskiEmbedding.isometry HilbertCube
    exact ⟨_, h.continuous, h.injective⟩
}

abbrev StringSpace := encoding.Space

attribute [local instance] Encoding.group Encoding.module'

theorem separator :
    ∃ φ : StringSpace × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ x y, (∀ t ∈ Ioo (0:ℝ) 1, φ (x,t) = φ (y,t)) → x = y := by
  obtain ⟨F, hd, h⟩ := interpolate zero_lt_one encoding.coords
  refine ⟨fun p => F p.2 p.1, (hd.comp contDiff_snd).clm_apply contDiff_fst, ?_⟩
  intro x y e
  refine encoding.separates x y fun i => ?_
  obtain ⟨t, ht, r, hr, ht'⟩ := h i
  have hz : F t x = F t y := e _ ht
  rw [ht', smul_apply, smul_apply] at hz
  exact smul_right_injective _ hr.ne' hz

/-! ## Moment cancellation -/

open MeasureTheory

/-- Fit a nonzero pulse with specified vanishing moments, by finite-dimensionality. -/
theorem pulse {a b : ℝ} (h : a < b) {ι : Type} [Finite ι]
    (w : ι → ℝ → ℝ) (hw : ∀ j, Continuous (w j)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.support f ⊆ Ioo a b ∧
      (∃ t, f t ≠ 0) ∧ ∀ j, ∫ t, f t * w j t = 0 := by
  obtain ⟨g, x, hg, off⟩ := bumps h
  let v i j := ∫ t, g i t * w j t
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi; have := hi.finite; exact _root_.not_finite ℕ
  rw [linearIndependent_iff'] at hn
  push Not at hn
  obtain ⟨s, c, hsum, k, hk, pos⟩ := hn
  refine ⟨fun t => ∑ i ∈ s, c i * g i t, ?_, ?_, ⟨x k, ?_⟩, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).2.2.1
  · intro t ht
    by_contra h
    refine ht (Finset.sum_eq_zero fun i _ => ?_)
    rw [show g i t = 0 from by_contra fun hn => h ((hg i).1 hn), mul_zero]
  · dsimp only
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [(hg k).2.2.2.2, mul_one]; exact pos
    · intro i _ ne; rw [off i k ne, mul_zero]
  · intro j
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      simpa [Finset.sum_apply, v] using congrFun hsum j
    · intro i _
      exact (((hg i).2.2.1.continuous.mul (hw j)).integrable_of_hasCompactSupport
        (hg i).2.1.mul_right).const_mul _

/-! ## A self-marking pulse

The first slot (a polynomial modulated by a bump) displays several polarization
references, and fixes affine time via its support. At every angle the polynomial is
nonzero. There's a second copy with opposite sign so as not to change shear memory.
In the last slot we write the variable signal, rotating the polarization. The
moment constraints can be arbitrary.
-/

/-- Three-slot schedule. -/
structure Beat where
  τ : ℝ
  marker : ℝ → ℝ
  slot : ℝ → ℝ
  marker_support : Function.support marker = Ioo τ (τ+1)
  slot_support : Function.support slot ⊆ Ioo (τ+4) (τ+5)
  hits : ∃ t, slot t ≠ 0
  marker_cd : ContDiff ℝ ∞ marker
  slot_cd : ContDiff ℝ ∞ slot
  mean : ∫ t, slot t = 0

namespace Beat

theorem exists_moments {ι : Type} [Finite ι] (a : ℝ)
    (w : ι → ℝ → ℝ) (hw : ∀ j, Continuous (w j)) :
    ∃ s : Beat, s.τ = a ∧ ∀ j, ∫ t, s.slot t * w j t = 0 := by
  obtain ⟨marker, ms, md, _⟩ := (isOpen_Ioo (a := a) (b := a+1)).exists_contDiff_support_eq
    (n := ⊤)
  let W : Option ι → ℝ → ℝ := fun i => Option.elim i (fun _ => 1) w
  obtain ⟨slot, d, ss, hits, h⟩ := pulse (show a+4 < a+5 by linarith) W
    (fun | some i => hw i | none => continuous_const)
  refine ⟨⟨a, _, _, ms, ss, hits, md, d, ?_⟩, rfl, fun j => h (some j)⟩
  simpa [W] using h none

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Beat)
variable {P Q R : E} {α β : ℝ}

/-- The phase is parametrized by the ratio `β` of the second coefficient to the first. -/
def rotate (P Q : E) (β : ℝ) : E :=
  (Real.sqrt (1 + β^2))⁻¹ • (P + β • Q)

def cubic (P Q R S : E) (t : ℝ) : E :=
  P + t • (Q + t • (R + t • S))

def start (P Q R : E) (α t : ℝ) : E :=
  s.marker t • cubic P Q R (α • P) t

def signal (P Q R : E) (α β t : ℝ) : E :=
  s.start P Q R α t - s.start P Q R α (t-2) + s.slot t • rotate P Q β

lemma signal_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {p q r : X → E} {a b t : X → ℝ}
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) (hr : ContDiffAt ℝ ∞ r x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun z => s.signal (p z) (q z) (r z) (a z) (b z) (t z)) x := by
  unfold signal start cubic rotate
  have := s.marker_cd
  have := s.slot_cd
  fun_prop (disch := positivity)

lemma signal_change (β' t : ℝ) :
    s.signal P Q R α β t - s.signal P Q R α β' t =
    s.slot t • (rotate P Q β - rotate P Q β') := by
  rw [signal, signal, smul_sub, add_sub_add_left_eq_sub]

variable {t : ℝ}

lemma start_zero (h : t ∉ Ioo s.τ (s.τ+1)) : s.start P Q R α t = 0 := by
  rw [← s.marker_support, Function.notMem_support] at h
  rw [start, h, zero_smul]

lemma slot_zero (h : t ∉ Ioo (s.τ+4) (s.τ+5)) : s.slot t = 0 :=
  by_contra fun hn => h (s.slot_support hn)

lemma signal_early (h : t ≤ s.τ+2) :
    s.signal P Q R α β t = s.start P Q R α t := by
  rw [signal, s.start_zero (t := t-2), s.slot_zero, zero_smul, add_zero, sub_zero] <;>
    exact fun h' => by linarith [h'.1]

lemma signal_late (h : s.τ+3 ≤ t) :
    s.signal P Q R α β t = s.slot t • rotate P Q β := by
  rw [signal, s.start_zero, s.start_zero, sub_self, zero_add] <;>
    exact fun h' => by linarith [h'.2]

lemma signal_last (h : s.slot t ≠ 0) :
    s.signal P Q R α β t = s.slot t • rotate P Q β :=
  s.signal_late (by linarith [(s.slot_support h).1])

lemma signal_zero (h : t ∉ Ioo s.τ (s.τ+5)) : s.signal P Q R α β t = 0 := by
  rcases not_and_or.mp h with l|r
  · rw [s.signal_early (by linarith), s.start_zero]
    exact fun h' => l h'.1
  · rw [s.signal_late (by linarith), s.slot_zero, zero_smul]
    exact fun h' => r h'.2

lemma slot_integrable : Integrable s.slot :=
  s.slot_cd.continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc (s.slot_support.trans Ioo_subset_Icc_self))

lemma signal_mean [CompleteSpace E] : ∫ t, s.signal P Q R α β t = 0 := by
  have h : Continuous (s.start P Q R α) := by
    have := s.marker_cd.continuous
    unfold start cubic; fun_prop
  have hi : Integrable (s.start P Q R α) :=
    h.integrable_of_hasCompactSupport (.of_support_subset_isCompact
      (isCompact_Icc (a := s.τ) (b := s.τ+1)) (fun _ hn =>
        Ioo_subset_Icc_self (by_contra fun he => hn (s.start_zero he))))
  unfold signal
  rw [integral_add (hi.sub' (hi.comp_sub_right 2)) (s.slot_integrable.smul_const _),
    integral_smul_const, s.mean, zero_smul, add_zero, integral_sub hi (hi.comp_sub_right 2),
    integral_sub_right_eq_self, sub_self]

lemma cubic_analytic (p q r x : E) : AnalyticOnNhd ℝ (cubic p q r x) univ := by
  unfold cubic
  exact analyticOnNhd_const.add (analyticOnNhd_id.smul (analyticOnNhd_const.add
    (analyticOnNhd_id.smul (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)))))

/-- Recover coefficients even from a small subinterval. -/
lemma cubic_eq {p q r x p' q' r' x' : E}
    (h : cubic p q r x =ᶠ[𝓝 t] cubic p' q' r' x') :
    p = p' ∧ q = q' ∧ r = r' ∧ x = x' := by
  have e := (cubic_analytic _ _ _ _).eq_of_frequently_eq (cubic_analytic _ _ _ _) ((h.filter_mono
    (nhdsWithin_le_nhds (s := {t}ᶜ))).frequently)
  have step {a b : E} {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
      (h : (fun t => a + t • f t) =ᶠ[𝓝[>] 0] (fun t => b + t • g t)) :
      a = b ∧ f =ᶠ[𝓝[>] 0] g := by
    have l : Tendsto (fun t => a + t • f t) (𝓝[>] 0) (𝓝 (a + (0:ℝ) • f 0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul (hf.tendsto 0)))
    have r : Tendsto (fun t => b + t • g t) (𝓝[>] 0) (𝓝 (b + (0:ℝ) • g 0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul (hg.tendsto 0)))
    have he : a = b := by simpa using tendsto_nhds_unique (l.congr' h) r
    subst b
    refine ⟨rfl, ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
    exact smul_right_injective _ (ne_of_gt ht') (add_left_cancel ht)
  unfold cubic at e
  obtain ⟨e₁, e⟩ := step (by fun_prop) (by fun_prop) (EventuallyEq.of_eq e)
  obtain ⟨e₂, e⟩ := step (by fun_prop) (by fun_prop) e
  obtain ⟨e₃, e⟩ := step continuous_const continuous_const e
  exact ⟨e₁, e₂, e₃, e.exists.choose_spec⟩

/-! Compare two transmissions. First use the leftmost interval in
the closed support to sync time when the support corresponds under
positive affine change. Then compare polarization references (even
when transformed by a linear map).
-/

/-- A positive prefix is recognizable when P or R is nonzero.
The rest can be arbitrary after all slots. -/
structure Plays (f : ℝ → E) (P Q R : E) (α β : ℝ) : Prop where
  scale : ∃ k : ℝ, 0 < k ∧ ∀ t, t ≤ s.τ + 5 → f t = k • s.signal P Q R α β t
  live : P ≠ 0 ∨ R ≠ 0

variable {s} {f : ℝ → E}

lemma Plays.heard (h : s.Plays f P Q R α β) (ht : t ∈ Ioo s.τ (s.τ+1)) :
    ∃ᶠ u in 𝓝 t, f u ≠ 0 := by
  by_contra! quiet
  obtain ⟨k, hk, e⟩ := h.scale
  have z : cubic P Q R (α • P) =ᶠ[𝓝 t] cubic 0 0 0 0 := by
    filter_upwards [quiet, isOpen_Ioo.mem_nhds ht] with u hu hu'
    rw [e u (by linarith only [hu'.2]), s.signal_early (by linarith only [hu'.2]), start] at hu
    have hn : s.marker u ≠ 0 := by rwa [← Function.mem_support, s.marker_support]
    rw [smul_eq_zero_iff_right hk.ne', smul_eq_zero_iff_right hn] at hu
    rw [hu]; simp [cubic]
  obtain ⟨p, _, r, _⟩ := cubic_eq z
  exact h.live.elim (· p) (· r)

lemma signal_live {s : Beat} (h : P ≠ 0 ∨ R ≠ 0) :
    ∃ t, s.signal P Q R α β t ≠ 0 :=
  let play : s.Plays (s.signal P Q R α β) P Q R α β :=
    ⟨⟨1, zero_lt_one, fun _ _ => (one_smul _ _).symm⟩, h⟩
  (play.heard (t := s.τ+1/2) ⟨by linarith, by linarith⟩).exists

lemma Plays.heard_range (h : s.Plays f P Q R α β)
    (hn : ∃ᶠ u in 𝓝 t, f u ≠ 0) (ht : t < s.τ+2) :
    t ∈ Icc s.τ (s.τ+1) := by
  obtain ⟨k, _, e⟩ := h.scale
  by_contra ht'
  apply hn
  filter_upwards [gt_mem_nhds ht, isClosed_Icc.isOpen_compl.mem_nhds ht'] with u hu hu'
  rw [not_ne_iff, e u (by linarith), s.signal_early hu.le, s.start_zero
    (fun h => hu' (Ioo_subset_Icc_self h)), smul_zero]

variable {g : ℝ → E} {P' Q' R' : E} {α' β' : ℝ}

lemma endpoints_side {e : ℝ ≃o ℝ}
    (hf : s.Plays f P Q R α β) (hg : s.Plays g P' Q' R' α' β')
    (m : MapsTo e (Function.support f) (Function.support g)) :
    s.τ ≤ e s.τ ∧ (e s.τ = s.τ → e (s.τ+1) ≤ s.τ+1) := by
  have h : Icc s.τ (s.τ+1) ⊆ closure (Function.support f) := by
    rw [← closure_Ioo (by linarith)]
    exact closure_minimal (fun _ ht => mem_closure_iff_frequently.mpr (hf.heard ht))
      isClosed_closure
  have k := ((m.closure e.continuous).mono_left h).image_subset
  rw [e.image_Icc] at k
  have step {u} (hu : u ∈ Icc (e s.τ) (e (s.τ+1))) (ht : u < s.τ+2) :=
    hg.heard_range (mem_closure_iff_frequently.mp (k hu)) ht
  constructor
  · by_contra! hn
    exact hn.not_ge (step ⟨le_rfl, e.monotone (by linarith)⟩ (by linarith)).1
  · intro a
    by_contra! hn
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hn (show s.τ+1 < s.τ+2 by linarith))
    exact hv.not_ge (step ⟨by linarith, (lt_min_iff.mp hv').1.le⟩ (lt_min_iff.mp hv').2).2

lemma Plays.no_delay {a b : ℝ}
    (hf : s.Plays f P Q R α β) (hg : s.Plays g P' Q' R' α' β') (hb : 0 < b)
    (sync : ∀ u, f u = 0 ↔ g (a + b * u) = 0) :
    a = 0 ∧ b = 1 := by
  let e := (OrderIso.mulLeft₀ b hb).trans (OrderIso.addLeft a)
  change ∀ u, _ ↔ g (e u) = 0 at sync
  obtain ⟨p,q⟩ := endpoints_side (e := e) hf hg (fun u => mt (sync u).mpr)
  obtain ⟨p',q'⟩ := endpoints_side (e := e.symm) hg hf (fun u => mt
    (by simpa using (sync (e.symm u)).mp))
  have e₀ : e s.τ = s.τ := le_antisymm (e.le_symm_apply.mp p') p
  have e₁ : e (s.τ+1) = s.τ+1 := le_antisymm (q e₀)
    (e.symm_apply_le.mp (q' (e.symm_apply_eq.mpr e₀.symm)))
  change a + b * _ = _ at e₀ e₁
  grind only

lemma Plays.read
    (hf : s.Plays f P Q R α β) (hg : s.Plays g P' Q' R' α' β')
    (L : E →ₗ[ℝ] E) (read : ∀ u, f u = L (g u))
    (indep : ∀ a b c d : ℝ, a • P + b • Q = c • P + d • Q → a = c ∧ b = d) :
    α = α' ∧ β = β' := by
  obtain ⟨k, hk, hf⟩ := hf.scale
  obtain ⟨k', _, hg⟩ := hg.scale
  let Rf : E →ₗ[ℝ] E := (k⁻¹ * k') • L
  have e (u : ℝ) (hu : u ≤ s.τ + 5) :
      s.signal P Q R α β u = Rf (s.signal P' Q' R' α' β' u) := by
    have h := read u
    rw [hf u hu, hg u hu, map_smul] at h
    rw [show Rf _ = _ from LinearMap.smul_apply .., mul_smul, ← h,
      inv_smul_smul₀ hk.ne']
  obtain ⟨z, hz⟩ := nonempty_Ioo.mpr (show s.τ < s.τ+1 by linarith only)
  have ec : cubic P Q R (α • P) =ᶠ[𝓝 z]
      cubic (Rf P') (Rf Q') (Rf R') (α' • Rf P') := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
    have h := e u (by linarith only [hu.2])
    have early : u ≤ s.τ+2 := by linarith only [hu.2]
    rw [s.signal_early early, s.signal_early early, start, start, map_smul] at h
    have hn : s.marker u ≠ 0 := by rwa [← Function.mem_support, s.marker_support]
    simpa only [cubic, map_add, map_smul] using smul_right_injective _ hn h
  obtain ⟨ep, eq, _, last⟩ := cubic_eq ec
  rw [← ep] at last
  refine ⟨(indep α 0 α' 0 (by rw [last])).1, ?_⟩
  obtain ⟨u, hu⟩ := s.hits
  have h := e u (s.slot_support hu).2.le
  rw [s.signal_last hu, s.signal_last hu, map_smul] at h
  have k := smul_right_injective _ hu h
  rw [rotate, rotate, map_smul, map_add, map_smul, ← ep, ← eq, smul_add, smul_add,
    smul_smul, smul_smul] at k
  obtain ⟨c,d⟩ := indep _ _ _ _ k
  rw [c] at d
  exact mul_left_cancel₀ (by positivity) d

end Beat

/-! ## Polarization

Realize P,Q,R as transverse traceless tensors varying polynomially
with angle. First two: spin-2 pair from a projected and rotated
axis. At their zeros on the axis use the third to keep the signature
live. -/

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

public abbrev Tensor := Mat 3 3

namespace Polar
open _root_.Matrix
variable (i : Fin 3) {n : V 3}

def u (n : V 3) : V 3 := Pi.single i 1 ⨯₃ n
def v (n : V 3) : V 3 := n ⨯₃ u i n

lemma unit (hn : n ∈ sky) : n ⬝ᵥ n = 1 := by
  rw [← rad_sq, show rad n = 1 from hn, one_pow]

lemma un : u i n ⬝ᵥ n = 0 := by rw [dotProduct_comm, u, dot_cross_self]
lemma vn : v i n ⬝ᵥ n = 0 := by rw [dotProduct_comm, v, dot_self_cross]
lemma uv : u i n ⬝ᵥ v i n = 0 := dot_cross_self _ _
lemma vu : v i n ⬝ᵥ u i n = 0 := by rw [dotProduct_comm, uv]

lemma uu (hn : n ∈ sky) : u i n ⬝ᵥ u i n = 1 - n i ^ 2 := by
  rw [u, cross_dot_cross, unit hn, single_dotProduct, single_dotProduct, dotProduct_single,
    Pi.single_eq_same]; ring

lemma vv (hn : n ∈ sky) : v i n ⬝ᵥ v i n = 1 - n i ^ 2 := by
  rw [v, cross_dot_cross, unit hn, uu i hn, un, mul_zero, one_mul, sub_zero]

def P (n : V 3) := vecMulVec (u i n) (u i n) - vecMulVec (v i n) (v i n)
def Q (n : V 3) := vecMulVec (u i n) (v i n) + vecMulVec (v i n) (u i n)

lemma P_mem (hn : n ∈ sky) : P i n ∈ transverse n := by
  unfold P
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_sub, transpose_vecMulVec, transpose_vecMulVec]
  · simp [sub_mulVec, vecMulVec_mulVec, un, vn]
  · rw [trace_sub, trace_vecMulVec, trace_vecMulVec, uu i hn, vv i hn, sub_self]

lemma Q_mem : Q i n ∈ transverse n := by
  unfold Q
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
  · simp [add_mulVec, vecMulVec_mulVec, un, vn]
  · rw [trace_add, trace_vecMulVec, trace_vecMulVec, uv, vu, add_zero]

lemma u_cd : ContDiff ℝ ∞ (u i) :=
  (crossProduct (Pi.single i (1:ℝ))).toContinuousLinearMap.contDiff

lemma v_cd : ContDiff ℝ ∞ (v i) := by
  let C := (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (crossProduct (R := ℝ))).toContinuousLinearMap
  exact C.contDiff.clm_apply (u_cd i)

lemma prod_cd {x y : V 3 → V 3} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun n => vecMulVec (x n) (y n)) := by
  exact contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j =>
    (contDiff_pi.mp hx i).mul (contDiff_pi.mp hy j)))

lemma P_cd : ContDiff ℝ ∞ (P i) :=
  (prod_cd (u_cd i) (u_cd i)).sub (prod_cd (v_cd i) (v_cd i))

lemma Q_cd : ContDiff ℝ ∞ (Q i) :=
  (prod_cd (u_cd i) (v_cd i)).add (prod_cd (v_cd i) (u_cd i))

lemma row_sq (hn : n ∈ sky) (a b : ℝ) :
    ∑ j, (a • u i n + b • v i n) j ^ 2 = (1 - n i ^ 2) * (a^2+b^2) := by
  simp_rw [pow_two]
  rw [← dotProduct]
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    uu i hn, uv, vu, vv i hn, smul_eq_mul]
  ring

lemma sq_plane (hn : n ∈ sky) (a b : ℝ) :
    sq (a • P i n + b • Q i n) = (1 - n i ^ 2)^2 * (2 * (a^2 + b^2)) := by
  have row (j) : (a • P i n + b • Q i n) j =
      (a • u i n + b • v i n) j • u i n +
      (b • u i n + (-a) • v i n) j • v i n := by
    funext k
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [sq, row, row_sq i hn]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, row_sq i hn, row_sq i hn]
  ring

lemma sq_rotate (hn : n ∈ sky) (a : ℝ) :
    sq (Beat.rotate (P i n) (Q i n) a) = (1 - n i ^ 2)^2 * 2 := by
  have h : 0 < 1 + a^2 := by positivity
  rw [Beat.rotate, sq_smul, inv_pow, Real.sq_sqrt h.le, ← one_smul ℝ (P i n),
    sq_plane i hn, one_pow]
  exact (inv_mul_eq_iff_eq_mul₀ h.ne').mpr (by ring)

lemma independent (hn : n ∈ sky) (hi : 1 - n i ^ 2 ≠ 0)
    (a b c d : ℝ) (eqn : a • P i n + b • Q i n = c • P i n + d • Q i n) :
    a = c ∧ b = d := by
  have z : (a-c) • P i n + (b-d) • Q i n = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, eqn, sub_self]
  have s := sq_plane i hn (a-c) (b-d)
  rw [z, show sq 0 = 0 by simp [sq], eq_comm, mul_eq_zero, mul_eq_zero] at s
  have t := (s.resolve_left (pow_ne_zero _ hi)).resolve_left (by norm_num)
  constructor <;> exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (a-c), sq_nonneg (b-d)]))

lemma singular (hn : n ∈ sky) (h : P i n = 0) : 1 - n i ^ 2 = 0 := by
  by_contra h'
  exact one_ne_zero (independent i hn h' 1 0 0 0 (by simp [h])).1

lemma live (hn : n ∈ sky) : P 0 n ≠ 0 ∨ P 1 n ≠ 0 := by
  by_contra! h
  have e := unit hn
  rw [dotProduct, Fin.sum_univ_three] at e
  linarith [singular _ hn h.1, singular _ hn h.2, sq_nonneg (n 2)]

lemma probe {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ n ∈ sky, n 0 = t ∧ 1 - n 0 ^ 2 ≠ 0 := by
  have pos : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
  let n := ![t, Real.sqrt (1-t^2), (0:ℝ)]
  refine ⟨n, ?_, rfl, pos.ne'⟩
  change rad n = 1
  rw [rad, dotProduct, Fin.sum_univ_three]
  change Real.sqrt (t*t + Real.sqrt (1-t^2)*Real.sqrt (1-t^2) + 0*0) = 1
  rw [Real.mul_self_sqrt pos.le, show t*t + (1-t^2) + 0*0 = 1 by ring, Real.sqrt_one]

end Polar

/-! ## The signal, assembled -/

open Polar

structure Drum where
  beat : Beat
  phase : StringSpace × ℝ → ℝ
  phase_cd : ContDiff ℝ ∞ phase
  phase_sep : ∀ x y, (∀ t ∈ Ioo (0:ℝ) 1, phase (x,t) = phase (y,t)) → x = y

namespace Drum

variable (d : Drum)

abbrev τ := d.beat.τ

def Cancels (w : ℝ → ℝ) : Prop :=
  ∫ u, d.beat.slot u * w (-u) = 0

theorem make {ι : Type} [Finite ι] (a : ℝ) (w : ι → ℝ → ℝ) (hw : ∀ j, Continuous (w j)) :
    ∃ d : Drum, d.τ = a ∧ ∀ j, d.Cancels (w j) := by
  obtain ⟨beat, ha, hc⟩ := Beat.exists_moments a (fun j u => w j (-u))
    (fun j => (hw j).comp continuous_neg)
  obtain ⟨φ, h, sep⟩ := separator
  exact ⟨⟨beat, φ, h, sep⟩, ha, hc⟩

def emit (x : StringSpace) (n : V 3) : ℝ → Tensor :=
  d.beat.signal (P 0 n) (Q 0 n) (P 1 n) (n 0) (d.phase (x,n 0))

theorem cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {s : X → StringSpace} {n : X → V 3} {t : X → ℝ}
    (hs : ContDiffAt ℝ ∞ s x) (hn : ContDiffAt ℝ ∞ n x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun z => d.emit (s z) (n z) (t z)) x :=
  let h := contDiffAt_pi.mp hn 0
  d.beat.signal_cd ((P_cd 0).contDiffAt.comp x hn) ((Q_cd 0).contDiffAt.comp x hn)
    ((P_cd 1).contDiffAt.comp x hn) h (d.phase_cd.contDiffAt.comp x (hs.prodMk h)) ht

variable (x y : StringSpace) {n : V 3}

theorem live_emit (hn : n ∈ sky) : ∃ t, d.emit x n t ≠ 0 :=
  Beat.signal_live (live hn)

theorem emit_mem (hn : n ∈ sky) (t : ℝ) : d.emit x n t ∈ transverse n := by
  have hp := P_mem 0 hn
  have hq := Q_mem 0 (n := n)
  have hr := P_mem 1 hn
  let S := transverse n
  have m u : d.beat.start (P 0 n) (Q 0 n) (P 1 n) (n 0) u ∈ S :=
    S.smul_mem _ (S.add_mem hp (S.smul_mem _ (S.add_mem hq (S.smul_mem _
      (S.add_mem hr (S.smul_mem _ (S.smul_mem _ hp)))))))
  exact S.add_mem (S.sub_mem (m _) (m _))
    (S.smul_mem _ (S.smul_mem _ (S.add_mem hp (S.smul_mem _ hq))))

theorem zero {t : ℝ} (h : t ∉ Ioo d.τ (d.τ+5)) : d.emit x n t = 0 :=
  d.beat.signal_zero h

theorem mean : ∫ t, d.emit x n t = 0 :=
  d.beat.signal_mean

theorem sq_eq (hn : n ∈ sky) (t : ℝ) : sq (d.emit x n t) = sq (d.emit y n t) := by
  unfold emit
  by_cases h : d.beat.slot t = 0
  · rw [Beat.signal, Beat.signal, h, zero_smul, zero_smul]
  · rw [d.beat.signal_last h, d.beat.signal_last h, sq_smul, sq_smul,
      sq_rotate _ hn, sq_rotate _ hn]

theorem cancelled {w : ℝ → ℝ} (h : d.Cancels w) :
    ∫ t, w (-t) • (d.emit x n t - d.emit y n t) = 0 := by
  simp only [emit, Beat.signal_change, smul_smul, mul_comm _ (d.beat.slot _)]
  rw [integral_smul_const, h, zero_smul]

end Drum

/-- Signature on a news, read up to positive affine change per generator
and a linear transformation fixed along it. -/
def Plays (f : News) (d : Drum) (x : StringSpace) : Prop :=
  ∀ n ∈ sky, ∃ k : ℝ, 0 < k ∧ ∀ t, t ≤ d.τ + 5 → f (tx t n) = k • d.emit x n t

/-- Necessary condition for equivalence. -/
@[expose] public def Echo (f g : News) : Prop :=
  ∀ n ∈ sky, ∃ m ∈ sky, ∃ (a b : ℝ) (L J : Tensor →ₗ[ℝ] Tensor),
    0 < b ∧
    (∀ t, f (tx t n) = L (g (tx (a+b*t) m))) ∧
    (∀ t, g (tx (a+b*t) m) = J (f (tx t n)))

theorem Echo.refl (f : News) : Echo f f := by
  intro n hn
  refine ⟨n, hn, 0, 1, .id, .id, zero_lt_one, ?_, ?_⟩ <;> simp

lemma Plays.heard {f : News} {d : Drum} {x : StringSpace} {n : V 3}
    (h : Plays f d x) (hn : n ∈ sky) :
    d.beat.Plays (fun t => f (tx t n)) (P 0 n) (Q 0 n) (P 1 n) (n 0) (d.phase (x,n 0)) :=
  ⟨h n hn, live hn⟩

theorem Plays.unique {f g : News} {d : Drum} {x y : StringSpace}
    (hf : Plays f d x) (hg : Plays g d y) (h : Echo f g) :
    x = y := by
  apply d.phase_sep
  intro t ht
  obtain ⟨n, hn, rfl, hi⟩ := probe ht
  obtain ⟨m, hm, a,b,L,J,hb,l,j⟩ := h n hn
  have p := hf.heard hn
  have q := hg.heard hm
  have sync t : f (tx t n) = 0 ↔ g (tx (a + b*t) m) = 0 :=
    ⟨fun e => by rw [j, e, map_zero], fun e => by rw [l, e, map_zero]⟩
  obtain ⟨rfl,rfl⟩ := p.no_delay q hb sync
  simp only [one_mul, zero_add] at l
  obtain ⟨e,k⟩ := p.read q L l (independent _ hn hi)
  rwa [← e] at k

/-! ## Compact-time toolkit for the construction -/

open NP

variable {n : V 3} {p : V 4} {f g : News} {a b c : ℝ}

lemma sky_compact : IsCompact sky := isCompact_rad_eq _

variable {J M : V 3 → ℝ} {r ε : ℝ}

lemma extend_zero (h : Smooth f) {P : ℝ → Prop}
    (hz : ∀ p ∈ cyl, P (p 0) → f p = 0) (p : V 4) (hp : P (p 0)) : f p = 0 := by
  rw [h.degree]
  by_cases z : sp p = 0
  · rw [z, dir_zero, h.zero]
  · exact hz _ (tx_sky _ (rad_dir z)) hp

lemma Confined.sub (h : Confined a b f) (j : Confined a b g) : Confined a b (f - g) :=
  fun p hp => by rw [Pi.sub_apply, h p hp, j p hp, sub_self]

lemma Confined.support (h : Confined a b f) (p : V 4) (hp : max (-a) b + 1 ≤ |p 0|) :
    f p = 0 := by
  refine h _ fun ht => ?_
  have le : |p 0| ≤ max (-a) b :=
    abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans ht.1, ht.2.trans (le_max_right ..)⟩
  linarith

public lemma band_compactTime (h : ∀ p, p 0 ∉ Icc a b → f p = 0) : CompactTime f :=
  ⟨_, Confined.support h⟩

public theorem bandOpen (k : ℕ) (s : Set News) (hs : OpenAtOrder k s) : BandOpen k s := by
  intro a b f hf on
  have h : Confined a b f :=
    extend_zero (P := (· ∉ Icc a b)) (hs.schwartz _ hf).toSmooth on
  obtain ⟨ε, he, good⟩ := hs.contains _ hf
  let B := 1 + max |a| |b|
  let C := B ^ (3.9 + (k : ℝ))
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨ε/C, by positivity, ?_⟩
  intro g smooth band small
  have j : Confined a b g :=
    extend_zero (P := (· ∉ Icc a b)) smooth band
  apply good _ (smooth.schwartz (band_compactTime j))
  intro l hl p hp
  by_cases ht : p 0 ∈ Icc a b
  · refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
      ((le_div_iff₀ hc).mp (small l hl p hp ht))
    have pB : 1 + |p 0| ≤ B :=
      add_le_add le_rfl (abs_le.mpr ⟨(neg_le.mpr
        ((neg_le_abs a).trans (le_max_left ..))).trans ht.1,
        ht.2.trans ((le_abs_self b).trans (le_max_right ..))⟩)
    refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
      (add_le_add le_rfl (Nat.cast_le.mpr (List.count_le_length.trans hl)))).trans
        (Real.rpow_le_rpow (by positivity) pB (by positivity))
  · rw [(j.sub h).deriv ht, norm_zero, zero_mul]; exact he.le

lemma integrable_weight (h : CompactTime f) (s : Smooth f) (hn : n ∈ sky)
    (w : ℝ → ℝ) (hw : Continuous w) :
    Integrable (fun u => w (-u) • f (tx u n)) := by
  obtain ⟨r, hr⟩ := h
  refine ((hw.comp continuous_neg).smul
    (smooth_line s hn)).integrable_of_hasCompactSupport ?_
  refine .of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) ?_
  intro u hu
  refine abs_le.mp (le_of_not_ge fun h => hu ?_)
  change w (-u) • f (tx u n) = 0
  rw [hr (tx u n) h, smul_zero]

/-! ## Play at assigned volume
The angular arrays `M` tune amplitude; `r` is an optional compression in time
(for a variant with prescribed slot).
-/

def Bright (J : V 3 → ℝ) : Prop := ∀ n ∈ sky, ContDiffAt ℝ ∞ J n ∧ 0 < J n

def north (p : V 4) := dir (sp p)

lemma north_at (hp : p ∈ cyl) : north p = sp p := dir_eq hp

lemma north_mem (hp : p ∈ cyl) : north p ∈ sky := by rw [north_at hp]; exact hp

lemma north_cd (hp : p ∈ cyl) : ContDiffAt ℝ ∞ north p :=
  (contDiffAt_dir (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one hp.symm))).comp p
    contDiffAt_id.sp

namespace Drum
variable (d : Drum) (x : StringSpace)

def note (r : ℝ) (M : V 3 → ℝ) (x : StringSpace) : News :=
  fun p => M (north p) • d.emit x (north p) (r * p 0)

lemma line (hn : n ∈ sky) (t : ℝ) :
    d.note r M x (tx t n) = M n • d.emit x n (r * t) := by
  simp only [note, north, sp_tx, dir_eq hn, tx_zero]

lemma band (hr : 0 < r) : Confined (d.τ / r) ((d.τ+5) / r) (d.note r M x) := by
  intro p hp
  rw [note, d.zero, smul_zero]
  exact fun h => hp ⟨(div_le_iff₀' hr).mpr h.1.le, (le_div_iff₀' hr).mpr h.2.le⟩

lemma emit_cd (r : ℝ) (hp : p ∈ cyl) :
    ContDiffAt ℝ ∞ (fun z : StringSpace × V 4 => d.emit z.1 (north z.2) (r * z.2 0)) (x,p) :=
  d.cd contDiffAt_fst ((north_cd hp).comp (f := Prod.snd) (x,p) contDiffAt_snd)
    (contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_snd 0))

lemma joint (h : Bright M) (hp : p ∈ cyl) :
    ContDiffAt ℝ ∞ (Function.uncurry (d.note r M)) (x,p) :=
  (((h _ (north_mem hp)).1.comp p (north_cd hp)).comp (x,p) contDiffAt_snd).smul
    (d.emit_cd x r hp)

lemma null (t : ℝ) : d.emit x 0 t = 0 := by
  have ep i : P i 0 = 0 := by simp [P, u, v]
  have eq i : Q i 0 = 0 := by simp [Q, u, v]
  simp [emit, ep, eq, Beat.signal, Beat.start, Beat.cubic, Beat.rotate]

lemma schwartz (hr : 0 < r) (h : Bright M) : Schwartz (d.note r M x) := by
  refine Smooth.schwartz ?_ (band_compactTime (d.band x hr))
  refine ⟨fun p hp => angular_at ?_ ?_, fun p => ?_, fun t => ?_⟩
  · exact (d.joint x h hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  · rw [note, north_at hp]
    exact (transverse _).smul_mem _ (d.emit_mem x hp _)
  · simp only [note, north, sp_tx, dir_dir, tx_zero]
  · simp only [note, north, sp_tx, dir_zero, null, smul_zero]

lemma no_memory : memory (d.note r M x) = 0 := by
  funext n
  simp only [memory, note, north, sp_tx, tx_zero, integral_smul, Pi.zero_apply]
  rw [Measure.integral_comp_mul_left, d.mean, smul_zero, smul_zero]

def price := energy (d.note 1 1 0)

lemma bright_price : Bright d.price := by
  intro n hn
  have h := d.schwartz 0 (M := 1) zero_lt_one (fun _ _ => ⟨contDiffAt_const, zero_lt_one⟩)
  obtain ⟨t, ht⟩ := d.live_emit 0 hn
  refine ⟨(G.Flux.rapid h _).energy_cd hn, energy_pos (t := t) h hn ?_⟩
  rwa [d.line 0 hn, Pi.one_apply, one_mul, one_smul]

/-- Amplitude realizing a given energy. -/
def volume (r : ℝ) (J : V 3 → ℝ) (n : V 3) := Real.sqrt (r * J n / d.price n)

lemma base_pos (hr : 0 < r) (h : Bright J) (hn : n ∈ sky) :
    0 < r * J n / d.price n :=
  div_pos (mul_pos hr (h n hn).2) (d.bright_price n hn).2

lemma bright_volume (hr : 0 < r) (h : Bright J) : Bright (d.volume r J) := by
  intro n hn
  have p := d.base_pos hr h hn
  obtain ⟨cd, pos⟩ := d.bright_price n hn
  exact ⟨((contDiffAt_const.mul (h n hn).1).div cd pos.ne').sqrt p.ne',
    Real.sqrt_pos_of_pos p⟩

lemma paid (hr : 0 < r) (h : Bright J) (hn : n ∈ sky) {s : ℝ}
    (hm : M n = s * d.volume r J n) : energy (d.note r M x) n = s^2 * J n := by
  have e : ∫ t, fluxPair (d.emit x n t) (d.emit x n t) = d.price n := by
    simp only [price, energy, bracket, d.line 0 hn, Pi.one_apply, one_mul, one_smul,
      pair_self, d.sq_eq x 0 hn]
  simp only [energy, bracket, d.line x hn, pair_smul_left, pair_smul_right, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun t => fluxPair (d.emit x n t) (d.emit x n t)),
    e, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
    ← mul_assoc, ← pow_two, hm, mul_pow, volume, Real.sq_sqrt (d.base_pos hr h hn).le]
  have := (d.bright_price _ hn).2
  field_simp

end Drum

/-- Variant for adding late markers: a prescribed time slot and angular
energy, zero memory. Compress a single drum note. -/
public lemma slot (hab : a < b) (h : ∀ n ∈ sky, ContDiffAt ℝ ∞ J n ∧ 0 < J n) :
    ∃ f, Schwartz f ∧ (∀ p, p 0 ∉ Icc a b → f p = 0) ∧ memory f = 0 ∧
      ∀ n ∈ sky, energy f n = J n := by
  let r := 5 / (b-a)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d, hd, -⟩ := Drum.make (a*r) (fun _ : Unit => 0) (fun _ => continuous_const)
  refine ⟨_, d.schwartz 0 hr (d.bright_volume hr h), ?_, d.no_memory 0, fun n hn => ?_⟩
  · have e : a*r + 5 = b*r := by unfold r; field_simp [(sub_pos.mpr hab).ne']; ring
    have t := d.band 0 (M := d.volume r J) hr
    rwa [hd, e, mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne'] at t
  · rw [d.paid 0 hr h hn (one_mul _).symm, one_pow, one_mul]

/-! ## Prefix a pulse with a code -/

/-- Coded variant of the cube theorem (analytic part). -/
@[expose] public def Coded (F : HilbertCube → News) : Prop :=
  ∀ t s, Echo (F t) (F s) → t = s

namespace Drum

def program (d : Drum) (M : V 3 → ℝ) (g : News) (x : StringSpace) :=
  d.note 1 M x + g

variable (d : Drum) (x y : StringSpace)

lemma confined : Confined d.τ (d.τ+5) (d.note 1 M x) := by
  simpa only [div_one] using d.band x (M := M) zero_lt_one

lemma continuous : Continuous (d.program M g) := by
  refine continuous_pi fun p => continuous_iff_continuousAt.mpr fun x => ?_
  unfold program note
  exact ((continuousAt_const (y := M (north p))).smul
    (d.cd (x := x) contDiffAt_id contDiffAt_const contDiffAt_const).continuousAt).add
      continuousAt_const

lemma ctl_cont (h : Bright M) (k : ℕ) (m : ℝ) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, Control k m (d.program M g y - d.program M g x) ε := by
  simp only [program, add_sub_add_right_eq_sub]
  refine Control.eventually_confined ?_
    (.of_forall fun y => (d.confined y).sub (d.confined x)) k m he
  intro p hp
  have z := d.joint x (r := 1) h hp
  have t := (((tendsCAt_const (tendsto_id (x := 𝓝 x))).prodMk tendsCAt_id).andThen
    z.tendsCAt).sub ((tendsCAt_fixed.prodMk tendsCAt_id).andThen z.tendsCAt)
  simpa only [Function.uncurry_apply_pair, sub_self] using! t

lemma mem_eq (h : Bright M) (s : Schwartz g) : memory (d.program M g x) = memory g := by
  rw [program, memory_add (d.schwartz x zero_lt_one h) s, d.no_memory, zero_add]

def Quiet (g : News) := ∀ p, p 0 ≤ d.τ + 5 → g p = 0

lemma energy_eq (h : Bright M) (s : Schwartz g) (q : d.Quiet g) :
    energy (d.program M g x) = energy (d.note 1 M x) + energy g := by
  refine energy_add_disjoint (d.schwartz x zero_lt_one h) s (fun p => ?_)
  by_cases hp : p 0 ≤ d.τ + 5
  · exact .inr (q p hp)
  · exact .inl (d.confined x p fun j => hp j.2)

lemma power_eq (q : d.Quiet g) (hp : p ∈ cyl) :
    power (d.program M g x) p = power (d.program M g y) p := by
  simp only [power, program, Pi.add_apply]
  by_cases ht : p 0 ≤ d.τ + 5
  · simp only [q p ht, add_zero, note, sq_smul, d.sq_eq x y (north_mem hp)]
  · have z : p 0 ∉ Icc d.τ (d.τ+5) := fun j => ht j.2
    rw [d.confined x p z, d.confined y p z]

theorem cube {ι : HilbertCube → StringSpace} (hi : Continuous ι) (inj : Function.Injective ι)
    {p : ℕ} {w : Fin p → ℝ → ℝ} (hw : ∀ i, Continuous (w i))
    (hc : ∀ i, d.Cancels (w i)) (h : Bright M) (s : Schwartz g)
    (cg : CompactTime g) (q : d.Quiet g) :
    Cube p w (d.program M g ∘ ι) ∧ Coded (d.program M g ∘ ι) := by
  let F := d.program M g ∘ ι
  have plays (x) : Plays (F x) d (ι x) := by
    intro n hn
    exact ⟨_, (h n hn).2, fun t ht => by
      rw [show F x = d.note 1 M (ι x) + g from rfl, Pi.add_apply, d.line _ hn,
        one_mul, q (tx t n) ht, add_zero]⟩
  have code : Coded F := fun x y e => inj ((plays x).unique (plays y) e)
  have injF : Function.Injective F := fun x y e => code _ _ (by rw [e]; apply Echo.refl)
  have sm x : Schwartz (F x) := (d.schwartz _ zero_lt_one h).add s
  obtain ⟨B, sup⟩ : ∃ R, ∀ x p, R ≤ |p 0| → F x p = 0 := by
    obtain ⟨B, hb⟩ := cg
    refine ⟨max (max (-d.τ) (d.τ+5) + 1) B, fun x p hp => ?_⟩
    obtain ⟨hl, hr⟩ := max_le_iff.mp hp
    exact (congrArg₂ (· + ·) ((d.confined (ι x)).support (f := d.note 1 M (ι x)) p hl)
      (hb p hr)).trans (zero_add _)
  have co x : CompactTime (F x) := ⟨_, sup x⟩
  have int x n := integrable_weight (co x) (sm x).toSmooth (n := n)
  refine ⟨⟨sm, ⟨B, sup⟩, fun t k m _ he =>
    (hi.tendsto t).eventually (d.ctl_cont (ι t) h k m he),
    ((d.continuous.comp hi).isClosedEmbedding injF).isEmbedding, int,
    fun t => jump (sm t) (co t),
    fun t u _ => d.power_eq (ι t) (ι u) q, ?_, ?_⟩, code⟩
  · intro t u n _
    simp only [Function.comp_apply, d.mem_eq _ h s]
  · intro t u i n hn
    change moment (w i) (F t) n = moment (w i) (F u) n
    rw [← sub_eq_zero, moment, moment, ← integral_sub (int t _ hn _ (hw i)) (int u _ hn _ (hw i))]
    simp only [F, Function.comp_apply, program, Pi.add_apply, ← smul_sub,
      add_sub_add_right_eq_sub, d.line _ hn, one_mul, smul_comm (w i _) (M n)]
    rw [integral_smul, d.cancelled _ _ (hc i), smul_zero]

end Drum

/-! ## Paying the exact cost

Here the charge interpolation of Iq1.3 is combined with a shear cutoff:
use `cut`, preserving memory, then attenuate by `1-δ`. The remaining debt
is only in energy. For the target

    (1-δ) * energy f + δ * J

we must add to this attenuated field an energy of

    δ * (J + (1-δ) * energy f) + (1-δ)^2 * (energy f − energy cut).

Take δ the inverse radius. After dividing by δ this debt converges
smoothly to a strictly positive function (by the cost estimate in Cut).
Tune the volume to pay this bill exactly, with no change to memory. As
the signal prefix lives in a fixed compact time window, smooth decay of
the volume is enough to control it in any of the weighted norms.
-/

open NP.G.Flux

def keep (R : ℝ) := 1 - R⁻¹

def base (f : News) (R : ℝ) := keep R • cut R f

def debt (f : News) (J : V 3 → ℝ) (R : ℝ) (n : V 3) :=
  J n + keep R * energy f n + keep R * keep R * (R * (energy f n - energy (cut R f) n))

def amplitude (d : Drum) (f : News) (J : V 3 → ℝ) (R : ℝ) (n : V 3) :=
  Real.sqrt R⁻¹ * d.volume 1 (debt f J R) n

lemma keep_tends : Tendsto keep atTop (𝓝 1) := by
  simpa using! (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero

variable (h : Center f) (j : Bright J) (d : Drum)
include h
lemma Center.symbol : Has 4 4 f := initial h.smooth h.decay

lemma Center.pulse {R} (hR : 1 ≤ R) : Schwartz (cut R f) :=
  h.symbol.pulse (by norm_num) h.smooth hR

include j

lemma tends_debt (hn : n ∈ sky) :
    TendsCAt ∞ atTop (debt f J) (J + energy f) n := by
  have t : TendsCAt ∞ atTop (fun R _ => keep R) (fun _ => 1) n := tendsCAt_const keep_tends
  simpa only [Pi.zero_apply, mul_zero, add_zero, one_mul] using!
    ((j n hn).1.tendsCAt.add (t.mul (h.symbol.energy_cd hn).tendsCAt)).add
      ((t.mul t).mul (h.symbol.cost hn))

omit h in
lemma bright_lim (hn : n ∈ sky) : 0 < (J + energy f) n :=
  add_pos_of_pos_of_nonneg (j n hn).2 (energy_nonneg ..)

lemma ready : ∀ᶠ R in atTop, Bright (debt f J R) := by
  have p : ∀ᶠ R in atTop, ∀ n ∈ sky, 0 < debt f J R n :=
    sky_compact.eventually_all fun _ hn =>
      (tends_debt h j hn).tendsto.eventually (lt_mem_nhds (bright_lim j hn))
  filter_upwards [p, eventually_ge_atTop 1] with R pos hr n hn
  have cd := h.symbol.energy_cd hn
  exact ⟨((j n hn).1.add (contDiffAt_const.mul cd)).add (contDiffAt_const.mul
    (contDiffAt_const.mul (cd.sub ((rapid (h.pulse hr) 4).energy_cd hn)))), pos n hn⟩

lemma tends_amplitude (hn : n ∈ sky) :
    TendsCAt ∞ atTop (amplitude d f J) 0 n := by
  obtain ⟨cd, pos⟩ := d.bright_price n hn
  have v := ((tendsCAt_fixed (c := 1)).mul (tends_debt h j hn)).div cd.tendsCAt pos.ne'
  have z : Tendsto (fun R : ℝ => Real.sqrt R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).sqrt
  have p : 0 < 1 * (J + energy f) n / d.price n :=
    div_pos (mul_pos zero_lt_one (bright_lim j hn)) pos
  simpa only [zero_mul] using!
    (tendsCAt_const z).mul (v.post (contDiffAt_id.sqrt p.ne'))

lemma small_amplitude {K : Set StringSpace} (hK : IsCompact K) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ x ∈ K, Control k 3.9 (d.note 1 (amplitude d f J R) x) ε := by
  refine hK.eventually_all fun x _ => Control.eventually_confined ?_
    (.of_forall fun _ => d.confined _) k _ he
  intro p hp
  have t : TendsCAt ∞ (atTop ×ˢ 𝓝 x)
      (fun z q => amplitude d f J z.1 (north q)) 0 p :=
    (north_cd hp).tendsCAt.andThen ((tends_amplitude h j d (north_mem hp)).reindex tendsto_fst)
  simpa only [Pi.zero_apply, zero_smul] using! t.smul
    (((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen (d.emit_cd x 1 hp).tendsCAt)

omit j

lemma small_base (k : ℕ) (he : 0 < ε) :
    ∀ᶠ R in atTop, Control k 3.9 (base f R - f) ε := by
  obtain ⟨C, hc⟩ := h.decay k
  have t : ∀ᶠ R in atTop, ‖keep R‖ * (ε/2) + ‖keep R - 1‖ * C ≤ ε := by
    exact ((keep_tends.norm.mul_const (ε/2)).add
      ((keep_tends.sub_const 1).norm.mul_const C)).eventually
      (ge_mem_nhds (by simpa using half_lt_self he))
  filter_upwards [eventually_ge_atTop 1, t,
    h.symbol.approx (by norm_num) k (show (3.9:ℝ) < 4 by norm_num) (half_pos he)]
    with R hr ht hu
  have m := (hu.smul (keep R)).add
    ((hc.lower le_rfl (by norm_num : (3.9:ℝ) ≤ 4)).smul (keep R-1))
    (((h.pulse hr).toSmooth.sub h.smooth).smul _) (h.smooth.smul _)
  rw [smul_sub, sub_smul, one_smul, sub_add_sub_cancel] at m
  exact m.mono ht

variable {R : ℝ}

omit h in
lemma amp (hr : 1 ≤ R) (r : Bright (debt f J R)) :
    Bright (amplitude d f J R) := by
  intro n hn
  obtain ⟨cd, pos⟩ := d.bright_volume zero_lt_one r n hn
  have := zero_lt_one.trans_le hr
  exact ⟨contDiffAt_const.mul cd, mul_pos (by positivity) pos⟩

lemma matched (hr : 1 ≤ R) (r : Bright (debt f J R)) (q : d.Quiet (base f R)) (x : StringSpace) :
    Match f J R⁻¹ (d.program (amplitude d f J R) (base f R) x) := by
  have s : Schwartz (base f R) := (h.pulse hr).smul _
  have m := amp d hr r
  constructor
  · intro n hn
    rw [d.mem_eq x m s, base, memory_smul, Pi.smul_apply,
      h.symbol.memory_cut (by norm_num) hr hn]
    rfl
  · intro n hn
    have hp := zero_lt_one.trans_le hr
    rw [d.energy_eq x m s q, Pi.add_apply, d.paid x zero_lt_one r hn
      (M := amplitude d f J R) (s := Real.sqrt R⁻¹) rfl,
      Real.sq_sqrt (by positivity), base, energy_smul, Pi.smul_apply, smul_eq_mul]
    unfold debt keep
    field_simp
    ring

omit h

public theorem coded_cube (f : News) (center : Center f) (J : V 3 → ℝ)
    (positive : ∀ n ∈ sky, ContDiffAt ℝ ∞ J n ∧ 0 < J n)
    (k : ℕ) (ε : ℝ) (he : 0 < ε)
    (p : ℕ) (w : Fin p → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) :
    ∃ F, Cube p w F ∧ Coded F ∧
      (∀ t, Control k 3.9 (F t - f) ε) ∧
      ∃ δ ∈ Ioo (0:ℝ) 1, ∀ t, Match f J δ (F t) := by
  obtain ⟨a, ha⟩ := center.silence
  obtain ⟨d, hd, hc⟩ := Drum.make (a-6) w hw
  obtain ⟨ι, hi, inj⟩ := encoding.embeds
  obtain ⟨R, gt, ra, r, cost, hit⟩ :=
    ((eventually_gt_atTop (1:ℝ)).and ((eventually_ge_atTop a).and
      ((ready center positive).and
        ((small_base center k (half_pos he)).and
          (small_amplitude center positive d (isCompact_range hi) k (half_pos he)))))).exists
  have hr := gt.le
  have m := amp d hr r
  have s : Schwartz (base f R) := (center.pulse hr).smul _
  have c : CompactTime (base f R) := by
    obtain ⟨B, hb⟩ := cut_compact hr f
    exact ⟨B, fun p hp => by rw [base, Pi.smul_apply, hb p hp, smul_zero]⟩
  have q : d.Quiet (base f R) := by
    refine extend_zero (P := (· ≤ d.τ + 5)) s.toSmooth (fun p hp ht => ?_)
    rw [base, Pi.smul_apply, cut_quiet hr ra ha p hp (by linarith only [hd, ht]), smul_zero]
  obtain ⟨cube, code⟩ := d.cube hi inj hw hc m s c q
  refine ⟨_, cube, code, fun t => ?_, R⁻¹,
    ⟨inv_pos.mpr (zero_lt_one.trans gt), inv_lt_one_of_one_lt₀ gt⟩,
    fun _ => matched center d hr r q _⟩
  rw [Function.comp_apply, Drum.program, add_sub_assoc]
  exact ((hit _ (mem_range_self t)).add cost (d.schwartz _ zero_lt_one m).toSmooth
    (s.toSmooth.sub center.smooth)).mono (add_halves ε).le

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power
