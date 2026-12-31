module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Diamond
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import Mathlib.Analysis.Normed.Module.Connected
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finishing the rectangle of diamonds

* Transfer the bounds and singularity from the raw cartridge.
* Obtain immersion in the secant sense needed for polynomial extraction:
  apply tangent detection on secants **on the diagonal** of the pair of
  Hilbert cubes. Use polynomial extraction independently on each side
  and relabel.
* Produce the canvas and resolutions for the corollary from this rectangle.

See `rectangle` at end for the order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Transfer at zero -/

namespace Glue

variable {X : Type}
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma zoom_tendsto {m : ℝ} (hm : 0 < m) :
    Tendsto (fun z : V 4 => m • z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using tendsto_const_nhds.smul tendsto_id (c := m) (a := (0 : V 4))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact smul_ne_zero hm.ne' hz

lemma zoom_jet (f : V 4 → F) {m : ℝ} (hm : 0 < m) (z : V 4) (k : ℕ) :
    iteratedFDeriv ℝ k (fun p => f (m • p)) z =
      m ^ k • iteratedFDeriv ℝ k f (m • z) := by
  let S : V 4 ≃L[ℝ] V 4 :=
    Units.mk0 m hm.ne' • ContinuousLinearEquiv.refl ℝ _
  change iteratedFDeriv ℝ k (f ∘ S) z = m ^ k • iteratedFDeriv ℝ k f (S z)
  have h := S.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (S z)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [h]
  ext v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (iteratedFDeriv ℝ k f (S z)) (fun i => m • v i) = m ^ k • (iteratedFDeriv ℝ k f (S z)) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ k f (S z)).map_smul_univ (fun _ => m) v

lemma bound (f : X → V 4 → F) {g : X → V 4 → F} {m : ℝ} (hm : 0 < m)
    (eq : ∀ᶠ z in 𝓝[≠] 0, ∀ x, g x z = f x (m • z))
    {k : ℕ} {C : ℝ} (h : ∀ᶠ z in 𝓝[≠] 0, ∀ x,
      ‖z‖ ^ k * ‖iteratedFDeriv ℝ k (f x) z‖ ≤ C * (1 + |Real.log ‖z‖|))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝[≠] 0, ∀ x,
      ‖z‖ ^ ((k : ℝ) + δ) * ‖iteratedFDeriv ℝ k (g x) z‖ ≤ 1 := by
  have hl : Tendsto (fun r : ℝ => C * (r ^ δ + |Real.log r * r ^ δ|)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using
      ((tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.rpow_const (Or.inr hd.le)).tendsto).add
        (tendsto_log_mul_rpow_nhdsGT_zero hd).abs).const_mul C
  have ht := hl.comp (tendsto_norm_nhdsNE_zero.comp (zoom_tendsto hm))
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr eq,
      (zoom_tendsto hm).eventually h,
      ht.eventually_le_const (Real.rpow_pos_of_pos hm δ)]
    with z hz eg hb hC x
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at eg
  have eg' : g x =ᶠ[𝓝 z] fun p => f x (m • p) := eg.mono fun _ e => e x
  rw [(eg'.iteratedFDeriv ℝ k).eq_of_nhds, zoom_jet _ hm, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_natCast]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hm δ)
  rw [mul_one]
  refine le_trans ?_ hC
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ = (‖m • z‖ ^ k * ‖iteratedFDeriv ℝ k (f x) (m • z)‖) * ‖m • z‖ ^ δ := by
      rw [norm_smul, Real.norm_of_nonneg hm.le, Real.mul_rpow hm.le (norm_nonneg _)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hb x) (by positivity)).trans (le_of_eq (by ring))

end

lemma subpower {r : Raw X} {T : ℝ}
    (hp : 0 < T) (hs : r.Spec T)
    {m : ℝ} (hm : 0 < m)
    {g : X → V 4 → Mat 4 4}
    (eq : ∀ᶠ z in 𝓝[≠] 0, ∀ x, g x z = r.g x (m • z)) :
    Subpower g := by
  have sm : ∀ᶠ z : V 4 in 𝓝[≠] 0, rad z < T ∧ z ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (continuous_rad.continuousAt.eventually
      (gt_mem_nhds (by simpa using hp)))).and self_mem_nhdsWithin
  let gi (g : X → V 4 → Mat 4 4) x z := (g x z)⁻¹
  let lapse (g : X → V 4 → Mat 4 4) x z := ((g x z)⁻¹ 0 0)⁻¹
  have ei : ∀ᶠ z in 𝓝[≠] 0, ∀ x, gi g x z = gi r.g x (m • z) :=
    eq.mono fun z h x => by simp [gi, h]
  have el : ∀ᶠ z in 𝓝[≠] 0, ∀ x, lapse g x z = lapse r.g x (m • z) :=
    eq.mono fun z h x => by simp [lapse, h]

  intro k δ hδ
  obtain ⟨C, h⟩ := hs.power k
  obtain ⟨C₀, h₀⟩ := hs.power 0
  refine ⟨1, ?_⟩
  filter_upwards [
    bound r.g hm eq (sm.mono fun z hz x => (h x z hz.1 hz.2).1) hδ,
    bound (gi r.g) hm ei (sm.mono fun z hz x => (h x z hz.1 hz.2).2.1) hδ,
    bound (lapse r.g) hm el (sm.mono fun z hz x => (h₀ x z hz.1 hz.2).2.2) hδ]
    with z ht hi hl x
  refine ⟨ht x, hi x, ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_add, lapse, Real.norm_eq_abs] using hl x

lemma singular {g₁ g₂ : V 4 → Mat 4 4} (h : ¬ Obstruct.Removable g₁)
    {m : ℝ} (hm : 0 < m) (heq : ∀ᶠ z in 𝓝[≠] 0, g₂ z = g₁ (m • z)) :
    ¬ Obstruct.Removable g₂ := by
  rintro ⟨F, p, k, hk, hl, ht, he⟩
  let S : V 4 → V 4 := fun z => m⁻¹ • z
  have hS : Tendsto S (𝓝[≠] 0) (𝓝[≠] 0) := zoom_tendsto (by positivity)
  apply h
  refine ⟨F ∘ S, p, fun y => (m ^ 2) • k y, hk.const_smul _,
    hl.mono fun _ h => h.smul (by positivity), ht.comp hS, ?_⟩
  filter_upwards [hS.eventually he, hS.eventually heq] with z hz hg
  have c : ContDiffAt ℝ 2 S z := contDiffAt_id.const_smul _
  refine ⟨hz.1.comp z c, ?_⟩
  have hs : jacmat S z = m⁻¹ • 1 := by
    ext i j
    have d : fderiv ℝ S z = m⁻¹ • ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul m⁻¹).fderiv
    simp [jacmat, pd, d, Pi.single_apply, Matrix.one_apply]
  rw [Coord.pullback_comp (hz.1.differentiableAt (by simp)) (c.differentiableAt (by simp))]
  refine Eq.symm ?_
  rw [Coord.pullback, hs, pull_smul, pull_one, Coord.pullback, smul_pull, smul_smul,
      ← mul_pow, inv_mul_cancel₀ hm.ne', one_pow, one_smul]
  exact hz.2.symm.trans (hg.trans (by rw [show m • S z = z from smul_inv_smul₀ hm.ne' _]))

end Glue

/-! ### Subpower estimates also for the conformal metric -/

section

variable {X : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Root (g : X → V 4 → E) (δ : ℝ) :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] 0, ∀ x,
    ‖z‖ ^ ((j : ℝ) + δ) * ‖iteratedFDeriv ℝ j (g x) z‖ ≤ C

lemma Root.all {g : X → V 4 → E} {δ : ℝ} (h : Root g δ) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] 0, ∀ x,
      ‖z‖ ^ ((k : ℝ) + δ) * jnorm k (g x) z ≤ C := by
  choose c hc using h
  obtain ⟨C, hC⟩ := ((finite_Iic k).image c).bddAbove
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_norm_nhdsNE_zero.eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)),
    (eventually_all_finite (finite_Iic k)).mpr (fun i _ => hc i)]
    with z hz h1 h2 x
  have hp := norm_pos_iff.mpr (show z ≠ 0 from hz)
  rw [← le_div_iff₀' (by positivity), jnorm_le_iff]
  intro j hj
  rw [le_div_iff₀' (by positivity)]
  have v : (j : ℝ) + δ ≤ k + δ := by gcongr
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hp h1.le v) (by positivity)).trans
    ((h2 j hj x).trans (hC ⟨j, hj, rfl⟩))

lemma Root.smul {g f : X → V 4 → E} {δ : ℝ} (h : Root g δ)
    (cd : ∀ x z, z ≠ 0 → ContDiffAt ℝ ∞ (g x) z)
    {a : V 4 → ℝ} (ha : ContDiffAt ℝ ∞ a 0)
    (eq : ∀ᶠ z in 𝓝[≠] 0, ∀ x, f x z = a z • g x z) :
    Root f δ := by
  intro k
  obtain ⟨C, hC⟩ := h.all k
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨K, hK⟩ := exists_gt (jnorm k a 0)
  refine ⟨2 ^ k * K * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr eq,
      eventually_nhdsWithin_of_eventually_nhds
        ((ha.of_le hk).continuousAt_jnorm.eventually (gt_mem_nhds hK)),
      eventually_nhdsWithin_of_eventually_nhds ((ha.of_le hk).eventually (by simp)), hC]
    with z hz he hK ha hC x
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  have e : f x =ᶠ[𝓝 z] a • g x := he.mono fun _ h => h _
  rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
  have hK0 : 0 ≤ K := (jnorm_nonneg ..).trans hK.le
  apply (mul_le_mul_of_nonneg_left ((iteratedFDeriv_le_jnorm le_rfl).trans
    (jnorm_smul ha ((cd x z hz).of_le hk))) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_mul (by gcongr) (hC x)
    (mul_nonneg (by positivity) (jnorm_nonneg ..)) (by positivity)

open Gauge

variable [TopologicalSpace X] {D : Diamond X} {C : Cor.Canvas}
    {b : X → Cartan.Cap} {F : V 4 → V 4} {I : Bool → X → V 4 → V 4}

public theorem Diamond.Record.conformal (h : D.Record C)
    (e : Enclosure D.R D.regular D.g D.cap D.psi b F I) :
    Subpower (fun x => (b x).g) := by
  have c : ContDiffAt ℝ ∞ weight 0 := by
    let i : Pair := fun _ _ => ⟨0, by norm_num⟩
    have : Nonempty X := ⟨D.label i⟩
    obtain ⟨x, hx⟩ := h.dense.nonempty
    have h0 : (0 : V 4) ∈ closedD := by simp [closedD, Real.pi_pos.le, Real.pi_pos]
    rw [← e.scale x]
    exact (e.vacuum x 0 h0 (.inr hx)).self_of_nhds.cd_Ω
  have p : weight 0 ≠ 0 := by norm_num [weight]
  let a (z : V 4) := weight z ^ 2
  have ca : ContDiffAt ℝ ∞ a 0 := c.pow 2
  have eq : ∀ᶠ z in 𝓝[≠] 0, ∀ x, (b x).g z = a z • D.g x z := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr e.chart.near),
      eventually_nhdsWithin_of_eventually_nhds (c.continuousAt.eventually_ne p)] with z hz he hp x
    rw [e.physical x z (.inl hz)]
    change F =ᶠ[𝓝 z] id at he
    unfold a
    rw [Coord.pullback, he.jacmat_eq, jacmat_id, he.eq_of_nhds,
      pull_one, Cartan.Cap.physical, e.scale, id_eq, smul_smul,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hp), one_smul]

  intro k δ hp
  have r : Root D.g δ := fun j => by
    obtain ⟨K, h⟩ := h.subpower j δ hp
    exact ⟨K, h.mono fun _ m x => (m x).1⟩
  have ri : Root (fun x z => (D.g x z)⁻¹) δ := fun j => by
    obtain ⟨K, h⟩ := h.subpower j δ hp
    exact ⟨K, h.mono fun _ m x => (m x).2.1⟩
  have eqi : ∀ᶠ z in 𝓝[≠] 0, ∀ x, ((b x).g z)⁻¹ = (a z)⁻¹ • (D.g x z)⁻¹ :=
    eq.mono fun z m x => by rw [m x, mat_inv_real_smul]
  obtain ⟨M, hM⟩ := r.smul (fun _ _ h' => h.smooth _ _ (.inl h')) ca eq k
  obtain ⟨N, hN⟩ := ri.smul
    (fun x z h' => (h.smooth x z (.inl h')).matrix_inv (h.sliced x z (.inl h')).det_ne)
    (ca.inv (pow_ne_zero _ p)) eqi k

  obtain ⟨K, hK⟩ := h.subpower k δ hp
  obtain ⟨B, hB⟩ := exists_gt |a 0|
  have hB0 := (abs_nonneg _).trans hB.le
  refine ⟨max M (max N (B * K)), ?_⟩
  filter_upwards [eqi, hM, hN, hK, eventually_nhdsWithin_of_eventually_nhds
    (ca.continuousAt.abs.eventually (gt_mem_nhds hB))]
    with z he hm hn hk hb x
  refine ⟨(hm x).trans (le_max_left ..), (hn x).trans
    ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  refine le_trans ?_ ((le_max_right ..).trans (le_max_right ..))
  rw [he x]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_inv, inv_inv, abs_mul]
  rw [mul_left_comm]
  exact mul_le_mul hb.le (hk x).2.2 (by positivity) hB0

end

/-! ## Readout -/

namespace Glue

open ADS TopologicalSpace

variable {X : Type}

lemma unit (q : cyl) : rad (sp (cylMap q)) = 1 := by
  rw [cylMap, sp_tx]
  rw [rad, q.2.2, Real.sqrt_one]

lemma off (q : cyl) : sp (cylMap q) ≠ 0 :=
  fun h => by simpa [h] using unit q

def twice (x : Label) : Pair := fun _ => x

lemma continuous_twice : Continuous twice := continuous_pi fun _ => continuous_id

/-- Finite readings, on one face, restricting the family to a diagonal. -/
def dial (r : Raw X) (a : Car X) (b : Bool) (x : Label) :=
  readout (a.full b (r.label (twice x))).news

section

variable [TopologicalSpace X] {r : Raw X} {a : Car X} {T : ℝ}

lemma continuous_dial (hr : r.Ready T) (hw : a.Radiates r) (b) :
    Continuous (dial r a b) := by
  refine continuous_pi fun d => continuous_iff_continuousAt.mpr fun x => ?_
  exact ((hw.N_tends b _ _ (off d.1)).tendsto.comp
    (((hr.continuous.comp continuous_twice).tendsto x).prodMk tendsto_const_nhds)).matrix_elem _ _

lemma immersed [CompareAPI]
    (hr : r.Ready T) (hs : r.Spec T) (ha : a.Adjust r T) (b) :
    Poly.Immersed (dial r a b) := by
  rintro ι L hL p q v t x d hp hq hv ht e ⟨n, hn⟩
  let s : Ripple ι := ⟨L, t, twice ∘ p, twice ∘ q, twice x⟩
  have hp' := (continuous_twice.tendsto _).comp hp
  have hq' := (continuous_twice.tendsto _).comp hq

  -- Raw record: smooth limiting field variation, detected even at
  -- arbitrarily deep chambers.
  obtain ⟨h, hvar, hprobe⟩ := hs.probe L _ _ _ _ _ _ hp' hq'
    ((continuous_twice.tendsto _).comp hv) ht
    (e.mono fun k hk => ⟨hk.1, fun _ => hk.2⟩)
  have step : SecantStep L t := ⟨e.mono fun k hk => hk.1.ne', ht⟩
  have start : s.Start r T h :=
    ⟨hp', hq', step, fun z hz hT =>
      ⟨step, (hr.tends _ z hT hz).reindex ((hr.continuous.tendsto _).comp hp'),
        hvar z hz hT⟩⟩

  -- Now pass it through radiation.
  have : s.l.NeBot := hL
  obtain ⟨dN, hN, hD⟩ := CompareAPI.detect hr hs ha b s start
  obtain ⟨d, hD⟩ := hD (hprobe b n hn)
  refine ⟨readout dN, fun he => hD (congrFun he d), tendsto_pi_nhds.mpr fun i => ?_⟩
  exact ((hN _ (off i.1)).tendsto_slope).matrix_elem _ _

end

/-- Separate reparameterizations of the two cubes, securing exact
polynomial readout on labeled diamonds. -/
structure Rekey (r : Raw X) (a : Car X) (φ : Pair → Pair) : Prop where
  continuous : Continuous φ
  pair (b : Bool) (i j : Pair) : i b = j b → φ i b = φ j b
  read (b : Bool) (n : ℕ) : ∃ p : MvPolynomial Dial ℝ, ∀ i,
    p.eval (readout (a.full b (r.label (φ i))).news) = (i b n).val

variable {r : Raw X} {a : Car X} {T : ℝ}

lemma rekey [TopologicalSpace X] [CompareAPI] [Poly.API]
    (hr : r.Ready T) (hs : r.Spec T) (ha : a.Adjust r T) (hw : a.Radiates r) :
    ∃ φ, Rekey r a φ := by
  choose g P hc hP using fun b =>
    Poly.API.extract (continuous_dial hr hw b) (immersed hr hs ha b)
  let φ (i : Pair) : Pair := fun b => g b (i b)
  refine ⟨φ, continuous_pi (fun b => (hc b).comp (continuous_apply b)),
    fun b _ _ e => congrArg (g b) e, fun b n => ⟨P b n, fun i => ?_⟩⟩
  have he : readout (a.full b (r.label (φ i))).news = dial r a b (g b (i b)) := by
    funext d
    unfold dial readout
    rw [hw.same b (j := twice (g b (i b))) (i := φ i) rfl _ (off d.1)]
  rw [he]
  exact hP _ _ _

/-! ## Canvas -/

def signal (r : Raw X) (a : Car X) (φ : Pair → Pair) (b : Bool) (x : Label) :=
  a.signal b (r.label (φ (twice x)))

def diamond (r : Raw X) (a : Car X) (t : Thread X) (φ : Pair → Pair) : Diamond X :=
  ⟨r.regular, r.label ∘ φ, t.g, a.data, a.R, a.cap, t.psi⟩

def canvas (r : Raw X) (a : Car X) (t : Thread X) (φ : Pair → Pair) : Cor.Canvas :=
  ⟨tx 0, t.full ∘ r.label ∘ φ, signal r a φ⟩

lemma subpower_reindex {g : X → V 4 → Mat 4 4} (h : Subpower g)
    {Y : Type} (p : Y → X) : Cor.Subpower (fun y => Lor.ofSlice (g (p y))) := by
  intro d j _ δ hδ
  obtain ⟨C, h⟩ := h j δ hδ
  refine ⟨C, h.mono fun z hz y => ?_⟩
  cases d
  · exact (hz (p y)).1
  · exact (hz (p y)).2.1

lemma radiation_eq {N M : V 4 → Mat 3 3} (eq : ∀ z, sp z ≠ 0 → N z = M z) :
    Tangent.radiation N = Tangent.radiation M := by
  funext q
  have eh : N =ᶠ[𝓝 (cylMap q)] M :=
    (continuous_sp.continuousAt.eventually_ne (off q)).mono fun z hz => eq z hz
  unfold Tangent.radiation pd
  rw [eh.fderiv_eq]

variable [TopologicalSpace X] {φ : Pair → Pair} {t : Thread X}

lemma radiation (hw : a.Radiates r) (hφ : Rekey r a φ) (b : Bool) (i : Pair) :
    signal r a φ b (i b) = a.signal b (r.label (φ i)) :=
  radiation_eq (hw.same b (hφ.pair b _ _ rfl))

lemma injective (hw : a.Radiates r) (hφ : Rekey r a φ) (b) :
    Function.Injective (signal r a φ b) := by
  intro x y e
  let N i := (a.full b (r.label (φ (twice i)))).news
  have h : readout (N x) = readout (N y) := by
    funext d
    have : N x (cylMap d.1) = N y (cylMap d.1) :=
      hw.determines b _ _ e _ (unit d.1)
    rw [readout, readout, this]
  funext n
  apply Subtype.ext
  obtain ⟨p, hp⟩ := hφ.read b n
  exact ((hp (twice x)).symm.trans
    (congrArg (fun z => p.eval z) h)).trans (hp (twice y))

lemma vacuum (ht : t.Ready a r) (x) :
    (t.full x).Vacuum ∞ ({0}ᶜ : Set (V 4)) where
  toRegular := Lor.regular_ofSlice
    (fun z hz => ht.sliced x z (.inl hz)) isOpen_compl_singleton
    (fun z hz => (ht.smooth x z (.inl hz)).contDiffWithinAt)
  ricci z hz := by
    rw [Mfd.ricci_flat]
    exact ht.ricci x z (.inl hz)
  connected := isConnected_compl_singleton_of_one_lt_rank (E := V 4) (by simp [V]) _

lemma admissible (ha : a.Ready r) (ht : t.Ready a r) (hw : a.Radiates r) (x)
    (hx : x ∈ r.regular) :
    (a.seed x).Admissible :=
  ⟨⟨ht.vac x hx, ha.radius, ha.static x⟩, hw.quiet x hx⟩

lemma valid (ha : a.Ready r) (ht : t.Ready a r) (hw : a.Radiates r) (x)
    (hx : x ∈ r.regular) :
    ((diamond r a t φ).resolution x).Valid (tx 0) where
  dev := ht.dev x hx
  temporal z := (ht.sliced x z (.inr hx)).temporal
  eligible := ⟨_, admissible ha ht hw x hx, rfl⟩
  data := funext fun y => ht.data x y (.inr hx)
  waves b K hK := by
    obtain ⟨w, h1, h2, h3, h4⟩ := hw.cover x hx b K hK
    have hp : w.pol = Cor.pol b := by cases b <;> exact h2
    exact ⟨w, h1, hp, h3, fun _ _ => Eventually.of_forall (congrFun h4)⟩

lemma resolves (ha : a.Ready r) (ht : t.Ready a r) (hw : a.Radiates r)
    (hp : Subpower t.g) (hφ : Rekey r a φ)
    (i) {u : ℕ → X} (hu : ∀ n, u n ∈ r.regular) (h : Tendsto u atTop (𝓝 (r.label (φ i)))) :
    (canvas r a t φ).Resolves i ((diamond r a t φ).resolution ∘ u) where
  valid n := valid ha ht hw _ (hu n)
  metric z hz := (ht.tends _ z hz).reindex h
  subpower := subpower_reindex hp u
  signal b q := by
    rw [show (canvas r a t φ).pair i b = _ from radiation hw hφ b i]
    exact (hw.tends b _ q).reindex h

lemma record [MetrizableSpace X] [ReciprocalAPI]
    (hr : r.Ready T) (hs : r.Spec T) (ha : a.Ready r) (ht : t.Ready a r)
    (he : Gauge.Enclosed a.R r.regular t.g a.cap t.psi)
    (hw : a.Radiates r) (hφ : Rekey r a φ) :
    (diamond r a t φ).Record (canvas r a t φ) := by
  have eq : ∀ᶠ z in 𝓝[≠] 0, ∀ x, t.g x z = r.g x (a.m • z) :=
    ((eventually_nhdsWithin_of_eventually_nhds ht.near).and self_mem_nhdsWithin).mono
      fun _ hz x => hz.1 x (.inl hz.2)
  have hp := subpower hr.pos hs ha.mass eq
  exact
    { dense := hr.dense
      continuous := hr.continuous.comp hφ.continuous
      marking := rfl
      metrics := fun _ => rfl
      singular := fun i => singular (hs.singular (φ i)) ha.mass (eq.mono fun _ hz => hz _)
      sliced := ht.sliced
      smooth := ht.smooth
      ricci := ht.ricci
      tends := ht.tends
      subpower := hp
      data := ht.data
      static := ha.static
      sound := ha.sound
      sweep := ha.sweep
      shows := ht.shows
      smooth_psi := ht.psiThrough
      closed := he
      marked := fun b x => (hw.calibrated b x).toMarked
      finite := hw.N_tends
      reciprocal := ReciprocalAPI.compactifies ha
      pair := fun b i j h => hw.same b (hφ.pair b i j h)
      radiation := radiation hw hφ
      polynomial := hφ.read
      arrives := ht.arrives
      quiet := ha.regular
      admissible := admissible ha ht hw
      valid := valid ha ht hw
      resolves := by
        intro i
        obtain ⟨u, g, h⟩ := mem_closure_iff_seq_limit.mp (hr.dense (r.label (φ i)))
        exact ⟨u, g, h, resolves ha ht hw hp hφ i g h⟩ }

lemma input (hr : r.Ready T) (ht : t.Ready a r) (hw : a.Radiates r)
    (hφ : Rekey r a φ) (h : (diamond r a t φ).Record (canvas r a t φ)) :
    (canvas r a t φ).Input where
  vacuum i := vacuum ht (r.label (φ i))
  temporal i z hz := (ht.sliced (r.label (φ i)) z (.inl hz)).temporal
  metric i z hz := (ht.tends _ z hz).reindex ((hr.continuous.comp hφ.continuous).tendsto i)
  subpower := subpower_reindex h.subpower (r.label ∘ φ)
  signal b i q := (hw.tends b _ q).reindex
    (((hr.continuous.comp hφ.continuous).comp continuous_twice).tendsto i)
  injective := injective hw hφ
  resolves i := let ⟨_, _, _, g⟩ := h.resolves i; ⟨_, g⟩

end Glue

/-! ## Diamond theorem -/

public theorem rectangle [Charge] [DeckAPI] [CabinetAPI] [WaveAPI] [ReciprocalAPI]
    [CompareAPI] [Poly.API] : RectangleAPI := by
  obtain ⟨g, hg, fuel⟩ := Charge.exists_fuel
  obtain ⟨T, s, t, ε, h₁, h₂, h₃, h₄, build⟩ := DeckAPI.build hg
  obtain ⟨X, τ, hc, hm, r, hr, hn, hs⟩ := fuel _ _ _ _ h₁ h₂ h₃ h₄
  obtain ⟨u, hu⟩ := build r hr hn
  obtain ⟨a, v, ha, hv, he⟩ := CabinetAPI.build hr hu
  have hw := WaveAPI.radiates ha.prepared.ready
  obtain ⟨φ, hφ⟩ := Glue.rekey hr hs ha hw
  have record := Glue.record hr hs ha.prepared.ready hv he hw hφ
  exact ⟨_, ⟨_, τ, hc, hm, _, record⟩, Glue.input hr hv hw hφ record⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.rectangle

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
