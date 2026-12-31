module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Joint -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDualDefs

/-!
# Symbol bounds on regularized homogeneous symbols

Spot tests for principal convergence: given the limiting homogeneous symbol on
the cosphere, we look at each fiber-infinite phase-space point, rescaling by powers
of the bracket to take limits.

TCos symbols, cut off smoothly at low frequencies, give rough symbols with
sharp rates (one order per frequency derivative); scale down locally at each
frequency to a fixed compact annulus (or ball where already bounded). This applies
also with joint time derivatives. We can then regularize using the PDO bridge.

If a regularization represents raw symbol zero near fiber infinity, it gains the
corresponding number of orders even globally (TailRep.vanish).

Finally we check that a model tail generator satisfies the hypotheses for
transport on a sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open PDO Ray
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {d : ℕ}

open Torus Filter Topology

/-! ## Spots -/

-- begin internal

private theorem safe_conv {g : Gauge} {E : Type} [TopologicalSpace E] [LocallyCompactSpace E]
    {S : Set E} {x : ℋ E} {p : E} (h : Conv x p) (hS : S ∈ 𝓝 p) : g.Safe S x := by
  obtain ⟨_, hp, hs, hc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hS
  exact (Gauge.Safe.of_compact hc (h.eventually hp)).mono hs

private theorem conv_low {z : ℋ (Phase d)} {R : ℝ} (h : Ev (freq z ≤ R)) :
    ∃ ξ, Conv z.2 ξ :=
  ⟨_, cv_finite (h.mono fun hz => (norm_le_len _).trans hz)⟩

-- end internal

/-- A phase-space sequence tending to fiber infinity, with chosen standard
representative of its limit on the cosphere bundle. -/
structure Spot (d : ℕ) where
  z : ℋ (Phase d)
  high : Tendsto (fun i => freq (@z i)) curU atTop
  q : Phase d
  shift : ℋ (Z d)
  base : Conv (z.1 + step shift) q.1
  fiber : Conv ((br z.2)⁻¹ • z.2) q.2

namespace Spot

variable (p : Spot d)

def r [Cur] : ℝ := br p.z.2

def view [Cur] : Phase d := (p.z.1 + step p.shift, p.r⁻¹ • p.z.2)

theorem conv : Conv p.view p.q :=
  p.base.prodMk_nhds p.fiber

theorem gt (t : ℝ) : Ev (t < freq p.z) :=
  p.high.eventually (eventually_gt_atTop _)

theorem off : Ev (p.z.2 ≠ 0) := /-impl-/
  (p.gt 0).mono (fun h => freq_pos.mp h)

theorem pos [Cur] : 0 < p.r := /-impl-/
  br_pos _

theorem big : Tendsto (fun i => @r d p i) curU atTop := /-impl-/
  tendsto_atTop_mono (fun i => len_le_br (@z _ p i).2) p.high

theorem freq_conv : Conv (freq p.z / p.r) 1 := /-impl-/ by
  have h : Conv (1 - p.r⁻¹) 1 := by simpa using p.big.inv_tendsto_atTop.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun i => ?_) (fun i => ?_)
  · change 1 - p.r⁻¹ ≤ freq p.z / p.r
    rw [le_div_iff₀ p.pos, sub_mul, one_mul, inv_mul_cancel₀ p.pos.ne', sub_le_iff_le_add']
    exact br_le _
  · exact (div_le_one p.pos).mpr (len_le_br _)

theorem freq_q : freq p.q = 1 := /-impl-/ by
  refine tendsto_nhds_unique (continuous_len.continuousAt.tendsto.comp p.fiber) ?_
  apply p.freq_conv.congr
  intro i
  change len p.z.2 / p.r = len (p.r⁻¹ • p.z.2)
  rw [len_smul, abs_of_pos (inv_pos.mpr p.pos), div_eq_inv_mul]

theorem ne : p.q.2 ≠ 0 := /-impl-/
  freq_pos.mp (p.freq_q.symm ▸ one_pos)

theorem shift_base (x : ℋ (X d)) :
    ∃ k : ℋ (Z d), ∃ q : X d, Conv (x + step k) q := /-impl-/ by
  let k : ℋ (Z d) := (existsUnique_cube x).exists.choose
  refine ⟨k, _, cv_finite (C := Real.pi) ?_⟩
  exact Ev.all (norm_le_of_mem_cube (existsUnique_cube x).exists.choose_spec)

theorem exists_spot (z : ℋ (Phase d)) (h : Tendsto (fun i => freq (@z i)) curU atTop) :
    ∃ p : Spot d, @Spot.z _ p = @z := /-impl-/ by
  obtain ⟨k, x, hx⟩ := shift_base z.1
  refine ⟨⟨z, h, (x, _), k, hx, cv_finite (C := 1) ?_⟩, rfl⟩
  evt []
  have hb := br_pos z.2
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_le_iff₀ hb, mul_one]
  exact norm_le_br _

theorem finite_or_spot (z : ℋ (Phase d)) :
    (∃ ξ, Conv z.2 ξ) ∨ ∃ p : Spot d, @Spot.z _ p = @z := /-impl-/ by
  apply or_iff_not_imp_left.mpr
  intro h
  apply exists_spot
  apply tendsto_atTop.2
  intro b
  have hh : ¬ Ev (freq z ≤ b) := mt conv_low h
  exact (Ev.not_iff.mpr hh).mono fun hz => le_of_not_ge hz

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : ℋ E} {x₀ y₀ : E} {m n : ℝ}

/-- A rescaled limit at a spot. -/
def Shows (m : ℝ) (x : ℋ E) (x₀ : E) : Prop :=
  Conv (p.r ^ (-m) • x) x₀

variable {p}

namespace Shows

theorem congr (hx : p.Shows m x x₀) (h : Ev (x = y)) : p.Shows m y x₀ := /-impl-/ by
  apply Tendsto.congr' _ hx
  filter_upwards [h] with i hi using congrArg (_ • ·) hi

theorem zero : p.Shows m 0 (0 : E) := /-impl-/ by
  unfold Shows
  simp only [smul_zero]
  exact tendsto_const_nhds

theorem add (hx : p.Shows m x x₀) (hy : p.Shows m y y₀) :
    p.Shows m (x+y) (x₀+y₀) := /-impl-/ by
  unfold Shows
  simp only [smul_add]
  exact Tendsto.add hx hy

theorem sub (hx : p.Shows m x x₀) (hy : p.Shows m y y₀) :
    p.Shows m (x-y) (x₀-y₀) := /-impl-/ by
  unfold Shows
  simp only [smul_sub]
  exact Tendsto.sub hx hy

theorem of_sub (hx : p.Shows m x x₀) (hy : p.Shows m (y-x) 0) :
    p.Shows m y x₀ := /-impl-/ by
  simpa only [zero_add, sub_add_cancel] using hy.add hx

theorem clm (hx : p.Shows m x x₀) (L : E →L[ℝ] F) :
    p.Shows m (L x) (L x₀) := /-impl-/ by
  unfold Shows
  simp only [← map_smul]
  exact L.continuous.continuousAt.tendsto.comp hx

theorem at_zero : p.Shows 0 x x₀ ↔ Conv x x₀ := /-impl-/ by
  simp [Shows]

theorem bilin {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : ℋ F} {w₀ : F} (hx : p.Shows m x x₀) (hw : p.Shows n w w₀)
    (L : E →L[ℝ] F →L[ℝ] G) : p.Shows (m+n) (L x w) (L x₀ w₀) := /-impl-/ by
  have h := L.isBoundedBilinearMap.continuous.continuousAt.tendsto.comp
    (Tendsto.prodMk_nhds hx hw)
  apply h.congr
  intro i
  dsimp only [Function.comp_apply]
  rw [map_smul L, smul_apply, map_smul, smul_smul,
    ← Real.rpow_add p.pos, neg_add]

theorem smul {w : ℋ ℝ} {w₀ : ℝ} (hw : p.Shows n w w₀) (hx : p.Shows m x x₀) :
    p.Shows (n+m) (w • x) (w₀ • x₀) := /-impl-/
  hw.bilin hx (ContinuousLinearMap.lsmul ℝ ℝ)

end Shows

section
variable {κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : ℋ (Matrix ι κ ℂ)} {a₀ : Matrix ι κ ℂ}

theorem Shows.mm (ha : p.Shows m a a₀)
    {b : ℋ (Matrix κ ν ℂ)} {b₀ : Matrix κ ν ℂ} (hb : p.Shows n b b₀) :
    p.Shows (m+n) (a*b) (a₀*b₀) := /-impl-/
  ha.bilin hb RuleAux.mulM

theorem Shows.ct (ha : p.Shows m a a₀) : p.Shows m a.conjTranspose a₀.conjTranspose := /-impl-/ by
  have h := continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp ha
  simpa only [Function.comp_def, id_eq, Matrix.conjTranspose_smul, star_trivial] using! h

end

variable (p)

theorem shows_weight (m : ℝ) : p.Shows m (p.r ^ m) 1 := /-impl-/ by
  apply tendsto_const_nhds.congr
  intro i
  change 1 = p.r ^ (-m) * p.r ^ m
  rw [← Real.rpow_add p.pos, neg_add_cancel, Real.rpow_zero]

theorem shows_fiber : p.Shows 1 p.z.2 p.q.2 := /-impl-/ by
  unfold Shows
  apply Tendsto.congr _ p.fiber
  intro i
  rw [Real.rpow_neg p.pos.le, Real.rpow_one]
  rfl

-- begin internal

private theorem normalized_bd {C : ℝ}
    (hc : Ev (‖x‖ ≤ C * |p.r ^ m|)) (n : ℝ) :
    Ev (‖p.r ^ (-n) • x‖ ≤ C * p.r ^ (m-n)) := by
  evt [hc]
  have h₀ := p.pos
  rw [abs_of_pos (Real.rpow_pos_of_pos h₀ _)] at hc
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h₀.le _), sub_eq_add_neg,
     Real.rpow_add h₀, ← mul_assoc, mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg h₀.le _)

-- end internal

theorem shows_lower (h : ordinary.Dom x (p.r ^ m)) (hlt : m < n) :
    p.Shows n x 0 := /-impl-/ by
  obtain ⟨C, hc⟩ := h
  refine squeeze_zero_norm' (p.normalized_bd hc n) ?_
  simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp p.big).const_mul C

theorem shows_exists [ProperSpace E] (h : ordinary.Dom x (p.r ^ m)) :
    ∃ u, p.Shows m x u := /-impl-/ by
  obtain ⟨C, hc⟩ := h
  refine ⟨_, cv_finite (C := C) ?_⟩
  simpa using p.normalized_bd hc m

-- begin internal

private theorem shows_zero_iff :
    p.Shows m x 0 ↔ Conv (‖x‖ / freq p.z ^ m) 0 := by
  have h : Conv ((freq p.z / p.r) ^ m) 1 := by
    simpa using p.freq_conv.rpow_const (p := m) (.inl one_ne_zero)
  unfold Shows Conv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Iff.trans ?_ (tendsto_mul_iff_of_ne_zero h one_ne_zero)
  rw [zero_mul]
  apply tendsto_congr'
  filter_upwards [p.gt 0] with i hf
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg p.pos.le _),
    Real.div_rpow hf.le p.pos.le, ← mul_div_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hf _).ne',
    Real.rpow_neg p.pos.le, ← div_eq_inv_mul]

-- end internal

end Spot

/-! ## Asymptotic tests -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℝ} {k : ℕ∞} {I : Set ℝ} {a : ℋ (Symb d E)} {A : Symb d E}

theorem asym_iff :
    Asym m a A ↔ ∀ p : Spot d, p.Shows m (a p.z - A p.z) 0 := /-impl-/ by
  constructor
  · exact fun h p => p.shows_zero_iff.mpr (h p.z p.high)
  · intro h z hz
    obtain ⟨p, rfl⟩ := Spot.exists_spot @z hz
    exact p.shows_zero_iff.mp (h p)

theorem Asym.shows_iff (h : Asym m a A) (p : Spot d) (u : E) :
    p.Shows m (a p.z) u ↔ p.Shows m (A p.z) u := /-impl-/ by
  have g := asym_iff.mp h p
  exact ⟨fun v => by simpa using v.sub g, fun v => v.of_sub g⟩

theorem Hom.view_eq (h : Hom m A) (z : Phase d) (hz : z.2 ≠ 0)
    {r : ℝ} (hr : 0 < r) (l : Z d) :
    A (z.1 + step l, r⁻¹ • z.2) = r ^ (-m) • A z := /-impl-/ by
  change A (Ray.dil r⁻¹ (z.1 + step l, z.2)) = _
  rw [h.dil _ (inv_pos.mpr hr) (z.1 + step l, z.2) hz, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  exact congrArg (_ • ·) (h.per _ hz _ _)

theorem TCos.shows {b : ℝ → Symb d E} (h : TCos I k m b)
    {s : ℋ ℝ} {t : ℝ} (hs : Conv s t) (hi : Ev (s ∈ I)) (ht : t ∈ I) (p : Spot d) :
    p.Shows m (b s p.z) (b t p.q) := /-impl-/ by
  apply ((h.cat t ht p.q p.ne).continuousAt.tendsto.comp (hs.prodMk_nhds p.conv)).congr'
  filter_upwards [hi, p.off] with i hi hz
  change b s p.view = _
  exact (h.hom s hi).view_eq p.z hz p.pos p.shift

theorem Cos.shows (h : Cos k m A) (p : Spot d) :
    p.Shows m (A p.z) (A p.q) := /-impl-/
  (h.fixed Set.univ).shows (s := 0) tendsto_const_nhds (Ev.all (Set.mem_univ _)) (Set.mem_univ _) p

theorem Cos.asym_iff (h : Cos k m A) :
    Asym m a A ↔ ∀ p : Spot d, p.Shows m (a p.z) (A p.q) := /-impl-/ by
  refine ⟨fun g p => (g.shows_iff p _).mpr (h.shows p),
    fun g => HF.asym_iff.mpr fun p => ?_⟩
  simpa using (g p).sub (h.shows p)

theorem Spot.shows_symbol (p : Spot d) (ha : plan.S m 1 a k) {n : ℝ} (hlt : m < n) :
    p.Shows n (a p.z) 0 := /-impl-/ by
  refine p.shows_lower ?_ hlt
  simpa only [one_mul] using! ha.val p.z

theorem Spot.shows_rep (p : Spot d) {b : ℋ (Symb d E)} {r : ℕ}
    (ha : bridge.Rep r m 1 a b) (hr : 0 < r) : p.Shows m (b p.z - a p.z) 0 := /-impl-/ by
  refine p.shows_lower (m := m - 0.1 * (r:ℝ)) ?_ (sub_lt_self _ (by positivity))
  simpa only [one_mul] using! ha.val p.z

end

/-! ## Symbol estimates for cutoffs of homogeneous symbols -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}

theorem s_space (P : Plan d) (hp : Per f) (hc : COn ⊤ f Set.univ) :
    P.S 0 1 (fun z => f z.1) := /-impl-/ by
  refine ⟨Ev.all (fun _ => hp), fun z => ?_⟩
  have hd : P.g.Drift ⊤ (fun w : Phase d => w.1) z (P.cap z.2) 1 := by
    refine Gauge.Drift.of_linear (ContinuousLinearMap.fst ℝ (X d) (X d)) ?_
    rintro (i|i)
    · simp only [axis_inl, ContinuousLinearMap.coe_fst', one_mul]
      apply (Gauge.Dom.const _).mono
      evt [P.one_le_L z.2] with hz
      rw [abs_one]
      exact (Real.one_le_rpow hz (P.delta_nn i)).trans (le_abs_self _)
    · simp only [axis_inr, ContinuousLinearMap.coe_fst']
      exact Gauge.Dom.zero
  obtain ⟨k, _, h⟩ := Spot.shift_base z.1
  simp only [Real.rpow_zero, one_mul]
  apply ((hd.add (Gauge.Drift.const (step k))).smooth hc (safe_conv h univ_mem)).congr
  exact Ev.all (Eventually.of_forall fun _ => (hp _ k).symm)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℝ} {h a : ℝ → Symb d E}

theorem cosCut_of_high (b : Symb d E) {z : Phase d} (hz : 2 ≤ freq z) : cosCut b z = b z := /-impl-/ by
  rw [cosCut, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- The cut-off at low frequencies does not change principal asymptotics. -/
theorem TCos.cut_asym {k : ℕ∞} {I : Set ℝ} (ha : TCos I k m a) (hI : IsOpen I)
    {s : ℋ ℝ} {t : ℝ} (hs : Conv s t) (ht : t ∈ I) :
    Asym m (cosCut (a s)) (a t) := /-impl-/ by
  have hc := ha.slice ht
  apply hc.asym_iff.mpr
  intro p
  apply (ha.shows hs (hs.eventually (hI.mem_nhds ht)) ht p).congr
  evt [p.gt 2] with high
  rw [cosCut_of_high _ high.le]

-- begin internal

section

open Gauge
variable {k : ℕ∞} {I : Set ℝ}

private theorem safe_low {x : ℋ (X d)} {ξ : X d} (h : Conv x ξ) (r : ℝ) :
    ordinary.Safe (Set.Ioi 0) (br x ^ r) :=
  safe_conv ((continuous_br.continuousAt.tendsto.comp h).rpow_const (.inl (br_pos _).ne'))
    (Ioi_mem_nhds (Real.rpow_pos_of_pos (br_pos _) _))

private abbrev Point (d : ℕ) := ℝ × Phase d

private def costs [Cur] (z : Phase d) :=
  Sum.elim (fun _ : Unit => (1:ℝ)) (bridge.raw.cap z.2)

private def chart (c : ℝ) (j : Z d) (b : ℝ) (y : Point d) : Point d :=
  (y.1+c, y.2.1 + step j, b • y.2.2)

private theorem dr_chart (t c : ℋ ℝ) (j : ℋ (Z d)) (z : ℋ (Phase d))
    {b : ℋ ℝ} (hb : ordinary.Dom b (br z.2 ^ (-1:ℝ))) :
    ordinary.Drift k (chart c j b) (t, z) (costs z) 1 := by
  have hz : ordinary.Drift k (fun ξ => b • ξ) z.2 (fun _ => br z.2 ^ (-1:ℝ)) 1 :=
    Drift.of_linear (b • ContinuousLinearMap.id ℝ (X d)) fun i => by
      simpa only [one_mul, mul_one] using! hb.smul (Dom.const (axis (X d) i))
  refine Drift.prodMk ((Drift.id.add (Drift.const c)).liftLeft (m := ⊤)) ?_
  refine Drift.liftRight (g := fun w : Phase d => (w.1 + step j, b • w.2)) (n := ⊤) ?_
  refine (Drift.prodMk ((Drift.id.add (Drift.const (step j))).liftLeft (m := ⊤)) hz.liftRight).cost ?_
  rintro (i|i)
  · change ordinary.Dom 1 (br z.2 ^ (0:ℝ))
    simp only [Real.rpow_zero]
    exact Dom.refl
  · exact Dom.refl

private theorem per_cut {b : Symb d E} (h : Hom m b) (ξ : X d) :
    Per (fun x => cosCut b (x, ξ)) := by
  intro x j
  unfold cosCut freq
  dsimp only
  by_cases he : ξ = 0
  · simp [he, Real.smoothTransition.zero_of_nonpos]
  · exact congrArg (_ • ·) (h.per ξ he x j)

private theorem high_near {z : Phase d} {r : ℝ} (h : r < freq z) :
    ∀ᶠ w in 𝓝 z, r < freq w :=
  (continuous_len.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h)

private theorem smooth_cut (ha : TCos I k m a) :
    COn k (fun y : Point d => cosCut (a y.1) y.2) (I ×ˢ Set.univ) := by
  intro y hy
  by_cases hz : y.2.2 = 0
  · have h : ContinuousAt (fun x : Point d => freq x.2) y :=
      (continuous_len.comp (continuous_snd.comp continuous_snd)).continuousAt
    refine contDiffAt_const (c := (0:E)) |>.congr_of_eventuallyEq ?_
    filter_upwards [h.eventually (gt_mem_nhds (by simp [freq, hz] : freq y.2 < 1))] with x hx
    rw [cosCut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le), zero_smul]
  unfold cosCut
  refine ContDiffAt.smul ?_ (ha.cat y.1 hy.1 y.2 hz)
  have hf : CAt k freq y.2 := (freq_reg hz).lower le_top
  exact Real.smoothTransition.contDiff.contDiffAt.comp _
    ((hf.comp _ contDiffAt_snd).sub contDiffAt_const)

/-- Estimate in compact charts; c time period bringing t to a safe region. -/
private theorem sym_cut (ha : TCos I k m a) (hi : IsOpen I)
    {b : ℝ → Symb d E} (hb : COn k (Function.uncurry b) (I ×ˢ Set.univ))
    (per : ∀ t ∈ I, ∀ ξ, Per (fun x => b t (x, ξ)))
    {R : ℝ} (high : ∀ t ∈ I, ∀ z, R < freq z → b t z = a t z)
    (t c : ℋ ℝ) (ht : Ev (t+c ∈ I)) (hp : Ev (Function.Periodic b c))
    (hs : ordinary.Safe I (t+c)) (z : ℋ (Phase d)) :
    ordinary.Sym k (fun y : Point d => b y.1 y.2) (t, z) (costs z) (br z.2 ^ m) := by
  have mem [Cur] (h : t+c ∈ I) (w : Phase d) :
      ∀ᶠ y : Point d in 𝓝 (t, w), y.1+c ∈ I :=
    (continuous_fst.add continuous_const).continuousAt.eventually (hi.mem_nhds h)

  rcases Spot.finite_or_spot @z with ⟨_, h⟩ | ⟨p, rfl⟩
  · -- Finite frequency: translate into compact.
    obtain ⟨j, _, hx⟩ := Spot.shift_base z.1
    have e := (dr_chart t c j z (safe_low h (-1)).dom_one_left).smooth hb
      (hs.prod (by simp only [one_smul]; exact safe_conv (hx.prodMk_nhds h) univ_mem))
    apply (e.mono (safe_low h m).dom_one_left).congr
    evt [ht, hp]
    filter_upwards [mem ht z] with y hy
    simp only [chart, one_smul, Function.uncurry_apply_pair]
    rw [← hp]
    exact (per _ hy _ _ _).symm
  · -- Infinite frequency: high-frequency agreement; rescale, estimate near spot.
    have ca : COn k (fun y : Point d => a y.1 y.2) (I ×ˢ {z | z.2 ≠ 0}) :=
      fun _ hy => ha.cat _ hy.1 _ hy.2
    have hb : ordinary.Dom p.r⁻¹ (br p.z.2 ^ (-1:ℝ)) := by
      simp only [Real.rpow_neg (br_pos _).le, Real.rpow_one]
      exact Dom.refl
    have e := (dr_chart t c p.shift p.z hb).smooth ca
      (hs.prod (safe_conv p.conv (continuous_snd.continuousAt.eventually (eventually_ne_nhds p.ne))))
    have g := (Sym.const (Dom.refl (a := p.r ^ m))).smul e
    simp only [mul_one] at g
    apply g.congr
    evt [ht, hp, p.gt (max R 0)] with ht hp hf
    filter_upwards [mem ht p.z, continuous_snd.continuousAt.eventually (high_near hf)] with y hy he
    have hn := freq_pos.mp (lt_of_le_of_lt (le_max_right _ _) he)
    simp only [chart]
    rw [← hp y.1, high _ hy _ ((le_max_left _ _).trans_lt he),
      (ha.hom _ hy).view_eq _ hn p.pos, smul_smul,
      ← Real.rpow_add p.pos, add_neg_cancel, Real.rpow_zero, one_smul]

private theorem ts_of_recurrence {n : ℕ∞} (ha : TCos I (n+k) m a) (hi : IsOpen I)
    {b : ℝ → Symb d E} (hb : COn (n+k) (Function.uncurry b) (I ×ˢ Set.univ))
    (per : ∀ t ∈ I, ∀ ξ, Per (fun x => b t (x, ξ)))
    {R : ℝ} (high : ∀ t ∈ I, ∀ z, R < freq z → b t z = a t z)
    {K J : Set ℝ} (hc : IsCompact K) (hK : K ⊆ I) (hJ : IsOpen J) (hs : J ⊆ I)
    (hr : ∀ t ∈ J, ∃ c, Function.Periodic b c ∧ t+c ∈ K) :
    bridge.raw.TS (clock J (Ev.all hJ)) n m 1 b k := by
  apply Plan.TS.of_sym
  · exact Ev.all (fun t ht => per _ (hs ht))
  intro t ht z
  obtain ⟨c, e⟩ := Ev.exists_iff.mp (ht.mono fun h => hr _ h)
  obtain ⟨hp, hk⟩ := Ev.and_iff.mp e
  have h := sym_cut ha hi hb per high t c (hk.mono fun h => hK h) hp
    ((Safe.of_compact hc hk).mono hK) z
  simpa only [clock, Real.rpow_zero, one_mul] using! h

end

-- end internal

theorem pd_cosCut_high (b : Symb d E) (i : Letter d) {z : Phase d} (hz : 2 < freq z) :
    pd i (cosCut b) z = pd i b z := /-impl-/
  pd_congr i ((high_near hz).mono fun _ h => cosCut_of_high _ h.le)

theorem TCos.cut {n k : ℕ∞} {I J : Set ℝ} (ha : TCos I (n+k) m a)
    (hI : IsOpen I) (hJ : IsOpen J) (hc : IsCompact (closure J)) (hi : closure J ⊆ I) :
    bridge.raw.TS (clock J (Ev.all hJ)) n m 1 (fun t => cosCut (a t)) k := /-impl-/ by
  refine ts_of_recurrence ha hI (b := fun t => cosCut (a t)) (smooth_cut ha)
    (fun _ ht => per_cut (ha.hom _ ht))
    (fun _ _ _ hz => cosCut_of_high _ hz.le) hc hi hJ (subset_closure.trans hi)
    fun t ht => ⟨0, fun _ => by simp, ?_⟩
  simpa using (subset_closure ht)

/-- Time-periodic case, allowing any regular low-frequency extension. -/
theorem TCos.ts_periodic {n k : ℕ∞} (ha : TCos Set.univ (n+k) m a)
    {b : ℝ → Symb d E} (hs : COn (n+k) (Function.uncurry b) (Set.univ ×ˢ Set.univ))
    (hp : ∀ t ξ, Per (fun x => b t (x, ξ)))
    {R : ℝ} (he : ∀ t z, R < freq z → b t z = a t z)
    {L : ℝ} (hL : 0 < L) (ht : Function.Periodic b L) :
    bridge.raw.TS fullClock n m 1 b k := /-impl-/ by
  refine ts_of_recurrence ha isOpen_univ hs (fun t _ => hp t) (fun t _ => he t)
    (isCompact_Icc (a := 0) (b := 0+L))
    (Set.subset_univ _) isOpen_univ (Set.subset_univ _) ?_
  intro t _
  obtain ⟨n, hn⟩ := existsUnique_add_zsmul_mem_Ico hL t (0:ℝ)
  exact ⟨n • L, ht.zsmul n, Set.Ico_subset_Icc_self hn.1⟩

theorem TCos.cut_periodic {n k : ℕ∞} (ha : TCos Set.univ (n+k) m a)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic a T) :
    bridge.raw.TS fullClock n m 1 (fun t => cosCut (a t)) k := /-impl-/ by
  exact ha.ts_periodic (smooth_cut ha) (fun _ => per_cut (ha.hom _ trivial))
    (fun _ _ hz => cosCut_of_high _ hz.le) hT (hp.comp cosCut)

/-! ## Tail representatives -/

theorem dom_low {R : ℝ} {z : ℋ (Phase d)} (h : Ev (freq z ≤ R)) (m n : ℝ) :
    ordinary.Dom (br z.2 ^ m) (br z.2 ^ n) := /-impl-/ by
  obtain ⟨_, hz⟩ := conv_low h
  exact (safe_low hz m).dom.trans (safe_low hz n).dom_one_left

variable {k : ℕ}

theorem TailRep.strong (ha : TailRep k m h a) : TailStrong k m a := /-impl-/ by
  obtain ⟨_, g, _⟩ := ha
  exact g.strong

theorem rep_zero_of_high {R : ℝ} {b c : ℋ (Symb d E)} (h : bridge.Rep k m 1 b c)
    (hh : Ev (∀ z, R < freq z → b z = 0)) : bridge.Rep k m 1 0 c := /-impl-/ by
  exact ⟨Plan.S.zero, h.lift, by
    intro w hw z
    by_cases hz : Ev (R < freq z)
    · apply (h.close w hw z).congr
      evt [hz, hh]
      have he : b =ᶠ[𝓝 z] 0 := (high_near hz).mono hh
      rw [pds_congr w he]
    · have hl : Ev (freq z ≤ R) := by simpa using Ev.not_iff.mpr hz
      have g := (h.lift w hw).val z
      simp only [one_mul] at g ⊢
      apply Gauge.Dom.congr
      · exact Gauge.Dom.trans g (dom_low hl _ _)
      · evt []
        have e : pds w (0 : Symb d E) z = 0 := pds_zero w
        rw [e, sub_zero]⟩

theorem TailRep.vanish (ha : TailRep k m 0 a) (j : ℕ) (hj : j ≤ k) :
    TailStrong j (m - 0.1 * ((k:ℝ) - j)) a := /-impl-/ by
  obtain ⟨b, g, R, hh⟩ := ha
  have r : bridge.TRep fullClock 0 k m 1 0 a :=
    Bridge.TRep.base Plan.TS.zero g.smooth fun t ht =>
      rep_zero_of_high (g.eval t ht) (R := R) (Ev.all (hh t))
  simpa only [Nat.cast_sub hj] using! r.strong_zero (k-j) j (by omega)

theorem TailRep.pd (ha : TailRep (k+1) m h a) (i : Letter d) :
    TailRep k (m + bridge.sharp.cost i) (fun t => pd i (h t)) (fun t => pd i (a t)) := /-impl-/ by
  obtain ⟨b, g, R, hh⟩ := ha
  refine ⟨_, g.pd i, R, fun t z hz => ?_⟩
  exact pd_congr i ((high_near hz).mono (hh t))

theorem TailRep.dx (ha : TailRep (k+1) m h a) (i : Fin d) :
    TailRep k m (fun t => dx i (h t)) (fun t => dx i (a t)) := /-impl-/ by
  have g := ha.pd (.inl i)
  rwa [show bridge.sharp.cost (.inl i) = 0 from rfl, add_zero] at g

theorem TailRep.dv (ha : TailRep (k+1) m h a) (i : Fin d) :
    TailRep k (m-1) (fun t => dv i (h t)) (fun t => dv i (a t)) := /-impl-/
  ha.pd (.inr i)

theorem TailRep.asym {l : ℕ∞} (ha : TailRep k m h a) (hk : 0 < k)
    (hc : TCos Set.univ l m h) {s : ℋ ℝ} {t : ℝ} (hs : Conv s t) :
    Asym m (a s) (h t) := /-impl-/ by
  obtain ⟨b, g, R, hh⟩ := ha
  refine (hc.slice trivial).asym_iff.mpr fun p => ?_
  apply Spot.Shows.of_sub _ (p.shows_rep (g.eval s (Ev.all trivial)) hk)
  apply (hc.shows hs (Ev.all trivial) trivial p).congr
  exact (p.gt R).mono fun hz => (hh _ _ hz).symm

end

theorem Generator.sign [Fintype ι] [DecidableEq ι]
    {F : Flow d ι} {Q : ℝ → Symb d (EndMat ι)}
    (hg : Generator F Q) (hr : F.Reg 24 Set.univ)
    {s : ℋ ℝ} {t : ℝ} (hs : Conv s t) :
    ∃ p : ℋ (Symb d ℝ), Sign F t p (Q s) := /-impl-/ by
  obtain ⟨p, b, hp, hb, h⟩ := hg
  have g := h.eval s (Ev.all trivial)
  refine ⟨p s, ?_, ?_, hp.asym (by decide) hr.p hs, ?_, ?_, ?_⟩
  · exact (hp.strong.eval s (Ev.all trivial)).lower (by decide)
  · have h₁ := g.order (n := 0) (by norm_num)
    have h₂ := hb.strong.eval s (Ev.all trivial)
    simpa only [sub_add_cancel] using
      (h₁.lower (r' := 1) (by decide)).add (h₂.lower (by decide))
  · intro i
    exact (hp.dx (k := 29) i).asym (by decide) (hr.p.pd_x i) hs
  · intro i
    simpa only [sub_self] using
      (hp.dv (k := 29) i).asym (by decide) (hr.p.pd_freq i) hs
  · have hc := hr.b.slice (Set.mem_univ t)
    refine hc.asym_iff.mpr fun z => ?_
    exact (hc.asym_iff.mp (hb.asym (by decide) hr.b hs) z).of_sub
      (z.shows_symbol g.sy (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
