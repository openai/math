module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup.Geometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Alias
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform estimates and sharp kernel bound for seam FIOs

Three parts: preliminary uniform bounds; building a full canonical
frame model; comparing the canonical frame operator kernel with a
positive surrogate. Main result `Good.model` at the end.

Informally, estimates "at exponent a" are
bounds up to subpowers (the `Bd` calculus). To compare powers of
the large parameter, we benefit from the huge gap between the
frequency and mesh exponents (`P.x`, `P.m`).

## Preliminaries

Specialized integration, summation, grid and nonstationary phase lemmas.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Price

open Scale Gauge
open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {P : Setup}

section Preliminaries

open Metric

variable {a b r : ℝ}

/-! ### Finite sums

Here and below the summation type itself (e.g. of tiles) can
depend on `Cur`.
-/

section
variable {V : Type} [NormedAddCommGroup V] {v : ℋ V}

theorem nz_sub {u v : ℋ V} (h : Ev (u - v ≠ 0)) : Ev (u ≠ 0) ∨ Ev (v ≠ 0) :=
  Ev.or_iff.mp (h.mono fun h => by
    by_contra! hh
    exact h (by rw [hh.1, hh.2, sub_self]))

theorem nz (h : ¬ P.K.Negl v) : Ev (v ≠ 0) :=
  Ev.not_iff.mpr fun h0 => h (Negl.zero.congr (h0.mono fun h => h.symm))

theorem bd_nz (h : Ev (v ≠ 0) → P.K.Bd a v) : P.K.Bd a v := by
  by_cases hv : P.K.Negl v
  · exact hv _
  · exact h (nz hv)

variable {ι : ℋ Type} [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)} {f : ℋ (ι → V)}

abbrev count {α : Type} (s : Finset α) : ℝ := s.card

theorem ev_summand (h : Ev (∑ i ∈ s, f i ≠ 0)) :
    ∃ i : ℋ ι, Ev (i ∈ s) ∧ Ev (f i ≠ 0) := by
  simp only [← Ev.and_iff]
  exact Ev.exists_dep.mp (h.mono fun h => Finset.exists_ne_zero_of_sum_ne_zero h)

omit [∀ [Cur], Nonempty ι] in
theorem bd_count_sub {t : ℋ (Finset ι)} (hs : P.K.Bd a (count s)) (ht : Ev (t ⊆ s)) :
    P.K.Bd a (count t) := by
  refine hs.mono_left ?_
  evt [ht]
  simp only [count, Real.norm_natCast]
  exact_mod_cast Finset.card_le_card ht

/-- In estimating a sum it's enough to count those terms that can be
non-negligible, i.e., to give an estimate (`few`) for sets where **all**
terms are non-negligible. -/
theorem bd_sparse (hs : P.K.Modt (count s))
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → P.K.Bd b (f i))
    (few : ∀ t : ℋ (Finset ι), Ev (t ⊆ s) →
      (∀ i : ℋ ι, Ev (i ∈ t) → ¬ P.K.Negl (f i)) → P.K.Bd a (count t)) :
    P.K.Bd (a + b) (∑ i ∈ s, f i) := by
  obtain ⟨c, hc⟩ := hs
  -- Count only terms above a power threshold.
  let d := a + b - c
  let p : ℋ (ι → Prop) := fun i => P.k d ≤ ‖f i‖
  let t : ℋ (Finset ι) := s.filter p
  let t' : ℋ (Finset ι) := s.filter (fun i => ¬ p i)
  have ht : P.K.Bd a (count t) := by
    refine few t (Ev.all (fun h => (Finset.mem_filter.mp h).1)) ?_
    intro i hi
    exact (Lo.of_ge (b := d) (hi.mono fun h => (Finset.mem_filter.mp h).2)).not_negl
  have h₁ := Bd.dhsum ht fun i hi => hf i (hi.mono fun h => (Finset.mem_filter.mp h).1)
  have h₂ : P.K.Bd (c + d) (∑ i ∈ t', f i) :=
    Bd.dhsum (bd_count_sub hc (Ev.all (fun h => (Finset.mem_filter.mp h).1))) fun _ hi =>
      Bd.of_le (hi.mono fun h => le_of_not_ge (Finset.mem_filter.mp h).2)
  exact (h₁.add (h₂.mono (add_sub_cancel ..).le)).congr
    (Ev.all (Finset.sum_filter_add_sum_filter_not ..))

end

/-! ### Localized integration -/

theorem bd_sup {V : Type} [Norm V] {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    (f : ℋ (ι → V)) (p : ℋ (ι → Prop))
    (hf : ∀ i : ℋ ι, Ev (p i) → P.K.Bd a (f i)) :
    ∃ B : ℋ ℝ, P.K.Bd a B ∧ Ev (0 < B ∧ ∀ i, p i → ‖f i‖ ≤ B) := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (x := f) (p := p) (a := fun _ => P.k a)
    (fun i hi => (hf i hi).dom)
  refine ⟨c * P.k a, ((Bd.zero_iff.mpr hc).mul (P.mag a).bd).mono (by simp), ?_⟩
  evt [h]
  rw [abs_of_pos (P.k_pos a)] at h
  exact ⟨mul_pos (zero_lt_one.trans_le h.1) (P.k_pos a), h.2⟩

/-- Function supported in a ball of exponent r about x. -/
@[expose] def Local {V : Type} [Zero V] (P : Setup) (x : ℋ Y) (r : ℝ)
    (f : ℋ (Y → V)) : Prop :=
  ∀ ⦃y : ℋ Y⦄, Ev (f y ≠ 0) → P.K.Bd r (y - x)

namespace Local
variable {V : Type} {x : ℋ Y} {f : ℋ (Y → V)}

section
variable [Zero V]

theorem at_zero (hf : ∀ y : ℋ Y, Ev (f y ≠ 0) → P.K.Bd r y) :
    P.Local 0 r f :=
  fun y hy => (hf y hy).congr (Ev.all (sub_zero _).symm)

theorem of_sub {W : Type} [Zero W] {g : ℋ (Y → W)} (hf : P.Local x r f)
    (h : ∀ y : ℋ Y, Ev (g y ≠ 0) → Ev (f y ≠ 0)) : P.Local x r g :=
  fun y hy => hf (h y hy)

theorem radius (hf : P.Local x r f) :
    ∃ B : ℋ ℝ, P.K.Bd r B ∧ Ev (0 < B ∧ tsupport f ⊆ closedBall x B) := by
  obtain ⟨B, hB, h⟩ := bd_sup (fun y => y - x) (fun y => f y ≠ 0) (fun _ h => hf h)
  refine ⟨B, hB, ?_⟩
  evt [h]
  refine ⟨h.1, closure_minimal ?_ isClosed_closedBall⟩
  intro y hy
  rw [mem_closedBall, dist_eq_norm_sub]
  exact h.2 y hy

theorem cp (hf : P.Local x r f) : Ev (HasCompactSupport f) := by
  obtain ⟨B, _, h⟩ := hf.radius
  evt [h]
  exact (isCompact_closedBall x B).of_isClosed_subset (isClosed_tsupport f) h.2

theorem volume_bound (hf : P.Local x r f) :
    P.K.Bd (r * 3) (volume.real (tsupport f)) := by
  obtain ⟨B, hB, h⟩ := hf.radius
  have hp := (hB.pow 3).mul (P.K.const_bd (volume.real (closedBall (0 : Y) 1)))
  refine (hp.mono (by simp)).mono_left ?_
  evt [h]
  have hv := volume.addHaar_real_closedBall' x h.1.le
  rw [show Module.finrank ℝ Y = 3 by simp [Y, X]] at hv
  rw [← hv, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono h.2 ((isCompact_closedBall x B).measure_lt_top).ne

end

variable [NormedAddCommGroup V]

theorem nice_on (hf : P.Local x r f)
    (hr : ∀ z : ℋ Y, Ev (z ∈ tsupport f) → Ev (ContinuousAt f z)) :
    Ev (Nice f) := by
  have hc : Ev (∀ z ∈ tsupport f, ContinuousAt f z) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr (hr z)
  evt [hc, hf.cp] with hc hp
  refine ⟨continuous_iff_continuousAt.mpr fun z => ?_, hp⟩
  by_cases hz : z ∈ tsupport f
  · exact hc z hz
  exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hz).symm

variable [NormedSpace ℝ V]

theorem nice (hf : P.Local x r f)
    (hr : ∀ z : ℋ Y, UCAt ⊤ f z) : Ev (Nice f) :=
  hf.nice_on fun z _ => (hr z).continuous

theorem integral (hf : P.Local x r f)
    (hb : ∀ y : ℋ Y, P.K.Bd a (f y)) :
    P.K.Bd (a + r * 3) (∫ y, f y) := by
  obtain ⟨B, hB, h⟩ := bd_sup f (fun _ => True) (fun y _ => hb y)
  refine (hB.mul hf.volume_bound).mono_left ?_
  evt [h, hf.cp] with h hc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    (fun _ hy => image_eq_zero_of_notMem_tsupport hy)]
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun y _ => h.2 y trivial)).trans ?_
  exact le_abs_self _

theorem integral_subpower (hf : P.Local x 0 f)
    (hb : ∀ y : ℋ Y, P.K.Bd a (f y)) :
    P.K.Bd a (∫ y, f y) :=
  (hf.integral hb).mono (by simp)

end Local

section
variable {x y : ℋ Y}

theorem indicator_live {s : ℋ (Set Y)} {g : ℋ (Y → ℝ)}
    (hh : Ev (s.indicator g y ≠ 0)) :
    Ev (y ∈ s) ∧ Ev (g y = s.indicator g y) ∧ Ev (g y ≠ 0) := by
  simp only [← Ev.and_iff]
  evt [hh]
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy] at hh ⊢
    exact ⟨hy, rfl, hh⟩
  · exact (hh (Set.indicator_of_notMem hy _)).elim

/-- A difference kernel bounded at exponent `a`, supported at subpower
distance from x, negligible beyond exponent `b`. -/
theorem bd_row {g : ℋ (Y → ℝ)} (hl : P.Local x 0 g)
    (hb : ∀ y : ℋ Y, P.K.Bd a (g y))
    (hf : ∀ y : ℋ Y, ¬ P.K.Bd b (x - y) → P.K.Negl (g y))
    (hr : b < r) :
    P.K.Bd (a + r * 3) (∫ y, g y) := by
  let s : ℋ (Set Y) := {y | ‖y - x‖ ≤ P.k r}
  have h₁ : P.K.Bd (a + r * 3) (∫ y, s.indicator g y) := by
    have hs : P.Local x r (s.indicator g) := fun _ hy =>
      Bd.of_le (indicator_live hy).1
    exact hs.integral fun y => bd_nz fun hn => (hb y).congr (indicator_live hn).2.1
  have h₂ : P.K.Bd (a + r * 3) (∫ y, sᶜ.indicator g y) := by
    have hc : P.Local x 0 (sᶜ.indicator g) :=
      hl.of_sub fun _ hn => (indicator_live hn).2.2
    refine hc.integral_subpower fun y => bd_nz fun hn => ?_
    obtain ⟨hy, he, _⟩ := indicator_live hn
    refine (hf y ?_ _).congr he
    change Ev (y ∉ s) at hy
    exact fun hd => Ev.not_iff.mp hy (hd.sub_flip r hr)
  refine bd_nz fun hn => (h₁.add h₂).congr ?_
  evt [hn]
  have hs : MeasurableSet s := measurableSet_le (measurable_id.sub_const x).norm measurable_const
  rw [integral_indicator hs, integral_indicator hs.compl]
  exact integral_add_compl hs (by_contra fun hi => hn (integral_undef hi))

end

/-! ### On the support -/

section
variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  {x : ℋ V} {f : ℋ (V → W)}

theorem ts_shift (P : Setup) (hx : Ev (x ∈ tsupport f)) :
    ∃ z : ℋ V, P.Close x z ∧ Ev (f z ≠ 0) := by
  have he : Ev (∃ z, dist x z < P.k (-P.m) ∧ f z ≠ 0) := by
    evt [hx]
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hx _ (P.k_pos (-P.m))
    exact ⟨z, hd, hz⟩
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp he
  refine ⟨z, Bd.of_le ?_, (Ev.and_iff.mp hz).2⟩
  evt [hz]
  rw [← dist_eq_norm_sub]
  exact hz.1.le

variable [NormedSpace ℝ V] [NormedSpace ℝ W] {ι : Type} [Axes V ι]

/-- A pointwise symbol estimate is automatic unless close to some point of nonvanishing. -/
theorem sym_near {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
    (h : ∀ z : ℋ V, P.Close x z → Ev (f z ≠ 0) → P.K.g.Sym ⊤ f x c s) :
    P.K.g.Sym ⊤ f x c s := by
  refine Sym.of_tsupport fun hx => ?_
  obtain ⟨z, hxz, hz⟩ := P.ts_shift hx
  exact h z hxz hz

end

/-! ### Oscillatory integrals -/

open SP

@[expose] def scaled (P : Setup) (f : ℋ (Y → ℝ)) : ℋ (Y → ℝ) :=
  fun y => P.C.M * f y

section
variable {f : ℋ (Y → ℝ)} {y : ℋ Y}

theorem grd_scaled (hf : UCAt ⊤ f y) :
    Ev (grd (P.scaled f) =ᶠ[𝓝 y] fun z => P.C.M • grd f z) := by
  evt [hf.ev_one le_top] with hf
  filter_upwards [hf.eventually (by simp)] with z hz
  funext i
  exact pd_clm i (P.C.M • ContinuousLinearMap.id ℝ ℝ) (CAt.diff1 hz)

theorem scaled_sym (hf : UCAt ⊤ f y) {c : ℋ (Fin 3 → ℝ)}
    (hs : P.K.g.Sym ⊤ (grd f) y c ‖grd f y‖) :
    UCAt ⊤ (P.scaled f) y ∧
    P.K.g.Sym ⊤ (grd (P.scaled f)) y c ‖grd (P.scaled f) y‖ := by
  refine ⟨hf.clm (P.C.M • ContinuousLinearMap.id ℝ ℝ), ?_⟩
  refine (((Sym.const (Dom.self_norm (x := P.C.M))).smul hs).congr
    (grd_scaled hf)).mono ?_
  refine Dom.refl.congr_right ?_
  evt [grd_scaled (P := P) hf] with hg
  rw [hg.self_of_nhds, norm_smul]

/-- Integrating against a phase with Bias control: negligible unless
the separation d is `O(K^(-x+m))` (up to subpowers). -/
theorem Good.negl_bias (h : P.Good) {a : ℋ (Y → ℂ)} {A : ℋ ℝ} {d : ℋ Y}
    (hl : P.Local y r a) (hA : P.K.Modt A)
    (ha : ∀ z : ℋ Y, P.K.g.Sym ⊤ a z (P.cap P.m) A)
    (hf : ∀ z : ℋ Y, Ev (z ∈ tsupport a) → P.Bias f z d)
    (hd : ¬ P.K.Bd (-P.x + P.m) d) :
    P.K.Negl (osc (P.scaled f) a) := by
  refine negl_osc_iso (Ev.all (P.k_pos P.m)) hl.cp hl.volume_bound.modt hA
    (fun z _ => ha z)
    (fun z hz => scaled_sym (hf z hz).reg (hf z hz).sym) ?_
  intro z hz hg
  -- An approximately stationary point would contradict the twist.
  have hb : P.K.Bd (-P.x + P.m) (grd f z) := by
    refine (h.M_mag.lo.inv.smul (Bd.of_dom hg)).congr ?_
    evt [grd_scaled (P := P) (hf z hz).reg, h.M_pos] with he hm
    rw [he.self_of_nhds, inv_smul_smul₀ hm.ne']
  exact hd (of_dom_bd (hf z hz).twist hb.norm)

end

/-! ### Tile and bump estimates -/

/-- Mesh resolutions of a tile grid all at positive exponent a.
We'll use two: the original grid; a finer grid for constructing windows. -/
structure Mesh (P : Setup) (g : ℋ (Grid 3)) (a : ℝ) : Prop where
  pos : 0 < a
  mag (i : Fin 3) : P.K.Mag a (g.res i)

theorem Good.mesh (h : P.Good) : P.Mesh P.C.grid P.m := ⟨h.m_pos, h.grid_mag⟩

namespace Mesh
variable {g : ℋ (Grid 3)} (hg : P.Mesh g a) {x : ℋ Y}
include hg

theorem cells : P.K.Bd (3 * a) (count (Finset.univ : Finset g.Cell)) := by
  simpa [count] using (Grid.card_cell_mag g hg.mag).bd

theorem bump (c : ℋ g.Cell) (x : ℋ Y) :
    P.K.g.Sym ⊤ (g.bump c) x (fun _ => P.k a) 1 :=
  (Grid.bump_sym g P.K.g c x).cost (fun i => (hg.mag i).bd.dom)

theorem big : Ev (∀ i, 32 ≤ g.N i) := by
  refine Filter.eventually_all.mpr fun i => ?_
  evt [(P.K.const_bd (32 : ℝ)).ev_lt (hg.mag i).lo hg.pos] with h
  simp only [Real.norm_ofNat, Grid.res, Real.norm_natCast] at h
  exact_mod_cast h.le

open scoped Real

theorem near {c : ℋ g.Cell} (hx : Ev (g.bump c x ≠ 0)) :
    P.K.Bd (-a) (x - g.center c) := by
  apply Bd.pi
  intro i
  have hb := (P.K.const_bd (2 * π)).div (hg.mag i).lo
  refine (hb.mono (by simp)).mono_left ?_
  evt [hx]
  have hb := g.bump_tsupp c (subset_tsupport _ hx) i
  rw [mul_one] at hb
  exact ((le_div_iff₀' (by exact_mod_cast g.N_pos i)).mpr hb).trans (le_abs_self _)

/-- Enclose a family of points close on the mesh in a common box. -/
theorem enclose {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    (y : ℋ (ι → Y)) (s : ℋ (Finset ι))
    (hy : ∀ t : ℋ ι, Ev (t ∈ s) → P.K.Bd (-a) (y t - x)) :
    ∃ R : ℋ ℝ, P.K.Bd 0 R ∧ Ev (0 ≤ R ∧ ∀ t ∈ s, y t ∈ Torus.orbit (g.box x R)) := by
  obtain ⟨B, hB, h⟩ := bd_sup (fun t => y t - x) (fun t => t ∈ s) hy
  have hres : P.K.Bd a g.res := Bd.pi fun i => (hg.mag i).bd
  refine ⟨‖g.res‖ * B, (hres.norm.mul hB).mono (by simp), ?_⟩
  evt [h]
  have h0 := mul_nonneg (norm_nonneg g.res) h.1.le
  refine ⟨h0, ?_⟩
  intro t ht
  refine ⟨0, ?_⟩
  rw [show Torus.step (0 : Torus.Z 3) = 0 by ext; simp [Torus.step, Torus.lat], add_zero]
  intro i
  refine le_trans ?_ (le_mul_of_one_le_left h0 (by linarith only [Real.two_le_pi]))
  exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm g.res i))
    ((norm_le_pi_norm (y t - x) i).trans (h.2 t ht)) (abs_nonneg _) (norm_nonneg _)

omit hg in
theorem factor {B : ℋ ℝ} (hB : P.K.Bd b B) (hb : 0 ≤ b) :
    P.K.Bd (3 * b) ((1 + 2 * B) ^ 3) := by
  have h := ((P.K.const_bd (1 : ℝ)).mono hb).add
    (((P.K.const_bd (2 : ℝ)).mul hB).mono (by simp))
  exact (h.pow 3).mono (by price only)

/-- The number of cell centers in any box of width at exponent `-a` is subpower. -/
theorem few {s : ℋ (Finset g.Cell)}
    (hx : ∀ c : ℋ g.Cell, Ev (c ∈ s) → P.K.Bd (-a) (g.center c - x)) :
    P.K.Bd 0 (count s) := by
  obtain ⟨R, hR, h⟩ := hg.enclose g.center s hx
  refine ((factor hR le_rfl).mono (by simp)).mono_left ?_
  evt [h]
  rw [count, Real.norm_natCast]
  exact (g.card_center_box x h.1 s h.2).trans (le_abs_self _)

/-- Version counting tiles: for frequencies in a box of dual mesh
size, at most exponent `3 * a`. -/
theorem few_tiles {s : ℋ (Finset g.Idx)} {ξ : ℋ Y}
    (hx : ∀ t : ℋ g.Idx, Ev (t ∈ s) → P.K.Bd (-a) (g.center t.1 - x))
    (hp : ∀ t : ℋ g.Idx, Ev (t ∈ s) → P.K.Bd a (Torus.lat t.2 - ξ)) :
    P.K.Bd (3 * a) (count s) := by
  obtain ⟨R, hR, h⟩ := hg.enclose (x := x) (fun (t : g.Idx) => g.center t.1) s hx
  obtain ⟨B, hB, h'⟩ := bd_sup (fun (t : g.Idx) => Torus.lat t.2 - ξ)
    (fun t => t ∈ s) hp
  refine (((factor hR le_rfl).mul (factor hB hg.pos.le)).mono (by simp)).mono_left ?_
  evt [h, h']
  rw [count, Real.norm_natCast]
  refine (g.card_tiles x ξ h.1 (fun _ => B) (fun _ => h'.1.le) s h.2
    (fun t ht i => (norm_le_pi_norm (Torus.lat t.2 - ξ) i).trans (h'.2 t ht))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_abs_self _

end Mesh

/-! ### Simple pointwise bounds -/

theorem bd_cast {u : ℋ ℝ} (hu : P.K.Bd a u) : P.K.Bd a (Complex.ofReal u) :=
  hu.mono_left (Ev.all (Complex.norm_real _).le)

section
variable {u v u' v' : ℋ ℂ}

theorem mul_low (hu : P.K.Bd a u) (hv : P.K.Bd 0 v) : P.K.Bd a (u * v) :=
  (hu.mul hv).mono (add_zero a).le

theorem low_mul (hu : P.K.Bd 0 u) (hv : P.K.Bd a v) : P.K.Bd a (u * v) :=
  (hu.mul hv).mono (zero_add a).le

theorem mul_diff (h₁ : P.K.Bd a (u - u')) (h₂ : P.K.Bd a (v - v'))
    (hu : P.K.Bd 0 u) (hv : P.K.Bd 0 v') : P.K.Bd a (u * v - u' * v') :=
  ((low_mul hu h₂).add (mul_low h₁ hv)).congr (Ev.all (by intro; ring))

end

theorem bd_cis (P : Setup) (r : ℋ ℝ) : P.K.Bd 0 (cis r) := by
  refine Bd.of_le ?_
  evt []
  rw [norm_cis, Real.rpow_zero]

theorem bd_cis_diff {r s : ℋ ℝ} (h : P.K.Bd a (r - s)) :
    P.K.Bd a (cis r - cis s) := by
  refine h.mono_left ?_
  evt []
  have e : cis r - cis s = (cis (r - s) - 1) * cis s := by
    rw [sub_mul, ← cis_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, norm_cis, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem sym_diff_cast {x y : ℋ Y} {f : ℋ (Y → ℝ)}
    (hf : ∀ z : ℋ Y, P.K.g.Sym ⊤ f z (P.cap b) 1)
    (hd : P.K.Bd a (x - y)) :
    P.K.Bd (a + b) ((f x : ℂ) - (f y : ℂ)) := by
  simp only [← Complex.ofReal_sub]
  apply bd_cast
  refine (hd.wander_lip (a := 0) (d := b) ?_).mono (by rw [zero_add, add_comm])
  intro z _
  simp only [Real.rpow_zero]
  exact (hf z).drift

end Preliminaries

/-!
## Model columns and windows

The canonical full model of a good mixed phase setup. Amplitudes:
* `P.T.w`: geometric (half-)density with a cutoff supported on the collar
  (cutoff is one close to the core);
* `P.T.wt`: additionally localized with the input grid bump.

Windows localized at exponent `-x/2` give a family of panels with their
associated positive quantization. This part checks all model hypotheses
except the kernel comparison.
-/

section Model

/-- Frequency truncation sufficient to hold all relevant seam tiles. -/
@[expose] def boxTiles (P : Setup) : ℋ (Finset P.C.Tile) :=
  P.C.grid.through (P.k (P.x + P.m))

private abbrev flatten := X.appendEquiv 3 3

def cutoff (s : Set Phase) (r : ℝ) (q : Phase) : ℝ :=
  fog (flatten '' s) r (flatten q)

/-- Full model: smooth cutoff (via `fog`); windows of width at exponent
`-x/2` covering the relevant output region via a second grid (after
rescaling by R); input tiles include all cells, frequencies truncated
to a large ball. -/
@[expose] def T (P : Setup) : ℋ (Model P.C) where
  χ := cutoff P.C.D (P.k (-P.m / 2))
  R := P.k P.m
  windows := Grid.of (fun _ => P.k (P.x / 2 + P.m))
  freqs := P.boxTiles.image Prod.snd

variable {q : ℋ Phase} {y p : ℋ Y} {t : ℋ P.C.Tile}

theorem tiles_box (P : Setup) [Cur] : P.T.tiles = P.boxTiles := by
  classical
  ext t
  change t ∈ Finset.univ ×ˢ (P.boxTiles.image Prod.snd) ↔ _
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image,
    boxTiles, Grid.mem_through]
  constructor
  · rintro ⟨t', ht', he⟩
    rwa [← he]
  · exact fun ht => ⟨t, ht, rfl⟩

namespace Good
variable (h : P.Good)
include h

theorem in_box (hp : P.K.Bd 0 (P.C.p t)) : Ev (t ∈ P.boxTiles) := by
  have hk : P.K.Bd (P.x + 0) (Torus.lat t.2) := by
    refine (h.M_mag.bd.smul hp).congr ?_
    evt [h.M_pos] with hm
    exact smul_inv_smul₀ hm.ne' _
  evt [hk.len _ (add_lt_add_right h.m_pos _)] with hl
  exact (P.C.grid.mem_through ..).mpr ((le_abs_self _).trans hl)

theorem T_cover : Ev (P.C.tiles ⊆ P.T.tiles) := by
  simp only [tiles_box]
  show Ev (∀ t ∈ P.C.tiles, t ∈ P.boxTiles)
  refine Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht => h.in_box ?_
  obtain ⟨q, hq⟩ := h.active ht
  have hp := hq.p.bd.mono (neg_nonpos.mpr h.m_pos.le)
  exact (hp.add (Bd.snd (h.bounded hq.collar))).congr (Ev.all (sub_add_cancel ..))

theorem T_count : P.K.Modt (count P.T.tiles) := by
  simp only [tiles_box]
  exact (Grid.card_through_bd _ (fun i => (h.grid_mag i).bd)
    (add_nonneg h.x_pos.le h.m_pos.le) (P.mag _).bd).modt

theorem tiles_count : P.K.Modt (count P.C.tiles) := by
  obtain ⟨_, hb⟩ := h.T_count
  exact (bd_count_sub hb h.T_cover).modt

end Good

/-! ### Collar cutoff -/

theorem χ_bound (P : Setup) [Cur] (q : Phase) : |P.T.χ q| ≤ 1 := by
  change |fog _ _ _| ≤ _
  rw [abs_of_nonneg (fog_nonneg (P.k_pos _) _ _)]
  exact fog_le_one (P.k_pos _) _ _

theorem χ_support (hx : Ev (P.T.χ q ≠ 0)) : P.Collar q := by
  have he : Ev (∃ q' ∈ P.C.D, dist q q' < 2 * P.k (-P.m / 2)) := by
    evt [hx]
    change fog (flatten '' P.C.D) _ (flatten q) ≠ 0 at hx
    obtain ⟨_, ⟨q', hq', rfl⟩, hd⟩ := near_of_fog_ne (P.k_pos _) hx
    rw [flatten.isometry.dist_eq] at hd
    exact ⟨q', hq', hd⟩
  obtain ⟨q', hq'⟩ := Ev.exists_iff.mp he
  have hb := (P.K.const_bd (2 : ℝ)).mul (P.mag (-P.m / 2)).bd
  refine ⟨q', (Ev.and_iff.mp hq').1, (hb.mono (by simp)).mono_left ?_⟩
  evt [hq']
  rw [← dist_eq_norm_sub]
  exact hq'.2.le.trans (le_abs_self _)

theorem w_support (hx : Ev (P.T.w q ≠ 0)) : P.Collar q :=
  χ_support (hx.mono fun hx => left_ne_zero_of_mul hx)

theorem wt_support {c : ℋ P.C.grid.Cell} (hx : Ev (P.T.wt c q ≠ 0)) :
    P.Collar q :=
  w_support (hx.mono fun hx => left_ne_zero_of_mul hx)

theorem col_wt (hc : Ev (P.T.col t y ≠ 0)) :
    Ev (P.T.wt t.1 (y, P.C.p t) ≠ 0) := by
  evt [hc]
  exact_mod_cast (right_ne_zero_of_mul hc)

namespace Good
variable (h : P.Good)
include h

theorem χ_one {q' : ℋ Phase} (hq : Ev (q' ∈ P.C.D)) (hd : P.Close q q') :
    Ev (P.T.χ q = 1) := by
  evt [hq, hd.bd (-P.m / 2) (by price only [h.m_pos])] with hq hd
  exact fog_eq_one (P.k_pos _) ⟨q', hq, rfl⟩
    (by rw [flatten.isometry.dist_eq, dist_eq_norm_sub]; exact hd)

theorem sym_χ (q : ℋ Phase) :
    P.K.g.Sym ⊤ P.T.χ q (P.cap P.m) 1 := by
  have hf := fog_sym P.K.g (Ev.all (P.k_pos (-P.m / 2)))
    (flatten '' P.C.D) (flatten q)
  let L : Phase →L[ℝ] X (3 + 3) := flatten.toContinuousLinearEquiv.toContinuousLinearMap
  refine hf.comp (Fits.of_linear (x := q) (c := (P.cap P.m)) L ?_)
  intro i j
  exact (((P.mag (-P.m / 2)).lo.inv.mul (P.K.const_bd _)).mono
    (by price only [h.m_pos])).dom

theorem sym_w (q : ℋ Phase) :
    P.K.g.Sym ⊤ P.T.w q (P.cap P.m) 1 := by
  apply sym_near
  intro z hz hw
  exact ((h.sym_χ q).mul
    (h.sym_density (h.move_close (w_support hw) hz))).mono trim_r

theorem sym_wt (c : ℋ P.C.grid.Cell) (q : ℋ Phase) :
    P.K.g.Sym ⊤ (P.T.wt c) q (P.cap P.m) 1 := by
  apply sym_near
  intro z hz hw
  have hc := h.move_close (wt_support hw) hz
  have hL : P.K.g.Fits ⊤ (fun z => (P.C.left z).1) q (P.cap P.m) (P.cap P.m) :=
    (h.drift_left hc).fits fun _ => by
      simp only [cap, ← k_add, add_neg_cancel, k_zero]
      exact .refl
  exact ((h.sym_w q).mul ((h.mesh.bump c _).comp hL)).mono trim_r

/-- Cells partition the squared amplitude, on all of phase space.
Here we use that the input anchor is in the cube where needed. -/
theorem squares : Ev (∀ q, ∑ c, P.T.wt c q ^ 2 = P.T.w q ^ 2) := by
  refine Ev.forall_iff.mpr fun q => ?_
  simp only [Model.wt, mul_pow, ← Finset.mul_sum]
  by_cases hz : Ev (P.T.w q = 0)
  · evt [hz]
    simp [hz]
  evt [h.cube (w_support (Ev.not_iff.mpr hz)), h.mesh.big] with hc hg
  rw [P.C.grid.sum_bump_sq hg hc, mul_one]

theorem wt_left (hw : Ev (P.T.wt t.1 (y, P.C.p t) ≠ 0)) :
    P.Close (P.C.left (y, P.C.p t)) (P.C.center t) :=
  Close.pair (h.mesh.near (hw.mono fun hw => right_ne_zero_of_mul hw)) Close.refl

theorem wt_eq (hq : P.At t q) (hy : P.Close y q.1) :
    Ev (P.T.wt t.1 (y, P.C.p t) = P.C.weight t.1 (y, P.C.p t)) := by
  evt [h.χ_one hq.1 (hq.pair hy)] with hc
  rw [Model.wt_eq, hc, one_mul]

/-! ### Column regularity -/

theorem local_p {V : Type} [Zero V] {y : ℋ Y} {f : ℋ (Y → V)}
    (hs : ∀ p : ℋ Y, Ev (f p ≠ 0) → P.Collar (y, p)) :
    P.Local 0 0 f :=
  Local.at_zero fun p hp => (Bd.snd (h.bounded (hs p hp)) : _)

theorem local_col (t : ℋ P.C.Tile) :
    P.Local 0 0 (P.T.col t) :=
  Local.at_zero fun _ hc =>
    (Bd.fst (h.bounded (wt_support (col_wt hc))) : _)

theorem nice_col (t : ℋ P.C.Tile) :
    Ev (Nice (P.T.col t)) := by
  refine (h.local_col t).nice_on fun y hy => ?_
  obtain ⟨z, hz, hc⟩ := P.ts_shift hy
  have hq := h.move_close (wt_support (col_wt hc)) (hz.pair Close.refl)
  evt [(h.sym_osc hq).curryL.uc.continuous,
    (h.sym_wt t.1 (y, P.C.p t)).curryL.uc.continuous] with ho hw
  exact ho.mul hw.ofReal

/-! ### Positive panels -/

variable {c : ℋ P.T.Cell}

theorem windows : P.Mesh P.T.windows (P.x / 2 + P.m) := by
  have ha : 0 < P.x / 2 + P.m := add_pos (half_pos h.x_pos) h.m_pos
  refine ⟨ha, fun i => ?_⟩
  exact Grid.of_mag (r := fun _ => P.k (P.x / 2 + P.m)) i ha.le
    (Ev.all (P.k_pos _).le) (P.mag _)

theorem window_count : P.K.Modt (count (Finset.univ : Finset P.T.Cell)) :=
  h.windows.cells.modt

theorem window_eq :
    Ev (∀ y, ‖y‖ ≤ P.T.R → ∑ c, (P.T.panel c).h y ^ 2 = 1) := by
  evt [h.windows.big] with hb
  intro y hy
  refine P.T.windows.sum_bump_sq hb ?_
  change ‖(P.k P.m)⁻¹ • y‖ ≤ 3
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (P.k_pos P.m).le]
  exact ((inv_mul_le_one₀ (P.k_pos P.m)).mpr hy).trans (by norm_num)

theorem window_near_small (hw : Ev ((P.T.panel c).h y ≠ 0)) :
    P.K.Bd (-(P.x / 2 + P.m))
      ((P.k P.m)⁻¹ • y - P.T.windows.center c) :=
  h.windows.near hw

theorem window_near (hw : Ev ((P.T.panel c).h y ≠ 0)) :
    P.K.Bd (-(P.x / 2)) (y - P.T.center c) := by
  refine (((P.mag P.m).bd.smul (h.window_near_small hw)).mono
    (by price only)).congr ?_
  evt []
  rw [smul_sub, smul_inv_smul₀ (P.k_pos _).ne']
  rfl

theorem few_windows (y : ℋ Y) {s : ℋ (Finset P.T.Cell)}
    (hs : ∀ c : ℋ P.T.Cell, Ev (c ∈ s) → Ev ((P.T.panel c).h y ≠ 0)) :
    P.K.Bd 0 (count s) :=
  h.windows.few (x := (P.k P.m)⁻¹ • y) fun c hc =>
    (h.window_near_small (hs c hc)).sub_flip

theorem window_sym (c : ℋ P.T.Cell) (y : ℋ Y) :
    P.K.g.Sym ⊤ (P.T.panel c).h y (P.cap (P.x / 2)) 1 := by
  let L : ℋ (Y →L[ℝ] Y) := (P.k P.m)⁻¹ • ContinuousLinearMap.id ℝ Y
  refine (h.windows.bump c (L y)).comp (Fits.of_linear L ?_)
  intro i j
  simp only [L, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  exact (((P.mag _).bd.mul
    ((P.mag P.m).lo.inv.smul (P.K.const_bd _))).mono (by price only)).dom

theorem nice_window (c : ℋ P.T.Cell) : Ev (Nice (P.T.panel c).h) :=
  Local.nice (fun _ hw => h.window_near hw) fun y => (h.window_sym c y).uc

theorem nice_χ (y : ℋ Y) : Ev (Nice (fun p => P.T.χ (y, p))) :=
  (h.local_p fun _ => χ_support).nice fun p => (h.sym_χ (y, p)).curryR.uc

theorem nice_w (y : ℋ Y) : Ev (Nice (fun p => P.T.w (y, p))) :=
  (h.local_p fun _ => w_support).nice fun p => (h.sym_w (y, p)).curryR.uc

theorem nice_panel_w (c : ℋ P.T.Cell) : Ev (Nice (P.T.panel c).w) := by
  evt [h.nice_w (P.T.center c)] with hw
  exact ⟨continuous_const.mul hw.cont, hw.cp.mul_left⟩

theorem collar_panel (hp : Ev (p ∈ tsupport (P.T.panel c).χ)) :
    P.Collar (P.T.center c, p) := by
  obtain ⟨z, hz, hχ⟩ := P.ts_shift hp
  exact h.move_close (χ_support hχ) (Close.refl.pair hz)

theorem panel_diff (c : ℋ P.T.Cell) :
    Ev (∀ p ∈ tsupport (P.T.panel c).χ, DifferentiableAt ℝ (P.T.panel c).ξ p) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  evt [h.η_one (h.collar_panel hp)] with hr
  exact (diff_η hr).const_smul P.C.M

/-- At the center of the window, changing variables on frequencies
is injective where needed, by the second twist. -/
theorem panel_inj (c : ℋ P.T.Cell) :
    Ev (Set.InjOn (P.T.panel c).ξ (tsupport (P.T.panel c).χ)) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp =>
    Ev.forall_iff.mpr fun p' => Ev.imp_iff.mpr fun hp' =>
    Ev.imp_iff.mpr fun he => ?_
  obtain ⟨r, _, hr⟩ := (h.twist_right (h.collar_panel hp) (h.collar_panel hp')).factor
  evt [hr, he, h.M_pos] with hr he hm
  have he' : P.C.right (P.T.center c, p) = P.C.right (P.T.center c, p') :=
    Prod.ext rfl (smul_right_injective Y hm.ne' he)
  rw [he', sub_self, norm_zero, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hr
  exact congrArg Prod.snd hr.2

theorem panel_jac (c : ℋ P.T.Cell) :
    Ev (∀ p, (P.T.panel c).w p ^ 2 = (P.T.panel c).χ p ^ 2 *
      |(fderiv ℝ (P.T.panel c).ξ p).det|) := by
  refine Ev.forall_iff.mpr fun p => ?_
  simp only [Model.panel, Model.w]
  by_cases hp : Ev (P.T.χ (P.T.center c, p) = 0)
  · evt [hp]
    simp [hp]
  evt [h.M_pos, h.η_one (χ_support (Ev.not_iff.mpr hp))] with hm hr
  have hd := det_scaled hr
  unfold η at hd
  have hM : 0 ≤ P.C.M ^ 3 := pow_nonneg hm.le _
  rw [hd, mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt (abs_nonneg _),
    abs_mul, abs_of_nonneg hM, mul_left_comm]

theorem panel_good (c : ℋ P.T.Cell) : Ev ((P.T.panel c).Good) := by
  evt [h.nice_window c, h.nice_χ (P.T.center c), h.nice_panel_w c, h.panel_jac c,
    h.panel_diff c, h.panel_inj c] with hw hχ hW hj hd hi
  exact ⟨hw, hχ, hW, fun _ => P.χ_bound _, hj, hd, hi⟩

end Good

end Model

/-!
## Sharp kernel comparison

Compare the model frame operator against the positive window quantization.
Pair each input cell with each output window by inserting sums-of-squares
identities. Poisson and a phase linearization suffice to bound the difference
near the diagonal; away, nonstationary phase.

Here x,y are **output positions**, c runs through input cells,
w through panels/windows, p through input frequency (normalized).
`P.x`, as always, denotes the frequency *exponent*.
-/

open SP

/-! ### Cell integrals -/

@[expose] section
variable (P : Setup) [Cur]

/-- Product amplitude for the model kernel integral. -/
def both (c : P.C.grid.Cell) (x y : Y) (p : Y) : ℂ :=
  (P.T.wt c (x, p) : ℂ) * P.T.wt c (y, p)

def term (f : Y → ℝ) (c : P.C.grid.Cell) (x y : Y) (p : Y) : ℂ :=
  cis (P.C.M * f p) * P.both c x y p

abbrev diffPhase (x y : Y) : Y → ℝ := Slice.p.phase P.C x y

/-- Continuum version of a model kernel contribution, without mass factor. -/
def raw (c : P.C.grid.Cell) (x y : Y) : ℂ :=
  ∫ p, P.term (P.diffPhase x y) c x y p

/-- Freeze amplitude at z and linearize phase; d = x - y. -/
def frozen (c : P.C.grid.Cell) (z d : Y) : ℂ :=
  ∫ p, P.term (linear P.C z d) c z z p

/-- Exact model kernel contribution. -/
def lattice (c : P.C.grid.Cell) (x y : Y) : ℂ :=
  ∑ k ∈ P.T.freqs, Kernel.rankOne (P.T.col (c, k)) (x, y)

def mass : ℂ := Complex.ofReal (P.C.M ^ 3)

abbrev win (w : P.T.Cell) (x : Y) : ℂ := (P.T.panel w).h x

/-- Cell contribution to the kernel mismatch. To compare the two
kernels at `(x,y)`, this gets multiplied by `P.win w x` and
summed over windows w and input cells c: see `Good.kernel_split`. -/
def mismatch (w : P.T.Cell) (c : P.C.grid.Cell) (x y : Y) : ℂ :=
  P.win w x * P.lattice c x y -
    P.win w y * (P.mass * P.frozen c (P.T.center w) (x - y))

/-! ### Rank-one identities -/

theorem model_lattice (x y : Y) :
    P.T.modelKernel (x, y) = ∑ c, P.lattice c x y :=
  Finset.sum_product _ _ _

theorem rank_term (t : P.C.Tile) (x y : Y) :
    Kernel.rankOne (P.T.col t) (x, y) =
      P.term (P.diffPhase x y) t.1 x y (P.C.p t) := by
  let p := P.C.p t
  have he : cis (P.C.M * P.diffPhase x y p) =
      P.C.osc (x, p) * conj (P.C.osc (y, p)) := by
    change cis (_ * (_ - _)) = _
    rw [mul_sub, sub_eq_add_neg, cis_add, cis_neg]
    rfl
  unfold term both
  rw [he]
  simp only [Kernel.rankOne, Model.col, map_mul, Complex.conj_ofReal]
  exact mul_mul_mul_comm ..

omit [Cur] in
theorem rank_panel (Q : Panel) (x y p : Y) :
    Kernel.rankOne (Q.column p) (x, y) =
      (Q.h x : ℂ) * Q.h y * (cis ((x - y) ⬝ᵥ Q.ξ p) * ((Q.w p : ℂ) ^ 2)) := by
  have he : cis ((x - y) ⬝ᵥ Q.ξ p) =
      Torus.wave (Q.ξ p) x * conj (Torus.wave (Q.ξ p) y) := by
    rw [dotProduct_comm, dotProduct_sub, sub_eq_add_neg, cis_add, cis_neg]
    rfl
  rw [he]
  simp only [Kernel.rankOne, Panel.column, map_mul, Complex.conj_ofReal]
  ring

theorem rank_frozen (hm : 0 < P.C.M) (w : P.T.Cell) (x y p : Y)
    (hs : ∀ q, ∑ c, P.T.wt c q ^ 2 = P.T.w q ^ 2) :
    Kernel.rankOne ((P.T.panel w).column p) (x, y) =
      P.win w x * P.win w y * P.mass *
        ∑ c, P.term (linear P.C (P.T.center w) (x - y)) c (P.T.center w) (P.T.center w) p := by
  have he : (x - y) ⬝ᵥ (P.T.panel w).ξ p =
      P.C.M * linear P.C (P.T.center w) (x - y) p := dotProduct_smul ..
  have hW : ((P.T.panel w).w p : ℂ) ^ 2 =
      P.mass * ∑ c, P.both c (P.T.center w) (P.T.center w) p := by
    simp only [Model.panel, mass, both, ← sq]
    norm_cast
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hm.le _), hs]
  rw [rank_panel, he, hW]
  simp only [term, ← Finset.mul_sum, win]
  ring

end

/-! ### Amplitude bounds and integrability -/

variable {a : ℝ} {x y z p d : ℋ Y} {c : ℋ P.C.grid.Cell} {w : ℋ P.T.Cell}
  {f : ℋ (Y → ℝ)}

theorem both_nonzero (hh : Ev (P.both c x y p ≠ 0)) :
    P.Collar (x, p) ∧ P.Collar (y, p) :=
  ⟨wt_support (c := c) (hh.mono fun h => by exact_mod_cast left_ne_zero_of_mul h),
   wt_support (c := c) (hh.mono fun h => by exact_mod_cast right_ne_zero_of_mul h)⟩

theorem term_nonzero (hh : Ev (P.term f c x y p ≠ 0)) :
    P.Collar (x, p) ∧ P.Collar (y, p) :=
  both_nonzero (hh.mono fun h => right_ne_zero_of_mul h)

namespace Good
variable (h : P.Good)
include h

theorem bd_win (w : ℋ P.T.Cell) (x : ℋ Y) : P.K.Bd 0 (P.win w x) :=
  bd_cast (Bd.zero_iff.mpr (h.window_sym w x).val)

theorem sym_both (c : ℋ P.C.grid.Cell) (x y p : ℋ Y) :
    P.K.g.Sym ⊤ (P.both c x y) p (P.cap P.m) 1 := by
  have proj (z : ℋ Y) := (h.sym_wt c (z, p)).curryR.clm Complex.ofRealCLM
  exact ((proj x).mul (proj y)).mono trim_r

theorem bd_both (c : ℋ P.C.grid.Cell) (x y p : ℋ Y) :
    P.K.Bd 0 (P.both c x y p) :=
  Bd.zero_iff.mpr (h.sym_both c x y p).val

theorem local_both : P.Local 0 0 (P.both c x y) :=
  h.local_p fun _ hp => (both_nonzero hp).1

theorem local_term : P.Local 0 0 (P.term f c x y) :=
  h.local_p fun _ hp => (term_nonzero hp).1

theorem both_ts (hp : Ev (p ∈ tsupport (P.both c x y))) :
    P.Collar (x, p) ∧ P.Collar (y, p) := by
  obtain ⟨p', hd, hp'⟩ := P.ts_shift hp
  exact ⟨h.move_close (both_nonzero hp').1 (Close.refl.pair hd),
    h.move_close (both_nonzero hp').2 (Close.refl.pair hd)⟩

theorem int_term
    (hf : ∀ p : ℋ Y, P.Collar (x, p) → P.Collar (y, p) → UCAt ⊤ f p) :
    Ev (Integrable (P.term f c x y)) := by
  have hs := h.local_term (f := f) (c := c) (x := x) (y := y)
  refine (hs.nice_on fun p hp => ?_).mono fun hn => hn.int
  obtain ⟨hx, hy⟩ := h.both_ts (c := c)
    (hp.mono fun hp => tsupport_mul_subset_right hp)
  evt [(hf p hx hy).continuous, (h.sym_both c x y p).uc.continuous] with hf hb
  exact ((continuousAt_const.mul ((continuousAt_const.mul hf).ofReal)).cexp).mul hb

theorem int_raw (c : ℋ P.C.grid.Cell) (x y : ℋ Y) :
    Ev (Integrable (P.term (P.diffPhase x y) c x y)) :=
  h.int_term fun _ hx hy => (h.slice_bias .p hx hy).reg

theorem int_frozen (c : ℋ P.C.grid.Cell) (z d : ℋ Y) :
    Ev (Integrable (P.term (linear P.C z d) c z z)) :=
  h.int_term fun _ hz _ => (h.linear_bias hz d).reg

theorem bd_frozen (c : ℋ P.C.grid.Cell) (z d : ℋ Y) :
    P.K.Bd 0 (P.frozen c z d) :=
  h.local_term.integral_subpower fun p => mul_low (bd_cis _ _) (h.bd_both c z z p)

theorem mass_bd : P.K.Bd (P.x * 3) P.mass :=
  bd_cast ((h.M_mag.bd.pow 3).mono (by simp))

/-! ### Exact kernel splitting -/

/-- Each positive-model panel seen as a sum over input cells, in
anticipation of matching the cell contributions in the actual model.
Here we use the sum-of-squares identity in the input cells. -/
theorem kernel_frozen (x y : ℋ Y) :
    Ev (∀ w, (P.T.panel w).kernel (x, y) =
      P.win w x * P.win w y * P.mass * ∑ c, P.frozen c (P.T.center w) (x - y)) := by
  refine Ev.forall_dep.mpr fun w => ?_
  have hi : Ev (∀ c, Integrable (P.term (linear P.C (P.T.center w) (x - y))
      c (P.T.center w) (P.T.center w))) :=
    Ev.forall_dep.mpr fun _ => h.int_frozen ..
  evt [hi, h.M_pos, h.squares] with hi hm hs
  unfold Panel.kernel Kernel.family
  simp_rw [fun p => P.rank_frozen hm w x y p hs]
  rw [integral_const_mul, integral_finsetSum _ (fun c _ => hi c)]
  rfl

theorem model_support (hne : Ev (P.T.modelKernel (x, y) ≠ 0)) :
    P.K.Bd 0 x ∧ P.K.Bd 0 y := by
  unfold Model.modelKernel at hne
  obtain ⟨t, _, ht⟩ := ev_summand hne
  have hn : Ev (P.T.col t x ≠ 0 ∧ P.T.col t y ≠ 0) := by
    evt [ht]
    simpa [Kernel.rankOne] using ht
  obtain ⟨hx, hy⟩ := Ev.and_iff.mp hn
  simpa only [sub_zero] using And.intro (h.local_col t hx) (h.local_col t hy)

/-- Insert the sum-of-squares partition from the windows. -/
theorem model_partition (x y : ℋ Y) :
    Ev ((∑ w, P.win w x ^ 2) * P.T.modelKernel (x, y) = P.T.modelKernel (x, y)) := by
  by_cases hz : Ev (P.T.modelKernel (x, y) = 0)
  · evt [hz]
    rw [hz, mul_zero]
  evt [h.window_eq, (h.model_support (Ev.not_iff.mpr hz)).1 _ h.m_pos] with hw hx
  have he : (∑ w, P.win w x ^ 2) = 1 := by
    unfold win
    exact_mod_cast hw x hx
  rw [he, one_mul]

/-- Exact kernel comparison identity. -/
theorem kernel_split (x y : ℋ Y) :
    Ev (P.T.modelKernel (x, y) - P.T.positiveKernel (x, y) =
      ∑ w, P.win w x * ∑ c, P.mismatch w c x y) := by
  evt [h.model_partition x y, h.kernel_frozen x y] with hm hp
  rw [← hm, Finset.sum_mul, Model.positiveKernel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [hp, model_lattice, mismatch, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Poisson -/

theorem samples (c : ℋ P.C.grid.Cell) (x y : ℋ Y) :
    Ev ((∑' k, P.term (P.diffPhase x y) c x y (P.C.p (c, k))) =
      P.lattice c x y) := by
  have hs : Ev (∀ k,
      P.term (P.diffPhase x y) c x y (P.C.p (c, k)) ≠ 0 → k ∈ P.T.freqs) := by
    refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => ?_
    evt [h.in_box (Bd.snd (h.bounded (term_nonzero hk).1) : _)] with ht
    exact Finset.mem_image.mpr ⟨(c, k), ht, rfl⟩
  evt [hs]
  simp only [lattice, rank_term]
  exact tsum_eq_sum fun k hk => not_ne_iff.mp fun hn => hk (hs k hn)

/-- The frequency sum is within negligible error of `M^3` times the
integral. The alias phases are nonstationary: the p-gradient of the
phase difference has norm ≤ 6 < 2π where needed. -/
theorem alias_estimate (c : ℋ P.C.grid.Cell) (x y : ℋ Y) :
    P.K.Negl (P.lattice c x y - P.mass * P.raw c x y) := by
  refine (negl_alias (φ := P.diffPhase x y) h.M_pos h.M_mag (P.mag P.m).bd
    (by price only [h.gap, h.m_pos]) h.local_both.cp
    h.local_both.volume_bound.modt (P.K.const_bd (1 : ℝ)).modt
    (fun p _ => h.sym_both c x y p) ?_).congr ?_
  · intro p hp
    obtain ⟨hx, hy⟩ := h.both_ts hp
    have hb := h.slice_bias .p hx hy
    have hc := h.slice_cube hx hy
    refine ⟨hb.reg, hb.sym.mono (Dom.of_const (C := 6) ?_), hc⟩
    evt [hc]
    simpa [Real.norm_eq_abs] using hc
  · evt [h.samples c x y] with hs
    rw [← hs]
    rfl

/-! ### Far comparison

Negligible if x-y exceeds the uncertainty scale by a power.
That scale is `K^(-P.x + m)` (reciprocal
frequency scale times amplitude derivative-cost scale). Nonstationarity
in p for both integrals, true and frozen, follows from two variants of
the twist (input anchors; invertible mixed Hessian).
-/

theorem term_far
    (hf : ∀ p : ℋ Y, P.Collar (x, p) → P.Collar (y, p) → P.Bias f p d)
    (hd : ¬ P.K.Bd (-P.x + P.m) d) :
    P.K.Negl (∫ p, P.term f c x y p) :=
  h.negl_bias h.local_both (P.K.const_bd (1 : ℝ)).modt (h.sym_both c x y)
    (fun p hp => hf p (h.both_ts hp).1 (h.both_ts hp).2) hd

theorem mismatch_far (hd : ¬ P.K.Bd (-P.x + P.m) (x - y)) :
    P.K.Negl (P.mismatch w c x y) := by
  have hr : P.K.Negl (P.raw c x y) :=
    h.term_far (fun _ hx hy => h.slice_bias .p hx hy) hd
  have hf : P.K.Negl (P.frozen c (P.T.center w) (x - y)) :=
    h.term_far (fun _ hz _ => h.linear_bias hz _) hd
  have hl : P.K.Negl (P.lattice c x y) :=
    ((h.alias_estimate c x y).add
      (h.mass_bd.modt.mul_negl hr)).congr (Ev.all (sub_add_cancel ..))
  exact ((h.bd_win w x).modt.mul_negl hl).sub
    ((h.bd_win w y).modt.mul_negl (h.mass_bd.modt.mul_negl hf))

theorem kernel_far (hd : ¬ P.K.Bd (-P.x + P.m) (x - y)) :
    P.K.Negl (P.T.modelKernel (x, y) - P.T.positiveKernel (x, y)) :=
  (Negl.dhsum (f := fun w => P.win w x * ∑ c, P.mismatch w c x y)
    h.window_count (fun _ _ => (h.bd_win _ _).modt.mul_negl
      (Negl.dhsum h.mesh.cells.modt (fun _ _ => h.mismatch_far hd)))).congr
      ((h.kernel_split x y).mono fun he => he.symm)

/-! ### Near-diagonal comparison

When x-y is bounded at exponent `-P.x + m`, we bound three errors
(for x in the window) at a common exponent `-P.x/2 + m`:

* changing the second window factor between x and y;
* changing both weights between x,y and the window center z;
* changing the phase, where needed (the Taylor error gains both the diagonal
  distance and the window radius).

That's before putting back the mass; thus the error in the kernel,
per window-cell pair, has exponent `3 P.x + (-P.x/2 + m)`.
-/

theorem bd_wt (c : ℋ P.C.grid.Cell) (x p : ℋ Y) :
    P.K.Bd 0 (Complex.ofReal (P.T.wt c (x, p))) :=
  bd_cast (Bd.zero_iff.mpr (h.sym_wt c (x, p)).val)

theorem wt_diff (c : ℋ P.C.grid.Cell) (p : ℋ Y) (hd : P.K.Bd (-(P.x / 2)) (x - z)) :
    P.K.Bd (-(P.x / 2) + P.m) ((P.T.wt c (x, p) : ℂ) - P.T.wt c (z, p)) :=
  sym_diff_cast (f := fun y => P.T.wt c (y, p))
    (fun y => (h.sym_wt c (y, p)).curryL) hd

section
variable (hd : P.K.Bd (-P.x + P.m) (x - y))
include hd

theorem win_diff (w : ℋ P.T.Cell) :
    P.K.Bd (-(P.x / 2) + P.m) (P.win w x - P.win w y) :=
  (sym_diff_cast (h.window_sym w) hd).mono (by price only)

variable (hz : P.K.Bd (-(P.x / 2)) (x - z))
include hz

theorem both_diff (c : ℋ P.C.grid.Cell) (p : ℋ Y) :
    P.K.Bd (-(P.x / 2) + P.m) (P.both c x y p - P.both c z z p) :=
  mul_diff (h.wt_diff c p hz)
    (h.wt_diff c p ((hd.sub_flip.mono (by price only [h.half_le])).sub_tri hz))
    (h.bd_wt _ _ _) (h.bd_wt _ _ _)

theorem cis_diff (hc : P.Collar (z, p)) :
    P.K.Bd (-(P.x / 2) + P.m) (cis (P.C.M * P.diffPhase x y p) -
      cis (P.C.M * linear P.C z (x - y) p)) := by
  apply bd_cis_diff
  simp only [← mul_sub]
  have he := h.linearize h.half_le hc hz hd (by price only [h.half_le])
  exact (h.M_mag.bd.mul he).mono (by price only)

/-- Core integral comparison near the diagonal; z is any center
within exponent `-P.x/2` of x. -/
theorem raw_frozen (c : ℋ P.C.grid.Cell) :
    P.K.Bd (-(P.x / 2) + P.m) (P.raw c x y - P.frozen c z (x - y)) := by
  let error : ℋ (Y → ℂ) := fun p => P.term (P.diffPhase x y) c x y p -
    P.term (linear P.C z (x - y)) c z z p
  -- Work where at least one term contributes.
  have link (p : ℋ Y) (hp : Ev (error p ≠ 0)) : P.Collar (z, p) := by
    rcases nz_sub hp with h₁ | h₂
    · exact h.move_close (term_nonzero h₁).1
        (Bd.prodMk (hz.sub_flip.mono (neg_le_neg h.half_le)) .sub_diag)
    · exact (term_nonzero h₂).1
  refine ((h.local_p link).integral_subpower ?_).congr ?_
  · exact fun p => bd_nz fun hp =>
      mul_diff (h.cis_diff hd hz (link p hp))
        (h.both_diff hd hz c p) (bd_cis _ _) (h.bd_both _ _ _ _)
  · evt [h.int_raw c x y, h.int_frozen c z (x - y)] with h₁ h₂
    exact integral_sub h₁ h₂

theorem lattice_frozen (c : ℋ P.C.grid.Cell) :
    P.K.Bd (P.x * 3 + (-(P.x / 2) + P.m))
      (P.lattice c x y - P.mass * P.frozen c z (x - y)) :=
  (h.alias_estimate c x y _).sub_tri
    ((h.mass_bd.mul (h.raw_frozen hd hz c)).congr (Ev.all (mul_sub ..)))

end

theorem mismatch_near (hd : P.K.Bd (-P.x + P.m) (x - y))
    (hz : P.K.Bd (-(P.x / 2)) (x - P.T.center w)) :
    P.K.Bd (P.x * 3 + (-(P.x / 2) + P.m)) (P.mismatch w c x y) := by
  have h₁ := low_mul (h.bd_win w x) (h.lattice_frozen hd hz c)
  have h₂ := (h.win_diff hd w).mul
    (mul_low h.mass_bd (h.bd_frozen c (P.T.center w) (x - y)))
  refine (h₁.add (h₂.mono (add_comm ..).le)).congr ?_
  evt []
  rw [mul_sub, sub_mul, sub_add_sub_cancel, mismatch]

/-! ### Kernel bound -/

omit h in
theorem win_live {v : ℋ ℂ} (hv : Ev (P.win w x * v ≠ 0)) :
    Ev ((P.T.panel w).h x ≠ 0) := by
  evt [hv]
  simpa [win] using left_ne_zero_of_mul hv

/-- The window sum costs subpower since only nearby centers contribute. -/
theorem win_sum {f : ℋ (P.T.Cell → ℂ)}
    (hf : ∀ w : ℋ P.T.Cell, P.K.Bd (-(P.x / 2)) (x - P.T.center w) → P.K.Bd a (f w)) :
    P.K.Bd a (∑ w, P.win w x * f w) := by
  refine (bd_sparse h.window_count ?_ ?_).mono (zero_add a).le
  · exact fun w _ => bd_nz fun hn => low_mul (h.bd_win w x)
      (hf w (h.window_near (win_live hn)))
  · exact fun _ _ hs => h.few_windows x fun w hw => win_live (nz (hs w hw))

/-- After summing (the first `3 * m` is for all the input cells). -/
theorem kernel_bd (x y : ℋ Y) :
    P.K.Bd (3 * P.m + (P.x * 3 + (-(P.x / 2) + P.m)))
      (P.T.modelKernel (x, y) - P.T.positiveKernel (x, y)) := by
  by_cases hd : P.K.Bd (-P.x + P.m) (x - y)
  · have hs := h.win_sum (x := x) (f := fun w => ∑ c, P.mismatch w c x y) fun _ hz =>
      Bd.dhsum h.mesh.cells (fun _ _ => h.mismatch_near hd hz)
    exact hs.congr ((h.kernel_split x y).mono fun he => he.symm)
  exact h.kernel_far hd _

/-! ### Row integral and model theorem -/

/-- Even negligible errors have controlled support. -/
theorem row_local (x : ℋ Y) :
    P.Local x 0 (fun y => ‖P.T.modelKernel (x, y) - P.T.positiveKernel (x, y)‖) := by
  intro y hn
  rcases nz_sub (u := P.T.modelKernel (x, y)) (v := P.T.positiveKernel (x, y))
      (hn.mono fun hn => norm_ne_zero_iff.mp hn) with hm | hp
  · obtain ⟨hx, hy⟩ := h.model_support hm
    exact hy.sub hx
  · -- Both points lie in a common window.
    unfold Model.positiveKernel at hp
    obtain ⟨w, _, hw⟩ := ev_summand hp
    have hn : Ev ((P.T.panel w).h x ≠ 0 ∧ (P.T.panel w).h y ≠ 0) := by
      evt [hw, h.kernel_frozen x y] with hw he
      rw [he] at hw
      simpa [win] using left_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have hx := h.window_near (Ev.and_iff.mp hn).1
    have hy := h.window_near (Ev.and_iff.mp hn).2
    exact (hy.sub_tri hx.sub_flip).mono (neg_nonpos.mpr (half_pos h.x_pos).le)

theorem row :
    Ev (∀ x, (∫ y, ‖P.T.modelKernel (x, y) - P.T.positiveKernel (x, y)‖) ≤
      P.k (-2 * P.m) / vol) := by
  refine Ev.forall_iff.mpr fun x => ?_
  -- Integrate y up to distance of exponent -P.x + 2m;
  -- farther contributions are negligible.
  have hb := bd_row (x := x) (r := -P.x + 2 * P.m) (h.row_local x)
    (fun y => (h.kernel_bd x y).norm)
    (fun _ hd => (h.kernel_far hd).norm) (by price only [h.m_pos])
  evt [(hb.mul (P.K.const_bd vol)) (-2 * P.m)
    (by price only [h.gap, h.m_pos])] with hh
  exact (le_div_iff₀ vol_pos).mpr ((le_abs_self _).trans hh)

/-- Sharp frame estimate via row comparison (see `Model.Good`). -/
theorem model : Ev (P.T.Good (P.k (-2 * P.m))) := by
  have hc : Ev (∀ t, Nice (P.T.col t)) := Ev.forall_dep.mpr h.nice_col
  have hp : Ev (∀ c, (P.T.panel c).Good) := Ev.forall_dep.mpr h.panel_good
  evt [hc, h.T_cover, hp, h.window_eq, h.row] with hc ht hp hw hr
  exact ⟨hc, ht, hp, fun _ => P.T.windows.sum_bump_sq_le _, hw, (P.k_pos _).le, hr⟩

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup
