module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoostSym -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import Mathlib.Data.Set.Finite.List -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Resolution geometry in powers

Elementary lemmas about proximity on window scales, apertures, and
fields. In particular `aperture_zoom` lets
us take any fixed window (translated and dilated), and `exists_aperture`
gives an aperture equal to one on a neighborhood of a prescribed
internal subset of the spatial resolution class. Indeed the whole subset
fits **one** box at the resolution (allowing subpower losses); in zoomed
coordinates this is immediate by the uniformization principle for
domination.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Accelerate FastAdditive

open scoped Dominance

variable {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]

variable {K : Scale} {N M : ℋ (ι → ℝ)} {x y z ξ η : ℋ E}

-- Uniform ambient assumptions on the API.

set_option linter.unusedSectionVars false

/-! ## Resolutions -/

theorem Res.of_mag (hp : ∀ i, Ev (0 < N i)) (p : ι → ℝ)
    (hm : ∀ i, K.Mag (p i) (N i)) : K.Res N := /-impl-/
  ⟨hp, fun i => (hm i).bd.modt, fun i => (hm i).inv.bd.modt⟩

theorem res_pow (K : Scale) (p : ι → ℝ) : K.Res (fun i => K.val ^ p i) := /-impl-/
  Res.of_mag (fun _ => Ev.all <| Real.rpow_pos_of_pos K.pos _) p
    (fun _ => K.pow_mag _)

theorem Res.inv_res (h : K.Res N) : K.Res (fun i => (N i)⁻¹) := /-impl-/ by
  refine ⟨fun i => (h.pos i).mono fun h => inv_pos.mpr h, h.inv, fun i => ?_⟩
  simpa only [inv_inv] using h.mod i

theorem Res.add (h : K.Res N) (h' : K.Res M) : K.Res (fun i => N i + M i) := /-impl-/ by
  refine ⟨fun i => ?_, fun i => (h.mod i).add (h'.mod i), fun i => ?_⟩
  · evt [h.pos i, h'.pos i] with a b
    exact add_pos a b
  · dominance only [h.pos i, h'.pos i, h.inv i]

theorem Res.mul (h : K.Res N) (h' : K.Res M) : K.Res (fun i => N i * M i) := /-impl-/ by
  refine ⟨fun i => ?_, fun i => (h.mod i).mul (h'.mod i), fun i => ?_⟩
  · evt [h.pos i, h'.pos i] with a b
    exact mul_pos a b
  · simpa only [mul_inv] using (h.inv i).mul (h'.inv i)

theorem vol_mag (p : ι → ℝ) (hm : ∀ i, K.Mag (p i) (N i)) :
    K.Mag (-(∑ i, p i)) (Axes.vol N) := /-impl-/ by
  apply Mag.inv
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; dominance only
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hm i).norm.mul ih

theorem Res.extract_mag (h : K.Res N) (i : ι) : ∃ p, K.Mag p (N i) := /-impl-/
  (h.mod i).mag (by dominance only [h.pos i, h.inv i])

theorem Res.extract_vol (h : K.Res N) : ∃ p, K.Mag p (Axes.vol N) := /-impl-/ by
  choose m hm using h.extract_mag
  exact ⟨_, vol_mag m hm⟩

theorem Res.vol (h : K.Res N) : K.Modt (Axes.vol N) ∧ K.Modt ((Axes.vol N)⁻¹) := /-impl-/ by
  obtain ⟨p, hp⟩ := h.extract_vol
  exact ⟨hp.bd.modt, hp.inv.bd.modt⟩

theorem FNear.refl (x : ℋ E) : K.FNear N x x := /-impl-/
  fun i => by simp only [sub_self, map_zero]; exact .zero

theorem FNear.symm (h : K.FNear N x y) : K.FNear N y x := /-impl-/
  fun i => by simpa only [← map_neg, neg_sub] using (h i).neg

theorem FNear.trans (h : K.FNear N x y) (h' : K.FNear N y z) : K.FNear N x z := /-impl-/
  fun i => by simpa only [← map_add, sub_add_sub_cancel] using (h i).add (h' i)

theorem FNear.neg (h : K.FNear N x y) : K.FNear N (-x) (-y) := /-impl-/
  fun i => by simp only [neg_sub_neg]; exact h.symm i

theorem FNear.add (h : K.FNear N x y) (h' : K.FNear N ξ η) :
    K.FNear N (x + ξ) (y + η) := /-impl-/
  fun i => by simp only [add_sub_add_comm, map_add]; exact (h i).add (h' i)

theorem FNear.sub (h : K.FNear N x y) (h' : K.FNear N ξ η) :
    K.FNear N (x - ξ) (y - η) := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem modt_from_axes (h : ∀ i, K.Modt (Axes.coord i x)) : K.Modt x := /-impl-/ by
  choose m hm using h
  obtain ⟨p, hp⟩ := (Set.finite_range m).bddAbove
  exact ⟨p, Bd.of_dom <| .of_coord fun i => ((hm i).mono (hp ⟨i, rfl⟩)).dom⟩

theorem FNear.modt (h : K.FNear N x y) (r : K.Res N) : K.Modt (x - y) := /-impl-/
  modt_from_axes fun i => by dominance only [h i, r.mod i]

theorem XNear.refl (x : ℋ E) : K.XNear N x x := /-impl-/
  FNear.refl x

theorem XNear.symm (h : K.XNear N x y) : K.XNear N y x := /-impl-/
  FNear.symm h

theorem XNear.trans (h : K.XNear N x y) (h' : K.XNear N y z) : K.XNear N x z := /-impl-/
  FNear.trans h h'

theorem XNear.neg (h : K.XNear N x y) : K.XNear N (-x) (-y) := /-impl-/
  FNear.neg h

theorem XNear.add (h : K.XNear N x y) (h' : K.XNear N ξ η) :
    K.XNear N (x + ξ) (y + η) := /-impl-/
  FNear.add h h'

theorem XNear.sub (h : K.XNear N x y) (h' : K.XNear N ξ η) :
    K.XNear N (x - ξ) (y - η) := /-impl-/
  FNear.sub h h'

theorem XNear.modt (h : K.XNear N x y) (r : K.Res N) : K.Modt (x - y) := /-impl-/
  FNear.modt h r.inv_res

theorem FNear.mono (h : K.FNear N x y) (hm : ∀ i, K.g.Dom (N i) (M i)) :
    K.FNear M x y := /-impl-/
  fun i => (h i).trans (hm i)

set_option linter.unusedVariables false in -- matched resolution hypotheses
theorem XNear.mono (h : K.XNear N x y) (r : K.Res N) (r' : K.Res M)
    (hm : ∀ i, K.g.Dom (M i) (N i)) : K.XNear M x y := /-impl-/
  FNear.mono h fun i => (hm i).inv_real ((r'.pos i).mono fun hz => hz.ne')

theorem xNear_iff (r : K.Res N) :
    K.XNear N x y ↔ K.Bd 0 (Axes.zoom N x y) := /-impl-/ by
  constructor
  · intro h
    apply Bd.of_dom
    apply Gauge.Dom.pi
    intro i
    simp only [Axes.zoom]
    dominance only [r.pos i, h.symm i]
  · intro h
    apply XNear.symm
    intro i
    have hi : K.g.Dom (N i * Axes.coord i (y - x)) (K.val ^ (0 : ℝ)) :=
      h.dom.clm (ContinuousLinearMap.proj i)
    dominance only [hi, r.pos i]

theorem fNear_mag {m : ℝ} (hm : ∀ i, K.Mag m (N i)) :
    K.FNear N x y ↔ K.Bd m (x - y) := /-impl-/ by
  constructor
  · intro h
    exact .of_dom <| .of_coord fun i => (h i).trans (hm i).bd.dom
  · intro h i
    exact (h.dom.clm _).trans (by dominance only [hm i])

theorem xNear_mag {m : ℝ} (hm : ∀ i, K.Mag m (N i)) :
    K.XNear N x y ↔ K.Bd (-m) (x - y) := /-impl-/
  fNear_mag fun i => (hm i).inv

theorem fNear_const (r : ℋ ℝ) :
    K.FNear (fun _ => r) x y ↔ K.g.Dom (x - y) r := /-impl-/
  ⟨Gauge.Dom.of_coord, fun h _ => h.clm _⟩

theorem xNear_const (r : ℋ ℝ) :
    K.XNear (fun _ => r) x y ↔ K.g.Dom (x - y) r⁻¹ := /-impl-/
  fNear_const _

/-- A set of near points fits one internal subpower-multiple box. -/
theorem fit_box (r : K.Res N) (s : ℋ (Set E))
    (h : ∀ y : ℋ E, Ev (y ∈ s) → K.XNear N x y) :
    ∃ d : ℋ ℝ, K.Bd 0 d ∧ Ev (∀ y ∈ s, ‖Axes.zoom N x y‖ ≤ d) := /-impl-/ by
  obtain ⟨d, hd, he⟩ := Gauge.Dom.uniform (a := fun _ => 1) (p := (· ∈ s)) (x := Axes.zoom N x)
    (fun y hy => Bd.zero_iff.mp ((xNear_iff r).mp (h y hy)))
  exact ⟨d, Bd.zero_iff.mpr hd, he.mono fun he => by simpa only [abs_one, mul_one] using he.2⟩

/-! ## Fields -/

section
open scoped Sat.Tactic
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {u v : ℋ (E → V)}

theorem JetMod.val (hu : K.JetMod u x) : K.Modt (u x) := /-impl-/
  hu.modt []

-- begin internal

/-- At each fixed order, finite power costs for the derivatives give a symbol
bound. Moreover we get it uniformly on a `Sat` family of points. -/
private theorem jet_uniform {α : Type} (z : ℋ (α → E))
    (P : (ℋ α) → Prop) (hp : Sat P) (h : ∀ a : ℋ α, P a → K.JetMod u (z a))
    (n : ℕ) :
    ∃ b : ℝ, ∀ a : ℋ α, P a → K.g.Sym n u (z a) (fun _ => 1) (K.val ^ b) := by
  have : Finite {w : List ι // w.length ≤ n} := List.finite_length_le ι n
  choose c hc using fun w : {w : List ι // w.length ≤ n} =>
    Modt.uniform (f := fun a => pds w.1 u (z a)) hp fun a ha => (h a ha).modt _
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨b, fun a ha => ⟨(h a ha).uc.lower le_top, fun w hw _ => ?_⟩⟩
  simpa using ((Bd.of_le (hc ⟨w, by exact_mod_cast hw⟩ a ha)).mono (hb ⟨_, rfl⟩)).dom

-- end internal

theorem JetMod.sym (hu : K.JetMod u x) (n : ℕ) :
    ∃ b : ℝ, K.g.Sym n u x (fun _ => 1) (K.val ^ b) := /-impl-/ by
  obtain ⟨b, h⟩ := jet_uniform (fun _ : Unit => x) (fun _ => True) (by sati) (fun _ _ => hu) n
  exact ⟨b, h () trivial⟩

theorem HitTame.sym (hu : K.HitTame N u x) (n : ℕ) :
    ∃ b : ℝ, ∀ y : ℋ E, K.XNear N x y → K.g.Sym n u y (fun _ => 1) (K.val ^ b) := /-impl-/
  jet_uniform id (K.XNear N x) (by unfold XNear FNear; sati) hu n

/-- For algebraic closure of moderate jets we can just run the symbol
calculus at unit cost and size, by testing moderateness on larger scales. -/
theorem jetMod_iff_boost : K.JetMod u x ↔
    ∀ L : Scale, L.Bd 0 K.val → L.g.Sym ⊤ u x (fun _ => 1) 1 := /-impl-/ by
  rw [sym_bigger_iff]
  exact ⟨fun h => ⟨h.uc, h.modt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem JetMod.of_sym {s : ℋ ℝ} (h : K.g.Sym ⊤ u x N s)
    (hN : ∀ i, K.Modt (N i)) (hs : K.Modt s) : K.JetMod u x := /-impl-/
  ⟨h.uc, fun w => h.pds_modt hN hs w le_top⟩

theorem JetMod.add (hu : K.JetMod u x) (hv : K.JetMod v x) : K.JetMod (u + v) x := /-impl-/ by
  simp only [jetMod_iff_boost] at *
  exact fun L h => (hu L h).add (hv L h)

theorem JetMod.pds (hu : K.JetMod u x) (w : List ι) : K.JetMod (pds w u) x := /-impl-/
  ⟨hu.uc.pds w le_top, fun w' => by simpa only [pds_append] using hu.modt (w' ++ w)⟩

theorem JetMod.pd (hu : K.JetMod u x) (i : ι) : K.JetMod (pd i u) x := /-impl-/
  hu.pds [i]

theorem JetMod.clm (hu : K.JetMod u x) (L : V →L[ℝ] W) : K.JetMod (L ∘ u) x := /-impl-/ by
  simp only [jetMod_iff_boost] at *
  exact fun M h => (hu M h).clm L

theorem JetMod.sub (hu : K.JetMod u x) (hv : K.JetMod v x) : K.JetMod (u - v) x := /-impl-/ by
  simp only [jetMod_iff_boost] at *
  exact fun L h => (hu L h).sub (hv L h)

theorem JetMod.bilinear {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {w : ℋ (E → W)} (hu : K.JetMod u x) (hw : K.JetMod w x) (B : V →L[ℝ] W →L[ℝ] Z) :
    K.JetMod (fun z => B (u z) (w z)) x := /-impl-/ by
  simp only [jetMod_iff_boost] at *
  intro L h
  simpa only [mul_one] using (hu L h).bilinear (hw L h) B

theorem JetMod.comp {κ : Type} [Axes V κ] [Fintype κ] {f : ℋ (V → W)}
    (hf : K.JetMod f (u x)) (hu : K.JetMod u x) : K.JetMod (f ∘ u) x := /-impl-/ by
  simp only [jetMod_iff_boost] at *
  exact fun L h => (hf L h).comp (hu L h).drift.fits_one

theorem HitTame.here (hu : K.HitTame N u x) : K.JetMod u x := /-impl-/
  hu x (.refl x)

theorem HitTame.move (hu : K.HitTame N u x) (h : K.XNear N x y) : K.HitTame N u y := /-impl-/
  fun z h' => hu z (h.trans h')

theorem FieldOK.tame (hu : K.FieldOK u) : K.HitTame N u x := /-impl-/
  fun y _ => hu y

theorem FieldOK.smooth (hu : K.FieldOK u) (n : ℕ) : Ev (ContDiff ℝ n u) := /-impl-/ by
  have hall : Ev (∀ x, CAt n u x) := Ev.forall_iff.mpr fun x => (hu x).uc n le_top
  evt [hall] with h
  simpa [CAt] using contDiff_iff_contDiffAt.mpr h

theorem SuppMod.ball (hu : K.SuppMod u) :
    ∃ (x : ℋ E) (b : ℝ), Ev (tsupport u ⊆ Metric.closedBall x (K.val ^ b)) := /-impl-/ by
  let x : ℋ E := Classical.epsilon (fun x => u x ≠ 0)
  have hm (y : ℋ E) (hy : Ev (u y ≠ 0)) : K.Modt (y - x) := by
    refine hu y x hy ?_
    exact hy.mono fun hy => Classical.epsilon_spec (p := fun x => u x ≠ 0) ⟨_, hy⟩
  obtain ⟨b, hb⟩ := Modt.uniform (f := (· - x)) (P := fun y => Ev (u y ≠ 0)) (by sati) hm
  have hu' : Ev (∀ y, u y ≠ 0 → ‖y - x‖ ≤ K.val ^ b) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr (hb y)
  refine ⟨x, b, hu'.mono fun h => closure_minimal ?_ Metric.isClosed_closedBall⟩
  intro y hy
  exact Metric.mem_closedBall.mpr <| by simpa only [dist_eq_norm] using h y hy

include ι in
theorem SuppMod.compact (hu : K.SuppMod u) : Ev (HasCompactSupport u) := /-impl-/ by
  obtain ⟨x, b, h⟩ := hu.ball
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  exact h.mono fun hb =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hb

theorem SuppMod.mono {w : ℋ (E → W)} (hu : K.SuppMod u)
    (h : Ev (tsupport w ⊆ tsupport u)) : K.SuppMod w := /-impl-/ by
  obtain ⟨x, b, hx⟩ := hu.ball
  have hm (y : ℋ E) (hy : Ev (w y ≠ 0)) : K.Modt (y - x) := by
    refine ⟨b, Bd.of_le ?_⟩
    evt [h, hx, hy] with hw hb hy
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (hb (hw (subset_closure hy)))
  intro y z hy hz
  simpa only [sub_sub_sub_cancel_right] using (hm y hy).sub (hm z hz)

theorem SuppMod.of_modt (h : ∀ x : ℋ E, Ev (u x ≠ 0) → K.Modt x) :
    K.SuppMod u := /-impl-/
  fun x y hx hy => (h x hx).sub (h y hy)

end

/-! ## Apertures -/

variable {χ ψ : ℋ (E → ℂ)}

theorem Aperture.move (h : K.Aperture N x χ) (hxy : K.XNear N x y) :
    K.Aperture N y χ := /-impl-/
  ⟨h.sym, fun hy => (h.near hy).trans hxy⟩

theorem Res.all_pos_ev (r : K.Res N) : Ev (∀ i, 0 < N i) := /-impl-/ by
  unfold Ev
  exact Filter.eventually_all.mpr r.pos

theorem zoom_continuous (N : ι → ℝ) (x : E) : Continuous (Axes.zoom N x) := /-impl-/ by
  unfold Axes.zoom
  fun_prop

theorem vol_pos_of_pos {N : ι → ℝ} (h : ∀ i, 0 < N i) : 0 < Axes.vol N := /-impl-/
  inv_pos.mpr <| Finset.prod_pos fun i _ => abs_pos.mpr (h i).ne'

theorem zoom_mp [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    {N : ι → ℝ} (h : ∀ i, 0 < N i) (x : E) :
    MeasurePreserving (Axes.zoom N x) volume (ENNReal.ofReal (Axes.vol N) • volume) := /-impl-/ by
  classical
  have := IsAxesVolume.haar E
  have g : MeasurePreserving (Matrix.toLin' (Matrix.diagonal N))
      volume (ENNReal.ofReal (Axes.vol N) • volume) := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    have hd : (Matrix.diagonal N).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact (Finset.prod_pos fun i _ => h i).ne'
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd, Matrix.det_diagonal, abs_inv,
      Finset.abs_prod]
    rfl
  rw [Matrix.diagonal_toLin'] at g
  exact g.comp ((Axes.volume_mp E).comp (measurePreserving_sub_right volume x))

theorem Aperture.tsupp (h : K.Aperture N x χ) (r : K.Res N)
    (hy : Ev (y ∈ tsupport χ)) : K.XNear N x y := /-impl-/ by
  obtain ⟨d, hd, hbox⟩ := fit_box r (Function.support χ) fun _ hz => (h.near hz).symm
  refine (xNear_iff r).mpr (hd.mono_left ?_)
  evt [hy, hbox] with hy hb
  exact (closure_minimal (t := {y | ‖Axes.zoom N x y‖ ≤ d}) (fun y => hb y)
    (isClosed_le (zoom_continuous _ _).norm continuous_const) hy).trans (le_abs_self d)

theorem Aperture.field (h : K.Aperture N x χ) (r : K.Res N) : K.FieldOK χ := /-impl-/
  fun y => JetMod.of_sym (h.sym y) r.mod (by dominance only)

theorem Aperture.suppMod (h : K.Aperture N x χ) (r : K.Res N) : K.SuppMod χ := /-impl-/
  fun _ _ hy hz => ((h.near hy).trans (h.near hz).symm).modt r

theorem vol_xnear [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    (r : K.Res N) (s : ℋ (Set E)) (h : ∀ y : ℋ E, Ev (y ∈ s) → K.XNear N x y) :
    K.g.Dom (volume.real s) (Axes.vol N) := /-impl-/ by
  obtain ⟨d, hd, hbox⟩ := fit_box r s h
  have hv : Ev (volume.real s ≤ Axes.vol N * (2 * |d|)^Fintype.card ι) := by
    evt [r.all_pos_ev, hbox] with hN hb
    have hs : s ⊆ Axes.zoom N x ⁻¹' Metric.closedBall 0 |d| := fun y hy =>
      mem_closedBall_zero_iff.mpr ((hb y hy).trans (le_abs_self _))
    have hv := measure_mono (μ := volume) hs
    rw [(zoom_mp hN x).measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      Measure.smul_apply, Real.volume_pi_closedBall _ (abs_nonneg _), smul_eq_mul,
      ← ENNReal.ofReal_mul (vol_pos_of_pos hN).le] at hv
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (vol_pos_of_pos hN).le (by positivity)) hv
  have hv' : Ev (0 ≤ volume.real s) := Ev.all measureReal_nonneg
  dominance only [hv, hv', hd]

theorem Aperture.volume [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    (h : K.Aperture N x χ) (r : K.Res N) :
    K.g.Dom (volume.real (tsupport χ)) (Axes.vol N) := /-impl-/
  vol_xnear r _ fun _ => h.tsupp r

theorem Aperture.off (h : K.Aperture N x χ) (r : K.Res N) (hy : ¬ K.XNear N x y) :
    Ev (χ =ᶠ[nhds y] 0) := /-impl-/ by
  have hn : Ev (y ∉ tsupport χ) := Ev.not_iff.mpr (fun hm => hy (h.tsupp r hm))
  exact hn.mono fun hm => notMem_tsupport_iff_eventuallyEq.mp hm

theorem Aperture.mul (h : K.Aperture N x χ) (r : K.Res N)
    (hψ : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ ψ y N 1) :
    K.Aperture N x (χ * ψ) := /-impl-/ by
  constructor
  · intro y
    by_cases hy : K.XNear N x y
    · exact ((h.sym y).mul (hψ y hy)).mono (by simp only [one_mul]; exact .refl)
    apply Gauge.Sym.zero.congr
    exact (h.off r hy).mono fun he => he.mono fun z hz => by
      simp only [Pi.mul_apply, hz, Pi.zero_apply, zero_mul]
  · intro y hy
    exact h.near (hy.mono fun hm => left_ne_zero_of_mul hm)

theorem Aperture.conj (h : K.Aperture N x χ) :
    K.Aperture N x (fun y => star (χ y)) := /-impl-/
  ⟨fun y => (h.sym y).clm Complex.conjCLE.toContinuousLinearMap,
    fun hy => h.near (hy.mono fun hm => star_ne_zero.mp hm)⟩

theorem pd_tsupport_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : E → V) (i : ι) : tsupport (pd i u) ⊆ tsupport u := /-impl-/
  tsupport_fderiv_apply_subset ℝ _

theorem Aperture.pd (h : K.Aperture N x χ) (r : K.Res N) (i : ι) :
    K.Aperture N x (fun y => (N i)⁻¹ • pd i χ y) := /-impl-/ by
  constructor
  · intro y
    exact ((Gauge.Sym.const .refl).smul ((h.sym y).pd i le_top)).mono (by dominance only)
  · intro y hy
    exact (h.tsupp r (hy.mono fun hm =>
      pd_tsupport_sub χ i (subset_closure (right_ne_zero_of_smul hm)))).symm

theorem FNear.wave_sym (hξ : K.FNear N ξ 0) (y : ℋ E) :
    K.g.Sym ⊤ (Axes.wave ξ) y N 1 := /-impl-/ by
  have hd : K.g.Drift ⊤ (fun z => Axes.dotL E ξ z) y N 1 := by
    refine Gauge.Drift.of_linear (Axes.dotL E ξ) fun i => ?_
    simpa only [Axes.dotL_apply, Axes.dot_axis, one_mul, sub_zero] using hξ i
  exact hd.phase.congr <| Ev.all <| Filter.Eventually.of_forall fun z =>
    congrArg Complex.exp (by rw [Axes.dotL_apply, mul_comm])

theorem Aperture.wave (h : K.Aperture N x χ) (r : K.Res N) (hξ : K.FNear N ξ 0) :
    K.Aperture N x (fun y => χ y * Axes.wave ξ y) := /-impl-/
  h.mul r fun y _ => hξ.wave_sym y

theorem JetMod.csmul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : ℋ (E → V)} (h : K.JetMod χ x) (hu : K.JetMod u x) :
    K.JetMod (fun y => χ y • u y) x := /-impl-/
  h.bilinear hu (ContinuousLinearMap.lsmul ℝ ℂ)

theorem Aperture.field_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : ℋ (E → V)} (h : K.Aperture N x χ) (r : K.Res N) (hu : K.HitTame N u x) :
    K.FieldOK (fun y => χ y • u y) := /-impl-/ by
  intro y
  by_cases hy : K.XNear N x y
  · exact (h.field r y).csmul (hu y hy)
  have hs : K.g.Sym ⊤ (fun y => χ y • u y) y N 1 :=
    Gauge.Sym.zero.congr <| (h.off r hy).mono fun he => he.mono fun z hz => by
      simp only [hz, Pi.zero_apply, zero_smul]
  exact JetMod.of_sym hs r.mod (by dominance only)

theorem drift_zoom (K : Scale) (N : ℋ (ι → ℝ)) (x y : ℋ E) :
    K.g.Drift ⊤ (Axes.zoom N x) y N 1 := /-impl-/ by
  apply Gauge.Drift.pi
  intro i
  simp only [Axes.zoom, map_sub, mul_sub]
  refine Gauge.Drift.sub ?_ (.const _)
  refine Gauge.Drift.of_linear (N i • Axes.coord i) fun j => ?_
  classical
  simp only [smul_apply, Axes.coord_axis, smul_eq_mul, one_mul]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, mul_one]
    exact .refl
  simp only [h, ↓reduceIte, mul_zero]
  exact .zero

/-- A fixed window at resolution is admissible. -/
theorem aperture_zoom (r : K.Res N) (x : ℋ E) (f : (ι → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    K.Aperture N x (f ∘ Axes.zoom N x) := /-impl-/ by
  constructor
  · intro y
    by_cases h : Ev (Axes.zoom N x y ∈ tsupport f)
    · refine (drift_zoom K N x y).smooth ?_ (Gauge.Safe.of_compact hc h)
      exact fun _ _ => hf.contDiffAt
    apply Gauge.Sym.zero.congr
    exact (Ev.not_iff.mpr h).mono fun hy =>
      (notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto (zoom_continuous N x).continuousAt
  · intro y hy
    apply XNear.symm
    apply (xNear_iff r).mpr
    have h : K.g.Safe (tsupport f) (Axes.zoom N x y) :=
      Gauge.Safe.of_compact hc (hy.mono fun h => subset_closure h)
    dominance only [h.dom]

theorem exists_cube_window (ι : Type) [Fintype ι] :
    ∃ f : (ι → ℝ) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ z, ‖z‖ ≤ 1 → f z = 1 := /-impl-/ by
  let b : ContDiffBump (0 : ι → ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  refine ⟨Complex.ofReal ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, fun z hz => ?_⟩
  simp only [Function.comp_apply, b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz),
    Complex.ofReal_one]

/-- Cutoff equal one near a given subset. -/
theorem exists_aperture (r : K.Res N) (s : ℋ (Set E))
    (h : ∀ y : ℋ E, Ev (y ∈ s) → K.XNear N x y) :
    ∃ χ : ℋ (E → ℂ), K.Aperture N x χ ∧ Ev (∀ y ∈ s, χ =ᶠ[nhds y] 1) := /-impl-/ by
  obtain ⟨d, hd, hb⟩ := fit_box r s h
  let a : ℋ ℝ := (1 + |d|)⁻¹
  have ha : K.Mag 0 a := by unfold a; dominance only [hd]
  let M : ℋ (ι → ℝ) := fun i => a * N i
  have ha' : Ev (0 < a) := by evt []; unfold a; positivity
  have r' : K.Res M :=
    (Res.of_mag (N := fun _ => a) (fun _ => ha') (fun _ => 0) (fun _ => ha)).mul r
  have hMN : ∀ i, K.g.Dom (M i) (N i) := fun _ => by unfold M; dominance only [ha]
  have hNM : ∀ i, K.g.Dom (N i) (M i) := fun _ => by unfold M; dominance only [ha]
  obtain ⟨f, hf, hc, he⟩ := exists_cube_window ι
  have hχ := aperture_zoom r' x f hf hc
  refine ⟨_, ⟨fun y => (hχ.sym y).cost hMN, fun hy => (hχ.near hy).mono r' r hNM⟩, ?_⟩
  evt [ha', hb] with hpos hb
  intro y hy
  have hm : ‖Axes.zoom M x y‖ < 1 := by
    have heq : Axes.zoom M x y = a • Axes.zoom N x y :=
      funext fun i => mul_assoc a _ _
    rw [heq, norm_smul, Real.norm_of_nonneg hpos.le]
    apply (inv_mul_lt_iff₀ (by positivity : 0 < 1 + |d|)).mpr
    linarith only [hb y hy, le_abs_self d]
  exact ((zoom_continuous M x).norm.continuousAt.eventually (gt_mem_nhds hm)).mono
    fun _ hz => he _ (le_of_lt hz)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
