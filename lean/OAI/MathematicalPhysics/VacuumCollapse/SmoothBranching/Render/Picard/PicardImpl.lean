module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard.PicardAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderTameMix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.HighMacroAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard.PicardRun
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The nonlinear contraction

For the iteration in V.C and Zb (also Ma2, Xf1). We iterate jointly
on the correction and an auxiliary forcing. Update the parametrix with
the current principal part, and update the forcing by the parametrix
defect and the lower-order nonlinear remainder.

The ball and contraction estimates are in mixed gauges; this permits
restoration while spending regularity for Lipschitz and smooth dependence.
See `Render.PicardRun` for the bookkeeping of levels and passage to the
fixed point with smooth dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Cyl Damping Filter Ultra Set High
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

attribute [local irreducible] GBound Gauge.box

variable {c : Mode} {p k D s a u : ℕ} {K : Set Data} {L : Ctrl →ₗ[ℝ] Ctrl}
  {d : Hy Data} {w : Hy Force} {δ R t : Hy ℝ}

/-! ## Picard step -/

def block (Q : Parametrix) (d : Data) (j : Tensor) (f : Force) : State :=
  (Q d j f, Q.err d j f)

def inhom (d : Data) (w : Force) (x : Ctrl) : State :=
  (0, remainder d x + w)

/-- Apply the parametrix, retaining its defect in the auxiliary
forcing for the next iteration. Then subtract the lower-order
nonlinear remainder and the external forcing. -/
def step (Q : Parametrix) (L : Ctrl →ₗ[ℝ] Ctrl) : Step :=
  fun z => block Q z.1.1 (L z.2.1).1.1 z.2.2 - inhom z.1.1 z.1.2 (L z.2.1)

theorem solves {Q : Parametrix} (d : Data) (w : Force) (z : State)
    (hz : step Q L ((d, w), z) = z) :
    modOp d (L z.1).1.1 z.1 + remainder d (L z.1) + w = 0 := by
  have h : Q d (L z.1).1.1 z.2 - 0 = z.1 := congrArg Prod.fst hz
  have g : z.2 - modOp d (L z.1).1.1 (Q d (L z.1).1.1 z.2) - (remainder d (L z.1) + w) =
      z.2 := congrArg Prod.snd hz
  rw [sub_zero] at h
  rw [h, sub_sub, sub_eq_self] at g
  rw [add_assoc, g]

/-! ## Strong and weaker pairs -/

structure Pair (s a u : ℕ) : Prop where
  base : baseLevel ≤ a
  deck_le : a ≤ deck
  gap : a ≤ u
  top : u ≤ s

theorem Pair.high (e : Pair s a u) : baseLevel ≤ u := e.base.trans e.gap

theorem Level.strong (l : Level c k D s) : Pair s deck s :=
  ⟨base_deck, le_rfl, l.deck_le, le_rfl⟩

theorem Level.weak (l : Level c k D s) {i : ℕ} (hi : i ≤ D) :
    Pair s baseLevel (upper D s (i + 1)) ∧ 20 + upper D s (i + 1) ≤ s := by
  have step := l.step hi
  have le := upper_le (D := D) (s := s) (i := i)
  unfold stride at step
  exact ⟨⟨le_rfl, base_deck, l.base_upper (by omega), upper_le⟩, by omega⟩

theorem base100 (h : baseLevel ≤ a) : (100 : ℝ) ≤ a := by
  exact_mod_cast le_trans (by decide : 100 ≤ 1000000) (large_base.trans h)

theorem base20 (h : baseLevel ≤ a) : (20 : ℝ) ≤ a :=
  le_trans (by norm_num) (base100 h)

theorem X8 [SpaceHAPI] : Drop (stateH c k baseLevel) (ctrlC c 8) :=
  drop_ctrlH_C (le_trans (by norm_num) (base20 le_rfl)) (fun _ => by omega)

/-- The hypotheses when making estimates. -/
structure Scene (c : Mode) (p k D : ℕ) (K : Set Data) (s : ℕ)
    (d : Hy Data) (w : Hy Force) (δ R : Hy ℝ) : Prop
    extends Funded c p k D K s d w δ R where
  setup : Setup c p k K

section GaugeRules

variable {Rel : Hy ℝ → Hy ℝ → Prop} {x : Hy Ctrl} {f : Hy Force}

theorem x_ev : EvValid (XG c k a u δ) :=
  .of_forall (mixG_valid ctrlH_valid ctrlH_valid)

theorem y_ev : EvValid (YG c a u δ) :=
  .of_forall (mixG_valid forceH_valid forceH_valid)

theorem mixed_ev {M : ℝ} : EvValid (mixed c k a u δ M) :=
  filter_all _ => (¡x_ev).prod (mixG_valid (¡y_ev) (¡y_ev))

theorem xj (hx : GBound Rel (XG c k a u δ) x t) :
    GBound Rel (metricMix δ a u) x.1.1 t :=
  hx.map (.of_forall fun _ hx => ⟨hx.1.1.1, hx.2.1.1⟩)

theorem xbase (h : baseLevel ≤ a) (hx : GBound Rel (XG c k a u δ) x t) :
    GBound Rel (stateH c k baseLevel) x t :=
  hx.map (.of_forall fun _ hx => ctrlH_mono (Nat.cast_le.mpr h) hx.1)

theorem Pair.xmix (e : Pair s a u) (hx : GBound Rel (XG c k deck s δ) x t) :
    GBound Rel (XG c k a u δ) x t :=
  hx.map (.of_forall fun _ hx =>
    ⟨ctrlH_mono (Nat.cast_le.mpr e.deck_le) hx.1, ctrlH_mono (Nat.cast_le.mpr e.top) hx.2⟩)

variable [GRel Rel Budget.base]

theorem x_iff (h : Ev (δ ≠ 0)) :
    GBound Rel (XG c k a u δ) x t ↔
      GBound Rel (stateH c k a) x t ∧ GBound Rel (stateH c k u) x (δ⁻¹ * t) :=
  (gbound_mixG ctrlH_valid.evValid ctrlH_valid.evValid).trans
    (and_congr Iff.rfl (ctrlH_valid.evValid.smul_inv_iff h))

theorem y_iff (h : Ev (δ ≠ 0)) :
    GBound Rel (YG c a u δ) f t ↔
      GBound Rel (forceH c a) f t ∧ GBound Rel (forceH c u) f (δ⁻¹ * t) :=
  (gbound_mixG forceH_valid.evValid forceH_valid.evValid).trans
    (and_congr Iff.rfl (forceH_valid.evValid.smul_inv_iff h))

theorem loc_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Hy (V 4 → E)}
    (h : Ev (δ ≠ 0)) :
    GBound Rel (hMix δ a u) g t ↔
      GBound Rel (hLoc a) g t ∧ GBound Rel (hLoc u) g (δ⁻¹ * t) :=
  hMix_iff.trans (and_congr Iff.rfl (hLoc_valid.evValid.smul_inv_iff h))

theorem mixed_mk {M : ℝ} (hx : GBound Rel (XG c k a u δ) x t)
    (hf : GBound Rel (YG c a u δ) f t) :
    GBound Rel (mixed c k a u δ M) (x, f) t := by
  have v : EvValid (mixG M (YG c a u δ) (YG c a u δ)) :=
    filter_all _ => mixG_valid ¡y_ev ¡y_ev
  exact (x_ev.prod_iff v).mpr ⟨hx, (gbound_mixG y_ev y_ev).mpr
    ⟨hf, by simpa only [one_mul] using y_ev.smul (Budget.base.of_bound (.const M)) hf⟩⟩

end GaugeRules

variable {x y : Hy Ctrl} {f f' : Hy Force}
variable (h : Scene c p k D K s d w δ R)

namespace Scene

include h

theorem nz : Ev (δ ≠ 0) := h.pos.mono fun hp => hp.ne'

theorem little : R ≺₀[Budget.base] 1 :=
  (Budget.strict_base.mpr h.smallR).little

theorem mixing (e : Pair s a u) : Mixing δ a u :=
  ⟨base_four e.base, Nat.cast_le.mpr e.gap, by ugrow [h.small]⟩

theorem weighted (e : Pair s a u) : Weighted c p k K d δ a u where
  low := ⟨Nat.cast_le.mpr e.base, by
    have := e.deck_le
    unfold deck at this
    exact_mod_cast (show a ≤ baseLevel + 30 by omega)⟩
  high := ⟨Nat.cast_le.mpr e.gap, Nat.cast_le.mpr (e.top.trans h.level.high)⟩
  near := h.near
  pos := h.pos
  tiny := h.small
  top := (dataC_drop (by have := e.top; rw [Nat.ceil_natCast]; omega)).gbound h.data_high

theorem tune [TransferAPI] [Gas.StabilityAPI] : Ev (Tune c d) :=
  h.setup.tune_near h.near

theorem climate [TransferAPI] : Climate c (gasBudget k) d.1.1 :=
  h.setup.climate_near h.near

theorem w_little : w ≺₀g[YG c deck s δ] R :=
  (gbound_mixG forceH_valid.evValid forceH_valid.evValid).mpr ⟨h.low, h.high⟩

section

variable (hx : x ≲g[XG c k deck s δ] R)
include hx

theorem tiny_j (e : Pair s a u) : x.1.1 ≺₀g[metricMix δ a u] 1 :=
  (xj (e.xmix hx)).trans_rel h.little

theorem tiny_j0 : x.1.1 ≺₀g[metricH baseLevel] 1 :=
  ((xbase base_deck hx).trans_rel h.little).map (.of_forall fun _ h => h.1.1)

theorem tiny_top (hg : c.gas = true) : x ≺₀g[stateH c k s] 1 :=
  ((x_iff h.nz).mp hx).2.trans_rel (by ugrow [h.gas hg])

variable [SpaceHAPI]

theorem tiny8 : x ≺₀g[ctrlC c 8] 1 :=
  (X8.gbound (xbase base_deck hx)).trans_rel h.little

theorem climate_add [TransferAPI] : Climate c (gasBudget k) (d.1.1 + x.1.1) :=
  h.climate.add_tiny
    (((ctrlC_drop (by decide : 2 ≤ 8)).gbound (h.tiny8 hx)).map (.of_forall fun _ h => h.1.1))

theorem harmony [TransferAPI] [Gas.StabilityAPI] : Ev (Harmony c (d.1 + x.1)) :=
  (h.climate_add hx).harmony (by have := h.setup.le_budget; omega)
    (filter_all _ =>
      seedC_solid.valid.add_mem (mem_dataC.mp (¡(h.tune)).mem).1
        (mem_ctrlC.mp ¡((h.tiny8 hx).mem)).1)

end

theorem post_mix [SpaceHAPI] (l : Post c k L) (e : Pair s a u)
    (hx : x ≲g[XG c k a u δ] t) :
    L x ≲g[XG c k a u δ] t :=
  let hs := e.top.trans h.level.high
  let hx' := (x_iff h.nz).mp hx
  (x_iff h.nz).mpr ⟨l.gbound e.base (e.gap.trans hs) hx'.1, l.gbound e.high hs hx'.2⟩

end Scene

/-! ## The lower-order remainder

After updating the principal part there are no second derivatives
of the increment in this error. Use two-level composition estimates
for the local terms and the unweighted estimates (at each of the two
levels) for the gas remainder.
-/

section Local

open Gravity WJ
local notation "G" => EAlg.Ten ℝ

def first (d : Data) (x : Ctrl) : Tensor :=
  puncture fun v => error (rj2 d.1.1 v) (rj1 x.1.1 v)

def second (d : Data) (x : Ctrl) : VField :=
  puncture fun v => dError (rj1 d.1.1 v) (d.2.1 v) (rj1 x.1.1 v) (x.2.1 v)

theorem remainder_eq {d : Data} (hd : Tune c d) {x : Ctrl} (hx : (ctrlC c 8).mem x) :
    remainder d x = (first d x - Gas.err d.1 x.1, second d x) := by
  have dmem := mem_dataC.mp hd.mem
  have xmem := mem_ctrlC.mp hx
  unfold remainder modOp incOp linOp
  apply Prod.ext
  · simp only [stressOp, stressLin, Prod.fst_add, Prod.fst_sub]
    rw [grav_split hd.harmony.good
      (cd_metric dmem.1 (by decide)) (cd_metric xmem.1 (by decide))]
    unfold Gas.err first
    abel
  · simp only [Prod.snd_sub, Prod.snd_add]
    rw [divert_split (cd_metric dmem.1 (by decide)) (cd_of_mem (mem_capG.mp dmem.2.1).2 (by decide))
      (cd_metric xmem.1 (by decide)) (cd_of_mem (mem_capG.mp xmem.2.1).2 (by decide))]
    unfold second
    abel

def away (C : ℝ) : Set G := {g | 1 ≤ C * |(EAlg.mat g).det|}

theorem closed_away (C : ℝ) : IsClosed (away C) :=
  isClosed_le continuous_const (continuous_const.mul EAlg.mat.continuous.matrix_det.abs)

theorem det_away {C : ℝ} {g : G} (hg : g ∈ away C) : (EAlg.mat g).det ≠ 0 := by
  intro hz
  change 1 ≤ C * |(EAlg.mat g).det| at hg
  rw [hz, abs_zero, mul_zero] at hg
  exact not_le_of_gt one_pos hg

theorem modeled_away {g : Hy Tensor} (hg : Modeled Base g) :
    ∀ᶠ C in atTop, Ev (∀ v, v ≠ 0 → g v ∈ away C) := by
  obtain ⟨C, _, hb⟩ := det_bound_modeled hg
  exact (eventually_ge_atTop C).mono fun _ h =>
    hb.mono fun hb v hv => (hb v hv).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

section

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem vertical_zero {P : E × F → H} {z : E}
    (hd : DifferentiableAt ℝ P (z, 0))
    (hz : fderiv ℝ (fun v => P (z, v)) 0 = 0)
    (x y : F) :
    fderiv ℝ P (z, 0) ((z, x) - (z, y)) = 0 := by
  have h := (hd.hasFDerivAt.comp (g := P) (f := fun v => (z, v)) (0 : F)
    ((hasFDerivAt_const z (0 : F)).prodMk (hasFDerivAt_id _))).fderiv
  have he : (z, x) - (z, y) = (0, x - y) := Prod.ext (sub_self z) rfl
  rw [he]
  exact DFunLike.congr_fun (h.symm.trans hz) (x - y)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
  [DilationAPI] [Micro.MoserAPI] [Micro.TorBoxAPI]

-- A local formula using a base jet z and increment slots f.
-- Its domain is cut out by two metric determinants.

theorem local_error
    (P : E × F → H) (m : E → G) (j : F → G)
    (hm : Continuous m) (hj : Continuous j) (hj0 : j 0 = 0)
    (hP : ∀ z f, (EAlg.mat (m z)).det ≠ 0 →
      (EAlg.mat (m z + j f)).det ≠ 0 → ContDiffAt ℝ ∞ P (z, f))
    (hv : ∀ z, (EAlg.mat (m z)).det ≠ 0 → fderiv ℝ (fun f => P (z, f)) 0 = 0)
    {a u : ℝ} (e : Mixing δ a u)
    {z : Hy (V 4 → E)} {f g : Hy (V 4 → F)}
    (hz : z ≲g[hMix δ a u] 1)
    (hf : f ≺₀g[hMix δ a u] 1) (hg : g ≺₀g[hMix δ a u] 1)
    (hd : f - g ≲g[hMix δ a u] t)

    (h0 : Modeled Base (fun v => m (z v)))
    (h1 : Modeled Base (fun v => m (z v) + j (f v)))
    (h2 : Modeled Base (fun v => m (z v) + j (g v))) :
    puncture (fun v => P (z v, f v)) - puncture (fun v => P (z v, g v))
      ≺₀g[hMix δ a u] t := by
  obtain ⟨C, h0', h1', h2'⟩ := ((modeled_away h0).and
    ((modeled_away h1).and (modeled_away h2))).exists
  let S := (fun v : E × F => m v.1) ⁻¹' away C ∩
    (fun v : E × F => m v.1 + j v.2) ⁻¹' away C
  have cs : IsClosed S :=
    ((closed_away C).preimage (hm.comp continuous_fst)).inter
      ((closed_away C).preimage ((hm.comp continuous_fst).add (hj.comp continuous_snd)))
  have cd : ∀ v ∈ S, ContDiffAt ℝ ∞ P v :=
    fun v h => hP v.1 v.2 (det_away h.1) (det_away h.2)
  have zS : Ev (∀ v, v ≠ 0 → (z v, 0) ∈ S) := by
    filter_upwards [h0'] with _ h v hv
    exact ⟨h v hv, show m (z v) + j 0 ∈ away C by rw [hj0, add_zero]; exact h v hv⟩
  have tz : z - z ≺₀g[hMix δ a u] 1 := by simp only [sub_self]; exact (hMix_ev ..).zero
  have zz : z - z ≲g[hMix δ a u] t := by simp only [sub_self]; exact (hMix_ev ..).zero
  have hf' : f - 0 ≺₀g[hMix δ a u] 1 := by simpa only [sub_zero] using hf
  have hg' : g - 0 ≺₀g[hMix δ a u] 1 := by simpa only [sub_zero] using hg
  refine ((hz.mix_prod (hMix_ev (E := F) ..).zero).mix_comp_cancel
    (x := fun v => (z v, f v)) (y := fun v => (z v, g v))
    (tz.mix_prod hf') (tz.mix_prod hg') (zz.mix_prod hd) e cs
    (fun v h => (cd v h).of_le (WithTop.coe_le_coe.mpr le_top))
    zS (filter_all _ => fun v hn => ⟨(¡h0') v hn, (¡h1') v hn⟩)
    (filter_all _ => fun v hn => ⟨(¡h0') v hn, (¡h2') v hn⟩)
    (zS.mono fun h v hn => vertical_zero
      ((cd _ (h v hn)).differentiableAt (by simp))
      (hv _ (det_away (h v hn).1)) _ _)).congr ?_
  filter_upwards [hf.mix_low.loc_at_zero, hg.mix_low.loc_at_zero] with _ hf hg
  funext v
  rw [Pi.sub_apply]
  rcases eq_or_ne v 0 with rfl|hn
  · simp [hf, hg]
  · rw [puncture_eq _ hn, puncture_eq _ hn]

end

theorem data_jet [SpaceHAPI] {m : ℕ} (hm : baseLevel ≤ m)
    (hd : d ≲g[dataC c (m + 2)] 1) :
    rj2 d.1.1 ≲g[hLoc m] 1 ∧ d.2.1 ≲g[hLoc m] 1 := by
  constructor
  · have jop : ((cdGauge (m + 2)).op (cdGauge m)).mem (rj2 (E := G)) :=
      let ⟨C, hC, hj⟩ := rj2_bound (E := G) m
      ⟨C, hC.le, fun _ _ h => hj h⟩
    have v : d.1.1 ≲g[cdGauge (m + 2)] 1 :=
      hd.map (.of_forall fun _ h => h.1.1)
    have hj := (((cdGauge_valid _).op (cdGauge_valid _)).bound_const jop).apply v
    simp only [one_mul] at hj
    exact (drop_cd_hLoc (base_four hm) le_rfl).gbound hj
  · apply (drop_cd_hLoc (base_four hm) (Nat.cast_le.mpr (Nat.le_add_right m 2))).gbound
    exact hd.map (.of_forall fun _ h => h.2.1.2)

theorem x_jet [SpaceHAPI] [DilationAPI] (ha : baseLevel ≤ a)
    (hx : x ≲g[XG c k a u δ] t) :
    rj1 x.1.1 ≲g[hMix δ a u] t := by
  have hc : Ev (IsCd 1 x.1.1) :=
    (X8.gbound (xbase ha hx)).mem.mono fun hm => cd_metric (mem_ctrlC.mp hm).1 (by decide)
  have hj := xj hx
  have hj0 : x.1.1 ≲g[hMix δ a u] t :=
    hj.mix_of_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
  have hj1 : (fun v i => rpd i x.1.1 v) ≲g[hMix δ a u] t :=
    GBound.mix_pi (fun i => by simpa only [add_sub_cancel_right] using hj.mix_rpd hc i)
  exact (hj0.mix_prod hj1).congr (.of_forall (funext fun _ => (rj1_eq ..).symm))

theorem x_stress (hx : x ≲g[XG c k a u δ] t) :
    x.2.1 ≲g[hMix δ a u] t :=
  hx.map (.of_forall fun _ h => ⟨h.1.2.1.2, h.2.2.1.2⟩)

namespace Scene

include h
variable [SpaceHAPI]

theorem jet (e : Pair s a u) :
    rj2 d.1.1 ≲g[hMix δ a u] 1 ∧ d.2.1 ≲g[hMix δ a u] 1 := by
  have low : a + 2 ≤ baseReg c k := by
    have := h.setup.le_baseReg
    have := e.deck_le
    unfold deck at *
    omega
  have high : u + 2 ≤ 3000 + s := by have := e.top; omega
  have l := data_jet e.base ((dataC_drop low).gbound h.near.bound)
  have m := data_jet e.high ((dataC_drop high).gbound h.data_high.bound)
  exact ⟨hMix_iff.mpr ⟨l.1, m.1.congr (.of_forall (rj2_linear.smul ..))⟩,
    hMix_iff.mpr ⟨l.2, m.2⟩⟩

theorem cd_x (hx : x ≲g[XG c k deck s δ] R) : Ev (IsCd 1 x.1.1) :=
  (h.tiny8 hx).mem.mono fun hm => cd_metric (mem_ctrlC.mp hm).1 (by decide)

variable [DilationAPI] [TransferAPI] [Micro.MoserAPI] [Micro.TorBoxAPI]

attribute [local irreducible] error dError

theorem grav_error (e : Pair s a u)
    (hx : x ≲g[XG c k deck s δ] R)
    (hy : y ≲g[XG c k deck s δ] R)
    (hd : x - y ≲g[XG c k a u δ] t) :
    first d x - first d y ≺₀g[hMix δ a u] t ∧
    second d x - second d y ≺₀g[hMix δ a u] t := by
  have b := h.jet e
  have c0 := h.climate.base
  have cx := (h.climate_add hx).base
  have cy := (h.climate_add hy).base
  have mx := e.xmix hx
  have my := e.xmix hy
  have jx := (x_jet e.base mx).trans_rel h.little
  have jy := (x_jet e.base my).trans_rel h.little
  have jd : rj1 x.1.1 - rj1 y.1.1 ≲g[hMix δ a u] t :=
    (x_jet e.base hd).congr (filter_all _ => rj1_linear.sub ¡(h.cd_x hx) ¡(h.cd_x hy))
  constructor
  · exact local_error (fun z : Jet2 G × Jet1 G => error z.1 z.2)
      (fun z => z.1.1) Prod.fst continuous_fst.fst continuous_fst rfl
      (fun z v => error_cd (x := (z, v)) (g := Prod.fst) (h := Prod.snd)
        contDiffAt_fst contDiffAt_snd)
      (fun z => fderiv_error (g := z))
      (h.mixing e) b.1 jx jy jd c0 cx cy
  · have dg : rj1 d.1.1 ≲g[hMix δ a u] 1 := b.1.mix_clm (.fst ..)
    exact local_error
      (fun z : (Jet1 G × G) × (Jet1 G × G) => dError z.1.1 z.1.2 z.2.1 z.2.2)
      (fun z => z.1.1) (fun z => z.1.1) continuous_fst.fst continuous_fst.fst rfl
      (fun z v => dError_cd (x := (z, v))
        (g := fun z => z.1.1) (s := fun z => z.1.2) (h := fun z => z.2.1) (t := fun z => z.2.2)
        contDiffAt_fst.fst contDiffAt_fst.snd
        contDiffAt_snd.fst contDiffAt_snd.snd)
      (fun z h => fderiv_dError (g := z.1) h z.2)
      (h.mixing e) (dg.mix_prod b.2)
      (jx.mix_prod ((x_stress mx).trans_rel h.little))
      (jy.mix_prod ((x_stress my).trans_rel h.little)) (jd.mix_prod (x_stress hd)) c0 cx cy

end Scene

end Local

theorem xsrc {Rel : Hy ℝ → Hy ℝ → Prop} (hu : u ≤ k)
    (hx : GBound Rel (stateH c k u) x t) : GBound Rel (Gas.srcH u) x.1 t :=
  hx.map (.of_forall fun _ h =>
    ⟨h.1.1, Gas.PhaseBall.of_le h.1.2.2 (by rw [Nat.ceil_natCast]; omega)⟩)

theorem xplus (hu : 20 + u ≤ s) (hs : s ≤ k)
    (hx : x ≺₀g[stateH c k s] 1) : x.1 ≺₀g[Gas.srcHPlus u] 1 :=
  hx.map (.of_forall fun _ h =>
    ⟨hLoc_mono (by exact_mod_cast (show u + 21 ≤ s + 1 by omega)) h.1.1,
      Gas.PhaseBall.of_le h.1.2.2 (by rw [Nat.ceil_natCast]; omega)⟩)

namespace Scene

include h
variable [TransferAPI] [Gas.StabilityAPI] [SpaceHAPI]

theorem gas_vac (hg : c.gas = false) (hx : x ≲g[XG c k deck s δ] R) :
    Ev (Gas.err d.1 x.1 = 0) := by
  filter_upwards [h.tune, (h.tiny8 hx).mem] with _ hd hx
  rw [seedC_eq_vac hg hd.harmony.mem, seedC_eq_vac hg (mem_ctrlC.mp hx).1]
  simp [Gas.err]

variable [Gas.SmoothingAPI]

theorem gas_error (hu : baseLevel ≤ u) (hs : u ≤ s)
    (hx : x ≲g[XG c k deck s δ] R)
    (hy : y ≲g[XG c k deck s δ] R)
    (hd : x - y ≲g[stateH c k u] t)
    (hgap : 20 + u ≤ s ∨ Ev (y = 0)) :
    Gas.err d.1 x.1 - Gas.err d.1 y.1 ≺₀g[hLoc u] t := by
  cases hg : c.gas
  · apply hLoc_valid.evValid.zero.congr
    filter_upwards [h.gas_vac hg hx, h.gas_vac hg hy] with _ hx hy
    rw [hx, hy, sub_self]
  have hk := hs.trans h.level.high
  have gate : Gas.SobGate u d.1 :=
    .of_higher (by positivity) (h.climate.gentle hg)
      (seedC_srcG.gbound
        ((h.toTicket.data_bound_gas hg).map (.of_forall fun _ h => h.1)))
      (gasBudget_mono (by simpa using hk))
      (by rw [Nat.ceil_natCast]; omega)
  have xt := h.tiny_top hx hg
  rcases hgap with hgap | hy0
  · exact gate.err_diff (base100 hu) (xplus hgap h.level.high xt)
      (xplus hgap h.level.high (h.tiny_top hy hg)) (xsrc hk hd)
  · have xu := (ctrlH_drop (Nat.cast_le.mpr hs)).gbound xt
    have hd' : x ≲g[stateH c k u] t := by
      refine hd.congr ?_
      filter_upwards [hy0] with _ hy
      rw [hy, sub_zero]
    refine (gate.err_little (base100 hu) (xsrc hk xu) (xsrc hk hd')).congr ?_
    filter_upwards [hy0, h.tune] with _ hy tune
    simp only [hy, Gas.err, Prod.fst_zero, tune.harmony.gas_linear.zero, add_zero,
      sub_self, sub_zero]

end Scene

theorem force_parts {f : Hy Force}
    (hf : f.1 ≺₀g[hLoc a] t) (hg : f.2 ≺₀g[hLoc a] t) (hc : Ev (Cap c.α f.2)) :
    f ≺₀g[forceH c a] t :=
  (hLoc_valid.evValid.prod_iff (capG_valid hLoc_valid).evValid).mpr
    ⟨hf, gbound_restrict.mpr ⟨hc, hg.loc_of_le (sub_le_self _ zero_le_one)⟩⟩

namespace Scene

include h
variable [TransferAPI] [Gas.StabilityAPI] [SpaceHAPI]
  [Gas.SmoothingAPI] [DilationAPI] [Micro.MoserAPI] [Micro.TorBoxAPI]

theorem rem_diff (e : Pair s a u)
    (hx : x ≲g[XG c k deck s δ] R)
    (hy : y ≲g[XG c k deck s δ] R)
    (hd : x - y ≲g[XG c k a u δ] t)
    (hgap : 20 + u ≤ s ∨ Ev (y = 0)) :
    remainder d x - remainder d y ≺₀g[YG c a u δ] t := by
  obtain ⟨dl, du⟩ := (x_iff h.nz).mp hd
  have gas := (loc_iff (a := a) (u := u) h.nz).mpr
    ⟨h.gas_error e.base (e.gap.trans e.top) hx hy dl
        (hgap.imp_left fun h => (Nat.add_le_add_left e.gap 20).trans h),
      h.gas_error e.high e.top hx hy du hgap⟩
  obtain ⟨b, c'⟩ := h.grav_error e hx hy hd
  have xm := (h.tiny8 hx).mem
  have ym := (h.tiny8 hy).mem
  let g : Hy Force := remainder d x - remainder d y
  have fg : g.1 ≺₀g[hMix δ a u] t := by
    apply ((hMix_ev ..).sub b gas).congr
    filter_upwards [h.tune, xm, ym] with _ tune xm ym
    dsimp only [g]
    rw [remainder_eq tune xm, remainder_eq tune ym, Prod.fst_sub, sub_sub_sub_comm]
  have sg : g.2 ≺₀g[hMix δ a u] t := by
    apply c'.congr
    filter_upwards [h.tune, xm, ym] with _ tune xm ym
    dsimp only [g]
    rw [remainder_eq tune xm, remainder_eq tune ym]
    rfl
  have cap : Ev (Cap c.α g.2) := by
    filter_upwards [h.tune, xm, ym] with _ tune xm ym
    have dc := cap_of_dataC tune.mem
    exact (cap_remainder dc (cap_of_ctrlC xm)).sub (cap_remainder dc (cap_of_ctrlC ym))
  obtain ⟨l, hi⟩ := (loc_iff h.nz).mp fg
  obtain ⟨l', hi'⟩ := (loc_iff h.nz).mp sg
  exact (y_iff h.nz).mpr ⟨force_parts l l' cap, force_parts hi hi' cap⟩

theorem rem_strong (hx : x ≲g[XG c k deck s δ] R) :
    remainder d x ≺₀g[YG c deck s δ] R := by
  apply (h.rem_diff h.level.strong hx x_ev.zero (by simpa only [sub_zero] using hx)
    (.inr (.of_forall rfl))).congr
  filter_upwards [h.tune] with _ tune
  rw [tune.remainder_zero, sub_zero]

end Scene

/-! ## Calibrating the two components of the state

Charge the auxiliary forcing more by a sufficiently large factor `M`.
We only need this factor to work locally. -/

def targets (k : ℕ) : Finset ℝ := (Finset.Iic k).image Nat.cast

abbrev Law (c : Mode) (p k : ℕ) (K : Set Data) (Q : Parametrix) :=
  ParametrixLaw c p k K (targets k) (1 / 4) Q

theorem target (ha : a ≤ k) : (a : ℝ) ∈ targets k :=
  Finset.mem_image.mpr ⟨a, Finset.mem_Iic.mpr ha, rfl⟩

variable {M : ℝ} {Q : Parametrix} (q : Law c p k K Q)

/-- The cost of the parametrix is at most `M/4`, at relevant arguments. -/
structure Calibrated (c : Mode) (k : ℕ) (d : Hy Data) (R : Hy ℝ) (M : ℝ)
    (Q : Parametrix) : Prop where
  weight : 1 ≤ M
  bound {a : ℕ} (ha : a ∈ Icc baseLevel k)
      {j : Hy Tensor} (hj : j ≲g[metricH baseLevel] R) :
    Ev (∀ f r, forceH c a f r → stateH c k a (Q d j f) (M / 4 * r))

theorem tiny_ball {E : Type} [AddCommGroup E] [Module ℝ E]
    {v : Gauge E} {z : Hy E} (hv : v.Valid)
    (hz : z ≺₀g[v] t) (ht : Ev (0 ≤ t)) :
    Ev (v z t) := by
  filter_upwards [ht, hv.evValid.little_iff.mp hz 1 one_pos] with _ ht h
  rwa [one_mul, abs_of_nonneg ht] at h

include h q in
theorem calibrate_level (ha : baseLevel ≤ a) :
    ∀ᶠ M in atTop, Ev (∀ d' j,
      dataC c (baseReg c k) (d' - d) R → metricH baseLevel j (Real.sqrt R) →
      ∀ f r, forceH c a f r → stateH c k a (Q d' j f) (M / 4 * r)) := by
  let S : Hy (Data × Tensor × Force × ℝ → Prop) :=
    fun z => dataC c (baseReg c k) (z.1 - d) R ∧ metricH baseLevel z.2.1 (Real.sqrt R) ∧
      forceH c a z.2.2.1 z.2.2.2
  let P (C : ℝ) (z : Data × Tensor × Force × ℝ) :=
    stateH c k a (Q z.1 z.2.1 z.2.2.1) (C * z.2.2.2)
  have unif : ∃ C : ℝ, 0 < C ∧ Ev (∀ z, S z → P C z) := by
    apply uniform_constant
    intro z
    by_cases hz : Ev (S z)
    swap
    · exact ⟨0, (ev_not.mpr hz).mono fun h _ _ hz => (h hz).elim⟩
    have hd' := h.near.perturb dataC_solid
      ((GBound.of_ball (hz.mono (fun hz => hz.1))).trans_rel h.little)
    have hj : z.2.1 ≺₀g[metricH baseLevel] 1 :=
      (GBound.of_ball (hz.mono (fun hz => hz.2.1))).trans_rel (by ugrow [h.smallR])
    obtain ⟨C, _, hC⟩ := ctrlH_valid.evValid.bound_iff.mp
      (q.bound hd' hj (30 + k) (base20 ha) (.of_ball (hz.mono (fun hz => hz.2.2))))
    refine ⟨C, ?_⟩
    filter_upwards [hC] with _ hC M hM hz
    have hr := forceH_valid.nonneg hz.2.2
    rw [abs_of_nonneg hr] at hC
    exact ctrlH_valid.mono hC (mul_le_mul_of_nonneg_right hM hr)
  obtain ⟨C, _, hu⟩ := unif
  filter_upwards [eventually_ge_atTop (4 * C)] with M hM
  filter_upwards [hu] with _ hu d' j hd hj f r hf
  exact ctrlH_valid.mono (hu (d', j, f, r) ⟨hd, hj, hf⟩)
    (mul_le_mul_of_nonneg_right (by linarith only [hM]) (forceH_valid.nonneg hf))

include h q in
theorem calibrate :
    ∃ M, 1 ≤ M ∧ ∀ z : Hy Input, z - (d, w) ≺₀g[domG c s] R →
      Calibrated c k z.1 R M Q := by
  obtain ⟨M, hm, hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((finite_Icc baseLevel k).eventually_all.mpr (fun a ha => calibrate_level h q ha.1))).exists
  refine ⟨M, hm, fun z hz => ⟨hm, fun {a} ha {j} hj => ?_⟩⟩
  have hd : z.1 - d ≺₀g[dataC c (baseReg c k)] R :=
    (dataC_drop h.level.reg).gbound (hz.map (.of_forall fun _ h => h.1))
  have hj' : j ≺₀g[metricH baseLevel] Real.sqrt R :=
    hj.trans_rel (by ugrow [h.smallR, h.posR])
  exact filter_all _ => (¡(hb a ha)) _ _
    ¡(tiny_ball dataC_solid.valid hd (h.posR.mono fun h => h.le))
    ¡(tiny_ball hLoc_valid hj' (.of_forall (Real.sqrt_nonneg _)))

include h q in
theorem block_ball [SpaceHAPI] (cal : Calibrated c k d R M Q) (e : Pair s a u)
    (hx : x ≲g[XG c k deck s δ] R) (hf : Ev (YG c a u δ f (t / M))) :
    Ev (mixed c k a u δ M (block Q d x.1.1 f) (t / 4)) := by
  have hi := e.top.trans h.level.high
  have lo := e.gap.trans hi
  have jb : x.1.1 ≲g[metricH baseLevel] R :=
    (xbase base_deck hx).map (.of_forall fun _ h => h.1.1)
  have c' := q.contract (h.weighted e) (target lo) (target hi) (h.tiny_j hx e)
  filter_upwards [cal.bound ⟨e.base, lo⟩ jb, cal.bound ⟨e.high, hi⟩ jb, c', hf]
    with _ l v c' hf
  rw [mixed_ball e.base e.gap cal.weight]
  have hm := one_pos.trans_le cal.weight
  constructor
  · have hi' := v _ _ hf.2
    rw [map_smul] at hi'
    rw [show t / 4 = M / 4 * (t / M) by field_simp]
    exact ⟨l _ _ hf.1, hi'⟩
  · rw [show t / 4 / M = 1 / 4 * (t / M) by ring]
    exact c' hf

/-! ## Lipschitz dependence of the linear block

In the weaker pairs the parametrix argument variation is a small
Lipschitz term. Here the strong norm bounds let us spend derivatives
both on that variation and on evaluating the defect.
-/

namespace Scene

include h q

theorem q_strong (hx : x ≲g[XG c k deck s δ] R) (hf : f ≲g[YG c deck s δ] R) :
    Q d x.1.1 f ≲g[XG c k deck s δ] R :=
  let hj := h.tiny_j0 hx
  let hf' := (y_iff h.nz).mp hf
  (x_iff h.nz).mpr ⟨q.bound h.near hj _ (base20 base_deck) hf'.1,
    q.bound h.near hj _ (base20 h.level.base) hf'.2⟩

theorem block_lip [SpaceHAPI] [TransferAPI] [Gas.StabilityAPI] [MacroAPI]
    (e : Pair s baseLevel u) (gap : 20 + u ≤ s)
    (hx : x ≲g[XG c k deck s δ] R) (hy : y ≲g[XG c k deck s δ] R)
    (hd : x - y ≲g[XG c k baseLevel u δ] t)
    (hf : f ≲g[YG c deck s δ] R) :
    block Q d x.1.1 f - block Q d y.1.1 f ≺₀g[mixed c k baseLevel u δ M] t := by
  have low := h.tiny_j0 hx
  have low' := h.tiny_j0 hy
  have dj := xj hd
  have dj0 : x.1.1 - y.1.1 ≲g[metricH baseLevel] t :=
    dj.map (.of_forall fun _ h => h.1)
  let b : ℝ := baseLevel
  let v : ℝ := u
  have bl : b ≤ b + 1 := le_add_of_nonneg_right zero_le_one
  have vl : v ≤ v + 1 := le_add_of_nonneg_right zero_le_one
  have bh : b + 1 + 1 ≤ deck := by
    dsimp only [b]
    exact_mod_cast (show baseLevel + 1 + 1 ≤ deck by unfold deck; omega)
  have vh : v + 1 + 1 ≤ s := by
    dsimp only [v]
    exact_mod_cast (show u + 1 + 1 ≤ s by omega)
  -- Variation of Q, at the level one higher in preparation for modOp.
  have qx := h.q_strong q hx hf
  have qy := h.q_strong q hy hf
  have qy' : Q d y.1.1 f ≲g[ctrlMix c (30 + k) δ (b + 1) (v + 1)] R :=
    qy.map (.of_forall fun _ hb =>
      ⟨ctrlH_mono ((le_add_of_nonneg_right zero_le_one).trans bh) hb.1,
       ctrlH_mono ((le_add_of_nonneg_right zero_le_one).trans vh) hb.2⟩)
  have dq : Q d x.1.1 f - Q d y.1.1 f ≲g[ctrlMix c (30 + k) δ (b + 1) (v + 1)] (t * R) := by
    obtain ⟨fl, fh⟩ := (gbound_mixG forceH_valid.evValid forceH_valid.evValid).mp hf
    refine (gbound_mixG ctrlH_valid.evValid ctrlH_valid.evValid).mpr ⟨?_, ?_⟩
    · exact q.lip h.near low low' dj0 _ ((base20 le_rfl).trans bl)
        ((forceH_drop bh).gbound fl)
    · simpa only [map_smul, smul_sub] using
        q.lip h.near low low' dj0 (30 + k) ((base20 e.high).trans vl)
          ((forceH_drop vh).gbound fh)
  -- Push through modOp.
  have w := h.weighted e
  have j := h.tiny_j hx e
  have mx := MacroAPI.mod_bound h.setup w j dq
  have my := MacroAPI.mod_lip h.setup w j (h.tiny_j hy e) dj qy'
  have dy : Q.err d x.1.1 f - Q.err d y.1.1 f ≲g[YG c baseLevel u δ] (t * R) := by
    apply (y_ev.neg (y_ev.add mx my)).congr
    filter_upwards [h.tune, (h.tiny8 qx).mem, (h.tiny8 qy).mem] with _ tune qx qy
    rw [(tune.modOp_linear _).sub qx qy, sub_add_sub_cancel]
    unfold Parametrix.err
    abel
  exact (mixed_mk (dq.map (.of_forall fun _ h =>
    ⟨ctrlH_mono bl h.1, ctrlH_mono vl h.2⟩)) dy).trans_rel (by ugrow [h.smallR])

theorem block_sub [SpaceHAPI] [TransferAPI] [Gas.StabilityAPI]
    (hx : x ≲g[XG c k deck s δ] R) (hf : f ≲g[YG c deck s δ] R)
    (hg : f' ≲g[YG c deck s δ] R) :
    Ev (block Q d x.1.1 (f - f') = block Q d x.1.1 f - block Q d x.1.1 f') := by
  filter_upwards [h.tune, (h.tiny8 (h.q_strong q hx hf)).mem,
    (h.tiny8 (h.q_strong q hx hg)).mem] with _ tune mx my
  unfold block Parametrix.err
  rw [map_sub, (tune.modOp_linear _).sub mx my, sub_sub_sub_comm f f']
  rfl

end Scene

/-! ## Smooth dependence of one Picard step

This uses only crude, lossy regularity estimates.
-/

theorem output {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q q' : Gauge F} {g : E → F} {z : E}
    (hg : p.SmoothNear q D g z) (hd : Drop q q') :
    p.SmoothNear q' D g z :=
  hg.change_tgt hd.tgt hd.op

theorem feed {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {p : Gauge E} {q : Gauge F} {r : Gauge G}
    {v : E → F} {g : F → G} {z : E}
    (hd : 1 ≤ D) (hv : p.SmoothNear q D v z) (hg : q.SmoothNear r D g (v z)) :
    p.SmoothNear r D (fun z => g (v z)) z :=
  hg.comp hv hd

variable (l : Post c k L)

include h q l in
theorem Scene.smooth [SpaceHAPI] [SystemAPI] [TransferAPI]
    (hd : 1 ≤ D) {r : ℕ} (bu : baseLevel ≤ u) (gap : stride D + u ≤ r) (rs : r ≤ s)
    {b : Hy Ctrl} (hb : b ≲g[XG c k deck s δ] R)
    (hf : f ≲g[YG c deck s δ] R) :
    Ev (((domG c s).prod (plain c k r)).SmoothNear
      (plain c k u) D (step Q L) ((d, w), b, f)) := by
  -- Need output at level u. So evaluate the system on C^n,
  -- taking Q at a higher level m so its output can feed modOp.
  let n := 10 + u + D
  let m := 4 + n
  unfold stride at gap
  have um : u ≤ m := by omega
  have mr : m ≤ r := by omega
  have rk := rs.trans h.level.high
  have ur := um.trans mr
  have br := bu.trans ur
  have out := drop_forceC_H (c := c) (base_five bu) (k := u) le_rfl
  have y := forceH_drop (c := c)
    (show (m : ℝ) + D ≤ r from by exact_mod_cast (show m + D ≤ r by omega))
  have xc : Drop (stateH c k m) (ctrlC c n) :=
    drop_ctrlH_C (by exact_mod_cast (show n + 4 ≤ m by omega)) (fun _ => by omega)
  have xr : Drop (stateH c k s) (stateH c k r) := ctrlH_drop (Nat.cast_le.mpr rs)
  have xrc := (ctrlH_drop (Nat.cast_le.mpr mr)).trans xc
  have dc : Drop (dataC c (3000 + s)) (dataC c n) := dataC_drop (by omega)
  have reg : n ≤ gasBudget k := le_trans (by omega) (le_gasBudget k)

  let x : Hy Ctrl := L b
  have hx : x ≲g[XG c k deck s δ] R := h.post_mix l h.level.strong hb
  have xc_s (v : Hy Ctrl) (hv : v ≲g[XG c k deck s δ] R) : Ev ((ctrlC c n).mem v) :=
    ((xr.trans xrc).gbound ((x_iff h.nz).mp hv).2).mem
  have cx := xc_s x hx
  have cm := h.climate.drop reg
  have cm' := (h.climate_add hx).drop reg
  have dm := h.mem_data.mono dc.mem
  have nq := q.smooth h.near (h.tiny_j0 hx) (30 + k) D (base20 (bu.trans um))
  have nr := SystemAPI.smooth_remainder le_rfl cm cm' dm cx
  have nm := SystemAPI.smooth_modOp le_rfl cm cm'.base dm
    (cx.mono fun h => (mem_seedC.mp (mem_ctrlC.mp h).1).1)
    (xc_s _ (h.q_strong q hx hf))

  have bm := (xr.gbound ((x_iff h.nz).mp hb).2).mem
  have fm := ((forceH_drop (Nat.cast_le.mpr rs)).gbound ((y_iff h.nz).mp hf).2).mem
  have pv : (plain c k r).Valid := ctrlH_valid.prod forceH_valid
  have gv : (domG c s).Valid := domG_valid h.level.base
  filter_upwards [bm, fm, h.toTicket.mem, nq, nr, nm] with _ bm fm gm nq nr nm
  have I := Gauge.SmoothNear.id (d := D) (x := ((d, w), b, f)) (gv.prod pv)
    ((mem_prod gv pv).mpr ⟨gm, (mem_prod ctrlH_valid forceH_valid).mpr ⟨bm, fm⟩⟩)
  have dat := (I.fst gv).fst dataC_solid.valid
  have wout := output ((I.fst gv).snd forceH_valid)
    (forceH_drop (Nat.cast_le.mpr (ur.trans rs)))
  have X := ((I.snd pv).fst ctrlH_valid).map ctrlH_valid L (l.op br rk)
  have F := (I.snd pv).snd forceH_valid
  have Xc := output X xrc
  have Jc := (Xc.fst seedC_solid.valid).fst (cdGauge_valid _)
  have J := ((output X (ctrlH_drop (Nat.cast_le.mpr br))).fst
    (hLoc_valid.prod launchC_valid)).fst hLoc_valid
  have take := feed hd (((output dat (dataC_drop h.level.reg)).pair J).pair (output F y))
    (nq f (y.mem fm))
  have dn := output dat dc
  have mod := feed hd (dn.pair (Jc.pair (output take xc))) nm
  have rem := feed hd (dn.pair Xc) nr
  have bl := (output take (ctrlH_drop (Nat.cast_le.mpr um))).pair
    ((output F (forceH_drop (Nat.cast_le.mpr ur))).sub (output mod out))
  exact bl.sub
    ((Gauge.SmoothNear.const I.src ctrlH_valid I.mem ctrlH_valid.zero_mem).pair
      ((output rem out).add wout))

/-! ## The machine -/

variable {z : Hy State}

theorem from_ball (hz : Ev (mixed c k a u δ M z t)) :
    z.1 ≲g[XG c k a u δ] t ∧ z.2 ≲g[YG c a u δ] t :=
  ⟨.of_ball (hz.mono (fun h => h.1)), .of_ball (hz.mono (fun h => h.2.1))⟩

include h l in
theorem outer [SpaceHAPI] (hz : Ev (mixed c k deck s δ M z (margin D * R))) :
    L z.1 ≲g[XG c k deck s δ] R ∧ z.2 ≲g[YG c deck s δ] R :=
  have hm : margin D * R ≲ R := by ugrow []
  ⟨(h.post_mix l h.level.strong (from_ball hz).1).trans_base hm,
    (from_ball hz).2.trans_base hm⟩

theorem absorb {y : Hy State}
    (hz : Ev (mixed c k a u δ M z (t / 4)))
    (hy : y - z ≺₀g[mixed c k a u δ M] t) :
    Ev (mixed c k a u δ M y (t / 2)) := by
  filter_upwards [mixed_ev (M := M) (δ := δ) (c := c) (k := k) (a := a) (u := u), hz,
    mixed_ev.little_iff.mp hy (1 / 4) (by norm_num)] with _ h hz hy
  rw [abs_of_nonneg (by linarith only [h.nonneg hz])] at hy
  simpa only [sub_add_cancel] using h.mono (h.add hy hz) (by linarith only : _ ≤ t / 2)

theorem shift_pair {E F : Type} [AddCommGroup E] [Module ℝ E] [Dilate E]
    [AddCommGroup F] [Module ℝ F] [Dilate F] (i : ℤ) (x : E) (y : F) :
    scroll i (x, y) = (scroll i x, scroll i y) := rfl

namespace Scene

include h l q

variable [TransferAPI] [Gas.StabilityAPI] [SpaceHAPI]

theorem shift (hz : Ev (mixed c k deck s δ M z R)) :
    Ev (∀ i : ℤ, step Q L (scroll (i * p) ((d, w), z)) =
      scroll (i * p) (step Q L ((d, w), z))) := by
  obtain ⟨b, f⟩ := from_ball hz
  have x := h.post_mix l h.level.strong b
  have y := h.q_strong q x f
  filter_upwards [h.tune, (xbase base_deck b).mem, (h.tiny8 x).mem, h.harmony x,
    (h.tiny8 y).mem] with _ tune bm xm ha ym i
  simp only [step, scroll_fst, scroll_snd, l.shift _ bm, block, inhom, Parametrix.err,
    q.shift, tune.modOp_scroll ym, tune.remainder_scroll xm ha, map_sub, shift_pair, map_add,
    map_zero]

variable (cal : Calibrated c k d R M Q)
  [Gas.SmoothingAPI] [DilationAPI] [Micro.MoserAPI] [Micro.TorBoxAPI]
include cal

theorem preserve (hz : Ev (mixed c k deck s δ M z R)) :
    Ev (mixed c k deck s δ M (step Q L ((d, w), z)) R) := by
  have e := h.level.strong
  have hx := h.post_mix l e (from_ball hz).1
  have hf := hz.mono fun hz => ((mixed_ball e.base e.gap cal.weight).mp hz).2
  have bi : inhom d w (L z.1) ≺₀g[mixed c k deck s δ M] R :=
    mixed_mk x_ev.zero (y_ev.add (h.rem_strong hx) h.w_little)
  have out : Ev (mixed c k deck s δ M (step Q L ((d, w), z)) (R / 2)) :=
    absorb (block_ball h q cal e hx hf) ((mixed_ev.neg bi).congr
      (.of_forall (by intro; dsimp only [step]; abel)))
  exact filter_all _ => (¡mixed_ev).mono ¡out (half_le_self (¡(h.posR)).le)

variable [MacroAPI]

theorem contract (e : Pair s baseLevel u) (gap : 20 + u ≤ s) {v : Hy State}
    (hz : Ev (mixed c k deck s δ M z (margin D * R)))
    (hv : Ev (mixed c k deck s δ M v (margin D * R)))
    (ht : Ev (mixed c k baseLevel u δ M (z - v) t)) :
    Ev (mixed c k baseLevel u δ M (step Q L ((d, w), z) - step Q L ((d, w), v)) (t / 2)) := by
  obtain ⟨hx, hf⟩ := outer h l hz
  obtain ⟨hy, hg⟩ := outer h l hv
  have hd := h.post_mix l e (from_ball ht).1
  simp only [Prod.fst_sub, map_sub] at hd
  -- Main contracting block applied to difference in auxiliary forcing.
  have fd : Ev (YG c baseLevel u δ (z.2 - v.2) (t / M)) :=
    ht.mono fun ht => ((mixed_ball e.base e.gap cal.weight).mp ht).2
  refine absorb (block_ball h q cal e hx fd) ?_
  -- Everything else is small: variation in the block, and remainder variation.
  have i : inhom d w (L z.1) - inhom d w (L v.1) ≺₀g[mixed c k baseLevel u δ M] t := by
    refine (mixed_mk x_ev.zero (h.rem_diff e hx hy hd (.inl gap))).congr ?_
    exact .of_forall (Prod.ext (sub_zero 0).symm (add_sub_add_right_eq_sub ..).symm)
  refine (mixed_ev.sub (h.block_lip q e gap hx hy hd hg) i).congr ?_
  filter_upwards [h.block_sub q hx hf hg] with _ bs
  rw [bs]
  dsimp only [step]
  abel

theorem ready [SystemAPI] (hd : 1 ≤ D) :
    Ready c p k D s d w δ R M (step Q L) where
  zero := by
    filter_upwards [h.tune] with _ tune hw
    simp only [hw, step, block, inhom, Parametrix.err, Prod.fst_zero, Prod.snd_zero, map_zero,
      tune.remainder_zero, (tune.modOp_linear _).zero, add_zero, sub_self]
  shift _ := h.shift q l
  preserve _ := h.preserve q l cal
  contract i hi _ _ _ :=
    h.contract q l cal (h.level.weak hi).1 (h.level.weak hi).2
  smooth _ hz _ hi :=
    h.smooth q l hd (h.level.weak hi).1.high (h.level.step hi).le upper_le
      (from_ball hz).1 (from_ball hz).2

end Scene

public theorem provide
    [SpaceHAPI] [SystemAPI] [MacroAPI] [TransferAPI]
    [Gas.StabilityAPI] [Gas.SmoothingAPI] [DilationAPI]
    [Micro.MoserAPI] [Micro.TorBoxAPI] : API where
  reply {c p k D K L} setup hd l := by
    obtain ⟨Q, q⟩ := MacroAPI.parametrix setup (targets k) (by norm_num : (0 : ℝ) < 1 / 4)
    suffices machine : Machine c p k D K L (step Q L) from machine.reply hd
    refine ⟨solves, ?_⟩
    intro s d w δ R h
    obtain ⟨M, hm, cal⟩ := calibrate ⟨h, setup⟩ q
    exact ⟨M, hm, fun _ hz => Scene.ready ⟨h.perturb hz, setup⟩ q l (cal _ hz) hd⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Picard.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard
