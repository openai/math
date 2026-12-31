module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicSharp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Token calibration, part 1: the approximate multiplier

Assume the installed hardware (with DAC and relay contracts).
Before calibration, the linear token is: pull payload to entrance labels and
prepay reserve (`load`); read out via ideal DAC (`pre`); linear relay (`post`).
This gives the linear laws, and **also** some estimates on arbitrary payloads.

At nominal LF the positive TT component `T` in particular preserves
band/price (`target`) and is fine-local (`blank`). Moreover:

* `multiplier_lo`: on payload 1, at center, get a subpower lower bound
  by `center` (relay mask nonvanishing), `center_pre` (DAC nonvanishing),
  split and sharp relay estimates.
* `multiplier_error`: on slow payloads, a positive gain in error to
  multiplication by `m := T(1)`, by locality plus a slope estimate.
* `reciprocal_target`: slow reciprocal `R` constructed near center.

In part 2 (`Power`) we'll calibrate (graded inversion). Definitions in
`Correction`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Dominance Price

open Scale
open Ep (K RefTime)
open Dac (Low M SharpLF)

variable {d c c' : ℝ} {F G : ℋ Scalar}

/-! ## The loaded token -/

variable [Epoch] {t : ℋ Token}

/-- Assume the relay line and DAC are operational. -/
structure Loaded (t : ℋ Token) : Prop where
  pass : Pass t
  installed : Installed t.layout
  line : Relay.ActiveLine t.line
  dac : Dac.Solution t.dacRegion t.leafId
    (Dac.token t.dacRegion t.leafId) (Dac.program t.dacRegion t.leafId)

/-! ## Cap controls -/

variable {v : ℝ} {f : ℋ LF}

theorem light (hf : SharpLF v f) : Relay.Light v f :=
  hf.mono le_rfl le_rfl (by norm_num)

variable [lad : Ladder]

omit lad in
theorem low_M (hv : Low v) : v ≤ M := by
  unfold M
  linarith only [hv.2, show 0 < Ep.ε from Epoch.tiny_pos _]

theorem band_M : band ≤ M := by price

omit lad in
theorem band_nonneg : 0 ≤ band :=
  mul_nonneg (by norm_num) (Epoch.tiny_pos _).le

theorem zero_low : Low 0 := ⟨le_rfl, by price⟩

theorem ready (hv : Low v) (hf : SharpLF v f) : Relay.Light Relay.topCap f :=
  (light hf).weaken (by price [hv.2])

/-! ## At the leaf socket -/

section
omit lad

theorem load_pays (t : ℋ Token) (hF : K.Pays c F) : K.Pays (c + reserve) (t.load F) :=
  fun _ => ((K.pow_mag (-reserve)).bd.smul (hF _)).mono (by price)

theorem pre_add [Cur] (t : Token) (f : LF) (i : ℤ) (F G : Scalar) :
    t.pre f i (F+G) = t.pre f i F + t.pre f i G := by
  have h : t.load (F+G) = t.load F + t.load G := by
    funext; simp only [load, Pi.smul_apply, Pi.add_apply, smul_add]
  rw [pre, h, map_add]; rfl

theorem pre_smul [Cur] (t : Token) (f : LF) (i : ℤ) (z : ℂ) (F : Scalar) :
    t.pre f i (z • F) = z • t.pre f i F := by
  have h : t.load (z • F) = z • t.load F := by
    funext; simp only [load, Pi.smul_apply]; exact smul_comm ..
  rw [pre, h, map_smul]; rfl

/-- Payload vanishes on an M-cell. -/
@[expose] def Blank (F : ℋ Scalar) (x : ℋ (X 3)) : Prop :=
  ∀ y : ℋ (X 3), K.Bd (-M) (y - x) → K.Negl (F y)

variable {x y : ℋ (X 3)}

theorem Blank.center (h : Blank F x) : K.Negl (F x) :=
  h x .sub_diag

theorem Blank.at' (h : Blank F x) (hy : K.Bd (-M) (y - x)) : Blank F y :=
  fun z hz => h z (hz.sub_tri hy)

end

namespace Loaded
variable (H : Loaded t)
include H

section
omit lad

theorem load_target (hF : Target d c F) : Target d (c + reserve) (t.load F) := by
  have p : Target d c (fun x => F (t.line.pull.inv.mv x)) :=
    fun x => (hF (t.line.pull.inv.mv x)).comp (Relay.fits H.line.mask.inv x)
  simpa only [sub_neg_eq_add] using! p.smul (K.pow_mag (-reserve)).bd

theorem rough_pre (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F) :
    Fit t.leaf 0.95 M (c+reserve) (t.pre f i F) :=
  H.dac.good.fit hv hf (i - ticks) (load_pays t hF)

theorem pre_blank (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F)
    {x y : ℋ (X 3)} (h : Blank F x) (hy : K.Bd (-M) (y - t.line.pull.mv x)) :
    K.Negl (t.pre f i F y) := by
  refine H.dac.good.local_zero hv hf _ (load_pays t hF) y fun z hz => ?_
  have d : K.Bd (-M) (t.line.pull.inv.mv z - x) := by
    apply (H.line.mask.inv.mv₀ (hz.sub_tri hy)).congr
    evt [H.line.mask.det.ne_zero] with he
    rw [Mat.mv_sub, Mat.inv_mv_mv he]
  simp only [load, Pi.smul_apply]
  dominance only [h _ d]

theorem pre_plot {k : PlotKind} (hv : Low v) {f : ℋ (ℝ → LF)}
    (hf : ∀ z : ℋ ℝ, K.PlotDom k z → SharpLF v (f z))
    (hp : Ep.lfView.Plot k f) (i : ℋ ℤ)
    {F : ℋ (ℝ → Scalar)} (hF : ∀ z : ℋ ℝ, K.PlotDom k z → K.Pays c (F z))
    (h : K.Plots k F) :
    K.Plots k (fun z => t.pre (f z) i (F z)) := by
  intro x
  refine H.dac.good.plot (F := fun z => t.load (F z)) hv hf hp (i - ticks)
    (fun z hz => load_pays t (hF z hz)) x ?_
  intro y _
  exact (Plot.const (K.pow_mag (-reserve)).bd.modt).smul (h (t.line.pull.inv.mv y))

end

theorem pre_sync (hv : Low v) {f' : ℋ LF}
    (hf : SharpLF v f) (hf' : SharpLF v f')
    {τ : RefTime} (he : τ.Agrees Ep.lfView f f')
    (i : ℋ ℤ) (hi : τ.has (Ep.mark i)) (hF : K.Pays c F) :
    K.Similar (t.pre f i F) (t.pre f' (i + τ.epochs) F) := by
  have ht : Ev (1 ≤ Ep.delay ticks) :=
    H.pass.chain.timing.mono fun h => by
      exact le_trans (by price) h.lower
  have j := Relay.has_pred (k := i - ticks) (by simpa using hi) ht
  refine (H.dac.good.sync hv hf hf' τ he _ j (load_pays t hF)).congr (Ev.all rfl) ?_
  evt []
  rw [show i - ticks + τ.epochs = i + τ.epochs - ticks by abel]
  rfl

theorem pre_translate (hv : Low v) {f : ℋ (ℝ → LF)}
    (hf : ∀ z : ℋ ℝ, K.Bd 0 z → SharpLF v (f z))
    (hp : Ep.lfView.Plot .arc f) (i : ℋ ℤ)
    {F : ℋ (ℝ → Scalar)} (hF : ∀ z : ℋ ℝ, K.Bd 0 z → Target band c (F z))
    (w : ℋ (X 3)) (hw : K.Fine v w)
    (h : K.Plots .arc (fun z x => F z (x + z • w))) :
    K.Plots .arc (fun z x => t.pre (f z) i (F z) (x + z • t.line.pull.mv w)) := by
  refine H.dac.good.translate hv hf hp (i-ticks) (b := -(c+reserve)) (F := fun z => t.load (F z))
    (fun z hz => (H.load_target (hF z hz)).mono band_M le_rfl)
    _ (H.line.mask.pull.mvFine hw) ?_
  intro x
  have s := (Plot.const (K.pow_mag (-reserve)).bd.modt).smul (h (t.line.pull.inv.mv x))
  apply s.congr
  intro z _
  evt [H.line.mask.det.ne_zero] with hn
  simp only [load, Pi.smul_apply, Mat.mv_add, Mat.mv_smul, Mat.inv_mv_mv hn]

theorem fit_pre (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ)
    (hle : d ≤ band) (hF : Target d c F) :
    Fit t.leaf 0.95 (max d v) (c+reserve) (t.pre f i F) := by
  have r := H.rough_pre hv hf i hF.pays
  refine ⟨r.toSplit, r.rapid.renew_band
    (band_all_of_plot r.rapid.band r.rapid.pays ?_)⟩
  intro x w hw
  exact H.dac.good.translate (b := -(c+reserve)) (F := fun _ => t.load F)
    hv (fun _ _ => hf)
    (fun x hx => Plot.const_bd (hf.bd.of_val x hx)) (i-ticks)
    (fun _ _ => (H.load_target hF).mono (hle.trans band_M) le_rfl)
    w (hw.mono ((le_max_right ..).trans (le_max_left ..)))
    ((H.load_target hF).shift (hw.mono ((le_max_left ..).trans (le_max_left ..)))) x

theorem law_pre : LinearLaw t.leaf t.line.pull reserve t.pre where
  fit hv hf i _ _ _ hle _ hF := H.fit_pre hv hf i hle hF
  add _ _ _ _ _ _ _ _ _ := .of_eq (Ev.all (pre_add ..))
  smul _ _ _ _ _ _ _ _ := .of_eq (Ev.all (pre_smul ..))
  sync hv hf hf' _ h i hi _ _ hF := H.pre_sync hv hf hf' h i hi hF.pays
  local_zero hv hf i _ _ hF _ hx := H.pre_blank hv hf i hF.pays hx .sub_diag
  plot hv _ _ hf hp i _ _ hF := H.pre_plot hv hf hp i (fun z hz => (hF z hz).pays)
  translate hv _ hf hp i _ _ hF := H.pre_translate hv hf hp i hF

theorem pre_top (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F) :
    K.Rapid Relay.topCap (c + reserve - 1) (t.pre f i F) :=
  (H.rough_pre hv hf i hF).rapid.mono (by price) le_rfl

/-! ## At the final readout -/

theorem post_fit_of_pre (i : ℋ ℤ) (hd : 0 ≤ d) (hle : d ≤ M)
    (hf : Relay.Light d f) (hp : Fit t.leaf 0.95 d (c + reserve) (t.pre f i F)) :
    Fit t.out 0.95 d c (t.post f i F) := by
  have h := ((H.line.propagate (i-ticks)).sharp (by norm_num) ⟨hd, by price [hle]⟩ hf hp).1
  refine ((h.smul (K.pow_mag reserve).bd).mono le_rfl (by price)).congr ?_
  evt []
  rw [smul_smul, show t.line.extra = reserve from rfl, ← Real.rpow_add K.pos,
    add_neg_cancel, Real.rpow_zero, one_smul]
  rfl

theorem rough_post (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F) :
    Fit t.out 0.95 M c (t.post f i F) :=
  H.post_fit_of_pre i (by price) le_rfl ((light hf).weaken (low_M hv)) (H.rough_pre hv hf i hF)

theorem fit_post (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ)
    (hle : d ≤ band) (hF : Target d c F) :
    Fit t.out 0.95 (max d v) c (t.post f i F) :=
  H.post_fit_of_pre i (hv.1.trans (le_max_right ..)) (max_le (hle.trans band_M) (low_M hv))
    ((light hf).weaken (le_max_right ..)) (H.fit_pre hv hf i hle hF)

theorem post_add (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ)
    (hF : K.Pays c F) (hG : K.Pays c' G) :
    K.Similar (t.post f i (F+G)) (t.post f i F + t.post f i G) := by
  simp only [post, pre_add]
  exact (H.line.propagate _).add (ready hv hf) (H.pre_top hv hf i hF) (H.pre_top hv hf i hG)

theorem post_smul (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F)
    {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (t.post f i (z • F)) (z • t.post f i F) := by
  simp only [post, pre_smul]
  exact (H.line.propagate _).smul (ready hv hf) (H.pre_top hv hf i hF) hz

theorem post_blank (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F)
    {x : ℋ (X 3)} (hx : Blank F x) :
    K.Negl (t.post f i F x) :=
  (H.line.propagate _).screen ((light hf).weaken (by price [hv.2]))
    ((H.rough_pre hv hf i hF).rapid.mono (by price) le_rfl)
    (fun _ hy => H.pre_blank hv hf i hF hx (hy.mono (by price)))

theorem post_sync (hv : Low v) (hf : SharpLF v f)
    {f' : ℋ LF} (hf' : SharpLF v f') {τ : RefTime} (h : τ.Agrees Ep.lfView f f')
    (i : ℋ ℤ) (hi : τ.has (Ep.mark i)) (hF : K.Pays c F) :
    K.Similar (t.post f i F) (t.post f' (i + τ.epochs) F) := by
  have hk : τ.has (Ep.mark (i - ticks + t.line.ticks)) := by
    change τ.has (Ep.mark (i - ticks + ticks))
    simpa only [sub_add_cancel]
  refine ((H.line.propagate _).sync (ready hv hf) (ready hv hf') h hk
    (H.pre_top hv hf _ hF) (H.pre_top hv hf' _ hF) (H.pre_sync hv hf hf' h i hi hF)).congr
    (Ev.all rfl) ?_
  evt []
  rw [show i - ticks + τ.epochs = i + τ.epochs - ticks by abel]
  rfl

theorem law_post : LinearLaw t.out (Mat.one 3) 0 t.post where
  fit hv hf i _ _ _ hle _ hF := by rw [add_zero]; exact H.fit_post hv hf i hle hF
  add hv hf i _ _ _ _ hF hG := H.post_add hv hf i hF.pays hG.pays
  smul hv hf i _ _ hF _ hz := H.post_smul hv hf i hF.pays hz
  sync hv hf hf' _ h i hi _ _ hF := H.post_sync hv hf hf' h i hi hF.pays
  local_zero hv hf i _ _ hF _ hx := by
    simp only [Mat.one_mv]
    exact H.post_blank hv hf i hF.pays hx
  plot hv _ _ hf hp i _ _ hF h :=
    (H.line.propagate _).plot (fun z hz => ready hv (hf z hz)) hp
      (fun z hz => H.pre_top hv (hf z hz) i (hF z hz).pays)
      (H.pre_plot hv hf hp i (fun z hz => (hF z hz).pays) h)
  translate hv _ hf hp i _ _ hF w hw h := by
    simp only [Mat.one_mv]
    exact (H.line.propagate _).translate hv.1 (by price [hv.2])
      (fun z hz => light (hf z hz)) hp
      (fun z hz => H.pre_top hv (hf z hz) i (hF z hz).pays) hw
      (H.pre_translate hv hf hp i hF w hw h)

theorem provenance (hv : Low v) (hf : SharpLF v f) (i : ℋ ℤ) (hF : K.Pays c F) :
    Provenance t.out f i c (t.post f i F) := by
  intro g hg
  refine Relay.provenance_move ((H.line.propagate (i-ticks)).provenance
    (by norm_num) ⟨by price, by price⟩ ((light hf).weaken (low_M hv))
    (H.rough_pre hv hf i hF) ?_)
    (Ev.all rfl) (Ev.all (sub_add_cancel i ticks)) (Ev.all rfl) hg
  exact Ev.all (add_sub_cancel_right c reserve).ge

end Loaded

/-! ## Nominal scalar readout -/

section
omit [Epoch] lad

variable {k : PlotKind} {w : ℋ (X 3)}

/-- Merge plot and translation covariance into one travel test. -/
@[expose] def Shift (k : PlotKind) (w : ℋ (X 3)) : Prop :=
  Ev (w = 0) ∨ (k = .arc ∧ K.Fine 0 w)

theorem Shift.travel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℋ (X 3 → E)} (h : Shift k w) (hF : ∀ x : ℋ (X 3), K.Sym 0 c F x) :
    K.Plots k (fun z x => F (x + z • w)) := by
  rcases h with hw | ⟨rfl, hw⟩
  · intro x
    have b : K.Bd c (F x) := .of_dom (hF x).val
    refine (Plot.const b.modt).congr ?_
    intro z _
    evt [hw]
    simp [hw]
  exact fun _ => plot_shift (fun y _ => hF y) hw

end

omit lad in
theorem sharpZero : SharpLF 0 0 := .zero

variable {k : PlotKind} {w : ℋ (X 3)} [Ep.SplitGood]

omit lad in
theorem Shift.pos (hs : Shift k w) {u : ℋ (ℝ → Profile)}
    (h : K.Plots k (fun z x => u z (x + z • w))) (s : ℋ Socket) :
    K.Plots k (fun z x => s.pos (u z) (x + z • w)) := by
  intro x
  have hr := hs.travel ((Ep.SplitGood.read s).all_sym le_rfl) x
  exact (hr.bilin (h x) (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ)).map
    (ContinuousLinearMap.proj Hel.pos)

namespace Loaded
open scoped EvRW
variable (H : Loaded t)
include H

/-- Nominal readout independent of epoch. -/
theorem nominal (i : ℋ ℤ) (hF : K.Pays c F) :
    K.Similar (t.out.pos (t.post 0 i F)) (t.T F) := by
  have he : (⟨false, i⟩ : RefTime).Agrees Ep.lfView (0 : ℋ LF) 0 := by
    intro x _ _
    simp only [Pi.zero_apply, sub_self]
    exact .zero
  have h := H.post_sync zero_low sharpZero sharpZero he 0 (fun h => by cases h) hF
  simp only [zero_add] at h
  exact h.symm.pos t.out

omit [Ep.SplitGood] in
theorem pays (hF : K.Pays c F) : K.Pays c (t.T F) :=
  (H.rough_post zero_low sharpZero 0 hF).pos

theorem target (hd : 0 ≤ d) (hle : d ≤ band) (hF : Target d c F) :
    Target d c (t.T F) := by
  have h := (H.fit_post zero_low sharpZero 0 hle hF).rapid_pos
  rw [max_eq_left hd] at h
  exact h.band.all_sym hd

theorem add (hF : K.Pays c F) (hG : K.Pays c' G) :
    K.Similar (t.T (F+G)) (t.T F + t.T G) := by
  simp only [T, ← map_add]
  exact (H.post_add zero_low sharpZero 0 hF hG).pos t.out

theorem smul (hF : K.Pays c F) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (t.T (z • F)) (z • t.T F) := by
  simp only [T, ← map_smul]
  exact (H.post_smul zero_low sharpZero 0 hF hz).pos t.out

theorem blank (hF : K.Pays c F) {x : ℋ (X 3)} (h : Blank F x) :
    K.Negl (t.T F x) :=
  fun a => (Socket.read_negl t.out (H.post_blank zero_low sharpZero 0 hF h) a).coord .pos

theorem travel (hs : Shift k w) {F : ℋ (ℝ → Scalar)}
    (hF : ∀ z : ℋ ℝ, K.PlotDom k z → Target band c (F z))
    (h : K.Plots k (fun z x => F z (x + z • w))) :
    K.Plots k (fun z x => t.T (F z) (x + z • w)) := by
  refine hs.pos ?_ t.out
  have hp : Ep.lfView.Plot k (fun _ => (0 : LF)) := fun _ _ => .zero
  rcases hs with hw | ⟨rfl, hw⟩
  · evrw [hw] at h
    evrw [hw]
    simp only [smul_zero, add_zero] at h ⊢
    exact H.law_post.plot zero_low (fun _ _ => sharpZero) hp 0 hF h
  · simpa only [Mat.one_mv] using
      H.law_post.translate zero_low (fun _ _ => sharpZero) hp 0 hF w hw h

theorem multiplier : Target 0 0 t.m :=
  H.target le_rfl band_nonneg .one

omit lad [Ep.SplitGood]

theorem center : K.Lo 0 (t.line.weight 0 .pos .pos) :=
  H.line.mask.center (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun _ => H.pass.amp _)

theorem center_pre (i : ℋ ℤ) :
    K.Lo (-reserve) (t.leaf.pos (t.pre 0 i 1) 0) := by
  have hn := H.dac.good.nonzero (i-ticks) 0 cv_const
  change K.Lo _ (t.leaf.pos (Dac.token _ _ _ _ (K.val ^ (-reserve) • (1 : Scalar))) 0)
  simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, leaf]
  dominance! only [hn]

include lad

/-- Nonvanishing at center. -/
theorem multiplier_lo : K.Lo 0 (t.m 0) := by
  have u := H.rough_pre zero_low sharpZero 0 (Target.pays (Target.one (d := 0)))
  let point : ℋ (X 3 → Amp) := t.line.pointwise (t.leaf.read (t.pre 0 0 1))
  have wp : K.Lo (-reserve) (point 0 .pos) := by
    simp only [point, Relay.Line.pointwise, Mat.mv_zero, Relay.hel_sum]
    have wn := (H.line.mask.rapid .pos .neg).pays 0
    have neg := wn.mul (u.neg 0)
    exact ((H.center.mul (H.center_pre 0)).mono (zero_add _).ge).add
      (not_lo_iff.mpr ⟨_, by price, neg⟩)
  have sharp := ((H.line.propagate (0-ticks)).sharp (by norm_num)
    ⟨by price, by price⟩ ((light sharpZero).weaken (low_M zero_low)) u).2
  have h : K.Lo (-reserve) (K.val ^ (-reserve) • t.m 0) := by
    apply (wp.add (not_lo_iff.mpr ⟨_, by price, sharp.pos 0⟩)).congr
    evt []
    change _ + t.out.pos (_ - t.out.mount point) 0 = _
    rw [map_sub, Socket.pos_mount, LinearMap.map_smul_of_tower, Pi.sub_apply]
    exact add_sub_cancel ..
  dominance only [h]

end Loaded

/-! ## The multiplier approximation -/

omit [Epoch] lad [Ep.SplitGood] in
theorem pays_sub (hF : K.Pays c F) (hG : K.Pays c' G) :
    K.Pays (min c c') (F-G) :=
  (hF.mono (min_le_left ..)).sub (hG.mono (min_le_right ..))

namespace Loaded
variable (H : Loaded t)
include H

theorem sub (hF : K.Pays c F) (hG : K.Pays c' G) :
    K.Similar (t.T (F-G)) (t.T F - t.T G) := by
  have h := (H.add (pays_sub hF hG) hG).symm
  simp only [sub_add_cancel] at h
  simpa only [add_sub_cancel_right] using h.sub (Similar.refl (f := t.T G))

/-- Local cost bound: truncate input to this cost (with tiny slack);
the remainder is blank on this cell. No smoothness needed. -/
theorem local_pays (hF : K.Pays c F) {x : ℋ (X 3)} {b : ℝ}
    (h : ∀ y : ℋ (X 3), K.Bd (-M) (y-x) → K.Bd b (F y)) :
    K.Bd b (t.T F x) := by
  refine .close fun a ha => ?_
  let G : ℋ Scalar := fun y => if ‖F y‖ ≤ K.val ^ a then F y else 0
  have hG : K.Pays (-a) G := by
    intro y
    rw [neg_neg]
    refine .of_le ?_
    evt []
    unfold G
    split
    · assumption
    rw [norm_zero]
    exact Real.rpow_nonneg K.pos.le _
  have hb : Blank (F-G) x := by
    intro y hy
    apply Negl.zero.congr
    evt [h y hy a ha] with hl
    simp [G, hl]
  have e := H.sub hF hG x
  simp only [Pi.sub_apply] at e
  dominance only [e, H.blank (pays_sub hF hG) hb, H.pays hG x]

/-- Freeze `F` on the cell; on the difference take advantage of locality. -/
theorem multiplier_error (hF : Target band c F) :
    K.Pays (c + stepSize) (t.m * F - t.T F) := by
  intro x
  have h1 := Target.pays (Target.one (d := 0))
  have hG := h1.smul (hF.pays x)
  have d : K.Bd (-(c + stepSize)) (t.T (F - F x • (1 : Scalar)) x) := by
    refine H.local_pays (pays_sub hF.pays hG) fun y hy => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (hy.wander_lip (fun z _ => (hF z).drift)).mono (by price)
  have h := (H.sub hF.pays hG).trans (.sub .refl (H.smul h1 (hF.pays x).modt))
  refine ((h x _).sub d).congr ?_
  evt []
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, m]
  rw [mul_comm (F x)]
  abel

end Loaded

/-! ## Subpower neighborhood of inversion -/

namespace Loaded

omit lad [Ep.SplitGood] in
theorem ceiling [Cur] (t : Token) (x : X 3) : t.rad ≤ max (‖x‖/8) ‖t.m x‖ :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact le_max_of_le_right (norm_nonneg _)⟩ x

variable (H : Loaded t)
include H

theorem lower (a : ℝ) (ha : a < 0) : Ev (K.val ^ a ≤ t.rad) := by
  have h : Ev (∀ x, K.val ^ a ≤ max (‖x‖/8) ‖t.m x‖) := by
    refine Ev.forall_iff.mpr fun x => ?_
    by_contra hx
    have b : K.Bd a (x-0) := by simp only [sub_zero]; dominance only [hx]
    have d := b.wander_lip (fun z _ => (H.multiplier z).drift)
    dominance only [ha, hx, d, H.multiplier_lo]
  exact h.mono fun h => le_ciInf h

theorem positive : Ev (0 < t.rad) :=
  (H.lower _ (by norm_num : (-1 : ℝ) < 0)).mono fun h => (Real.rpow_pos_of_pos K.pos _).trans_le h

theorem radius : K.Mag 0 t.rad := by
  constructor
  · have e := Ev.all (ceiling t 0)
    simp only [norm_zero, zero_div, max_eq_right (norm_nonneg _)] at e
    dominance only [H.positive, e, H.multiplier.pays 0]
  · exact fun a ha => (H.lower a ha).mono fun h => h.trans (le_abs_self _)

theorem inside_lo {x : ℋ (X 3)} (hx : Ev (‖x‖ ≤ 4*t.rad)) : K.Lo 0 (t.m x) := by
  apply H.radius.lo.mono_left
  evt [H.positive, hx] with hp hx
  rw [Real.norm_of_nonneg hp.le]
  exact (le_max_iff.mp (ceiling t x)).resolve_left (by linarith only [hp, hx])

end Loaded

section
omit [Epoch] lad [Ep.SplitGood]

theorem hood_target {r : ℋ ℝ} (hr : K.Lo 0 r) : Target 0 0 (hood r) := by
  intro x
  have w : K.Wander 0 0 (fun y => r⁻¹ • y) x :=
    ((Gauge.Drift.kid x).ksmul hr.inv).kmono (by simp)
  rw [neg_zero]
  exact (w.kcutoff cutoff.hasCompactSupport cutoff.contDiff).clm Complex.ofRealCLM

variable {r : ℝ} {x : X 3}

theorem hood_one (h : 0 < r) (hx : ‖x‖ ≤ r/2) : hood r x = 1 := by
  have hv : dist (r⁻¹ • x) 0 ≤ 1/2 := by
    rwa [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, ← mul_div_assoc, mul_one]
  rw [hood, cutoff.one_of_mem_closedBall hv, Complex.ofReal_one]

theorem hood_zero (h : 0 < r) (hx : r ≤ ‖x‖) : hood r x = 0 := by
  have hv : 1 ≤ dist (r⁻¹ • x) 0 := by
    rwa [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      le_inv_mul_iff₀ h, mul_one]
  rw [hood, cutoff.zero_of_le_dist hv, Complex.ofReal_zero]

end

namespace Loaded
variable (H : Loaded t)
include H

theorem unit_target : Target 0 0 t.unit := hood_target H.radius.lo

theorem support : Local t t.unit := by
  intro x hx
  apply Negl.zero.congr
  evt [H.positive, hx] with hp hx
  exact (hood_zero hp hx.le).symm

theorem one : Ev (∀ x, ‖x‖ ≤ t.radius/2 → t.unit x = 1) :=
  H.positive.mono (fun hp _ hx => hood_one hp hx)

theorem reciprocal {x : ℋ (X 3)} (hx : Ev (‖x‖ ≤ 2*t.rad)) :
    Ev (t.m x * t.R x = 1) := by
  have lo := H.inside_lo (x := x) (by
    evt [H.positive, hx] with hp hx
    linarith only [hp, hx])
  evt [lo.ne_zero, H.positive, hx] with hn hp hx
  rw [R, Pi.mul_apply, hood_one (by positivity) ?_, one_mul, Pi.inv_apply, mul_inv_cancel₀ hn]
  linarith only [hx]

open Filter Topology in
theorem reciprocal_target : Target 0 0 t.R := by
  intro x
  by_cases hx : Ev (‖x‖ ≤ 4*t.rad)
  · have lo := H.inside_lo hx
    have hi := (H.multiplier x).inv (by simpa only [neg_zero] using lo.dom) lo.ne_zero
    have hh := hood_target (r := 4*t.rad) (by dominance only [H.radius]) x
    simpa only [Scale.Sym, neg_zero, Real.rpow_zero, inv_one, one_mul] using! hh.mul hi
  · apply Gauge.Sym.zero.congr
    evt [H.positive, Ev.not_iff.mpr hx] with hp hx
    have e : ∀ᶠ y in 𝓝 x, 4*t.rad ≤ ‖y‖ :=
      continuous_norm.continuousAt.eventually (le_mem_nhds (not_le.mp hx))
    exact e.mono fun y hy => by rw [R, Pi.mul_apply, hood_zero (by positivity) hy, zero_mul]

end Loaded

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
