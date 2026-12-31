module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Pattern
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.NormEstimates.Triangle
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Deliver
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Radio

/-!
# Packet program theorem

* The played script deposits sum to our affine code on requests
  (including conjugation symmetry).
* Final ending: sum just data. Its chime approximates requested signal
  by the Neumann-series estimate.
* Along the way, nominal packet laws by Radio (sort) and Deliver (amp).
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

/-!
## Programming the packet totals (pre-Load)
-/

open Beat

namespace Job
variable (w : Job p)

def playLm (j : ℕ) (l : ℝ) (z : ℂ) : Duo →ₗ[ℝ] Field where
  toFun := w.play j l z
  map_add' G H := by
    funext x
    simp only [play_raw, raw, Pi.add_apply]
    rw [← smul_add, add_add_add_comm]
  map_smul' t G := by
    funext x
    simp only [play_raw, raw, Pi.smul_apply, Pi.add_apply, RingHom.id_apply]
    rw [← smul_add, smul_comm]

def partAll (b : Beat) : Target →ᵃ[ℝ] (ℝ → Duo) :=
  (LinearMap.pi (fun k => LinearMap.pi (w.dataLm k b))).toAffineMap +
    AffineMap.const ℝ _ (fun k => w.pilot k b)

def execute (j : ℕ) : (ℝ → Duo) →ₗ[ℝ] (ℝ → Field) :=
  LinearMap.pi fun k =>
    (w.playLm j (carrier p j k) (coeff (carrier p j k))).comp (LinearMap.proj k)

def code : Code :=
  (w.combine.comp (w.execute 0)).toAffineMap.comp (w.partAll deposit)

lemma here : deposit.OK p := trivial

lemma next : (atBeat 0 p.modules).OK p := ⟨Nat.zero_le _, le_rfl⟩

lemma code_realizes {f} (hf : w.Request f) :
    w.Realizes (w.code f) (fun k => w.script f k deposit) :=
  w.combine_realizes (fun _ hk => w.script_bar hf hk deposit)

lemma code_cloth {f} (hf : w.Request f) :
    Cloth (waveRad p) (w.code f) (p.tierBudget 170010) :=
  ((w.code_realizes hf).cloth (fun _ hk => w.script_cloth hf hk here)).relax
    (by payfund [Tuned.few w.list])

lemma writable : CanWrite p w.d w.K w.Λ w.code := by
  intro f hf x
  change ‖((w.d.h / p.h₀) ^ 2) • w.code f (w.d.h⁻¹ • x)‖ ≤ p.Rf
  payfund [(w.code_cloth hf).value (w.d.h⁻¹ • x)]

lemma prelude {f} (hf : w.Request f) : Prelude p w.d w.K (w.code f) where
  jet := ((w.code_cloth hf).jet_unit (by payfund [])).weaken (by payfund [])
  supp x hx := by
    obtain ⟨k, hk, he⟩ := (w.code_realizes hf).locate hx
    obtain ⟨c, y, hy, hd⟩ := (w.fits hf hk here).nearby he
    exact ⟨y, w.site_sub k c hy, hd⟩

lemma Fits.demodulate {w : Job p} {k n G A} (h : w.Fits k n G A)
    (j l) {z} (hz : ‖z‖ ≤ 1) :
    Cloth (envelopeRad p) (fun x => wave (-l) x • w.play j l z G x) (2 * A) := by
  have e x : wave (-l) x • w.play j l z G x = z • w.raw j G x := by
    rw [play_raw, ← mul_smul, mul_comm z, ← mul_assoc, ← wave_freq,
      neg_add_cancel, wave_zero, one_mul]
  rw [funext e]
  exact ((Cloth.const z).smul (h.raw_cloth j)).relax
    (mul_le_of_le_one_left (by pay [h.nn]) hz)

variable {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
include hf hk

lemma start_chord : StartChord p w.d k (w.script f k (atBeat 0 p.modules)) := by
  have h := w.fits hf hk next
  have hl := (w.scaleKey hk).snapped (Nat.zero_le _)
  have hv := h.curled 0 hl (by norm_num)
  rw [script, Beat.j]
  constructor
  · intro n x _
    exact (((h.demodulate 0 (carrier p 0 k) (coeff_bound hl)) n x).shrink (by payfund [])).weaken
      (by payfund [])
  · rw [h.play_curl]
    intro n x _
    exact (((hv.demodulate 0 (carrier p 0 k) norm_one.le) n x).shrink (by payfund [])).weaken
      (by payfund [])
  intro hne x hx
  rw [h.play_curl]
  exact ⟨h.quiet hne _ _ hx, hv.quiet hne _ _ hx⟩

lemma scrub_error :
    Cloth (waveRad p)
      (p.scrub (w.script f k deposit) - w.script f k (atBeat 0 p.modules))
      (p.V ^ (-0.09 : ℝ)) := by
  rw [script, script, (w.fits hf hk here).play_wash]
  let l := carrier p 0 k
  let G := duoWash p 0 l (w.part f k deposit)
  let H := w.part f k (atBeat 0 p.modules)
  have hd c : Cloth (waveRad p) ((G - H) c) (p.V ^ (-0.10 : ℝ)) :=
    (w.load_error hk f c).shrink (by payfund [])
  change Cloth _ (w.playLm 0 l (coeff l) G - w.playLm 0 l (coeff l) H) _
  rw [← map_sub]
  change Cloth _ (w.play _ _ _ _) _
  rw [funext (w.play_raw 0 l (coeff l) _)]
  have hl : Snapped p l := (w.scaleKey hk).snapped (Nat.zero_le _)
  have ht := wave_cloth (by payfund [hl.hi] : waveRad p * |l| ≤ 1)
  exact (((Cloth.const (coeff l)).smul ht).smul
    ((hd false).add (hd true))).relax (by payfund [coeff_bound hl])

omit hk

lemma total_error :
    Cloth (waveRad p)
      ((ofRealVec ℂ ∘ p.scrub (w.code f)) - ∑ k ∈ w.Λ, w.script f k (atBeat 0 p.modules))
      (p.V ^ (-0.08 : ℝ)) := by
  rw [scrub_fog, (w.code_realizes hf).warmed false
    (fun _ hk => (w.script_cloth hf hk here).cont), ← Finset.sum_sub_distrib]
  exact (Cloth.sum (fun _ hk => w.scrub_error hf hk)).relax (by payfund [Tuned.few w.list])

lemma start :
    StartPattern p w.d w.K w.Λ (w.code f) (fun k => w.script f k (atBeat 0 p.modules)) where
  toPrelude := w.prelude hf
  chord _ hk := w.start_chord hf hk
  impulse x := by
    rw [← Finset.sum_apply]
    exact ((w.total_error hf).value x).trans (by payfund [])
  vortex x := by
    let M := fun k => w.script f k (atBeat 0 p.modules)
    let T := ∑ k ∈ w.Λ, M k
    let F := ofRealVec ℂ ∘ p.scrub (w.code f)
    have hM := fun k (hk : k ∈ w.Λ) => w.script_cloth hf hk next
    have e : curl T x = ∑ k ∈ w.Λ, curl (M k) x := by
      rw [show T = _ from Finset.sum_fn ..]
      exact curl_op.sum (fun k hk => (hM k hk).diff x)
    have h := w.total_error hf
    rw [← curl_ofRealVec, ← e]
    change ‖curl F x - curl T x‖ ≤ _
    rw [← sub_add_cancel F T, curl_add h.diff (Cloth.sum hM).diff, Pi.add_apply,
      add_sub_cancel_right]
    refine (curl_op.norm_le _ _).trans ?_
    simp only [one_mul]
    apply (Finset.sum_le_sum (fun i _ => (h.pd_cloth (by payfund []) i).value x)).trans
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    payfund []

end Job

/-!
## The data packet chime and its accuracy
-/

lemma transverse_curl {F} (ht : Transverse F) (hd : Differentiable ℝ F) (x) :
    curl F x 2 = partialDeriv 0 (fun y => F y 1) x := by
  have e : partialDeriv 1 F x 0 = 0 := by
    change coord 0 _ = 0
    rw [← partialDeriv_clm _ _ (hd x),
      show (fun y => coord 0 (F y)) = (fun _ => 0) from funext ht]
    simp [partialDeriv]
  change partialDeriv 0 F x 1 - partialDeriv 1 F x 0 = _
  rw [e, sub_zero]
  exact (partialDeriv_clm _ (coord 1) (hd x)).symm

abbrev finalBeat (p : TierBudgets) := atBeat p.rounds p.modules

abbrev lastFreq (p : TierBudgets) (k : ℝ) := carrier p p.rounds k

lemma last_ok : (finalBeat p).OK p := ⟨le_rfl, le_rfl⟩

namespace Job
variable (w : Job p)

lemma play_last (l z G) : w.play p.rounds l z G = w.play 0 l z G := by
  rw [play, play, frame_last, frame_last]

/-- Data alone at the final beat. -/
def solo (f : Target) (k : ℝ) :=
  w.play 0 (lastFreq p k) (coeff (lastFreq p k)) (w.data f k (finalBeat p))

def ending (f : Target) := w.combine (w.solo f)

variable {f} (hf : w.Request f)
include hf

lemma ending_realizes : w.Realizes (w.ending f) (w.solo f) := by
  apply w.combine_realizes
  intro k hk
  unfold solo lastFreq
  rw [carrier_neg, coeff_neg]
  exact w.play_bar _ _ _ (w.data_mirror hf hk _)

lemma solo_cloth {k} (hk : k ∈ w.Λ) :
    Cloth (waveRad p) (w.solo f k) (8 * p.D ^ (0.98 : ℝ)) :=
  have g := (w.scaleKey hk).snapped le_rfl
  (w.fits_data hf hk last_ok).play_cloth _ g (coeff_bound g)

lemma solo_sum (x) (hx : ∀ b, ¬ InRow p (pilotRow b) 0.03 x) :
    ∑ k ∈ w.Λ, w.script f k (finalBeat p) x = ofRealVec ℂ (w.ending f x) := by
  rw [(w.ending_realizes hf).point x]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h c : w.part f k (finalBeat p) c x = w.data f k (finalBeat p) c x := by
    rw [part, Pi.add_apply]
    suffices w.pilot k (finalBeat p) c x = 0 by rw [this, add_zero]
    by_contra ne
    obtain ⟨j, hj⟩ := (w.pilot_loc ne).1
    exact hx c ⟨j, hj.trans (by norm_num)⟩
  rw [script, Beat.j, play_last, solo, play_raw, play_raw, raw, raw, odd_zero,
    unwind_false, id_eq, Pi.add_apply, Pi.add_apply, h, h]

lemma ending_supp (x) (hx : w.ending f x ≠ 0) :
    ∃ y ∈ w.K, dist x y ≤ p.κ ^ (-0.9815 : ℝ) := by
  obtain ⟨k, hk, he⟩ := (w.ending_realizes hf).locate hx
  obtain ⟨c, hc⟩ := w.play_locate he
  obtain ⟨y, hy, hd⟩ := (w.data_info hf hk last_ok c).1.loc x hc
  exact ⟨y, hy.1, hd.trans (by payfund [])⟩

omit hf

def warmedData (f : Target) (k : ℝ) :=
  duoHeat p 0 (duoWash p 0 (lastFreq p k) (w.data f k (finalBeat p)))

lemma warmed_first (f k) :
    w.warmedData f k false = (finalPath w.a k).run (insertY (w.initial k f)) := rfl

lemma warmed_second (f k) : w.warmedData f k true = 0 := by
  rw [warmedData, duoHeat, duoWash, data_second, map_zero, map_zero]

def after (f : Target) (k : ℝ) := p.heatY (p.scrub (w.solo f k))

section
variable {k} (hk : k ∈ w.Λ)
include hf hk

lemma wash_cont : Continuous (p.scrub (w.solo f k)) := by
  have h := w.fits_data hf hk last_ok
  have g := (w.scaleKey hk).snapped le_rfl
  rw [solo, h.play_wash]
  exact ((h.washed _ _ (by norm_num)).play_cloth _ g (coeff_bound g)).cont

lemma warmed_fit :
    w.Fits k (0 + 1 + 1) (w.warmedData f k) (2 * (2 * p.D ^ (0.98 : ℝ))) :=
  ((w.fits_data hf hk last_ok).washed _ _ (by norm_num)).heated _ (by norm_num)

lemma after_play :
    w.after f k = w.play 0 (lastFreq p k) (coeff (lastFreq p k)) (w.warmedData f k) := by
  have h := w.fits_data hf hk last_ok
  rw [after, solo, h.play_wash]
  exact (h.washed _ _ (by norm_num)).play_heat _ _ _

lemma after_diff : Differentiable ℝ (w.after f k) := by
  rw [w.after_play hf hk]
  have g := (w.scaleKey hk).snapped le_rfl
  exact ((w.warmed_fit hf hk).play_cloth _ g (coeff_bound g)).diff

lemma after_curl_cloth :
    Cloth (waveRad p) (curl (w.after f k)) 1 := by
  have h := w.warmed_fit hf hk
  have g := (w.scaleKey hk).snapped le_rfl
  rw [w.after_play hf hk, h.play_curl]
  exact ((h.curled 0 g (by norm_num)).play_cloth 0 g norm_one.le).relax (by payfund [])

lemma read_high (hne : k ≠ 0) (x) :
    curl (w.after f k) x 2 = -(wave (lastFreq p k) x * tell w.a k (w.initial k f) x) := by
  have h := w.warmed_fit hf hk
  rw [w.after_play hf hk, h.play_curl, play_raw, raw, odd_zero, unwind_false,
    Pi.add_apply, duoCurl, duoCurl, warmed_second, map_zero, Pi.zero_apply,
    add_zero, warmed_first, tell_high w.a hne, mul_neg, neg_neg, one_mul]
  rfl

end

include hf

lemma after_zero :
    w.after f 0 = w.warmedData f 0 false := by
  funext x
  rw [w.after_play hf w.list.zero, lastFreq, carrier_zero, play_raw, coeff_zero, wave_zero,
    one_mul, one_smul, raw, odd_zero, unwind_false, id_eq, Pi.add_apply,
    warmed_second, Pi.zero_apply, add_zero]

lemma read_low (x) :
    curl (w.after f 0) x 2 = partialDeriv 0 (tell w.a 0 (w.initial 0 f)) x := by
  have ht : Transverse (w.after f 0) := by
    rw [w.after_zero hf]
    exact (w.fits_data hf w.list.zero last_ok).finish_transverse 0 _ false
      ((w.data_info hf w.list.zero last_ok false).2 rfl)
  rw [transverse_curl ht (w.after_diff hf w.list.zero), w.after_zero hf,
    warmed_first, funext (tell_zero w.a _)]

lemma read_realizes : w.Realizes (chime p (w.ending f)) (fun k => curl (w.after f k)) :=
  (((w.ending_realizes hf).warmed false (fun _ hk => (w.solo_cloth hf hk).cont)).warmed true
    (fun _ hk => w.wash_cont hf hk)).curled (fun _ hk => w.after_diff hf hk)

omit hf

def discrepancy (f : Target) (k : ℝ) (x : R3) :=
  curl (w.after f k) x 2 - (if k = 0 then partialDeriv 0 (f 0) x else f k x) * wave k x

include hf

lemma discrepancy_zero (x) :
    w.discrepancy f 0 x =
      -partialDeriv 0 (message p 0 f - tell w.a 0 (w.initial 0 f)) x := by
  have hm : Differentiable ℝ (message p 0 f) :=
    (w.message_swatch hf w.list.zero).cloth.diff
  have ht := hm.sub (w.tell_accuracy hf w.list.zero).cloth.diff
  rw [sub_sub_cancel] at ht
  rw [discrepancy, read_low w hf, ite_eq_left rfl, show wave 0 x = 1 from wave_zero x, mul_one]
  change _ = -partialDeriv 0 (fun y => message p 0 f y - tell w.a 0 (w.initial 0 f) y) x
  rw [partialDeriv_sub _ (hm x) (ht x), message_zero, neg_sub]

lemma discrepancy_high {k} (hk : k ∈ w.Λ) (hne : k ≠ 0) (x) :
    w.discrepancy f k x =
      wave (lastFreq p k) x * (message p k f - tell w.a k (w.initial k f)) x := by
  rw [discrepancy, w.read_high hf hk hne x, ite_eq_right hne, Pi.sub_apply,
    ← message_high (p := p) hne, lastFreq, mul_sub, neg_sub_neg]

lemma discrepancy_cloth {k} (hk : k ∈ w.Λ) :
    Cloth (waveRad p) (w.discrepancy f k) (p.D ^ 80) := by
  have h := (w.tell_accuracy hf hk).cloth
  have hr := (dataScale p).rad_min (by payfund [] : p.tierBudget 7 ≤ limit p)
  by_cases hne : k = 0
  · subst k
    rw [funext (w.discrepancy_zero hf)]
    intro n x
    exact ((((h.pd_cloth (by payfund [hr]) 0) n x).neg).shrink
      (by payfund [hr])).weaken (by payfund [hr])
  rw [funext (w.discrepancy_high hf hk hne)]
  have ht := wave_cloth (show waveRad p * |lastFreq p k| ≤ 1 by
    payfund [((w.scaleKey hk).snapped le_rfl).hi])
  exact (ht.smul (h.shrink (by payfund [hr]))).relax (by payfund [])

lemma chime_diff : Differentiable ℝ (chime p (w.ending f)) :=
  ((w.read_realizes hf).cloth (fun _ hk => w.after_curl_cloth hf hk)).diff

lemma chime_error :
    Cloth (waveRad p) ((compR 2 ∘ chime p (w.ending f)) - signal w.Λ f) (p.D ^ 10) := by
  have eq : (compR 2 ∘ chime p (w.ending f)) - signal w.Λ f =
      Complex.reCLM ∘ (∑ k ∈ w.Λ, w.discrepancy f k) := by
    rw [(w.read_realizes hf).real]
    funext x
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, map_sum,
      signal, discrepancy, map_sub, Finset.sum_sub_distrib]
    rfl
  rw [eq]
  apply ((Cloth.sum (fun _ hk => w.discrepancy_cloth hf hk)).map _).relax
  payfund [Complex.reCLM_norm, Tuned.few w.list]

lemma chime_pd (x i) :
    |partialDeriv i (chime p (w.ending f)) x 2 - partialDeriv i (signal w.Λ f) x| ≤ p.D ^ 2 := by
  have hd := (compR 2).differentiable.comp (w.chime_diff hf)
  have h := w.chime_error hf
  have hs := hd.sub h.diff
  rw [sub_sub_cancel] at hs
  change |compR 2 _ - _| ≤ _
  rw [← partialDeriv_clm _ _ (w.chime_diff hf x)]
  change |partialDeriv i (compR 2 ∘ chime p (w.ending f)) x - _| ≤ _
  rw [← partialDeriv_sub _ (hd x) (hs x)]
  exact ((h.pd_cloth (by payfund []) i).value x).trans (by payfund [])

lemma last :
    FinalPattern p w.K w.Λ f (fun k => w.script f k (finalBeat p)) (w.ending f) where
  jet := (((w.ending_realizes hf).cloth (fun _ hk => w.solo_cloth hf hk)).jet_unit
    (by payfund [])).weaken (by payfund [Tuned.few w.list])
  supp := w.ending_supp hf
  sum := w.solo_sum hf
  chord x := ((w.chime_error hf).value x).trans (by payfund [])
  chord_pd := w.chime_pd hf

end Job

/-! ## Putting it all together -/

namespace Job

variable [LPGood p] (w : Job p) {f} (hf : w.Request f)
include hf

lemma story_amp
    {k} (hk : k ∈ w.Λ) {j i} (hj : j < p.rounds) (hi : i < p.modules) :
    Amp.StoryAmp w.a (oddFlag i) (carrier p (j + 1) k)
      (w.script f k (atBeat (j + 1) i)) (w.script f k (atBeat (j + 1) (i + 1))) := by
  have hb : (atBeat (j + 1) i).OK p := ⟨hj, hi.le⟩
  refine ⟨w.script_regular hf hk hb, fun _ => w.script_narrow hf hk hb rfl, ?_⟩
  intro x
  simp only [script, Beat.j]
  have hl := (w.scaleKey hk).snapped hj
  have hz := coeff_bound hl
  have hm := w.module_play (w.fits hf hk hb) (j + 1) hl hz (oddFlag i) x
  rw [boost] at hm
  refine err_chain hm (w.play_close _ _ hz (A := p.V ^ (-0.10 : ℝ)) ?_ x) (by payfund [])
  exact w.amp_error hk hj hi f

lemma story_sort {k : ℝ} (hk : k ∈ w.Λ) {j} (hj : j < p.rounds) :
    Amp.StorySort w.a (oddFlag j) (carrier p j k)
      (w.script f k (atBeat j p.modules)) (w.script f k (atBeat (j + 1) 0)) := by
  have hb : (atBeat j p.modules).OK p := ⟨hj.le, le_rfl⟩
  refine ⟨w.script_regular hf hk hb, ?_, ?_⟩
  · intro h x
    rw [(w.scaleKey hk).zero.mp h, w.sort_zero hf hj, sub_self, norm_zero]
    payfund []
  intro h
  rw [w.receiver_exact hf hk hj]
  exact ⟨w.script_narrow hf hk hb rfl, w.coupling hk hj (mt (w.scaleKey hk).zero.mpr h) hf⟩

lemma pattern :
    PatternOK w.d w.K w.Λ w.a f (w.code f)
      (fun j i k => w.script f k (.atBeat j i)) where
  start := w.start hf
  regular {j i} hj hi _ hk := w.script_regular hf hk
    (show (Beat.atBeat j i).OK p from ⟨hj, hi⟩)
  support {j i} hj hi _ hk _ hx :=
    (w.fits hf hk (show (Beat.atBeat j i).OK p from ⟨hj, hi⟩)).outside _ _ _ hx
  sort hj _ hk := w.story_sort hf hk hj
  amp hj hi _ hk := w.story_amp hf hk hj hi
  last := ⟨_, w.last hf⟩

end Job

end VorticityPreparation.LayerGeneration.Purify.Weave

namespace VorticityPreparation.LayerGeneration.Purify

open Weave VortexLayer

/-- Write a code which, on each admissible request, fits a nominal packet program.
The precondition on plates involves only shear data, not
a selection of individual packets. -/
public theorem write {p : TierBudgets} [LPGood p] {d K Λ} {s : Setting p}
    (hp : Plates s p.hard) (ha : LegalPath s) (hd : Port.OK d p)
    (hK : CanvasOK p d K) (hΛ : ListOK p Λ) :
    ∃ pre : Code, CanWrite p d K Λ pre ∧ ∀ f, RequestOK p d K Λ f →
      ∃ M, PatternOK d K Λ s f (pre f) M := by
  let w : Job p := ⟨s, d, K, Λ, ⟨ha, hp⟩, hd, hK, hΛ⟩
  exact ⟨w.code, w.writable, fun _ hf => ⟨_, w.pattern hf⟩⟩

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
