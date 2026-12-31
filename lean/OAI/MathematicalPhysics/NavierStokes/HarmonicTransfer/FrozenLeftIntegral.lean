module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate

/-!
# Frozen left integral on coefficient fields

Before masking, it commutes exactly with envelope derivatives (as
a delay translation convolved with a modulated smooth kernel).
On a strip containing the mask, conjugating away the free phase
turns the kernel into one independent of speed.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame TrigonometricField
open scoped FastPack

variable [Scale]
attribute [-simp] norm_cpowN

namespace Compact

@[expose] public section

/-- Vanishes sufficiently far to the left. -/
def Left (f : Qpkt) : Prop :=
  ∀ i x, x ∈ qSlab.dom → z x < 0 → Real.exp Ex.b < ‖z x‖ → f i x = 0

namespace Frost

def mask := ccut B

def window := ccut (cpowN (2 * Ex.b))

def scan (f : TrigonometricField qSlab) (i : Label) (x : Coord) : 𝓒 :=
  (x.2 : 𝓒)⁻¹ * intervalIntegral 0 (cpowN (3 * Ex.b)) fun d =>
    window d * wave (Label.ω i * d / x.2) * f (setZ x (z x - d))

end Frost
end

namespace Frost

abbrev span := cpowN (3 * Ex.b)
abbrev sweep := uIcc 0 span

variable {d : 𝓡}

theorem rim (hd : d ∈ sweep) : 0 ≤ d ∧ ‖d‖ ≤ ‖span‖ := by
  rw [sweep, uIcc_of_le (cpowN_pos _).le] at hd
  exact ⟨hd.1, norm_mono hd.1 hd.2⟩

structure Kernel where
  k : 𝓡 → 𝓡
  reg : Regular k
  jet : ∀ d, JetBound {s | ‖s‖ ≤ 1} k d 1
  flat : k =ᶠ[𝓝 span] fun _ => 0

def Kernel.next (u : Kernel) : Kernel where
  k := dirDerivWithin univ 1 u.k
  reg := u.reg.cd uniqueDiffOn_univ 1
  jet d := (u.jet d).cd (by simp)
  flat := by
    filter_upwards [u.flat.eventuallyEq_nhds] with d hd
    rw [dirDerivWithin_congr_near hd, dirDerivWithin_const]

private abbrev radius := cpowN (2 * Ex.b)

def curtain : Kernel where
  k := window
  reg := regular_ccut radius
  jet d := (cjet_ccut (cpowN_pos _) d).mono_set
    (fun _ h => le_max_of_le_right (le_trans h (by tfast : 1 ≤ ‖radius‖)))
  flat := ((continuous_norm.tendsto span).eventually
    (lt_mem_nhds (show ‖radius‖ < ‖span‖ by tfast))).mono
      (fun _ => ccut_eq_zero_of_lt (cpowN_pos _))

theorem curtain_flat (hd : ‖d‖ < ‖radius‖) : curtain.next.k d = 0 := by
  have h : curtain.k =ᶠ[𝓝 d] fun _ => 1 :=
    ((continuous_norm.tendsto d).eventually (gt_mem_nhds hd)).mono
      (fun _ => ccut_eq_one_of_lt (cpowN_pos _))
  change dirDerivWithin univ 1 curtain.k d = 0
  rw [dirDerivWithin_congr_near h, dirDerivWithin_const]

/-! ## Oscillatory factor and delay -/

def osc (i : Label) (d : 𝓡) : QFld :=
  snd (lslice ((0, d), 0) (chirp (-i)))

variable {x : Coord} {f : QFld} {M : ℝ}

theorem osc_at (i) (hd : d ∈ sweep) (hx : x ∈ qSlab.dom) :
    osc i d x = wave (Label.ω i * d / x.2) := by
  have hy : ((0, d), 0) ∈ ySlab.dom := ⟨slab_mem.mpr Time.zero_mem, yBand.lo_mem⟩
  rw [osc, snd_apply _ hx, lslice_apply _ hy hx.2,
    chirp_apply (x := (((0, d), 0), x.2)) _ ⟨hy, hx.2⟩
    ((rim hd).2.trans (by tfast))]
  change wave (-(Label.ω (-i) * (d / x.2 - 0))) = _
  simp [mul_div_assoc]

def back (d : 𝓡) (x : Coord) := x + (-d) • ez

theorem back_map (d) : qSlab.Maps qSlab (back d) :=
  .affine (.id ..) _ (fun _ hx => Panel.step_ez_mem hx _) (fun _ hv => hv)

theorem back_dom (hx : x ∈ qSlab.dom) (d) : back d x ∈ qSlab.dom := Panel.step_ez_mem hx _

@[simp] theorem back_q (d x) : (back d x).2 = x.2 := by simp [back]

@[simp] theorem back_t (d x) : t (back d x) = t x := by simp [back]
@[simp] theorem back_z (d x) : z (back d x) = z x - d := by simp [back, sub_eq_add_neg]

theorem back_set (d x) : back d x = setZ x (z x - d) := by simp [back, setZ]

variable (u : Kernel) (i : Label)

def scanSweep : TrigonometricField.Sweep qSlab qSlab 0 span where
  pos x d := back d x
  weight x d := u.k d * wave (Label.ω i * d / x.2)
  mem _ hx _ _ := back_dom hx _
  le_one _ _ d _ := by simpa [norm_mul] using (u.jet d).norm
  ni_pos := NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.neg.smul (.const ez))
  ni_weight := (u.reg.ni.comp NearlyInternalOn.id.snd (mapsTo_univ ..)).ofReal.mul
    (((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd).div NearlyInternalOn.id.fst.snd
      (fun _ hp => q_ne hp.1)).wave
  fits _ hd f := (((osc i _).fits.congr (fun _ => osc_at i hd)).smul
    (u.k _ : 𝓒)).mul (f.fits.comp (back_map _))

def delay := (scanSweep u i).run

theorem delay_at (f) (hx : x ∈ qSlab.dom) :
    delay u i f x =
    intervalIntegral 0 span (fun d => u.k d * wave (Label.ω i * d / x.2) * f (back d x)) :=
  (scanSweep u i).run_apply f hx

theorem delay_bound (hx : x ∈ qSlab.dom) (h : ∀ d ∈ sweep, ‖f (back d x)‖ ≤ M) :
    ‖delay u i f x‖ ≤ ‖span‖ * M := by
  simpa only [delay, sub_zero] using (scanSweep u i).bound f hx h

theorem pd_osc {v : Coord} (hv : v.2 = 0 ∨ i = 0) (d) : pd v (osc i d) = 0 := by
  rcases hv with h | rfl
  · exact pd_snd_eq_zero _ h
  · rw [osc, neg_zero, chirp_zero]
    change pd v (1 : QFld) = _
    exact pd_const _ 1

theorem pd_delay (f) {v : Coord} (hv : v.2 = 0 ∨ i = 0) :
    pd v (delay u i f) = delay u i (pd v f) := by
  refine (scanSweep u i).pd_run_comm f v v (fun d hd => ?_)
  have ha (g) : (scanSweep u i).atom g d = (u.k d : 𝓒) • osc i d * pull (back_map d) g :=
    ext fun _ hx => by
      rw [Sweep.atom_apply _ _ hd hx, mul_apply, pull_apply _ _ hx, TrigonometricField.smul_apply,
        osc_at i hd hx]
      rfl
  rw [ha, ha, pd_mul, map_smul, pd_osc _ hv, smul_zero, zero_mul, zero_add,
    pd_pull _ _ _ v (fun _ _ => by unfold back; simp [dirDerivWithin])]

theorem star_delay (f) : star (delay u i f) = delay u (-i) (star f) :=
  ((scanSweep u i).run_star_of f (scanSweep u (-i)) rfl
    (fun _ _ _ _ => by simp [scanSweep, star_wave, neg_div])).symm

theorem unmodulated (f) (hx : x ∈ qSlab.dom) :
    delay u 0 f x = intervalIntegral 0 span (fun d => u.k d * f (back d x)) := by
  simpa using delay_at u 0 f hx

theorem conjugate (f) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    chirp i x * delay u i f x = delay u 0 (chirp i * f) x := by
  rw [delay_at _ _ _ hx, unmodulated _ _ hx]
  have ni : NearlyInternalOn (fun d => u.k d * wave (Label.ω i * d / x.2) * f (back d x)) sweep :=
    (scanSweep u i).ni f hx
  rw [← intervalIntegral_const_mul ni]
  refine intervalIntegral_congr (fun d hd => ?_)
  have hy := back_dom hx d
  have hs : ‖z (back d x)‖ ≤ ‖emissionTimescale‖ := by rw [back_z]; trop [hz, (rim hd).2]
  have eq : chirp i (back d x) = chirp i x * wave (Label.ω i * d / x.2) := by
    rw [chirp_apply i hy hs, chirp_apply i hx hz, back_t, back_z, back_q, ← wave_add]
    unfold phase
    congr 1
    ring
  rw [mul_apply, eq]
  ring

/-! ## Moving derivatives to the kernel (for label zero) -/

theorem delay_ni (f : QFld) (hx : x ∈ qSlab.dom) :
    NearlyInternalOn (fun d => u.k d * f (back d x)) sweep := by
  simpa [scanSweep] using (scanSweep u 0).ni f hx

theorem step_diff (f : QFld) (d) (hx : x ∈ qSlab.dom) :
    HasDerivAt (fun s => u.k s * f (back s x))
      (u.next.k d * f (back d x) - u.k d * pd ez f (back d x)) d := by
  have hu : HasRegularDerivAlongAt d 1 u.k (u.next.k d) := (u.reg.regAt univ_mem).cdat 1
  have along := f.along (g := fun s => back s x)
    (((hasDerivAt_id' d).neg.smul_const ez).const_add x) (back_dom hx d)
  rw [pd_smul_dir, neg_one_smul] at along
  simpa [sub_eq_add_neg] using! hu.ofReal.hasDerivAt.mul along

theorem move (f) :
    pd ez (delay u 0 f) = (u.k 0 : 𝓒) • f + delay u.next 0 f := by
  ext x hx
  have h := intervalIntegral_eq_sub (delay_ni u f hx)
    (fun d _ => (step_diff u f d hx).hasDerivWithinAt)
  rw [intervalIntegral_sub (delay_ni _ _ hx)
    (delay_ni _ _ hx), u.flat.self_of_nhds, map_zero, zero_mul,
    show back 0 x = x by simp [back]] at h
  rw [pd_delay _ _ _ (.inr rfl), unmodulated _ _ hx, TrigonometricField.add_apply, unmodulated _ _ hx,
    TrigonometricField.smul_apply, smul_eq_mul]
  linear_combination -h

theorem axial_rate (hx : x ∈ qSlab.dom) {r} (hr : 1 ≤ r)
    (hf : RateAt ez r f x M) (h : ∀ d ∈ sweep, ‖f (back d x)‖ ≤ M) :
    RateAt ez r (delay u 0 f) x (‖span‖ * M) := by
  intro n
  induction n generalizing u with
  | zero => simpa using delay_bound u 0 hx h
  | succ n ih =>
    rw [pdn_succ, move, map_add, map_smul,
      TrigonometricField.add_apply, TrigonometricField.smul_apply,
      smul_eq_mul, pow_succ]
    trop [hr, hf n, ih u.next, (u.jet 0).norm, hf.nonneg, one_le_pow₀ hr (n := n)]

/-! ## Mask -/

def hood := glaze (fun x => mask (z x))

theorem hood_tame : Tame (fun x => mask (z x)) :=
  .of_z _ (regular_ccut B) fun a => by rw [max_comm]; exact cjet_ccut (cpowN_pos _) a

theorem hood_at (hx : x ∈ qSlab.dom) : hood x = mask (z x) := hood_tame.eqn hx

theorem hood_bound (hx : x ∈ qSlab.dom) : ‖hood x‖ ≤ 1 := by
  rw [hood_at hx, norm_algebraMap']
  exact (cjet_ccut (cpowN_pos _) _).norm

theorem hood_zero (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) : hood x = 0 := by
  rw [hood_at hx, mask, ccut_eq_zero_of_lt (cpowN_pos _) hz, map_zero]

theorem hood_near (hx : x ∈ qSlab.dom) (hz : ‖z x‖ < ‖B‖) :
    hood =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [ev_dom hx, (z.continuous.norm.tendsto x).eventually (gt_mem_nhds hz)]
    with y hy h
  rw [hood_at hy, mask, ccut_eq_one_of_lt (cpowN_pos _) h, map_one]

/-- Multiply with the mask when the desired rate need only match that of
both factors on the strip. -/
theorem hood_rate {r s : Coord → ℝ} {v} (hr : ∀ x, 0 < r x) (hs : Rate v s hood)
    (hM : 0 ≤ M)
    (h : ∀ x ∈ qSlab.dom, ‖z x‖ ≤ ‖B‖ → r x = s x ∧ RateAt v (s x) f x M) :
    Rate v r (hood * f) := by
  obtain ⟨A, hA⟩ := hs
  refine ⟨A * M, fun x hx => ?_⟩
  rcases le_or_gt ‖z x‖ ‖B‖ with hz | hz
  · obtain ⟨e, hf⟩ := h x hx hz
    rw [e]
    exact (hA x hx).mul hf
  · apply RateAt.congr hx hx _ (RateAt.zero.mono_amp (hr x).le
      (mul_nonneg (hA x hx).nonneg hM))
    filter_upwards [ev_dom hx, (z.continuous.norm.tendsto x).eventually (lt_mem_nhds hz)]
      with _ hy h
    rw [mul_apply, hood_zero hy h, zero_mul, TrigonometricField.zero_apply]

/-! ## Symbol class -/

variable {w : Width}

theorem hood_conjugate (f) :
    chirp i * (hood * delay u i f) = hood * delay u 0 (chirp i * f) := by
  rw [mul_left_comm]
  ext x hx
  rw [mul_apply, mul_apply, mul_apply]
  rcases le_or_gt ‖z x‖ ‖B‖ with hz | hz
  · rw [conjugate _ _ _ hx (hz.trans (by tfast))]
  · rw [hood_zero hx hz, zero_mul, zero_mul]

theorem delay_zero_rate (hx : x ∈ qSlab.dom) {v r}
    (h : ∀ d ∈ sweep, RateAt v r f (back d x) M) :
    RateAt v r (delay u 0 f) x (‖span‖ * M) := by
  intro n
  rw [pdn_map (v := v) (fun g => pd_delay u 0 g (.inr rfl)), mul_assoc]
  exact delay_bound u 0 hx (fun d hd => h d hd n)

theorem hood_axial (hf : Rate ez (χ w) f) :
    Rate ez (fun x => normalRate w (z x)) (hood * delay u 0 f) := by
  obtain ⟨M, h⟩ := hf
  have hp := (h _ (qSlab.clip_mem 0)).nonneg
  apply hood_rate (fun _ => normal_pos ..) (hood_tame.axial w)
    (mul_nonneg (norm_nonneg span) hp)
  intro x hx hz
  exact ⟨(normal_B w hz).trans (x_B _ hz _).symm,
    axial_rate u hx ((le_phase hz).trans (phase_le_x ..)) (h x hx)
      (fun d _ => (h _ (back_dom hx d)).val)⟩

theorem hood_speed (hf : Rate eQ (Rq w) f) : Rate eQ (R w) (hood * delay u 0 f) := by
  have hs := (hood_tame.symbol (w := w)).unchirp_q
  rw [chirp_zero, one_mul] at hs
  obtain ⟨M, h⟩ := hf
  apply hood_rate (fun _ => rad_pos ..) hs
    (mul_nonneg (norm_nonneg span) (h _ (qSlab.clip_mem 0)).nonneg)
  intro x hx hz
  rw [Rq, q_B w hz, rad_B w hz]
  refine ⟨rfl, delay_zero_rate u hx (fun d hd => ?_)⟩
  have hy : ‖z (back d x)‖ ≤ ‖B‖ := by rw [back_z]; trop [hz, (rim hd).2]
  rw [← q_B w hy (back d x).2]
  exact h _ (back_dom hx d)

theorem delay_env (hf : EA w i (envRate w) f) :
    EA w i (envRate w) (delay u i f) := by
  have c : Function.Commute (E w i) (delay u i) := by
    intro g
    rw [E, E, map_sub, pd_delay _ _ _ (.inl snd_ez)]
    exact congrArg _ (map_smul (delay u i) (ik w i) g).symm
  obtain ⟨M, h⟩ := hf
  refine ⟨‖span‖ * M, fun x hx => rate_E.mpr (fun n => ?_)⟩
  rw [c.iterate_left n f, mul_assoc]
  refine delay_bound u i hx (fun d hd => ?_)
  have e : envRate w (back d x) = envRate w x := env_z w hx (by trop [(rim hd).2])
  rw [← e]
  exact rate_E.mp (h _ (back_dom hx d)) n

theorem hood_symbol (hf : Symbol w i f) : Symbol w i (hood * delay u i f) := by
  have s : ShortIf (w.κ i) (hood * delay u i f) := by
    intro x hx hz _
    rw [mul_apply, hood_zero hx (lt_trans (by tfast) hz), zero_mul]
  have ax := hood_axial u hf.x
  have q := hood_speed u hf.unchirp_q
  rw [← hood_conjugate] at ax q
  refine ⟨(t_chirp s.live).mp ?_, ?_, s,
    ax.mono (fun _ _ => (normal_pos ..).le) (fun _ _ => normal_le_x ..), ?_⟩
  · rw [hood_conjugate]
    obtain ⟨M, h⟩ := hf.unchirp_t
    exact (hood_tame.time w).mul
      ⟨‖span‖ * M, fun _ hx => delay_zero_rate u hx (fun d _ => h _ (back_dom hx d))⟩
  · rw [show zenv w i (hood * _) = _ by
      simpa using zenv_mul w 0 i hood (delay u i f)]
    exact (hood_tame.space w).mul (delay_env u i hf.z)
  · have h := (radial_of_rates ax q).star_chirp_mul (s.live.mul (chirp i))
    rwa [mul_left_comm, chirp_cancel] at h

/-! ## The packet operator -/

def row : QFld →ₗ[𝓒] QFld where
  toFun g := invFld * (hood * delay curtain i g)
  map_add' _ _ := by rw [map_add, mul_add, mul_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm, mul_smul_comm]; rfl

theorem row_eq (f) : row i f = invFld * (hood * delay curtain i f) := rfl

theorem row_bound (hx : x ∈ qSlab.dom) (h : ∀ d ∈ sweep, ‖f (back d x)‖ ≤ M) :
    ‖row i f x‖ ≤ ‖span‖ * M := by
  rw [row_eq, mul_apply, mul_apply, inv_at hx]
  trop [delay_bound curtain i hx h, hood_bound hx, norm_q hx]

theorem norm_row (f) : ‖row i f‖ ≤ ‖span‖ * ‖f‖ :=
  norm_le fun _ hx => row_bound i hx (fun _ _ => norm_apply_le ..)

/-- On the short core, neither cutoff nor speed contributes to dz. -/
theorem pd_inner (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ Real.exp Ex.b) (g) :
    pd ez (invFld * (hood * g)) x = invFld x * (hood x * pd ez g x) := by
  rw [pd_mul, pd_inv_zero snd_ez, zero_mul, zero_add, pd_mul, mul_apply,
    TrigonometricField.add_apply, mul_apply, pd_of_cdat hx
      (hood_near hx (hz.trans_lt (by tfast))) (.const _),
    zero_mul, zero_add, mul_apply]

end Frost

open Frost

/-- Left primitive along speed `q` with time frozen and `dt` replaced by
`-iω`. Includes an axial cutoff and is used for the inverse identity
around the core only. -/
public def fret : Qpkt →L[𝓒] Qpkt :=
  Pack.diag (fun i => (row i).mkContinuous _ (norm_row i)) (norm_nonneg span) norm_row

theorem fret_row (i p) : fret p i = row i (p i) := rfl

public theorem fret_formula (p i x) (hx : x ∈ qSlab.dom) :
    fret p i x = mask (z x) * scan (p i) i x := by
  rw [fret_row, row_eq, mul_apply, mul_apply, hood_at hx, inv_at hx, map_inv₀,
    mul_left_comm, delay_at _ _ _ hx, scan]
  simp only [back_set]
  rfl

variable {p : Qpkt} {i : Label} {x : Coord}

public theorem fret_part (r p) : fret (Pack.part r p) = Pack.part r (fret p) := by
  classical
  ext i : 1
  rw [fret_row, Pack.part_apply, Pack.part_apply, fret_row]
  split
  · rfl
  · rw [map_zero]

public theorem star_fret (p) : star (fret p) = fret (star p) := by
  have hi : star invFld = invFld := by ext x hx; simp [inv_at hx]
  have hh : star hood = hood := by ext x hx; simp [hood_at hx]
  ext i : 1
  simp only [Pack.star_apply, fret_row, row_eq, star_mul', hi, hh, star_delay, neg_neg]

public theorem fret_bound (hx : x ∈ qSlab.dom) {M}
    (h : ∀ s, s ≤ z x → ‖p i (setZ x s)‖ ≤ M) :
    ‖fret p i x‖ ≤ Real.exp (3 * Ex.b) * M := by
  rw [fret_row, ← norm_cpowN]
  apply row_bound i hx
  intro d hd
  rw [back_set]
  exact h _ (sub_le_self _ (rim hd).1)

theorem vanish (hx : x ∈ qSlab.dom) (h : ∀ d ∈ sweep, p i (back d x) = 0) :
    fret p i x = 0 := by
  rw [fret_row]
  simpa using row_bound (f := p i) (M := 0) i hx (fun d hd => by simp [h d hd])

public theorem Left.fret (h : Left p) : Left (fret p) := by
  intro i x hx hn hz
  apply vanish hx
  intro d hd
  have e : z (back d x) ≤ z x := by rw [back_z]; exact sub_le_self _ (rim hd).1
  exact h _ _ (back_dom hx d) (e.trans_lt hn) (hz.trans_le
    (by simpa only [norm_neg] using norm_mono (neg_nonneg.mpr hn.le) (neg_le_neg e)))

public theorem dz_fret (p i) {x} (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ Real.exp Ex.b) :
    Packet.dz (fret p) i x = fret (Packet.dz p) i x := by
  change pd ez (fret p i) x = _
  rw [fret_row, fret_row, row_eq, row_eq, pd_inner hx hz,
    pd_delay _ _ _ (.inl snd_ez)]
  rfl

/-! ## Right inverse on and left of the short core -/

theorem no_fringe (h : Left p) (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ Real.exp Ex.b) :
    delay curtain.next 0 (chirp i * p i) x = 0 := by
  rw [unmodulated _ _ hx]
  apply intervalIntegral_eq_zero_of_uIcc
  intro d hd
  rcases lt_or_ge ‖d‖ ‖radius‖ with he | he
  · rw [curtain_flat he, map_zero, zero_mul]
  · have hn : z (back d x) < 0 := by
      rw [back_z, sub_neg]
      exact lt_of_not_ge (fun hn => (norm_mono (rim hd).1 hn).not_gt (by trop [he, hz]))
    have hs : Real.exp Ex.b < ‖z (back d x)‖ := by rw [back_z]; trop [he, hz]
    rw [mul_apply, h _ _ (back_dom hx d) hn hs, mul_zero, mul_zero]

theorem on_core (h : Left p) (i) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ Real.exp Ex.b) :
    X i (fret p i) x = invFld x * p i x := by
  have live : Live i (fret p i) := by
    intro _ hy hs _
    rw [fret_row, row_eq, mul_apply, mul_apply, hood_zero hy (lt_trans (by tfast) hs),
      zero_mul, mul_zero]
  have nz : chirp i x ≠ 0 := norm_ne_zero_iff.mp ((norm_chirp_apply i x).symm ▸ one_ne_zero)
  have e := hood_near hx (hz.trans_lt (by tfast))
  apply mul_left_cancel₀ nz
  rw [← mul_apply (chirp i), ← unchirp_X live, fret_row, row_eq, mul_left_comm (chirp i),
    hood_conjugate, pd_inner hx hz, move,
    show curtain.k 0 = 1 from ccut_eq_one_of_lt (cpowN_pos _) (by tfast), map_one, one_smul,
    e.self_of_nhds, one_mul, TrigonometricField.add_apply,
    no_fringe h i hx hz, add_zero, mul_apply, mul_left_comm]

public theorem fret_eq (h : Left p) (i) {x} (hx : x ∈ qSlab.dom)
    (hs : z x < 0 ∨ ‖z x‖ ≤ Real.exp Ex.b) :
    x.2 * Packet.dz (fret p) i x - cI * Label.ω i * fret p i x = p i x := by
  change x.2 * pd ez (fret p i) x - iw i * _ = _
  rcases le_or_gt ‖z x‖ (Real.exp Ex.b) with hz | hz
  · rw [← q_mul_X hx, on_core h i hx hz, ← mul_assoc, q_inv hx, one_mul]
  · have hn := hs.resolve_right hz.not_ge
    have ev : fret p i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ev_dom hx, (z.continuous.tendsto x).eventually (gt_mem_nhds hn),
        (z.continuous.norm.tendsto x).eventually (lt_mem_nhds hz)] with _ hy n e
      exact h.fret _ _ hy n e
    rw [pd_of_cdat hx ev (.const _), ev.self_of_nhds, h _ _ hx hn hz,
      mul_zero, mul_zero, sub_self]

end Compact

open Compact Compact.Frost

variable {w : Width} {p : Qpkt}

public theorem Packet.Silent.fret (h : Packet.Silent p) : Packet.Silent (fret p) :=
  fun _ _ hx he => vanish hx (fun d _ => h _ _ (back_dom hx d) (by simpa))

public theorem CompactSym.fret (h : CompactSym w p) : CompactSym w (fret p) := by
  intro i
  rw [fret_row, row_eq]
  exact Symbol.inv.mul_left (hood_symbol curtain i (h i))

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
