module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Normalizer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConvergentFamilies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Pulses, spectra and Fourier probes

In solving the mismatch for emission (Paper II A.9), we work with pure or wide
envelopes on K labels. They are compactly supported in the axial core;
in particular their axial symbol rate is constant. We introduce the Fourier probes,
truncated integrals suitable for torque readings which recover the
whole-slice Fourier transform (times a phase) on these modes.
-/

open OAI.Analysis AsymptoticField.FourierTransform
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open AsymptoticField Set
open scoped FastPack

variable [Scale]

/-- Conditions on an envelope. The `z` bound is on its axial derivative
sequence even at off-core locations; to recover full packet macro bounds,
we also supply vanishing in `Era` in narrow class. -/
structure Pulse (w : Width) (u : TrigonometricField slab) : Prop where
  t : TrigonometricField.Rate Frame.et (fun _ => w.tRate) u
  z : TrigonometricField.Rate Frame.ez (fun _ => w.zMax) u
  short {t z} : t ∈ timeTile.dom → ‖B‖ / ‖K‖ < ‖z‖ → u (t, z) = 0

/-!
## Calculus on pulses

A macro packet on a K label demodulates to a pulse and conversely
(adding Era vanishing for the narrow class).
-/

section
open TrigonometricField
variable {w : Width} {u v : TrigonometricField slab}

private lemma K_pos : 0 < ‖K‖ := norm_pos_iff.mpr (cpowN_pos _).ne'

namespace Pulse

lemma zero : Pulse w 0 := ⟨.zero, .zero, fun _ _ => rfl⟩

lemma smul (h : Pulse w u) (a : 𝓒) : Pulse w (a • u) :=
  ⟨h.t.smul a, h.z.smul a, fun ht hz => by simp [h.short ht hz]⟩

lemma rsmul (h : Pulse w u) (a : 𝓡) : Pulse w (a • u) := by
  simpa only [algebraMap_smul] using! h.smul (algebraMap 𝓡 𝓒 a)

lemma star (h : Pulse w u) : Pulse w (star u) :=
  ⟨h.t.star, h.z.star, fun ht hz => by simp [h.short ht hz]⟩

lemma mul (h : Pulse w u) (h' : Pulse w v) : Pulse w (u * v) :=
  ⟨h.t.mul h'.t, h.z.mul h'.z, fun ht hz => by simp [h.short ht hz]⟩

lemma mul_time (h : Pulse w u) {a : TrigonometricField timeTile} (ha : Rate 1 (fun _ => w.tRate) a) :
    Pulse w (TrigonometricField.fst a * u) :=
  ⟨(Rectification.rate_t_fst ha).mul h.t, (Rectification.ZR.fst _ w.zMax_pos.le).mul h.z,
    fun ht hz => by simp [h.short ht hz]⟩

end Pulse

lemma Pulse.widen (h : Pulse .narrow u) (w) : Pulse w u :=
  ⟨Rectification.TR.widen h.t w, Rectification.ZR.relax h.z (norm_nonneg _) w.rho_le_zMax, h.short⟩

lemma demod_z_iff (i) (u : TrigonometricField slab) (R : ℝ) :
    Rate Frame.ez (fun _ => R) (demod i u) ↔
      Rate Frame.ez (fun _ => R) (zenv .narrow i u) := by
  rw [demod_comm]
  constructor
  · intro h
    simpa using h.map_const _ _ (dz_tenv (-i))
  · exact fun h => h.map_const _ _ (dz_tenv i)

private lemma max_z_iff (i) :
    Rate Frame.ez (fun _ => w.zMax) (demod i u) ↔
      Rate Frame.ez (fun _ => w.zMax) (zenv w i u) := by
  have hd : ‖w.κ i - Width.narrow.κ i‖ ≤ w.zMax := by
    cases w
    · rw [sub_self, norm_zero]; exact Width.narrow.zMax_pos.le
    · exact Width.wide.norm_κ_sub_k i
  rw [demod_z_iff]
  exact ⟨fun h => h.imp (fun _ k x hx => (k x hx).shiftZ hd),
    fun h => h.imp (fun _ k x hx => (k x hx).shiftZ (by rwa [norm_sub_rev]))⟩

lemma demod_t_iff (i) :
    Rate Frame.et (fun _ => w.tRate) (demod i u) ↔ TSlow w i u := by
  rw [demod, ContinuousLinearMap.comp_apply, TSlow]
  constructor
  · intro h
    simpa using h.map_const _ _ (dt_zenv .narrow (-i))
  · exact fun h => h.map_const _ _ (dt_zenv .narrow i)

lemma Pulse.recenter {i j} (h : Pulse .wide (demod i u)) (he : Label.tl i = Label.tl j) :
    Pulse .wide (demod j u) := by
  refine ⟨(demod_t_iff j).mpr ?_, (max_z_iff j).mpr ?_, ?_⟩
  · have eq : Label.ω i = Label.ω j := congrArg TL.ω he
    simpa only [TSlow, tenv, eq] using (demod_t_iff i).mp h.t
  · simpa only [zenv, Width.κ_wide, he] using (max_z_iff i).mp h.z
  · intro t z ht hz
    rw [demod_eq_zero]
    exact (demod_eq_zero ..).mp (h.short ht hz)

lemma Packet.Macro.pulse_demod {p : Skt} {l : Label} (hp : Packet.Macro w p) (hl : Label.isK l) :
    Pulse w (demod l (p l)) := by
  refine ⟨(demod_t_iff l).mpr (hp.t l), (max_z_iff l).mpr ?_, ?_⟩
  · exact (hp.z l).rate.mono (fun _ _ => (zRate_pos ..).le) (fun _ _ => zRate_le ..)
  · intro t z ht hz
    rw [demod_eq_zero]
    by_contra hne
    apply hz.not_ge
    rw [le_div_iff₀ K_pos, ← hl.norm_k, ← w.norm_κ_eq hl.not_low]
    exact hp.core l _ ⟨ht, trivial⟩ hne

lemma Pulse.short_demod {l} (h : Pulse w (demod l u)) {t z}
    (ht : t ∈ timeTile.dom) (hz : ‖B‖ / ‖K‖ < ‖z‖) : u (t, z) = 0 :=
  (demod_eq_zero ..).mp (h.short ht hz)

lemma Pulse.zSlow {l} (h : Pulse w (demod l u))
    (he : w = .narrow → ∀ ⦃t z⦄, t ∈ timeTile.dom → Era t → u (t, z) = 0) :
    ZSlow w l u := by
  refine Rectification.ZR.actualWidth (w := w) ((max_z_iff l).mp h.z) w.zMax_pos.le ?_
  rintro ⟨t, z⟩ hx hn
  rw [zenv_apply _ _ _ hx] at hn
  have ne := right_ne_zero_of_mul hn
  have hz := le_of_not_gt (fun h' => ne (h.short_demod hx.1 h'))
  have ht : ¬ (w = .narrow ∧ Era t) := fun h => ne (he h.1 hx.1 h.2)
  rw [eRate, eraRate, zRate_eq_K w hz, ite_eq_right ht, min_self]

lemma Packet.macro_of_pulse (p : Skt) (hp : ∀ l, Pulse w (demod l (p l)))
    (he : w = .narrow → ∀ l ⦃t z⦄, t ∈ timeTile.dom → Era t → p l (t, z) = 0) :
    Packet.Macro w p := by
  refine ⟨fun l => (demod_t_iff l).mp (hp l).t, fun l => (hp l).zSlow (fun hw => he hw l), ?_⟩
  intro l x hx hne
  have hz : ‖x.2‖ ≤ ‖B‖ / ‖K‖ := le_of_not_gt fun hz => hne ((hp l).short_demod hx.1 hz)
  exact (mul_le_mul_of_nonneg_left (w.norm_κ_le _) (norm_nonneg _)).trans
    ((le_div_iff₀ K_pos).mp hz)

end

/-!
## Slice Fourier analysis for K labels

A pulse gives, for each time, a test function sharply localized in both
space and frequency. In particular we may convert spectral bounds into
pointwise bounds with only a small loss. (For order zero factors of course
one can often avoid even this loss.)

These are tools for dispersion, impedance and wake estimates.
-/

variable {w : Width}

/-- Spectrum of a K slice. -/
structure KTest (w : Width) (k : 𝓡) (f : 𝓡 → 𝓒) : Prop where
  test : Test f
  short : Short f (‖B‖ / ‖K‖)
  spec {ξ} : w.zMax < ‖ξ - k‖ → cft f ξ = 0

lemma weighted_short {f : 𝓡 → 𝓒} {d M} (hs : Short f d) (hd : 0 ≤ d)
    (h : ∀ y, ‖y‖ ≤ d → ‖f y‖ ≤ M) : ∀ y, ‖y‖ * ‖f y‖ ≤ d * M := by
  simpa only [max_eq_left hd] using hs.weighted_bound (A := M) fun y => by
    rcases le_or_gt ‖y‖ d with hy | hy
    · exact h y hy
    · rw [hs hy, norm_zero]
      exact (norm_nonneg _).trans (h 0 (norm_zero.trans_le hd))

namespace KTest
variable {k : 𝓡} {f g : 𝓡 → 𝓒}

lemma sub (hf : KTest w k f) (hg : KTest w k g) : KTest w k (f - g) := by
  refine ⟨hf.test.sub hg.test, ?_, ?_⟩
  · intro x hx; rw [Pi.sub_apply, hf.short hx, hg.short hx, sub_self]
  · intro ξ hξ
    rw [cft_sub hf.test.whole hg.test.whole, Pi.sub_apply, hf.spec hξ, hg.spec hξ, sub_self]

lemma smul (hf : KTest w k f) (a : 𝓒) : KTest w k (a • f) := by
  refine ⟨hf.test.smul a, ?_, ?_⟩
  · intro x hx; simp [hf.short hx]
  · intro ξ hξ; simp [cft_smul hf.test.whole, hf.spec hξ]

lemma cd (hf : KTest w k f) (v : 𝓡) : KTest w k (AsymptoticField.dirDerivWithin univ v f) := by
  refine ⟨hf.test.cd v, hf.short.cd v, ?_⟩
  intro ξ hξ
  rw [cft_dirDerivWithin hf.test.reg hf.short, hf.spec hξ, mul_zero]

lemma modulate (hf : KTest w k f) (s : 𝓡) :
    KTest w (s + k) (fun z => wave (s * z) * f z) := by
  refine ⟨hf.test.modulate s, ?_, ?_⟩
  · intro x hx; simp [hf.short hx]
  · intro ξ hξ
    rw [cft_modulate]
    apply hf.spec
    rwa [sub_sub]

lemma short_cft (hf : KTest w 0 f) : Short (cft f) w.zMax :=
  fun _ hx => hf.spec (by rwa [sub_zero])

variable {A : ℝ}

lemma bound (hf : KTest w k f) (h : ∀ z, ‖f z‖ ≤ A) (ξ) :
    ‖cft f ξ‖ ≤ (‖B‖ / ‖K‖) * A :=
  norm_cft_le hf.test.whole (weighted_short hf.short (by positivity) (fun z _ => h z)) ξ

private lemma inv_zero (hf : KTest w 0 f) (h : ∀ ξ, ‖ξ‖ ≤ w.zMax → ‖cft f ξ‖ ≤ A)
    (z) : ‖f z‖ ≤ A := by
  rw [← hf.test.icft_cft]
  apply (norm_icft_le hf.test.cft.whole (weighted_short hf.short_cft w.zMax_pos.le h) z).trans
  apply mul_le_of_le_one_left ((norm_nonneg _).trans (h 0 (by rw [norm_zero]; exact w.zMax_pos.le)))
  exact w.zMax_le

/-- From spectral bound to pointwise bound. First modulate to base band
so that the inverse estimate pays only the band width. -/
lemma inv (hf : KTest w k f) (h : ∀ ξ, ‖ξ - k‖ ≤ w.zMax → ‖cft f ξ‖ ≤ A) (z) : ‖f z‖ ≤ A := by
  have hm := hf.modulate (-k)
  rw [neg_add_cancel] at hm
  have hu : ‖wave (-k * z) * f z‖ ≤ A := by
    apply hm.inv_zero (z := z)
    intro ξ hξ
    rw [cft_modulate]
    exact h _ (by simpa using hξ)
  simpa using hu

end KTest

variable {t : 𝓡} {u : TrigonometricField slab}

namespace TrigonometricField

private lemma axial_eq (u : TrigonometricField slab) (ht : t ∈ timeTile.dom) :
    (fun z => u (t, z)) = lslice t u :=
  funext fun _ => (lslice_apply u ht trivial).symm

lemma dirDerivWithin_slice (u : TrigonometricField slab) (ht : t ∈ timeTile.dom) :
    dirDerivWithin univ 1 (fun z => u (t, z)) = (fun z => dz u (t, z)) := by
  rw [axial_eq u ht, axial_eq _ ht]
  funext z
  rw [← pd_apply _ _ (show z ∈ zTile.dom from trivial), pd_lslice]
  rfl

lemma regular_slice (u : TrigonometricField slab)
    (ht : t ∈ timeTile.dom) : Regular (fun z => u (t, z)) := by
  rw [axial_eq u ht]
  exact (lslice t u).reg

lemma test_slice (ht : t ∈ timeTile.dom) {R} (h : Short (fun z => u (t, z)) R) :
    Test (fun z => u (t, z)) := by
  refine ⟨regular_slice u ht, ?_, ?_⟩
  · exact ⟨R, h⟩
  · rw [axial_eq u ht]
    refine ⟨‖K‖, ‖lslice t u‖, fun z => ((lslice t u).jet trivial).mono_set ?_⟩
    intro v hv
    show ‖v‖ ≤ ‖K‖⁻¹
    rw [← one_div]
    exact (le_div_iff₀ (norm_pos_iff.mpr (cpowN_pos _).ne')).mpr hv

lemma band_slice (ht : t ∈ timeTile.dom) {r : ℝ} (hr : 0 < r)
    (h : Rate Frame.ez (fun _ => r) u) : Band (fun z => u (t, z)) r := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun z => ?_⟩
  have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  apply ((rateAt_right_iff_cjet hr hx).mp (hA _ hx)).mono_set
  intro v hv
  show ‖v‖ ≤ r⁻¹
  rw [← one_div]
  exact (le_div_iff₀ hr).mpr hv

end TrigonometricField

lemma KTest.of_demod {l} (ht : t ∈ timeTile.dom)
    (hs : Short (fun z => u (t, z)) (‖B‖ / ‖K‖))
    (hz : TrigonometricField.Rate Frame.ez (fun _ => w.zMax) (TrigonometricField.zenv .narrow l u)) :
    KTest w (Label.k l) (fun z => u (t, z)) := by
  have h := TrigonometricField.test_slice ht hs
  have h' := TrigonometricField.band_slice ht w.zMax_pos hz
  have he : (fun z => TrigonometricField.zenv .narrow l u (t, z)) =
    (fun z => wave (-Label.k l * z) * u (t, z)) :=
    funext fun _ => TrigonometricField.zenv_apply .narrow l u ⟨ht, trivial⟩
  rw [he] at h'
  refine ⟨h, hs, fun {ξ} hξ => ?_⟩
  have h'' := h'.short_cft (h.modulate _) w.zMax_pos.le hξ
  rwa [cft_modulate, sub_neg_eq_add, sub_add_cancel] at h''

lemma Pulse.kTest_of_demod {l} (hu : Pulse w (demod l u)) (ht : t ∈ timeTile.dom) :
    KTest w (Label.k l) (fun z => u (t, z)) :=
  .of_demod ht (fun _ => hu.short_demod ht) ((demod_z_iff ..).mp hu.z)

lemma Pulse.kTest (hu : Pulse w u) (ht : t ∈ timeTile.dom) :
    KTest w 0 (fun z => u (t, z)) := by
  rw [← map_zero Label.k]
  exact Pulse.kTest_of_demod (by rwa [demod_zero]) ht

lemma Packet.Macro.kTest {p : Skt} {l : Label} (hp : Packet.Macro w p) (hl : Label.isK l)
    (ht : t ∈ timeTile.dom) : KTest w (Label.k l) (fun z => p l (t, z)) :=
  (hp.pulse_demod hl).kTest_of_demod ht

lemma KTest.cft_demod {l} (hf : KTest w (Label.k l) (fun z => u (t, z)))
    (ht : t ∈ timeTile.dom) (q : 𝓡) :
    cft (fun z => demod l u (t, z)) q =
      wave (Label.ω l * t) * cft (fun z => u (t, z)) (Label.k l + q) := by
  let a := wave (Label.ω l * t)
  let v := a • fun z => u (t, z)
  have he : (fun z => demod l u (t, z)) = (fun z => wave (-Label.k l * z) * v z) := by
    exact funext fun _ => demod_apply _ _ ⟨ht, trivial⟩
  rw [he, cft_modulate, sub_neg_eq_add, show q + Label.k l = _ from add_comm _ _]
  erw [cft_smul hf.test.whole]
  rfl

lemma KTest.dz {k} (hf : KTest w k (fun z => u (t, z))) (ht : t ∈ timeTile.dom) :
    KTest w k (fun z => TrigonometricField.dz u (t, z)) := by
  rw [← TrigonometricField.dirDerivWithin_slice u ht]
  exact hf.cd 1

lemma KTest.cft_dz {k} (hf : KTest w k (fun z => u (t, z))) (ht : t ∈ timeTile.dom) (ξ) :
    cft (fun z => TrigonometricField.dz u (t, z)) ξ = cI * ξ * cft (fun z => u (t, z)) ξ := by
  rw [← TrigonometricField.dirDerivWithin_slice u ht,
    cft_dirDerivWithin hf.test.reg hf.short, map_one, mul_one]

/-!
## Truncated Fourier transform for torque calculations

The core cut is at `edge`. Our probes integrate up to this cut.
On short fields (e.g., pressure) this really gives the Fourier
coefficient, with temporal carrier phase. Keeping finite integration limits is convenient
when
field products can persist to the right of the cut.
-/

namespace Spin

open scoped FastCol

/-- Torque section, downstream of the short pulses. -/
abbrev edge : 𝓡 := cpowN Ex.b

/-- A section left even of response terms. -/
abbrev upstream : 𝓡 := -cpowN (2 * Ex.b)

lemma upstream_neg : upstream < 0 := neg_neg_of_pos (cpowN_pos _)

lemma short_edge : ‖B‖ / ‖K‖ < ‖edge‖ := by tfast

lemma edge_upstream : Real.exp Ex.b < ‖upstream‖ := by
  rw [upstream, norm_neg]
  tfast

lemma left_or_core {z} (hz : z ∈ uIcc upstream edge) :
    ‖z‖ ≤ Real.exp Ex.b ∨ (z < 0 ∧ Real.exp Ex.b < ‖z‖) := by
  refine or_iff_not_imp_left.mpr fun h => ⟨?_, not_le.mp h⟩
  by_contra! h'
  rw [uIcc_of_le (le_of_lt (upstream_neg.trans (cpowN_pos _)))] at hz
  exact h ((AsymptoticField.norm_mono h' hz.2).trans (by tfast))

/-- Fourier probe with temporal envelope factor. Here `ξ` is full
frequency (not the detuning). -/
def probe (t : 𝓡) (i : Label) (ξ : 𝓡) : TrigonometricField slab →ₗ[𝓒] 𝓒 :=
  let u := TrigonometricField.lslice (a := timeTile) (b := zTile) t
  let e z := wave (Label.ω i * t + -ξ * z)
  have he : Regular e := by unfold e; fun_prop
  have h (f) : NearlyInternalOn (fun z => e z * u f z) (uIcc upstream edge) :=
    (he.mul (u f).reg).ni.mono (subset_univ _)
  { toFun := fun f => intervalIntegral upstream edge (fun z => e z * u f z)
    map_add' := by
      intro f g
      simpa only [map_add, TrigonometricField.add_apply,
        mul_add] using intervalIntegral_add (h f) (h g)
    map_smul' := by
      intro c f
      simp only [map_smul, TrigonometricField.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_left_comm _ c]
      exact intervalIntegral_const_mul (h f) c }

lemma probe_apply (ht : t ∈ timeTile.dom) (i : Label) (ξ : 𝓡) (f : TrigonometricField slab) :
    probe t i ξ f = intervalIntegral upstream edge
      (fun z => wave (Label.ω i * t + -ξ * z) * f (t, z)) :=
  intervalIntegral_congr fun _ _ => congrArg _ (TrigonometricField.lslice_apply f ht trivial)

lemma probe_bound (ht : t ∈ timeTile.dom) (i : Label) (ξ : 𝓡) {f : TrigonometricField slab} {M : ℝ}
    (h : ∀ z ∈ uIcc upstream edge, ‖f (t, z)‖ ≤ M) :
    ‖probe t i ξ f‖ ≤ Real.exp (2 * Ex.b) * M := by
  have hr : Regular fun z => wave (Label.ω i * t + -ξ * z) * f (t, z) :=
    .mul (by fun_prop) (f.regular_slice ht)
  rw [probe_apply ht]
  refine (norm_intervalIntegral_le (A := M) (hr.ni.mono (subset_univ _)) ?_).trans ?_
  · simpa using h
  · refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (h _ left_mem_uIcc))
    rw [upstream, sub_neg_eq_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
    tfast

lemma probe_eq (ht : t ∈ timeTile.dom) (i : Label) (ξ : 𝓡) {f : TrigonometricField slab}
    {k : 𝓡} (hf : KTest w k (fun z => f (t, z))) :
    probe t i ξ f = wave (Label.ω i * t) * cft (fun z => f (t, z)) ξ := by
  have hu := hf.modulate (-ξ)
  rw [probe_apply ht, cft,
    hu.test.whole.eq_intervalIntegral_of_short hu.short upstream_neg (cpowN_pos _)
      (lt_trans (by tfast) edge_upstream) short_edge,
    ← intervalIntegral_const_mul hu.test.whole.on]
  simp only [wave_add, mul_assoc]

lemma probe_carrier (ht : t ∈ timeTile.dom) {i : Label} {f : TrigonometricField slab}
    (hf : KTest w (Label.k i) (fun z => f (t, z))) (u : 𝓡) :
    probe t i (Label.k i + u) f = cft (fun z => demod i f (t, z)) u := by
  rw [probe_eq ht _ _ hf, hf.cft_demod ht]

lemma probe_dz (ht : t ∈ timeTile.dom) (i : Label) (ξ : 𝓡) {f : TrigonometricField slab}
    {k : 𝓡} (hf : KTest w k (fun z => f (t, z))) :
    probe t i ξ (TrigonometricField.dz f) = cI * ξ * probe t i ξ f := by
  rw [probe_eq ht _ _ (hf.dz ht), hf.cft_dz ht, probe_eq ht _ _ hf, mul_left_comm]

/-- Probe as a linear map on slab packets. -/
def sProbe (t : 𝓡) (l : Label) (ξ : 𝓡) : Skt →ₗ[𝓒] 𝓒 :=
  (probe t l ξ).comp (Pack.proj 𝓒 l).toLinearMap

lemma sProbe_apply (t l ξ f) : sProbe t l ξ f = probe t l ξ (f l) := rfl

open Label Packet
variable {l : Label}

lemma probe_inv {f : TrigonometricField slab} {k} (hf : KTest w k (fun z => f (t, z)))
    (l) (ht : t ∈ timeTile.dom) {M : ℝ}
    (h : ∀ ξ, ‖ξ - k‖ ≤ w.zMax → ‖probe t l ξ f‖ ≤ M) (z) :
    ‖f (t, z)‖ ≤ M :=
  hf.inv (fun ξ hξ => by simpa [probe_eq ht l _ hf] using h ξ hξ) z

lemma probe_imp {p : Skt} (hp : Macro w p) (hl : isK l) (ht : t ∈ timeTile.dom) (ξ) :
    sProbe t l ξ (Frozen.impOp p) = Frozen.impA l ξ * sProbe t l ξ p := by
  rw [sProbe_apply, Frozen.impOp_coeff, Frozen.impAt_apply, Frozen.impA_symbol, add_mul, mul_assoc,
    map_add, map_smul, map_smul, probe_dz ht _ _ (hp.kTest hl ht)]
  rfl

end Spin

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
