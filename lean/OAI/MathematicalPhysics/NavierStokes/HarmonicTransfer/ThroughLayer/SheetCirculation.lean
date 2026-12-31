module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# String coefficient in terminal units

The selector along the stack is common between flight, focus and
emission, even for the auxiliary stages in through-source computation.
Here the coefficient includes the *variable stress*, not the possibly
larger fixed stress used in the combined jet of readouts.

We record this coefficient both as a field on string label q
and, as needed in some solvers, as a packet-valued coefficient
(in mode zero) in the full set of variables including q.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Skyline Slot Memory
open scoped FastPack

variable [Scale] [Params]

@[expose] def price (σ : 𝓡) : ℝ := ‖ChamberSolution.terminalCoeff σ‖

lemma price_small [FarApart] {σ : 𝓡} (h : ‖σ‖ ≤ sigLoose) :
    price σ ≤ scalePowerNorm (-100) := by
  unfold price ChamberSolution.terminalCoeff
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by tfast)

variable [Skyline]

@[expose] def string (σ : 𝓡) (b : Block) (i : Strip) (q : 𝓡) : 𝓡 :=
  ChamberSolution.terminalCoeff σ * thread b i q ^ 2

private lemma string_scale (σ b i q) : string σ b i q = σ * string 1 b i q := by
  simp only [string, ChamberSolution.terminalCoeff, one_mul, mul_assoc]

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

private lemma string_regular (σ b i) : Regular (string σ b i) := by
  unfold string
  have h := (SkylineLaw.thread_mask b i).reg
  fun_prop

private lemma string_jet (σ b i q) :
    JetBound {d | ‖d‖ ≤ 1} (string σ b i) q (price σ) := by
  have h := SkylineLaw.thread_mask b i
  refine ((JetBound.const _).mul ((h.cjet q).pow 2)).mono ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.norm_le q))

def stringFld (a : Band) (σ : 𝓡) (b : Block) (i : Strip) : TrigonometricField a.tile :=
  .of (fun q => string σ b i q) ⟨(string_regular σ b i).ofReal.mono (Set.subset_univ _),
    price σ, fun q _ => (string_jet σ b i q).ofReal.mono_set fun _ hv =>
      le_trans hv a.radius_lt.le⟩

lemma stringFld_apply {a : Band} (σ b i) {q} (hq : q ∈ a.dom) :
    stringFld a σ b i q = (string σ b i q : 𝓒) :=
  TrigonometricField.of_apply _ _ hq

lemma stringFld_real (a σ b i) : star (stringFld a σ b i) = stringFld a σ b i := by
  ext q hq
  rw [TrigonometricField.star_apply, stringFld_apply _ _ _ hq, star_ofReal]

lemma stringFld_scale (a σ b i) :
    stringFld a σ b i = σ • stringFld a 1 b i := by
  ext q hq
  rw [TrigonometricField.smul_apply, stringFld_apply _ _ _ hq, stringFld_apply _ _ _ hq,
    string_scale σ, map_mul, Algebra.smul_def]

lemma stringFld_jet {a : Band} (σ b i) {q} (hq : q ∈ a.dom) :
    JetBound {d | ‖d‖ ≤ 1} (stringFld a σ b i) q (price σ) := by
  refine (string_jet σ b i q).ofReal.congr ?_
  filter_upwards [a.tile.isOpen.mem_nhds hq] using fun _ hv => stringFld_apply _ _ _ hv

lemma stringFld_norm (a σ b i) : ‖stringFld a σ b i‖ ≤ price σ :=
  TrigonometricField.norm_le fun _ hv => (stringFld_jet _ _ _ hv).norm

/-! ## Packet version -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

def stringVol (a : Tile X) [CellCap a] (σ : 𝓡) : a.Vol :=
  fun b i => Pack.single 0 (TrigonometricField.snd (stringFld a.qBand σ b i))

variable {a : Tile X} [CellCap a]

lemma stringVol_eq (σ b i) : stringVol a σ b i =
    Pack.single 0 (TrigonometricField.snd (stringFld a.qBand σ b i)) := by unfold stringVol; rfl

lemma stringVol_spec (σ b i) {x} (hx : x ∈ a.qSlab.dom) :
    Packet.ev x (stringVol a σ b i) = Pack.single 0 (string σ b i x.2 : 𝓒) := by
  rw [stringVol_eq, Packet.ev_single, TrigonometricField.snd_apply _ hx, stringFld_apply _ _ _ hx.2]

lemma stringVol_scale (σ : 𝓡) : stringVol a σ = σ • stringVol a 1 := by
  funext b i
  simp only [Pi.smul_apply, stringVol_eq, stringFld_scale _ σ]
  rw [ContinuousLinearMap.map_smul_of_tower, Pack.single_smul]

lemma stringVol_real (σ : 𝓡) : star (stringVol a σ) = stringVol a σ := by
  funext b i
  rw [Pi.star_apply, Pi.star_apply, stringVol_eq]
  rw [Pack.star_single, neg_zero]
  congr 1
  exact congrArg TrigonometricField.snd (stringFld_real ..)

lemma stringVol_disc {f : 𝓡 → 𝓡} (hf : Disc f) : Disc (fun z => stringVol a (f z)) :=
  (hf.smul (.const _)).congr fun _ _ => (stringVol_scale _).symm

lemma stringVol_periodic [Frame X] (σ b i p) : (stringVol a σ b i).ZPeriodic p := by
  intro l x hx hx'
  have eq : (x + p • Frame.ez).2 = x.2 := by simp [Frame.ez_prod]
  rw [← Packet.ev_apply, ← Packet.ev_apply, stringVol_spec _ _ _ hx, stringVol_spec _ _ _ hx', eq]

end

variable {a : Tile TZ} [CellCap a]

lemma stringVol_pays [Memory.Theory] (c : Chart) (m : Atlas) (σ b i) {x} (hx : x ∈ a.qSlab.dom) :
    Packet.Pays (c.key m x) (stringVol a σ b i) (price σ) := by
  rw [stringVol_eq]
  apply Packet.Pays.to_mem
  apply Packet.Pays.single_zero hx
  refine Key.Sees.box (((stringFld_jet _ b i hx.2).comp_snd (R := c.dirQ x)
    (fun _ hd => le_trans hd.2 (inv_le_one_of_one_le₀ c.B_one))).congr ?_)
  filter_upwards [a.qSlab.isOpen.mem_nhds hx] using fun _ hv => TrigonometricField.snd_apply _ hv

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
