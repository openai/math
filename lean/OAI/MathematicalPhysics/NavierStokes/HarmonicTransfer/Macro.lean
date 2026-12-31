module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Macro packets

Modulations, time and space symbol rates, core support (Paper II §A7.3).
These are structural conditions: a macro packet is a packet whose time
and space envelopes admit certain derivative rates and whose carriers in
space are supported in corresponding cores. Size estimates are separate.

We also treat silence (vanishing on the early interval), important when
inverting transport operators.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

/-! ## Modulation -/

variable {u φ : X →L[𝓡] 𝓡}

/-- Bound on the phase derivative at cap scale; ensures the wave fits. -/
def Tile.PhaseOK (b : Tile X) (φ : X →L[𝓡] 𝓡) : Prop :=
  ∀ v ∈ b.cap, ‖φ v‖ ≤ 1

namespace Tile.PhaseOK

theorem wave (hw : b.PhaseOK φ) : b.Fits (fun x => wave (φ x)) := by
  let t := Tile.full 1 (by norm_num)
  have h : t.Fits AsymptoticField.wave := ⟨regular_wave, 1, fun x _ => cjet_wave x⟩
  exact h.comp (.linear φ (fun _ _ => trivial) (fun v hv => hw v hv))

theorem add (hu : b.PhaseOK u) (hw : b.PhaseOK φ) : b.PhaseOK (u + φ) :=
  fun v hv => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hu v hv) (hw v hv))

theorem neg (hw : b.PhaseOK φ) : b.PhaseOK (-φ) := fun v hv => (norm_neg _).trans_le (hw v hv)

theorem zero : b.PhaseOK 0 := fun _ _ => norm_zero.trans_le zero_le_one

theorem of_K {c : 𝓡} (hc : ‖c‖ ≤ ‖K‖)
    (hw : ∀ v ∈ b.cap, ‖φ v‖ ≤ ‖K‖⁻¹) : b.PhaseOK (c • φ) := by
  intro v hv
  rw [smul_apply, norm_smul]
  exact (mul_le_mul hc (hw v hv) (norm_nonneg _) (norm_nonneg _)).trans mul_inv_le_one

end Tile.PhaseOK

namespace TrigonometricField

/-- A pure plane wave, totalized. -/
def plane (φ : X →L[𝓡] 𝓡) : TrigonometricField b := build b (fun x => wave (φ x))

/-- Multiply by a plane wave (totalized; only used when the phase fits). -/
def modulate (w : X →L[𝓡] 𝓡) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  ContinuousLinearMap.mul 𝓒 _ (build b fun x => wave (w x))

theorem modulate_eq (φ : X →L[𝓡] 𝓡) (f : TrigonometricField b) :
    modulate φ f = plane φ * f := rfl

variable {x : X}

theorem plane_apply (hw : b.PhaseOK φ) (hx : x ∈ b.dom) :
    plane (b := b) φ x = wave (φ x) :=
  build_apply hw.wave hx

theorem modulate_apply (hw : b.PhaseOK φ) (f : TrigonometricField b) (hx : x ∈ b.dom) :
    modulate φ f x = wave (φ x) * f x := by
  rw [modulate_eq, mul_apply, plane_apply hw hx]

theorem pd_plane (hw : b.PhaseOK φ) (v : X) :
    pd (b := b) v (plane φ) = (cI * φ v) • plane φ := by
  refine ext fun x hx => ?_
  have h : plane (b := b) φ =ᶠ[𝓝 x] fun y => wave (φ y) :=
    Eventually.mono (b.isOpen.mem_nhds hx) fun _ hx => plane_apply hw hx
  have := b.model
  have := b.finite
  have hr := RegularAt.id (p := x)
  rw [pd_germ hx h, smul_apply, plane_apply hw hx, (hr.clm φ).cdr.dirDerivWithin_wave]
  rw [hr.cdr.dirDerivWithin_clm, dirDerivWithin_id_univ, smul_eq_mul]

theorem pd_modulate (hw : b.PhaseOK φ) (v : X) (f : TrigonometricField b) :
    pd v (modulate φ f) = modulate φ (pd v f + (cI * φ v) • f) := by
  rw [modulate_eq, pd_mul, pd_plane hw, add_comm, map_add, map_smul, modulate_eq, modulate_eq]
  rw [smul_mul_assoc]

theorem norm_modulate_apply (hw : b.PhaseOK φ) (f : TrigonometricField b) (x : X) :
    ‖modulate φ f x‖ = ‖f x‖ := by
  rw [← clip_apply (modulate φ f), modulate_apply hw _ (b.clip_mem x),
    norm_mul, norm_wave, one_mul, clip_apply]

theorem norm_modulate (hw : b.PhaseOK φ) (f : TrigonometricField b) : ‖modulate φ f‖ = ‖f‖ :=
  le_antisymm (norm_le fun _ _ => (norm_modulate_apply hw ..).trans_le (norm_apply_le ..))
    (norm_le fun _ _ => (norm_modulate_apply hw ..).symm.trans_le (norm_apply_le ..))

theorem modulate_zero_phase (f : TrigonometricField b) : modulate 0 f = f := by
  refine ext fun x hx => ?_
  rw [modulate_apply .zero _ hx]
  simp

theorem modulate_add_phase (hu : b.PhaseOK u) (hw : b.PhaseOK φ) (f : TrigonometricField b) :
    modulate (u + φ) f = modulate u (modulate φ f) := by
  refine ext fun x hx => ?_
  rw [modulate_apply (hu.add hw) _ hx, modulate_apply hu _ hx, modulate_apply hw _ hx]
  change wave (u x + φ x) * _ = _
  rw [wave_add, mul_assoc]

theorem modulate_mul (hu : b.PhaseOK u) (hw : b.PhaseOK φ) (f g : TrigonometricField b) :
    modulate (u + φ) (f * g) = modulate u f * modulate φ g := by
  rw [modulate_add_phase hu hw, modulate_eq, modulate_eq, modulate_eq, modulate_eq,
    mul_left_comm (plane φ) f, mul_assoc]

theorem modulate_comm (u φ : X →L[𝓡] 𝓡) (f : TrigonometricField b) :
    modulate u (modulate φ f) = modulate φ (modulate u f) :=
  mul_left_comm (plane u) (plane φ) f

theorem modulate_neg_star (hw : b.PhaseOK φ) (f : TrigonometricField b) :
    modulate (-φ) (star f) = star (modulate φ f) := by
  refine ext fun x hx => ?_
  rw [modulate_apply hw.neg _ hx, star_apply, star_apply, modulate_apply hw _ hx,
    star_mul', star_wave]
  rfl

/-! ## Silence -/

variable [Frame X]

/-- Silence: vanishing at early times. -/
def Silent (f : TrigonometricField b) : Prop :=
  ∀ x, x ∈ b.dom → Early (Frame.t x) → f x = 0

theorem isClosed_silent : IsClosed {f : TrigonometricField b | f.Silent} :=
  isClosed_zeroOn {x | Early (Frame.t x)}

namespace Silent
variable {f g : TrigonometricField b}

private theorem zeroOn (hf : Silent f) : ZeroOn {x | Early (Frame.t x)} f := hf

lemma zero : Silent (0 : TrigonometricField b) := fun _ _ _ => rfl

lemma neg (hf : Silent f) : Silent (-f) :=
  fun x hx he => by rw [neg_apply, hf _ hx he, neg_zero]

lemma add (hf : Silent f) (hg : Silent g) : Silent (f + g) :=
  hf.zeroOn.add hg

lemma sub (hf : Silent f) (hg : Silent g) : Silent (f - g) :=
  hf.zeroOn.sub hg

lemma smul {R : Type} [CommSemiring R] [Algebra R 𝓒] (hf : Silent f) (c : R) :
    Silent (c • f) :=
  fun x hx he => by rw [smul_apply, hf _ hx he, smul_zero]

lemma mul_left (hf : Silent f) (g : TrigonometricField b) : Silent (g * f) :=
  hf.zeroOn.mul_left _

lemma mul_right (hf : Silent f) (g : TrigonometricField b) : Silent (f * g) :=
  hf.zeroOn.mul_right _

lemma star (hf : Silent f) : Silent (star f) :=
  fun x hx he => by rw [star_apply, hf _ hx he, star_zero]

lemma pd (hf : Silent f) (d : X) : Silent (TrigonometricField.pd d f) :=
  hf.zeroOn.pd (isOpen_early.preimage Frame.t.continuous) _

end Silent

end TrigonometricField

/-! ## Envelopes -/

variable (w : Width) [Frame X]

namespace TrigonometricField

open HarmonicTransfer.Frame

/-- Strip out the temporal carrier. -/
def tenv (i : Label) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  modulate (Label.ω i • t)

/-- Strip out the axial carrier (the choice depends on width). -/
def zenv (i : Label) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  modulate (-w.κ i • z)

/-- The temporal envelope has the prescribed bandwidth. -/
def TSlow (i : Label) (f : TrigonometricField b) : Prop :=
  Rate et (fun _ => w.tRate) (tenv i f)

/-- The axial envelope has the prescribed local rate. -/
def ZSlow (i : Label) (f : TrigonometricField b) : Prop :=
  Rate ez (fun x => eRate w (t x) (z x)) (zenv w i f)

end TrigonometricField

namespace Packet

def TSlow (f : Packet b) : Prop := ∀ i, TrigonometricField.TSlow w i (f i)
def ZSlow (f : Packet b) : Prop := ∀ i, TrigonometricField.ZSlow w i (f i)

/-- Carrier-dependent support (nontrivial at nonzero axial frequency). -/
def Core (f : Packet b) : Prop :=
  ∀ i x, x ∈ b.dom → f i x ≠ 0 → ‖Frame.z x‖ * ‖w.κ i‖ ≤ ‖B‖

def Silent (f : Packet b) : Prop :=
  ∀ i, TrigonometricField.Silent (f i)

/-- Structural macro conditions (independent of amplitude). -/
structure Macro (f : Packet b) : Prop where
  t : TSlow w f
  z : ZSlow w f
  core : Core w f

/-- Real, silent macro packet. -/
structure Good (f : Packet b) : Prop where
  «macro» : Macro w f
  silent : Silent f
  real : star f = f

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
