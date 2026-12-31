module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Trig
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Restoring angular dependence

The `restore` map sends packets to physical fields (on the angular product
tile). Angular and tile derivatives on packets both transport to ordinary
derivatives of that field.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

/-! ## Periodicity and modes -/

section

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {p : Tile X} {b : Tile Y}

theorem TrigonometricField.Trig.turn {f : TrigonometricField p}
    {v w} (h : f.Trig v) (e : (2 * cpi) • v = w) :
    f.Periodic w := by
  rw [← e]
  exact fun _ hx hy => h.periodic hx hy (by simpa using wave_periodic 0)

namespace Deck

variable (d : Deck p b)

theorem voice_mode {v} (z : d.base v = 0) (a : d.θ v = 1) (b : d.ψ v = 0) (i f) :
    (d.voice i f).Mode v (Label.m i) := by
  intro x hx t hy
  rw [d.voice_apply _ _ hx, d.voice_apply _ _ hy, ← mul_assoc, ← wave_add]
  simp only [map_add, map_smul, z, a, b, smul_zero, add_zero, smul_eq_mul, mul_one]
  congr 2
  ring

theorem voice_periodic {v} (a : d.θ v = 0) (b : d.ψ v = 0) (i) {f}
    (h : TrigonometricField.Periodic (d.base v) f) : (d.voice i f).Periodic v := by
  intro x hx hy
  have y := d.dom hy
  rw [map_add] at y
  rw [d.voice_apply _ _ hx, d.voice_apply _ _ hy]
  simp only [map_add, a, b, add_zero]
  rw [h (d.dom hx) y]

theorem play_trig {v} (z : d.base v = 0) (a : d.θ v = 1) (b : d.ψ v = 0) (f) :
    (d.play f).Trig v := by
  rw [← (d.hasSum_play f).tsum_eq]
  exact TrigonometricField.Trig.tsum fun i => (d.voice_mode z a b i _).trig

theorem play_periodic {v} (a : d.θ v = 0) (b : d.ψ v = 0) {f}
    (h : Packet.Periodic (d.base v) f) : (d.play f).Periodic v := by
  rw [← (d.hasSum_play f).tsum_eq]
  exact tsum_induction TrigonometricField.Periodic.zero
    (fun _ _ => TrigonometricField.Periodic.add) (TrigonometricField.isClosed_periodic ..)
    fun i => d.voice_periodic a b i (h i)

theorem play_zPeriodic [Frame X] [Frame Y] (e : d.base Frame.ez = Frame.ez)
    (a : d.θ Frame.ez = 0) (b : d.ψ Frame.ez = 0)
    {r f} (h : Packet.ZPeriodic r f) : (d.play f).ZPeriodic r :=
  d.play_periodic (by rw [map_smul, a, smul_zero]) (by rw [map_smul, b, smul_zero]) (by
    rw [map_smul, e]; exact h)

end Deck

end

/-! ## Angular restoration -/

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

/-- Direct restoration, with just the angular variable and no dummy shift. -/
def Deck.direct (b : Tile X) : Deck (b.prod Tile.angular) b where
  base := .fst ..
  θ := .snd ..
  ψ := 0
  dom _ hx := hx.1
  cap _ hv := hv.1
  θ_cap _ hv := hv.2
  ψ_cap _ _ := norm_zero.trans_le zero_le_one

theorem Deck.direct_apply (i) (f : TrigonometricField b) {x} (hx : x ∈ (b.prod Tile.angular).dom) :
    (direct b).voice i f x = wave (Label.m i * x.2) * f x.1 := by
  rw [voice_apply _ _ _ hx]
  simp [direct]

namespace Packet

/-- Restore the angular factor and sum. -/
def restore : Packet b →L[𝓒] TrigonometricField (b.prod Tile.angular) :=
  (Deck.direct b).play

theorem restore_trig (p : Packet b) : TrigonometricField.Trig (0, 1) (restore p) :=
  (Deck.direct b).play_trig rfl rfl rfl p

theorem restore_jet {x} (hx : x ∈ (b.prod Tile.angular).dom) {D : Set X} {a} {f : Packet b}
    (hf : ∀ i, JetBound D (f i) x.1 a) :
    JetBound (D ×ˢ Tile.angular.cap) (restore f) x a :=
  (Deck.direct b).playJet (fun _ hv => hv.1) (fun _ hv => hv.2)
    (fun _ _ => norm_zero.trans_le zero_le_one) hx hf

lemma restore_apply (f : Packet b) {x} (hx : x ∈ (b.prod Tile.angular).dom) :
    restore f x = eval x.1 x.2 f :=
  (Deck.direct b).play_eval f hx rfl

lemma restore_apply' (f : Packet b) {x} (hx : x ∈ b.dom) (a : 𝓡) :
    restore f (x, a) = eval x a f := restore_apply _ ⟨hx, trivial⟩

lemma restore_bound (f : Packet b) : ‖restore f‖ ≤ ‖f‖ :=
  (Deck.direct b).norm_play_le f

@[simp] lemma restore_star (f : Packet b) : restore (star f) = star (restore f) :=
  (Deck.direct b).play_star f

@[simp] lemma restore_one : restore (1 : Packet b) = 1 :=
  (Deck.direct b).play_one

lemma restore_mul (f g : Packet b) : restore (f * g) = restore f * restore g :=
  (Deck.direct b).play_mul f g

lemma pd_restore (v : X × 𝓡) (f : Packet b) :
    TrigonometricField.pd v (restore f) = restore (pd v.1 f + (v.2 : 𝓒) • da f) :=
  (Deck.direct b).pd_play (v := v) rfl f

lemma restore_pd (v : X) (f : Packet b) :
    restore (pd v f) = TrigonometricField.pd (v, 0) (restore f) :=
  (Deck.direct b).play_pd (v := (v, 0)) rfl rfl rfl f

lemma restore_da (f : Packet b) : restore (da f) = TrigonometricField.pd (0, 1) (restore f) :=
  (Deck.direct b).play_da (v := (0, 1)) rfl rfl rfl f

/-! ## Properties of evaluation -/

/-- Evaluation only depends on the point of the angular circle,
including for nonstandard numbers of turns. -/
lemma eval_wave {a a' : 𝓡} (h : wave a = wave a') (x : X) (f : Packet b) :
    eval x a f = eval x a' f := by
  have e : (b.clip x, a') + (a - a') • ((0, 1) : X × 𝓡) = (b.clip x, a) := by simp
  rw [← eval_clip x a f, ← eval_clip x a' f, ← restore_apply' _ (b.clip_mem x),
    ← restore_apply' _ (b.clip_mem x), ← e]
  exact (restore_trig f).periodic ⟨b.clip_mem x, trivial⟩ (by rw [e]; exact ⟨b.clip_mem x, trivial⟩)
    (by rw [wave_sub, h, div_self (wave_ne_zero _)])

lemma reg_eval (f : Packet b) :
    RegularOn (fun x => eval x.1 x.2 f) (b.prod Tile.angular).dom :=
  (restore f).reg.congr fun _ hx => (restore_apply _ hx).symm

private lemma agree_restore (f : Packet b) {x} (m : x ∈ (b.prod Tile.angular).dom) :
    (fun y => eval y.1 y.2 f) =ᶠ[𝓝 x] restore f :=
  eventually_of_mem ((b.prod Tile.angular).isOpen.mem_nhds m)
    fun _ hy => (restore_apply _ hy).symm

lemma jet_eval (f : Packet b) {x : X × 𝓡} (hx : x.1 ∈ b.dom) :
    JetBound (b.prod Tile.angular).cap (fun y => eval y.1 y.2 f) x ‖f‖ := by
  have m : x ∈ (b.prod Tile.angular).dom := ⟨hx, trivial⟩
  exact (((restore f).jet m).mono (restore_bound _)).congr (agree_restore f m)

lemma diff_eval (f : Packet b) {x : X × 𝓡} (hx : x.1 ∈ b.dom) (d) :
    HasRegularDerivAlongAt x d (fun y => eval y.1 y.2 f)
      (eval x.1 x.2 (pd d.1 f + (d.2 : 𝓒) • da f)) := by
  have m : x ∈ (b.prod Tile.angular).dom := ⟨hx, trivial⟩
  refine ⟨(jet_eval f hx).reg, ?_⟩
  rw [dirDerivWithin_univ, (agree_restore f m).fderiv_eq,
    ← dirDerivWithin_univ, ← TrigonometricField.pd_apply _ _ m, pd_restore, restore_apply _ m]

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
