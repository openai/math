module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Forecasting

/-!
# Radial and angular masks on waveforms

ADS, `dann`, axial era; F.D9+11. Used e.g. to localize changes to
the last aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Engine.Kiln Place

variable [Zoom]

variable (f : KV 4 → K)

/-- Crop a waveform. -/
def crop {ι : Type} (u : Air → MP ι) : Air → MP ι :=
  fun a z => f z.2 • u a z

def cropField (g : Air → MF) : Air → MF :=
  fun a X => f X • g a X

section
variable {ι : Type} (u : Air → MP ι)

theorem crop_eq_shaded : crop f u = shaded (fun _ X => algebraMap K KC (f X)) u :=
  funext fun _ => funext fun _ => (algebraMap_smul ..).symm

variable [Finite ι]

theorem mode_crop (a k) : Clock.mode (crop f u a) k =
    cropField f (fun a => Clock.mode (u a) k) a := by
  funext X
  rw [crop_eq_shaded, shaded.mode, algebraMap_smul]
  rfl

theorem mean_crop (a) : Clock.mean (crop f u a) =
    cropField f (fun a => Clock.mean (u a)) a := by
  funext X
  rw [crop_eq_shaded, shaded.mean, algebraMap_smul]
  rfl

theorem osc_crop (a) : Clock.osc (crop f u a) = crop f (fun a => Clock.osc (u a)) a := by
  rw [crop_eq_shaded, shaded.osc, ← crop_eq_shaded]

end

variable [Request] [Design] [Forecast]

theorem seat_crop [E.Size] [Socket] {m} (u : Packet m) (d l) :
    seat (Function.uncurry (crop f u)) d l = f d.2.2 • seat (Function.uncurry u) d l :=
  fourierCoeffZ_smul_k (f d.2.2) (fun z : Label m => u d.1 (enc z.1 z.2 d.2.1, d.2.2)) l

/-- Frames (for constructing masks) via the more general
geometry of families. -/
theorem frames_of_aperture {b : Book} (h : b.Aperture) : Frames b := by
  intro g hg l
  have t := h.descent (U := Set.univ) (f := fun _ : K => g) (fun _ _ => hg)
    (l.comp LiftsOn.id.snd (fun _ e => e.2))
  exact t.comp ((LiftsOn.const 0).pair .id) (fun _ e => ⟨trivial, e⟩)

namespace Lid
variable {b : Book} {f} (hf : Lid b f)
include hf

theorem price_crop {ι : Type} {u : Air → MP ι} {r : ℝ} (hu : Price r u) :
    Price r (crop f u) := by
  intro a z
  simpa only [zero_add] using! (hf.price z.2).smul (hu a z)

theorem price_cropField {g : Air → MF} {r : ℝ} (hg : Price r g) :
    Price r (cropField f g) := by
  intro a X
  simpa only [zero_add] using! (hf.price X).smul (hg a X)

theorem dance {a a' φ} (hd : Dance b a a' φ) (X) : f (φ.pos X) = f X := by
  cases hd with
  | beat _ e => rw [e, Rotate.Iso.pos_ident]
  | rest _ e =>
      have q (t z) : (Rotate.Iso.az t z).pos X = AxK.shiftT t (AxK.rot z X) := by
        rw [Rotate.Iso.pos_az]
        funext i
        fin_cases i <;> rfl
      rw [e, Sky.turn, q, hf.period]

theorem flowing {g} (hg : b.Flowing g) : b.Flowing (cropField f g) := by
  intro a a' φ hd X hX
  show f (φ.pos X) • g a' _ = Rotate.Map.mat _ (f X • g a X)
  rw [hf.dance hd, map_smul, hg hd hX]

variable [E.Size]

theorem moving {u} (hu : b.Moving u) : b.Moving (crop f u) := by
  intro a a' φ hd θ θ' e X hX
  show f (φ.pos X) • u a' _ = Rotate.Map.mat _ (f X • u a (θ, X))
  rw [hf.dance hd, map_smul, hu hd e hX]

omit hf
variable [Socket]

structure Fits (f : KV 4 → K) (o : Office b) (e : Age) : Prop extends Lid b f where
  scalar : (o.hearth e).space (fun d => algebraMap K KC (f d.2.2))
  full : ∃ w, (o.hearth e).space.Full w

include hf in
theorem fits {o : Office b} {e} (k : Forecasting o e) : Fits f o e where
  toLid := hf
  full := ⟨_, k.full⟩
  scalar := by
    simp only [KC.algebraMap_apply]
    apply (k.scalar (f := fun _ X => (f X : KC))).2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hf.wide.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)).ofK
    · intro z a ha hd
      exact (hf.wide.hol z.2 ha.snd (fun _ ht => (High.snd (hd ht)).mono k.cid)).ofK
    · intro s hs a p hp
      exact (hf.wx _ _ k.blankDay hs hp).ofK

namespace Fits
variable {o : Office b} {e : Age} (h : Fits f o e)
include h

theorem has {u} (hu : (o.hearth e).Has u) : (o.hearth e).Has (crop f u) := by
  rw [crop_eq_shaded]
  exact hu.shade h.full.choose_spec h.scalar

theorem wave {u} (hu : (o.hearth e).Wave u) : (o.hearth e).Wave (crop f u) := by
  rw [crop_eq_shaded]
  exact hu.shade h.full.choose_spec h.scalar

theorem met {g} (hg : (o.hearth e).Met g) : (o.hearth e).Met (cropField f g) :=
  h.has hg

theorem packet_met {u} (hu : Packet.Met (o.hearth e) u) : Packet.Met (o.hearth e) (crop f u) := by
  rw [crop_eq_shaded]
  exact hu.shade h.full.choose_spec h.scalar

theorem cabin {u} (hu : Cabin o e u) : Cabin o e (crop f u) where
  has := h.has hu.has
  symm a z := (hu.symm a z).smul _
  move := h.moving hu.move
  vault nz := hu.vault (fun eq => nz (by rw [crop, eq, smul_zero]))

end Fits
end Lid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
