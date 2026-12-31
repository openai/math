module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln.Theory

/-!
# The pen device

The actual equations for the pilots, filters and page. The hard and mask
recipes of Armor, and tile action of Kiln, supply the ordinary pen chief;
this works at a snapshot and ignores movement guards.

See ADS bchirp, breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc

section
variable [Zoom] {s : Staff} (k : Key) (p : Snap s K)

/-- Device assembled from oscillator kits. -/
def Snap.assembled : Device s where
  hard ct cm := (Armor.hard k p ct cm).pilot k p .hard
  mask ct := (Armor.mask k p ct).pilot k p .mask
  tile := (Kiln.hornet k p).pilot k p .tile
  page := Armor.page p
  hardFilter ct cm := (Armor.hard k p ct cm).toFocus.filter
  maskFilter ct := (Armor.mask k p ct).toFocus.filter
  tileFilter := (Kiln.hornet k p).toFocus.filter

theorem Snap.assembled_free : p.free.assembled k = p.assembled k := by
  unfold Snap.assembled
  rw [Armor.hard_free, Armor.mask_free, Kiln.hornet_free, Armor.page_free]
  simp only [Hornet.pilot_free]

end

/-- Pen chief uses this concrete recipe. -/
class Equations [Chief] : Prop where
  device [Zoom] {s : Staff} (k : Key) (p : Snap s K) : p.device k = p.assembled k

@[instance_reducible] def makeChief : Chief where
  make := Snap.assembled
  free := Snap.assembled_free

theorem makeEquations : @Equations makeChief := by
  let := makeChief
  exact ⟨fun _ _ => rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.makeChief SmoothBranching.ADS.Ext.Pen.makeEquations

variable [Zoom] {s : Staff}

namespace Equations
variable [Chief] [Equations] (k : Key) (p : Snap s K)

theorem hard (ct cm) :
    (p.device k).hard ct cm = (Armor.hard k p ct cm).pilot k p .hard := by
  rw [device]; rfl

theorem hardFilter (ct cm) :
    (p.device k).hardFilter ct cm = (Armor.hard k p ct cm).toFocus.filter := by
  rw [device]; rfl

theorem mask (ct) :
    (p.device k).mask ct = (Armor.mask k p ct).pilot k p .mask := by
  rw [device]; rfl

theorem maskFilter (ct) :
    (p.device k).maskFilter ct = (Armor.mask k p ct).toFocus.filter := by
  rw [device]; rfl

theorem tile :
    (p.device k).tile = (Kiln.hornet k p).pilot k p .tile := by
  rw [device]; rfl

theorem tileFilter :
    (p.device k).tileFilter = (Kiln.hornet k p).toFocus.filter := by
  rw [device]; rfl

theorem page : (p.device k).page = Armor.page p := by
  rw [device]; rfl

theorem write : (p.device k).write = Armor.write p := by
  rw [device]; rfl

end Equations

/-! ## Use in a score -/

variable {t : Tune} {σ β ρ : Type}

namespace Rig
variable (r : Rig t σ β ρ s)

/-- Family of oscillator kits for the hard axis. -/
def hard : Hornet.Family r.seat.hard β ρ :=
  fun b θ => Armor.hard r.key (r.snap b) (θ r.seat.tile 0) (θ r.seat.mask 0)

/-- Family of oscillator kits for the mask axis. -/
def mask : Hornet.Family r.seat.mask β ρ :=
  fun b θ => Armor.mask r.key (r.snap b) (θ r.seat.tile 0)

/-- Family of oscillator kits for the tile axis. -/
def tile : Hornet.Family r.seat.tile β ρ :=
  fun b _ => Kiln.hornet r.key (r.snap b)

section
variable {r} {o : Setup t σ β ρ s} {B : Score.Board t σ β ρ}

theorem hard_stable (r : Rig t σ β ρ s) (b) (θ θ' : Clocks t.key)
    (h : ∀ c, r.seat.hard < c → θ c = θ' c) : r.hard b θ = r.hard b θ' := by
  unfold hard
  rw [h _ r.seat.hard_lt_tile, h _ r.seat.hard_lt_mask]

theorem Sound.hard_primed [Finite ρ] [Armor.Theory] (sr : r.Sound o B) (b θ) :
    (r.hard b θ).Primed r.key (r.snap b) .hard (θ r.seat.tile 0) :=
  (Armor.Theory.jacket (sr.ready b)).h_primed _ _

theorem Sound.hard_awake [Finite ρ] [Armor.Theory] (sr : r.Sound o B) :
    Hornet.Awake r.seat.hard r.hard where
  armed b θ := (sr.hard_primed b θ).armed
  stable := r.hard_stable

theorem mask_stable (r : Rig t σ β ρ s) (b) (θ θ' : Clocks t.key)
    (h : ∀ c, r.seat.mask < c → θ c = θ' c) : r.mask b θ = r.mask b θ' := by
  unfold mask
  rw [h _ r.seat.mask_lt_tile]

theorem Sound.mask_primed [Finite ρ] [Armor.Theory] (sr : r.Sound o B) (b θ) :
    (r.mask b θ).Primed r.key (r.snap b) .mask (θ r.seat.tile 0) :=
  (Armor.Theory.jacket (sr.ready b)).m_primed _

theorem Sound.mask_awake [Finite ρ] [Armor.Theory] (sr : r.Sound o B) :
    Hornet.Awake r.seat.mask r.mask where
  armed b θ := (sr.mask_primed b θ).armed
  stable := r.mask_stable

theorem tile_stable (r : Rig t σ β ρ s) (b) (θ θ' : Clocks t.key)
    (_h : ∀ c, r.seat.tile < c → θ c = θ' c) : r.tile b θ = r.tile b θ' := rfl

theorem Sound.tile_primed [Finite ρ] [Kiln.Theory] (sr : r.Sound o B) (b θ) :
    (r.tile b θ).Primed r.key (r.snap b) .tile 0 :=
  Kiln.Theory.primed (sr.ready b)

theorem Sound.tile_awake [Finite ρ] [Kiln.Theory] (sr : r.Sound o B) :
    Hornet.Awake r.seat.tile r.tile where
  armed b θ := (sr.tile_primed b θ).armed
  stable := r.tile_stable

end
end Rig

namespace Equations
variable [Chief] [Equations] (r : Rig t σ β ρ s)

theorem pilot_hard (b θ) :
    r.pilot 0 b θ = (r.hard b θ).pilot r.key (r.snap b) .hard :=
  hard r.key (r.snap b) (θ r.seat.tile 0) (θ r.seat.mask 0)

theorem pilot_mask (b θ) :
    r.pilot 1 b θ = (r.mask b θ).pilot r.key (r.snap b) .mask :=
  mask r.key (r.snap b) (θ r.seat.tile 0)

theorem pilot_tile (b θ) :
    r.pilot 2 b θ = (r.tile b θ).pilot r.key (r.snap b) .tile :=
  tile r.key (r.snap b)

end Equations

namespace Rig.Bonus
variable [Chief] [Equations] {r : Rig t σ β ρ s}
  {o : Setup t σ β ρ s} {B : Score.Board t σ β ρ} {G J : B.Page}

theorem hard_focus (h : r.Bonus o B G J) :
    Focus.Tint B.D (B.read G) r.seat.hard (fun b θ => (r.hard b θ).toFocus) :=
  h.hard_tint
    (fun b θ θ' he => congrArg Hornet.toFocus (r.hard_stable b θ θ' he))
    (fun b θ => (Equations.hardFilter r.key (r.snap b) (θ r.seat.tile 0) (θ r.seat.mask 0)).symm)

theorem mask_focus (h : r.Bonus o B G J) :
    Focus.Tint B.D (B.read G) r.seat.mask (fun b θ => (r.mask b θ).toFocus) :=
  h.mask_tint
    (fun b θ θ' he => congrArg Hornet.toFocus (r.mask_stable b θ θ' he))
    (fun b θ => (Equations.maskFilter r.key (r.snap b) (θ r.seat.tile 0)).symm)

theorem tile_focus (h : r.Bonus o B G J) :
    Focus.Tint B.D (B.read G) r.seat.tile (fun b θ => (r.tile b θ).toFocus) :=
  h.tile_tint
    (fun b θ θ' he => congrArg Hornet.toFocus (r.tile_stable b θ θ' he))
    (fun b _ => (Equations.tileFilter r.key (r.snap b)).symm)

end Rig.Bonus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
