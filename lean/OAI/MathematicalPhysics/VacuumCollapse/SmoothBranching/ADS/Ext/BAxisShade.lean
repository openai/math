module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief

/-!
# Aperture geometry and the ruling oscillator

See ADS bchirp (WKB packets, oscillator inversion) and breact (tiles and
strips). Put the aperture signals, stave geometry, and stream operations
together. In particular we give tools for working on the face in patch
coordinates (through a wing), including:

* port, signal and guard facts, also jointly with a spectator;
* moving along a ruling toward the switch;
* moving a root when the tile shift and spacetime point move;
* pickup formulas, to calculate a wing sum without summing branches or
  worrying about duplicate coordinates.

We also use an extended gate. Through the gate we still have good pickup
formulas. We are careful about the region between the gate and the face;
for example, we don't assume that operations are identically zero there.

API contract: `Stave.ShadeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Stave Wing SlotAperture ZoomCalc

section
variable [Zoom]

namespace Stave

variable (s : Stave K)

/-- Patch leaf condition (modulo integer offsets). -/
def Leaf (clk : K) (e : Bool) (z : K) (l : Launch K) : Prop :=
  IntK (clk - Wing.sign e * (z - (s.wing e).theta l))

/-- Patch leaf coordinates with nonzero gate. -/
def Gated (clk : K) (e : Bool) (z : K) (a : Coord K) : Prop :=
  s.gate e z a ≠ 0 ∧ s.Leaf clk e z a.1

/-- Certificate for separating wings in the tiled case. -/
def Split (r : Gear) (s : Stave K) : Prop :=
  r.tiled = true → ∃ m : Mast, m.Legal r s

/-- A port interval for aperture use. -/
def Gear.belt (r : Gear) : Set K :=
  r.band (1/10) (9/10)

variable {s} {clk z : K} {e : Bool} {a : Coord K}

theorem Through.face (h : s.Through clk e z a) : s.Face e z a := h.1

theorem Through.leaf (h : s.Through clk e z a) : s.Leaf clk e z a.1 := h.2

theorem Through.gated (h : s.Through clk e z a) : s.Gated clk e z a :=
  ⟨by rw [h.face.gate_one]; exact one_ne_zero, h.leaf⟩

theorem Gated.leaf (h : s.Gated clk e z a) : s.Leaf clk e z a.1 := h.2

theorem Gated.gate_ne (h : s.Gated clk e z a) : s.gate e z a ≠ 0 := h.1

theorem Gated.shutter_ne (h : s.Gated clk e z a) : s.shutter e z a.1 ≠ 0 :=
  (mul_ne_zero_iff.mp h.1).1

theorem Gated.lining_ne (h : s.Gated clk e z a) : (s.wing e).lining a ≠ 0 :=
  (mul_ne_zero_iff.mp h.1).2

theorem Gated.shine_pos (h : s.Gated clk e z a) : 0 < (s.wing e).shine a.1 :=
  lt_trans (by norm_num) (shine_of_shutter h.shutter_ne)

theorem Gated.canvas_pos (h : s.Gated clk e z a) : 0 < (s.wing e).canvas a :=
  lt_trans (by norm_num) (canvas_of_lining h.lining_ne)

end Stave
end

/-! ## API -/

namespace Stave

local macro "∀wing " r:ident ppSpace g:ident ppSpace f:ident ", " e:term : term =>
  `(∀ [Zoom] {$r $g} {$f : Wing K}, Wing.Rich $r $g $f → $e)

local macro "∀stave " r:ident ppSpace s:ident ", " e:term : term =>
  `(∀ [Zoom] {$r} {g} {$s : Stave K}, Stave.Rich $r g $s → $e)

local macro "∀both " r:ident ppSpace s:ident ", " e:term : term =>
  `(∀stave $r $s, Split $r $s → $e)

local macro "∀family " ρ:ident ppSpace r:ident ppSpace s:ident ", " e:term : term =>
  `(∀ [Zoom] {$ρ : Type} [Finite $ρ] {$r} {g} {$s : ($ρ → K) → Stave K},
    Stave.Quality $r g $s → $e)

class ShadeTheory : Prop where
  -- Wing facts, including stream channels.
  fringe : ∀wing r g f, UniformZ r.b f.fringe
  lining : ∀wing r g f, UniformZ r.b f.lining
  tick : ∀wing r g f, UniformZ r.b (Function.uncurry f.tick)
  tick_eq : ∀wing r g f, ∀ l t, f.tick l t = difZ f.hinge (l, t) (0, 1)

  channel : ∀wing r g f, ∀ {l}, 0 < f.shine l → f.Channel l
  bent : ∀wing r g f, ∀ l, f.Bent l
  canvas_pass : ∀wing r g f, ∀ {l}, 0 < f.shine l →
    ∀ {s t}, f.Pass l s t → f.canvas (l, s) ≤ f.canvas (l, t)
  mate_pass : ∀wing r g f, ∀ {a b}, f.Mate a b → 0 < f.shine a.1 → 0 < f.canvas a →
    ∀ {t}, f.Pass a.1 a.2 t →
    f.Pass b.1 b.2 t ∧ f.Mate (a.1, t) (b.1, t)

  -- Aperture signals.
  shutter : ∀stave r s, ∀ e, Strip r (Function.uncurry (s.shutter e))
  glow : ∀stave r s, ∀ e, Strip r (Function.uncurry (s.glow e))
  taper : ∀stave r s, ∀ e, Strip r (Function.uncurry (s.taper e))
  gate : ∀stave r s, ∀ e, Strip r (Function.uncurry (s.gate e))

  open_move : ∀stave r s, ∀ {e z z' l l'}, s.Open e z l →
    High r.offset (z' - z) → High r.b (l' - l) → s.Open e z' l'
  face_move : ∀stave r s, ∀ {e z z' a a'}, s.Face e z a →
    High r.offset (z' - z) → High r.b (a' - a) → s.Face e z' a'
  belt : ∀stave r s, ∀ {e z l}, s.shutter e z l ≠ 0 → z ∈ r.belt
  belt_mem : ∀ [Zoom] {r : Gear}, r.Valid → ∀ {z}, z ∈ r.belt →
    z ∈ r.positive ∧ z ∈ r.window ∧ z ∈ r.band (-1) 1

  -- Deck and leaf facts.
  leaf_iff : ∀ [Zoom] {s : Stave K} {clk e z l},
    s.Leaf clk e z l ↔ IntK (z - (s.wing e).leaf e clk l)
  leaf_places : ∀stave r s, ∀ {clk e z a},
    s.Leaf clk e z a.1 → (s.wing e).Lit a →
    (s.wing e).Places e clk ((s.wing e).hit z a) ((s.wing e).leaf e clk a.1) a
  leaf_mate : ∀stave r s, ∀ {clk e z a z' a'},
    s.Leaf clk e z a.1 → (s.wing e).Lit a →
    s.Leaf clk e z' a'.1 → (s.wing e).Lit a' →
    (s.wing e).hit z a = (s.wing e).hit z' a' →
    (s.wing e).Mate a a' ∧ IntK (z - z')
  mate_gated : ∀stave r s, ∀ {clk e z a z' a'}, s.Gated clk e z a →
    (s.wing e).Mate a a' → IntK (z - z') → s.Gated clk e z' a'
  mate_through : ∀stave r s, ∀ {clk e z a z' a'}, s.Through clk e z a →
    (s.wing e).Mate a a' → IntK (z - z') → s.Through clk e z' a'
  gated_pick : ∀stave r s, ∀ {clk e z a}, s.Gated clk e z a →
    (s.wing e).Lit a ∧
    let f := s.wing e
    let x := f.hit z a
    flare 2 (f.chart.pad x) = 1 ∧
    ∀ j, f.chart.share j x ≠ 0 →
      let b := f.pick e clk j x
      f.Places e clk x b.1 b.2 ∧ f.Mate a b.2 ∧ IntK (z - b.1)

  -- Branch summation. For computing at a spacetime point, they use
  -- only leaf values mapping there. Working with the gated ones gives
  -- unique wing.
  same_wing : ∀both r s, ∀ {clk e e' z z' a a'},
    s.Gated clk e z a → s.Gated clk e' z' a' →
    (s.wing e).hit z a = (s.wing e').hit z' a' → e = e'
  sound_zero : ∀stave r s, ∀ {B : Type} [AddCommMonoid B] [Module KC B]
    {clk} {u : Bool → K → Coord K → B} {x},
    (∀ e z a, s.Leaf clk e z a.1 → (s.wing e).Lit a → (s.wing e).hit z a = x → u e z a = 0) →
    s.sound clk u x = 0
  sound_at_gate : ∀both r s, ∀ {B : Type} [AddCommMonoid B] [Module KC B]
    {clk} {u : Bool → K → Coord K → B},
    (∀ e z a, s.gate e z a = 0 → u e z a = 0) →
    ∀ {e z a}, s.Gated clk e z a →
    ∀ {v}, (∀ z' a', (s.wing e).Mate a a' → IntK (z - z') → u e z' a' = v) →
    s.sound clk u ((s.wing e).hit z a) = v

  -- Moves.
  face_pass : ∀stave r s, ∀ {e z a}, s.Face e z a →
    ∀ {t}, (s.wing e).Pass a.1 a.2 t → s.Face e z (a.1, t)
  gated_pass : ∀stave r s, ∀ {clk e z a}, s.Gated clk e z a →
    ∀ {t}, (s.wing e).Pass a.1 a.2 t → s.Gated clk e z (a.1, t)
  hitch : ∀stave r s, ∀ {clk e z a}, s.Through clk e z a →
    ∀ {clk' x' p}, 0 ≤ p → High (p + 10 * r.b) (clk' - clk) →
    High (p + r.pitch + 10 * r.b) (x' - (s.wing e).hit z a) →
    ∃ z' a', s.Through clk' e z' a' ∧ (s.wing e).hit z' a' = x' ∧
      High (p + r.b) (z' - z) ∧ High (p + r.pitch) (a' - a)

  -- Family properties: joint motion and signal regularity.
  open_joint : ∀family ρ r s, ∀ {v e z l}, (s v).Open e z l →
    ∀ {v' z' l'}, High r.b (v' - v) → High r.offset (z' - z) → High r.b (l' - l) →
    (s v').Open e z' l'
  face_joint : ∀family ρ r s, ∀ {v e z a}, (s v).Face e z a →
    ∀ {v' z' a'}, High r.b (v' - v) → High r.offset (z' - z) → High r.b (a' - a) →
    (s v').Face e z' a'
  hitch_joint : ∀family ρ r s, ∀ {v clk e z a}, (s v).Through clk e z a →
    ∀ {v' clk' x' p}, 0 ≤ p →
    High (p + r.pitch + 30 * r.b) (v' - v) → High (p + 30 * r.b) (clk' - clk) →
    High (p + r.pitch + 30 * r.b) (x' - ((s v).wing e).hit z a) →
    ∃ z' a', (s v').Through clk' e z' a' ∧ ((s v').wing e).hit z' a' = x' ∧
      High (p + r.b) (z' - z) ∧ High (p + r.pitch) (a' - a)

  tick_joint : ∀family ρ r s, ∀ e, UniformZ r.b
    (fun x : (ρ → K) × Coord K => ((s x.1).wing e).tick x.2.1 x.2.2)
  fringe_joint : ∀family ρ r s, ∀ e, UniformZ r.b
    (fun x : (ρ → K) × Coord K => ((s x.1).wing e).fringe x.2)
  lining_joint : ∀family ρ r s, ∀ e, UniformZ r.b
    (fun x : (ρ → K) × Coord K => ((s x.1).wing e).lining x.2)
  shutter_joint : ∀family ρ r s, ∀ e, Strip r
    (fun x : K × (ρ → K) × Launch K => (s x.2.1).shutter e x.1 x.2.2)
  glow_joint : ∀family ρ r s, ∀ e, Strip r
    (fun x : K × (ρ → K) × Launch K => (s x.2.1).glow e x.1 x.2.2)
  taper_joint : ∀family ρ r s, ∀ e, Strip r
    (fun x : K × (ρ → K) × Coord K => (s x.2.1).taper e x.1 x.2.2)
  gate_joint : ∀family ρ r s, ∀ e, Strip r
    (fun x : K × (ρ → K) × Coord K => (s x.2.1).gate e x.1 x.2.2)

namespace Rich

export Stave.ShadeTheory (shutter glow taper gate open_move face_move belt
  leaf_places leaf_mate mate_gated mate_through gated_pick same_wing
  sound_zero sound_at_gate face_pass gated_pass hitch)

end Rich

namespace Quality

export Stave.ShadeTheory (open_joint face_joint hitch_joint tick_joint fringe_joint
  lining_joint shutter_joint glow_joint taper_joint gate_joint)

end Quality
end Stave

namespace Wing.Rich

export Stave.ShadeTheory (fringe lining tick tick_eq channel bent canvas_pass mate_pass)

end Wing.Rich

/-! ## Consequences -/

namespace Stave.Rich

variable [Zoom] [ShadeTheory] {r : Gear} {s : Stave K} {g : K4 → M4}
    (hs : s.Rich r g) {clk : K} {e e' : Bool} {z z' : K} {a a' : Coord K}
include hs

omit [ShadeTheory] in
theorem face_lit (h : s.Face e z a) : (s.wing e).Lit a := by
  unfold Lit
  rw [(hs.pen e).aperture.light h.canvas_pos]
  exact bright_one

theorem face_port (h : s.Face e z a) :
    z ∈ r.positive ∧ z ∈ r.window ∧ z ∈ r.band (-1) 1 :=
  ShadeTheory.belt_mem hs.valid
    (hs.belt (e := e) (l := a.1) (by rw [h.toOpen.shutter_one]; exact one_ne_zero))

theorem through_pass (h : s.Through clk e z a)
    {t} (ht : (s.wing e).Pass a.1 a.2 t) : s.Through clk e z (a.1, t) :=
  ⟨hs.face_pass h.face ht, h.leaf⟩

theorem allows_pass {cut} (h : s.Allows clk cut e z a)
    {t} (ht : (s.wing e).Pass a.1 a.2 t) : s.Allows clk cut e z (a.1, t) :=
  ⟨hs.through_pass h.1 ht, h.2⟩

theorem gated_lit (h : s.Gated clk e z a) : (s.wing e).Lit a := (hs.gated_pick h).1

theorem gated_mates (h : s.Gated clk e z a) (h' : s.Gated clk e z' a')
    (hx : (s.wing e).hit z a = (s.wing e).hit z' a') :
    (s.wing e).Mate a a' ∧ IntK (z - z') :=
  hs.leaf_mate h.leaf (hs.gated_lit h) h'.leaf (hs.gated_lit h') hx

theorem through_mates (h : s.Through clk e z a) (h' : s.Through clk e z' a')
    (hx : (s.wing e).hit z a = (s.wing e).hit z' a') :
    (s.wing e).Mate a a' ∧ IntK (z - z') :=
  hs.gated_mates h.gated h'.gated hx

theorem mate_allows {cut} (hc : s.Saturated clk cut) (h : s.Allows clk cut e z a)
    (hm : (s.wing e).Mate a a') (hz : IntK (z - z')) :
    s.Allows clk cut e z' a' :=
  have ht := hs.mate_through h.1 hm hz
  ⟨ht, hc e z' a' ht ⟨e, z, a, h, (((hs.pen e).twins hm).hit hz).symm⟩⟩

variable (hp : s.Split r)
include hp

theorem through_same (h : s.Through clk e z a) (h' : s.Through clk e' z' a')
    (hx : (s.wing e).hit z a = (s.wing e').hit z' a') : e = e' :=
  hs.same_wing hp h.gated h'.gated hx

theorem gated_in_box {cut} (hc : s.Saturated clk cut) (h : s.Gated clk e z a)
    (hx : (s.wing e).hit z a ∈ s.box clk cut) : s.Allows clk cut e z a := by
  obtain ⟨e', z', a', ha, hx⟩ := hx
  obtain rfl := hs.same_wing hp h ha.1.gated hx
  obtain ⟨hm, hz⟩ := hs.gated_mates ha.1.gated h hx.symm
  exact hs.mate_allows hc ha hm hz

theorem saturated_of_deck {cut}
    (h : ∀ e z a, s.Allows clk cut e z a →
      ∀ z' a', (s.wing e).Mate a a' → IntK (z - z') → cut e z' a'.1) :
    s.Saturated clk cut := by
  rintro e z a ha ⟨e', z', a', ha', hx⟩
  obtain rfl := hs.through_same hp ha ha'.1 hx
  obtain ⟨hm, hz⟩ := hs.through_mates ha'.1 ha hx.symm
  exact h _ _ _ ha' _ _ hm hz

variable {B : Type} [AddCommMonoid B] [Module KC B]
  {u : Bool → K → Coord K → B} {v : B}

theorem sound_through (h : s.Through clk e z a)
    (hu : ∀ e z a, s.gate e z a = 0 → u e z a = 0)
    (hv : ∀ z' a', s.Through clk e z' a' →
      (s.wing e).hit z' a' = (s.wing e).hit z a → u e z' a' = v) :
    s.sound clk u ((s.wing e).hit z a) = v :=
  hs.sound_at_gate hp hu h.gated fun z' a' hm hz =>
    hv z' a' (hs.mate_through h hm hz) (((hs.pen e).twins hm).hit hz).symm

theorem sound_gate (h : s.Through clk e z a)
    (hv : ∀ z' a', s.Through clk e z' a' →
      (s.wing e).hit z' a' = (s.wing e).hit z a → u e z' a' = v) :
    s.sound clk (fun e z a => (s.gate e z a : KC) • u e z a) ((s.wing e).hit z a) = v := by
  apply hs.sound_through hp h
  · intro e z a ha
    rw [ha]
    simp
  · intro z a ha hx
    rw [ha.face.gate_one, hv z a ha hx]
    simp

omit hp in
theorem sound_outside
    {x} (hx : ∀ e z a, s.Through clk e z a → (s.wing e).hit z a ≠ x)
    (hu : ∀ e z a, ¬ s.Face e z a → u e z a = 0) : s.sound clk u x = 0 :=
  hs.sound_zero fun e z a hl _ hx' => hu e z a fun ha => hx e z a ⟨ha, hl⟩ hx'

end Stave.Rich

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
