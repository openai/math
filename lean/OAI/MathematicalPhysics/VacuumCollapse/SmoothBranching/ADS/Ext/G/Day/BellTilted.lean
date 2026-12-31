module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellSingles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day.CubicLaurentCrest

/-!
# Phases in a tilted ruling

For a slot contributing to the cubic target (even, mirror zero),
we allow phases belonging to the *tilted* pencil, agreeing through
the window on the wall. They are appropriate for the Laurent
calculation, in particular admitting analytic dependence (of the
scaled phase and the symbol data) through a vanishing dilation
parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Bell
open scoped Matrix

variable [Zoom] (d : Day)

def crestμ (i : Fin 3) (a : K) := a^2 / (2*K.pi * lambda i)

/-- Sum of the triad phases (when the clocks sum to zero). -/
def crestTotal (m : WSlot K) (s : Bool) (x : KV 4) :=
  d.crestLaunch m s x + m.wavenumber 1 * d.W (Tilt.snap m.ell) s m.tilt x

/-- Working at the rate of the slot or above, the diffraction
corrections themselves give only soft waves. -/
abbrev crestMesh (m : WSlot K) :=
  Mesh.disc (pitchRate m.index) (d.booth.Ice d.ret)

structure CrestVerse (m : WSlot K) (i : Fin 3) (j : K) (s : Bool) : Prop where
  fst : Fringe d.soloIce.pad 0 (d.crestA m i s)
  snd : Fringe d.soloIce.pad (-0.01) (d.crestB m i s)
  thd : Fringe d.soloIce.pad (-0.12) (d.crestC m i j s)
  wall {x} : z x = 0 → d.listening s m.chord x →
    d.crest m i j s (d.now.alpha 1 m) x = d.booth.wallPhase d.now 1 (m, i.val, j) x
  meets (a s') {x} : z x = 0 →
    d.crest m i j s a x = d.crest m i j s' a x
  period (a) : Tiles d.booth.trueSpace (d.crest m i j s a)
  compare : Fringe d.soloIce.pad (-pitchRate m.index)
    (fun x => d.crest m i j s (d.now.alpha 1 m) x - d.currentPhase (m, i.val, j) s x)
  wave : Fringe (d.crestMesh m).pad 0
    (fun x => KC.wave (d.crest m i j s (d.now.alpha 1 m) x - d.currentPhase (m, i.val, j) s x))

structure CrestSong (m : WSlot K) : Prop where
  verse (i) {j} : j ∈ d.now.harmonics.set → ∀ s, d.CrestVerse m i j s
  triad (j : Fin 3 → K) : (∑ i, j i) = 0 →
    ∀ s a x, (∑ i, d.crest m i (j i) s a x) = d.crestTotal m s x
  total (s) : Fringe d.soloIce.pad (-pitchRate m.index) (d.crestTotal m s)
  wave_total (s) : Fringe (d.crestMesh m).pad 0
    (fun x => KC.wave (d.crestTotal m s x))
  carol {I I₀ : Type} [Reps I I₀] {P : Pad I} {a : I → K} :
    Fringe P 0.30 a → ∀ i, ∀ j ∈ d.now.harmonics.set, ∀ o,
    d.Carol P {z | a z ≠ 0} (fun _ => m.chord) (Tilt.snap m.ell)
      (fun s z x => signed o (d.crest m i j s (a z) x))
      (fun z => signed o (crestμ i (a z)))
  duet {I I₀ : Type} [Reps I I₀] {P : Pad I} {a : I → K} :
    Fringe P 0.30 a →
    ∀ i, ∀ j ∈ d.now.harmonics.set, ∀ o,
    ∀ i', ∀ j' ∈ d.now.harmonics.set, ∀ o',
    d.Duet P {z | a z ≠ 0} (fun _ => m.chord)
      (fun z x => signed o (d.crest m i j true (a z) x) +
        signed o' (d.crest m i' j' false (a z) x))
      (fun z => signed o (crestμ i (a z)))
      (fun z => signed o' (crestμ i' (a z)))

structure CrestSet : Prop where
  song {m} : m ∈ (d.now.slots d.booth.beats).set →
    color m.chord = false → m.mirror = 0 → d.CrestSong m
  W_soft (t s) {e} : Price 0 e → Velvet (d.booth.Ice d.ret) (d.W t s e)
  W_wall (t s e) {x} : z x = 0 → d.W t s e x = 0
  W_ruling (t s e) {x} :
    let p := d.fleet.pen t
    let u := row (fun x => e ⬝ᵥ p.y s x) x
    x ∈ d.booth.Ice d.ret → d.booth.Close d.ret (p.q s x) →
      difZ (d.W t s e) x (p.ray d.g s x) = - (u ⬝ᵥ (d.soloG x *ᵥ u)) / 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
