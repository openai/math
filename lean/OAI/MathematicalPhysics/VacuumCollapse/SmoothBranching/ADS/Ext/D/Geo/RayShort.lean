module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Short rays in a meridian pocket

Interface to the very short-time affine ray construction, for the
optical phase construction in the annulus (ADS `dann`, `bchirp`).
All in pocket coordinates (Glide).

A naked geometric cost `w` suffices, independent of chord lengths. No
null restriction. The Cartan formula is the first variation of energy
along this flow, with varying affine endpoint. In particular along
any family null on launch the cotangent potential at the endpoint
pulls back to the one on launch.

`Short` also supplies a joint renderer compatible with models of
the pocket metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Ultra ZoomCalc T.Glide Set
open scoped Matrix

/-- Short flight from initial position and velocity. -/
structure Flyer (R : Type) where
  run : (Vec R × Vec R) × R → Vec R × Vec R

namespace Flyer

variable [Zoom]

abbrev State := Vec K × Vec K
abbrev Trip := State × K

/-- Depth guard and speed condition. -/
def Ready (w : ℝ) (p : State) : Prop :=
  High (1e3 * w) (p.1 2) ∧ Price 0 p.2

/-- Domain, with a short time. -/
def routes (w : ℝ) : Set Trip :=
  {a | Ready w a.1 ∧ High (1e6 * w) a.2}

def momentum (b : Ann K) (p : State) : Vec K :=
  b.gPocket p.1 *ᵥ p.2

def kinetic (b : Ann K) (p : State) : K :=
  momentum b p ⬝ᵥ p.2 / 2

/-- Natural action of pocket translations. -/
def translate (t z : K) (p : State) : State :=
  (slide t z p.1, p.2)

structure Safe (f : Flyer K) (b : Ann K) (w : ℝ) : Prop where
  regular : Adapted (1e6 * w) (routes w) f.run
  launch {p} : Ready w p → f.run (p, 0) = p
  ready {a} : a ∈ routes w → Ready w (f.run a)
  change {a} : a ∈ routes w → High (1e3 * w) (f.run a - a.1)
  ode {a} : a ∈ routes w →
    difZ f.run a (0, 1) =
      ((f.run a).2, -connection b.gPocket (f.run a).1 (f.run a).2)
  kinetic_eq {a} : a ∈ routes w → kinetic b (f.run a) = kinetic b a.1
  cartan {a} : a ∈ routes w → ∀ d,
    momentum b (f.run a) ⬝ᵥ (difZ f.run a d).1 =
      momentum b a.1 ⬝ᵥ d.1.1 +
      a.2 * difZ (kinetic b) a.1 d.1 +
      2 * kinetic b a.1 * d.2
  time {a} : a ∈ routes w → momentum b (f.run a) 0 = momentum b a.1 0
  axial {a} : a ∈ routes w → momentum b (f.run a) 1 = momentum b a.1 1
  equiv {a} : a ∈ routes w → ∀ t z,
    f.run (translate t z a.1, a.2) = translate t z (f.run a)

variable {w : ℝ} {p : State}

theorem Ready.translate (hp : Ready w p) (t z : K) : Ready w (Flyer.translate t z p) := by
  refine ⟨?_, hp.2⟩
  change High _ (p.1 2 + 0)
  rw [add_zero]
  exact hp.1

theorem Ready.launch (hp : Ready w p) : (p, 0) ∈ routes w :=
  ⟨hp, High.zero⟩

theorem Ready.disc (hp : Ready w p) (hw : 0 < w) {q : State}
    (hd : High (1e3 * w) (q - p)) : Ready w q := by
  refine ⟨?_, ?_⟩
  · rw [← sub_add_cancel (q.1 2) (p.1 2)]
    exact (hd.fst.apply 2).add hp.1
  · rw [← sub_add_cancel q.2 p.2]
    exact (hd.snd.price.mono (by positivity)).add hp.2

theorem disc_routes (hw : 0 < w) {a : Trip} (ha : a ∈ routes w) :
    disc (1e6 * w) a ⊆ routes w := by
  intro u h
  have hd := mem_disc.mp h
  refine ⟨ha.1.disc hw (hd.fst.mono (by linarith only [hw])), ?_⟩
  rw [← sub_add_cancel u.2 a.2]
  exact hd.snd.add ha.2

end Flyer

structure FlyRenderer where
  raw : (Vec ℝ → Mat ℝ) → ℝ → Flyer ℝ

def FlyRenderer.Valid (m : FlyRenderer) : Prop :=
  ∀ [Zoom] {b : Ann K} {w : ℝ}, b.Regular w → 0 < w →
    ∃ f : Flyer K, f.Safe b w ∧
      ∀ {g : Hy (Vec ℝ → Mat ℝ)},
        ModelsOn b.gPocket g {x | High (100 * w) (x 2)} →
        ∀ {σ : K} {d : ℝ} {s : Hy ℝ}, Reads σ s → ExactPrice d σ → 1e6 * w ≤ d →
        ModelsOn f.run (m.raw g s).run (Flyer.routes w)

class Short : Prop where
  renderer : ∃ m : FlyRenderer, m.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
