module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs

/-!
# Snapshot clearance test

To clear two wings for passage one can test strong clearance at the
central offset or test a *specific scale* of clearance on a band of
offsets. The specific scale case comes from angular separation at
pitch scale, measured quadratically. Using this compensation between
where the speed is small and where it could be unstable avoids having
to compare even the smallest speed against the available isotropic
width.

Here a snapshot means one spectator and position; the test may
switch regimes between snapshots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Stave Wing

section
variable [Zoom]

def ScoutGap (r : Gear) (σ : K → K) : Prop :=
  Low (300 * r.b) (σ 0) ∨
  ∀ z ∈ Set.Icc ((1/10) * r.port) ((9/10) * r.port),
    ∃ q, |q - 2*r.pitch| ≤ 210*r.b ∧ ExactPrice q (σ z) ∧
      ∀ t ∈ disc r.offset z, High q (σ t - σ z)

variable {ρ : Type}
local notation "V" => (ρ → K)

abbrev Encounter (p : V → Ruling) (f : V → Wing K) (v : V) (a : Coord K) :=
  Bright ((f v).chart.light a) ∧ Bright ((p v).chart.pad ((f v).chart.pos a))

abbrev incoming (p : V → Ruling) (f : V → Wing K) (v : V) (a : Coord K) : K4 :=
  (p v).velocity ((f v).chart.pos a)

abbrev measured (p : V → Ruling) (g : V → K4 → M4) (f : V → Wing K)
    (v : V) (a : Coord K) (z : K) : K :=
  (f v).speed (p v).velocity (g v) z a

structure Sounding (r : Gear) (p : V → Ruling) (g : V → K4 → M4)
    (f : V → Wing K) : Prop where
  hit {v a} : Bright ((f v).chart.light a) →
    ∀ z, Price (r.pitch - 2*r.b) ((f v).hit z a - (f v).chart.pos a)
  pad {v x v' y} : High r.b ((v',y)-(v,x)) →
    (Bright ((p v).chart.pad x) ↔ Bright ((p v').chart.pad y))
  persist {v a v' a'} : Encounter p f v a → High (2*r.b) ((v',a')-(v,a)) → Encounter p f v' a'
  cheap {v a} : Encounter p f v a → Price (-2*r.b) (incoming p f v a)
  low {v a} : Encounter p f v a → ∃ j, Low (5*r.b) (incoming p f v a j)
  hol {v a} : Encounter p f v a →
    Hol (Function.uncurry (incoming p f)) (disc (10*r.b) (v,a))
  change {v a} : Encounter p f v a → ∀ {q}, 10*r.b ≤ q →
    ∀ {v' a'}, High q ((v',a')-(v,a)) →
      High (q-15*r.b) (incoming p f v' a' - incoming p f v a)
  change_price {v a} : Encounter p f v a → ∀ {q}, 10*r.b < q →
    ∀ {v' a'}, Price q ((v',a')-(v,a)) →
      Price (q-15*r.b) (incoming p f v' a' - incoming p f v a)

  snapshot {H} : H ≤ r.b →
    (∀ v a, Encounter p f v a → ScoutGap r (measured p g f v a)) →
    ∀ v a, Encounter p f v a → Gap r H (measured p g f) v a

end

class SoundTheory : Prop where
  sounding : ∀ [Zoom] {ρ : Type} [Finite ρ]
    {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4}
    {f : (ρ → K) → Stave K}, Standard r.b p → Stave.Quality r g f →
    ∀ e, Sounding r p g (fun v => (f v).wing e)

namespace Standard
export SoundTheory (sounding)
end Standard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs
