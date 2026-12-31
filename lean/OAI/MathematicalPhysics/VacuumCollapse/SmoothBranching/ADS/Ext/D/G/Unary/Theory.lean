module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIWash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.Fee

/-!
# Activating one transition-wave color

The one-color grammar theorem for F.C / ADS dann.

We have:

* cold grammar + engine (see `Unary.API`);
* Wax (`Cut.API.Wash`, from `Fits`);
* geography and pricing of static fees (`Unary.Fee`).

We get a warm grammar in the given color, retaining control even of
the mean that comes back to cold. And we get literal marker fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

open Octave

variable [Flute] [E.Size] [Zoom] {σ α β : Type} {ι : α → Type} {ρ : Type} [LinearOrder α]

namespace Unary

/-- Program or retarded expression for the marker ink. On the last
vertex of a transaction, the program proper comes with a chirp. -/
def Pump.Allowed (p : Pump m) (r : Fuel σ β ι ρ) (d : MI σ)
    (e : Leaf m) (I : β → Ink ρ) : Prop :=
  if e.val = 23 then
    ∃ Y, r.Program d Y ∧ r.Program d (star Y) ∧
      ∀ b (t : Tent ι ρ) v, |v| ≤ 2 →
        I b t.2.1 t.2.2.2 v =
          KC.phase (p.chirp * p.wing.leg (t.2.2.2, v)) * Y b (t, v)
  else
    ∃ Y, r.Ret d Y ∧ r.Ret d (star Y) ∧
      ∀ b (z : Axle ι ρ) v, |v| ≤ 2 →
        I b z.1.2.1 z.1.2.2.2 v = Y b z

variable [Finite ρ]

section
variable
  (c : Console m β ρ) (u : Stop m ι) (l : Sleeve β ι ρ)
  (y : β → Yard m ρ) (h : Hue m) (band : ℝ) (r : Fuel σ β ι ρ)

structure Soil : Prop where
  fits : c.Fits u l y
  basis : BasisSet c.air
  co : Coffers c.skin h c.air
  register : c.b.Register c.skin.f
  lanes (p v) : |v| ≤ 8 → c.b.pool p + c.b.tau * v ∈ Set.Ioo 0 1
  balanced : c.b.Balanced
  nonneg : 0 ≤ band
  le : c.band ≤ band

structure Packed : Prop where
  cold : c.Cold u l r.box r.T
  engine : (pump c.skin h band).Engine r
  redeem : (pump c.skin h band).Return r (aperture c.skin h) (insert u.note l.pre) l.fee

structure Lights (J : Grammar σ β ι ρ) : Prop where
  bulb : c.Bulb u l r.box h r.T J
  marker {d P e I} : d ∈ r.box → (e : Leaf m).hue = h →
    (∀ b, (y b).Launches P e (I b)) → (pump c.skin h band).Allowed r d e I →
      ∀ i j, let f := Console.shoots u y P e I i j
        J d f ∧ J d (star f) ∧ u.mean f = 0 ∧ u.mean (star f) = 0

structure Nursery (J : Fuel σ β ι ρ → Grammar σ β ι ρ) : Prop where
  mono {r s : Fuel σ β ι ρ} : r.Feed s → ∀ {d f}, d ∈ r.box → J r d f → J s d f
  lights {r : _} : Packed c u l h band r → Lights c u l y h band r (J r)

namespace Lights

variable {c u l y h band r}
omit [Flute] [Finite ρ]

/-- Marker with no transaction payment and unit ink. -/
theorem raw {J} (s : Lights c u l y h band r J) (p : Packed c u l h band r)
    {P} {e : Leaf m} (he : e.hue = h) (hn : e.val ≠ 23)
    (hy : ∀ b, (y b).Launches P e 1)
    {d} (hd : d ∈ r.box) (unit : r.T d 1) (i j) :
    let f := Console.shoots u y P e 1 i j
    J d f ∧ J d (star f) ∧ u.mean f = 0 ∧ u.mean (star f) = 0 := by
  have ha : (pump c.skin h band).Allowed r 0 e 1 := by
    rw [Pump.Allowed, ite_eq_right hn]
    exact ⟨1, p.engine.one, by rw [star_one]; exact p.engine.one, fun _ _ _ _ => rfl⟩
  obtain ⟨hf,hg,rest⟩ := s.marker p.engine.down.zero he hy ha i j
  have prom {g} (hg : J 0 g) : J d g := by
    simpa using s.bulb.sound.mul (by simpa using hd) (s.bulb.inc hd unit) hg
  exact ⟨prom hf, prom hg, rest⟩

end Lights
end

/-- Request simultaneous choices of grammars, with a monotonicity property. -/
abbrev Pot (m : Menu) (σ β : Type) (ι : α → Type) (ρ : Type) :=
  Console m β ρ → Stop m ι → Sleeve β ι ρ → (β → Yard m ρ) →
    Hue m → ℝ → Fuel σ β ι ρ → Grammar σ β ι ρ

structure Scion (G : Pot m σ β ι ρ) : Prop where
  mono {c c' : Console m β ρ} {u l y h band} {r s : Fuel σ β ι ρ} : c.skin = c'.skin → r.Feed s →
    ∀ {d f}, d ∈ r.box → G c u l y h band r d f → G c' u l y h band s d f
  lights {c u l y h band r} : Soil c u l y h band → Packed c u l h band r →
    Lights c u l y h band r (G c u l y h band r)

end Unary

open Unary

/-- One-color activation. -/
class Unary [Request] [Design] [Forecast] [Flute] [E.Size] : Prop where
  forge [Zoom] {m : Menu} {σ α β : Type} {ι : α → Type} {ρ : Type}
      [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [Finite σ]
      {p : Pump m} {D} {T : Grammar σ β ι ρ} {A s H w η cost W v} :
    p.Armed D T A s H w η cost W v →
    p.Engine (p.blank D T) ∧
      ∀ {zone post fee}, (∀ x ∈ zone, 1/2 ≤ p.chart.pad x) →
        p.Return (p.blank D T) zone post fee
  graft [Zoom] {m : Menu} {σ α β : Type} {ι : α → Type} {ρ : Type}
      [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [Finite σ] :
    ∃ G : Pot m σ β ι ρ, Scion G

namespace Unary
variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [Finite σ] [Unary]
  {c : Console m β ρ} {u : Stop m ι} {l : Sleeve β ι ρ}
  {y : β → Yard m ρ} {h : Hue m} {band : ℝ}

/-- Activating one color. -/
theorem plant (g : Soil c u l y h band) :
    ∃ J : Fuel σ β ι ρ → Grammar σ β ι ρ, Nursery c u l y h band J := by
  obtain ⟨G,hG⟩ := graft (m := m) (σ := σ) (β := β) (ι := ι) (ρ := ρ)
  exact ⟨G c u l y h band, fun hs => hG.mono rfl hs, hG.lights g⟩

/-- The unmarked case. -/
theorem Soil.blank (g : Soil c u l y h band)
    {T : Grammar σ β ι ρ} {D} (cold : c.Cold u l D T) {A s H w η cost W v}
    (hT : (pump c.skin h band).Armed D T A s H w η cost W v) :
    Packed c u l h band ((pump c.skin h band).blank D T) := by
  obtain ⟨e,z⟩ := forge hT
  refine ⟨cold,e,z fun x hx => ?_⟩
  change _ ≤ (c.skin.b.chart h).pad x
  rw [g.co.pad hx]
  norm_num

end Unary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
