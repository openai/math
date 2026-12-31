module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WavePacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Core

/-!
# Era-slot recovery tests in emission

Recovery applies to the surrogates with the inherited terms removed,
and to the invoice series; see `Pict.Ledger`. Cf. demit, bchirp (mission
of the recovery estimate: test precision forces full precision, also
up to a specified price).

The tests are on pocket-coordinate Fourier bands:
* radial evolution test on the **empty** band
* evolution test in the glider direction (axial gauge) on G-only
* the tilted test in the E or D gauges otherwise

Imposed inside the emission work region, at nonnegative radial depth.
They match the respective choices of gauge in solving the station
equations.

We specify the recovery rule and some test bookkeeping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

variable (f : Gateway)

open Classical in
def listen (ℓ : f.register.Label) (p : Place) : KM → KM :=
  if ℓ = 0 then Soft.tt
  else if ℓ.Hard then (ED.gauge f.c ℓ.side p).test
  else Glider.lightTest

def sound (F : TLine) (ℓ : f.register.Label) (t : K) (p : Place) : KM :=
  listen f ℓ p (f.road.band ℓ (den f F t) p)

/-- All tests vanish. -/
def Mute (F : TLine) : Prop :=
  ∀ ℓ, f.road.Tickets ℓ → ∀ t p, f.c.Bed p.2.1 → 0 ≤ p.2.1 →
    sound f F ℓ t p = 0

/-- All tests at a price. -/
def Cheap (q : ℝ) (F : TLine) : Prop :=
  ∀ ℓ, f.road.Tickets ℓ → ∀ t p, f.c.Bed p.2.1 → 0 ≤ p.2.1 →
    Price q (sound f F ℓ t p)

/-- Recovery specification. -/
structure Recovery : Prop where
  boost {b : House} {F : TLine} {U : Set K4} {p w q : ℝ} {n : ℕ} :
    b.Lawful → f.c = b.c → U = b.roi ∨ U = b.outside →
    n ≤ f.c.wall → Packet f n F → Width w F → (∃ s : ℝ, Price s F) →
    b.Gain .emit U p F → Cheap f q F →
    ∀ k, Raw.PriceOn U (min p (q - f.c.ω)) (F k)
  cheap {p} {F : TLine} : Lifts (Function.uncurry F) → Price p F → Cheap f (p - f.c.ω) F

class Recover [Request] [Design] [Forecast] [Block] [Zoom] : Prop where
  recovery {f : Gateway} : f.Usable → Recovery f

export Recover (recovery)

/-! ## Additive bookkeeping -/

theorem listen_add (ℓ : f.register.Label) (p : Place) (m m' : KM) :
    listen f ℓ p (m + m') = listen f ℓ p m + listen f ℓ p m' := by
  unfold listen
  split
  · apply Matrix.ext; intro i j
    simp only [Soft.tt, Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  split
  · rw [ED.Gauge.test, SW.test, show SW.symm (m+m') = SW.symm m + SW.symm m' from by
      simp only [SW.symm, Matrix.transpose_add, smul_add]; abel, mul_add, add_mul]; rfl
  · apply Matrix.ext; intro i j
    simp only [Glider.lightTest, Matrix.of_apply, Matrix.add_apply]
    split <;> simp

def ears (ℓ : f.register.Label) (p : Place) : KM →+ KM :=
  AddMonoidHom.mk' _ (listen_add f ℓ p)

theorem sound_add (F F' : TLine) (ℓ : f.register.Label) (t : K) (p : Place) :
    sound f (F + F') ℓ t p = sound f F ℓ t p + sound f F' ℓ t p := by
  have e : den f (F + F') t = fun z => den f F t z + den f F' t z := by
    funext z
    simp only [den, Pouch.pullDen, Pi.add_apply, Pouch.den, mul_add, add_mul, smul_add]
  rw [sound, e, Road.band_add, listen_add]; rfl

def audition (ℓ : f.register.Label) (t : K) (p : Place) : TLine →+ KM :=
  AddMonoidHom.mk' (fun F => sound f F ℓ t p) fun F G => sound_add f F G ℓ t p

@[simp] theorem listen_zero (ℓ : f.register.Label) (p : Place) :
    listen f ℓ p 0 = 0 := map_zero (ears f ℓ p)

theorem listen_sub (ℓ : f.register.Label) (p : Place)
    (m m' : KM) :
    listen f ℓ p (m - m') = listen f ℓ p m - listen f ℓ p m' :=
  map_sub (ears f ℓ p) _ _

theorem listen_neg (ℓ : f.register.Label) (p : Place)
    (m : KM) :
    listen f ℓ p (-m) = -listen f ℓ p m := map_neg (ears f ℓ p) _

theorem listen_sum {I : Type} (ℓ : f.register.Label) (p : Place)
    (s : Finset I) (m : I → KM) :
    listen f ℓ p (∑ i ∈ s, m i) = ∑ i ∈ s, listen f ℓ p (m i) :=
  map_sum (ears f ℓ p) _ _

@[simp] theorem sound_zero (ℓ : f.register.Label) (t : K) (p : Place) :
    sound f 0 ℓ t p = 0 := map_zero (audition f ℓ t p)

theorem sound_sub (ℓ : f.register.Label) (t : K) (p : Place)
    (m m' : TLine) :
    sound f (m - m') ℓ t p = sound f m ℓ t p - sound f m' ℓ t p :=
  map_sub (audition f ℓ t p) _ _

theorem sound_neg (ℓ : f.register.Label) (t : K) (p : Place)
    (m : TLine) :
    sound f (-m) ℓ t p = -sound f m ℓ t p := map_neg (audition f ℓ t p) _

theorem sound_sum {I : Type} (ℓ : f.register.Label) (t : K) (p : Place)
    (s : Finset I) (m : I → TLine) :
    sound f (∑ i ∈ s, m i) ℓ t p = ∑ i ∈ s, sound f (m i) ℓ t p :=
  map_sum (audition f ℓ t p) _ _
variable {f} {F G : TLine} {q : ℝ}

namespace Mute

theorem zero : Mute f 0 := fun _ _ _ _ _ _ => sound_zero ..

theorem add (h : Mute f F) (h' : Mute f G) : Mute f (F + G) := by
  intro l hl t p a b
  rw [sound_add, h _ hl _ _ a b, h' _ hl _ _ a b, zero_add]

theorem sub (h : Mute f F) (h' : Mute f G) : Mute f (F - G) := by
  intro l hl t p a b
  rw [sound_sub, h _ hl _ _ a b, h' _ hl _ _ a b, sub_self]

theorem neg (h : Mute f F) : Mute f (-F) := by
  simpa using zero.sub h

theorem sum {I : Type} {s : Finset I} {u : I → TLine} (h : ∀ i ∈ s, Mute f (u i)) :
    Mute f (∑ i ∈ s, u i) :=
  Finset.sum_induction u _ (fun _ _ => add) zero h

theorem of_sub (s : Mute f (F - G)) (h : Mute f G) : Mute f F := by
  rw [← sub_add_cancel F G]
  exact s.add h

theorem cheap (h : Mute f F) : Cheap f q F := by
  intro l hl t p a b
  rw [h _ hl _ _ a b]
  exact .zero

end Mute
namespace Cheap

theorem zero : Cheap f q 0 := Mute.zero.cheap

theorem mono (h : Cheap f q F) {r} (hr : r ≤ q) : Cheap f r F :=
  fun _ hl _ _ a b => (h _ hl _ _ a b).mono hr

theorem add (h : Cheap f q F) (h' : Cheap f q G) : Cheap f q (F + G) := by
  intro l hl t p a b
  rw [sound_add]
  exact (h _ hl _ _ a b).add (h' _ hl _ _ a b)

theorem sub (h : Cheap f q F) (h' : Cheap f q G) : Cheap f q (F - G) := by
  intro l hl t p a b
  rw [sound_sub]
  exact (h _ hl _ _ a b).sub (h' _ hl _ _ a b)

theorem sum {I : Type} {s : Finset I} {u : I → TLine} (h : ∀ i ∈ s, Cheap f q (u i)) :
    Cheap f q (∑ i ∈ s, u i) :=
  Finset.sum_induction u _ (fun _ _ => add) zero h

theorem of_sub (s : Cheap f q (F - G)) (h : Cheap f q G) : Cheap f q F := by
  rw [← sub_add_cancel F G]
  exact s.add h

end Cheap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
