module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.LeafSurface

/-!
# Socket test with another basis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Pan
open Ordinary First _root_.NumberField Module

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}
variable {K : Type} [Fintype K]
variable (r : Pan o p) (c : Basis K ℤ (𝓞 r.c.F))

abbrev keys := BasisRead.digits c r.c.m r.c.W r.gauge
abbrev socket := EN.shear r.label.obj (BasisRead.digitsMap c r.c.m r.c.W r.gauge)

variable [VerticalSystem]

def stream : Photo p r.c.tape.lab :=
  fun j d => echo (r.c.m.ι j.n)
    (Remix.modulate j.ear.listener (r.cube j.n) c .sharp j.m r.height d)

variable [TestAPI]

abbrev station (n) (ι : r.c.F →+* Cp p) : Battery p (vec r.c.F r.c.m r.c.W n) :=
  Battery.chorus (r.c.m.ι n)
    (Paper.drum (readColor ι r.c.b.g) (r.c.b.q n) (BasisRead.rep c))

lemma connect (j : Lantern p) (d) (s) :
    Battery.run (j.ear.r.c s) j.ear.r.ap (reds j.m d) (rise s) (r.flag j.n d)
      (r.station c j.n ((j.ear.e s).ang _)) = r.stream c j d s := by
  rw [station,Battery.chorus_run,Paper.drum,Battery.run_one]
  rfl

lemma socket_aim (j : Lantern p) (d) (s)
    (h : r.good j.n (r.rails j.n)) (hi : (j.ear.e s).ang r.c.F = r.ι) :
    let x := pair (r.stream c) r.packet
    (x j d s).pull (adds (r.keys c j.n)) = x j d s := by
  have route : (r.station c j.n ((j.ear.e s).ang _)).Routes (r.keys c j.n) (r.rails j.n)
      ((r.flag j.n d).b * (r.flag j.n d).h) := by
    rw [hi]
    exact h.routes _ (r.flagCap j.n d)
  have k := Battery.fixes (j.ear.r.c s) j.ear.r.ap (rise s) (r.flag j.n d)
    route (reds_nonneg (by positivity : (0:ℝ) ≤ j.m) d)
  rw [Battery.run_pair,connect,Battery.run_rail] at k
  exact k

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
