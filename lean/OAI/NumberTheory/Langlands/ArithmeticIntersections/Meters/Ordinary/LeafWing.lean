module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafGate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan

/-!
# Box shot as a wing sweep
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

open First

open Story
variable (c : Case o) (H : ℝ≥0)

abbrev flag (n : ℕ) (d : Draw n) := (CaseData.cube c n).dil (width d)
lemma empty_flag (n d) : (flag c n d).Valid ∅ :=
  (CaseData.valid _ (by simp [Boxable]) _).dil (positive d)

def wing (p : Nat.Primes) (n : ℕ) (d : Draw n) : Sweep p :=
  ⟨(flag c n d).a,(flag c n d).b,reds H d,(empty_flag c n d).a_pos,(empty_flag c n d).lt,
    (empty_flag c n d).b_small.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast p.prop.two_le) (empty_flag c n d).a_pos.le),
    reds_nonneg H.2 d⟩

variable [VerticalSystem] [TestAPI]

abbrev radio (n) (ι : c.F →+* Cp p) : Battery p (vec c.F c.m c.W n) :=
  Battery.chorus (c.m.ι n) (Paper.drum (readColor ι c.b.g) (c.b.q n) OKMod.rep)

lemma wing_run (j : Lantern p) (d) (s) :
    Battery.run (j.ear.r.c s) j.ear.r.ap (reds j.m d) (rise s) (wing c H p j.n d)
      (radio c j.n ((j.ear.e s).ang _)) = shot p c H j d s := by
  rw [radio,Battery.chorus_run,Paper.drum,Battery.run_one]
  rfl


lemma low (j : Lantern p) (d) (s) :
    let x := pair (shot p c H) (fever p c.tape.lab 0)
    (x j d s).pull (adds (id : vec c.F c.m c.W j.n → _)) = x j d s := by
  have h := Battery.low (j.ear.r.c s) j.ear.r.ap (rise s) (wing c H p j.n d)
    (reds_nonneg (by positivity : (0:ℝ) ≤ j.m) d)
    (radio c j.n ((j.ear.e s).ang _)) id
  rw [Battery.run_pair,wing_run,Battery.run_empty] at h
  simp only [pair,fever,add_zero]
  exact h

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
