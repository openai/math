module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafWing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sweep.SweepPlate

/-!
# Ordinary packet for box shear
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Pan

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable (r : Pan o p)

open First
open Ordinary

abbrev height : ℝ≥0 := ⟨r.H,r.pos.le⟩
abbrev flag := wing r.c r.height p

section
open Real Set

variable (n : ℕ) (d : Draw n)
abbrev turn := Button.incline (fac n) (red d)
lemma expTurn : exp (turn n d) = (width d)⁻¹ := by
  rw [turn,Button.exp (fp _) (red_pos _),red_eq (Nat.factorial_pos _)]
  change fac n / width d / fac n = _
  field_simp [(fp n).ne']
lemma turn_eq : turn n d = -log (width d) :=
  Real.exp_injective (by rw [expTurn,exp_neg,exp_log (positive _)])

lemma lo : (r.flag n d).lo = (r.core n).lo + turn n d := by
  change -log (width d * (r.core n).b) = -log (r.core n).b + _
  rw [log_mul (positive d).ne' (r.core n).b_pos.ne', turn_eq]
  ring

lemma hi : (r.flag n d).hi = (r.core n).hi + turn n d := by
  change -log (width d * (r.core n).a) = -log (r.core n).a + _
  rw [log_mul (positive d).ne' (r.core n).pos.ne', turn_eq]
  ring

lemma flag_h : (r.flag n d).h = (r.core n).h * exp (turn n d) := by
  change r.H * red d = ((n.factorial : ℝ)*r.H) * _
  rw [expTurn,red_eq (Nat.factorial_pos _)]
  ring


lemma sharp (u : ℝ) :
    (r.flag n d).sharp u = (r.core n).sharp (u - turn n d) := by
  simp only [Sweep.sharp,lo,hi,flag_h,octSlide_mem]
  rw [show -(u - turn n d) = turn n d + -u by ring, exp_add, ← mul_assoc]

lemma flagCap :
    (r.flag n d).b * (r.flag n d).h ≤ r.cap n := by
  rw [flag_h,expTurn]
  apply le_trans _ (r.cap_ok n)
  change (width d * (r.core n).b) * _ ≤ _
  apply le_of_eq
  field_simp [(positive d).ne']

variable [PeriodAPI]

lemma target :
    rescale (turn n d) (r.surface n) = (r.flag n d).target (r.rails n) := by
  have := r.power n
  rw [surface,Sweep.target,Sweep.target,rescale_periodize,lo]
  refine congrArg (periodize _) (funext fun u => ?_)
  rw [octSlide,field_at,field_at,sharp]

lemma image (m) :
    Button.image (fac n) (red d) m (r.surface n) =
      Digit.delta (reds m d) ((r.flag n d).target (r.rails n)) := by
  have := r.power n
  rw [Button.image,rescale_delta,r.target,Button.exp (fp _) (red_pos _)]
  congr 1
  change _ = m * _
  field_simp [(fp n).ne']
end

abbrev label := vecRep r.c.F r.c.m r.gauge

variable [VerticalSystem]

def packet : Photo p r.label.obj.lab :=
  fun j d => j.ear.r.sketch ((r.flag j.n d).take (reds j.m d) (r.rails j.n))


abbrev f := First.read r.c.F r.c.m r.c.W r.gauge

lemma aim [TestAPI] (j : Lantern p) (d) (s)
    (h : r.good j.n (r.rails j.n))
    (hi : (j.ear.e s).ang r.c.F = r.ι) :
    let x := pair (shot p r.c r.height) r.packet
    (x j d s).pull (adds (r.f j.n)) = x j d s := by
  have route : (radio r.c j.n ((j.ear.e s).ang _)).Routes (r.f j.n) (r.rails j.n)
      ((r.flag j.n d).b * (r.flag j.n d).h) := by
    rw [hi]
    exact h.routes _ (r.flagCap j.n d)
  have k := Battery.fixes (j.ear.r.c s) j.ear.r.ap (rise s) (r.flag j.n d)
    route (reds_nonneg (by positivity : (0:ℝ) ≤ j.m) d)
  rw [Battery.run_pair,flag,wing_run,Battery.run_rail] at k
  exact k

variable [PeriodAPI] [PacketAPI] [Digit.RowAPI]

omit [RowAPI] in
lemma trace (j : Lantern p) (d) :
    Button.Trace (fac j.n) (red d) j.m (r.surface j.n) (r.packet j d) := by
  have := r.power j.n
  refine ⟨((r.core j.n).core (r.rails j.n)).shell.periodize,?_⟩
  rw [r.image]
  exact (r.flag j.n d).etch _ _ (reds_nonneg (by positivity) _)


omit [RowAPI] in
lemma leaf : Leaf (D := r.label) r.surface r.packet := .of_forall r.trace

omit [RowAPI] in
lemma soft : Soft o.U r.packet :=
  .of_forall fun j d => by
    have := r.power j.n
    exact (r.trace j d).etch.tame

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
