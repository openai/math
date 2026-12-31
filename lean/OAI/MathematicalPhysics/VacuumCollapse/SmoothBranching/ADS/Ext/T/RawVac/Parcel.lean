module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Cables
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Rhyme

/-!
# Packing the effective source

We give data (`Tune.parcel`, etc.) in the soft solver format. This is also
our sharp description, including beam masses, for the subsequent glider argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block] [Radii.Spec]

namespace R

def head (x : R) (Z) := (x.leaf Z).re

variable {x : R} {p : ℝ}

lemma price_head (h : Price p x) (Z) : Price p (x.head Z) := (h Z 0).re

lemma Thin.envelope [Arts] (h : Thin x) (c : Chord 0 x) (b : Price (-(2*τVal)) x) :
    Soft.Envelope x.head where
  lifts := h.lifts_leaf.re
  ring {Z} z := h.ring (fun e => z (by simp [head,e]))
  price Z := by simpa [neg_mul] using price_head b Z
  core _ z :=
    ((x.reg Set.univ).arc z (fun _ _ => trivial) 0).re.congr
      fun _ _ => congrArg KC.re (stationary.mp c _ _)

lemma Echo.head (h : Echo false false x) (Z) :
    x.leaf Z = KC.ofK (x.head Z) := h.read_real Z 0

private lemma field (x : R) (Z) :
    Soft.field x.head Z = 2*K.pi * (Soft.pot x.leaf Z).re :=
  congrArg (2*K.pi * ·) (Soft.pot_map x.leaf KC.reₗ Z)

lemma head_sub [Arts] (x y : R) (Z) :
    (x-y).head Z = x.head Z - y.head Z := map_sub KC.reₗ (x.leaf Z) (y.leaf Z)

lemma head_smul [Arts] (c : K) (x : R) (Z) :
    (c • x).head Z = c * x.head Z := by simp [head,leaf]

lemma field_diff [Arts] (x y : R) (c : K) (Z) :
    Soft.field (x - c • y).head Z = Soft.field x.head Z - c * Soft.field y.head Z := by
  rw [show (x - c • y).head = fun U => x.head U - c • y.head U by
        funext U; rw [head_sub,head_smul,smul_eq_mul]]
  unfold Soft.field
  rw [Soft.pot_sub, Soft.pot_smul,smul_eq_mul]
  ring

variable [IntegrationTheory] [Soft.LogTheory]

lemma price_field (h : Thin x) (b : Price p x) (Z) :
    Price (p+2*τVal) (Soft.field x.head Z) := by
  rw [field]
  tune_price [(h.gain b).value Z]
  price []

lemma arc_field {f : K → R} (a : Arc f)
    (h : ∀ t ∈ delta, Thin (f t)) (Z) :
    Arc (fun t => Soft.field (f t).head Z) := by
  simp only [field]
  exact (Arc.const _).mul (Soft.arc_pot (f:=fun t => (f t).leaf)
    (fun Y => a Y 0) (fun t u => (h t u).integrable) Z).re

end R

variable [Arts]

namespace Drum
variable {M : Mat} (d : Drum M)
include d

omit [Arts] in
lemma cast : Broadcast 0 M (fun Z _ => soundOut M Z 0) := by
  intro Z _ ψ a b
  rw [pow_zero,one_mul,stationary.mp (d.fixed a b)]
  exact soundOut.real d.real Z 0 a b

lemma packed (h : Price (-(2*τVal)) M) : Soft.Packet (fun Z => soundOut M Z 0) where
  lifts :=
    (soundOut.lifts d.thin).comp (LiftsOn.id.pair (.const 0)) (fun _ _ => trivial)
  core _ z :=
    arc_matrix_iff.mpr fun a b =>
      ((d.thin a b).envelope (d.fixed a b) (h a b)).core z
  ring n := by
    by_contra e
    exact n (congrFun (soundOut.quiet d.thin e) 0)
  price Z := soundOut.price (h.mono (by tune_time)) Z 0
  symm Z := soundOut.symm d.symm Z 0

end Drum

namespace Tune

def shapes (M : Tune) : Soft.Shapes := fun i => (M.shape i).head

variable [Ridge]

def currents (M : Tune) (j : Center) : Soft.Currents :=
  fun i a => (M.current j i a).head

def parcel (M : Tune) (j : Center) (X : Mat) : ProfileM :=
  fun Z => soundOut (M.packet j X) Z 0

lemma Rev.reversed {M : Tune} {X} (h : M.Rev) (r : Paired true X) (j) :
    Soft.Reversed (M.parcel j X) := by
  intro Z
  simpa only [neg_zero,Tune.parcel] using soundOut.reverse (h.packet r j) Z 0

lemma Moving.parcel [ArcTheory] {m : K → Tune} {X}
    (a : Moving m) (x : Arc X) (j Z) :
    Arc (fun t => (m t).parcel j (X t) Z) :=
  soundOut.arc (a.packet x j) Z 0

private def dust (M : Tune) (a b : Ix) :=
  ∑ i : Fin 2, if a = vx i ∧ b = vx i then M.shape i.rev else 0

omit [Ridge] in
private lemma dust_head (M : Tune) (a b : Ix) (Z) :
    (dust M a b).head Z = Soft.duo (fun i => M.shapes i Z) a b := by
  rw [dust, Fin.sum_univ_two]
  have e : (0:R).head Z = 0 := by simp [head, leaf]
  fin_cases a <;> fin_cases b <;>
    simp +decide only [ite_true,ite_false,add_zero,zero_add] <;>
      first | rfl | exact e

variable [Ridge.Valid]

private lemma ray_off (j i) (a) (n : a ≠ vx i) :
    Price hVal (ray j i a) := by
  revert n
  refine Horn.split a (fun k n => ?_) fun b _ => ?_
  · rw [show vx k = ux i by cases k using both <;> cases i using both <;>
          first | rfl | exact (n rfl).elim]
    exact (ray_u_price j i).mono (by tune_time)
  · rw [ray_m]
    exact price_slur j i b

namespace Good

variable {M : Tune} {X : Mat} (h : M.Good) (x : Price 0 X)
include h x

private lemma price_dust (j a b) :
    Price (hVal-2*τVal) (M.packet j X a b - dust M a b) := by
  rw [Tune.packet,Matrix.add_apply,add_sub_right_comm (α:=R),Matrix.smul_apply]
  refine Price.add ?_ (by tune_price [x]; tune_time)
  rw [Tune.foghorn,Matrix.of_apply,dust,← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  split
  · next e => rw [e.1,e.2,ray_v,mul_one,mul_one,sub_self]; exact Price.zero
  · next e =>
      rw [sub_zero]
      rcases not_and_or.mp e with n|n <;>
        tune_price [h,ray_off j i _ n] <;> tune_time

private lemma price_mixed (j i a) :
    Price (hVal+0.8*τVal-2*τVal)
      (M.packet j X (ux i) (mer a) - hZ • M.current j i a) := by
  rw [Tune.packet,Matrix.add_apply,add_sub_right_comm (α:=R),Matrix.smul_apply]
  refine Price.add ?_ (by tune_price [x]; tune_time)
  rw [Tune.foghorn,Matrix.of_apply,sum_two i, Fin.rev_rev,ray_m,ray_m,
      show ray j i.rev (ux i) = 1 by
        rw [show ux i = vx i.rev by cases i using both <;> rfl,ray_v],
      mul_one,show M.shape i * slur j i.rev a = hZ • M.current j i a by
        rw [slur,current,mul_left_comm]
        rfl,
      add_sub_cancel_right]
  tune_price [h]; tune_time

lemma sharp (j) : Soft.Sharp (M.parcel j X) M.shapes (M.currents j) where
  shapes i := (h.thin_shape i).envelope (h.chord_shape i) (h.price_shape i)
  currents i a := (h.thin_current j i a).envelope (h.chord_current j i a) (h.price_current j i a)
  dust Z a b := by
    have t := price_head (h.price_dust x j a b) Z
    rw [head_sub,dust_head] at t
    exact t
  mixed Z i a := by
    have t := price_head (h.price_mixed x j i a) Z
    rw [head_sub,head_smul] at t
    exact t

lemma packed (d : Drum X) (j) : Soft.Packet (M.parcel j X) :=
  (h.packet d j).packed (h.price_packet x j)

end Good

section
omit [Ridge] [Ridge.Valid]
variable [FourierTheory]

lemma Full.mass [Vortex.Book] {M : Tune} {P} (h : M.Full P) :
    Soft.mass M.shapes = P := by
  funext i
  apply KC.ofK_injective
  rw [← h.hit]
  exact (mass_real (h.thin_shape i) (h.chord_shape i) (M.real_shape i).head).symm

end

/-! ## Center fitting and potentials -/

/-- Target detuning minus center reading. -/
def bias (M : Tune) : KV 2 :=
  fun i => M.level i - Soft.field (M.shapes i) 0

def detune (M : Tune) (j : Center) (g : ProfileM) : KV 2 :=
  Soft.reading j g + M.bias

omit [Ridge.Valid]

def optic (M : Tune) (pitch : Pitch) (i : Fin 2) (Z) :=
  Soft.field (M.shapes i) Z + εZ * (pitch i ⬝ᵥ Z) - M.level i

lemma optic_shift {M : Tune} {j g pitch}
    (s : Soft.Signature j g M.shapes (M.currents j) pitch)
    {Z} (z : Price 0 Z) (i) :
    Price (2*εVal)
      (Soft.potential i (Soft.here j g Z) - M.detune j g i - M.optic pitch i Z) := by
  have e : M.detune j g i + M.optic pitch i Z =
      Soft.baseline j g M.shapes i + Soft.field (M.shapes i) Z + εZ * (pitch i ⬝ᵥ Z) := by
    simp only [detune,optic,Pi.add_apply,bias,Soft.baseline,Soft.reading]
    ring
  rw [sub_sub,e]
  exact s.tilt z i

variable [IntegrationTheory] [Soft.LogTheory]
omit [Ridge]

lemma Good.price_field {M : Tune} (h : M.Good) (i Z) :
    Price 0 (Soft.field (M.shapes i) Z) :=
  (R.price_field (h.thin_shape i) (h.price_shape i) Z).mono (by tune_time)

lemma Good.price_bias {M : Tune} (h : M.Good) : Price 0 M.bias :=
  fun i => (h.volume i).sub (h.price_field i 0)

lemma Good.price_optic {M : Tune} (h : M.Good) {g} (p : Price 0 g)
    (i) {Z} (z : Price 0 Z) : Price 0 (M.optic g i Z) := by
  unfold optic
  tune_price [h.volume,h.price_field i Z,p,z]
  tune_time

variable [ArcTheory]

lemma Moving.bias {m} (h : Moving m) : Arc (fun t => (m t).bias) :=
  arc_pi_iff.mpr fun i => (arc_pi_iff.mp h.level i).sub
    (arc_field (h.shape i) (fun t e => (h.good t e).thin_shape i) 0)

lemma Moving.detune [Ridge] {m} (h : Moving m) {j} {g : K → ProfileM}
    (a : Arc (fun t => g t (loc j))) :
    Arc (fun t => (m t).detune j (g t)) := by
  refine Arc.add ?_ h.bias
  unfold Soft.reading Soft.potential
  simp only [div_eq_mul_inv]
  exact arc_pi_iff.mpr fun i => (arc_matrix_iff.mp a _ _).neg.mul (.const _)

variable [FourierTheory] [ElemTheory]

lemma Good.potential_apply {M : Tune} (h : M.Good) (pitch i)
    {Z} (z : Z ∈ collar) (ψ) :
    M.potential pitch i Z ψ = KC.ofK (M.optic pitch i Z) := by
  simp only [potential, optic, shapes, R.sub_apply, R.add_apply,R.smulK_apply,
    slant_apply _ z,R.r_apply _ z,field_real (h.thin_shape i) (h.chord_shape i)
      (M.real_shape i).head z]
  rw [KC.ofK_sub,KC.ofK_add,KC.ofK_mul,Algebra.smul_def]; rfl

lemma Good.fog_current [Ridge] {M : Tune} (h : M.Good) (j i a)
    {Z} (z : Z ∈ collar) (ψ) :
    fog (M.current j i a) Z ψ = KC.ofK (Soft.field (M.currents j i a) Z) :=
  field_real (h.thin_current j i a) (h.chord_current j i a)
    (M.real_current j i a).head z ψ

end Tune

variable [FourierTheory] [IntegrationTheory] [Soft.LogTheory] [Vortex.Book]
variable [Ridge] [Ridge.Valid]

namespace Letters.Size
open Poem

variable {j : Center} {P : Power} {w : Letters}
    (h : Size w) (p : Nearby j P)
include h p

private lemma shape (i) :
    Price (inkVal-2*τVal)
      ((play j P w).shape i - Round.S j i • grain (seed i.rev)) := by
  let M := play j P w
  let S := Round.S j i
  rw [Tune.shape]
  change Price _ (M.scale i • (chant w).crowd i.rev - S • _)
  rw [expand,smul_add,smul_add,add_sub_right_comm (_ • _ + _),
      add_sub_right_comm (_ • _), ← sub_smul]
  have g := (h.full p).toGood
  unfold M S
  tune_price [g,h.scale_near p i,h]
  tune_time

omit [Ridge.Valid] [IntegrationTheory] [Soft.LogTheory] [FourierTheory] h p [Ridge] in
private lemma seed_head (i) :
    (grain (seed i)).head = fun Z => KC.normSq (Vortex.Book.f i Z) :=
  funext fun Z => by rw [head, leaf_grain, KC.ofK_re]

lemma optic {pitch} (g : Price 0 pitch) (i) {Z} (z : Price 0 Z) :
    Price (s 260)
      ((play j P w).optic pitch i Z -
        Round.S j i * (Vortex.V Vortex.Book.f i Z - Vortex.Book.E i)) := by
  have G := (h.full p).toGood
  have t := R.price_field (by tune_play [G]) (shape h p i) Z
  rw [field_diff,seed_head] at t
  rw [Tune.optic,Tune.shapes,Vortex.V,
      show (play j P w).level i = Round.S j i * (_ + _) from rfl,
      mul_add,mul_sub]
  rw [sub_sub_sub_comm, add_sub_right_comm,add_sub_cancel_left]
  tune_price [h,t,g,z]
  tune_time

end Letters.Size

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
