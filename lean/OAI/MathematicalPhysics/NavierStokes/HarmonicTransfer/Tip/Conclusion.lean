module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Sail
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.Lathe.Atom
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Soft
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Imposed endpoint symmetry

A second run, now with the purpose of making the imposed map
axisymmetric, reflection invariant, and even. Simpler than the first:
all marks identity.

In the schedule lemma we take the raw fields to be the spatial
_displacements_, on all of space. The schedule's duration parameter
does not need to be used here.
-/

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe

open Analysis.AsymptoticField Set Function Metric
open scoped FastCol

variable [Scale] [Params]

def signed (b : Bool) (a : 𝓡) := if b then -a else a

section
omit [Params]

theorem sign_norm (b a) : ‖signed b a‖ = ‖a‖ := by cases b <;> simp [signed]
theorem sign_zero (b) : signed b 0 = 0 := by cases b <;> simp [signed]
theorem sign_pair (f : 𝓡 → 𝓡) (b a) :
    f (signed b a) + f (signed b (-a)) = f a + f (-a) := by cases b; rfl; simp [signed, add_comm]
theorem sign_xor (b c a) : signed (xor b c) a = signed c (signed b a) := by
  cases b <;> cases c <;> simp [signed]
theorem sign_disc (b) {a : 𝓡 → 𝓡} (d : Disc a) :
    Disc (fun z => signed b (a z)) := by cases b; exact d; exact d.neg

end

theorem Warm.sign {R a w} (h : Warm R a w) (b) : Warm R (signed b a) w :=
  ⟨(sign_norm ..).trans_le h.1, h.2⟩

namespace Studio

/-- NI box with a small amount of slack around actual endpoint displacements. -/
def zone (p : Map3) := NearlyInternal p ∧ ∀ x, ‖p x‖ ≤ te (-4)

theorem zone_box : Sig.LocalBox univ zone where
  zero := ⟨NearlyInternalOn.const _, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩
  add _ _ h k := ⟨h.1.add k.1, fun x => um_add (h.2 x) (k.2 x)⟩
  smul _ _ h k := ⟨(NearlyInternalOn.const _).smul k.1, fun x => um_smul_left h (k.2 x)⟩
  bound := ⟨te (-4), fun _ h x _ => h.2 x⟩
  closed _ _ h t := ⟨niOn_of_tendstoUniformlyOn (fun n => (h n).1) t,
    fun x => le_of_tendsto' (t.tendsto_at (mem_univ x)).norm (fun n => (h n).2 x)⟩
  ni _ h := h.1
  avg _ h n := by
    rw [← uIcc_of_le zero_le_one] at h n
    exact ⟨.intervalIntegral_const n.swapPair, fun x =>
      norm_intervalIntegral_le_unit (n.holdRight (mem_univ x)) (fun t e => (h t e).2 x)⟩

variable (L : Studio)

abbrev s := L.B.s

/-- Number of atoms. -/
def ringCount : Count := ⟨L.s.n, L.s.n_int, L.s.n_ge⟩

/-- One traversal. -/
def turn (a : 𝓡) (w : Height) (g : O2) (b : Bool) :=
  rotate g (L.atom (signed b a) w)

def endpt (a w g b) := (L.turn a w g b).p 1

theorem endpt_rot (a w g b) : L.endpt a w g b = conjugate g ((L.atom (signed b a) w).p 1) :=
  rotate_p ..

def loop (a : 𝓡) (w : Height) : ClipTrajectory where
  mark _ := id
  part i := L.turn a w (L.s.g i) (L.s.b i)
  push i := L.endpt a w (L.s.g i) (L.s.b i)

def imposed (a w) := (L.loop a w).play L.ringCount

abbrev imposedFee := L.B.L * L.atomFee

theorem imposed_zero (w) : L.imposed 0 w = L.imposed 0 0 := by
  simp only [imposed, loop, endpt, turn, sign_zero, L.atom_zero w]

variable [FarApart] {a : 𝓡} {w : Height}

theorem end_ghost (h : Warm L.R a w) (g b) : Ghost L.r (te (-18)) (L.endpt a w g b) := by
  rw [L.endpt_rot]
  exact (L.atom_end (h.sign b)).rotate g

theorem bill_imposed : te (-18) ≤ te (-16) * ‖(L.ringCount : 𝓡)⁻¹‖ := by
  have b : ‖(L.ringCount : 𝓡)‖ ≤ te 0.0001 := L.B.cost
  trop [b, L.ringCount.cost]

omit [Scale] in
theorem light : te (-16) ≤ te (-4) :=
  Real.exp_le_exp.mpr (by separate)

variable [HarmCol] [HarmColAlgebra]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
  {g : X → O2} {b : X → Bool}

theorem turn_tracks (h : Warm L.R a w) (ng : NearlyInternalOn g S) (nb : NearlyInternalOn b S) :
    NITracks S (fun z => L.turn a w (g z) (b z)) :=
  (NITracks.bit (F := fun k _ => L.atom (signed k a) w)
    (fun k => .const (L.atom_clip (h.sign k)).toShot) nb).rotate ng

theorem end_ni (h : Warm L.R a w) (ng : NearlyInternalOn g S) (nb : NearlyInternalOn b S)
    {x : X → AsymptoticVector3} (nx : NearlyInternalOn x S) :
    NearlyInternalOn (fun z => L.endpt a w (g z) (b z) (x z)) S :=
  (L.turn_tracks h ng nb).app NearlyInternalOn.id (.const 1) nx (mapsTo_id _)

end

theorem loop_ok (h : Warm L.R a w) : ClipTrajectory.OK (L.loop a w) L.ringCount L.r (te (-16)) L.atomFee where
  tiny := light.trans_lt L.tiny
  light := light
  nonneg := (Real.exp_pos _).le
  tracks := L.turn_tracks h L.s.ni_g L.s.ni_b
  ni := L.end_ni h L.s.ni_g.liftLeft L.s.ni_b.liftLeft NearlyInternalOn.id.snd
  clip _ := (L.atom_clip (h.sign _)).rotate _
  ghost i :=
    have k := L.end_ghost h (L.s.g i) (L.s.b i)
    ⟨k.toPocket, k.turn, fun x => (k.bound x).trans L.bill_imposed⟩
  ends := ⟨rfl, rfl⟩
  before i := by simp only [loop, turn, rotate_p, L.atom_start (h.sign _), rotate_id]
  after _ := rfl

theorem imposed_clip (h : Warm L.R a w) : Clip L.r L.imposedFee (L.imposed a w) :=
  (L.loop_ok h).play_clip

theorem imposed_start (h : Warm L.R a w) : (L.imposed a w).p 0 = id :=
  (L.loop_ok h).start

theorem imposed_end (h : Warm L.R a w) : Ghost L.r (te (-16)) ((L.imposed a w).p 1) :=
  (L.loop_ok h).final

theorem imposed_variation {a : 𝓡 → 𝓡} {w : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Warm L.R (a z) (w z))
    (d : Disc a) (q : ∀ b x, Disc (fun z => w z b x)) :
    Variation (fun z => L.imposed (a z) (w z)) := by
  have v g b : Variation (fun z => L.turn (a z) (w z) g b) :=
    (L.atom_variation (fun z hz => (h z hz).sign b) (sign_disc b d) q).rotate g
  exact ClipTrajectory.OK.variation (a := fun z => L.loop (a z) (w z)) (fun z hz => L.loop_ok (h z hz))
    (fun i => v (L.s.g i) (L.s.b i)) (fun i => (v (L.s.g i) (L.s.b i)).disc 1)

theorem imposed_idle (h : Warm L.R 0 w) :
    (L.imposed 0 w).p 1 = id ∧
    Cuts L.r (L.ringCount.mul L.length) (L.imposed 0 w).p := by
  obtain ⟨last, cuts⟩ := L.atom_idle h
  obtain ⟨idle, stamp⟩ := (L.loop_ok h).idle (fun i => by
    simp only [loop, L.endpt_rot, sign_zero, last, rotate_id])
  refine ⟨idle, Cuts.concat fun i hi => (cuts.rotate (L.s.g i)).congr fun t ht => ?_⟩
  rw [comp_apply, comp_apply, imposed, stamp i hi t ht]
  simp only [loop, turn, rotate_p, sign_zero]

/-! ## Symmetry -/

open Sig PrescribedStep.Count

def effect (a : 𝓡) (w : Height) : Sig.Atom AsymptoticVector3 AsymptoticVector3 :=
  fun g b _ u x => L.endpt a w g b (x + u x) - x

omit [HarmCol] [HarmColAlgebra] in
theorem end_disc (h : Warm L.R a w) {g} (wg : Wander g) (b)
    {u : 𝓡 → AsymptoticVector3} (d : Disc u) {x} (m : ∀ z, ‖z‖ < 1 → u z ∈ ball x L.r⁻¹) :
    Disc (fun z => L.endpt a w (g z) b (u z)) := by
  have q y : Disc (fun z => L.endpt a w (g z) b y) := by
    simp only [L.endpt_rot]
    exact (L.atom_end (h.sign b)).turn wg y
  have z := disc_diag_of_rigOn (f := fun z y => L.endpt a w (g z) b y - y)
    (fun z _ => ((L.end_ghost h (g z) b).span x).sub RigOn.id)
    (fun y _ => (q y).sub (.const y))
    (fun z _ y _ => (L.end_ghost h (g z) b).bound y) d m
  exact (z.add d).congr fun _ _ => sub_add_cancel ..

abbrev gain := cpowN (Ex.trim * (-4))

theorem admiss (h : Warm L.R a w) :
    Admissible univ zone gain (L.effect a w) where
  box := zone_box
  gain := ⟨(cpowN_pos _).ne',
    (norm_cpowN _).trans_lt (Real.exp_lt_one_iff.mpr (by separate))⟩
  small g b _ _ u hu := by
    refine ⟨(NearlyInternalOn.const _).smul (((L.end_ni h (.const g) (.const b)
      (NearlyInternalOn.id.add hu.1)).sub NearlyInternalOn.id).sub hu.1), fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, Pi.sub_apply, effect, sub_sub]
    trop [(L.end_ghost h g b).bound (x + u x)]
  periodic g b _ _ _ _ _ _ := by simp only [effect, L.endpt_rot, rotate_shift]
  plot g b θ _ u d _ p t x hx :=
    (L.end_disc h (show Wander (fun z => O2.proper (θ z) * g) from
      ⟨g, θ, d, fun z hz => (t z hz).1, rfl⟩) b ((Disc.const x).add (p x hx)) (x := x)
      (fun z hz => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact ((t z hz).2.2.2 x).trans_lt L.tiny)).sub (Disc.const x)
  ni _ _ _ _ _ _ _ _ ng nb _ nu _ :=
    (L.end_ni h ng.liftLeft nb.liftLeft (NearlyInternalOn.id.snd.add nu)).sub NearlyInternalOn.id.snd

theorem trace (h : Warm L.R a w) (g : O2) (b : Bool) :
    ∃ v, IsTrace univ zone L.s.n (L.s.ops (L.effect a w) 0 g b) v ∧
      (∀ x, v 0 x = 0) ∧
      (∀ x, v L.s.n x = conjugate g ((L.imposed (signed b a) w).p 1) x - x) := by
  let p i := conjugate g (L.endpt (signed b a) w (L.s.g i) (L.s.b i))
  have ok := L.loop_ok (h.sign b)
  have t : L.ringCount.Small L.r (te (-16)) p := ok.small.rotate g
  refine ⟨fun i x => fold p i x - x, {
    mem i hi := ⟨(t.ni_space hi).sub NearlyInternalOn.id, fun x => (t.displacement x hi).trans light⟩
    ni := t.ni_fold.sub NearlyInternalOn.id.snd
    step i hi x _ := by
      dsimp only
      rw [t.step x hi]
      simp only [p, Schedule.ops, effect, add_sub_cancel, L.endpt_rot, rotate_mul, sign_xor]
  }, fun x => by dsimp only; rw [t.start, sub_self], fun x => ?_⟩
  rw [imposed, ok.stop]
  exact congrArg (· - x) (ok.small.fold_rotate g x L.ringCount.top)

/-- Endpoint symmetry, including amplitude parity, from schedule symmetry.
We compare two traces on displacements, one following the reference schedule and
one following its rotation/sign translate; the latter also has a concrete
description via conjugation (`trace`). -/
theorem central (h : Warm L.R a w) (g : O2) (b : Bool) :
    conjugate g ((L.imposed (signed b a) w).p 1) = (L.imposed a w).p 1 := by
  obtain ⟨v, hv, i, f⟩ := L.trace h g b
  obtain ⟨v', hv', i', f'⟩ := L.trace h 1 false
  have fee : ‖L.s.n‖ * ‖gain‖ < 1 := by trop [L.B.cost]
  funext x
  have e := L.B.sym (L.admiss h) fee (q := 0) (by simp) hv hv'
    (fun x _ => (i x).trans (i' x).symm) (mem_univ x)
  rw [f, f', rotate_one] at e
  exact sub_left_inj.mp e

theorem imposed_equiv (h : Warm L.R a w) (g : O2) (x) :
    (L.imposed a w).p 1 (g.act x) = g.act ((L.imposed a w).p 1 x) := by
  have e := congrFun (L.central h g false) (g.act x)
  rw [conjugate, O2.inv_act_cancel] at e
  exact e.symm

theorem imposed_even (h : Warm L.R a w) :
    (L.imposed (-a) w).p 1 = (L.imposed a w).p 1 := by
  have e := L.central h 1 true
  rw [rotate_one] at e
  exact e

end Studio
end HarmonicTransfer.Tip.PrescribedStep.Lathe

/-!
## Vertical readout

Each atom has exact vertical shear action near the two disks; by schedule
symmetry it's enough to average over ± and quarter-turn. This isolates
the bracket at order amplitude squared.
-/

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe.Studio

open Analysis.AsymptoticField Set Function Metric
open scoped FastCol

variable [Scale]

def quarter := O2.proper (fixed (Real.pi / 2) / τ)

def cross (x : AsymptoticVector2) := quarter.act2 x

theorem cross_eq (x : AsymptoticVector2) : cross x = O2.spin2 x := by
  rw [cross, quarter, O2.rotate2_apply, mul_div_cancel₀ _ tau_ne, ccos_fixed, csin_fixed]
  simp

theorem cross_pair (x : AsymptoticVector2) (g : O2) :
    (g.act2 x 0)^2 + (g.act2 (cross x) 0)^2 = x ⬝ᵥ x := by
  have e := congrFun (g.spin2_act2 x) 0
  rw [Pi.smul_apply, O2.spin2_zero, smul_eq_mul] at e
  rw [← g.dotProduct_act2 x, dotProduct, Fin.sum_univ_two, ← sq, ← sq, cross_eq]
  congr 1
  rw [← neg_sq (g.act2 x 1), e, mul_pow, g.sign_sq, one_mul]

variable [Params] (L : Studio) {b : Bool} {a : 𝓡} {w : Height} {x : AsymptoticVector2}

/-- First derivative of the shear signal in translation direction.
Pairing quarter-turns recovers twice the desired height. -/
def first (w : Height) (b : Bool) (x : AsymptoticVector2) :=
  L.W.K (w b) (x ⬝ᵥ x) + 2 * (x 0)^2 * deriv (L.W.K (w b)) (x ⬝ᵥ x)

theorem first_pair (g : O2) (hw : Actuator L.R (w b)) (hx : x ⬝ᵥ x ≤ 1) :
    L.first w b (g.act2 x) + L.first w b (g.act2 (cross x)) = 2 * w b x := by
  unfold first
  have e : cross x ⬝ᵥ cross x = x ⬝ᵥ x := quarter.dotProduct_act2 x x
  rw [g.dotProduct_act2, g.dotProduct_act2, e, add_add_add_comm,
    ← add_mul, ← mul_add, cross_pair, ← (L.ok.handles hw).deriv x hx]
  ring

def probe (w : Height) (b : Bool) (x : AsymptoticVector2) (r z : 𝓡) :=
  L.signal w b (shifted x (r * z))

omit [Params] in
theorem base_shift (x a) :
    shifted x a 0 = x 0 + a ∧
      shifted x a ⬝ᵥ shifted x a = x ⬝ᵥ x + a * (2 * x 0 + a) := by
  simp [shifted, e, asymptoticUnitVec, dotProduct, Fin.sum_univ_two]
  ring

theorem probe_deriv (hw : Actuator L.R (w b)) (x r) :
    deriv (L.probe w b x r) 0 = r * L.first w b x := by
  unfold probe signal
  simp only [(base_shift _ _).1, (base_shift _ _).2]
  have df : HasDerivAt (fun z => r * z) r 0 :=
    by simpa only [mul_one] using (hasDerivAt_id' 0).const_mul r
  have du := (df.fun_mul (df.const_add (2 * x 0))).const_add (x ⬝ᵥ x)
  have k u := (((L.ok.handles hw).reg.regAt (x := u) Filter.univ_mem).diff).hasDerivAt
  refine ((df.const_add (x 0)).fun_mul ((k _).comp 0 du)).deriv.trans ?_
  simp only [comp_apply, mul_zero, zero_mul, add_zero, first]
  ring

variable [FarApart]

theorem probe_disc (hw : Actuator L.R (w b)) (hx : Fog x)
    {r} (e : ‖r‖ = te (-1)) : BDisc (L.probe w b x r) 1 := by
  have hx0 := (norm_le_pi_norm x 0).trans hx.norm
  have rz z (hz : ‖z‖ < 1) : ‖r * z‖ < te (-1) := by
    rw [norm_mul, e]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) hz
  have bnd z hz := (rz z hz).le.trans width_le
  have dr := (Disc.const r).mul Disc.id
  unfold probe signal
  simp only [(base_shift _ _).1, (base_shift _ _).2]
  have k := L.ok.handles hw
  refine Disc.bdisc ?_ (fun z hz => um_mul_left (um_add hx0 (bnd z hz)) (k.jet _).norm)
  have p := pow_pos (zero_lt_one.trans L.one) 4
  have h := Span.of_jet (inv_pos.mpr p) k.reg k.jet
  refine ((Disc.const (x 0)).add dr).mul <| h (x ⬝ᵥ x)
    ((Disc.const _).add (dr.mul ((Disc.const (2 * x 0)).add dr))) fun z hz => ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
  have t : ‖2 * x 0‖ ≤ 1 := um_mul_left (norm_ofNat_col _).le hx0
  refine (mul_le_of_le_one_right (norm_nonneg _) (um_add t (bnd z hz))).trans_lt
    ((rz z hz).trans_le (width_eq.trans_le (inv_anti₀ p (le_trans ?_ L.upper))))
  exact pow_le_pow_right₀ L.one.le (by decide)

theorem error2 (h : Warm L.R a w) (b) (hx : Fog x) :
    ‖L.signal w b (shifted x a) - L.signal w b x - a * L.first w b x‖ ≤
      ‖a‖^2 * pe 1 := by
  let r := cpowN (Ex.trim * (-1))
  have e : ‖r‖ = te (-1) := norm_cpowN _
  have z : ‖a / r‖ < 1 := by trop [h.1]
  have q := (L.probe_disc (h.2 b) hx e).norm_sub_sub_deriv_le z (y := 0) (by simp)
  rw [L.probe_deriv (h.2 b), probe, probe, sub_zero, mul_zero,
    mul_div_cancel₀ _ (cpowN_pos _).ne', smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (cpowN_pos _).ne', show shifted x 0 = x by simp [shifted]] at q
  exact q.trans (by trop)

theorem diff2 (h : Warm L.R a w) (b) (hx : Fog x) :
    ‖L.signal w b (shifted x a) - L.signal w b (shifted x (-a)) -
      2 * a * L.first w b x‖ ≤ ‖a‖^2 * pe 1 := by
  have n : Warm L.R (-a) w := h.sign true
  have q := L.error2 n b hx
  rw [norm_neg] at q
  have d := um_sub (L.error2 h b hx) q
  rwa [sub_sub_sub_comm, sub_sub_sub_cancel_right, neg_mul, sub_neg_eq_add, ← add_mul,
    ← two_mul] at d

/-- One atom's exact vertical contribution (rotated shear). -/
def addend (w : Height) (b : Bool) (x : AsymptoticVector2) (a i : 𝓡) :=
  let s := signed (L.s.b i) a
  L.fare s * L.signal w b (shifted ((L.s.g i)⁻¹.act2 x) s)

def pair (w b x a i) := L.addend w b x a i + L.addend w b x (-a) i

/-- Four-term sum for one atom. The signed fare pays for one power
of the amplitude; differencing the translated signals pays for the other.
Unified error with the count discount, ready to sum. -/
theorem four (h : Warm L.R a w) (b) (hx : x ⬝ᵥ x ≤ 1) (i) :
    ‖L.pair w b x a i + L.pair w b (cross x) a i -
      L.s.n⁻¹ * (4 * (a^2 * w b x))‖ ≤ ‖a‖^3 * pe 1 * ‖L.s.n⁻¹‖ := by
  let g := (L.s.g i)⁻¹
  have q := um_add (L.diff2 h b ((fog hx).rotate g))
    (L.diff2 h b ((show Fog (cross x) from (fog hx).rotate quarter).rotate g))
  rw [sub_add_sub_comm, ← mul_add, L.first_pair _ (h.2 b) hx] at q
  have e y : L.pair w b y a i = L.fare a *
      (L.signal w b (shifted (g.act2 y) a) - L.signal w b (shifted (g.act2 y) (-a))) := by
    refine (sign_pair (fun s => L.fare s * L.signal w b (shifted (g.act2 y) s)) _ _).trans ?_
    simp only [fare, neg_mul, mul_sub, ← sub_eq_add_neg]
  rw [e, e, ← mul_add, show L.s.n⁻¹ * (4 * (a^2 * w b x)) =
    L.fare a * (2 * a * (2 * w b x)) by unfold fare; ring, ← mul_sub, fare, norm_mul]
  trop [q]

open PrescribedStep.Count

theorem push_disk (h : Warm L.R a w) (i) (hx : Fog x) {z} (d : Deck b z) :
    (L.loop a w).push i (pt L.C x z) = pt L.C x (z + L.addend w b x a i) := by
  simp only [loop, L.endpt_rot]
  rw [conjugate, act_pt, L.atom_disk (h.sign _) (hx.rotate _) d, act_pt, O2.act2_inv_cancel]
  rfl

variable [HarmCol] [HarmColAlgebra]

theorem near (h : Warm L.R a w) (hx : Fog x) (b) :
    NearlyInternalOn (L.addend w b x a) L.ringCount.idx ∧
      L.ringCount.sum (L.addend w b x a) =
        (L.imposed a w).p 1 (pt L.C x (guideZ b)) 2 - guideZ b := by
  obtain ⟨n, e⟩ := shears (L.loop_ok h) (.const x) (fun i _ => L.push_disk h i hx) (deck b)
  refine ⟨n, ?_⟩
  rw [imposed, e, pt, mk3_two, add_sub_cancel_left]

theorem pair_sum (h : Warm L.R a w) (hx : Fog x) (b) :
    NearlyInternalOn (L.pair w b x a) L.ringCount.idx ∧
      L.ringCount.sum (L.pair w b x a) =
        2 * ((L.imposed a w).p 1 (pt L.C x (guideZ b)) 2 - guideZ b) := by
  have k : Warm L.R (-a) w := h.sign true
  obtain ⟨m, e⟩ := L.near h hx b
  obtain ⟨n, f⟩ := L.near k hx b
  refine ⟨m.add n, (isum_add m n).trans ?_⟩
  rw [L.imposed_even h] at f
  exact (congrArg₂ (· + ·) e f).trans (two_mul _).symm

/-- Third-order vertical error at a guide. Each of the four readings is
actually the same, by schedule symmetry; thus it suffices to control
the sum of their errors. -/
theorem imposed_vertical (h : Warm L.R a w) (b) (hx : x ⬝ᵥ x ≤ 1) :
    ‖(L.imposed a w).p 1 (pt L.C x (guideZ b)) 2 - guideZ b - a^2 * w b x‖ ≤
      ‖a‖ ^ 3 * pe 1 := by
  obtain ⟨m, e⟩ := L.pair_sum h (fog hx) b
  obtain ⟨n, f⟩ := L.pair_sum h (show Fog (cross x) from (fog hx).rotate quarter) b
  conv_rhs at f =>
    rw [cross, ← act_pt, L.imposed_equiv h, O2.act_two]
  let k := 4 * (a^2 * w b x)
  have s := L.ringCount.pay ((m.add n).sub (NearlyInternalOn.const ((L.ringCount : 𝓡)⁻¹ * k)))
    (fun i _ => L.four h b hx i) L.ringCount.top
  unfold StepCount.total at s
  unfold StepCount.sum at e f
  rw [isum_sub (m.add n) (.const _), isum_add m n, e, f, ← add_mul,
    show (2 : 𝓡) + 2 = 4 by norm_num, isum_const, smul_eq_mul, L.ringCount.size,
    mul_inv_cancel_left₀ L.ringCount.pos.ne'] at s
  unfold k at s
  rwa [← mul_sub, norm_mul, norm_ofNat_col, one_mul] at s

end HarmonicTransfer.Tip.PrescribedStep.Lathe.Studio

/-!
## Trim program

Final application of symmetry. The remaining price tags follow by
testing on the enlarged amplitude disk.
-/

namespace HarmonicTransfer.Tip.PrescribedStep

open Analysis.AsymptoticField Set Function Lathe
open scoped FastCol

section
variable [Scale] [Params] [FarApart]

abbrev heat := cpowN (Ex.trim * (-20))
abbrev stroke (z : 𝓡) := z * heat

theorem save {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y]
    (f : 𝓡 → Y) (d : BDisc (fun z => f (stroke z)) (te 1))
    {a} (h : ‖a‖ ≤ de (-0.86)) :
    ‖f a - f 0‖ ≤ de (-0.75) ∧
    (f (-a) = f a → ‖f a - f 0‖ ≤ ‖a‖ ^ 2 * pe 1) := by
  let z := a / heat
  have hz : ‖z‖ < 1 := by trop [h]
  have reach : stroke z = a := div_mul_cancel₀ _ (cpowN_pos _).ne'
  have idle : stroke 0 = 0 := zero_mul _
  constructor
  · have e := d.norm_sub_le hz (y := 0) (by simp)
    rw [reach, idle, sub_zero] at e
    exact e.trans (by trop [h])
  · intro ev
    have neg : stroke (-z) = -a := by rw [stroke, neg_mul, ← stroke, reach]
    have e := Asymptotic.BDisc.quadratic d hz (by rw [reach, neg, ev])
    rw [reach, idle] at e
    exact e.trans (by trop)

variable {R : ℝ} {a : 𝓡} {w : Height}

omit [FarApart] in
theorem cold (R) : Warm R 0 0 :=
  ⟨norm_zero.trans_le (Real.exp_pos _).le, fun _ =>
    ⟨RegularOn.const _, fun _ _ _ => rfl, fun _ =>
      (JetBound.const (0 : 𝓡)).mono (norm_zero.trans_le zero_le_one)⟩⟩

theorem warmed (h : Active R a w) : Warm R a w :=
  ⟨h.1.trans (Real.exp_le_exp.mpr (by separate)), h.2⟩

omit [FarApart] in
theorem warmer (h : Active R a w) (z) (hz : ‖z‖ < 1) : Warm R (stroke z) w :=
  ⟨um_mul_left hz.le (norm_cpowN _).le, h.2⟩

namespace Lathe.Studio

variable (L : Studio)

def input (a : 𝓡) (w : Height) (b : Bool) := L.imposed (signed b a) w

/-- Final symmetrization pass: impose symmetry for the raw evolution while
keeping the already symmetric imposed endpoint. -/
def program (a : 𝓡) (w : Height) := L.B.chorus (L.input a w)

omit [FarApart] in
theorem program_zero (w) : L.program 0 w = L.program 0 0 := by
  unfold program input
  simp only [sign_zero, L.imposed_zero w]

theorem final_fee : L.B.L * L.imposedFee ≤ te 1 := by
  trop [L.B.cost, L.cost_le.trans L.peak_fee]

variable [HarmCol] [HarmColAlgebra]

theorem duo (h : Warm L.R a w) : Duo L.r L.imposedFee (L.input a w) where
  clip b := L.imposed_clip (h.sign b)
  start b := L.imposed_start (h.sign b)

theorem program_var {a : 𝓡 → 𝓡} {w : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Warm L.R (a z) (w z))
    (d : Disc a) (q : ∀ b x, Disc (fun z => w z b x)) :
    Variation (fun z => L.program (a z) (w z)) :=
  L.B.variation (f := fun z => L.input (a z) (w z)) fun b =>
    L.imposed_variation (fun z hz => (h z hz).sign b) (sign_disc b d) q

theorem program_end (h : Warm L.R a w) :
    (L.program a w).p 1 = (L.imposed a w).p 1 :=
  L.B.stop (L.duo h)

theorem suits [Sig.FlowTheory] (h : Warm L.R a w) : Suits L.r (L.program a w) :=
  L.B.suits (L.duo h) L.final_fee
    (fun _ hx => (L.imposed_end h).outside hx) (L.imposed_equiv h)

theorem program_idle [Sig.SolveTheory] : Idle L.r (L.program 0 0) :=
  L.B.idle (n := L.ringCount.mul L.length) (L.duo (cold _)) fun b => by
    rw [input, sign_zero]
    exact (L.imposed_idle (cold _)).2

theorem program_init (w) : (L.program 0 w).p 1 = id := by
  rw [L.program_zero w, L.program_end (cold _), (L.imposed_idle (cold _)).1]

theorem program_even (h : Warm L.R a w) :
    (L.program (-a) w).p 1 = (L.program a w).p 1 := by
  have k : Warm L.R (-a) w := h.sign true
  rw [L.program_end k, L.program_end h, L.imposed_even h]

variable [Sig.FlowTheory]

theorem program_parity (h : Warm L.R a w) :
    SameAt L.r 1 (L.program (-a) w).p (L.program a w).p := by
  have k : Warm L.R (-a) w := h.sign true
  exact Baton.parity (L.duo h) (L.duo k) fun b => by rw [input, input, sign_xor]; rfl

theorem spec (h : Active L.R a w) : TrimSpec L.C L.R (L.program 0 0) a w (L.program a w) := by
  have p := warmed h
  have q z hz := L.suits (warmer h z hz)
  have v := L.program_var (a := stroke) (w := fun _ => w) (warmer h)
    (Disc.id.mul (.const heat)) (fun _ _ => .const _)
  have pay t x := save (fun s => (L.program s w).p t x - x)
    (((v.disc t x).sub (.const _)).bdisc fun z hz => ((q z hz).joint (t, x)).norm) h.1
  exact {
    toSuits := L.suits p
    endpoint x := by
      have e := (pay 1 x).2 (by rw [L.program_even p])
      rwa [L.program_init, id_eq, sub_self, sub_zero] at e
    vertical b x hx := by
      rw [L.program_end p]
      exact L.imposed_vertical p b hx
    path_eq ha := by rw [ha]; exact L.program_zero w
    motion t x := by
      have m := (pay t x).1
      rwa [sub_sub_sub_cancel_right, L.program_zero w] at m
    wave_small t := by
      rw [← L.program_zero w]
      exact (save (fun s => (L.program s w).cmd t)
        ((v.cmd t).bdisc fun z hz => ((q z hz).rate_cmd t).norm) h.1).1 }

theorem trim [Sig.SolveTheory] : TrimProgram L.C L.R L.program where
  idle := L.program_idle
  play h := L.spec h
  even h := L.program_even (warmed h)
  parity h := L.program_parity (warmed h)
  variation h := L.program_var (fun _ hz => warmed (h _ hz))

end Lathe.Studio
end

end HarmonicTransfer.Tip.PrescribedStep

/-! ## Compile stretches and trims -/

namespace HarmonicTransfer.Tip

open PrescribedStep PrescribedStep.Lathe Analysis.AsymptoticField Set

variable [HarmCol] [HarmColAlgebra] [Sig.FlowTheory] [Sig.SymTheory]

/-- Implement every ordinary step in a stretch. -/
public theorem ordinarySteps [Scale] [p : Params]
    [FarApart] (cheap : AsymptoticSynthesis.cost ≤ p.B 1)
    {g : Seg} (hg : g.Good) : ∃ f, g.Plays f := by
  obtain ⟨f, l⟩ := Low.synth cheap (Hyper.kSet_Iio g.n) hg.work_one hg.work_max
    (m := g.travel) (fun _ hi => (hg.step hi).request) (hg.ni_v.mono (subset_univ _))
  obtain ⟨B⟩ := baton
  let v j (_ : Bool) := f j
  have d j (hj : j ∈ Iio g.n) : Duo 1 (te 0.01) (v j) :=
    ⟨fun _ => l.clip j hj, fun _ => l.start j hj⟩
  have stop {j} (hj : j < g.n) : (v j false).p 1 = g.f j (j + 1) :=
    (l.stop j hj).trans (hg.step hj).endpoint
  refine ⟨fun j => B.chorus (v j), B.tracks d (fun _ => l.tracks), ?_,
    fun {j} hj => (B.stop (d j hj)).trans (stop hj)⟩
  intro j hj
  refine B.suits (d j hj) (by trop [B.cost]) (fun x hx => ?_) (fun k x => ?_)
  · unfold v
    rw [l.stop j hj]
    exact Low.support (hg.step hj).request hg.work_max hx
  · rw [stop hj]
    exact (hg.maps (le_add_of_nonneg_right zero_le_one) (Hyper.hsucc_le hj)).equiv k x

variable [Sig.SolveTheory]

public theorem trimStep [Scale] [p : Params] [FarApart] (cheap : AsymptoticSynthesis.cost ≤ p.B 1)
    {C : 𝓡} {R : ℝ} (c : ‖C‖ = 1) (one : 1 < R) (ceiling : trimRate R ≤ poseMax) :
    ∃ f, TrimProgram C R f := by
  obtain ⟨W, ok⟩ := WheelPf.wheel one
  obtain ⟨B⟩ := baton
  obtain ⟨F, d⟩ := Forge.forged c one B cheap
  let L : Studio := ⟨C, R, B, W, F, c, one, ceiling, ok, d⟩
  exact ⟨L.program, L.trim⟩

public theorem chooseRoutes : WStep (LayoutOK FarApart) (Routes : RoutesOK) := by
  have cheap : Earlier 1 (fun _ => AsymptoticSynthesis.cost) := by intro _ _ _; rfl
  filter_upwards [cheap.eventually_lt_B] with p cost
  intros
  have h := LayoutOK.good.horizontal.toGood
  obtain ⟨a, ha⟩ := ordinarySteps cost.le h
  obtain ⟨b, hb⟩ := ordinarySteps cost.le LayoutOK.good.vertical.toGood
  have radius : ‖Layout.geo.h.radius‖ = 1 :=
    ((Arch.norm_le h.radius_arch).antisymm (norm_mono zero_le_one h.radius_one)).trans norm_one
  choose f hf using fun i : Tier =>
    trimStep cost.le radius (one_lt_freq i) (trimRate_le i)
  let routes : Routes := ⟨a, f, b⟩
  exact ⟨routes, ha, hf, hb⟩

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
