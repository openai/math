module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.ReturnWordsForTesterSymmetry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.Lathe.Rotor
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Assemble
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Device
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Picard
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Request.UniquenessOfFlow
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Synthesis setup -/

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol

variable [Scale]
variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]
variable [p : Params]

structure Low (S : Set J) (m : J → AsymptoticSynthesis.Travel) (F : J → PrescribedStep) : Prop where
  tracks : NITracks S F
  clip : ∀ j ∈ S, Clip 1 (te 0.01) (F j)
  start : ∀ j ∈ S, (F j).p 0 = id
  stop : ∀ j ∈ S, (F j).p 1 = (m j).f 1
  variation {j : 𝓡 → J} :
    (∀ z, ‖z‖ < 1 → j z ∈ S) →
    (∀ t x, Disc (fun z => (m (j z)).v t x)) →
    (∀ z, ‖z‖ < 1 → ∀ t x, ‖(m (j z)).v t x - (m (j 0)).v t x‖ ≤ te (-1)) →
    Variation (fun z => F (j z))

variable [FarApart]

namespace Low

open Real (exp)

private abbrev h := p.S 215
private abbrev W := cpowN h

private theorem work (x : 𝓡) (hx : ‖x‖ ≤ cabin) : x ≤ W :=
  (col_lt (cpowN_pos h).le (by trop [hx])).le

variable {C : ℝ}

omit [Scale] in
private theorem budget (c : C ≤ p.B 1) : exp (C * h) ≤ te 0.01 :=
  Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right c (show 0 ≤ h by separate)).trans (by separate))

private def piece (g : AsymptoticSynthesis.Piece) : PrescribedStep := ⟨g.f, g.cmd⟩

variable {m : AsymptoticSynthesis.Travel} {g : AsymptoticSynthesis.Piece} {r : 𝓡}

omit [Params] [FarApart] in
private theorem cheap_turn {p : Map3} {g}
    (rig : ∀ {x}, ‖x‖ ≤ 1 → RigOn p (ball x 1))
    (iso : ∀ {x y}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖p x - p y‖ = ‖x - y‖)
    (wg : Wander g) : PosePlot (fun z => conjugate (g z) p) where
  disc x hx := by
    have bd z : ‖(g z)⁻¹.act x‖ ≤ 1 := by rwa [O2.norm_act]
    have dx := wg.inv_act (Disc.const x)
    refine wg.act ((rig (bd 0)) dx ?_)
    intro z hz
    rw [mem_ball_iff_norm]
    exact (WDisc.of_bdisc (dx.bdisc (fun z _ => bd z)) rfl).lt zero_lt_one hz
  pair x y hx hy z _ := by
    have e (k : O2) : ‖conjugate k p x - conjugate k p y‖ = ‖x - y‖ := by
      rw [gap_rotate, iso (by rwa [O2.norm_act]) (by rwa [O2.norm_act]), O2.norm_sub_act]
    rw [e, e]

omit [Params] [FarApart] in
theorem support (d : AsymptoticSynthesis.Request 0 r m) (nr : ‖r‖ ≤ 1) {t x} (hx : 1 < ‖x‖) :
    m.f t x = x :=
  d.support _ (col_lt (clen_nonneg x) (by rw [norm_clen]; exact nr.trans_lt hx))

private theorem to_pose (c : exp (C * h) ≤ te 0.01) (hr : ‖r‖ ≤ 1)
    (req : AsymptoticSynthesis.Request 0 r m) (d : AsymptoticSynthesis.Success C 0 h r W m g) (t)
    (far : Span (te (-1)) (g.f t)) :
    Pose 1 (g.f t) := by
  have rf : Regular (g.f t) := d.regular_f.after ((RegularOn.const t).prod RegularOn.id)
  have rb : Regular (g.b t) := d.regular_b.after ((RegularOn.const t).prod RegularOn.id)
  have jf {x} := d.space_f le_rfl t (x := x)
  have jb {x} := d.space_b le_rfl t (x := x)
  simp only [AsymptoticSynthesis.Rate, mul_zero, neg_zero, Real.exp_zero] at jf jb
  have rig {x} (hx : ‖x‖ ≤ 1) : RigOn (g.f t) (ball x 1) :=
    rigOn_ball_of_cjet zero_lt_one (rf.mono (subset_univ _))
      (fun _ hy => jf (uball hx le_rfl hy))
  have iso {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖g.f t x - g.f t y‖ = ‖x - y‖ := by
    refine le_antisymm ((rf.mono (subset_univ _)).lip_on_unit_ball @jf hy hx) ?_
    have b := (rb.mono (subset_univ _)).lip_on_unit_ball @jb (jf hy).norm (jf hx).norm
    rwa [d.left_inv, d.left_inv] at b
  exact {
    reg := rf
    bijective := ⟨(d.left_inv t).injective, (d.right_inv t).surjective⟩
    det := d.det t
    drift {x} _ := (d.joint_f (t, x)).norm.trans (by trop [c])
    rig_far _ := far _
    outer_norm {x} hx := by
      have near := d.radial_sharp t x
      rw [support req hr hx] at near
      rw [← norm_clen, um_eq (norm_clen x)]
      exact near.trans_lt ((Real.exp_le_one_iff.mpr (by separate)).trans_lt hx)
    one := le_rfl
    upper := te_one
    stays x := ⟨fun hx => by
      have b := (jb hx).norm
      rwa [d.left_inv] at b, fun hx => (jf hx).norm⟩
    rig hx := by rw [inv_one]; exact rig hx
    back hx hy := by rw [one_mul, iso hx hy]
    orbit hx hy := ⟨0, by rw [iso hx hy]; simp⟩
    turn wg := cheap_turn rig iso wg }

private theorem to_clip (c : exp (C * h) ≤ te 0.01) (hr : ‖r‖ ≤ 1)
    (req : AsymptoticSynthesis.Request 0 r m) (d : AsymptoticSynthesis.Success C 0 h r W m g) :
    Clip 1 (te 0.01) (piece g) := by
  have wide := (inv_anti₀ (Real.exp_pos _) c).trans_eq (Real.exp_neg _).symm
  have far : te (-1) ≤ (te 0.01)⁻¹ := by trop []
  have j := (Span.of_jet (Real.exp_pos _) (d.regular_f.sub RegularOn.id.snd) d.joint_f).mono wide
  have joint (t x) : RigOn (uncurry g.f) (ball t (te 0.01)⁻¹ ×ˢ ball x (te 0.01)⁻¹) := by
    rw [ball_prod_same]
    exact ((j _).add RigOn.id.snd).congr (fun _ _ => sub_add_cancel ..)
  have pos := inv_pos.mpr (Real.exp_pos (Ex.trim * 0.01))
  exact {
    ni_p := d.regular_f.ni
    ni_cmd := d.regular_cmd.ni
    pose t := to_pose c hr req d t fun x _ dq mq =>
      (joint t x ((Disc.const t).prodMk dq)
        (fun z hz => ⟨mem_ball_self pos, ball_subset_ball far (mq z hz)⟩) : _)
    wave t x hx := by
      have b := work _ (show ‖clen (g.f t x)‖ ≤ cabin by rw [norm_clen]; exact hx)
      simp only [piece, d.wave t b]
      exact d.ode t x
    span_p x t _ dq mq := (joint t x (dq.prodMk (.const x))
      (fun z hz => ⟨mq z hz, mem_ball_self pos⟩) : _)
    span_cmd := (Span.of_jet (Real.exp_pos _) d.regular_cmd d.rate_cmd).mono wide
    cost t := (d.rate_cmd t).norm.trans c
    one := Real.one_le_exp_iff.mpr (by separate)
    before ht := ⟨(d.before ht).trans d.start.symm, d.quiet (fun g => g.1.not_ge ht)⟩
    after ht := ⟨d.after ht, d.quiet (fun g => g.2.not_ge ht)⟩ }

theorem synth
    (c : AsymptoticSynthesis.cost ≤ p.B 1)
    {S : Set J} {m : J → AsymptoticSynthesis.Travel} (hs : KSet S) (hr : 1 ≤ r) (nr : ‖r‖ ≤ 1)
    (req : ∀ j ∈ S, AsymptoticSynthesis.Request 0 r (m j))
    (ni : NearlyInternalOn (fun z : J × 𝓡 × AsymptoticVector3 => (m z.1).v z.2.1 z.2.2) (S ×ˢ univ)) :
    ∃ F, Low S m F := by
  have pos : 0 ≤ h := by separate
  have A : AsymptoticSynthesis.Family 0 h r W S m :=
    ⟨le_rfl, pos, hr, work _ (nr.trans (by trop [])), nr.trans_eq Real.exp_zero.symm,
      (norm_cpowN _).le, .inl hs, req, ni⟩
  obtain ⟨g, d⟩ := AsymptoticSynthesis.synthesize A
  have k j hj := to_clip (budget c) nr (req j hj) (d.success j hj)
  refine ⟨fun j => piece (g j), ⟨d.ni_f, d.ni_cmd⟩, k,
    fun j hj => (d.success j hj).start, fun j hj => (d.success j hj).endpoint, ?_⟩
  intro j mj dj fee
  have less : te (-1) < exp (-10 * (AsymptoticSynthesis.cost * h)) := by trop [budget c]
  have tr := AsymptoticSynthesis.Works.disc d A j mj dj less fee
  exact ⟨fun t => ⟨fun x _ => tr t x,
    fun _ _ hx hy z hz =>
      (((k _ (mj z hz)).pose t).iso hx hy).trans
        (((k _ (mj 0 (by simp))).pose t).iso hx hy).symm⟩,
    tr, AsymptoticSynthesis.Works.disc_cmd d A j mj dj⟩

end Low

end HarmonicTransfer.Tip.PrescribedStep

end

/-!
## One kick-and-twist step

This is the *innermost* application of signature symmetrization in trim;
it will provide the Beat certificate when idle. Every clip is cheap,
and its endpoint realizes exactly a compact flow: first the kick from
the Hamiltonian cutoff, then a fixed twist. At zero cue only the twist
remains (but not merely a twist path!).
-/

noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe

open Analysis.AsymptoticField Set Function Filter Metric
open Asymptotic.CW
open scoped FastCol Topology

variable [Scale]

@[expose] public section

/-- Angular increment and kick coefficients. -/
abbrev Key := 𝓡 × Cue

section
variable [Params]

def Keys (R : ℝ) : Set Key := {u | ‖u.1‖ ≤ R⁻¹ ∧ ‖u.2‖ ≤ te (-20)}

abbrev lowFee (B : Baton) := B.L * te 0.01

/-- Ready to animate one atom stripe. Incremental twist by `u.1`
is exact on its own (`idle`); kick parameters `u.2` give a precise
extra effect at guide disks (`point`), and only small change to the
endpoint everywhere (`fees`). We include beat guarantees after any
already accumulated twist. -/
structure Forged (C : 𝓡) (R : ℝ) (B : Baton) (F : Key → PrescribedStep) : Prop where
  tracks : NITracks (Keys R) F
  clip {u} : u ∈ Keys R → Clip 1 (lowFee B) (F u)
  start {u} : u ∈ Keys R → (F u).p 0 = id
  outside {u} : u ∈ Keys R → ∀ x, 1 < ‖x‖ → (F u).p 1 x = x
  fees {u} : u ∈ Keys R → ∀ x, ‖(F u).p 1 x - spin C u.1 x‖ ≤ te (-20)
  point {u} : u ∈ Keys R → Single u.2 → ∀ {b y z}, Fog y → Deck b z →
    (F u).p 1 (pt C y z) = spin C u.1 (pt C (y + u.2.1 • e) (z + u.2.2 b ⬝ᵥ y))
  idle {u} : u ∈ Keys R → u.2 = 0 → (F u).p 1 = spin C u.1
  beat {u r p} : u ∈ Keys R → u.2 = 0 → 1 ≤ r → r ≤ te 1 → Rotor r p →
    Beat r ((F u).after p).p
  variation {k : 𝓡} {j : 𝓡 → Cue} : (∀ z, ‖z‖ < 1 → (k, j z) ∈ Keys R) →
    Disc j → Variation (fun z => F (k, j z))

end

end

namespace Forge

open TwoRegionControl.Align

def puff (b : Bool) (v : Map3) (t : 𝓡) (x : AsymptoticVector3) := speed b t • v x

variable {C : 𝓡} {A : ℝ}

section
variable {v : Map3}

theorem flame (h : Flame C A v) (b t) : Flame C A (puff b v t) :=
  (h.smul (speed b t)).mono
    (mul_le_of_le_one_left (h.jet 0).nonneg (speed_jet b t).norm)

theorem reg (h : Flame C A v) (b) : Regular (uncurry (puff b v)) :=
  ((speed_regular b).after RegularOn.id.fst).smul (h.reg.after RegularOn.id.snd)

theorem jet (h : Flame C A v) (b p) : J (uncurry (puff b v)) p A := by
  apply JetBound.smul_one_left
  · exact (speed_jet b _).of_closedBall.comp_fst
      (fun x hx => (norm_fst_le x).trans hx)
  · exact (h.jet _).comp_snd (fun x hx => (norm_snd_le x).trans hx)

end

def hot (C k : 𝓡) : Map3 := fun x => k • swirl C x

def wind (C : 𝓡) (u : Key) : Tiny.Wind := fun t x =>
  puff false (kick C u.2) t x + puff true (hot C u.1) t x

def motion (C : 𝓡) (u : Key) : AsymptoticSynthesis.Travel := Tiny.travel (wind C u)

variable {u : Key}
variable (c : ‖C‖ = 1)

theorem wind_disc {j : 𝓡 → Cue} (d : Disc j) (k t x) :
    Disc (fun z => wind C (k, j z) t x) :=
  ((Disc.const (speed false t)).smul (kick_disc (C := C) d x)).add
    (.const (puff true (hot C k) t x))

include c

theorem wind_ni {s} : NearlyInternalOn
    (fun z : Key × 𝓡 × AsymptoticVector3 => wind C z.1 z.2.1 z.2.2) s :=
  (((speed_regular _).ni.after NearlyInternalOn.id.snd.fst).smul
    (kick_ni c NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd.snd)).add
    (((speed_regular _).ni.after NearlyInternalOn.id.snd.fst).smul
      (NearlyInternalOn.id.fst.fst.smul ((flame_swirl c).reg.ni.after NearlyInternalOn.id.snd.snd)))

theorem wind_fee {j j' : Cue} (h : ‖j‖ ≤ A) (h' : ‖j'‖ ≤ A) (k t x) :
    ‖wind C (k, j) t x - wind C (k, j') t x‖ ≤ A := by
  unfold wind
  rw [add_sub_add_right_eq_sub]
  have bound v := ((flame (kick_flame c v) false t).jet x).norm
  exact um_sub ((bound j).trans h) ((bound j').trans h')

theorem fuel (a : ‖u‖ ≤ A) (f : A < 1) :
    Tiny.Fuel 1 A (radius C) (wind C u) := by
  have k := (kick_flame c u.2).mono ((max_le_iff.mp a).2)
  have h := ((flame_swirl c).smul u.1).mono ((mul_one _).trans_le (max_le_iff.mp a).1)
  have both t := (flame k false t).add (flame h true t)
  exact {
    small := f
    reg := (reg k _).add (reg h _)
    jet p := ((jet k _ p).add_same (jet h _ p)).to_closedBall
    sol t := (both t).sol
    supp t := (both t).support
    silent ht := funext fun x => by simp [wind, puff, speed_off _ ht] }

/-- Exact endpoint when the kick follows a straight segment with constant velocity. -/
theorem translate (f : ‖u‖ < 1) (x v)
    (h : ∀ s : 𝓡, ‖s‖ ≤ 1 → kick C u.2 (x + s • v) = v) :
    (motion C u).f 1 x = spin C u.1 (x + v) := by
  let y := x + v
  let p t := x + halfClock false t • v
  let q t := spin C (halfClock true t * u.1) y
  have traj : CTraj (wind C u) (fun t => p t + q t - y) univ := by
    constructor
    · have a := (NearlyInternalOn.const x).add ((halfClock_regular false).ni.smul (.const v))
      have b := (regular_spin_joint C).ni.after
        (((halfClock_regular true).ni.mul (.const u.1)).prod (.const y))
      exact (a.add b).sub (.const y)
    · intro t _
      have a := ((halfClock_deriv false t).smul_const v).const_add x
      have b := (ode_spin C _ y).scomp t ((halfClock_deriv true t).mul_const u.1)
      refine ((a.add b).sub_const y).hasDerivWithinAt.congr_deriv ?_
      unfold wind puff hot q
      rcases halves t with ⟨e, z⟩ | ⟨e, z⟩
      · simp only [e, z, zero_mul, zero_smul, add_zero, spin_zero, id_eq, add_sub_cancel_right]
        unfold p
        rw [h _ (halfClock_jet _ _).norm]
      · have : p t = y := by simp [p, e, y]
        simp [this, z, smul_smul]
  have eq := (fuel c le_rfl f).good.unique ordConnected_univ Subset.rfl _
    (mapsTo_univ ..) traj (mem_univ 0) (mem_univ 1)
  change Tiny.step _ 0 1 x = _
  simpa [p, q, y, halfClock_start, halfClock_end, spin_zero] using eq.symm

theorem drift (f : ‖u‖ < 1) (x : AsymptoticVector3) :
    ‖(motion C u).f 1 x - spin C u.1 x‖ ≤ ‖u.2‖ := by
  have a : ‖((u.1, 0) : Key)‖ ≤ ‖u‖ :=
    max_le (le_max_left ..) ((norm_zero).trans_le (norm_nonneg _))
  have tr := translate c (a.trans_lt f) x 0 (fun _ _ =>
    norm_le_zero_iff.mp (((kick_flame c 0).jet _).norm.trans_eq norm_zero))
  rw [add_zero] at tr
  rw [← tr]
  exact (fuel c le_rfl f).good.lip_step (fuel c a f).good
    (fun _ _ _ _ => wind_fee c le_rfl (norm_zero.trans_le (norm_nonneg _)) _ _ _)
    trivial trivial trivial

omit c

variable [p : Params] [FarApart] {R : ℝ}

private theorem box (r : 1 < R) : ∃ S, KSet S ∧ Keys R ⊆ S ∧ ∀ u ∈ S, ‖u‖ < 1 := by
  have a : max (R⁻¹) (te (-20)) < 1 :=
    max_lt (inv_lt_one_of_one_lt₀ r) (Real.exp_lt_one_iff.mpr (by separate))
  obtain ⟨S, hs, hi, ho⟩ := exists_kSet_between_balls (0 : Key) a
  exact ⟨S, hs, fun _ h => hi (mem_closedBall_zero_iff.mpr (max_le_max h.1 h.2)),
    fun _ h => mem_ball_zero_iff.mp (ho h)⟩

public theorem forged
    [HarmCol] [HarmColAlgebra] [Sig.FlowTheory]
    (c : ‖C‖ = 1) (r : 1 < R) (B : Baton) (budget : AsymptoticSynthesis.cost ≤ p.B 1) :
    ∃ F, Forged C R B F := by
  obtain ⟨S, hs, inc, f⟩ := box r
  have req u h : AsymptoticSynthesis.Request 0 (radius C) (motion C u) :=
    (fuel c le_rfl (f u h)).request (by simp) (by simp)
  obtain ⟨G, l⟩ := Low.synth budget hs (one_radius C) (norm_radius c) req (wind_ni c)
  let g u (_ : Bool) := G u
  have d u (h : u ∈ Keys R) : Duo 1 (te 0.01) (g u) :=
    ⟨fun _ => l.clip _ (inc h), fun _ => l.start _ (inc h)⟩
  have fin u (h : u ∈ Keys R) := (B.stop (d u h)).trans (l.stop _ (inc h))
  have idle u (h : u ∈ Keys R) (z : u.2 = 0) : (g u false).p 1 = spin C u.1 := by
    refine (l.stop _ (inc h)).trans (funext fun x => ?_)
    have d := drift c (f _ (inc h)) x
    rw [z, norm_zero] at d
    exact sub_eq_zero.mp (norm_le_zero_iff.mp d)
  refine ⟨fun u => B.chorus (g u), {
    tracks := B.tracks d (fun _ => l.tracks.comp NearlyInternalOn.id inc)
    clip h := B.clip (d _ h)
    start h := B.start (d _ h)
    outside h x hx := by rw [fin _ h]; exact Low.support (req _ (inc h)) (norm_radius c) hx
    idle h z := (B.stop (d _ h)).trans (idle _ h z)
    beat {u _ _} h z lo hi k := by
      have s := h.1.trans (inv_lt_one_of_one_lt₀ r).le
      exact B.beat (d _ h) k lo hi (by rw [idle _ h z]; exact rotor c le_rfl s)
        (rotor c le_rfl ((norm_neg u.1).trans_le s)) (by
          rw [idle _ h z]; exact funext (spin_left _))
    point {u} h j _ _ _ y z := by
      have a := f _ (inc h)
      rw [fin _ h, translate c a _ _ (fun _ =>
          kick_slide c y z j ((le_max_right ..).trans_lt a)),
        pt_kick c y z]
    fees h x := by rw [fin _ h]; exact (drift c (f _ (inc h)) x).trans h.2
    variation {k j} m dj := B.variation (f := fun z => g (k, j z)) fun _ =>
      l.variation (j := fun z => (k, j z)) (fun _ h => inc (m _ h)) (wind_disc dj k)
        (fun _ h t x => (wind_fee c (m _ h).2 (m 0 (by simp)).2 k t x).trans
          (Real.exp_le_exp.mpr (by separate))) }⟩

end Forge

end HarmonicTransfer.Tip.PrescribedStep.Lathe

end

end OAI.MathematicalPhysics.NavierStokes
