module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Assemble
import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Inversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Solver
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Stitch
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam


open OAI.Analysis.AsymptoticField AnalyticDisc
open Flow Hyperfinite
open MotionJet OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Asymptotic.CW.Patch

open Function Metric Set
open GermDictionary (Q Germ)
open Calibrate
open TwoRegionControl (Active)
open scoped FastCol

variable [Scale]

/-!
## Dictionary playback by synthesis

Turn the compact-motion dictionary into low-degree commands. We work at
unit cost (zero exponent). The inputs will have norm ≤ ε < 1. We request
playback on a slightly larger set of inputs which is a KSet, still at unit
cost. The output is packaged as a `Kit`, also tracking trajectories, joint NI,
and analytic disc preservation.
-/

section

open GermDictionary (d good)

structure Plays (q : GermDictionary.Q) (c : Pulse) (F : Tiny.Wind) : Prop where
  beat : Active 0 1 c 1
  reg : Regular (uncurry F)
  start : F 0 = id
  stop : F 1 = ideal q
  plate (t) : Plate (F t)
  tracks (t) (x) (hx : x ∈ B) :
    HasDerivAt (fun s => F s x) (VJet.ceval (c t) (F t x)) t

/-- Dictionary implementation, to be perturbed by the leak and background. -/
structure Kit (ε : ℝ) where
  cmd : GermDictionary.Q → Pulse
  fwd : GermDictionary.Q → Tiny.Wind
  plays {q} : ‖q‖ ≤ ε → Plays q (cmd q) (fwd q)
  ni_cmd : NearlyInternalOn (uncurry cmd) (closedBall 0 ε ×ˢ univ)
  ni_fwd : NearlyInternalOn (fun p : GermDictionary.Q × 𝓡 ×
    AsymptoticVector3 => fwd p.1 p.2.1 p.2.2) (closedBall 0 ε ×ˢ univ)
  disc_cmd {q : 𝓡 → GermDictionary.Q} : Disc q → (∀ z, ‖z‖ < 1 → ‖q z‖ ≤ ε) →
    ∀ t, Disc (fun z => cmd (q z) t)
  disc_fwd {q : 𝓡 → GermDictionary.Q} : Disc q → (∀ z, ‖z‖ < 1 → ‖q z‖ ≤ ε) →
    ∀ t x, Disc (fun z => fwd (q z) t x)

theorem zeroI : (0 : 𝓡) ∈ I := left_mem_Icc.mpr zero_le_one
theorem oneI : (1 : 𝓡) ∈ I := right_mem_Icc.mpr zero_le_one
theorem stableB {x y : AsymptoticVector3} (hx : x ∈ B) (h : ‖y - x‖ < 1) : y ∈ B :=
  (IsUltrametricDist.ball_eq_of_mem hx).symm.subset (mem_ball_iff_norm.mpr h)

/-! ### Synthesis -/

open AsymptoticSynthesis
variable {ε : ℝ}

def motion (q : GermDictionary.Q) : AsymptoticSynthesis.Travel := Tiny.travel (GermDictionary.d.v q)

theorem family {S : Set GermDictionary.Q} (hk : KSet S)
    (hs : ∀ q ∈ S, ‖q‖ < 1) :
    AsymptoticSynthesis.Family 0 0 1 2 S motion where
  nonneg := le_rfl
  budget := le_rfl
  one_le := le_rfl
  workspace := by norm_num
  norm_r := by rw [Real.exp_zero, norm_one]
  norm_W := by rw [Real.exp_zero, norm_ofNat_col]
  size := .inl hk
  request q hq := (fuel le_rfl (hs q hq)).request (by simp) (by simp)
  ni_v := GermDictionary.good.ni.mono (subset_univ _)

variable {q : GermDictionary.Q} {g : AsymptoticSynthesis.Piece} {C : ℝ}

theorem plate_fwd (hg : AsymptoticSynthesis.Success C 0 0 1 2 (motion q) g) (t) :
    Plate (g.f t) := by
  refine ⟨⟨hg.regular_f.comp ((RegularOn.const t).prod .id) (mapsTo_univ _ _), ?_⟩,
    fun x _ => hg.det t x⟩
  intro x hx
  have h := hg.space_f le_rfl t ((mem_ball_zero_iff.mp hx).le.trans_eq Real.exp_zero.symm)
  unfold AsymptoticSynthesis.Rate at h
  rw [mul_zero, neg_zero, Real.exp_zero] at h
  exact h.mono_set fun _ => mem_closedBall_zero_iff.mp

theorem workspace (hq : ‖q‖ < 1)
    (hg : AsymptoticSynthesis.Success C 0 0 1 2 (motion q) g) (t) {x} (hx : x ∈ B) :
    clen (g.f t x) ≤ 2 := by
  have d := (fuel le_rfl hq).good.step_small (s := 0) (t := t) (x := x) trivial trivial trivial
  have h : clen ((motion q).f t x) ≤ 1 := by
    apply le_of_lt
    apply col_lt zero_le_one
    rw [norm_one, norm_clen]
    exact mem_ball_zero_iff.mp (stableB hx (d.trans_lt hq))
  exact (sub_le_iff_le_add.mp (le_of_abs_le (hg.radial t x))).trans
    ((add_le_add le_rfl h).trans_eq (one_add_one_eq_two))

theorem plays (hq : ‖q‖ < 1) (hg : AsymptoticSynthesis.Success C 0 0 1 2 (motion q) g) :
    Plays q g.cmd g.f where
  beat := {
    reg := hg.regular_cmd
    jet t := by
      have h := hg.rate_cmd t
      unfold AsymptoticSynthesis.Rate at h
      rw [mul_zero, neg_zero, Real.exp_zero] at h
      rw [inv_one]
      exact h.mono_set fun _ => mem_closedBall_zero_iff.mp
    supp hn := Classical.byContradiction fun ht => hn (hg.quiet ht) }
  reg := hg.regular_f
  start := hg.start
  stop := hg.endpoint
  plate := plate_fwd hg
  tracks t x hx := by
    rw [hg.wave _ (workspace hq hg _ hx)]
    exact hg.ode t x

theorem hasKit (hs : ε < 1) : Nonempty (Kit ε) := by
  obtain ⟨S, hk, sub, small⟩ := exists_kSet_between_balls (0 : GermDictionary.Q) hs
  have hm : ∀ q, ‖q‖ ≤ ε → q ∈ S := fun _ h => sub (mem_closedBall_zero_iff.mpr h)
  have hf := family hk (fun _ h => mem_ball_zero_iff.mp (small h))
  obtain ⟨g, hg⟩ := AsymptoticSynthesis.synthesize hf
  refine ⟨{
    cmd := fun q => (g q).cmd
    fwd := fun q => (g q).f
    plays := fun h => plays (h.trans_lt hs) (hg.success _ (hm _ h))
    ni_cmd := ?_
    ni_fwd := ?_
    disc_cmd := ?_
    disc_fwd := ?_ }⟩
  · exact hg.ni_cmd.mono (prod_mono sub Subset.rfl)
  · exact hg.ni_f.mono (prod_mono sub Subset.rfl)
  · exact fun {q} dq b => Works.disc_cmd hg hf q (fun z hz => hm _ (b z hz)) (v_disc dq)
  · intro q dq b t x
    have hb : ε < Real.exp (-10 * (AsymptoticSynthesis.cost * 0)) := by simpa using hs
    refine Works.disc hg hf q (fun z hz => hm _ (b z hz)) (v_disc dq) hb ?_ t x
    intro z hz u y
    have hv (s : 𝓡) (h : ‖s‖ < 1) := (GermDictionary.good.v_jetNorm (q s) u y).norm.trans (b s h)
    exact um_sub (hv z hz) (hv 0 (by simp))

end

/-!
## Trajectories in a background field and with interpolation leak

For each playback of an input `q`, we work in its ideal moving
chart. The pulled-back velocity has size ε² and comes just from
the errors. Apply the Picard results.
-/

section

open scoped Matrix Matrix.Norms.Elementwise

def pull (f u : Map) : Map :=
  fun x => (jacobianWithin univ f x).adjugate *ᵥ u (f x)

def error (r : Leak) (b : Tiny.Wind) (c : Pulse) : Tiny.Wind :=
  fun t x => r (c t) x + b t x

def correction (r : Leak) (b : Tiny.Wind) (c : Pulse) (F : Tiny.Wind) : Tiny.Wind :=
  fun t => pull (F t) (error r b c t)

def showActual (r : Leak) (b : Tiny.Wind) (c : Pulse) (F : Tiny.Wind) : Tiny.Wind :=
  fun t => F t ∘ Tiny.step (correction r b c F) 0 t

def Kit.actual {ε} (k : Kit ε) (r : Leak) (b : Tiny.Wind) (q : GermDictionary.Q) : Tiny.Wind :=
  showActual r b (k.cmd q) (k.fwd q)

/-! ### Vector bounds -/

theorem ball_region : DiscRegion 𝓡 B E := region zero_lt_one stableB

theorem regionE : DiscRegion 𝓡 E E :=
  region zero_lt_one fun {_ _} hx h =>
    mem_closedBall_zero_iff.mpr (um_stay (mem_closedBall_zero_iff.mp hx) h.le)

variable {ε A D : ℝ} {u v f : Map}

theorem SmallVec.mono (hu : SmallVec u A) (h : A ≤ D) : SmallVec u D :=
  ⟨hu.reg, fun x hx => (hu.jet x hx).mono h, hu.div⟩

theorem SmallVec.rebind (hu : SmallVec u A) (h : ∀ x ∈ E, ‖u x‖ ≤ D) : SmallVec u D :=
  ⟨hu.reg, fun _ hx =>
    ((DiscMap.of_cjet regionE hu.reg hu.jet).rebind regionE h).cjet regionE hu.reg.ni hx, hu.div⟩

theorem SmallVec.add (hu : SmallVec u A) (hv : SmallVec v D) :
    SmallVec (fun x => u x + v x) (max A D) where
  reg := hu.reg.add hv.reg
  jet x hx := (hu.jet x hx).add (hv.jet x hx)
  div x hx := by
    rw [(hu.jet x hx).reg.cdiv_add (hv.jet x hx).reg, hu.div x hx, hv.div x hx, add_zero]

theorem SmallVec.sub (hu : SmallVec u A) (hv : SmallVec v D) :
    SmallVec (fun x => u x - v x) (max A D) where
  reg := hu.reg.sub hv.reg
  jet x hx := (hu.jet x hx).sub (hv.jet x hx)
  div x hx := by
    rw [(hu.jet x hx).reg.cdiv_sub (hv.jet x hx).reg, hu.div x hx, hv.div x hx, sub_zero]

theorem SmallVec.smul (hu : SmallVec u A) (c : 𝓡) :
    SmallVec (fun x => c • u x) (‖c‖ * A) where
  reg := (RegularOn.const c).smul hu.reg
  jet x hx := (JetBound.const c).smul (hu.jet x hx)
  div x hx := by rw [cdiv_smul_post, hu.div x hx, smul_zero]

/-! ### Pullback -/

theorem Plate.pull_germ (hf : Plate f) (hu : SmallVec u A) :
    GermDictionary.Germ (pull f u) A where
  reg := (hf.reg.jacobianWithin_univ isOpen_ball).adjugate.mulVec
    (hu.reg.comp hf.reg hf.into)
  jetNorm x hx := by
    have j := hf.jetNorm x hx
    have k := (j.cjac zero_lt_one Subset.rfl).adjugate.mulVec
      ((hu.jet _ (hf.into hx)).comp (hf.maps hx))
    exact k.mono (by rw [div_one, one_pow, one_mul])

theorem Plate.pull_div (hf : Plate f) (hu : SmallVec u A) {x} (hx : x ∈ B) :
    cdiv univ (pull f u) x = 0 := by
  unfold pull
  rw [cdiv_pull (hf.jetNorm x hx).reg (hu.jet _ (hf.into hx)).reg,
    hu.div _ (hf.into hx), mul_zero]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

theorem ni_pull {f u : X → Map}
    (hf : ∀ a ∈ S, Plate (f a))
    (hn : NearlyInternalOn (uncurry f) (S ×ˢ B)) (hu : NearlyInternalOn (uncurry u) (S ×ˢ E)) :
    NearlyInternalOn (fun p => pull (f p.1) (u p.1) p.2) (S ×ˢ B) :=
  (ni_jacobianWithin ball_region hn (fun a ha => (hf a ha).reg)
    (fun a ha => (hf a ha).jetNorm)).adjugate.mulVec
    (hu.comp (NearlyInternalOn.id.fst.prod hn) fun _ hp => ⟨hp.1, (hf _ hp.1).into hp.2⟩)

theorem disc_pull {f u : 𝓡 → Map}
    (hf : ∀ z, ‖z‖ < 1 → Plate (f z))
    (hu : ∀ z, ‖z‖ < 1 → SmallVec (u z) A)
    (df : ∀ x ∈ B, Disc (fun z => f z x))
    (du : ∀ x ∈ E, Disc (fun z => u z x))
    (x) (hx : x ∈ B) :
    Disc (fun z => pull (f z) (u z) x) := by
  have dj : Disc (fun z => jacobianWithin univ (f z) x) :=
    Disc.cjac (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (fun y hy => df y hy))
      fun z hz => ((hf z hz).jetNorm x hx).reg
  refine dj.adjugate.mulVec (varying regionE
    (fun z hz => .of_cjet regionE (hu z hz).reg (hu z hz).jet)
    du (df x hx) 0 (fun z hz => (hf z hz).into hx) ?_).disc
  intro z hz
  rw [sub_zero]
  exact mem_closedBall_zero_iff.mp ((hf z hz).into hx)

theorem path {F : Tiny.Wind} {y : 𝓡 → AsymptoticVector3} {t} {w}
    (h : RegularAt (uncurry F) (t, y t))
    (hv : (jacobianWithin univ (F t) (y t)).det = 1)
    (ht : HasDerivAt (fun s => F s (y t)) w t)
    (hy : HasDerivWithinAt y (pull (F t) u (y t)) I t) :
    HasDerivWithinAt (fun s => F s (y s)) (w + u (F t (y t))) I t := by
  let v := pull (F t) u (y t)
  have left : dirDerivWithin univ 1 (fun s => uncurry F (s, y t)) t = w := by
    rw [dirDerivWithin, fderivWithin_univ]
    exact ht.deriv
  have right : dirDerivWithin univ v (fun z => uncurry F (t, z)) (y t) = u (F t (y t)) := by
    change dirDerivWithin univ v (F t) _ = _
    unfold v pull
    rw [← jacobianWithin_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hv,
      one_smul, Matrix.one_mulVec]
  rw [← left, ← right, ← h.dirDerivWithin_pair]
  exact h.onPath hy

/-! ### Perturbed playback -/

structure Attempt (ε : ℝ) (r : Leak) (b : Tiny.Wind)
    (q : GermDictionary.Q) (c : Pulse) (G : Tiny.Wind) : Prop where
  beat : Active 0 1 c 1
  chart : Chart G
  tracks (x) (hx : x ∈ B) : CTraj (velocity r b c) (fun t => G t x) I
  candidate : Candidate ε q (G 1)

variable {r : Leak} {b : Tiny.Wind} {c : Pulse} {q : GermDictionary.Q} {F : Tiny.Wind}

theorem Good.sq_le (hr : Good r ε) : ε^2 ≤ ε :=
  sq_le_self hr.pos.le hr.small.le

theorem Good.sq_lt (hr : Good r ε) : ε^2 < 1 := hr.sq_le.trans_lt hr.small

theorem Good.vec (hr : Good r ε) (hb : Background b ε) (hc : Active 0 1 c 1) {t} (ht : t ∈ I) :
    SmallVec (error r b c t) (ε^2) :=
  ((hr.spec _).add (hb.spec t ht)).mono
    (max_le (mul_le_of_le_one_right (sq_nonneg _) (hc.jet t).norm) le_rfl)

theorem Good.tiny (hr : Good r ε) (hb : Background b ε) (hp : Plays q c F) :
    Tiny.Good I B 1 (ε^2) (correction r b c F) where
  nonneg := sq_nonneg _
  small := hr.sq_lt
  stable := stableB
  interval := ordConnected_Icc
  time ht h := (h ht).elim
  ni := ni_pull (fun t _ => hp.plate t) (hp.reg.ni.mono (subset_univ _))
    ((hr.ni.comp
      ((hp.beat.reg.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      fun _ h => ⟨trivial, h.2⟩).add hb.ni)
  reg t ht := ((hp.plate t).pull_germ (hr.vec hb hp.beat ht)).reg
  jet t ht := ((hp.plate t).pull_germ (hr.vec hb hp.beat ht)).jetNorm

theorem attempt (hr : Good r ε) (hb : Background b ε)
    (hp : Plays q c F) (hq : ‖q‖ ≤ ε) :
    Attempt ε r b q c (showActual r b c F) := by
  let v := correction r b c F
  have hv : Tiny.Good I B 1 (ε^2) v := hr.tiny hb hp
  have plate (t) (ht : t ∈ I) : Plate (showActual r b c F t) :=
    (hp.plate t).comp
      (plate_step hv (fun t ht _ => (hp.plate t).pull_div (hr.vec hb hp.beat ht)) zeroI ht)
      (hv.step_mapsTo zeroI ht)
  have hn : NearlyInternalOn (uncurry (showActual r b c F)) (I ×ˢ B) :=
    hp.reg.ni.after (NearlyInternalOn.id.fst.prod
      (hv.step_ni.comp ((NearlyInternalOn.const 0).prod .id) fun _ h => ⟨zeroI, h⟩))
  refine ⟨hp.beat, ⟨hn, ?_, plate⟩, ?_, plate 1 oneI, ?_⟩
  · intro x hx
    change F 0 (Tiny.step v 0 0 x) = x
    rw [hv.start zeroI hx, hp.start, id_eq]
  · intro x hx
    refine ⟨hn.comp (NearlyInternalOn.id.prod (.const x)) (fun _ h => ⟨h, hx⟩), ?_⟩
    intro t ht
    have hz := hv.step_mapsTo zeroI ht hx
    unfold velocity
    rw [add_assoc]
    exact path (y := fun t => Tiny.step v 0 t x) (u := error r b c t)
      (hp.reg.regAt Filter.univ_mem) ((hp.plate t).det _ hz) (hp.tracks t _ hz)
      ((hv.traj zeroI hx).deriv t ht)
  · intro x hx
    have hideal := (ideal_candidate hq hr.small).close x hx
    rw [← hp.stop] at hideal
    rw [← sub_add_cancel (showActual r b c F 1 x) (F 1 x), add_sub_assoc, add_sub_assoc]
    refine um_add ?_ hideal
    exact ((hp.plate 1).iso (hv.step_mapsTo zeroI oneI hx) hx).trans_le (hv.step_small zeroI oneI hx)

theorem Kit.attempt (k : Kit ε) (hr : Good r ε) (hb : Background b ε)
    (hq : ‖q‖ ≤ ε) : Attempt ε r b q (k.cmd q) (k.actual r b q) :=
  Patch.attempt hr hb (k.plays hq) hq

/-- A family of backgrounds. -/
structure Fields (S : Set X) (b : X → Tiny.Wind) (ε : ℝ) : Prop where
  bg (a) (ha : a ∈ S) : Background (b a) ε
  ni : NearlyInternalOn (fun p : X × 𝓡 × AsymptoticVector3 => b p.1 p.2.1 p.2.2) (S ×ˢ I ×ˢ E)

theorem curry_ni {F : X → Tiny.Wind}
    (h : NearlyInternalOn (fun p : (X × 𝓡) × AsymptoticVector3 => F p.1.1 p.1.2 p.2)
      ((S ×ˢ I) ×ˢ B)) :
    NearlyInternalOn (fun p : X × 𝓡 × AsymptoticVector3 => F p.1 p.2.1 p.2.2) (S ×ˢ I ×ˢ B) :=
  h.comp ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
    fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩

theorem Kit.ni_actual (k : Kit ε) (hr : Good r ε)
    {b : X → Tiny.Wind} (hb : Fields S b ε) {q : X → GermDictionary.Q}
    (hq : NearlyInternalOn q S) (bound : ∀ a ∈ S, ‖q a‖ ≤ ε) :
    NearlyInternalOn (fun p : X × 𝓡 × AsymptoticVector3 => k.actual r (b p.1) (q p.1) p.2.1 p.2.2)
      (S ×ˢ I ×ˢ B) := by
  let f (p : X × 𝓡) := k.fwd (q p.1) p.2
  let err (p : X × 𝓡) := error r (b p.1) (k.cmd (q p.1)) p.2
  have qm a ha := mem_closedBall_zero_iff.mpr (bound a ha)
  have nf : NearlyInternalOn (uncurry f) ((S ×ˢ I) ×ˢ B) :=
    k.ni_fwd.comp
      ((hq.comp NearlyInternalOn.id.fst.fst (fun _ h => h.1.1)).prod
        (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      fun _ h => ⟨qm _ h.1.1, trivial⟩
  have ne : NearlyInternalOn (uncurry err) ((S ×ˢ I) ×ˢ E) :=
    (hr.ni.comp ((k.ni_cmd.comp
      ((hq.comp NearlyInternalOn.id.fst.fst (fun _ h => h.1.1)).prod NearlyInternalOn.id.fst.snd)
      (fun _ h => ⟨qm _ h.1.1, trivial⟩)).prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨trivial, h.2⟩)).add
      (hb.ni.comp (NearlyInternalOn.id.fst.fst.prod
        (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
        fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  have np := ni_pull (fun p hp => (k.plays (bound p.1 hp.1)).plate p.2) nf ne
  have tiny := fun a ha => hr.tiny (hb.bg a ha) (k.plays (bound a ha))
  have ns := Tiny.Good.step_ni_param tiny (curry_ni
    (F := fun a => correction r (b a) (k.cmd (q a)) (k.fwd (q a))) np)
  exact nf.comp ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod
    (ns.comp (NearlyInternalOn.id.fst.prod
      ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd)) fun _ h => ⟨h.1, zeroI, h.2⟩))
    fun p h => ⟨⟨h.1, h.2.1⟩, (tiny p.1 h.1).step_mapsTo zeroI h.2.1 h.2.2⟩

theorem Good.disc (hr : Good r ε) {w : 𝓡 → Low} (hw : Disc w) (x) (hx : x ∈ E) :
    Disc (fun z => r (w z) x) :=
  hw.map (((LinearMap.proj x).comp r).mkContinuous (ε^2) (fun w => ((hr.spec w).jet x hx).norm))

theorem Kit.disc_actual (k : Kit ε) (hr : Good r ε)
    {b : 𝓡 → Tiny.Wind} (hb : ∀ z, ‖z‖ < 1 → Background (b z) ε)
    (db : ∀ t ∈ I, ∀ x ∈ E, Disc (fun z => b z t x))
    {q : 𝓡 → GermDictionary.Q} (dq : Disc q) (bound : ∀ z, ‖z‖ < 1 → ‖q z‖ ≤ ε)
    (t) (ht : t ∈ I) (x) (hx : x ∈ B) :
    Disc (fun z => k.actual r (b z) (q z) t x) := by
  let v z := correction r (b z) (k.cmd (q z)) (k.fwd (q z))
  have hp := fun z hz => k.plays (bound z hz)
  have df := k.disc_fwd dq bound
  have dc := k.disc_cmd dq bound
  have tiny := fun z hz => hr.tiny (hb z hz) (hp z hz)
  have dv (t) (ht : t ∈ I) : ∀ x ∈ B, Disc (fun z => v z t x) :=
    disc_pull (fun z hz => (hp z hz).plate t)
      (fun z hz => hr.vec (hb z hz) (hp z hz).beat ht)
      (fun x _ => df t x)
      (fun x hx => (hr.disc (dc t) x hx).add (db t ht x hx))
  have ds := Tiny.disc_step tiny dv zeroI ht hx
  have stay := fun z hz => (tiny z hz).step_mapsTo zeroI ht hx
  refine (varying ball_region
    (f := fun z => k.fwd (q z) t) (A := 1) ?_ (fun y _ => df t y) ds 0 stay ?_).disc
  · intro z hz
    have h := ((hp z hz).plate t).toGerm
    exact .of_cjet ball_region h.reg h.jetNorm
  · intro z hz
    rw [sub_zero]
    exact (mem_ball_zero_iff.mp (stay z hz)).le

end

/-!
## Batch patching and germ steering

Here we apply the endpoint solver to the performances with leak and
background. Crucially it works on a whole family of performances
over a hyperfinite index. The family size isn't limited in terms of the
smallness parameter. In this file we also use a single piece to give
the germ steering result.
-/

section

variable {ι : ℕ → Type}

structure Success (r : Leak) (b : Ultra ι → Tiny.Wind) (f : Ultra ι → Map)
    (c : Ultra ι → Pulse) (G : Ultra ι → Tiny.Wind) : Prop where
  beat (j) : Active 0 1 (c j) 1
  hit (j) : Volume (f j) → Realizes r (b j) (f j) (c j) (G j)
  ni_pulse : NearlyInternal (uncurry c)
  ni_chart : NearlyInternalOn
    (fun p : Ultra ι × 𝓡 × AsymptoticVector3 => G p.1 p.2.1 p.2.2) (univ ×ˢ I ×ˢ B)

variable (ι) in
structure Patcher (r : Leak) (ε : ℝ) where
  pulse : (Ultra ι → Tiny.Wind) → (Ultra ι → Map) → Ultra ι → Pulse
  chart : (Ultra ι → Tiny.Wind) → (Ultra ι → Map) → Ultra ι → Tiny.Wind
  success {b f} : Fields univ b ε → Aim ε f → Success r b f (pulse b f) (chart b f)
  disc {b : 𝓡 → Ultra ι → Tiny.Wind} {f : 𝓡 → Ultra ι → Map} :
    (∀ z, ‖z‖ < 1 → Fields univ (b z) ε) →
    (∀ z, ‖z‖ < 1 → Aim ε (f z)) →
    (∀ j, ∀ t ∈ I, ∀ x ∈ E, Disc (fun z => b z j t x)) →
    (∀ j, ∀ x ∈ B, Disc (fun z => f z j x)) →
    ∀ j t, Disc (fun z => pulse (b z) (f z) j t)

variable {r : Leak} {ε : ℝ} {b b' : Ultra ι → Tiny.Wind} {f f' : Ultra ι → Map}

theorem Kit.trial (k : Kit ε) (hr : Good r ε) (hb : Fields univ b ε) :
    Trial ε (fun j q => k.actual r (b j) q 1) where
  ok j _ hq := (k.attempt hr (hb.bg j trivial) hq).candidate
  ni hq bound :=
    (k.ni_actual hr hb hq (fun j _ => bound j)).comp
      (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const 1).prod NearlyInternalOn.id.snd))
      fun _ h => ⟨h.1, oneI, h.2⟩

theorem patcher [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (hr : Good r ε) : Nonempty (Patcher ι r ε) := by
  obtain ⟨k⟩ := hasKit hr.small
  obtain ⟨s⟩ := solver (ι := ι) hr.pos hr.small
  let g (b : Ultra ι → Tiny.Wind) := fun j q => k.actual r (b j) q 1
  let q b f := s.coeff f (g b)
  have rig (b : 𝓡 → Ultra ι → Tiny.Wind) (hb : ∀ z, ‖z‖ < 1 → Fields univ (b z) ε)
      (db : ∀ l, ∀ t ∈ I, ∀ x ∈ E, Disc (fun z => b z l t x))
      (l) (x) (hx : x ∈ B) :
      RigOn (fun p : 𝓡 × GermDictionary.Q => g (b p.1) l p.2 x) ({z | ‖z‖ < 1} ×ˢ {q | ‖q‖ ≤ ε}) :=
    fun _ dp mp => k.disc_actual hr (fun z hz => (hb _ (mp z hz).1).bg l trivial)
      (fun t ht y hy => (db l t ht y hy).compose_open dp.fst (fun z hz => (mp z hz).1))
      dp.snd (fun z hz => (mp z hz).2) 1 oneI x hx
  have hit b f (hb : Fields univ b ε) (hf : Aim ε f) :
      Hits ε f (g b) (q b f) :=
    (s.works (fun _ _ => hf) (fun _ _ => k.trial hr hb)
      (fun _ _ _ => .const _) (rig (fun _ => b) (fun _ _ => hb) (fun _ _ _ _ _ => .const _))).1
      0 (by simp)
  have bound := fun b f hb hf j => ((hit b f hb hf).bound j).trans hr.sq_le
  refine ⟨⟨fun b f j => k.cmd (q b f j), fun b f j => k.actual r (b j) (q b f j), ?_, ?_⟩⟩
  · intro b f hb hf
    have ok := hit b f hb hf
    have size := bound b f hb hf
    have h j := k.attempt hr (hb.bg j trivial) (size j)
    exact {
      beat := fun j => (h j).beat
      hit := fun j hv =>
        ⟨(h j).beat, (h j).chart, (h j).tracks, ok.matches_vol j hv⟩
      ni_pulse := k.ni_cmd.comp
        ((ok.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
        fun p _ => ⟨mem_closedBall_zero_iff.mpr (size p.1), trivial⟩
      ni_chart := k.ni_actual hr hb ok.ni (fun j _ => size j) }
  · intro b f hb hf db df j t
    have dq : Disc (fun z => q (b z) (f z) j) :=
      (s.works hf (fun z hz => k.trial hr (hb z hz)) df (rig b hb db)).2 j
    exact k.disc_cmd dq (fun z hz => bound _ _ (hb z hz) (hf z hz) j) t

/-! ### Lipschitz dependence

Extend two inputs into a disc by linear interpolation. Targets need
not stay volume-preserving. The resulting pulses still have amplitude
bounds.
-/

variable {A : ℝ}

theorem Fields.mix (hb : Fields univ b ε) (hb' : Fields univ b' ε)
    (hd : ∀ j, ∀ t ∈ I, ∀ x ∈ E, ‖b j t x - b' j t x‖ ≤ A)
    (c : 𝓡) (hc : ‖c‖ * A ≤ ε^2) :
    Fields univ (fun j t x => b' j t x + c • (b j t x - b' j t x)) ε where
  bg j hj := by
    have u := hb.bg j hj
    have v := hb'.bg j hj
    exact {
      spec := fun t ht =>
        ((v.spec t ht).add
          ((((u.spec t ht).sub (v.spec t ht)).rebind (hd j t ht)).smul c)).mono
            (max_le le_rfl hc)
      ni := v.ni.add ((NearlyInternalOn.const c).smul (u.ni.sub v.ni)) }
  ni := hb'.ni.add ((NearlyInternalOn.const c).smul (hb.ni.sub hb'.ni))

theorem smul_germ {g : Map} (hg : GermDictionary.Germ g A) (c : 𝓡) :
    GermDictionary.Germ (fun x => c • g x) (‖c‖ * A) :=
  ⟨(RegularOn.const c).smul hg.reg, fun x hx => (JetBound.const c).smul (hg.jetNorm x hx)⟩

theorem mix_aim (hf : Aim ε f) (hf' : Aim ε f')
    (hd : ∀ j, ∀ x ∈ B, ‖f j x - f' j x‖ ≤ A)
    (c : 𝓡) (hc : ‖c‖ * A ≤ ε^2) :
    Aim ε (fun j x => f' j x + c • (f j x - f' j x)) where
  disp j := by
    have h := Germ.sub (hf.disp j) (hf'.disp j)
    simp only [sub_sub_sub_cancel_right] at h
    have k := Germ.add (hf'.disp j) (smul_germ (Germ.rebind h (hd j)) c)
    simp_rw [sub_add_eq_add_sub] at k
    exact Germ.mono k (max_le le_rfl hc)
  ni := hf'.ni.add ((NearlyInternalOn.const c).smul (hf.ni.sub hf'.ni))

theorem Patcher.amp (P : Patcher ι r ε) (hb : Fields univ b ε) (hf : Aim ε f)
    (j) (t) : ‖P.pulse b f j t‖ ≤ 1 :=
  (((P.success hb hf).beat j).jet t).norm

theorem Patcher.lip (P : Patcher ι r ε) (hp : 0 < ε)
    (hb : Fields univ b ε) (hf : Aim ε f)
    (hb' : Fields univ b' ε) (hf' : Aim ε f')
    (db : ∀ j, ∀ t ∈ I, ∀ x ∈ E, ‖b j t x - b' j t x‖ ≤ A)
    (df : ∀ j, ∀ x ∈ B, ‖f j x - f' j x‖ ≤ A)
    (j) (t) :
    ‖P.pulse b f j t - P.pulse b' f' j t‖ ≤ A / ε^2 := by
  have hA := (norm_nonneg _).trans (df j 0 GermDictionary.zero_mem_B)
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
  have dp := (div_nonneg hA (sq_nonneg _)).trans_lt hδ
  rw [← mul_one δ]
  refine BDisc.line_bound (K := 𝓡) (x := (b, f)) (y := (b', f')) (fun p => P.pulse p.1 p.2 j t)
    dp (P.amp hb hf j t) (P.amp hb' hf' j t) fun α hα _ => ?_
  simp only [smul_smul]
  let c (z : 𝓡) := z * α⁻¹
  have hc (z) (hz : ‖z‖ < 1) : ‖c z‖ * A ≤ ε^2 := by
    unfold c
    rw [norm_mul, norm_inv, hα, mul_comm ‖z‖, mul_assoc, inv_mul_le_iff₀ dp]
    exact (mul_le_of_le_one_left hA hz.le).trans
      ((div_lt_iff₀ (pow_pos hp 2)).mp hδ).le
  have dc : Disc c := Disc.id.mul (.const _)
  have hB := fun z hz => hb.mix hb' db (c z) (hc z hz)
  have hF := fun z hz => mix_aim hf hf' df (c z) (hc z hz)
  exact (P.disc hB hF
      (fun _ _ _ _ _ => (Disc.const _).add (dc.smul (.const _)))
      (fun _ _ _ => (Disc.const _).add (dc.smul (.const _))) j t).bdisc
      fun z hz => P.amp (hB z hz) (hF z hz) j t

end

/-! ### Single germ steering -/

section

variable {r : Leak} {ε : ℝ}

theorem Background.family {b} (hb : Background b ε) (ι) :
    Fields univ (fun _ : Ultra ι => b) ε where
  bg _ _ := hb
  ni := hb.ni.comp NearlyInternalOn.id.snd fun _ h => h.2

theorem Target.aim {f} (hf : Target f ε) (ι) :
    Aim ε (fun _ : Ultra ι => f) :=
  aim_const ⟨hf.reg.sub .id, hf.small⟩

public theorem steer (hr : Good r ε) : Nonempty (Steering r ε) := by
  let ι := fun _ : ℕ => Unit
  let j : Ultra ι := Ultra.mk (fun _ => ())
  obtain ⟨P⟩ := patcher (ι := ι) hr
  exact ⟨{
    control := fun b f => P.pulse (fun _ => b) (fun _ => f) j
    solves := fun hb hf => ⟨_, (P.success (hb.family _) (hf.aim _)).hit j hf.volume⟩
    lip := fun hb hf hb' hf' db df =>
      P.lip hr.pos (hb.family _) (hf.aim _) (hb'.family _) (hf'.aim _)
        (fun _ => db) (fun _ => df) j
    disc := fun _ _ h db df =>
      P.disc (fun z hz => (h z hz).1.family _) (fun z hz => (h z hz).2.aim _)
        (fun _ => db) (fun _ => df) j }⟩

end

/-!
## Macro patching

Given a low-degree command, take sufficiently short time steps for it.
On each step use micro patching, targeting the unit-ball germ of the motion
from that command. The resulting motion agrees perfectly at **every** mesh
time (for labels in the regime of interest). See `Stitch` for how to
assemble such a performance and transform trajectories. We give a
postmap, a time-dependent chart intertwining trajectories.
-/

/-- Nominal velocity issuing from the low-degree command. -/
def wind (p : Pulse) : Tiny.Wind :=
  fun t => VJet.ceval (p t)

variable {p p' : Pulse} {ε M A : ℝ} {r : Leak} {b b' : Tiny.Wind}

section
variable [HarmCol]

theorem Input.wind_ni (hp : Input p M) :
    NearlyInternalOn (uncurry (wind p)) (I ×ˢ B) :=
  NearlyInternal.NearlyInternalOn.ceval
    (hp.ni.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd

theorem wind_vec (p : Pulse) (t) : SmallVec (wind p t) ‖p t‖ := by
  rw [wind]
  refine ⟨NearlyInternal.RegOn.ceval (RegularOn.const _) .id, ?_, fun _ _ => VJet.cdiv_ceval _ _⟩
  intro _ hx
  exact (VJet.cjet_ceval_unit (p t) (mem_closedBall_zero_iff.mp hx)).mono_set
    fun _ => mem_closedBall_zero_iff.mp

end

namespace Mesh

/-! ### Steps -/

structure Fine (g : Mesh) (M ε : ℝ) : Prop where
  eps : 0 < ε
  small : ε^2 < 1
  bound : ‖g.d‖ ≤ 1
  mul : ‖g.d‖ * M = ε^2

def goal (g : Mesh) (p : Pulse) (i : Hyper ℕ) : Map :=
  Tiny.step (g.piece (wind p) i) 0 1

variable {g : Mesh} {i : Hyper ℕ}

theorem has_fine (hr : Good r ε) (hM : 1 ≤ M) : ∃ g : Mesh, Fine g M ε := by
  have hp := lt_of_lt_of_le zero_lt_one hM
  have hd : ε^2 / M ≤ 1 := (div_le_one hp).mpr (hr.sq_lt.le.trans hM)
  obtain ⟨g, hg⟩ := exists_mesh (div_pos (pow_pos hr.pos _) hp) hd
  exact ⟨g, hr.pos, hr.sq_lt, hg.trans_le hd, by rw [hg, div_mul_cancel₀ _ hp.ne']⟩

theorem norm_pos_d (g : Mesh) : 0 < ‖g.d‖ := norm_pos_iff.mpr g.d_pos.ne'

theorem Fine.rate (hg : Fine g M ε) : 1 / ‖g.d‖ = M / ε^2 :=
  (div_eq_div_iff g.norm_pos_d.ne' (pow_pos hg.eps 2).ne').mpr
    (by rw [one_mul, mul_comm, hg.mul])

theorem Fine.bg (hg : Fine g M ε) (hb : Background b ε) (hi : i < g.n) :
    Background (g.piece b i) ε where
  spec _ ht := ((hb.spec _ (g.stamp_mem_I hi ht)).smul g.d).mono
    (mul_le_of_le_one_left (sq_nonneg _) hg.bound)
  ni := (g.piece_ni hb.ni).comp ((NearlyInternalOn.const i).prod .id) fun _ h => ⟨hi, h⟩

section

variable [HarmCol]

theorem Fine.vec (hg : Fine g M ε) (hp : Input p M) (hi : i < g.n)
    (t) (ht : t ∈ I) :
    SmallVec (g.piece (wind p) i t) (ε^2) :=
  ((wind_vec p _).smul g.d).mono
    ((mul_le_mul_of_nonneg_left (hp.amp _ (g.stamp_mem_I hi ht)) (norm_nonneg _)).trans_eq hg.mul)

theorem Fine.tiny (hg : Fine g M ε) (hp : Input p M) (hi : i < g.n) :
    Tiny.Good I B 1 (ε^2) (g.piece (wind p) i) where
  nonneg := sq_nonneg _
  small := hg.small
  stable := stableB
  interval := ordConnected_Icc
  time ht h := (h ht).elim
  ni := (g.piece_ni hp.wind_ni).comp ((NearlyInternalOn.const i).prod .id) fun _ h => ⟨hi, h⟩
  reg t ht := (hg.vec hp hi t ht).reg.mono ball_subset_closedBall
  jet t ht _ hx := (hg.vec hp hi t ht).jet _ (ball_subset_closedBall hx)

theorem Fine.plate (hg : Fine g M ε) (hp : Input p M) (hi : i < g.n)
    {s t} (hs : s ∈ I) (ht : t ∈ I) :
    Plate (Tiny.step (g.piece (wind p) i) s t) :=
  plate_step (hg.tiny hp hi)
    (fun u hu _ hx => (hg.vec hp hi u hu).div _ (ball_subset_closedBall hx)) hs ht

theorem Fine.target (hg : Fine g M ε) (hp : Input p M) (hi : i < g.n) :
    Target (g.goal p i) ε where
  reg := (hg.tiny hp hi).step_reg zeroI oneI
  small _ := (hg.tiny hp hi).step_jet zeroI oneI
  volume := (hg.plate hp hi zeroI oneI).det

theorem Fine.goal_ni (hg : Fine g M ε) (hp : Input p M) :
    NearlyInternalOn (uncurry (g.goal p)) (Iio g.n ×ˢ B) :=
  (Tiny.Good.step_ni_param (fun _ => hg.tiny hp) (g.piece_ni hp.wind_ni)).comp
    (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const 0).prod
      ((NearlyInternalOn.const 1).prod NearlyInternalOn.id.snd)))
    fun _ h => ⟨h.1, zeroI, oneI, h.2⟩

theorem Fine.goal_lip (hg : Fine g M ε) (hp : Input p M) (hp' : Input p' M)
    (hd : ∀ t ∈ I, ‖p t - p' t‖ ≤ A) (hi : i < g.n) (x) (hx : x ∈ B) :
    ‖g.goal p i x - g.goal p' i x‖ ≤ ‖g.d‖ * A := by
  refine (hg.tiny hp hi).lip_step (hg.tiny hp' hi) ?_ zeroI oneI hx
  intro t ht y hy
  unfold piece
  rw [← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold wind
  rw [← VJet.ceval_sub]
  exact (VJet.cjet_ceval_unit _ (mem_ball_zero_iff.mp hy).le).norm.trans
    (hd _ (g.stamp_mem_I hi ht))

theorem Fine.goal_disc (hg : Fine g M ε)
    {p : 𝓡 → Pulse} (hp : ∀ z, ‖z‖ < 1 → Input (p z) M)
    (dp : ∀ t ∈ I, Disc (fun z => p z t)) (hi : i < g.n) (x) (hx : x ∈ B) :
    Disc (fun z => g.goal (p z) i x) := by
  refine Tiny.disc_step (fun z hz => hg.tiny (hp z hz) hi) ?_ zeroI oneI hx
  exact fun _ ht y _ =>
    (Disc.const g.d).smul ((dp _ (g.stamp_mem_I hi ht)).map (VJet.cevalL y))

end

/-! ### Putting successful pieces together -/

structure Mosaic (g : Mesh) (r : Leak) (b : Tiny.Wind) (p : Pulse)
    (c : Hyper ℕ → Pulse) (G : Hyper ℕ → Tiny.Wind) : Prop where
  hit (i : Hyper ℕ) (hi : i < g.n) : Realizes r (g.piece b i) (g.goal p i) (c i) (G i)
  ni_pulse : NearlyInternalOn (uncurry c) (Iio g.n ×ˢ univ)
  ni_chart : NearlyInternalOn
    (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => G p.1 p.2.1 p.2.2) (Iio g.n ×ˢ I ×ˢ B)

namespace Mosaic

variable {c : Hyper ℕ → Pulse} {G : Hyper ℕ → Tiny.Wind}

theorem tape (h : g.Mosaic r b p c G) : g.Tape c 1 :=
  ⟨le_rfl, fun hi => (h.hit _ hi).pulse, h.ni_pulse⟩

variable [HarmCol]

theorem velocity_eq (h : g.Mosaic r b p c G) (hi : i < g.n)
    {t} (ht : t ∈ I) (x) :
    g.piece (velocity r b (g.stitch c)) i t x =
      velocity r (g.piece b i) (c i) t x := by
  rw [piece, velocity, h.tape.stitch_stamp hi ht, VJet.ceval_smul, map_smul,
    Pi.smul_apply, ← smul_add, smul_add g.d, smul_inv_smul₀ g.d_pos.ne']
  rfl

theorem play (h : g.Mosaic r b p c G) (hg : Fine g M ε) (hp : Input p M) :
    g.Playback (wind p) (velocity r b (g.stitch c)) B 1 (ε^2) G where
  good := hg.tiny hp
  ni_v := hp.wind_ni
  ni_G := h.ni_chart
  start hi := (h.hit _ hi).chart.start
  finish hi := (h.hit _ hi).end_eq
  traj {i} hi x hx := by
    have e := (h.hit i hi).tracks x hx
    refine ⟨e.ni, ?_⟩
    intro t ht
    rw [h.velocity_eq hi ht]
    exact e.deriv _ ht

theorem replaces (h : g.Mosaic r b p c G) (hg : Fine g M ε) (hp : Input p M) :
    Replaces r b p (M / ε^2) (g.stitch c) (g.post (wind p) G) := by
  have s := h.play hg hp
  refine ⟨hg.rate ▸ h.tape.stitch_active, ⟨s.post_ni, s.post_zero, ?_⟩,
    ?_, s.post_one⟩
  · intro t ht
    exact g.post_at ht fun i hi u hu =>
      ((h.hit i hi).chart.plate u hu).comp (hg.plate hp hi hu zeroI)
        ((s.good hi).step_mapsTo hu zeroI)
  · exact s.post_tracks

end Mosaic

/-! ### Indexing

A hyperfinite family covering the mesh; we also keep an NI right
inverse of the projection onto mesh rows.
-/

structure Tags (g : Mesh) (ι : ℕ → Type) where
  row : Ultra ι → Hyper ℕ
  tag : Hyper ℕ → Ultra ι
  lt (j) : row j < g.n
  ni : NearlyInternal row
  ni_tag : NearlyInternal tag
  row_tag {k} : k < g.n → row (tag k) = k

abbrev Labels (g : Mesh) (n : ℕ) := Fin (g.n.seq n + 1)

def tags (g : Mesh) : Tags g g.Labels where
  row := Ultra.map (κ := fun _ => ℕ) (fun n x => x.val % g.n.seq n)
  tag := Ultra.map (ι := fun _ => ℕ) (fun _ x => Fin.ofNat _ x)
  lt j := by
    induction j using Ultra.inductionOn with
    | _ x =>
      have p : Ev n, 0 < g.n.seq n := Hyper.mk_lt_iff.mp g.pos
      exact Hyper.mk_lt_iff.mpr (p.mono fun _ h => Nat.mod_lt _ h)
  ni := Ultra.ni_map _
  ni_tag := Ultra.ni_map _
  row_tag {k} := by
    induction k using Quotient.inductionOn with
    | _ x =>
      intro h
      have h' := Hyper.mk_lt_iff.mp h
      refine Hyper.mk_eq.mpr (h'.mono fun n hn => ?_)
      change x n % (g.n.seq n + 1) % g.n.seq n = x n
      rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hn), Nat.mod_eq_of_lt hn]

/-! ### Solver -/

namespace Tags

variable {ι : ℕ → Type}

def field (R : Tags g ι) (b : Tiny.Wind) (j : Ultra ι) :=
  g.piece b (R.row j)

def obj (R : Tags g ι) (p : Pulse) (j : Ultra ι) :=
  g.goal p (R.row j)

def pulse (R : Tags g ι) (P : Patcher ι r ε) (b : Tiny.Wind) (p : Pulse)
    (i : Hyper ℕ) :=
  P.pulse (R.field b) (R.obj p) (R.tag i)

variable (R : Tags g ι)

theorem fields (hg : Fine g M ε) (hb : Background b ε) :
    Fields univ (R.field b) ε where
  bg j _ := hg.bg hb (R.lt j)
  ni := (g.piece_ni hb.ni).comp
    ((R.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    fun p h => ⟨R.lt p.1, h.2⟩

variable [HarmCol]

theorem aim (hg : Fine g M ε) (hp : Input p M) :
    Aim ε (R.obj p) where
  disp j := by
    have h := hg.target hp (R.lt j)
    exact ⟨h.reg.sub .id, h.small⟩
  ni := (hg.goal_ni hp).comp
    ((R.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    fun p h => ⟨R.lt p.1, h.2⟩

variable (P : Patcher ι r ε)

theorem mosaic (hg : Fine g M ε) (hb : Background b ε) (hp : Input p M) :
    g.Mosaic r b p (R.pulse P b p)
      (fun i => P.chart (R.field b) (R.obj p) (R.tag i)) := by
  have s := P.success (R.fields hg hb) (R.aim hg hp)
  refine {
    ni_pulse := s.ni_pulse.after
      ((R.ni_tag.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    ni_chart := s.ni_chart.comp
      ((R.ni_tag.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      fun _ h => ⟨trivial, h.2⟩
    hit := ?_ }
  intro i hi
  have e₁ : R.field b (R.tag i) = g.piece b i := by rw [field, R.row_tag hi]
  have e₂ : R.obj p (R.tag i) = g.goal p i := by rw [obj, R.row_tag hi]
  rw [← e₁, ← e₂]
  exact s.hit (R.tag i) (hg.target hp (R.lt _)).volume

theorem upgrader (hg : Fine g M ε) (R : Tags g ι) (P : Patcher ι r ε) :
    Nonempty (Upgrader r ε M) := by
  refine ⟨⟨fun b p => g.stitch (R.pulse P b p), fun hb hp =>
    ⟨_, (R.mosaic P hg hb hp).replaces hg hp⟩, ?_, ?_⟩⟩
  · intro b p b' p' A hb hp hb' hp' db dp t
    have eq : ‖g.d‖ * A / ε^2 / ‖g.d‖ = A / ε^2 := by
      rw [div_right_comm, mul_div_cancel_left₀ _ g.norm_pos_d.ne']
    rw [← eq]
    refine g.stitch_lip (fun i _ => P.lip hg.eps
      (R.fields hg hb) (R.aim hg hp) (R.fields hg hb') (R.aim hg hp') ?_
      (fun j => hg.goal_lip hp hp' dp (R.lt j)) (R.tag i)) t
    intro j u hu x hx
    unfold field piece
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (db _ (g.stamp_mem_I (R.lt j) hu) x hx) (norm_nonneg _)
  · intro b p h db dp
    exact g.stitch_disc fun i _ =>
      P.disc (fun z hz => R.fields hg (h z hz).1) (fun z hz => R.aim hg (h z hz).2)
        (fun j _ ht x hx => (Disc.const g.d).smul
          (db _ (g.stamp_mem_I (R.lt j) ht) x hx))
        (fun j => hg.goal_disc (fun z hz => (h z hz).2) dp (R.lt j))
        (R.tag i)

end Tags
end Mesh

public theorem upgrade [HarmCol]
    {err d} (hr : Good err d) {M : ℝ} (hM : 1 ≤ M) :
    Nonempty (Upgrader err d M) := by
  obtain ⟨g, hg⟩ := Mesh.has_fine hr hM
  obtain ⟨P⟩ := patcher (ι := g.Labels) hr
  exact Mesh.Tags.upgrader hg g.tags P

end HarmonicTransfer.Asymptotic.CW.Patch

end

end OAI.MathematicalPhysics.NavierStokes
