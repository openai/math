module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Grimoire
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Album
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Studio
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.RadiantBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement
import OAI.Analysis.Calculus.JetBounds.Holder

/-!
# Joining chamber machines (Paper IV §GM)

* `Concert`: pin the chamber commands. Assemble total scores.
* `Chops`: compose calls in playback. In particular we use literal
  encoded contents for internal handoffs.
* `Flash`: for Minus, provide the chamber witnesses up to a full
  two-part shadow. For Main through writing we use Chops too;
  see `Pepper`.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set Packet LocalizedVorticity.SDK
open scoped FastVector FastNormed LocalizedVorticity.Finance

/-! ## Pinning the commands

Each raw solver pays for a score and sets its commands in a seat.
This is unconditional in the firmware path (but after fixing the
layout). We can assemble total scores and pay them, both unbroken
and split at assignment.

The total scores are what we use to extract pulses, and what we
report logbooks about. For physical matching in the minus chamber we
will use two separate uncut PDE calls; then the second score's seat
is more tightly localized. Calls may even use different forcing
environments, agreeing on the right-open intervals.
-/

namespace Concert

open CapsuleExposure MemoryGeometry Analysis.AsymptoticField WakeConstruction
open LocalizedVorticity.Book
open ResponseSwitch (Phase)

/-! ### Concatenating movements -/

/-- Three consecutive movements until departure or writing. -/
structure Trio where
  entry : LocalizedVorticity.MotionSchedule
  forge : LocalizedVorticity.MotionSchedule
  exit : LocalizedVorticity.MotionSchedule

abbrev Trio.introScore (s : Trio) := s.entry.seq s.forge

abbrev Trio.whole (s : Trio) := s.introScore.seq s.exit

open Movement

/-- Payments in the full chamber seat. -/
abbrev Covered (c : LocalizedVorticity.Caps) := Paid c c.pay.seat

structure Staged (c : LocalizedVorticity.Caps) (p : Phase) (s : Trio) : Prop where
  entry : Covered c (start p .entry) (start p .forge) s.entry
  forge : Covered c (start p .forge) (start p .exit) s.forge
  exit : Covered c (start p .exit) (finish p .exit) s.exit

variable {c : LocalizedVorticity.Caps} {s : Trio} {p : Phase}

lemma Staged.introScore (h : Staged c p s) :
    Covered c (start p .entry) (start p .exit) s.introScore :=
  h.entry.seq h.forge

lemma Staged.whole (h : Staged c p s) :
    Covered c (start p .entry) (finish p .exit) s.whole :=
  h.introScore.seq h.exit

/-! ### Pinning -/

variable {d : Dim} {T : Studio d} {b : Cabinet d} {w : PacketWriting.Solver d}

abbrev neg (b : Cabinet d) : Trio :=
  ⟨b.door.score, (b.forge .late).score, b.cape.score⟩

abbrev pos (b : Cabinet d) (w : PacketWriting.Solver d) : Trio :=
  ⟨b.arch.score, (b.forge .early).score, w.score⟩

lemma stages_neg (hi : T.Inside) (hb : Licensed T b) :
    Staged (T.caps .late) .late (neg b) where
  entry := hb.door.paidA.seq (hb.door.paidB.seat (hi.seat _))
  forge := (hb.forge .late).paid.seat (hi.seat _)
  exit := hb.cape.paid.seat (hi.seat _)

lemma stages_pos (hb : Licensed T b) (hw : Mounted T w) :
    Staged (T.caps .early) .early (pos b w) where
  entry := hb.arch.paid
  forge := (hb.forge .early).paid
  exit := hw.solves.paid

abbrev house [Width] [Grimoire] [Album] : Phase → RepresentativeSequence Trio
  | .late => fun i => neg (Grimoire.desk i)
  | .early => fun i => pos (Grimoire.desk i) (Album.writer i)

class Pinned [Width] [Grimoire] [Album] [Overture] : Prop where
  motionSchedule_eq (p i) : score p i = (house p i).whole

theorem pin : WStep (Grimoire Album) (Overture : Pinned) := by
  filter_upwards
  intros
  let o : Overture :=
    ⟨fun i => (house .late i).whole, fun i => (house .early i).whole⟩
  exact ⟨o, ⟨fun p _ => by cases p <;> rfl⟩⟩

section
wvariable Grimoire.Sound Album.Paid Warded

theorem staged (p : Phase) :
    Ev i, Staged (Rental.caps p i) p (house p i) := by
  filter_upwards [Grimoire.Sound.sound, Album.Paid.mounts, Warded.inside] with i hb hw hi
  cases p
  · exact stages_neg hi hb
  · exact stages_pos hb hw

end

theorem platform :
    WStep (Grimoire.Sound Album.Paid Warded Pinned) (: Overture.Ready) := by
  filter_upwards
  intros
  have aux (p : Phase) :
      Ev i, Covered (Rental.caps p i) (start p .entry) (finish p .exit) (score p i) := by
    filter_upwards [staged p] with i h
    rw [Pinned.motionSchedule_eq]
    exact h.whole
  exact ⟨aux .late, aux .early⟩

end Concert

/-! ## Playing through seams

Entry (or its second half), ignition and finale. Solver witnesses
compose **in common weather**, even if calls used clipped weather;
the match need only hold on right-open intervals.

* For emissions we need little jumps at joins and no cuts at either
  outer endpoint. Proxy is right-sided too: in particular it takes
  *one*, not both, emission values at jumps.
* On the payload side, concatenate shadows passing literal encoded
  contents, not attempting to recover after each call. This is
  important since many small errors paid at the cut level might
  contaminate through-computation (compare SDK replay pricing).
-/

namespace Feedback

variable {c : LocalizedVorticity.Caps} {e : LocalizedVorticity.Env}
  {S T : LocalizedVorticity.MotionSchedule} {J K R : ℝ → LocalizedVorticity.VF}

lemma emit_congr (he : EqOn J K S.J) :
    emit c S J = emit c S K :=
  indicator_congr (fun _ ht => congrArg c.project (he ht))

lemma Kit.cat (h : Kit c)
    (hj : LocalizedVorticity.Trajectory c S e J) (hk : LocalizedVorticity.Trajectory c T e K)
    (hr : LocalizedVorticity.Trajectory c (S.seq T) e R)
    (he : S.b = T.a) (hs : EqOn R J S.J) (ht : EqOn R K T.J) :
    send c (S.seq T) R = send c S J + send c T K := by
  have hd : Disjoint S.J T.J := by
    unfold LocalizedVorticity.MotionSchedule.J
    rw [he]
    exact Ico_disjoint_Ico_same
  have hu : S.J ∪ T.J = (S.seq T).J := by
    unfold LocalizedVorticity.MotionSchedule.J
    rw [he]
    exact Ico_union_Ico_eq_Ico (hj.span.le.trans he.le) hk.span.le
  have add : emit c (S.seq T) R = emit c S J + emit c T K := by
    rw [← emit_congr hs, ← emit_congr ht, emit, ← hu]
    exact indicator_union_of_disjoint hd _
  refine SmTime.ext fun t => DFunLike.ext _ _ fun x => ?_
  change _ = send c S J t x + send c T K t x
  rw [h.rule (cadence hr), h.rule (cadence hj), h.rule (cadence hk), add,
    Pi.add_apply, Pi.add_apply, map_add]

lemma Kit.seq (h : Kit c)
    (hj : LocalizedVorticity.Trajectory c S e J) (hk : LocalizedVorticity.Trajectory c T e K)
    (hr : LocalizedVorticity.Trajectory c (S.seq T) e (LocalizedVorticity.splice S.b J K))
    (he : S.b = T.a) :
    send c (S.seq T) (LocalizedVorticity.splice S.b J K) = send c S J + send c T K :=
  h.cat hj hk hr he (fun _ ht => ite_eq_left ht.2)
    (fun _ ht => ite_eq_right (he.le.trans ht.1).not_gt)

end Feedback

namespace Chops

open Feedback

section

variable {c : LocalizedVorticity.Caps} [c.Funds] {E : ℝ} {e : LocalizedVorticity.Env}
  {S T P : LocalizedVorticity.MotionSchedule} {J K N : ℝ → LocalizedVorticity.VF}

abbrev mix (S T : LocalizedVorticity.MotionSchedule) (J K N : ℝ → LocalizedVorticity.VF) :=
  LocalizedVorticity.splice T.b (LocalizedVorticity.splice S.b J K) N

lemma play (h : Feedback.Kit c)
    (hj : LocalizedVorticity.Radiant.Plain c E S e J)
      (hk : LocalizedVorticity.Radiant.Plain c E T e K)
    (hn : LocalizedVorticity.Radiant c E P e N)
      (ha : LocalizedVorticity.SupLe (N P.a) (c.Q ^ (-0.45 : ℝ)))
    (hst : S.b = T.a) (htp : T.b = P.a) :
    let R := (S.seq T).seq P
    let M := mix S T J K N
    LocalizedVorticity.Radiant c E R e M ∧ send c R M = send c S J + send c T K + send c P N := by
  have mid := hj.seq hk hst
  have all := mid.toRadiant.seq hn htp ((mid.finish.sub ha).mono (by finance))
  refine ⟨all, (h.seq mid.toTrajectory hn.toTrajectory all.toTrajectory htp).trans ?_⟩
  rw [h.seq hj.toTrajectory hk.toTrajectory mid.toTrajectory hst]

omit [c.Funds] in
lemma mix_finish (he : T.b = P.a) (hle : P.a ≤ P.b) :
    mix S T J K N P.b = N P.b :=
  ite_eq_right (he.le.trans hle).not_gt

end

open MemoryGeometry CapsuleExposure Slate Drums

/-! ### Ignition: literal encoded signals through both cuts -/

variable {d : Dim} (T : Studio d) (D : Cabinet d)
  (p : ResponseSwitch.Phase) (e : LocalizedVorticity.Env) (x : Load d p)

abbrev inlet :=
  LocalizedVorticity.Book.encode (profile T D p e) (hear T D p e x)

abbrev outlet (a : d.Exit p → ℂ) :=
  LocalizedVorticity.Book.encode (tip T D p e) a

variable {T D p e x}

open Concert Movement

lemma agrees {m : Movement} {S : LocalizedVorticity.MotionSchedule}
    (ha : S.a = start p m) (hb : S.b = finish p m) :
    LocalizedVorticity.Env.Agrees S.J e (Slate.clip T p m e) := by
  rw [LocalizedVorticity.MotionSchedule.J, ha, hb]
  exact LocalizedVorticity.Caps.agrees_clip ..

local notation "c" => T.caps p

theorem ignite [(c).Funds] (b : Licensed T D)
    (h : Commence T D p e x) {a} (hf : feeds T D p e x a) :
    LocalizedVorticity.Radiant.Plain c (T.active p) (D.forge p).score e (second T D p e x) ∧
    LocalizedVorticity.Shadow c (D.forge p).score ((c).cut (T.active p) (T.ain p))
      ((c).cut (T.active p) (T.forgeOut p)) e
      (inlet T D p e x) (outlet T D p e a) (second T D p e x)
      ((c).u 2000) ((c).u 70000) := by
  have k := b.forge p
  have ag : LocalizedVorticity.Env.Agrees (D.forge p).score.J e (Slate.clip T p .forge e) :=
    agrees (by rw [k.paid.1]; cases p <;> rfl) (by rw [k.paid.2.1]; cases p <;> rfl)
  have pass := h.suit.closed b
  refine ⟨(k.plain pass h.ready).congr ag.ν ag.w (eqOn_refl ..), ?_⟩
  have play := k.shadow pass h.ready (fun _ => rfl) h.note hf
  exact play.transfer pass.mild.toRegular ag.symm

end Chops

/-! ## Lighting the Minus room

Paper IV §GM. Here we show that the firmware recipe (on actual
arrivals) supplies **chamber witnesses** in the form `Fuse.Active`.
This interface:

* splits at donation;
* only mentions exposed arrivals, departures, reports, and
  donation anchors;
* asks only for a shadow after the donation, not yet for recovery.

This lets physical deployment operate without seeing through to the
recipe internals and without committing to any exact donation edit
until the pre-donation evolution has been chosen.
-/

namespace Flash

open Fuse Cabin Chops CapsuleExposure Slate Drums MemoryGeometry Concert

local notation "late" => ResponseSwitch.Phase.late

section

variable {d : Dim} {T : Studio d} {D : Cabinet d}

local notation "c" => T.caps late

/-! ### Halves -/

abbrev pair (D : Cabinet d) : Fuse.Pair where
  pre := D.door.scoreA
  post := (D.door.scoreB.seq (D.forge late).score).seq D.cape.score

theorem fixed (b : Licensed T D) : Fixed T (pair D) where
  begin := b.door.paidA.1
  split := b.door.paidA.2.1
  edit := b.door.paidB.1
  finish := b.cape.paid.2.1
  pre := b.door.paidA.2.2
  post := ((b.door.paidB.seq (b.forge late).paid).seq b.cape.paid).2.2
  afield := b.door.afield
  clear := ⟨b.cape.exit_ok, b.cape.exit_apart⟩

set_option backward.isDefEq.respectTransparency false in
theorem wave (b : Licensed T D) :
    EqOn (neg D).whole.H (pair D).pre.H (pair D).pre.J ∧
    EqOn (neg D).whole.H (pair D).post.H (pair D).post.J := by
  apply aux (b.door.paidA.match_time b.door.paidB) b.door.paidB.le
    (b.door.paidB.match_time (b.forge late).paid) (b.forge late).paid.le
where
  aux {A B S P : LocalizedVorticity.MotionSchedule} (h : A.b = B.a) (hb : B.a ≤ B.b)
      (g : B.b = S.a) (hs : S.a ≤ S.b) :
      let all := ((A.seq B).seq S).seq P
      let post := (B.seq S).seq P
      EqOn all.H A.H A.J ∧ EqOn all.H post.H post.J := by
    constructor
    · intro t ht
      have h₁ := ht.2.trans_le (h.le.trans hb)
      have h₂ := h₁.trans_le (g.le.trans hs)
      simp only [LocalizedVorticity.MotionSchedule.seq,
        ite_eq_left h₂, ite_eq_left h₁, ite_eq_left ht.2]
    · intro t ht
      simp only [LocalizedVorticity.MotionSchedule.seq, ite_eq_right (h.le.trans ht.1).not_gt]

/-! ### The two-part entrance

The pre-piece gets the donation claim. The exceptional second part
of this score is a normal shadow with *zero* emission (but live
payload), so also a convenient source of a clean radiance cut.
-/

variable {e : LocalizedVorticity.Env} {x : Load d late} {η : Sign d → ℂ} {v : d.Corn → ℂ}

open Feedback (send)

theorem tag [T.x.Tuned] : ‖(T.x.τ : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by weave)]
  weave

theorem allows [T.x.Tuned] : (c).Allows T.x.Em := ⟨by weave, by weave⟩

variable [T.x.Tuned] [(T.caps .late).Funds]

theorem entrance [KernelTheory]
    (b : Licensed T D) (fb : Feedback.Kit c) (h : Explosion T D e x η v) :
    let J := first T D late e x
    let A := D.door.scoreA
    let B := D.door.scoreB
    LocalizedVorticity.Radiant c T.x.Em A e J ∧
    LocalizedVorticity.Radiant.Plain c T.x.Em B e 0 ∧
    FirstFax T D late e x = send c A J + send c B 0 ∧
    ∃ z, LocalizedVorticity.Bridge.Claim c T.slip A e x z J ∧
      LocalizedVorticity.Shadow c B (T.pad.grow 4) ((c).cut T.x.Em (T.ain late))
        e z (inlet T D late e x) 0 (LocalizedVorticity.Bridge.price c)
          (LocalizedVorticity.Bridge.cost c) := by
  intro J A B
  have a := b.door.paidA
  have w := b.door.paidB
  have cut : A.b = B.a := a.match_time w
  have subA : A.J ⊆ D.door.score.J := Ico_subset_Ico le_rfl (cut.le.trans w.le)
  have subB : B.J ⊆ D.door.score.J := Ico_subset_Ico (a.le.trans cut.le) le_rfl
  let g := Slate.clip T late .entry e
  have ag : LocalizedVorticity.Env.Agrees D.door.score.J e g := agrees a.1 w.2.1
  have mild := h.suit.mild
  have hm := mild.mono (subset_univ D.door.score.I)
  obtain ⟨whole, pre, _, dark, _⟩ := b.door.emission hm h.stocked (tag (T := T))
  have rp : LocalizedVorticity.Radiant c T.x.Em A e J :=
    (pre.congr (ag.mono subA).ν (ag.mono subA).w (eqOn_refl ..)).weaken
      (by weave) (by change T.x.Em ≤ T.x.Ei; weave)
  have rb : LocalizedVorticity.Radiant.Plain c T.x.Em B e 0 := by
    apply LocalizedVorticity.Radiant.Plain.zero _ (by weave)
    rw [w.1, w.2.1]
    norm_num [Door.mid, Door.stop]
    exact ⟨by weave, by weave⟩
  refine ⟨rp, rb, fb.cat rp.toTrajectory rb.toTrajectory
    (whole.congr ag.ν ag.w (eqOn_refl ..)).toTrajectory cut (eqOn_refl ..)
    (dark.mono Ico_subset_Icc_self), ?_⟩

  let f i := x (.inr i)
  obtain ⟨z, _, claim, cast⟩ :=
    b.door.activate (f := f) hm h.stocked (h.ping.mono (subset_univ _))
      (fun _ ht => Feedback.emit_mem (subA ht)) (fun _ => h.packet _) (fun _ => h.sup _)
  refine ⟨z, ?_, cast.transfer (mild.mono (subset_univ _)).toRegular (ag.mono subB).symm⟩
  have eq : Sum.elim (fun i => x (.inl i)) f = x := by funext j; cases j <;> rfl
  erw [eq] at claim
  exact claim ((h.suit.1.ambient.mono (subset_univ _)).mild.calm allows)
    (ag.mono subA).symm

/-! ### Exit memory and hot payment -/

local notation "E" => T.x.Em
local notation "gust" => T.x.high 891
local notation "fee" => T.x.high 929.1

omit [(T.caps .late).Funds] in
theorem gust_price : gust ∈ beat c := by
  have h : Real.exp (T.x.e 266) ≤ (c).high := Capstan.exhibit T.x _ late
  exact ⟨by weave, by weave [h]⟩

omit [(T.caps .late).Funds] in
theorem bill {k} (hk : k ≤ 1000011) :
    Cape.fee T k gust ≤ T.x.high 900 := by
  weave [tax_bound (c) (by weave) hk]

theorem finale (b : Licensed T D) (fb : Feedback.Kit c)
    (hd : 1000011 ≤ (c).depth) (h : Explosion T D e x η v) :
    let K := (glow T D e η).J
    let S := D.cape.score
    let y := covered T D e η v
    LocalizedVorticity.Radiant c E S e K ∧ LocalizedVorticity.SupLe (K S.a) ((c).Q ^ (-0.45 : ℝ)) ∧
    LocalizedVorticity.Shadow c S ((c).cut E T.husk) T.exit e
      (outlet T D late e (Sum.elim η v)) y K
      (price c) (cost c) (LocalizedVorticity.Dress c S) ∧
    (∀ k ∈ Icc 2 1000011, LocalizedVorticity.Pace univ k gust e.w →
      ∀ i, LocalizedVorticity.Silky k 0.6 fee (y i)) := by
  intro K S y
  let g := Slate.clip T late .exit e
  have p := b.cape.paid
  have ag : LocalizedVorticity.Env.Agrees S.J e g := agrees p.1 p.2.1
  have job := h.suit.arranged b
  have light := b.cape.glow job (tag (T := T)) h.window
  have ping := h.shine.mono (subset_univ S.I)
  have cast := b.cape.shadow job ping h.window h.cap (fun _ ht => Feedback.emit_mem ht)
  refine ⟨light.toRadiant.congr ag.ν ag.w (eqOn_refl ..), ?_,
    cast.transfer_dress job.mild.toRegular ag.symm, ?_⟩
  · rw [show K S.a = 0 from light.start]
    intro z; rw [Pi.zero_apply, norm_zero]; finance
  intro k hk weather i
  have kd : k ∈ reach c := ⟨hk.1, hk.2.trans hd⟩
  have gusts : LocalizedVorticity.Pace S.I k gust g.w :=
    (weather.mono (subset_univ _)).clip (by weave)
  have sign := light.silky kd gust_price gusts
  have proxy : LocalizedVorticity.Pace S.I k gust (shine T D e η) := fun t _ =>
    (((fb.signal allows light.toRadiant).bill t).jets.order
      (hk.2.trans (by decide))).weaken (by weave)
  have pilot := (b.cape.rested job ping).silky kd gust_price gusts proxy
  have hy : LocalizedVorticity.Silky k 0.7 (T.x.high 900 * T.x.V) (y i) := by
    rcases i with j | j
    · exact (sign j).weaken ((bill hk.2).trans (by weave))
    · apply ((pilot j).const_smul (v j)).weaken
      rw [mul_comm _ T.x.V]
      exact mul_le_mul_of_nonneg (h.bound j) (bill hk.2) (norm_nonneg _) (by weave)
  exact (hy.softer (by norm_num) (by norm_num)).weaken (by weave)

/-! ### Chaining activation -/

theorem flash [KernelTheory]
    (b : Licensed T D) (fb : Feedback.Kit c)
    (hd : 1000011 ≤ (c).depth) (h : Explosion T D e x η v) :
    ∃ J K, Fuse.Active T (pair D) e x (covered T D e η v) J K ∧
      send c (pair D).pre J + send c (pair D).post K = total T D e x η := by
  obtain ⟨pre, rear, split, z, claim, r⟩ := entrance b fb h
  obtain ⟨forge, f⟩ := ignite b h.toCommence h.feeds
  obtain ⟨cape, seam, k, heat⟩ := finale b fb hd h
  have mid := (b.forge late).paid
  have lcut := b.door.paidB.match_time mid
  have rcut := mid.match_time b.cape.paid
  obtain ⟨post, fax⟩ := play fb rear forge cape seam lcut rcut
  have ambient := h.suit.1.ambient
  refine ⟨_, _, {
    mild := ambient.mild
    pace := ambient.pace.weaken (by weave)
    arrival := fun i => (h.jets i).weaken (by weave)
    hot := heat
    pre := pre
    post := post
    anchor := ⟨z, claim, ((r.seq f lcut).seq_dress k rcut).mono (fees _).1 (fees _).2⟩
  }, ?_⟩
  unfold total
  rw [split, add_assoc _ _ (SecondFax ..), add_assoc]
  exact congrArg (Add.add _) fax
where
  fees (caps : LocalizedVorticity.Caps) [caps.Funds] :
      LocalizedVorticity.Bridge.price caps * caps.u 2000 * price caps ≤ caps.u 9900 ∧
      LocalizedVorticity.Bridge.cost caps * caps.u 70000 * cost caps ≤ caps.u 100000 := by
    constructor <;> finance []

end

/-! ### Lighting on authorized arrivals

The conclusion holds on the given representatives without replacing
them even additively, before any edits.
-/

open Analysis.AsymptoticField

theorem lights [KernelTheory] :
    WStep (Pinned Authority Grimoire.Sound Root.TunedTable Rental.Sound
      Feedback.Granted) (Halves Repertory : Acts) := by
  filter_upwards
  intros
  let half : Halves := ⟨fun i => pair (Grimoire.desk i)⟩
  have setlist : Ev i, Setlist i := by
    filter_upwards [Grimoire.Sound.sound, Feedback.Granted.grants,
      Root.TunedTable.tuned, Rental.Sound.depth 1000011, Rental.Sound.funds]
      with i sound fb tune depth funds
    have := funds ResponseSwitch.Phase.late
    exact ⟨fun h => flash sound (fb ResponseSwitch.Phase.late) depth h⟩
  refine ⟨half, ⟨setlist⟩, ?_⟩
  constructor
  · filter_upwards [Grimoire.Sound.sound] with i b
    exact fixed b
  · filter_upwards [Grimoire.Sound.sound] with i b
    have total : Overture.minus i = _ := Pinned.motionSchedule_eq late i
    rw [total]
    exact wave b
  intro s a o b x bake rep
  obtain ⟨f, y, out, lit⟩ := Authority.minus bake rep
  have ready : Ev i, ∃ J K,
      f i = (result (Halves.pair i) (y i) J K).1 ∧
      Fuse.Active (Studio.current i) (Halves.pair i) (weather (b i))
        (showWire (x i)) (showWire (y i)) J K := by
    filter_upwards [lit, setlist] with i L hplay
    obtain ⟨η, v, h, fax, wire⟩ := L.actual
    obtain ⟨J, K, run, sent⟩ := hplay.play h
    rw [fax, wire]
    exact ⟨J, K, sent.symm, run⟩
  obtain ⟨J, h⟩ := holds_exists.mp ready
  obtain ⟨K, ok⟩ := holds_exists.mp h
  exact ⟨y, J, K,
    (out.fst.congr (ok.mono (fun _ h => h.1))).prod out.snd, ok.mono (fun _ h => h.2)⟩

end Flash
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
