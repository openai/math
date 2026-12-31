module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayGame.CkPlayback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Playing off the launch

Assemble the local field corrections and account for the pure-light
quadratures against their bills. Recall we only owe the more precise
comparison on frequencies going out toward replay. Ck9.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayGame

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Ultra.Grow Ultra.UPar

open Ultra Param Cal Code Stab Ribbons Write Low Bridge WJ
open scoped FastInstances FastInstances.Normed ContDiff Topology

/-! ## Comparing on a fixed test -/

section
variable [Clock] [Drum] [Scale]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Hy Beam} {r : Hy ℝ}

def Agrees (b : Hy Beam) (r : Hy ℝ) (f g : Hy (V 4 → E)) : Prop :=
  ¬ NarrowR (f - g) b (tab r)

namespace Agrees
variable {f g h : Hy (V 4 → E)}

lemma symm (p : Agrees b r f g) : Agrees b r g f := by
  intro hit
  exact p (hit.neg.congr_ev (.of_forall (by intro; funext; exact neg_sub _ _)))

lemma trans (p : Agrees b r f g) (q : Agrees b r g h) : Agrees b r f h := by
  intro hit
  have z : NarrowR (f-g + (g-h)) b (tab r) :=
    hit.congr_ev (.of_forall (by intro; rw [sub_add_sub_cancel]))
  exact z.of_add.elim p q

lemma sum {I : Type} {s : Hy (Finset I)} {F G : Hy (I → V 4 → E)}
    (ok : Scale.Ok) (card : s.card ≲[sub] 1)
    (a : ∀ i : Hy I, Ev (i ∈ s) → Agrees b r (F i) (G i)) :
    Agrees b r (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro hit
  simp only [← Finset.sum_sub_distrib] at hit
  simp only [Finset.sum_fn] at hit
  obtain ⟨i,hi,z⟩ := hit.of_sum_small ok card
  exact a i hi z

lemma paid [ClockOK] [BoxChartAPI] (w : Watch b r)
    (cf : ∀ {y : Hy (V 4)}, InCh y → Ev (ContinuousAt f y))
    (cg : ∀ {y : Hy (V 4)}, InCh y → Ev (ContinuousAt g y))
    (low : ∀ y : Hy (V 4), Mic (1/3) b.x y → ‖f y - g y‖ ≲[sub] hh ^ (tab r)) :
    Agrees b r f g := by
  intro hit
  have ct : MicCont (1/3) (f-g) b.x :=
    fun _ m => let ey := w.ch.mic m; ((cf ey).and (cg ey)).mono fun p => p.1.sub p.2
  obtain ⟨_,bad⟩ := Filter.Eventually.exists
    (hit.price w.ch (std_tab w.std) (std_tab w.std) ct low)
  exact bad.not_gt (lt_add_of_pos_right _ (by norm_num))

lemma unseen (hs : ¬ NarrowR f b (tab r)) : Agrees b r f 0 := by
  simpa only [Agrees, sub_zero] using hs

lemma tiny [ClockOK] [BoxChartAPI] (w : Watch b r)
    (cf : ∀ {y : Hy (V 4)}, InCh y → Ev (ContinuousAt f y))
    (cg : ∀ {y : Hy (V 4)}, InCh y → Ev (ContinuousAt g y))
    (low : ∀ y : Hy (V 4), Mic (1/3) b.x y → ‖f y - g y‖ ≺[powb] 1) :
    Agrees b r f g :=
  paid w cf cg (fun _ m => (w.ok.negl_iff.mp (low _ m)) _ (std_tab w.std))

lemma congr_left (p : Agrees b r f g) (e : Ev (h = f)) : Agrees b r h g :=
  fun hit => p (hit.congr_ev (e.mono fun e => by dsimp only; rw [e]))

end Agrees
end

/-! ## Local wave operator -/

lemma j2_zero : j2 (0 : Fld) = 0 := by
  simpa using j2_smul_field 0 (0 : Fld)

lemma j2_sum {I : Type} (s : Finset I) (f : I → Fld) (x : V 4)
    (cd : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    j2 (∑ i ∈ s, f i) x = ∑ i ∈ s, j2 (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [j2_zero]
  | @insert i s ne ih =>
      have rest : ∀ i ∈ s, ContDiff ℝ ∞ (f i) := fun i hi => cd i (Finset.mem_insert_of_mem hi)
      have sumcd : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
        simpa only [Finset.sum_fn] using ContDiff.sum rest
      rw [Finset.sum_insert ne,Finset.sum_insert ne,← ih rest]
      exact (j2_add_germ ((cd i (Finset.mem_insert_self ..)).contDiffAt.of_le (by decide))
        (sumcd.contDiffAt.of_le (by decide))).eq_of_nhds

section
open scoped VacuumCollapse.Extensions.Matrix
variable [Clock] [Drum]

lemma wave_zero [UIdx] (n f : Fld) (x : V 4) (e : f =ᶠ[𝓝 x] 0) :
    lWave n f x = 0 := by
  change LC.residL _ _ _ (j2 f x) = 0
  rw [j2_congr e,j2_zero,Pi.zero_apply,map_zero]

lemma wave_sum [UIdx] {I : Type} (s : Finset I) (f : I → Fld)
    (cd : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (n g : Fld) (x : V 4) (e : g =ᶠ[𝓝 x] ∑ i ∈ s, f i) :
    lWave n g x = ∑ i ∈ s, lWave n (f i) x := by
  change LC.residL _ _ _ (j2 g x) = _
  rw [j2_congr e,j2_sum _ _ _ cd,map_sum]
  rfl

variable [Scale] [ClockOK] [CbLow] [DrumOK]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

lemma wave_typed {x : Hy (V 4)} {n f : Hy Fld} {q : Hy ℝ}
    (hx : InCh x) (hn : ValidN n)
    (fq : Ev (0.998 ≤ q ∧ q ≤ 1)) (h : Typed q (0.999 * S) f x) :
    Typed q (0.9989 * S) (lWave n f) x := by
  let := hx.ok.fact
  have left : Typed q 0 (lc n) x := (hn.atZ hx).lc_typed.mono_p (by upar [fq])
  exact (left.bilinear (LC.residL _ _) (h.j2 (by upar [fq]))).mono_cost (b := 0.9989 * S) (by upar [fq])

end

/-! ## Regions of chamber -/

section
variable [Device]

def receive : Hy (V 4 → ℤ) :=
  fun x => cal.stackOfCycle (cal.cycle (x 0))

variable [WriterMap] [Ribbons]
  {k : Hy ℤ} {l : Hy Lane} {x y : Hy (V 4)}

section
variable [Scale]

structure Desk (k : Hy ℤ) (l : Hy Lane) (x : Hy (V 4)) : Prop where
  job : Job k l
  mic : Mic (0.3 * ρ) (gateMark k l) x

def Away (x : Hy (V 4)) : Prop :=
  ¬∃ (k : Hy ℤ) (l : Hy Lane), Desk k l x

lemma Desk.near (d : Desk k l x) (m : Mic (1/3) x y) : Desk k l y :=
  letI := d.job.year.ok.fact
  ⟨d.job,d.mic.trans (m.mono (by upar))⟩

lemma Away.near (h : Away x) (m : Mic (1/3) x y) : Away y :=
  fun ⟨_,_,d⟩ => h ⟨_,_,d.near m.symm⟩

variable [Built] [WriterOK] [StampOK]

lemma Desk.receive_eq (d : Desk k l x) : Ev (receive x = k) :=
  (d.job.stamp.here d.mic.time.zero).mono fun e =>
    (congrArg cal.stackOfCycle e).trans (cal.stackOfCycle_write _)

lemma Desk.unique (d : Desk k l x) {k' : Hy ℤ} {l' : Hy Lane} (e : Desk k' l' x) :
    Ev (k = k' ∧ l = l') :=
  d.job.unique e.job (d.mic.zero.trans e.mic.symm.zero)

end

/-! ## Putting together all writing jobs -/

variable [Erase] {n : Hy Fld}

noncomputable def field : Hy (Fld → ℤ → Lane → Fld) :=
  fun n k l => ∑ p ∈ pages (dest k), slab k l n p

noncomputable def raw : Hy (Fld → Fld) :=
  fun n x => ∑ l ∈ lanes laneN laneR, field n (receive x) l x

noncomputable def walls : Hy (Fld → Fld) :=
  fun n => full (raw n)

section
variable [Bench] [Stock] [Annual] [Colors] [Drum] [RedRead] [Playback] [Low.Program]
  [Pulse] [Quartic] [Glow] [Realise] [Pitch]
  (hn : ValidN n)
include hn

section
variable [Scale]

lemma slab_cd (job : Job k l) :
    Ev (∀ p ∈ pages (dest k), ContDiff ℝ ∞ (slab k l n p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨_,e⟩ := Pitch.exp job.year hp
  exact (Realise.page job hn hp e).smooth

lemma field_cd (job : Job k l) :
    Ev (ContDiff ℝ ∞ (field n k l)) := by
  exact (slab_cd hn job).mono fun cd => by rw [field,Finset.sum_fn]; exact ContDiff.sum cd

lemma field_off (job : Job k l) (off : ¬Desk k l x) : Ev (field n k l x = 0) := by
  let := job.year.ok.fact
  have all : Ev (∀ p ∈ pages (dest k), slab k l n p x = 0) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => of_not_not fun h => ?_
    obtain ⟨_,e⟩ := Pitch.exp job.year hp
    exact off ⟨job, ((Realise.page job hn hp e).support (ev_not.mpr h)).mono (by upar)⟩
  exact all.mono fun e => by rw [field,Finset.sum_apply, Finset.sum_eq_zero e]

lemma field_typed [DatesOk] (job : Job k l) (x : Hy (V 4)) :
    Typed 1 (0.999 * S) (field n k l) x := by
  let := job.year.ok.fact
  have cost : (pages (dest k)).card ≲[sub] hh ^ (0 : ℝ) := by simpa using pages_small job.year
  suffices Typed 1 (0.999 * S + 0) (field n k l) x by simpa only [add_zero] using this
  simp only [field]
  conv in (∑ _ ∈ _, _) => rw [Finset.sum_fn]
  refine Typed.sum (fun p hp => ?_) cost
  obtain ⟨_,d⟩ := docket job hp
  exact ((Realise.page job hn hp d.exp).typed x).mono_p (by upar [d.window])

lemma raw_off [DeviceOK] (hx : InCh x) (away : Away x) : Ev (raw n x = 0) := by
  have all : Ev (∀ l ∈ lanes laneN laneR, field n (receive x) l x = 0) :=
    ev_forall.mpr fun l => ev_imp.mpr fun hl =>
      field_off hn ⟨hx.alive.year,hl⟩ (fun desk => away ⟨_,_,desk⟩)
  exact all.mono fun e => Finset.sum_eq_zero e

lemma raw_zero [DeviceOK] (hx : InCh x) (away : Away x) : Ev (raw n =ᶠ[𝓝 x] 0) :=
  letI := hx.ok.fact
  Mic.eventuallyEq (p := 1/3) fun _ m => raw_off hn (hx.mic m) (away.near m)

variable [Built] [WriterOK] [StampOK]

lemma raw_at (desk : Desk k l x) : Ev (raw n x = field n k l x) := by
  have all : Ev (∀ l' ∈ lanes laneN laneR, l' ≠ l → field n k l' x = 0) :=
    ev_forall.mpr fun l' => ev_imp.mpr fun hl' => ev_imp.mpr fun ne =>
      field_off hn ⟨desk.job.year,hl'⟩ (fun desk' =>
        ev_not.mp ne ((desk'.unique desk).mono And.right))
  filter_upwards [desk.receive_eq,all,desk.job.2] with _ e all mem
  rw [raw,e]
  exact Finset.sum_eq_single_of_mem _ mem all

lemma raw_here (desk : Desk k l x) : Ev (raw n =ᶠ[𝓝 x] field n k l) :=
  letI := desk.job.year.ok.fact
  Mic.eventuallyEq (p := 1/3) fun _ m => raw_at hn (desk.near m)

end

variable [Built] [WriterOK] [StampOK] [DeviceOK]

lemma raw_cd [Scale] (hx : InCh x) : Ev (ContDiffAt ℝ ∞ (raw n) x) := by
  by_cases h : ∃ (k : Hy ℤ) (l : Hy Lane), Desk k l x
  · obtain ⟨_,_,d⟩ := h
    exact ((field_cd hn d.job).and (raw_here hn d)).mono fun p =>
      p.1.contDiffAt.congr_of_eventuallyEq p.2
  · exact (raw_zero hn hx h).mono fun e => contDiffAt_const.congr_of_eventuallyEq e

lemma walls_ball [DatesOk] : Ch 1 (0.999 * S) (walls n) := by
  refine Ch.full_of (fun _ hx => raw_cd hn hx) ?_
  intro _ x hx
  let := hx.ok.fact
  by_cases h : ∃ (k : Hy ℤ) (l : Hy Lane), Desk k l x
  · obtain ⟨_,_,d⟩ := h
    exact (field_typed hn d.job x).congr (raw_here hn d)
  · exact Typed.zero.congr (raw_zero hn hx h)

variable [Scale]

lemma walls_germ (hx : InCh x) : Ev (walls n =ᶠ[𝓝 x] raw n) :=
  full_inCh hx (fun _ => raw_cd hn)

lemma walls_off (hx : InCh x) (away : Away x) : Ev (lWave n (walls n) x = 0) := by
  filter_upwards [walls_germ hn hx, raw_zero hn hx away] with _ g z
  exact wave_zero _ _ _ (g.trans z)

lemma walls_here (hx : InCh x) (d : Desk k l x) :
    Ev (lWave n (walls n) x = ∑ p ∈ pages (dest k), lWave n (slab k l n p) x) := by
  filter_upwards [slab_cd hn d.job,walls_germ hn hx,raw_here hn d] with _ cd g e
  exact wave_sum _ _ cd _ _ _ (g.trans e)

end

end

/-! ## Re-sending one page -/

section
variable [Device] [Playback] [Drum] {k p : Hy ℤ} {l : Hy Lane}
  {x y : Hy (V 4)} {r q a : Hy ℝ} {n : Hy Fld} {b : Hy Beam}

omit [Drum] in
lemma sends [Scale] [RedRead] [Low.Program] [Pulse] [Sent]
    (hn : ValidN n) (hx : InCh x) : Sending n x := by
  refine Sent.sends (Scaled.mk ?_) hx
  intro _ y hy
  let := hy.ok.fact
  exact ((Scaled.now hn.2 y hy).of_le (show Ev (_ ≤ health) by upar)).mono_cost (by upar)

namespace Docket
variable [DeviceOK] [Pitch] [RedRead] [Low.Program] [Pulse]
  [Scale] (d : Docket k l p q) (hn : ValidN n)
include d hn

lemma source_hit [Sent] [FocusTheory] [NarrowAPI]
    (w : Watch b r) (space : Freq (sp b.k) r)
    (sa : Std YY a) (hit : NarrowR (source k l p n) b a) : Ev (r ≤ q) := by
  have solo {y : Hy (V 4)} (hy : InCh y) := (sends hn hy).solo d.job d.page d.exp
  have modulate : MicMod 0 (source k l p n) b.x := by
    refine ⟨fun _ m => (solo (w.ch.mic m)).continuous, fun _ m => ?_⟩
    have value := (solo (w.ch.mic m)).value
    simpa using (value.trans (w.ok.rpow_le (b := 0) (by upar [d.window]))).mono sub_le_powb
  obtain ⟨m,move,found⟩ := hit.found w.ch sa w.freq w.cap (.const 0) (by upar) modulate
  refine (solo w.ch).absent (sa.map (·+4)) found (space.box_perturb w.ok (by upar [w.hi]) ?_)
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sp_le (m-b.k)))) move

variable [WriterMap] [Ribbons] [Bench] [Stock] [Colors] [Annual] [Erase]
  [Quartic] [Glow] [Realise] [CbLow] [DrumOK]

lemma rewave (hx : InCh x) :
    Typed q (0.9989 * S) (lWave n (slab k l n p)) x :=
  wave_typed hx hn (by upar [d.window]) ((Realise.page d.job hn d.page d.exp).typed x)

variable [Sent]

lemma resend_cont (hx : InCh x) : Ev (ContinuousAt (resend k l n p) x) := by
  have solo := (sends hn hx).solo d.job d.page d.exp
  exact (((d.rewave hn hx 0 (.const _)).1).and solo.continuous).mono fun p =>
    p.1.continuousAt.add p.2

lemma resend_hit [BoxChartAPI] [NarrowAPI] [FocusTheory]
    (w : Watch b r) (space : Freq (sp b.k) r)
    (sa : Std YY a) (hit : NarrowR (resend k l n p) b a) : Ev (r ≤ q) := by
  unfold resend at hit
  rcases hit.of_add with h|h
  · refine (w.freq.bound_iff w.ok d.std (by upar [d.window])).mp ?_
    have bound := h.freq w.ch sa d.std (by upar [d.window])
      ⟨_,by upar,fun _ m => d.rewave hn (w.ch.mic m)⟩
    exact bound.trans (w.ok.rpow_le ((show Ev (1/3 ≤ q) by upar [d.window]).mono
      fun e => neg_le_neg (max_le e le_rfl)))
  · exact d.source_hit hn w space sa h

end Docket

variable [WriterMap] [Ribbons] [Bench] [Stock] [Colors] [Annual]

local notation "Peep" k:arg l:arg =>
  Glance (hinge (jobGate k l) (cal.write k)) (jobRed k l)

namespace Glance
open PlayHinge
variable [Scale] (g : (Peep k l) b r)
include g
omit [Playback]

lemma no_collar (m : Mic (1/3) b.x y) : ¬Collar k l y := by
  let := g.ok.fact
  intro col
  have ey := roof (g.adjust (Writes.mildY g.writes) m) (d := 0.69*δ) (by upar)
  have vy := roof col.y (d := 0.69*δ) (by upar)
  have low := (g.strong (by vgrow! [ey,vy])).1
  have ev := roof (g.adjust (Writes.mildV g.writes) m) (d := 0.10) (by upar)
  have bad : hh ^ (0.08 : ℝ) ≲[sub] hh ^ (0.10 : ℝ) := by vgrow! [low,ev,col.v]
  exact ((g.ok.rpow_lt_rpow (.const _) (.const _)).mpr (by upar)) bad

lemma core_pass (m : Mic (1/3) b.x x) (m' : Mic (1/3) b.x y)
    (h : Core k l (0.875 * δ) 0.071 (1.075 * δ) x) :
    Core k l (0.87 * δ) 0.07 (1.08 * δ) y := by
  let := g.ok.fact
  constructor
  · exact (h.mic.mono (by upar)).trans ((m.symm.trans m').mono (by upar))
  · have e := Writes.mildV g.writes
    have pow := g.ok.rpow_le (show Ev ((0.07 : ℝ) ≤ 1/3) by upar)
    ugrow [g.adjust e m, g.adjust e m', roof h.v (d := 0.07) (by upar),pow]
  · have e := Writes.mildT g.writes
    have gap : hh ^ (1/3 : ℝ) ≺[sub] hh ^ (1.075*δ) :=
      (g.ok.rpow_lt_rpow (.const _) (by upar)).mpr (by upar)
    ugrow [h.t,g.adjust e m,g.adjust e m',gap,
      g.ok.rpow_le (show Ev (1.075*δ ≤ 1.08*δ) by upar)]

end Glance

variable [Built] [Quartic] [Erase] [Glow] [RedRead] [Low.Program] [Pulse]
  [DeviceOK] [Pitch] [Realise] [StampOK] [WriterOK] [Sent]

section
variable [Cal.Program] [GlowOK] [CbLow] [DrumOK] [RibbonsOK]
  [BoxChartAPI] [NarrowAPI] [FocusTheory] [RootOK]

lemma Docket.paid [Scale] (d : Docket k l p q) (hn : ValidN n)
    (g : (Peep k l) b r) (desk : Desk k l b.x) :
    Agrees b r (pile k l n p) (resend k l n p) := by
  let := g.ok.fact
  have sa := std_tab g.std
  by_cases fits : Ev (r ≤ q)
  swap
  · exact fun hit => fits (hit.of_sub.elim
      (fun h => (d.pile_flash hn g sa h).freq)
      (d.resend_hit hn g.toWatch g.spatial sa))
  have cost := g.ok.rpow_le (show Ev (tab r ≤ q * S + 1.88 * A) by upar [fits])
  have page := Realise.page d.job hn d.page d.exp
  by_cases core : ∃ x : Hy (V 4), Mic (1/3) b.x x ∧ Core k l (0.875*δ) 0.071 (1.075*δ) x
  · obtain ⟨x,m,h⟩ := core
    have left : Agrees b r (pile k l n p) (bill k l n p) := d.off_diagonal hn g sa
    exact left.trans (Agrees.paid g.toWatch (d.resend_cont hn) (d.bill_cont hn) fun _ m' =>
      (page.core (g.core_pass m m' h)).trans cost).symm
  · have left : Agrees b r (pile k l n p) 0 :=
      .unseen fun hit => core ⟨_,.refl _,(d.pile_flash hn g sa hit).core⟩
    refine left.trans (Agrees.symm (Agrees.paid g.toWatch (d.resend_cont hn)
      (fun _ => .of_forall (by intro; exact continuousAt_const)) ?_))
    intro y m
    simp only [Pi.zero_apply,sub_zero]
    exact (page.off (desk.near m).mic (fun h => core ⟨y,m,h⟩) (g.no_collar m)).trans cost

end

/-! ## Accounting for resend -/

noncomputable def account : Hy (Fld → Fld) :=
  fun n => lWave n (walls n) + launch n

section
variable [Scale] (hn : ValidN n)
include hn

lemma account_here (hx : InCh x) (d : Desk k l x) :
    Ev (account n x = ∑ p ∈ pages (dest k), resend k l n p x) := by
  have e := (sends hn hx).at_job d.job ((Mic.of_eq (Realise.mark d.job)).trans d.mic.zero)
  filter_upwards [walls_here hn hx d,e] with _ w f
  rw [account, Pi.add_apply, w, f, ← Finset.sum_add_distrib]
  rfl

lemma account_away (hx : InCh x) (off : Away x) :
    ‖account n x‖ ≺[powb] 1 := by
  let := hx.ok.fact
  have small : ‖launch n x‖ ≺[powb] 1 := by
    by_contra bad
    obtain ⟨k,l,job,m⟩ := (sends hn hx).pin bad
    exact off ⟨k,l,job,
      ((Mic.of_eq (Realise.mark job)).symm.trans m).mono (by upar)⟩
  have e : Ev (‖account n x‖ = ‖launch n x‖) :=
    (walls_off hn hx off).mono fun w => by rw [account, Pi.add_apply, w, zero_add]
  ugrow [e,small]

variable [CbLow] [DrumOK] [DatesOk]

lemma account_point (hx : InCh x) :
    Ev (ContinuousAt (account n) x) ∧ ‖account n x‖ ≲[sub] hh ^ (0.9989 * (S : ℝ)) := by
  have w := wave_typed hx hn (q := 1) (by upar) ((walls_ball hn).typed hx) 0 (.const _)
  have f := sends hn hx
  exact ⟨(w.1.and f.continuous).mono fun p => p.1.continuousAt.add p.2,
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      (w.val.add (f.value.trans (hx.ok.rpow_le (by upar))))⟩

variable [BoxChartAPI]

lemma account_zero (w : Watch b r) (off : Away b.x) :
    Agrees b r (account n) 0 := by
  refine .tiny w (fun h => (account_point hn h).1)
    (fun _ => .of_forall (by intro; exact continuousAt_const)) ?_
  intro y m
  simp only [Pi.zero_apply,sub_zero]
  exact account_away hn (w.ch.mic m) (off.near m)

lemma account_job (w : Watch b r) (desk : Desk k l b.x) :
    Agrees b r (account n) (∑ p ∈ pages (dest k), resend k l n p) := by
  refine .paid w (fun h => (account_point hn h).1) ?_ ?_
  · intro y hy
    refine cont_sum fun p hp => ?_
    obtain ⟨_,d⟩ := docket desk.job hp
    exact d.resend_cont hn hy
  · intro y m
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [account_here hn (w.ch.mic m) (desk.near m),w.ok.pos] with _ e pos
    rw [e,Finset.sum_apply,sub_self,norm_zero]
    exact (Real.rpow_pos_of_pos pos _).le

variable [Cal.Program] [GlowOK] [RibbonsOK] [NarrowAPI] [FocusTheory] [RootOK]

lemma account_cast (g : (Peep k l) b r) (desk : Desk k l b.x) :
    Agrees b r (print (amp k) n (castLight k l n)) (account n) := by
  refine Agrees.trans ?_ (account_job hn g.toWatch desk).symm
  refine Agrees.congr_left ?_ expand_print
  refine Agrees.sum g.ok (pages_small desk.job.year) fun p hp => ?_
  obtain ⟨_,d⟩ := docket desk.job hp
  exact d.paid hn g desk

lemma account_replica {Y : Hy Terms} (arr : Receipt .write (-mapFee) Y)
    (ret : Returns n Y)
    (g : (Peep k l) b r) (desk : Desk k l b.x) :
    Agrees b r (print (amp k) n (orient Y)) (account n) := by
  refine Agrees.trans ?_ (account_cast hn g desk)
  exact (ret.job desk.job).replace arr desk.job.stamp g hn
    ((desk.job.year.same_rpow (by upar)).1.mono level_le_sub)
    (Docket.print_size hn g (std_tab g.std) desk.job)

end

end

/-! ## Finishing -/

variable [Device] [Drum] [Quartic] {n : Hy Fld}
  {E : Hy Terms} {x : Hy (V 4)} {b : Hy Beam} {r : Hy ℝ}

lemma print_zero [RootOK] (m : Hy ℝ) : Ev (print m n 0 = 0) := by
  filter_upwards [RootOK.multilinear] with _ ml
  obtain ⟨M,e⟩ := ml n
  change m • reOut (qRoot n 0) = _
  rw [e,M.map_coord_zero (m := 0) 0 rfl, map_zero,smul_zero]

variable [Signals]

noncomputable def mail : Hy (Fld → Terms → Fld) :=
  fun n E => writing n (qOut n .write E)

variable [Built] [Schedule] [Annual] [Ribbons] [MapAPI]

namespace Final
variable (hn : ValidN n) (hE : SignalBall 0 E)
include hn hE

lemma receipt : Receipt .write (-mapFee) (qOut n .write E) := by
  simpa using MapAPI.out_ball .write hn (.const 0) hE

lemma mail_ch : Ch 1 (0.9985 * S) (mail n E) :=
  (MapAPI.write hn (by upar) (receipt hn hE).ball).mono_cost (by upar)

lemma mail_cont [Scale] (_ : InCh x) : Ev (ContinuousAt (mail n E) x) :=
  (mail_ch hn hE).cd.mono fun e => e.continuous.continuousAt

variable [DeviceOK] [Scale] [BoxChartAPI] {g : Hy Gate} {i : Hy ℤ}

lemma no_stamp (w : Watch b r)
    (away : ¬∃ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i ∧ Mic (0.3 * ρ) (mark g i) b.x) :
    Agrees b r (mail n E) 0 := by
  refine .tiny w (mail_cont hn hE) (fun _ => .of_forall (by intro; exact continuousAt_const))
    fun y m => ?_
  let := w.ok.fact
  simp only [Pi.zero_apply,sub_zero]
  rcases (MapAPI.play hn (.const _) hE (w.ch.mic m)).2 with tiny | ⟨g,i,t,e⟩
  · exact tiny
  · exact (away ⟨g,i,t,(e.mono (by upar)).trans (m.symm.mono (by upar))⟩).elim

variable [RootOK]

lemma mail_stamp (w : Watch b r)
    (t : StampOn .write g i) (here : Mic 0 (mark g i) b.x)
    (a : Hy ℝ) (ea : Ev (a = gateH g i ^ (4 * aW))) :
    Agrees b r (mail n E) (print a n (orient (qOut n .write E))) := by
  refine .tiny w (mail_cont hn hE) (fun hx =>
    continuous_print hx hn (by upar) (fresh_supply (receipt hn hE))) fun y m => ?_
  have d := (MapAPI.play hn (.const _) hE (w.ch.mic m)).1 g i t (here.trans m.zero)
  have e : Ev (‖mail n E y - print a n (orient (qOut n .write E)) y‖ =
      ‖writing n (qOut n .write E) y -
        gateH g i ^ (4 * aW) • twiceReal (qRoot n (orient (qOut n .write E))) y‖) :=
    ea.mono fun e => by rw [e]; rfl
  ugrow [d,e]

variable [WriterMap] [Bench] [Stock] [Colors] [Cal.Program] [AnnualOK]
  [RibbonsOK] [Badges] [PlayOptic.PoseOK] [Playback] [Glow] [FocusTheory]
  (back : Returns n (qOut n .write E))
include back

lemma away (w : Watch b r) (away : Away b.x) :
    Agrees b r (mail n E) 0 := by
  by_cases h : ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i ∧ Mic (0.3 * ρ) (mark g i) b.x
  swap
  · exact no_stamp hn hE w h
  obtain ⟨g,i,t,here⟩ := h
  have off : Off g i := by
    rintro ⟨k,l,job,e⟩
    exact away ⟨k,l,job,(Mic.of_eq (e.mono fun e => by dsimp only at e; rw [e.1,e.2]; rfl)).trans here⟩
  let a : Hy ℝ := gateH g i ^ (4 * aW)
  have zero : ¬NarrowR (print a n 0) b (tab r) :=
    fun hit => not_narrowK_zero w.ok (hit.congr_ev (print_zero a))
  have cost : a ≲[sub] hh ^ (4 * aW) :=
    ((t.alive.gateH_same g).rpow (Budget.level_powers _) (by upar)
      (t.alive.gateH_pos g) w.ok.pos).1.mono level_le_sub
  refine (mail_stamp hn hE w t here.zero a (.of_forall rfl)).trans ?_
  refine Agrees.trans ?_ (.unseen zero)
  exact (back.off t off).replace (receipt hn hE) t (watch_glance w t here.zero)
    hn cost fun hit => (zero hit).elim

variable [Erase] [RedRead] [Low.Program] [Pulse] [Pitch] [Realise] [StampOK] [WriterOK]
  [CbLow] [DrumOK] [DatesOk] [Sent] [GlowOK] [NarrowAPI]

lemma handled (w : Watch b r) : Agrees b r (mail n E) (account n) := by
  by_cases h : ∃ (k : Hy ℤ) (l : Hy Lane), Desk k l b.x
  · obtain ⟨k,l,d⟩ := h
    refine (mail_stamp hn hE w d.job.stamp d.mic.zero (amp k) ?_).trans
      (account_replica hn (receipt hn hE) back (job_glance w d.job d.mic.zero) d)
    exact d.job.wave_eq.mono fun e => by rw [e]; rfl
  · exact (away hn hE back w h).trans (account_zero hn w h).symm

end Final

open Spec

variable [LiveGate] [Servo] [Cabinet] [RunsModel] [Cal.Program] [Bench] [Stock] [Colors]
  [Badges] [WriterMap] [Playback] [Glow] [Erase] [RedRead] [Low.Program] [Pulse]
  [DeviceOK] [AnnualOK] [StampOK] [WriterOK] [RibbonsOK] [PlayOptic.PoseOK] [CbLow] [DrumOK]
  [BoxChartAPI] [FocusTheory] [NarrowAPI] [RootOK] [Pitch] [DatesOk] [Sent] [Realise]
  [GlowOK] [GlowMid] [Transfer] [Soft]

theorem solution : PlayAPI where
  solution := by
    obtain ⟨e,h⟩ := Transfer.settle
    refine ⟨e,h.toSettled,?_⟩
    intro R f hR hf
    let n : Hy Fld := softN R
    let E : Hy Terms := e R f
    have hn : ValidN n := (Soft.law hR).valid
    have hE : SignalBall 0 E := h.ball hR hf
    have eq : Ev (playError R E (walls n) = mail n E - account n) :=
      .of_forall (by intro; exact sub_sub _ _ _)
    refine ⟨walls n, (walls_ball hn).mono_cost (by upar), ?_, ?_⟩
    · intro _ x hx
      obtain ⟨cont,cost⟩ := account_point hn hx
      have ct := Final.mail_cont hn hE hx
      refine ⟨((eq.and ct).and cont).mono fun ⟨⟨e,c⟩,d⟩ => ?_, ?_⟩
      · change ContinuousAt (playError R E (walls n)) x
        rw [e]
        exact c.sub d
      · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (((Final.mail_ch hn hE).typed hx).val.add
          (cost.trans (hx.ok.rpow_le (by upar))))
        exact eq.mono fun e => by
          change ‖playError R E (walls n) x‖ ≤ _
          rw [e]
          exact norm_sub_le ..
    · intro _ b r a hx seen freq range _ hit
      have w : Watch b r := ⟨hx,seen,freq,range.mono And.left,range.mono And.right⟩
      have cancel := Final.handled hn hE (returns h hR hf hn) w
      by_contra low
      exact cancel ((hit.congr_ev eq).mono w.ok (by upar [ev_not.mpr low]))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.PlayGame.solution

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayGame
