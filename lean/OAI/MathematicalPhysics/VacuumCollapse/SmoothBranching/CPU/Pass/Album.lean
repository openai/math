module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Response
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.PigmentAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Clean predictions

Assemble the `Ink` and `Pigment` recipes on a trial. The day/grid
used for the clean predictions is fixed by the deck, also allowing
echo shifts for the raw data and preserving stability in the
tilt-setting step.

Also some consequences for matching to actual crossings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY
open Cal Stab Code Geo Deck

/-- Interior ticks, stored canonically on a day: outside the used
range we store the source time. -/
def ticks (n : ℕ) (b : Bow) (g : ℕ → ℝ) (i : ℕ) :=
  if 0 < i ∧ i ≤ n then g i else b.src.center 0

namespace Album
open scoped Ultra.Grow

lemma pose_little {z : Hy W} (h : ‖pose z‖ ≺[yc] 1) :
    z (.src 0) ≺[yc] 1 ∧ z (.dst 0) ≺[yc] 1 := by
  have l : Ev (|z (.src 0)| ≤ ‖pose z‖) :=
    .of_forall (norm_le_pi_norm (pose z).1 0 |>.trans (le_max_left ..))
  have r : Ev (|z (.dst 0)| ≤ ‖pose z‖) :=
    .of_forall (norm_le_pi_norm (pose z).2 0 |>.trans (le_max_right ..))
  constructor <;> ugrow [l,r,h]

variable [Built] [Rain] [Ruler]

def photo [UIdx] (t : Trial) (p : Span) (i : ℤ) : Day where
  τ := t
  node := p.node circuit
  bow := Rain.bow t p i
  h := t.wave p.island
  K := (t.wave p.island)⁻¹
  δ := 0
  imp := impulse p
  tick := ticks (depth t p) (Rain.bow t p i) (beat p i)

section
variable [Bench] [Stock] [Scope] [Master]

@[instance_reducible] def ink : Ink where
  jet t p i m := ((photo t p i).plate (depth t p) m).coeff

@[instance_reducible] def pigment : Pigment where
  raw t p := (photo t p 0).raw (depth t p)

end

attribute [local instance] ink pigment

section
variable [Device] [Cal.Program] [Bench] [Stock] [Scope] [Colors] [Gait] [Master]
variable [Scale] {t u : Hy Trial} {p : Hy Span} {i : Hy ℤ} {n : Hy ℕ}

/-- Certificate without choosing slot count explicitly. -/
structure Page (t : Hy Trial) (p : Hy Span) (i : Hy ℤ) : Prop where
  slot : InkSlot t p
  bright : Bright (p.node circuit) (metric (clean t)) 0 (Rain.bow t p i)
  src : Ev ((Rain.bow t p i).src = Colors.face (factory t.req) p.src i)
  dst : Ev ((Rain.bow t p i).dst = Colors.face (factory t.req) p.dst (i + jump t p))

omit [Ruler] [Gait] [Master] in
lemma page [BowAPI] (h : InkSlot t p) (i : Hy ℤ) : Page t p i :=
  let ⟨b,e⟩ := BowAPI.bright h.2.1 h.1 (schedule h i)
  ⟨h,b,e.mono And.left,e.mono And.right⟩

namespace Page
open scoped FilterAll Ultra.UPar
variable (h : Page t p i)
include h

section

omit [Ruler] [Gait] [Master]

lemma src_ok : Ev (p.src ∈ circuit.sockets) := h.slot.1.mono fun g => g.src

lemma dst_ok : Ev (p.dst ∈ circuit.sockets) := h.slot.1.mono fun g => g.dst

lemma live : Trial.Live t := h.slot.2.1

lemma offset [ColorsOK] [DeviceOK] : (Rain.bow t p i).src.center 0 - cal.time i ≲[yc] 1 := by
  have v : Ev ((Rain.bow t p i).src.center 0 ∈ Set.Ioo (cal.time i) (cal.time i + cal.P)) := by
    filter_upwards [h.src,h.src_ok,(ColorsOK.good h.live.tiny).timing.time_face]
      with _ e a t
    rw [e,← cal.time_add_one]; exact t _ a i
  exact (Budget.Bound.of_le (v.mono fun e => sub_nonneg.mpr e.1.le)
    (v.mono fun e => sub_le_iff_le_add'.mpr e.2.le)).trans std_cal_P.level_bound

lemma wave : ExactCost 1 (t.wave p.island) := by
  have g := h.live.wave p.island
  constructor
  · exact h.live.wave_pos _
  · simpa using g.1.mono level_le_sub
  · simpa using g.2.mono level_le_sub

end

omit [Gait] [Master] in
lemma K : ExactCost (-1) (photo t p i).K :=
  haveI := Fact.mk h.live.ok
  h.wave.inv

variable [DeviceOK] [ColorsOK] [RulerOK] [RulerColors]
open Ruler

lemma cuts (d : Ev (n = depth t p)) (z : Hy W) (e : ‖pose z‖ ≺[yc] 1) :
    Negative.Cuts ((photo t p i).film n) (cal.time i) z := by
  let f : Family (Negative n) := (photo t p i).film n
  let g : Hy (ℕ → ℝ) := f.time z
  let b : Hy Bow := Rain.bow t p i
  have l : Ev (g 0 = b.src.center 0 + z (.src 0)) := .of_forall (f.time_zero z)
  have r : Ev (g (n+1) = b.dst.center 0 + z (.dst 0)) := .of_forall (f.time_last z)
  obtain ⟨u,v⟩ := pose_little e
  have a := spacing h.slot (schedule h.slot i) g d
    (by
      have x : Ev (b.src.center 0 = _) := h.src.mono fun e => congrArg (fun f => f.center 0) e
      exact fun m => u (m.trans (.of_ev_eq (by
        filter_upwards [x,l] with _ x l; rw [l,x,add_sub_cancel_left]))))
    (by
      have y : Ev (b.dst.center 0 = _) := h.dst.mono fun e => congrArg (fun f => f.center 0) e
      exact fun m => v (m.trans (.of_ev_eq (by
        filter_upwards [y,r] with _ y r; rw [r,y,add_sub_cancel_left]))))
    (by
      filter_upwards [d] with _ d k l m
      exact (f.time_mid z l m).trans (ite_eq_left ⟨l,m.trans d.le⟩))
  have dur : g (n+1) - g 0 - Param.t * L ≲[yc] 1 :=
    (Budget.Bound.of_ev_eq (filter_all _ =>
      congrArg₂ (fun x y => x-y-Param.t * L) ¡r ¡l)).trans
      (length_follows h.bright.duration e.bound)
  have near : g 0 - cal.time i ≲[yc] 1 :=
    .trans (.of_ev_eq (l.mono fun l => by rw [l,← sub_add_eq_add_sub]))
      (h.offset.add u.bound)
  refine ⟨?_,?_,?_⟩
  · change Ev (∀ k ≤ n, g (k+1) - g k ∈ _)
    filter_upwards [a,RulerOK.law] with _ a w k e
    obtain ⟨p,q⟩ := a k (k+1) (Nat.le_succ _) (Nat.succ_le_succ e)
    simp only [Nat.add_sub_cancel_left,Nat.cast_one,mul_one] at p q
    exact ⟨(half_pos w.pos).trans_le p,q.trans (by linarith only [w.small,w.pos])⟩
  · intro k l e
    change ↑(l-k) ≲[yc] g l - g k + 1
    refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_)
      (.mul_left ((RulerOK.std_size.map fun x => (x/2)⁻¹).level_bound) .rfl)
    filter_upwards [a,e,RulerOK.law] with _ a e w
    exact (le_inv_mul_iff₀ (half_pos w.pos)).mpr
      ((a k l e.2.1 e.2.2).1.trans (le_add_of_nonneg_right zero_le_one))
  · intro k hk
    change g k - cal.time i ≲[yc] L
    have span : g (n+1) - g 0 ≲[yc] L := by
      have add := (dur.trans h.live.ok.one_strict_L.bound).add
        (.mul_left ((show Std YY Param.t by upar).level_bound) .rfl)
      simpa using add
    have mono (x y : Hy ℕ) (e : Ev (x ≤ y)) (f : Ev (y ≤ n+1)) : Ev (g x ≤ g y) :=
      filter_all _ => sub_nonneg.mp (le_trans (mul_nonneg (half_pos (¡RulerOK.law).pos).le
        (Nat.cast_nonneg _)) ((¡a) x y ¡e ¡f).1)
    have offset : g k - g 0 ≲[yc] L :=
      .trans (.of_le ((mono _ _ (.of_forall (Nat.zero_le _)) hk).mono sub_nonneg.mpr)
        ((mono _ _ hk (.of_forall le_rfl)).mono fun e => sub_le_sub e le_rfl)) span
    simpa using offset.add (near.trans h.live.ok.one_strict_L.bound)

lemma success [CartoonAPI] (d : Ev (n = depth t p)) :
    Day.Success (cal.time i) (photo t p i) n :=
  ⟨live_story h.live,h.bright,h.live.wave_pos _,h.live.wave _,⟨1,.const _,h.K,
    by upar, .of_forall le_rfl⟩, h.cuts d⟩

omit [DeviceOK] [Master] [RulerColors] in
lemma reprise [BowAPI] (g : Page t p 0) :
    Ev (Day.MatchDay (photo t p i) (photo t p 0) (cal.time i)) := by
  filter_upwards [h.src,h.dst,g.src,g.dst,RulerOK.law,ColorsOK.face_add,BowAPI.echo]
    with _ a b c d law e m
  have x : (Rain.bow t p i).src = (Rain.bow t p 0).src.echo (cal.time i) := by
    rw [a,c,← e,zero_add]
  refine ⟨rfl,rfl,rfl,fun k => ?_,x,?_,(m t p i).1,(m t p i).2⟩
  · simp only [photo,ticks]
    split
    · exact echo_beat law p i k
    · simp only [x,Face.center_echo,Pi.add_apply,tx_zero]
  · simp only [photo,b,d]
    rw [← e,zero_add,add_comm]

omit h [DeviceOK] [Master] [RulerColors] [RulerOK] [Gait] [ColorsOK] [Colors] [Bench]
  [Stock] [Scope] [Device] [Cal.Program] [Rain] in
lemma twist_depth (e : Ev (t.Twist u (hh ^ (0.98:ℝ)))) (p : Hy Span) :
    Ev (depth t p = depth u p) :=
  e.mono fun v => by simp [depth,jump,v.N]

lemma shift [CartoonAPI] (g : Page u p i) (e : Ev (t.Twist u (hh ^ (0.98:ℝ)))) :
    Day.Shift (cal.time i) (photo t p i) (photo u p i) (depth t p) := by
  have d := twist_depth e p
  have v : Ev (t.wave p.island = u.wave p.island) := e.mono fun w => by rw [w.wave]
  have j : Ev (jump t p = jump u p) := e.mono fun w => by simp [jump,w.N]
  refine ⟨h.success (.of_forall rfl),g.success d,?_,v.mono (congrArg _),
    v.mono (fun x => congrArg₂ tariff x rfl),.of_forall rfl,.of_forall rfl⟩
  have f := ColorsOK.twist h.live g.live e
  have b := h.live.ok.rpow_le (show Ev (0.7 ≤ (0.8:ℝ)) by upar)
  refine ⟨story_twist h.live g.live e _,
    ((f.near h.src_ok i).congr (h.src.mono Eq.symm) (g.src.mono Eq.symm)).mono b,
    ((f.near h.dst_ok (i + jump t p)).congr (h.dst.mono Eq.symm)
      (filter_all _ => by rw [¡j]; exact (¡g.dst).symm)).mono b, ?_⟩
  intro k hk
  refine (Cost.diff_of_eq ?_).real
  filter_upwards [d,hk] with _ d e
  simp only [Day.film,photo,ticks,← d,ite_eq_left e]

end Page
end

section
variable [Device] [Cal.Program] [Bench] [Stock] [Scope] [Colors] [Gait] [Master]
variable [DeviceOK] [ColorsOK] [RulerOK] [RulerColors] [CartoonAPI] [BowAPI] [Tempo] [BuiltOK]
  [AngleAPI] [NegAPI]

lemma inkOK : InkOK where
  poly h i :=
    haveI := Fact.mk h.2.1.ok
    ((page h i).success (.of_forall rfl)).poly
  unit h i s e _ r :=
    haveI := Fact.mk h.2.1.ok
    ((page h i).success (.of_forall rfl)).coeff r s e

lemma pigmentOK : PigmentOK where
  raw h _ e :=
    haveI := Fact.mk h.2.1.ok
    (((page h 0).success (.of_forall rfl)).raw e).atOne (.const _)
  stable {_} {_} {u} {p} h g e _ s :=
    haveI := Fact.mk h.2.1.ok
    (((page h 0).shift (page g 0) e).stable s).congr ((Page.twist_depth e p).mono fun d =>
      .of_forall fun _ => congrArg₂ (· - ·) rfl (congrArg (fun n => (photo u p 0).raw n _) d.symm))

lemma pigmentAPI [MasterSym] : PigmentAPI where
  visible h i :=
    haveI := Fact.mk h.2.1.ok
    let a := page h i
    let b := page h 0
    let g := a.success (.of_forall rfl)
    g.visible a.K _ _ (fun _ e => (Day.echo g (b.success (.of_forall rfl)) (a.reprise b) e).mono
      fun v => v.symm) (.of_forall fun _ _ => rfl)

end
end Album

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Pass.Album.ink SmoothBranching.CPU.Pass.Album.pigment SmoothBranching.CPU.Pass.Album.inkOK
  SmoothBranching.CPU.Pass.Album.pigmentOK SmoothBranching.CPU.Pass.Album.pigmentAPI

/-! ## Clean day for an actual crossing -/

def PassPlan.day (P : PassPlan) (S : Scan) (n : ℕ) : Day where
  τ := P.τ
  node := P.node
  bow := P.bow
  δ := S.δ
  K := S.K
  h := P.h
  imp := S.imp
  tick := ticks n P.bow (fun i => S.G.time (S.G.lo + i))

def MarkPlan.read (m : MarkPlan) (P : PassPlan) := wireRead P.h m.u m.v P.n

section

variable [Device] [Cal.Program] [Built] [Bench] [Scope] [Stock]
  [Gait] [Graphite] [Rain] [Ruler] [RulerOK]
  [Scale] {P : Hy PassPlan} {S : Hy Scan} {m : Hy MarkPlan} {n : Hy ℕ}

attribute [local instance] Album.ink

omit [Bench] [Scope] [Stock] in
lemma Marked.day (h : Marked P S m) (d : Ev (S.G.hi = S.G.lo + n + 1)) :
    Ev (P.day S n = Album.photo P.τ m.p m.i ∧ n = depth P.τ m.p) := by
  filter_upwards [d,h.node,h.bow,h.delta,h.freq,h.h,h.imp,h.slot.2.1.pos m.p.island,h.schedule,
    h.ruler,RulerOK.law] with _ d node bow δ freq hh imp pos sched ruler law
  obtain ⟨a,b⟩ := fitted law _ _ pos _ _ sched _ ruler
  have e : n = depth P.τ m.p := by omega
  refine ⟨Day.ext rfl node bow δ (freq.trans (congrArg _ hh)) hh imp ?_, e⟩
  funext k
  simp only [PassPlan.day,Album.photo,e,bow,ticks]
  split
  · rename_i m
    simpa only [feed, ite_eq_left m] using congrFun b k
  · rfl

lemma Marked.target_eq [Master] (h : Marked P S m) (d : Ev (S.G.hi = S.G.lo + n + 1)) :
    Ev (m.target P = ((P.day S n).plate n (m.read P)).coeff) := by
  filter_upwards [h.day d] with _ ⟨a,b⟩
  rw [a,b]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
