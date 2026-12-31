module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassStation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Pass

/-!
# Publishing and modulation

Further tools to prepare both requests, optical and physical.

Here we face the multiple-valuedness of the fixed-offset chart `Y`.
We'll have an expression for a quantity in spacetime via this chart.
If suitably supported and invariant it can be published
from `Y` to spacetime, preserving regularity. We will also use it
with modulation: multiply by a spike in the tile clock with a
fast phase shift, and publish. One needs very sharp spacetime width
in this case but only after pulling to poses (where also the offset
can vary).

The tools are demonstrated in preparing the optical task: the launch
and window. See `emit`, `win`, `window_fits`.
Then we finish the proof of the optical part of `Pass.Theory`, including
localization by partition of unity; see `wind`, `order`, `brush`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal to the preparation construction; keep contract parameters uniform in blocks.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Credit DSL
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable [Stave.Theory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory]

namespace Station
open Stave (Bright)
open SlotAperture
variable (s : Station)

variable {q q' : Q} {x x' : Z} {v v' t z : K} {a a' : Coord K}
variable {A A' : Type}

/-! ## Publishing -/

section
variable [AddCommGroup A] [Module K A]

/-- Pad cutoff to suppress spurious chart branches. -/
def veil (x : Z) := ramp 0.3 0.5 (s.pad x)

/-- Publish an ambient-frame quantity expressed in the fixed-offset chart. -/
def publish (F : Q → A) (x : Z) :=
  s.veil x • ∑ j, s.share j x • F (s.pull j x)

abbrev Flash (q : Q) := Rotate.Flash (s.f q.1) q.2

theorem lit_flash (h : s.Flash q) : s.Lit q :=
  s.lit_canvas (lt_of_lt_of_le (by karith []) h.canvas)

structure Ready (F : Q → A) : Prop where
  flash {q : Q} : F q ≠ 0 → s.Flash q
  deck {v : K} {a a' : Coord K} : Latch (s.f v) (s.f v) (Iso.az 0 0) a a' → F (v, a') = F (v, a)

theorem veil_ok : Mask s.b s.veil :=
  s.pad_ok.fade (by karith [])

theorem pad_publish {F : Q → A} (h : s.publish F x ≠ 0) : Bright (s.pad x) :=
  have n : s.veil x ≠ 0 := fun e => h (by rw [publish, e, zero_smul])
  Bright.milli (le_trans (by karith []) (lt_of_ramp n (by karith [])).le)

namespace Ready
variable {s} {F : Q → A}

theorem mate (h : s.Ready F) (m : (s.f v).Mate a a') :
    F (v, a') = F (v, a) := by
  have w := s.latch (v := v) .refl
  have p : (s.f v).chart.pos a' = (Iso.az 0 0).pos ((s.f v).chart.pos a) := by
    rw [Iso.az_zero, Iso.pos_ident, m.same.pos]
  by_cases l : F (v, a) = 0
  · by_cases r : F (v, a') = 0
    · rw [l, r]
    · exact h.deck (w.right_of_pos (h.flash r) m.left p)
  · exact h.deck (w.left_of_pos (h.flash l) m.right p)

theorem same (h : s.Ready F) (l : s.Lit q) (l' : s.Lit q') (e : s.Y q' = s.Y q) :
    F q' = F q := by
  rcases q with ⟨v, a⟩
  rcases q' with ⟨v', a'⟩
  have ev : v' = v := congrArg Prod.fst e
  subst v'
  exact h.mate (s.Y_mate l l' (congrArg Prod.snd e.symm))

theorem on_Y (h : s.Ready F) (l : s.Lit q) :
    s.publish F (s.Y q) = F q := by
  have pd := s.Y_bright l
  have sh (j) : s.share j (s.Y q) • F (s.pull j (s.Y q)) =
      s.share j (s.Y q) • F q := by
    rcases ((s.share_ok j).mem (s.Y q)).1.eq_or_lt with e | e
    · rw [← e, zero_smul, zero_smul]
    · obtain ⟨lj, ej⟩ := s.inverse pd e
      rw [h.same l lj ej]
  rw [publish]
  simp_rw [sh]
  rw [← Finset.sum_smul, s.sum_share pd, one_smul]
  by_cases n : F q = 0
  · rw [n, smul_zero]
  · have p := s.Y_pad (q := q) (lt_of_lt_of_le (by karith []) (h.flash n).canvas)
    rw [veil, ramp_eq_one (by karith []) (le_trans (by karith []) p), one_smul]

theorem branch {j} (h : s.Ready F) (e : s.Sees j x) :
    s.publish F x = F (s.pull j x) :=
  have ⟨l, r⟩ := s.sees_inverse e
  (congrArg _ r.symm).trans (h.on_Y l)

theorem find_Y (h : s.Ready F) (n : s.publish F x ≠ 0) :
    ∃ q, s.Flash q ∧ s.Y q = x ∧ s.publish F x = F q := by
  obtain ⟨j, e⟩ := s.sees (s.pad_publish n)
  have r := h.branch e
  exact ⟨_, h.flash (r ▸ n), (s.sees_inverse e).2, r⟩

private theorem find_core (h : s.Ready F) {x : K4} (n : s.publish F (v, x) ≠ 0) :
    ∃ a, s.Flash (v, a) ∧ (s.f v).hit s.z a = x := by
  obtain ⟨⟨w, a⟩, f, eq, _⟩ := h.find_Y n
  have e : w = v := congrArg Prod.fst eq
  subst w
  exact ⟨a, f, congrArg Prod.snd eq⟩

theorem jump (h : s.Ready F) (j : s.e.group.Jump v v' t z)
    (R : A → A) (zero : R 0 = 0)
    (law : ∀ a a', Latch (s.f v) (s.f v') (Iso.az t z) a a' →
      F (v', a') = R (F (v, a)))
    (x : K4) :
    s.publish F (v', (Iso.az t z).pos x) = R (s.publish F (v, x)) := by
  let i := Iso.az t z
  have w := s.latch j
  suffices (s.publish F (v, x) = 0 ∧ s.publish F (v', i.pos x) = 0) ∨
      ∃ a a', Latch (s.f v) (s.f v') i a a' ∧ (s.f v).hit s.z a = x by
    rcases this with ⟨l, r⟩ | ⟨a, a', b, rfl⟩
    · rw [l, zero]; exact r
    · rw [← (w.paired b).patch.hit s.z]
      change s.publish F (s.Y (v', a')) = R (s.publish F (s.Y (v, a)))
      rw [h.on_Y (s.lit_flash b.right), h.on_Y (s.lit_flash b.left), law a a' b]
  by_cases l : s.publish F (v, x) = 0
  · by_cases r : s.publish F (v', i.pos x) = 0
    · exact .inl ⟨l, r⟩
    · obtain ⟨a', f, e⟩ := h.find_core r
      obtain ⟨a, b⟩ := w.right f
      have pinj : Function.Injective i.pos :=
        Function.LeftInverse.injective i.pos_symm_pos
      exact .inr ⟨a, a', b, pinj (((w.paired b).patch.hit _).symm.trans e)⟩
  · obtain ⟨a, f, e⟩ := h.find_core l
    obtain ⟨a', b⟩ := w.left f
    exact .inr ⟨a, a', b, e⟩

end Ready

/-- Publish with a tile-clock parameter. -/
abbrev post (F : K × Q → A) (x : K × Z) := s.publish (fun q => F (x.1, q)) x.2

variable [Prices A] [Arcs A] [Cart A] [Reps A A']
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

theorem post_lifts {F : K × Q → A} (l : Lifts F) : Lifts (s.post F) := by
  refine (s.veil_ok.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).smul (LiftsOn.sum fun j _ => ?_)
  refine ((s.share_ok j).lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).smul ?_
  exact l.comp (LiftsOn.id.fst.pair ((s.pull_lifts j).comp LiftsOn.id.snd (fun _ _ => trivial)))
    (fun _ _ => trivial)

theorem post_width {F : K × Q → A} {b}
    (reg : UniformZ (b-s.b) F) (e : 2*s.b ≤ b)
    (ready : ∀ t, s.Ready (fun q => F (t, q))) :
    UniformZ b (s.post F) := by
  refine ⟨s.post_lifts reg.lifts, ?_⟩
  intro x
  have e' : s.b ≤ b := by karith [e, s.b_pos]
  by_cases p : Bright (s.pad x.2)
  · obtain ⟨j, h⟩ := s.sees p
    have branch (y) (d : High b (y-x)) : s.post F y = F (y.1, s.pull j y.2) :=
      (ready y.1).branch (s.sees_disc h (d.snd.mono e'))
    have atPull : Hol (fun y : K × Z => (y.1, s.pull j y.2)) (disc b x) :=
      Hol.id.fst.pair ((s.pull_hol h e).comp Hol.id.snd (fun _ d => High.snd d))
    refine ((reg.hol (x.1, s.pull j x.2)).comp atPull ?_).congr
      (fun y d => (branch y d).symm)
    intro y d
    exact ((High.fst d).mono (by karith [s.b_pos])).pair (s.pull_high h e (High.snd d))
  · refine (Hol.const 0).congr (fun y d => Eq.symm ?_)
    by_contra n
    exact p (s.pad_ok.keep ((High.snd d).mono e').sub_symm (s.pad_publish n))

theorem Ready.width {s : Station} {F : Q → A} {b} (h : s.Ready F)
    (reg : UniformZ (b-s.b) F) (e : 2*s.b ≤ b) :
    UniformZ b (s.publish F) := by
  have w := s.post_width (reg.comp UniformZ.id.snd (fun _ _ d => High.snd d)) e (fun _ => h)
  have c := w.comp (w := b) (X := Z) ((UniformZ.const 0).pair UniformZ.id)
    (fun _ _ d => (highSelf _).pair d)
  dsimp only [post] at c
  exact c

end

/-! ## Fine packets for fixed-offset coefficients

`Fine` is essentially a static variant of `Woven` on lit packets.
For the latter, spatial movement is measured in the central position.
The actual position (at fixed or moving offset) is extremely close,
so checking `Fine` for actual-position samples doesn't require
giving up the sharp radius.
-/

variable {r p : ℝ}

def Range (r : ℝ) : Prop := 4*s.b ≤ r ∧ r ≤ s.P/10

def pocket (r : ℝ) (q : Q) : Set Q :=
  {q' | High (r/2) (q'-q) ∧ High r (s.pos q' - s.pos q)}

structure Fine [Arcs A] [Reps A A'] (r : ℝ) (F : Q → A) : Prop where
  lifts : Lifts F
  hol (q : Q) : s.Lit q → Hol F (s.pocket r q)

theorem pocket_lit (e : s.Range r) (l : s.Lit q) (d : q' ∈ s.pocket r q) : s.Lit q' :=
  s.light_stays l (d.1.mono (by karith [e.1, s.b_pos]))

theorem pocket_Y (e : s.Range r) (l : s.Lit q) (d : q' ∈ s.pocket r q) :
    High r (s.Y q' - s.Y q) :=
  have k : r ≤ s.P - 3*s.b := by karith [e.1, e.2, s.b_pos]
  ((s.Y_near (s.pocket_lit e l d)).mono k).sub_trans
    (d.2.sub_trans ((s.Y_near l).mono k).sub_symm)

theorem disc_pocket (e : s.Range r) (l : s.Lit q) :
    disc (2*r) q ⊆ s.pocket r q := by
  intro q' d
  have k : s.b ≤ r := by karith [e.1, s.b_pos]
  exact ⟨High.mono d (by karith [k, s.b_pos]),
    (s.motion l (by karith [k, s.b_pos]) d).2.1.mono (by karith [k])⟩

theorem pocket_self : q ∈ s.pocket r q := ⟨highSelf _, highSelf _⟩

theorem pocket_wide (e : s.Range r) (l : s.Lit q) :
    WideZ (s.pocket r q) := by
  refine ⟨2*r, ?_⟩
  intro q' d q'' h
  have b := s.disc_pocket e (s.pocket_lit e l d) h
  exact ⟨b.1.sub_trans d.1, b.2.sub_trans d.2⟩

section
variable [Arcs A] [Reps A A'] {F : Q → A}

theorem fine_of_width (h : UniformZ p F) (e : p ≤ r/2) : s.Fine r F :=
  ⟨h.lifts, fun q _ => (h.hol q).mono (fun _ d => d.1.mono e)⟩

theorem Fine.mono {s : Station} (h : s.Fine r F) (e : r ≤ p) : s.Fine p F :=
  ⟨h.lifts, fun q l => (h.hol q l).mono (fun _ d =>
    ⟨d.1.mono (by karith [e]), d.2.mono e⟩)⟩

theorem Fine.width [Zero A] {s : Station} (h : s.Fine r F)
    (e : s.Range r) (g : ∀ q, F q ≠ 0 → s.Lit q) :
    UniformZ (2*r) F := by
  refine ⟨h.lifts, ?_⟩
  intro q
  by_cases l : s.Lit q
  · exact (h.hol q l).mono (s.disc_pocket e l)
  · refine (Hol.const 0).congr (fun q' d => Eq.symm (by_contra fun n => l ?_))
    exact s.light_stays (g q' n) ((High.sub_symm d).mono (by karith [e.1, s.b_pos]))

end

/-! ## Offset and send -/

abbrev recv (z : K) (q : Q) := (s.f q.1).recv z q.2

theorem send_period {k} (i : IntK k) (z q) : s.send (z+k) q = s.send z q + k := by
  rw [send, send, Wing.send, Wing.send, (s.rich _).periods.drift _ _ (cartInt_k.mpr i)]
  karith

private theorem sec_id (f : K → K) (x y : K) :
    f x - f y = ((f x - f y)/(x-y)) * (x-y) := by
  by_cases e : x=y
  · rw [e, sub_self, sub_self, mul_zero]
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e)]

theorem recv_high {x y} (q) (d : High p (x-y)) :
    High (-s.g.offset+p) (s.recv x q - s.recv y q) := by
  rw [sec_id (fun z => s.recv z q) x y]
  exact ((s.rich _).diagram.recv_sec x y _).mul_high d

private theorem price_send {k} (i : IntK k) (d : Price 0 (z-k)) (q) :
    Price (-s.g.offset) (s.send z q - k) := by
  have h : s.send k q = k := by
    have u := s.send_period i 0 q
    rwa [zero_add, show s.send 0 q = 0 from (s.rich _).diagram.send_zero _, zero_add] at u
  rw [← h, sec_id (fun z => s.send z q) z k]
  simpa only [add_zero] using ((s.rich q.1).diagram.send_sec z k q.2).mul d

theorem tip_box : 0 < s.g.offset ∧ s.g.offset < s.tip ∧
    10*s.tip < s.u ∧ s.u < s.b := by
  have h := s.tiny
  unfold tip
  exact ⟨h.1, by karith [h], by karith [h], by karith [h]⟩

theorem send_high {z'} (d : High (2*s.b) (q'-q)) (dz : High s.u (z'-z)) :
    High s.tip (s.send z' q' - s.send z q) := by
  have dz' : High s.tip (s.send z' q' - s.send z q') := by
    rw [sec_id (fun z => s.send z q') z' z]
    exact (((s.rich _).diagram.send_sec z' z _).mul_high dz).mono (by karith [s.tip_box])
  apply dz'.sub_trans
  obtain ⟨k, i, e⟩ := IntK.exists_nearest z
  have price := s.price_send i (z := z) (Price.one.of_abs_le (by rw [abs_one]; karith [e]))
  have hol : Hol (fun q => s.send z q - k) (disc s.b q) :=
    ((s.freeze s.send_strip z).hol q).sub (Hol.const _)
  have b := hol.high_sub_disc (fun q _ => price q)
    (d.mono (by karith [s.b_pos])) mem_disc_self d
  rw [sub_sub_sub_cancel_right] at b
  exact b.mono (by karith [s.tip_box])

theorem send_theta (l : s.Lit q) (z) :
    s.send z q = z + s.theta (launch q) - s.theta (launch (s.leave z q)) := by
  rw [send, Wing.send, (s.rich _).diagram.drift l, ← add_sub_assoc]

/-! ## Retargeting poses -/

open Ribbon (Pos)

abbrev axis (x : Pos) := x.2.1
abbrev flat (x : Pos) : Q := (x.1, x.2.2)
abbrev clk (x : Pos) := slot s.e s.w x.1 x.2.1 x.2.2
abbrev seat (x : Pos) := s.enter (axis x) (flat x)
abbrev target (x : Pos) := s.leave s.z (s.seat x)
abbrev turn (x : Pos) := s.spin (s.target x) (s.clk x)

variable {u u' : Pos}

theorem turn_send (l : s.Lit (flat u)) :
    s.turn u = s.send (axis u) (s.seat u) - s.send s.z (s.seat u) := by
  have e : s.Lit (s.seat u) := (s.lit_enter ..).mpr l
  change _ + s.sign*(s.sign*(axis u - s.theta (launch (flat u)))) - s.z = _
  rw [← mul_assoc, s.sign_sq, one_mul, s.send_theta e, s.send_theta e,
    show s.leave (axis u) (s.seat u) = flat u from s.leave_enter ..]
  karith

theorem target_lit : s.Lit (s.target u) ↔ s.Lit (flat u) :=
  (s.lit_leave ..).trans (s.lit_enter ..)

theorem target_Y : s.Y (s.target u) = s.hit (axis u) (flat u) :=
  congrArg s.pos (s.enter_leave ..)

theorem target_lifts : Lifts s.target :=
  (s.freeze s.leave_strip s.z).lifts.comp
    (s.enter_strip.lifts.comp
      (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd))
      (fun _ _ => trivial)) (fun _ _ => trivial)

theorem clk_lifts : Lifts s.clk :=
  (LiftsOn.const _).mul (LiftsOn.id.snd.fst.sub
    (s.theta_width.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd.fst)
      (fun _ _ => trivial)))

abbrev packet (r) (u) := Ribbon.packet s.f r s.u u

theorem flat_pocket (e : s.Range r) (h : u' ∈ s.packet r u) :
    flat u' ∈ s.pocket r (flat u) :=
  ⟨(h.v.mono (by karith [e.1, s.b_pos])).pair h.a, h.v.pair h.x⟩

theorem seat_high (e : s.Range r) (h : u' ∈ s.packet r u) :
    High (r/2) (s.seat u' - s.seat u) :=
  have n (u) : High (r/2) (s.seat u - flat u) :=
    (s.enter_near ..).mono (by karith [e.1, e.2, s.b_pos])
  (n u').sub_trans ((s.flat_pocket e h).1.sub_trans (n u).sub_symm)

private theorem target_near (l : s.Lit (flat u)) :
    High (s.P - 3*s.b) (s.pos (s.target u) - s.pos (flat u)) :=
  have d : High (s.P - 2*s.b) (s.target u - flat u) :=
    (s.leave_near ..).sub_trans (s.enter_near ..)
  (s.motion l (by karith [s.wide]) d).2.1.mono (by karith)

theorem target_pocket (e : s.Range r) (l : s.Lit (flat u)) (h : u' ∈ s.packet r u) :
    s.target u' ∈ s.pocket r (s.target u) :=
  have k := s.flat_pocket e h
  have v : r ≤ s.P - 3*s.b := by karith [e.1, e.2, s.b_pos]
  ⟨s.leave_high _ (by karith [e.1, s.b_pos]) (s.seat_high e h),
    ((s.target_near (s.pocket_lit e l k)).mono v).sub_trans
      (k.2.sub_trans ((s.target_near l).mono v).sub_symm)⟩

theorem turn_high (e : s.Range r) (l : s.Lit (flat u)) (h : u' ∈ s.packet r u) :
    High s.tip (s.turn u' - s.turn u) := by
  have d := (s.seat_high e h).mono (show 2*s.b ≤ r/2 by karith [e.1])
  rw [s.turn_send (s.pocket_lit e l (s.flat_pocket e h)), s.turn_send l,
    sub_sub_sub_comm]
  exact (s.send_high d h.lam).sub (s.send_high d (highSelf _))

theorem target_hol (e : s.Range r) (u) : Hol s.target (s.packet r u) := by
  have v : s.b ≤ r/2 := by karith [e.1, s.b_pos]
  have a : Hol s.seat (s.packet r u) :=
    (s.enter_strip.hol (axis u) (flat u)).comp
      (Hol.id.snd.fst.pair (Hol.id.fst.pair Hol.id.snd.snd))
      (fun _ h => ⟨h.lam.mono (by karith [s.tip_box]), (s.flat_pocket e h).1.mono v⟩)
  exact ((s.freeze s.leave_strip s.z).hol (s.seat u)).comp a
    (fun _ h => (s.seat_high e h).mono v)

theorem spin_width : UniformZ s.b (fun x : K × Q => s.spin x.2 x.1) := by
  have a : UniformZ s.b (fun x : K × Q => launch x.2) :=
    UniformZ.id.snd.fst.pair UniformZ.id.snd.snd.fst
  have h := s.theta_width.comp a (fun _ _ h => launch_high (High.snd h))
  have c := h.add' ((UniformZ.const s.sign).smul UniformZ.id.fst)
  exact c.sub' (UniformZ.const s.z)

theorem turn_hol (e : s.Range r) (l : s.Lit (flat u)) :
    Hol s.turn (s.packet r u) := by
  -- Can't use spin_width directly: clock can vary wildly.
  have v : s.b ≤ r/2 := by karith [e.1, s.b_pos]
  have projector : Hol (fun x => launch (flat x)) (s.packet r u) :=
    Hol.id.fst.pair Hol.id.snd.snd.fst
  have c := (s.theta_width.hol (launch (flat u))).comp projector
    (fun _ h => launch_high ((s.flat_pocket e h).1.mono v))
  have clk : Hol s.clk (s.packet r u) := (Hol.const s.sign).mul (Hol.id.snd.fst.sub c)
  have t := s.target_hol e u
  have projector' : Hol (fun x => launch (s.target x)) (s.packet r u) :=
    t.fst.pair t.snd.fst
  have a := (s.theta_width.hol (launch (s.target u))).comp projector'
    (fun _ h => launch_high ((s.target_pocket e l h).1.mono v))
  exact (a.add ((Hol.const s.sign).mul clk)).sub (Hol.const s.z)

/-! ## Realizing support -/

theorem recv_send (z q) : s.recv (s.send z q) q = z :=
  (s.rich _).diagram.recv_send ..

theorem send_recv (z q) : s.send (s.recv z q) q = z :=
  (s.rich _).diagram.send_recv ..

def Thin (q : Q) (t : K) :=
  s.g.tiled = true → ∃ k, IntK k ∧ High s.tail (s.spin q t - k)

private theorem thin_slit (h : s.Thin q t) {b : Q}
    (e : s.send z b - s.send s.z b = s.spin q t) : s.slit z = 1 := by
  cases u : s.g.tiled
  · exact s.slit_untiled u z
  obtain ⟨k, i, d⟩ := h u
  rw [← e, sub_sub, ← s.send_period i] at d
  have a := s.recv_high b d
  rw [s.recv_send, s.recv_send, add_comm s.z k, ← sub_sub] at a
  have r : IntK (z-(z-k)) := by rwa [sub_sub_cancel]
  rw [s.slit_int r]
  exact s.slit_one (a.mono (by unfold tail; karith [s.tip_box]))

abbrev Spot (light canvas : K) (x : Z) (t : K) :=
  s.spool.Spot s.e s.w light canvas x.1 t x.2

theorem spot {f c : K} (l : s.Lit q) (h : s.Thin q t)
    (g : f + 1/1000 ≤ s.glow (launch q)) (a : c + 1/1000 ≤ s.canvas q) :
    s.Spot f c (s.Y q) t := by
  let b := s.enter s.z q
  let z := s.recv (s.theta (launch b) + s.sign*t) b
  let p := s.leave z b
  have lb : s.Lit b := (s.lit_enter ..).mpr l
  have ez : s.send z b = s.theta (launch b) + s.sign*t := s.send_recv ..
  have leaf : s.theta (launch p) + s.sign*t = z := by
    rw [s.send_theta lb] at ez
    karith [ez]
  have slit : s.slit z = 1 := s.thin_slit h (b := b) (by
    rw [ez, s.send_theta lb, show s.leave s.z b = q from s.leave_enter ..]
    unfold spin
    karith)
  have d : High (s.P - 2*s.b) (p-q) :=
    (s.leave_near ..).sub_trans (s.enter_near ..)
  refine ⟨z, p.2, ⟨(s.lit_leave ..).mpr lb, leaf, ?_⟩, ?_, ?_⟩
  · have y : s.hit z p = s.Y q :=
      congrArg s.pos (s.enter_leave z b)
    exact congrArg Prod.snd y
  · change f ≤ s.slit z * s.glow (launch p)
    rw [slit, one_mul]
    karith [g, s.glow_ok.drift ((launch_high d).mono (by karith [s.wide]))]
  · change c ≤ s.canvas p
    karith [a, s.canvas_ok.drift (d.mono (by karith [s.wide]))]

/-! ## Building beats

Beat expressions are in fixed-offset coordinates. We ask for sharp width
when evaluated even in moving-offset coordinates (`wrap`). Rotation of
published expressions uses `Ready.jump` separately; the beat laws
themselves don't need rotational symmetry.
-/

def wrap (F : K × Q → A) (x : Pos) :=
  F (s.clk x, s.target x)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

structure Beat (r : ℝ) (c : K) (F : K × Q → A) : Prop where
  reg : UniformZ (2*s.P - s.b) F
  woven : Ribbon.Woven s.f r s.u (s.wrap F)
  ready (t : K) : s.Ready (fun q => F (t, q))
  periodic {t t' : K} : IntK (t-t') → ∀ q, F (t, q) = F (t', q)
  plain : s.g.tiled = false → ∀ t t' q, F (t, q) = F (t', q)
  support {q : Q} {t : K} : F (t, q) ≠ 0 → s.Spot 0.9 c (s.Y q) t

theorem Ready.add {s : Station} {F G : Q → A} (h : s.Ready F) (g : s.Ready G) :
    s.Ready (fun q => F q + G q) where
  flash {q} n := by
    by_cases x : F q = 0
    · rw [x, zero_add] at n; exact g.flash n
    · exact h.flash x
  deck l := by rw [h.deck l, g.deck l]

variable {c : K}

namespace Beat
variable {s} {F G : K × Q → A}

theorem add (f : s.Beat r c F) (g : s.Beat r c G) :
    s.Beat r c (fun x => F x + G x) where
  reg := f.reg.add' g.reg
  woven := f.woven.add g.woven
  ready t := (f.ready t).add (g.ready t)
  periodic h q := by rw [f.periodic h, g.periodic h]
  plain u t t' q := by rw [f.plain u t t', g.plain u t t']
  support {q t} n := by
    by_cases x : F (t, q) = 0
    · rw [x, zero_add] at n; exact g.support n
    · exact f.support x

theorem post_reg (h : s.Beat r c F) : UniformZ (2*s.P) (s.post F) :=
  s.post_width h.reg (by karith [s.wide]) h.ready

theorem post_support (h : s.Beat r c F) (n : s.post F (t, x) ≠ 0) :
    s.Spot 0.9 c x t := by
  obtain ⟨q, _, rfl, e⟩ := (h.ready t).find_Y n
  exact h.support (fun g => n (e.trans g))

theorem post_periodic (h : s.Beat r c F) {t'} (e : IntK (t-t')) (x) :
    s.post F (t, x) = s.post F (t', x) :=
  congrArg (s.publish · x) (funext (h.periodic e))

theorem post_plain (h : s.Beat r c F) (e : s.g.tiled = false) (t t' x) :
    s.post F (t, x) = s.post F (t', x) :=
  congrArg (s.publish · x) (funext (h.plain e t t'))

theorem wrap_eq (h : s.Beat r c F) (l : s.Lit (flat u)) :
    s.wrap F u = s.post F (s.clk u, s.hit (axis u) (flat u)) := by
  rw [← s.target_Y (u := u)]
  exact ((h.ready _).on_Y (s.target_lit.mpr l)).symm

theorem post_woven (h : s.Beat r c F) :
    WovenPull s.e s.w r s.u (fun v t x => s.post F (t, v, x)) :=
  ⟨_, h.woven, fun v z a l => h.wrap_eq (u := (v, z, a)) l⟩

end Beat

/-- Each term is built by multiplying a modulated spike with a
fixed coefficient. -/
def profile (g : K → K) (f : Q → A) (x : K × Q) :=
  g (s.spin x.2 x.1) • f x.2

theorem spin_jump (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') (k) :
    IntK (s.spin (v', a') k - s.spin (v, a) k) := by
  rw [spin, spin, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
  exact ((s.latch j).paired l).patch.theta

variable {g : K → K} {f : Q → A}

theorem profile_on {x} (n : s.profile g f x ≠ 0) :
    g (s.spin x.2 x.1) ≠ 0 ∧ f x.2 ≠ 0 :=
  ⟨fun e => n (by rw [profile, e, zero_smul]), fun e => n (by rw [profile, e, smul_zero])⟩

private theorem spin_high {t'} (l : s.Lit q)
    (d : High (2*s.P-s.b) ((t', q') - (t, q))) :
    High s.tip (s.spin q' t' - s.spin q t) := by
  have m := s.motion l (by karith [s.wide]) d.snd
  rw [spin, spin, sub_sub_sub_cancel_right, add_sub_add_comm, ← mul_sub]
  exact (m.2.2.mono (by karith [s.wide, s.tip_box])).add
    ((s.sign_price.mul_high d.fst).mono (by karith [s.wide, s.tip_box]))

private theorem profile_reg (e : s.Range r) (b : s.Spike p g)
    (w : s.Fine r f) (h : ∀ q, f q ≠ 0 → s.Lit q) :
    UniformZ (2*s.P-s.b) (s.profile g f) := by
  have v : s.b ≤ 2*s.P - s.b := by karith [s.wide]
  refine ⟨(b.lifts.comp s.spin_width.lifts (fun _ _ => trivial)).smul
    (w.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)), ?_⟩
  rintro ⟨t, q⟩
  by_cases l : s.Lit q
  · refine ((b.hol (s.spin q t)).comp ((s.spin_width.mono' v).hol _)
      (fun _ d => s.spin_high l d)).smul ?_
    refine ((w.width e h).hol q).comp Hol.id.snd ?_
    exact fun _ d => (High.snd d).mono (by karith [s.wide, e.2])
  · refine (Hol.const 0).congr (fun x d => Eq.symm (by_contra fun n => l ?_))
    exact s.light_stays (h _ (s.profile_on n).2) ((High.snd d).mono v).sub_symm

private theorem wrap_profile_hol (e : s.Range r) (b : s.Spike p g)
    (w : s.Fine r f) (h : ∀ q, f q ≠ 0 → s.Lit q) (u) :
    Hol (s.wrap (s.profile g f)) (s.packet r u) := by
  by_cases l : s.Lit (flat u)
  · have a := (b.hol _).comp (s.turn_hol e l) (fun _ d => s.turn_high e l d)
    have k := (w.hol _ (s.target_lit.mpr l)).comp (s.target_hol e u) (fun _ d => s.target_pocket e l d)
    exact a.smul k
  · refine (Hol.const 0).congr (fun y d => Eq.symm (by_contra fun n => l ?_))
    have m := s.target_lit.mp (h _ (s.profile_on n).2)
    exact s.light_stays m ((s.flat_pocket e d).1.sub_symm.mono (by karith [e.1, s.b_pos]))

theorem profile_beat (e : s.Range r) (b : s.Spike p g)
    (w : s.Fine r f) (h : s.Ready f)
    (bounds : ∀ q, f q ≠ 0 → 0.91 ≤ s.glow (launch q) ∧ c + 1/1000 ≤ s.canvas q) :
    s.Beat r c (s.profile g f) := by
  have l (q) (n : f q ≠ 0) := s.lit_flash (h.flash n)
  have rg := s.profile_reg e b w l
  refine ⟨rg, ⟨rg.lifts.comp (s.clk_lifts.pair s.target_lifts) (fun _ _ => trivial),
    fun u k => (s.wrap_profile_hol e b w l _ k.arc (fun _ d => k.near d))⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨fun n => h.flash (s.profile_on n).2, ?_⟩
    intro v a a' k
    change g (s.spin _ t) • f (v, a') = g (s.spin _ t) • f (v, a)
    rw [b.int (s.spin_jump .refl k t), h.deck k]
  · intro t t' i q
    have m : IntK (s.spin q t - s.spin q t') := by
      rw [spin, spin, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, ← mul_sub]
      exact s.sign_int i
    exact congrArg (· • f q) (b.int m)
  · exact fun u _ _ q => congrArg (· • f q) (b.plain u _ _)
  · intro q t n
    obtain ⟨d, a⟩ := s.profile_on n
    obtain ⟨x, y⟩ := bounds q a
    exact s.spot (l q a) (fun u => b.narrow u _ d) (by karith [x]) y

/-! ## A key for tighter workspace -/

abbrev litFee := 1e8*s.B
abbrev hold := 10*s.litFee

theorem lit_box : 0 < s.b ∧ 2*s.b < s.litFee ∧ 1e6*s.B ≤ s.litFee ∧
    2*s.litFee < s.hold ∧ 100*s.hold < s.fee := by
  unfold hold litFee
  obtain ⟨a, b, c, _⟩ := s.scales
  exact ⟨a, by karith [a, b], by karith [a, b], by karith [a, b], by karith [a, b, c]⟩

def key (q : Q) :=
  ramp 0.94 0.98 (s.glow (launch q)) * ramp 0.86 0.89 (s.canvas q)

theorem key_ok : Mask s.litFee s.key :=
  (s.glow_ok.onLaunch.fade (by karith [])).mul
    ((s.canvas_ok.mono (by karith [s.coarse])).fade (by karith []))

theorem key_on (n : s.key q ≠ 0) :
    0.94 ≤ s.glow (launch q) ∧ 0.86 ≤ s.canvas q :=
  ⟨(lt_of_ramp (left_ne_zero_of_mul n) (by karith [])).le,
   (lt_of_ramp (right_ne_zero_of_mul n) (by karith [])).le⟩

theorem key_one (g : 0.98 ≤ s.glow (launch q)) (c : 0.89 ≤ s.canvas q) : s.key q = 1 := by
  rw [key, ramp_eq_one (by karith []) g, ramp_eq_one (by karith []) c, one_mul]

theorem key_thru (l : s.Lit q) (h : s.Y q ∈ s.set.thru s.w) : s.key q = 1 :=
  have ⟨g, c⟩ := s.through_Y l h
  s.key_one (by karith [g]) (by karith [c])

theorem key_shine (n : s.key q ≠ 0) : 0.92 ≤ s.shine (launch q) :=
  s.glow_shine (by karith [(s.key_on n).1])

theorem key_flash (n : s.key q ≠ 0) : s.Flash q :=
  ⟨le_trans (by karith []) (s.key_shine n), le_trans (by karith []) (s.key_on n).2⟩

theorem key_jump (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') :
    s.key (v', a') = s.key (v, a) := by
  have e : s.canvas (v', a') = s.canvas (v, a) := ((s.latch j).paired l).patch.canvas
  rw [key, key, launch, launch]
  dsimp only
  rw [s.glow_jumps j l, e]

theorem key_ready : s.Ready s.key :=
  ⟨fun n => s.key_flash n, fun l => s.key_jump .refl l⟩

def cut (q : Q) := ramp 0.1 0.2 (s.key q)

theorem cut_ok : Mask s.litFee s.cut := s.key_ok.fade (by karith [])

theorem cut_key (n : s.cut q ≠ 0) : 0.1 ≤ s.key q := (lt_of_ramp n (by karith [])).le
theorem cut_on (n : s.cut q ≠ 0) : s.key q ≠ 0 := by karith [s.cut_key n]
theorem cut_one (k : 0.2 ≤ s.key q) : s.cut q = 1 := ramp_eq_one (by karith []) k
theorem cut_flash (n : s.cut q ≠ 0) : s.Flash q := s.key_flash (s.cut_on n)

theorem cut_jump (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') :
    s.cut (v', a') = s.cut (v, a) :=
  congrArg (ramp _ _) (s.key_jump j l)

theorem cut_ready : s.Ready s.cut :=
  ⟨fun n => s.cut_flash n, fun l => s.cut_jump .refl l⟩

/-! ## Optics: launch -/

abbrev grant := s.publish s.key

/-- Optical launch. -/
def emit (x : Z) :=
  ramp 0.5 0.9 (s.grant x) * ramp 0.02 0.03 (1 - s.r.waste x)

theorem grant_ok : Mask s.hold s.grant :=
  ⟨s.key_ready.width (s.key_ok.toUniformZ.mono' (by karith [s.lit_box])) (by karith [s.lit_box]),
   fun x => by
    by_cases n : s.grant x = 0
    · rw [n]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨q, _, _, e⟩ := s.key_ready.find_Y n
      change s.grant x = _ at e
      exact e.symm ▸ s.key_ok.mem q⟩

theorem emit_ok : Mask s.hold s.emit :=
  (s.grant_ok.fade (by karith [])).mul
    ((s.waste_ok.complement.mono (by karith [s.lit_box])).fade (by karith []))

theorem emit_jump (j : s.e.group.Jump v v' t z) (x) :
    s.emit (v', (Iso.az t z).pos x) = s.emit (v, x) := by
  have h : s.grant (v', (Iso.az t z).pos x) = s.grant (v, x) :=
    s.key_ready.jump j id rfl (fun _ _ => s.key_jump j) x
  rw [emit, emit, h, s.manifest.ok.jumps j]

theorem emit_one (h : x ∈ s.set.thru s.w) (b : s.r.waste x ≤ 0.97) :
    s.emit x = 1 := by
  have g : s.grant x = 1 := by
    obtain ⟨q, l, rfl⟩ := s.lift_Y h
    exact (s.key_ready.on_Y l).trans (s.key_thru l h)
  rw [emit, ramp_eq_one (by karith []) (by karith [g]),
    ramp_eq_one (by karith []) (by karith [b]), one_mul]

def Open (x : Z) := 0.2 ≤ s.grant x ∧ s.r.waste x < 0.99

theorem emit_open_near (n : s.emit x ≠ 0) (d : High s.hold (x'-x)) : s.Open x' := by
  have g := lt_of_ramp (left_ne_zero_of_mul n) (by karith [])
  have b := lt_of_ramp (right_ne_zero_of_mul n) (by karith [])
  exact ⟨by karith [g, s.grant_ok.drift d],
    by karith [b, s.waste_ok.drift (d.mono (by karith [s.lit_box]))]⟩

theorem emit_open (n : s.emit x ≠ 0) : s.Open x := s.emit_open_near n (highSelf _)

theorem open_pad (h : s.Open x) : Bright (s.pad x) :=
  s.pad_publish (show s.grant x ≠ 0 by karith [h.1])

theorem open_cut (l : s.Lit q) (h : s.Open (s.Y q)) : s.cut q = 1 :=
  s.cut_one (h.1.trans_eq (s.key_ready.on_Y l))

/-! ## Optics: window -/

abbrev wOpt := width s.e s.i 0.10

theorem step_box : 0 < s.step ∧ s.step ≤ s.b := ⟨by karith [s.tiny], s.tiny.2.2.2.2⟩

theorem wOpt_bd : s.R ≤ s.wOpt ∧ s.wOpt < 2*s.R := by
  change s.R ≤ s.R + 0.10*s.step ∧ s.R + 0.10*s.step < 2*s.R
  exact ⟨by karith [s.step_box], by karith [s.step_box, s.wide]⟩

theorem main_box : 0 < s.hold ∧ s.hold < s.fee ∧ s.fee < s.wOpt ∧
    s.wOpt < s.room ∧ s.room < s.P/1024 := by
  have h := s.lit_box
  obtain ⟨_, _, _, r, b, c, _⟩ := s.scales
  have e : 0 < s.fee := by karith [h]
  exact ⟨by karith [h], by karith [h], by karith [r, e, s.wOpt_bd],
    by karith [r, e, b, s.wOpt_bd], by karith [r, e, b, c]⟩

theorem tip_fee : 0 < s.tip ∧ 2*s.tip < s.fee :=
  ⟨s.tip_pos, by karith [s.tip_box, s.lit_box]⟩

abbrev train := s.profile s.beta s.cut

theorem train_beat : s.Beat s.wOpt 0.85 s.train := by
  refine s.profile_beat ⟨?_, by karith [s.main_box]⟩ s.spike
    (s.fine_of_width s.cut_ok.toUniformZ (by karith [s.main_box, s.lit_box])) s.cut_ready ?_
  · karith [s.wOpt_bd, s.wide]
  · intro q n
    have w := s.key_on (s.cut_on n)
    exact ⟨by karith [w], by karith [w]⟩

def pane : K × Z → K := if s.g.tiled then s.post s.train else 1

/-- Optical tile-clock window. -/
abbrev win (v : K) : Tone.Window := fun ux => s.pane (ux.1 0, v, ux.2)

theorem win_jump (j : s.e.group.Jump v v' t z) (u x) :
    s.win v' (u, (Iso.az t z).pos x) = s.win v (u, x) := by
  unfold win pane
  split
  · refine (s.train_beat.ready _).jump j id rfl ?_ x
    intro a a' l
    change s.beta (s.spin _ (u 0)) * s.cut _ = s.beta (s.spin _ (u 0)) * s.cut _
    rw [s.spike.int (s.spin_jump j l (u 0)), s.cut_jump j l]
  · rfl

theorem win_periodic (v x) : PeriodicZ (fun u => s.win v (u, x)) := by
  intro u z i
  dsimp only [win]
  unfold pane
  split
  · refine s.train_beat.post_periodic ?_ _
    rw [Pi.add_apply, add_sub_cancel_left]
    exact cartInt_k.mp (cartInt_pi.mp i 0)
  · rfl

theorem win_plain (e : s.g.tiled = false) : s.win = 1 := by
  funext v x
  rw [win, pane, ite_eq_right (by simp [e])]
  rfl

theorem win_woven : WovenPull s.e s.w s.wOpt s.u (fun v t x => s.win v (fun _ => t, x)) := by
  unfold win pane
  by_cases e : s.g.tiled = true
  · rw [ite_eq_left e]; exact s.train_beat.post_woven
  · rw [ite_eq_right e]; exact ⟨_, .const 1, fun _ _ _ _ => rfl⟩

theorem panel_width : UniformZ (2*s.P) s.pane := by
  unfold pane
  split
  · exact s.train_beat.post_reg
  · exact UniformZ.const _

theorem win_width : UniformZ (2*s.P) (Function.uncurry s.win) :=
  s.panel_width.comp ((UniformZ.id.snd.fst.apply 0).pair
    (UniformZ.id.fst.pair UniformZ.id.snd.snd))
    (fun _ _ d => ((High.snd d).fst.apply 0).pair ((High.fst d).pair (High.snd d).snd))

private theorem post_price (t x) : Price (-s.tip) (s.post s.train (t, x)) := by
  by_cases h : s.post s.train (t, x) = 0
  · rw [h]; exact Price.zero
  obtain ⟨q, _, _, e⟩ := (s.train_beat.ready t).find_Y h
  change s.post s.train (t, x) = s.beta _ * s.cut q at e
  rw [e]
  exact ((s.spike.price _).mul (s.cut_ok.price q)).mono (by karith)

theorem win_price (v u x) : Price (-s.fee) (s.win v (u, x)) := by
  rw [win, pane]
  split
  · exact (s.post_price ..).mono (by karith [s.tip_fee])
  · exact Price.one.mono (by karith [s.tip_fee])

theorem post_open (l : s.Lit q) (h : s.Open (s.Y q)) (t) :
    s.post s.train (t, s.Y q) = s.beta (s.spin q t) := by
  refine ((s.train_beat.ready t).on_Y l).trans ?_
  change s.beta _ * s.cut q = _
  rw [s.open_cut l h, mul_one]

theorem pane_open (h : s.Open x) (t) : s.pane (t, x) = s.post s.train (t, x) := by
  unfold pane
  split
  · rfl
  · rename_i e
    obtain ⟨j, r⟩ := s.sees (s.open_pad h)
    obtain ⟨l, b⟩ := s.sees_inverse r
    have g := s.post_open l (b.symm ▸ h) t
    rw [b, s.beta_one (Bool.eq_false_iff.mpr e)] at g
    exact g.symm

theorem pane_branch {j} (b : s.Sees j x) (h : s.Open x) (t) :
    s.pane (t, x) = s.beta (s.spin (s.pull j x) t) := by
  obtain ⟨l, e⟩ := s.sees_inverse b
  have g := s.post_open l (e.symm ▸ h) t
  rw [e] at g
  exact (s.pane_open h t).trans g

variable {y : K4}

theorem win_support (h : s.Open (v, y)) {u} (n : s.win v (u, y) ≠ 0) :
    s.Spot 0.9 0.85 (v, y) (u 0) := by
  change s.pane _ ≠ 0 at n
  rw [s.pane_open h] at n
  exact s.train_beat.post_support n

theorem win_mean (h : s.Open (v, y)) : Clock.mean (s.win v) y = 1 := by
  obtain ⟨j, b⟩ := s.sees (s.open_pad h)
  rw [Clock.mean]
  refine Eq.trans ?_ ((s.spike.spin_avg (s.pull j (v, y))).trans s.beta_avg)
  exact integralZ_congr fun _ _ => s.pane_branch b h _

theorem win_noise (h : s.Open (v, y)) :
    Clock.mean ((s.win v - 1)^2) y = s.noise := by
  obtain ⟨j, b⟩ := s.sees (s.open_pad h)
  rw [Clock.mean]
  refine Eq.trans ?_ (s.noise_eq (s.pull j (v, y)))
  refine integralZ_congr fun t _ => ?_
  change (s.pane _ - 1)^2 = _
  rw [s.pane_branch b h]

theorem P_crude : 2*s.P ≤ Tone.crude s.e.y := by
  rw [show s.P = s.e.y.pen s.w.1 20000 from rfl]
  unfold Tone.crude
  yearprice []

theorem win_budget (v y) : Tone.Budget (Tone.crude s.e.y) (-s.fee)
    (Set.univ ×ˢ disc s.room y) (s.win v) := by
  have w : UniformZ (2*s.P) (s.win v) :=
    s.win_width.comp ((UniformZ.const v).pair UniformZ.id) (fun _ _ h => (highSelf _).pair h)
  exact ⟨⟨w.lifts.mono (Set.subset_univ _), fun _ _ => (w.mono' s.P_crude).hol _⟩,
    fun _ _ => s.win_price ..⟩

/-! ## Dephased window

One can cancel the large pose phase by subtracting the local mast phase
from the clock argument. On an open set what remains is just a spike
translated by the send offset.
-/

theorem freq_one : s.g.Freq 1 :=
  ⟨IntK.one, Price.one.mono (by karith [s.valid.cap_nonneg])⟩

abbrev tilePhase (x : Z) (k : K) :=
  (s.mast x.1).tile 1 x.2 = KC.wave k

private theorem theta_mod {k} (e : s.g.tiled = true)
    (l : s.Lit q) (w : s.tilePhase (s.pos q) k) :
    IntK (s.theta (launch q) - s.sign*k) := by
  have t := (s.md q.1).tile s.w.2 e l s.freq_one
  rw [one_mul] at t
  have i : IntK (s.sign * s.theta (launch q) - k) :=
    KC.wave_eq_wave_iff.mp (t.symm.trans w)
  have f := s.sign_int i
  rwa [mul_sub, ← mul_assoc, s.sign_sq, one_mul] at f

def offset (j) (x) := s.send s.z (s.back j x)

variable {j : Branch}

theorem dephase {k} (e : s.g.tiled = true)
    (b : s.Sees j x) (h : s.Open x) (w : s.tilePhase x k) (t) :
    s.pane (t-k, x) = s.beta (s.sign*t - s.offset j x) := by
  obtain ⟨l, y⟩ := s.sees_inverse b
  have m : s.Lit (s.back j x) := (s.lit_leave ..).mp l
  have pos : s.pos (s.back j x) = x := by rwa [Y, hit, pull, s.enter_leave] at y
  rw [s.pane_branch b h]
  apply s.spike.int
  rw [offset, s.send_theta m]
  refine Eq.mpr (congrArg IntK ?_) (s.theta_mod e m (k := k) (pos.symm ▸ w))
  unfold spin
  karith

theorem osc_hol (b : s.Sees j x) (t : K) :
    Hol (fun x => s.beta (t - s.offset j x)) (disc s.hold x) := by
  have r : s.b ≤ s.hold := by karith [s.lit_box]
  have a : Hol (s.offset j) (disc s.hold x) :=
    ((s.freeze s.send_strip s.z).hol (s.back j x)).comp (((s.back_width j).mono' r).hol x)
      (fun _ d => (s.back_high b r d).mono (by karith [s.lit_box]))
  refine (s.spike.hol (t - s.offset j x)).comp ((Hol.const t).sub a) ?_
  intro y d
  change High s.tip ((t - s.offset j y) - (t - s.offset j x))
  rw [sub_sub_sub_cancel_left]
  exact (s.send_high ((s.back_high b r d).mono (by karith [s.lit_box])) (highSelf _)).sub_symm

/-- Emitting somewhere nearby. -/
def Warm (x : Z) := ∃ y, High s.hold (y-x) ∧ s.emit y ≠ 0

theorem warm_open_near (h : s.Warm x) (d : High s.hold (x'-x)) : s.Open x' :=
  have ⟨_, g, n⟩ := h
  s.emit_open_near n (d.sub_trans g.sub_symm)

theorem warm_open (h : s.Warm x) : s.Open x := s.warm_open_near h (highSelf _)

theorem window_fits (e : s.g.tiled = true) (h : s.Warm (v, y)) (φ : K4 → K)
    (phase : ∀ z ∈ disc (s.P/1024) y, s.tilePhase (v, z) (φ z)) :
    Tone.WindowFits s.e.y s.e.j y ⟨s.P, φ⟩ (s.win v) s.noise where
  budget := s.win_budget ..
  periodic _ _ := s.win_periodic _ _
  mean z d := s.win_mean (s.warm_open_near h
    ((highSelf _).pair (High.mono d (by karith [s.main_box]))))
  noise := s.win_noise (s.warm_open h)
  strip t := by
    obtain ⟨j, b⟩ := s.sees (s.open_pad (s.warm_open h))
    have lift : Set.MapsTo (fun z => (v, z)) (disc (s.P/1024) y) (disc s.hold (v, y)) :=
      fun _ d => (highSelf _).pair (High.mono d (by karith [s.main_box]))
    refine ((s.osc_hol b (s.sign*(t 0))).comp ((Hol.const v).pair Hol.id) lift).congr ?_
    intro z d
    have c := lift d
    have r := s.sees_disc b (High.mono c (by karith [s.lit_box]))
    exact (s.dephase e r (s.warm_open_near h c) (phase _ d) (t 0)).symm

end Station

namespace Station
open Stave (Bright)
open SlotAperture
variable (s : Station)

variable {v v' t z : K}

/-! ## Spatial block -/

abbrev e₄ (i : Fin 4) : K4 := Pi.single i 1
abbrev dt := e₄ 0

theorem unit_price (i) : Price 0 (e₄ i) := by
  intro j
  rw [e₄, Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem az_dt (t z) : (Iso.az t z).m *ᵥ dt = dt := by
  rw [Iso.m_az, Iso.azMat_mulVec]
  funext i
  fin_cases i <;> simp [dt, e₄]

abbrev spatial (i : Iso) : KMat 3 3 := Matrix.of fun j k => i.m j.succ k.succ

namespace Spatial
variable {i : Iso} (d : i.m *ᵥ dt = dt)
include d

theorem col (j) : i.m j 0 = dt j :=
  congrFun (by simpa only [dt, e₄, Matrix.mulVec_single_one] using d :
    i.m.col 0 = dt) j

theorem row (j) : i.m 0 j = dt j := by
  have e : i.mᵀ *ᵥ dt = dt :=
    calc
      _ = i.mᵀ *ᵥ (i.m *ᵥ dt) := by rw [d]
      _ = _ := by rw [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec]
  exact col (i := i.symm) e j

theorem orth : (spatial i)ᵀ * spatial i = 1 := by
  ext j k
  have e := Matrix.ext_iff.mpr i.orth j.succ k.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, row d k.succ] at e
  simpa [spatial, dt, e₄, Matrix.one_apply, Matrix.mul_apply] using e

theorem block (z) (P : KV 3) :
    i.m *ᵥ ktx z P = ktx z (spatial i *ᵥ P) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Matrix.mulVec, dotProduct, row d, dt, e₄, ktx, Pi.single_apply]
  | succ j =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, col d]
    simp [dt, e₄, ktx]
    rfl

theorem sphere {P} (h : P ∈ Tone.sphere) : spatial i *ᵥ P ∈ Tone.sphere := by
  change _ ⬝ᵥ _ = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, orth d, Matrix.one_mulVec]
  exact h

end Spatial

/-- Untiled cone divisor. -/
theorem time_denom {g : RM} (h : Healthy g) {p} (n : ExactPrice 0 p) (q : quadForm g p = 0) :
    Low 0 (p ⬝ᵥ (g⁻¹ *ᵥ dt)) := by
  have m : quadForm g dt = g⁻¹ 0 0 := by simp [quadForm, dt, e₄]
  have lo := (Tuning.Cone.clear h n (e := 0) (by rw [q]; exact High.zero)
    (unit_price 0) (m.trans_lt h.time_neg).le (show Low 0 (quadForm g dt) from
      m.symm ▸ h.time_low) (by karith)).1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm]
  exact lo.mono (by karith)

/-! ## Backdrop -/

abbrev Base := Tone.Base Unit
abbrev bg := backdrop s.e
abbrev here (x : Base) : Z := (x.1 (), x.2)
abbrev there (x : Z) : Base := (spectator x.1, x.2)

theorem here_high {p} {x y : Base} (d : High p (y-x)) : High p (here y - here x) :=
  (d.fst.apply ()).pair d.snd

theorem here_width {p} : UniformZ p here :=
  (UniformZ.id.fst.apply ()).pair UniformZ.id.snd

theorem here_comp {A A' : Type} [Arcs A] [Reps A A'] {F : Z → A} {p} (h : UniformZ p F) :
    UniformZ p (fun x => F (here x)) :=
  h.comp here_width (fun _ _ => here_high)

theorem dawn_bd : s.e.dawn ≤ s.B := by yearprice []

theorem fee_ge : s.B ≤ s.fee :=
  by karith [s.B_pos, s.lit_box]

theorem nom_width : UniformZ s.B (Function.uncurry s.nom) :=
  s.ok.nom.width.mono' s.dawn_bd

theorem bg_bounds : Tone.InBounds s.e.y s.e.j s.bg where
  healthy _ := s.ok.nom.healthy ..
  g := here_comp (s.nom_width.mono' s.fee_ge)
  map := (s.ok.map.mono' (s.dawn_bd.trans s.fee_ge)).comp UniformZ.id.snd
    (fun _ _ h => High.snd h)
  jac x := by
    intro i j
    exact ((s.ok.map_fee x.2 _ (unit_price j)).mono
      (neg_le_neg (s.dawn_bd.trans s.fee_ge))) i

theorem pos_at (i : Iso) (x) : HolAt i.pos x :=
  (HolAt.id.linear (Matrix.toLin' i.m)).add (HolAt.const _)

theorem pos_dif (i : Iso) (x w) : difZ i.pos x w = i.m *ᵥ w := by
  have h := HolAt.id (x := x)
  let m := Matrix.toLin' i.m
  have d := (h.linear m).difZ_add (HolAt.const i.a) w
  rw [h.difZ_linear, difZ_id, difZ_const, add_zero] at d
  exact d

theorem jac_apply (v x w) : s.bg.jac (v, x) *ᵥ w = difZ s.e.map x w := by
  let u := (s.ok.map.holAt x).difZLinear
  have e : s.bg.jac (v, x) = LinearMap.toMatrix' u := by
    ext i j
    rw [LinearMap.toMatrix'_apply]; rfl
  rw [e, LinearMap.toMatrix'_mulVec]; rfl

theorem jac_jump (j : s.e.group.Jump v v' t z) (x) :
    s.bg.jac (spectator v', (Iso.az t z).pos x) = s.bg.jac (spectator v, x) * (Iso.az t z).mᵀ := by
  let i := Iso.az t z
  let k : K4 := ![t, 0, 0, 0]
  have e : (fun x => s.e.map (i.pos x)) = fun x => s.e.map x + k :=
    funext (s.ok.map_jump j)
  refine Matrix.ext_of_mulVec_single (fun l => ?_)
  rw [← Matrix.mulVec_mulVec, s.jac_apply, s.jac_apply]
  have d := (s.ok.map.holAt _).difZ_comp (pos_at i x) (i.mᵀ *ᵥ e₄ l)
  rw [pos_dif, Matrix.mulVec_mulVec, i.orth', Matrix.one_mulVec, e,
    (s.ok.map.holAt _).difZ_add (HolAt.const k), difZ_const, add_zero] at d
  exact d.symm

/-! ## Tile speed

Use the normalized tile frequency multiplied by a cutoff. We want
both the price and the jump rule globally.
-/

abbrev flag (x : Z) := (s.stave x.1).sail.flag x.2
abbrev freq (x : Z) := (s.stave x.1).sail.freq x.2
abbrev factor (x : Z) := ramp 0.5 1 (s.flag x)

def wind : Z → K4 :=
  if s.g.tiled then fun x => s.factor x • (s.tau • s.freq x)
  else fun _ => dt

theorem tau_exact : ExactPrice s.P s.tau := s.cell.leaflet.knob _ _

theorem flag_ok : Mask s.b s.flag :=
  ⟨restrictV s.cell.quality.flag, fun x => (s.cell.legal x.1).sail.flag _⟩

theorem factor_ok : Mask s.b s.factor := s.flag_ok.fade (by karith [])

theorem factor_on {x} (n : s.factor x ≠ 0) : Bright (s.flag x) :=
  Bright.milli (le_trans (by karith []) (lt_of_ramp n (by karith [])).le)

theorem wind_width : UniformZ s.b s.wind := by
  unfold wind
  split
  · exact s.factor_ok.toUniformZ.smul
      ((UniformZ.const _).smul (restrictV s.cell.quality.freq))
  · exact UniformZ.const _

theorem wind_price (x) : Price (-s.b) (s.wind x) := by
  unfold wind
  split
  · dsimp only
    by_cases n : s.factor x = 0
    · rw [n, zero_smul]
      exact Price.zero
    · have p : Price (-s.P - s.b) (s.freq x) :=
        (s.cell.legal x.1).sail.freq (s.factor_on n)
      exact ((s.factor_ok.price _).smul (s.tau_exact.price.smul p)).mono (by karith)
  · exact (unit_price _).mono (by karith [s.b_pos])

theorem wind_jump (j : s.e.group.Jump v v' t z) (x) :
    s.wind (v', (Iso.az t z).pos x) = (Iso.az t z).m *ᵥ s.wind (v, x) := by
  unfold wind
  split
  · dsimp only
    have m := (s.cell.turns j).stave
    have g : s.flag (v', (Iso.az t z).pos x) = s.flag (v, x) := m.flag trivial
    rw [factor, g, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change s.factor (v, x) • _ = _
    by_cases n : s.factor (v, x) = 0
    · rw [n, zero_smul, zero_smul]
    · have f : s.freq (v', (Iso.az t z).pos x) = (1 : K) • ((Iso.az t z).m *ᵥ s.freq (v, x)) :=
        m.freq trivial (s.factor_on n)
      rw [f, one_smul]
  · exact (az_dt ..).symm

theorem aim200_le : s.e.y.aim s.e.j 200 ≤ s.R/2 := by
  unfold R radial
  yearprice []

theorem wind_drift {x y} (d : High s.wOpt (y-x)) :
    High (s.e.y.aim s.e.j 200) (s.wind y - s.wind x) :=
  ((s.wind_width.hol x).high_sub_disc (fun _ _ => s.wind_price _)
    (d.mono (by karith [s.wide, s.wOpt_bd])) mem_disc_self d).mono
    (s.aim200_le.trans (by karith [s.wide, s.wOpt_bd]))

theorem mark {x} (h : s.Open (v, x)) (e : s.g.tiled = true) : (s.mast v).mark x = 1 :=
  (s.md v).pad s.w.2 e (s.open_pad h)

variable {x : K4} {P : KV 3}

theorem flag_one (h : s.Open (v, x)) (e : s.g.tiled = true) : s.flag (v, x) = 1 :=
  (s.md v).flag (by rw [s.mark h e]; exact Stave.bright_one)

theorem wind_open (h : s.Open (v, x)) (e : s.g.tiled = true) :
    s.wind (v, x) = s.tau • s.freq (v, x) := by
  rw [wind, ite_eq_left e]
  rw [factor, ramp_eq_one (by karith []) (s.flag_one h e).ge, one_smul]

theorem mast_lamp (q : ((v, x), P) ∈ s.r.query)
    (h : s.Open (v, x)) (e : s.g.tiled = true) :
    Set.EqOn (s.glass v).χT (fun _ => 1) (disc s.room (x, ray s.e v x P)) :=
  s.lamp none (s.manifest.ok.ray_exact q)
    (s.manifest.tile s.w q e ((show (0.9 : K) ≤ 1 by karith []).trans_eq (s.mark h e).symm))

theorem two_b : 2*s.b ≤ s.fee := by karith [s.lit_box]

theorem speed (q : ((v, x), P) ∈ s.r.query)
    (h : s.Open (v, x)) :
    Low s.fee (ray s.e v x P ⬝ᵥ ((s.nom v x)⁻¹ *ᵥ s.wind (v, x))) := by
  have p := s.manifest.ok.ray_exact q
  by_cases e : s.g.tiled = true
  · rw [s.wind_open h e]
    have b : 1/4 ≤ s.flag (v, x) := by karith [s.flag_one h e]
    exact ((s.cell.deserves.test (spectator v)).low none _ _
      (p.low.mono s.b_pos.le) (ne_zero_of_eq_one (s.mast_lamp q h e mem_disc_self)) b).mono s.two_b
  · rw [wind, ite_eq_right e]
    exact (time_denom (s.ok.nom.healthy ..) p (s.manifest.ok.ray_quad q)).mono
      (by karith [s.two_b, s.b_pos])

/-! ### Pulse witness -/

theorem pitch_bounds :
    s.P ∈ Set.Icc (s.e.y.aim s.e.j 900000) (s.e.y.x * c 160) := by
  rw [show s.P = s.e.y.pen s.w.1 20000 from rfl]
  exact ⟨by yearprice [s.e.y.page_gap s.page_gt 900000 20000], by yearprice []⟩

theorem pulse_fits (h : s.Warm (v, x)) (e : s.g.tiled = true) (φ : K4 → K)
    (u : Hol φ (disc s.b x))
    (d : ∀ y ∈ disc s.b x, (∀ k, difZ φ y k = s.freq (v, y) ⬝ᵥ k) ∧
      ∀ k, s.g.Freq k → (s.mast v).tile k y = KC.wave (k * φ y)) :
    Tone.PulseFits s.e.y s.e.j x ⟨s.P, φ⟩ (fun y => s.wind (v, y)) ∧
    Tone.WindowFits s.e.y s.e.j x ⟨s.P, φ⟩ (s.win v) s.noise := by
  have a : s.b ≤ s.P/1024 := by karith [s.wide]
  refine ⟨⟨s.pitch_bounds, u.mono (fun _ r => High.mono r a), s.tau⁻¹, s.tau_exact.inv, ?_⟩,
    s.window_fits e h φ (fun y r => ?_)⟩
  · intro y r i
    change y ∈ disc (s.P/1024) x at r
    have g := s.warm_open_near h (x' := (v, y)) ((highSelf _).pair
      (High.mono r (by karith [s.main_box])))
    dsimp only
    rw [(d y (High.mono r a)).1, s.wind_open g e]
    simp [s.tau_exact.low.ne_zero]
  · have t := (d y (High.mono r a)).2 1 s.freq_one
    rw [one_mul] at t
    exact t

/-! ## Goals and optical conditions -/

abbrev ang := angular s.e.y s.e.j s.i.val
abbrev angleFee := s.ang + s.step/4

theorem angleFee_bd : s.ang ∈ Tone.shelf s.e.y s.e.j ∧
    s.angleFee ∈ Tone.shelf s.e.y s.e.j := by
  unfold angleFee ang angular
  exact ⟨⟨by yearprice [], by yearprice [s.index]⟩,
         ⟨by yearprice [], by yearprice [s.index]⟩⟩

theorem width_bd :
    s.wOpt ∈ Set.Icc (s.e.y.aim s.e.j 150000) (2 * s.e.y.aim s.e.j 150000) := by
  unfold wOpt width radial
  exact ⟨by yearprice [], by yearprice [s.index]⟩

def order (σ : Z → K) (D : Goal) : Tone.Demand Unit where
  toBackdrop := s.bg
  d := s.d
  w := s.wOpt
  a := s.ang
  η x := s.emit (here x)
  u x := s.wind (here x)
  noise _ := s.noise
  goal q := σ (here q.1) * D (here q.1, q.2)

structure Weight (σ : Z → K) : Prop extends Mask s.wOpt σ where
  jump : ∀ ⦃v v' t z⦄, s.e.group.Jump v v' t z →
    ∀ x, σ (v', (Iso.az t z).pos x) = σ (v, x)
  support (x : Z) : σ x ≠ 0 → x ∈ s.set.thru s.w

theorem weight {σ} (h : s.set.Partition σ) : s.Weight (σ s.w) where
  toUniformZ := (h.uniform s.w).mono' (by rw [s.route.b]; karith [s.wide, s.wOpt_bd])
  mem := h.range s.w
  support := h.support s.w
  jump := by
    have p := h.per s.w
    unfold Cover.Problem.Per at p
    rw [s.route.lattice] at p
    exact p

variable {D : Goal} {σ : Z → K}

theorem jac_halo {x} (h : x ∈ (s.order σ D).halo) :
    (s.bg.jac x).det ≠ 0 ∧ Price (-s.fee) (s.bg.jac x)⁻¹ := by
  obtain ⟨y, d, n⟩ := h
  change High s.wOpt (y - x) at d
  have g := s.emit_open_near n ((here_high d.sub_symm).mono (by karith [s.main_box]))
  obtain ⟨f, p⟩ := s.manifest.jac g.2
  exact ⟨f, p.mono (neg_le_neg s.fee_ge)⟩

theorem live (h : Tone.Live s.e.y s.e.j (s.order σ D) (spectator v) x) :
    s.Warm (v, x) :=
  have ⟨y, d, n⟩ := h
  ⟨(v, y), (highSelf _).pair (High.mono d (by karith [s.main_box])), n⟩

theorem η_reg : UniformZ s.wOpt (s.order σ D).η :=
  here_comp (s.emit_ok.toUniformZ.mono' (by karith [s.main_box]))

theorem u_reg : UniformZ s.wOpt (s.order σ D).u :=
  here_comp (s.wind_width.mono' (by karith [s.wide, s.wOpt_bd]))

theorem eligible (f : D.Fit s.r s.e s.i s.d) (m : s.Weight σ) :
    Tone.Eligible s.e.y s.e.j s.angleFee (s.order σ D) where
  backdrop := s.bg_bounds
  angle := s.angleFee_bd.1
  aperture := s.angleFee_bd.2
  gap := ⟨show s.ang + s.step/8 ≤ s.ang + s.step/4 by karith [s.step_box], le_rfl⟩
  width := s.width_bd
  launch := s.η_reg
  launch_price _ := (s.emit_ok.price _).mono (by karith [s.tip_fee])
  jac_reg _ h := (s.jac_halo h).1
  jac_inv _ h := (s.jac_halo h).2
  u_lifts := s.u_reg.lifts.mono (Set.subset_univ _)
  u_hol _ _ := s.u_reg.hol _
  u_price _ _ := (s.wind_price _).mono (by karith [s.lit_box])
  u_drift _ _ _ d := s.wind_drift (here_high d)
  noise_lifts := LiftsOn.const _
  noise_hol _ _ := Hol.const _
  noise_price _ _ := s.noise_price.mono (by karith [s.tip_fee])
  goal_lifts := by
    have b := (here_comp m.toUniformZ).lifts
    let W := Set.univ (α := Base) ×ˢ Tone.sphere
    have g : LiftsOn (fun q => (here q.1, q.2)) W :=
      (LiftsOn.id.fst.fst.apply () |>.pair LiftsOn.id.fst.snd).pair LiftsOn.id.snd
    exact (b.comp LiftsOn.id.fst (fun _ _ => trivial)).mul
      (f.lifts.comp g (fun _ h => ⟨trivial, h.2⟩))
  goal_hol x P p := by
    have b := (here_comp m.toUniformZ).hol x
    let W := disc s.wOpt x ×ˢ (disc s.ang P ∩ Tone.sphere)
    have g : Hol (fun q => (here q.1, q.2)) W :=
      (Hol.id.fst.fst.apply () |>.pair Hol.id.fst.snd).pair Hol.id.snd
    exact (b.comp Hol.id.fst (fun _ h => h.1)).mul
      ((f.hol (here x) P p).comp g (fun _ h => ⟨here_high h.1, h.2⟩))
  goal_price x P p :=
    ((m.toMask.price _).mul (f.price _ P p)).mono (by simp [order])
  needs x P p n := by
    change σ (here x) * D _ ≠ 0 at n
    exact s.emit_one (m.support _ (left_ne_zero_of_mul n))
      (f.support _ P p (right_ne_zero_of_mul n)).2

theorem rotated (f : D.Fit s.r s.e s.i s.d) (m : s.Weight σ)
    (j : s.e.group.Jump v v' t z) (x) :
    (s.order σ D).Rotated (spectator v, x) (spectator v', (Iso.az t z).pos x)
      (Iso.az t z).m (spatial (Iso.az t z)) where
  ortho := (Iso.az t z).orth
  ortho_sp := Spatial.orth (az_dt t z)
  block := Spatial.block (az_dt t z)
  g := s.ok.nom.turns j x
  jac := s.jac_jump j x
  launch := s.emit_jump j x
  u := s.wind_jump j x
  noise := rfl
  goal P p :=
    congrArg₂ (· * ·) (m.jump j x)
      (f.jumps j x P _ p (Spatial.sphere (az_dt t z) p) (Spatial.block (az_dt t z) 0 P))

theorem order_query (q : ((v, x), P) ∈ s.r.query) (h : s.Warm (v, x)) :
    LitQuery s.e s.w (s.order σ D) s.win v x P where
  speed := s.speed q (s.warm_open h)
  mark := s.mark (s.warm_open h)
  lamp e _ d := s.mast_lamp q (s.warm_open h) e d
  pulse e := fun φ p => s.pulse_fits h e φ p.1 p.2

theorem optical (f : D.Fit s.r s.e s.i s.d) (m : s.Weight σ) :
    Optical s.r s.e s.i s.d s.w s.spool (s.order σ D) s.win where
  eligible := s.eligible f m
  bg := rfl
  d_eq := rfl
  w_eq := rfl
  a_eq := rfl
  rotated := fun _ _ _ _ j x => ⟨_, s.rotated f m j x⟩
  jumps := fun _ _ _ _ j => s.win_jump j
  periodic := s.win_periodic
  mean v x h := s.win_mean (s.emit_open (x := (v, x)) h)
  price := s.win_price
  uniform := s.win_width
  woven := s.win_woven
  support v _ x h := s.win_support (s.emit_open (x := (v, x)) h)
  untiled e := ⟨s.win_plain e, funext fun _ => s.noise_plain e⟩
  query q l := s.order_query q (s.live l)

end Station

theorem brush {r : Tray} {e : Venue} {i d} {D : Goal}
    (ok : e.OK) (h : Manifest r e) (f : D.Fit r e i d) :
    ∃ (F : e.Wings → Spool) (G : e.Wings → Tone.Demand Unit) (win : e.Wings → K → Tone.Window),
      (∀ w, (F w).Works r e w ∧ Optical r e i d w (F w) (G w) (win w)) ∧
      ∀ v x P, P ∈ Tone.sphere →
        ∑ w, (G w).goal ((spectator v, x), P) = D ((v, x), P) := by
  obtain ⟨p, χ, hp⟩ := h.route
  obtain ⟨σ, g⟩ := hp.coverage.cover
  let s (w) : Station := ⟨e, r, p, χ, w, i, d, ok, h, hp⟩
  refine ⟨fun w => (s w).spool, fun w => (s w).order (σ w) D, fun w => (s w).win,
    fun w => ⟨(s w).works, (s w).optical f ((s w).weight g)⟩, ?_⟩
  intro v x P hP
  change ∑ w, σ w (v, x) * D ((v, x), P) = _
  rw [← Finset.sum_mul]
  by_cases n : D ((v, x), P) = 0
  · rw [n, mul_zero]
  rw [g.sum _ (hp.need (f.support _ _ hP n).1), one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
