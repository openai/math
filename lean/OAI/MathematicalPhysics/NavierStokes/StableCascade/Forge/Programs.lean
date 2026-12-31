module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ForgeSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Workspace
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forge.Build.Stamp
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Restore
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Compiler

/-!
# Forge programming

Choose one output expression per Book. Use the synthesis theorem of
`ResponseSwitch` for the actual programmable expressions (knobs etc.).
Wire ordinary inputs and the copy paths literally. These copies include
backup digits, queue shifting and the forwarding of actuator outputs;
copy weights `copy` intentionally include each copy slot's *post* gain,
in addition to the stroke's `ink` factor.
-/

open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Forge.Build
open ResponseSwitch (Phase)
open MemoryGeometry LocalizedVorticity LocalizedVorticity.SDK Book PacketExpression
open scoped FastVector LocalizedVorticity.Finance

variable {d : MemoryGeometry.Dim}

variable {D : Deck d} {p : Phase}
  {A : Alf} {B : ResponseSwitch.Budget}

/-- Static budget for program construction. -/
structure Parts (B : ResponseSwitch.Budget)
    (D : Deck d) (p : Phase) : Prop where
  ready : ResponseSwitch.Ready d.toDim B
  fits : (ctx D p).family.Fits B.pages
  y : D.con.Y.size ≤ B.pages
  large : 2 ≤ (d.K : ℝ)
  capacity : 2 ≤ (d.K : ℝ) ^ 200

abbrev Signals (D : Deck d)
    (p : Phase) := Value (ctx D p).s
abbrev Cost (B : ResponseSwitch.Budget) (e : Expr (ctx D p) A) :=
  ResponseSwitch.OutCost (f := frame D p) (p := p) B e

/-- There's an affordable expression for this output Book. -/
def Request (B : ResponseSwitch.Budget) (Q : Readout D p) (A : Alf)
    (slot : A → d.Exit p) : Prop :=
  ∃ e : Expr (ctx D p) A, Cost B e ∧ ∀ {r : R D p} {σ b a},
    (wind r.voice).Safe B σ → Feeds B (goods Q r) b a →
    ∀ j, post r.voice (slot j) * e.eval r.voice.vox (r.hear (listen D b)) j = a (slot j)

theorem assemble {Q : Readout D p} (q : ResponseSwitch.Calibrated B Q)
    (h : ∀ i, Build.Request B Q ((D.outlet p).P i) ((D.outlet p).atPage i)) :
    ∃ P, Blueprint B Q P := by
  choose P hp he using h
  refine ⟨P, q, hp, ?_⟩
  intro r σ b a safe feed
  refine unroll_eq_iff.mpr (fun i j => ?_)
  have hh := he i safe feed j
  rw [post, Bundle.atPage, unroll_tag] at hh
  exact hh

theorem hear (Q : Readout D p) (r : R D p) (b : d.Cargo p → ℂ) (i j) :
    hearing (goods Q r) b ((notes D p).atPage i j) = r.hear (listen D b) i j := by
  unfold hearing
  dsimp only [goods, Bundle.atPage]
  rw [unroll_tag]
  rfl

theorem input_cost (h : Build.Parts B D p) (i : (ctx D p).s.I) :
    ResponseSwitch.InCost (f := frame D p) (p := p) B (.src i) :=
  ⟨.src (h.fits (.inr i)), (Expr.cost_src i).le.trans
    (le_trans (by norm_num) h.large)⟩

/-- Program an output book to contain key ink. -/
def Copies (B : ResponseSwitch.Budget) (D : Deck d)
    (A : Alf)
    (key : A → d.Command p) : Prop :=
  ∃ e : Expr (ctx D p) A, Cost B e ∧
    ∀ (v : V D p) s j, e.eval v.vox s j = ink v (.key (key j))

theorem copies (h : Build.Parts B D p) (i : (ctx D p).b.I) :
    Copies B D ((ctx D p).b.P i) ((commands D p).atPage i) := by
  refine ⟨.bit i, ⟨.bit (h.fits (.inl i)), (Expr.cost_bit i).le.trans
    (le_trans (by norm_num) h.capacity)⟩, ?_⟩
  intro v s j
  rw [Expr.eval, ink, Bundle.atPage, unroll_tag]

theorem wand (h : Build.Parts B D p) (i) :
    Copies B D (D.wand.P i) (fun j => ⟨.ofData p, D.wand.atPage i j⟩) := by
  cases i with
  | inl _ => exact copies h (plus D p)
  | inr i => exact copies h (.inr (.inl i))

/-! ### Early chamber -/

namespace Main

abbrev analog (D : Deck d) : (ctx D .early).s.I := ⟨.analog, ()⟩

theorem plan [ResponseSwitch.Synthesis] (h : Build.Parts B D .early) :
    ∃ (Q : Readout D .early) (P : Plan D .early), Blueprint B Q P := by
  obtain ⟨o, spec⟩ := ResponseSwitch.Synthesis.early h.ready (Build.input_cost h (analog D))
  refine ⟨o.bill, Build.assemble spec.calibrated ?_⟩
  rintro (i | i)
  · obtain ⟨e, cost, cp⟩ := wand h i
    refine ⟨e, cost, ?_⟩
    rintro r σ b a _ ⟨w, f⟩ j
    refine (congrArg (_ * ·) (cp r.voice _ j)).trans ?_
    exact (f.wand (D.wand.atPage i j)).symm
  · refine ⟨o.z, spec.cost, ?_⟩
    rintro r σ b a safe ⟨w, f⟩ j
    have he : w = r.hear (listen D b) (analog D) :=
      funext (fun i => (f.analog i).trans (hear _ _ _ (analog D) i))
    subst w
    exact (spec.launch safe _ _).trans (f.light j).symm

end Main

/-! ### Late chamber

Work universally at given voice and signal, with relay values
computed by the console expressions. First reconcile those with
`Drives`, then build all backup/forwarding expressions.
-/

namespace Minus
variable (D)

abbrev mic : (ctx D .late).s.I := ⟨.mic, ()⟩
abbrev qy (k : d.Lag) : (ctx D .late).s.I := ⟨.queue, k, .inl ()⟩
abbrev qu (k : d.Lag) : (ctx D .late).s.I := ⟨.queue, k, .inr ()⟩

def tape : ResponseSwitch.Tape (frame D .late) where
  r := .src (Minus.mic D)
  qy i := .src (Minus.qy D i.castSucc)
  qu i := .src (Minus.qu D i)

variable {D}

theorem tape_cost (h : Build.Parts B D .late) : (Minus.tape D).Cost B where
  r := input_cost h (mic D)
  qy _ := input_cost h (qy D _)
  qu _ := input_cost h (qu D _)

def queue (s : Build.Signals D .late) : d.Cell → ℂ
  | (k, .inl i) => s (qy D k) i
  | (k, .inr i) => s (qu D k) i

variable (o : ResponseSwitch.Late (frame D .late))

theorem read_y (v : V D .late) (s : Build.Signals D .late) (k : d.Lag) (j : d.Y) :
    d.head (o.y.eval v.vox s) (queue s) (k, .inl j) = ((Minus.tape D).ry o.y k).eval v.vox s j := by
  cases k using Fin.cases <;> rfl

/-- Intended content, before stroke factors,
for all forwarded slots, indexed by tag. Use the Console
expressions themselves (sensor, controller and actuator). -/
def traffic (v : V D .late) (s : Build.Signals D .late) : d.Tag → ℂ :=
  relay (o.y.eval v.vox s) (o.u.eval v.vox s) (o.v.eval v.vox s) (queue s)

variable {o}

/-- Reconcile traffic with the feed formulas.
E.g., to route a sensor value, it is important that the sensor
expression here is evaluated on the very same wind used for Console calibration
(shared evaluation even across all the expressions). -/
theorem flow (spec : o.Spec B (Minus.tape D))
    {r : R D .late} {σ b a} (hs : (wind r.voice).Safe B σ)
    (feed : Feeds B (goods o.bill r) b a) (j : d.Corn) :
    a (.inr j) = copy r.voice j * Minus.traffic o r.voice (r.hear (listen D b)) (Dim.cornTag j) := by
  obtain ⟨m, q, y, u, v, f⟩ := feed
  let s := r.hear (listen D b)
  have ev := spec.eval hs s
  have em : m = s (mic D) := funext (fun i => (f.mic i).trans (hear _ _ _ (mic D) i))
  have eq : q = queue s := by
    refine funext fun j => (f.queue j).trans ?_
    rcases j with ⟨k, i | i⟩
    · exact hear _ _ _ (qy D k) i
    · exact hear _ _ _ (qu D k) i
  have ey : y = o.y.eval r.voice.vox s := by
    funext i
    rw [f.sound, em, ← mul_assoc]
    exact (ev.read i).symm
  have eu : u = o.u.eval r.voice.vox s := by
    funext i
    rw [f.command, ey, eq]
    simp_rw [read_y]
    exact (ev.controller i).symm
  have ev' : v = o.v.eval r.voice.vox s := by
    funext i
    rw [f.thrust, eu]
    exact (ev.actuator i).symm
  rw [f.corn, ey, eu, ev', eq]
  rfl

variable (o)

/-- Program one book to emit traffic multiplied by ink.
E.g., forwarding several destinations corresponding to the same tag
is fine — we can use the same expression again.
(Their post gains may still be different! Those are handled in `request`.) -/
def Forwards (B : ResponseSwitch.Budget)
    (A : Alf) (tag : A → d.Tag) : Prop :=
  ∃ e : Expr (ctx D .late) A, Cost B e ∧ ∀ (v : V D .late) s j,
    e.eval v.vox s j = ink v (late (tag j)) * Minus.traffic o v s (tag j)

theorem idle {tag : A → d.Tag}
    (hi : ∀ (v : V D .late) s j, Minus.traffic o v s (tag j) = 1)
    {key : A → d.Command .late}
    (he : Copies B D A key) (stroke : ∀ j, late (tag j) = .key (key j)) :
    Forwards o B A tag := by
  obtain ⟨e, cost, cp⟩ := he
  exact ⟨_, cost, fun v s j => by rw [hi, mul_one, stroke]; exact cp v s j⟩

theorem source (h : Build.Parts B D .late) (i : (ctx D .late).s.I) : Cost B (.src i) :=
  ⟨(input_cost h i).1, (Expr.cost_src i).le.trans (le_trans (by norm_num) h.capacity)⟩

variable {o}

theorem roll (spec : o.Spec B (Minus.tape D)) (h : Build.Parts B D .late)
    (c : Crew) (ne : c ≠ .sign) (i) :
    Forwards o B ((D.roll c).P i) (fun j => ⟨c, (D.roll c).atPage i j⟩) := by
  cases c with
  | sign => exact (ne rfl).elim
  | data => exact Minus.idle o (fun _ _ _ => rfl) (wand h i) (fun _ => rfl)
  | bank q =>
    cases q
    · exact Minus.idle o (fun _ _ _ => rfl) (copies h (priv D .late i)) (fun _ => rfl)
    · exact Minus.idle o (fun _ _ _ => rfl) (copies h (.inr (.inr i))) (fun _ => rfl)
  | seed => exact Minus.idle o (fun _ _ _ => rfl) (copies h (plus D .late)) (fun _ => rfl)
  | analog => exact ⟨_, spec.cost_v, fun _ _ _ => (one_mul _).symm⟩
  | queue =>
    rcases i with ⟨k, u | u⟩
    · cases k using Fin.cases with
      | zero => exact ⟨_, spec.cost_y, fun _ _ _ => (one_mul _).symm⟩
      | succ k => exact ⟨_, source h (qy D k.castSucc), fun _ _ _ => (one_mul _).symm⟩
    · cases k using Fin.cases with
      | zero => exact ⟨_, spec.cost_u, fun _ _ _ => (one_mul _).symm⟩
      | succ k => exact ⟨_, source h (qu D k.castSucc), fun _ _ _ => (one_mul _).symm⟩
  | mic =>
    let e : Expr (ctx D .late) .unit := .bit (plus D .late)
    have ef : e.Fits B.pages := .bit (h.fits (.inl (plus D .late)))
    let f : D.con.Y → Unit := fun _ => ()
    let := D.con.Y.addr
    have hf : Proj f :=
      ⟨⟨Empty.elim, fun {i} => Empty.elim i⟩, fun _ i => Empty.elim i⟩
    refine ⟨Expr.broad (B := D.con.Y) f e, ⟨.broad h.y hf ef, ?_⟩,
      fun _ _ _ => (mul_one _).symm⟩
    apply (Expr.cost_broad (B := D.con.Y) f e).trans
    rw [show e.cost = 1 from Expr.cost_bit _, one_add_one_eq_two]
    exact h.capacity

theorem corn (spec : o.Spec B (Minus.tape D)) (h : Build.Parts B D .late) (i) :
    Forwards o B (D.corn.P i) (fun j => Dim.cornTag (D.corn.atPage i j)) := by
  rcases i with (⟨c, i⟩ | (i | ⟨c, i⟩))
  · exact roll spec h c c.property.2 i
  · exact roll spec h .seed (by decide) i
  · have ne : (c : Crew) ≠ .sign := by
      intro e
      have := c.property.1
      rw [e] at this
      exact this
    exact roll spec h c ne i

theorem request (spec : o.Spec B (Minus.tape D)) (h : Build.Parts B D .late) (i) :
    Build.Request B o.bill (D.husk.P i) (D.husk.atPage i) := by
  cases i with
  | inl c =>
    refine ⟨_, spec.cost_e c, ?_⟩
    rintro r σ b a hs ⟨m, q, y, u, v, f⟩ j
    exact ((spec.eval hs _).emitter c j).trans (f.emit c j).symm
  | inr i =>
    obtain ⟨e, cost, ev⟩ := corn spec h i
    refine ⟨_, cost, ?_⟩
    intro r σ b a hs feed j
    refine (congrArg (_ * ·) (ev r.voice _ j)).trans ((mul_assoc ..).symm.trans ?_)
    exact (flow spec hs feed (D.corn.atPage i j)).symm

theorem plan [ResponseSwitch.Synthesis] (h : Build.Parts B D .late) :
    ∃ (Q : Readout D .late) (P : Plan D .late), Blueprint B Q P := by
  obtain ⟨o, spec⟩ := ResponseSwitch.Synthesis.late h.ready (tape_cost h)
  exact ⟨o.bill, Build.assemble spec.calibrated (request spec h)⟩

end Minus

theorem plan [ResponseSwitch.Synthesis] (h : Build.Parts B D p) :
    ∃ (Q : Readout D p) (P : Plan D p), Blueprint B Q P := by
  cases p
  · exact Minus.plan h
  · exact Main.plan h

/-! ### Resources and compilation -/

variable {δ Do Dt : ℝ} {n : ℕ}

theorem input (D : Deck d) (p : Phase)
    (a : Allowance d n δ Do Dt) :
    (ctx D p).family.Small (quota n) Do := by
  have more : (extraBook D p).Small δ Do := by
    cases p
    · exact a.bank _ _
    · change Fam.zero.Small _ _
      exact ⟨Fam.count_zero.le.trans (by pay [a.large]), Fam.fits_zero⟩
  have bits := ((Fam.Small.singleton (a.page D .one)).sum (a.bank D p)).sum
    ((a.inscription D).sum more)
  have sig := Fam.Small.choice fun c : Crew.Player p => a.roll D c
  have card : (Fintype.card (Crew.Player p) : ℝ) ≤ 8 := Allowance.card_crew_le _
  exact (bits.sum sig).mono (by unfold quota; pay [card, a.large, a.small]) le_rfl

theorem output (D : Deck d) (p : Phase)
    (a : Allowance d n δ Do Dt) :
    (out D p).count ≤ quota n := by
  cases p
  · exact (a.husk D).count.trans (by unfold quota; pay [a.large, a.small])
  · exact (a.hand D).count.trans (by unfold quota; pay [a.large, a.small])

variable {c : LocalizedVorticity.Caps} [c.Funds]

private theorem periods (p : Phase) :
    Duration c (start p)
      (mid p) ∧ ∃ t, Duration c (mid p) t ∧
      Duration c t (stop p) := by
  have h : c.N ^ (-5 : ℝ) ≤ 0.001 := by pay []
  cases p
  · refine ⟨⟨h.trans ?_, ?_⟩, 0.036, ⟨h.trans ?_, ?_⟩, h.trans ?_, ?_⟩
      <;> norm_num [start, mid, stop]
  · refine ⟨⟨h.trans ?_, ?_⟩, 0.150, ⟨h.trans ?_, ?_⟩, h.trans ?_, ?_⟩
      <;> norm_num [start, mid, stop]

/-- Compile at a fixed scale with appropriate costs and placement.
Applying this at both chambers gives `issueStep` below. -/
public theorem run [ResponseSwitch.Synthesis] (en : Engine c)
    (D : Deck d) {E A z w inlet outlet}
    (hb : Bench c E A z w n)
      (a : Allowance d n δ B.pages Dt)
    (hi : Placed c E z w n (D.cargo p) inlet)
    (ho : Placed c E z w n (D.outlet p) outlet)
    (hr : ResponseSwitch.Ready d.toDim B) (hd : E ^ (-0.012 : ℝ) ≤ B.δ)
    (hp : B.pages ≤ pages w) (hk : c.V ≤ 1.001 ^ d.K) :
    ∃ S : Solver d p, Solves c E B inlet outlet A S := by
  have hs : Scrub c E d.K := ⟨hb.allows, hk⟩
  have g := Build.input D p a
  have large : 2 ≤ (d.K : ℝ) := by
    have hl : 2 ≤ d.K := by have := hr.digits; omega
    exact_mod_cast hl
  have t : Tuning c E B d := ⟨hs, hd, hr.small⟩
  have parts : Parts B D p := ⟨hr, g.fits, a.page D .y, large, by pay [large]⟩
  obtain ⟨Q, P, q⟩ := plan parts
  obtain ⟨len, _, len', len''⟩ := periods (c := c) p
  have budget : Budgeted w n (ctx D p) d.K :=
    ⟨g.fits.mono hp, g.count, by exact_mod_cast (by pay [large] : 1 ≤ (d.K : ℝ)),
      Nat.cast_le (α := ℝ) |>.mp (by pay [a.K, a.small, a.large])⟩
  obtain ⟨loc, b, e⟩ := hi
  have plat : Placed c E z w n (socket D p) inlet := ⟨loc, ⟨b.room, rects b.rects⟩, e⟩
  have bill : (d.K : ℝ) ^ 200 ≤ quota n := by unfold quota; pay [a.K, a.small, a.large]
  have fitsP : Priced w n P :=
    ⟨output D p a, fun i => (q.parts i).1.mono hp, fun i => (q.parts i).2.trans bill⟩
  obtain ⟨L, h⟩ := en.playlist hs hb len len' len'' plat ho budget fitsP
  exact ⟨_, q.press t h⟩

end StableCascade.Forge.Build

namespace StableCascade.Forge
open Analysis.AsymptoticField MemoryGeometry LocalizedVorticity LocalizedVorticity.SDK Book
open PacketExpression
open ResponseSwitch (Phase)
open scoped FastVector

variable [KernelTheory] [ResponseSwitch.Synthesis]

theorem issue {d : MemoryGeometry.Dim}
    (T : Studio d) [T.x.Tuned] [T.x.Grain]
    (hs : T.Commission) (p) :
    ∃ S : Solver _ p, T.Forged S := by
  have := hs.funds p
  have hb := hs.console
  have en := engine (hs.library p).proxy
  cases p with
  | late =>
    obtain ⟨z, w, hg, hx, hy⟩ := hs.minusScript
    exact Build.run en T.deck hg.1 hs.quota hx hy
      hb.minus le_rfl hg.2 hb.slack
  | early =>
    obtain ⟨z, w, hg, hx, hy, -⟩ := hs.mainScript
    exact Build.run en T.deck hg.1 hs.quota hx hy
      hb.main le_rfl hg.2 hb.slack

public theorem issueStep : WStep (Commissioned) (: Granted) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Commissioned.awarded] with i hi
  obtain ⟨ht, hg, hs⟩ := hi
  exact issue _ hs

end StableCascade.Forge

end

end OAI.MathematicalPhysics.NavierStokes
