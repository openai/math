module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.GeneratingColorAlgebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ToolsForCancellationOfAlias
public import OAI.Analysis.AsymptoticField.Hyperfinite.NestedSchedules
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# The universal pigment action

We seek a color with certain letters. We will need the endpoint
analyticity of any expression made from letters by algebra operations
and definite integrals. The core is product and primitive (integral
from launch until now). This file proves the core endpoint test and
packages a color, via counterrotation on a symmetric schedule and
the closure results in Pigment.

## Action on iterated integrals

Expressions (`Expr`) in an alphabet, using multiplication and primitive.
Read them along schedules. Each letter can be evaluated on a spot at a
local time. We allow arbitrary launch values for the primitives at the
start. Each primitive coordinate runs a scalar ODE, reading only earlier
coordinates. Iterate these integrals over a Tape.

This is a simple triangular analogue of the more complex solution
evaluator in Paper I. We verify all `Action` and plot laws for it,
in order to directly exploit the *same* schedules and symmetries.
There is no truncation degree or restriction on expression complexity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.MovingDomain.Ink

open Analysis.AsymptoticField Excursion Set
open scoped FastCol Hyper

variable [Scale]

inductive Expr (L : Type)
  | letter (a : L)
  | mul (f g : Expr L)
  | prim (f : Expr L)

abbrev State (L : Type) := Expr L → 𝓡

variable {L : Type}

def Expr.eval (a : L → 𝓡) (x : State L) : Expr L → 𝓡
  | .letter i => a i
  | .mul f g => f.eval a x * g.eval a x
  | .prim f => x f

structure Follow (L : Type) where
  W : Schedule Spot
  h : 𝓡
  x : State L
  body : HSpot → 𝓡 → L → 𝓡

/-- Reuse the slot integral from Paper I. The scene and gain are immaterial. -/
def canvas (W : Schedule Spot) : LaunchDepth.Tape := ⟨W.length, fun _ => ⟨0, 0, 0, 0, 0⟩, 0⟩

namespace Follow
variable (p : Follow L)

abbrev tape := canvas p.W

def scan (q : LaunchDepth.Slot) : L → 𝓡 :=
  p.body (p.W.get q.1).atom (LaunchDepth.Reader.evtTime (p.W.get q.1) q.2)

def gain (q : LaunchDepth.Slot) := p.h * (p.W.get q.1).dur.col

def read (p : Follow L) : Expr L → LaunchDepth.Slot → 𝓡
  | .letter a => fun q => p.scan q a
  | .mul f g => fun q => p.read f q * p.read g q
  | .prim f => fun q => p.x f + p.tape.integral (fun y => p.gain y * p.read f y) q

def flow (q : LaunchDepth.Slot) : State L := fun f => p.read (.prim f) q

def arrive : State L := p.flow (p.W.length, 0)

def speed (f : Expr L) (q : LaunchDepth.Slot) := p.gain q * p.read f q

def rhs (f : Expr L) (z : State L) (q : LaunchDepth.Slot) :=
  LaunchDepth.Reader.drive (fun o t => f.eval (p.body o t) z) p.h (p.W.get q.1) q.2

theorem flow_eq (q) (f) :
    p.flow q f = p.x f + p.tape.integral (p.speed f) q := rfl

theorem eval (q) (f : Expr L) :
    f.eval (p.scan q) (p.flow q) = p.read f q := by
  induction f with
  | letter | prim => rfl
  | mul _ _ ih ik => exact congrArg₂ (· * ·) ih ik

theorem rhs_eq (f q) :
    p.rhs f (p.flow q) q = p.speed f q :=
  congrArg (p.gain q * ·) (p.eval q f)

/-! ### Near-internality and ODE -/

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

abbrev Visiting (A : HSpot → Prop) : Set (HSpot × 𝓡) := {o | A o} ×ˢ LaunchDepth.collar

structure Family (A : HSpot → Prop) (p : I → Follow L) (s : Set I) : Prop where
  fits : ∀ i ∈ s, ScheduleFits A (p i).W
  w : NearlyInternalOn (fun i => (p i).W) s
  x (f) : NearlyInternalOn (fun i => (p i).x f) s
  h : NearlyInternalOn (fun i => (p i).h) s
  body (k) : NearlyInternalOn (fun r => (p r.1).body r.2.1 r.2.2 k) (s ×ˢ Visiting A)

variable {A : HSpot → Prop}

namespace Family

variable {p : I → Follow L} {s : Set I} (H : Family A p s)
include H

theorem len : NearlyInternalOn (fun i => (p i).W.length) s := by ni_hyper; exact H.w

theorem gain : NearlyInternalOn (fun r : I × LaunchDepth.Slot => (p r.1).gain r.2)
    {r | r.1 ∈ s ∧ r.2 ∈ (p r.1).tape.slots} :=
  (H.h.comp NearlyInternalOn.id.fst (fun _ h => h.1)).mul
    (LaunchDepth.Reader.ni_gain
      (H.w.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd.fst
      fun _ h => (H.fits _ h.1).dur (Hyper.get_mem h.2.1))

theorem ni (f) :
    NearlyInternalOn (fun r : I × LaunchDepth.Slot => (p r.1).read f r.2)
      {r | r.1 ∈ s ∧ r.2 ∈ (p r.1).tape.slots} := by
  induction f with
  | letter k =>
    exact (H.body k).comp
      (NearlyInternalOn.id.fst.prod (LaunchDepth.Reader.ni_dispatch
        (H.w.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd))
      fun _ h => ⟨h.1, (H.fits _ h.1).atom (Hyper.get_mem h.2.1),
        LaunchDepth.Reader.evtTime_mem _ h.2.2⟩
  | mul _ _ ih ik => exact ih.mul ik
  | prim f ih =>
    exact ((H.x f).comp NearlyInternalOn.id.fst (fun _ h => h.1)).add
      (LaunchDepth.Tape.ni_integral (T := fun r => (p r.1).tape)
        (fun _ h => (H.fits _ h.1).length)
          (H.len.comp (f := Prod.fst) NearlyInternalOn.id.fst (fun _ h => h.1))
        ((H.gain.mul ih).comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
          (fun _ h => ⟨h.1.1, h.2⟩))
        NearlyInternalOn.id.snd fun _ h => LaunchDepth.Tape.slots_subset_times _ h.2)

theorem speed (f) :
    NearlyInternalOn (fun r : I × LaunchDepth.Slot => (p r.1).speed f r.2)
      {r | r.1 ∈ s ∧ r.2 ∈ (p r.1).tape.slots} :=
  H.gain.mul (H.ni f)

theorem arrive (f) : NearlyInternalOn (fun i => (p i).arrive f) s :=
  (H.x f).add (LaunchDepth.Tape.ni_integral (T := fun i => (p i).tape)
    (fun _ h => (H.fits _ h).length) H.len (H.speed f)
    (H.len.prod (.const _)) fun _ _ => LaunchDepth.Tape.end_mem _)

end Family

structure Fit (A : HSpot → Prop) (p : Follow L) : Prop where
  schedule : ScheduleFits A p.W
  body (k) : NearlyInternalOn (fun r => p.body r.1 r.2 k) (Visiting A)

namespace Fit

variable {p : Follow L} (H : Fit A p)
include H

theorem speed (f) : NearlyInternalOn (p.speed f) p.tape.slots := by
  have fam : Family A (fun _ : LaunchDepth.Slot => p) univ :=
    ⟨fun _ _ => H.schedule, .const _, fun _ => .const _, .const _,
      fun k => (H.body k).comp NearlyInternalOn.id.snd fun _ h => h.2⟩
  exact (fam.speed f).comp (f := fun q => (q, q))
    (NearlyInternalOn.id.prod NearlyInternalOn.id) (fun _ h => ⟨trivial, h⟩)

theorem small : p.tape.n.Small := H.schedule.length

theorem runs (f) : p.tape.RunsWith (fun q => p.flow q f) (p.speed f) :=
  let r := LaunchDepth.Tape.runsWith_integral H.small (H.speed f)
  ((LaunchDepth.Tape.RunsWith.const _).add r).congr
    (fun _ _ => p.flow_eq ..) fun _ _ => (zero_add _).symm

end Fit

theorem start : p.flow (0, 0) = p.x := by
  funext f
  rw [p.flow_eq, LaunchDepth.Tape.integral_start, add_zero]

/-! ### Uniqueness on grids and arcs -/

/-- Partial tape path: values on grid and tracks on the closed slot intervals.
Derivatives (even one-sided) determine all of it from one initial value. -/
structure Trail (n : Hyper ℕ) (g : Hyper ℕ → 𝓡) (y v : LaunchDepth.Slot → 𝓡) : Prop where
  grid : NearlyInternalOn g (Iic n)
  slot {i} : i < n → NearlyInternalOn (fun t => y (i, t)) (Icc 0 1)
  left {i} : i < n → y (i, 0) = g i
  right {i} : i < n → y (i, 1) = g (i + 1)
  der {i t} : i < n → t ∈ Icc (0 : 𝓡) 1 →
    HasDerivWithinAt (fun r => y (i, r)) (v (i, t)) (Icc 0 1) t

theorem Trail.matching {T : LaunchDepth.Tape} {g y r v w}
    (t : Trail T.n g y v) (hs : T.n.Small)
    (h : T.RunsWith r w) (z : g 0 = r (0, 0))
    (he : EqOn v w (Iio T.n ×ˢ Icc 0 1)) :
    (∀ i ≤ T.n, r (i, 0) = g i) ∧ EqOn r y (Iio T.n ×ˢ Icc 0 1) := by
  have eq {i u} (hi : i < T.n) (hu : u ∈ Icc (0 : 𝓡) 1) :
      r (i, u) - r (i, 0) = y (i, u) - g i := by
    rw [← h.increment hi LaunchDepth.zero_collar (LaunchDepth.Icc_collar hu), ← t.left hi]
    refine intervalIntegral_eq_sub_of_derivWithin ordConnected_Icc (t.slot hi)
      (fun x hx => ?_) (left_mem_Icc.mpr zero_le_one) hu
    rw [← @he (i, x) ⟨hi, hx⟩]
    exact t.der hi hx
  have grid i (hi : i ≤ T.n) : r (i, 0) = g i := by
    have ni : NearlyInternalOn (fun j => r (j, 0)) (Iic i) :=
      h.ni.comp (NearlyInternalOn.id.prod
        (.const _)) fun _ hj => ⟨le_trans hj hi, LaunchDepth.zero_collar⟩
    have poly := (hs.mono hi).poly
    suffices r (i, 0) - r (0, 0) = g i - g 0 from sub_left_inj.mp (this.trans (by rw [z]))
    rw [← Hyper.sum_range_sub poly ni,
      ← Hyper.sum_range_sub poly (t.grid.mono (Iic_subset_Iic.mpr hi))]
    refine Hyper.sum_congr poly.card_range fun j hj => ?_
    have lt := (Hyper.mem_range.mp hj).trans_le hi
    rw [← h.join lt, eq lt (right_mem_Icc.mpr zero_le_one), t.right lt]
  refine ⟨grid, ?_⟩
  rintro ⟨i, u⟩ ⟨hi : i < _, hu⟩
  exact sub_left_inj.mp ((eq hi hu).trans (by rw [grid _ hi.le]))

namespace Fit
variable {p : Follow L} (H : Fit A p)
include H

theorem endpoint (g : Hyper ℕ → State L) (y : LaunchDepth.Slot → State L)
    (z : g 0 = p.x)
    (t : ∀ f, Trail p.tape.n (fun i => g i f) (fun q => y q f)
      (fun q => p.rhs f (y q) q)) :
    p.arrive = g p.W.length := by
  let Reads (f : Expr L) := EqOn (fun q => f.eval (p.scan q) (y q)) (p.read f)
    (Iio p.tape.n ×ˢ Icc 0 1)
  have m (f) (h : Reads f) :=
    (t f).matching H.small (H.runs f) (by rw [z, p.start])
      (fun q hq => congrArg (p.gain q * ·) (h hq))
  have h (f) : Reads f := by
    induction f with
    | letter => exact fun _ _ => rfl
    | mul _ _ ih ik => exact fun _ hq => congrArg₂ (· * ·) (ih hq) (ik hq)
    | prim f ih => exact (m f ih).2.symm
  funext f
  exact (m f (h f)).1 _ le_rfl

variable {p' : Follow L}

theorem link (H' : Fit A p') {grid k τ d} (l : LaunchDepth.Tape.Link p.tape p'.tape grid k τ d)
    (z : p'.flow (grid 0) = p.x)
    (eq : ∀ i < p.W.length, ∀ t ∈ Icc (0 : 𝓡) 1, ∀ f x,
      p.rhs f x (i, t) = d • p'.rhs f x (k i, τ t)) :
    p.arrive = p'.flow (grid p.W.length) := by
  refine H.endpoint (p'.flow ∘ grid) (fun q => p'.flow (k q.1, τ q.2)) z fun f => ?_
  have r := H'.runs f
  have b (i) (hi : i < _) := l.boundary (f := fun q => p'.flow q f) (fun _ => r.join) hi
  exact {
    grid := r.ni.comp l.niGrid l.mapsGrid
    slot hi := r.ni.comp ((l.ni.holdLeft hi).mono LaunchDepth.Icc_collar)
      fun _ ht => ⟨Iio_subset_Iic_self (l.index hi), l.time (LaunchDepth.Icc_collar ht)⟩
    left hi := (b _ hi).1
    right hi := (b _ hi).2
    der hi ht := by
      rw [eq _ hi _ ht, p'.rhs_eq]
      exact ((r.deriv (l.index hi) (l.time (LaunchDepth.Icc_collar ht))).scomp _
        (l.deriv _)).hasDerivWithinAt
  }

theorem span (H' : Fit A p') (a) (le : a + p.W.length ≤ p'.W.length)
    (z : p'.flow (a, 0) = p.x)
    (eq : ∀ i < p.W.length, ∀ t ∈ Icc (0 : 𝓡) 1, ∀ f x,
      p.rhs f x (i, t) = p'.rhs f x (a + i, t)) :
    p.arrive = p'.flow (a + p.W.length, 0) :=
  H.link H' (.span le) (by simpa) (fun i hi t ht _ _ => by rw [one_smul, eq i hi t ht]; rfl)

theorem congr (H' : Fit A p') (len : p.W.length = p'.W.length)
    (z : p.x = p'.x)
    (eq : ∀ i < p.W.length, ∀ t ∈ Icc (0 : 𝓡) 1, ∀ f x,
      p.rhs f x (i, t) = p'.rhs f x (i, t)) :
    p.arrive = p'.arrive := by
  rw [H.span H' 0 (by rw [zero_add, len]) (p'.start.trans z.symm) (by simpa only [zero_add]),
    zero_add, len]
  rfl

end Fit
end Follow

/-! ### Playback and plots -/

abbrev Voice (L : Type) := HSpot → 𝓡 → L → 𝓡

def play (b : Voice L) (U : Schedule Spot) (u : 𝓡) (x : State L) : Follow L :=
  ⟨U, u, x, b⟩

def Plot (x : 𝓡 → State L) := ∀ f, BDisc (fun z => x z f) 1

def Unit (x : State L) := ∀ f, ‖x f‖ ≤ 1

def reader (A : HSpot → Prop) (b : Voice L) : Action Spot (State L) (Expr L) where
  allowed := A
  dom := Unit
  obs f x := x f
  sig U u x := (play b U u x).arrive

structure Legal (A : HSpot → Prop) (b : Voice L) : Prop where
  ni (k) : NearlyInternalOn (fun r => b r.1 r.2 k) (Follow.Visiting A)
  bound {o t} : A o → t ∈ LaunchDepth.collar → ∀ k, ‖b o t k‖ ≤ 1

variable {A : HSpot → Prop} {b : Voice L}
  {U V : Schedule Spot} {x y : State L} {u : 𝓡}

theorem Legal.fit (h : Legal A b) (hU : ScheduleFits A U) (u x) :
    Follow.Fit A (play b U u x) := ⟨hU, h.ni⟩

theorem Unit.plot (hx : Unit x) : Plot (fun _ => x) :=
  fun f => (BDisc.const _).weaken (hx f)

theorem unit_zero : Unit (L := L) 0 := fun _ => (norm_zero.trans_le zero_le_one)

theorem play_plot {b : 𝓡 → Voice L} (hU : ScheduleFits A U)
    {x} (hx : Plot x) {u} (hu : BDisc u 1)
    (h : ∀ z, ‖z‖ < 1 → Legal A (b z))
    (plot : ∀ o, A o → ∀ t ∈ LaunchDepth.collar, ∀ k, BDisc (fun z => b z o t k) 1) :
    let p z := play (b z) U (u z) (x z)
    Plot (fun z => (p z).arrive) ∧
      ∀ f, ∀ q ∈ (p 0).tape.slots, BDisc (fun z => (p z).speed f q) 1 := by
  intro p
  let T := canvas U
  have small : T.n.Small := hU.length
  let Reads f := ∀ q ∈ T.slots, BDisc (fun z => (p z).read f q) 1
  have speed {f} (r : Reads f) q (hq : q ∈ T.slots) : BDisc (fun z => (p z).speed f q) 1 :=
    let c := (BDisc.const _).weaken (hU.dur (Hyper.get_mem hq.1)).norm_col
    ((hu.mul c).mul (r q hq)).weaken (by simp)
  have flow {f} (r : Reads f) q (hq : q ∈ T.times) : BDisc (fun z => (p z).flow q f) 1 :=
    ((hx f).add (LaunchDepth.Tape.bdisc_integral small zero_le_one (speed r)
      (fun z hz => ((h z hz).fit hU _ _).speed f) hq)).weaken (max_self _).le
  have all f : Reads f := by
    induction f with
    | letter k =>
      exact fun q hq => plot _ (hU.atom (Hyper.get_mem hq.1)) _
        (LaunchDepth.Reader.evtTime_mem (U.get q.1) hq.2) k
    | mul _ _ ih ik =>
      exact fun _ hq => ((ih _ hq).mul (ik _ hq)).weaken (mul_one _).le
    | prim _ ih =>
      exact fun _ hq => flow ih _ (T.slots_subset_times hq)
  exact ⟨fun f => flow (all f) _ T.end_mem, fun f => speed (all f)⟩

namespace Legal
variable (h : Legal A b)
include h

theorem static {o} (ho : A o) {t} (ht : t ∈ LaunchDepth.collar) (k) :
    BDisc (fun _ : 𝓡 => b o t k) 1 :=
  (BDisc.const _).weaken (h.bound ho ht k)

theorem plot (hU : ScheduleFits A U) {x} (hx : Plot x) {u} (hu : BDisc u 1) :
    Plot (fun z => (play b U (u z) (x z)).arrive) :=
  (play_plot hU hx hu (fun _ _ => h) (fun _ ho _ => h.static ho)).1

theorem speed (hU : ScheduleFits A U) (hx : Unit x) (hu : ‖u‖ ≤ 1)
    (f) {q} (hq : q ∈ (play b U u x).tape.slots) :
    ‖(play b U u x).speed f q‖ ≤ 1 :=
  ((play_plot hU hx.plot ((BDisc.const _).weaken hu)
    (fun _ _ => h) (fun _ ho _ => h.static ho)).2 f _ hq).norm_zero_le

theorem disc (hU : ScheduleFits A U) (hx : Unit x) :
    Plot (fun u => (play b U u x).arrive) :=
  h.plot hU hx.plot BDisc.id

theorem maps (hU : ScheduleFits A U) (hx : Unit x) (hu : ‖u‖ < 1) :
    Unit (play b U u x).arrive :=
  fun f => (h.disc hU hx f).norm_le hu

theorem lip (hU : ScheduleFits A U) (hx : Unit x) (hy : Unit y)
    (hu : ‖u‖ < 1) {r} (xy : ∀ f, ‖x f - y f‖ ≤ r) (f) :
    ‖(play b U u x).arrive f - (play b U u y).arrive f‖ ≤ r := by
  rcases lt_or_ge r 1 with lt | le
  swap
  · exact (um_sub (h.maps hU hx hu f) (h.maps hU hy hu f)).trans le
  rcases ((norm_nonneg _).trans (xy f)).eq_or_lt with rfl | pos
  · have : x = y := funext fun g => sub_eq_zero.mp (norm_le_zero_iff.mp (xy g))
    rw [this, sub_self, norm_zero]
  obtain ⟨c, hc⟩ := NormSurj.exists_eq (K := 𝓡) pos
  let X (z : 𝓡) (g) := z * ((x g - y g) / c) + y g
  have hp : Plot X := fun g =>
    ((BDisc.id.mul ((BDisc.const _).weaken (show _ ≤ 1 by
      rw [norm_div, hc]
      exact (div_le_one pos).mpr (xy g)))).add (hy.plot g)).weaken (by simp)
  have Xc : X c = x := funext fun g => by
    unfold X
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp (hc.trans_gt pos)), sub_add_cancel]
  simpa only [Xc, show X 0 = y from funext fun _ => by simp [X], sub_zero, hc, mul_one] using
    (h.plot hU hp ((BDisc.const _).weaken hu.le) f).norm_sub_le
      (hc.trans_lt lt) (show ‖(0 : 𝓡)‖ < 1 by simp)

/-! ### Action laws -/

theorem prefix_append (hU : ScheduleFits A U) (hV : ScheduleFits A V) (u x) :
    (play b U u x).arrive = (play b (U ++ V) u x).flow (U.length, 0) := by
  have hiv := h.fit (LaunchDepth.ScheduleFits.append hU hV) u x
  rw [(h.fit hU u x).span hiv 0 (by simp [play]) (Follow.start _), zero_add]
  · rfl
  intro i hi t _ f y
  change i < U.length at hi
  simp only [zero_add, Follow.rhs, play, Hyper.get_append_inl hi]

theorem append (hU : ScheduleFits A U) (hV : ScheduleFits A V) (u x) :
    (play b (U ++ V) u x).arrive =
      (play b V u (play b U u x).arrive).arrive := by
  rw [(h.fit hV u (play b U u x).arrive).span
    (h.fit (LaunchDepth.ScheduleFits.append hU hV) u x) U.length
    (by simp [play]) (h.prefix_append hU hV u x).symm]
  · rw [Follow.arrive]
    congr 2
    simp [play]
  · intro i _ t _ f y
    simp only [Follow.rhs, play, Hyper.get_append_inr]

theorem back (hU : ScheduleFits A U) (u x) :
    (play b U.back u (play b U u x).arrive).arrive = x := by
  have len : U.back.length = U.length := by simp
  refine ((h.fit (LaunchDepth.ScheduleFits.back hU) u _).link (h.fit hU u x) (.reverse len)
    (by rw [tsub_zero]; rfl) ?_).trans ?_
  · intro i hi t _ f y
    rw [neg_one_smul]
    exact LaunchDepth.Reader.drive_back hU (hi.trans_le len.le) _ _ _
  · change (play b U u x).flow (U.length - U.back.length, 0) = _
    rw [len, tsub_self]
    exact Follow.start _

theorem dil (hU : ScheduleFits A U) (u x) {d : Hyper ℝ} (hd : 0 < d) (hs : d.Slow) :
    (play b (U.dil d) u x).arrive = (play b U (d.col * u) x).arrive :=
  let len : (U.dil d).length = U.length := by simp
  (h.fit (LaunchDepth.ScheduleFits.dil hU hs) u x).congr (h.fit hU _ x) len rfl
    fun _ hi _ _ _ _ => LaunchDepth.Reader.drive_dil hU hd hs (hi.trans_le len.le) _ _ _

theorem zero (hU : ScheduleFits A U) (x f) :
    (play b U 0 x).arrive f = x f := by
  let p := play b U 0 x
  have z : p.speed f = fun _ => 0 := by
    funext q
    rw [Follow.speed, Follow.gain, show p.h = 0 from rfl, zero_mul, zero_mul]
  change p.flow (p.tape.n, 0) f = _
  rw [p.flow_eq, z, LaunchDepth.Tape.integral_zero (h.fit hU 0 x).small p.tape.end_mem, add_zero]
  rfl

theorem laws : (reader A b).Laws where
  atlas := ⟨{
    plot := Plot
    const := Unit.plot
    maps hp _ hz f := (hp f).norm_le hz
    disc hp := hp
    act hU hu hp := h.plot hU hp hu.1
  }⟩
  ni u x _ _ :=
    let fam : Follow.Family A (fun U => play b U u x) {U | ScheduleFits A U} :=
      ⟨fun _ hi => hi, .id, fun _ => .const _, .const _,
        fun k => (h.ni k).comp NearlyInternalOn.id.snd fun _ hi => hi.2⟩
    fam.arrive
  lip _ _ _ _ _ hU hu hx hy := h.lip hU hx hy hu
  nil u x _ _ f := by
    change (play b Hyper.nil u x).arrive f = _
    rw [Follow.arrive, show (play b Hyper.nil u x).W.length = 0 by simp [play], Follow.start]
    rfl
  zero _ _ hU _ := h.zero hU _
  append _ _ _ _ hU hV _ _ := congrFun (h.append hU hV _ _)
  back _ _ _ hU _ _ := congrFun (h.back hU _ _)
  dil _ _ _ hU _ _ _ hd hs := congrFun (h.dil hU _ _ hd hs)

end Legal

/-!
## Counterrotation and alias cancellation

Work with a universal type of letter, which can be viewed at any valid
visit with a disc parameter `z`. Innovation: the letter need not be a disc
at fixed visit, but must become one when we **counterrotate**. Dependence
on ripples in each chunk must be sparse (notch).

We prove that the actions from Ink give discs on symmetric schedules.
Endpoint responses are invariant under ripples by the
*same alias cancellation principle* as for the solution evaluator in I.
Thus we are free to counterrotate simultaneously with varying the disc
parameter; now the whole trajectory consists of discs.

In particular this form of symmetry doesn't require that we changed the
actual trajectory into a symmetric schedule: semantic sameness for
actions with plots suffices.
-/

open Asymptotic.Wind

/-- Memory and rotation speed determining permitted letters. -/
structure Octave where
  d : Drum
  s : Single
  sh : LaunchDepth.Shade 𝓡
  speed : 𝓡
  valid : d.Valid
  m : d.w.m = s.m
  cap : s.fits d.cap
  notch : LaunchDepth.Notch sh d.w.scheme.n

namespace Octave
variable (C : Octave)

abbrev Valid := LaunchDepth.Visit.Valid C.d.cap
abbrev Fits := C.d.Fits

def counter (z : 𝓡) := C.s.ripple 0 C.d.cap (-(C.speed * z))

/-- A (bounded) scalar observable, legal as a letter up to normalization. -/
structure Hums (a : 𝓡 → LaunchDepth.Visit → 𝓡) (M : ℝ) : Prop where
  bound {z v} : ‖z‖ < 1 → C.Valid v → ‖a z v‖ ≤ M
  congr {z v w} : ‖z‖ < 1 → C.Valid v → C.Valid w →
    v.Same LaunchDepth.Mask.clear w → a z v = a z w
  family {I : Type} {I₀ : ℕ → Type} [Model I I₀] {v : I → LaunchDepth.Visit} {S : Set I} {z} :
    ‖z‖ < 1 → LaunchDepth.Visit.Family v S → (∀ i ∈ S, C.Valid (v i)) →
    NearlyInternalOn (fun i => a z (v i)) S
  sparse {z v} : ‖z‖ < 1 → C.Valid v → ∀ l r, r ≤ C.d.cap →
    C.sh.fit (fun θ => a z (v.turn (C.s.ripple l r θ))) 0
  disc {v} : C.Valid v → Disc (fun z => a z (v.turn (C.counter z)))

abbrev Letter := {a // C.Hums a 1}

variable {C} in
def Hums.normalize {a M} (h : C.Hums a M) {c : 𝓡} (hc : ‖c‖ * M ≤ 1) :
    C.Letter :=
  ⟨fun z v => c * a z v, {
    bound hz hv := (norm_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left (h.bound hz hv) (norm_nonneg _)).trans hc)
    congr hz hv hw e := congrArg (c * ·) (h.congr hz hv hw e)
    family hz f hv := (NearlyInternalOn.const _).mul (h.family hz f hv)
    sparse hz hv l r le := C.sh.const_mul c (h.sparse hz hv l r le)
    disc hv := (Disc.const _).mul (h.disc hv) }⟩

def voice (z : 𝓡) (δ : Hyper ℕ → 𝓡) : Voice C.Letter :=
  fun o t a => a.1 z ((LaunchDepth.Screen.visit o t).turn δ)

def run (U : Schedule Spot) (u z : 𝓡) (δ : Hyper ℕ → 𝓡) : Follow C.Letter :=
  play (C.voice z δ) U u 0

/-- A schedule with the semantics of a symmetric schedule. -/
structure Tuned (U : Schedule Spot) : Prop where
  fits : C.Fits U
  substitute : ∃ V, C.Fits V ∧ C.d.w.Sym V ∧
    ∀ {X I} (a : Action Spot X I), a.allowed = C.d.allowed →
      a.Laws → a.Same U V

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {U : Schedule Spot} {u z : 𝓡} {δ : Hyper ℕ → 𝓡} {f : Expr C.Letter}

theorem ni {S} (hz : ‖z‖ < 1) {δ : I → Hyper ℕ → 𝓡}
    (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ))
    {o : I → HSpot} {t : I → 𝓡}
    (ho : NearlyInternalOn o S) (ht : NearlyInternalOn t S)
    (h : ∀ i ∈ S, (o i, t i) ∈ Follow.Visiting C.d.allowed)
    (a : C.Letter) :
    NearlyInternalOn (fun i => C.voice z (δ i) (o i) (t i) a) S := by
  have r := (LaunchDepth.Screen.visit_family ho ht).turn hδ
  exact a.2.family hz r fun i hi => ⟨(h i hi).1, r.angle_at hi,
    LaunchDepth.Screen.time_mem _ (h i hi).2⟩

theorem legal (hz : ‖z‖ < 1) (hδ : NearlyInternal δ) : Legal C.d.allowed (C.voice z δ) where
  ni := C.ni hz (hδ.after NearlyInternalOn.id.snd)
    NearlyInternalOn.id.fst NearlyInternalOn.id.snd fun _ hi => hi
  bound ho ht a := a.2.bound hz ((LaunchDepth.Screen.visit_valid ho ht).turn hδ)

theorem family (hU : C.Fits U) (u) (hz : ‖z‖ < 1)
    {δ : I → Hyper ℕ → 𝓡} {S}
    (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ)) :
    Follow.Family C.d.allowed (fun i => C.run U u z (δ i)) S :=
  ⟨fun _ _ => hU, .const _, fun _ => .const 0, .const _,
    C.ni hz (δ := fun r => δ r.1)
      (hδ.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
        (fun _ h => ⟨h.1.1, trivial⟩))
      NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd fun _ h => h.2⟩

private theorem congr {V δ'} (u) (hz : ‖z‖ < 1)
    (hU : C.Fits U) (hV : C.Fits V)
    (hδ : NearlyInternal δ) (hδ' : NearlyInternal δ') (len : U.length = V.length)
    (eq : ∀ q ∈ Iio U.length ×ˢ LaunchDepth.collar, (U.get q.1).dur = (V.get q.1).dur ∧
      ((LaunchDepth.Rate.atSlot U q).turn δ).Same LaunchDepth.Mask.clear
        ((LaunchDepth.Rate.atSlot V q).turn δ')) :
    (C.run U u z δ).arrive = (C.run V u z δ').arrive := by
  refine ((C.legal hz hδ).fit hU u 0).congr
    ((C.legal hz hδ').fit hV u 0) len rfl fun i hi t ht f x => ?_
  let q := (i, t)
  have hq : q ∈ Iio U.length ×ˢ LaunchDepth.collar :=
    ⟨hi, LaunchDepth.Icc_collar ht⟩
  have a := (LaunchDepth.Rate.valid_slot hU hq).turn hδ
  have b := (LaunchDepth.Rate.valid_slot hV (len ▸ hq)).turn hδ'
  change (u * (U.get i).dur.col) * f.eval
    (fun k => k.1 z ((LaunchDepth.Rate.atSlot U q).turn δ)) x =
    (u * (V.get i).dur.col) * f.eval
    (fun k => k.1 z ((LaunchDepth.Rate.atSlot V q).turn δ')) x
  rw [show (U.get i).dur = _ from (eq q hq).1]
  exact congrArg (fun r => _ * f.eval r x)
    (funext fun k => k.2.congr hz a b (eq q hq).2)

/-- Sparse responses by structural induction. -/
private theorem sparse (f : Expr C.Letter) (hu : ‖u‖ < 1) (hz : ‖z‖ < 1)
    (hU : C.Fits U) (hδ : NearlyInternal δ) (l r) (le : r ≤ C.d.cap) :
    C.sh.fit (fun θ => (C.run U u z (δ + C.s.ripple l r θ)).arrive f) 0 := by
  let p θ := C.run U u z (δ + C.s.ripple l r θ)
  let T := canvas U
  have fit := C.cap.mono le
  have fam : Follow.Family C.d.allowed p univ :=
    C.family hU u hz ((hδ.after NearlyInternalOn.id.snd).add (C.s.niOn_ripple
      (.const l) (.const r) (fun _ _ => fit) NearlyInternalOn.id.fst NearlyInternalOn.id.snd))
  let Reads g := ∀ q ∈ T.slots, C.sh.fit (fun θ => (p θ).read g q) 0
  have flow {g} (r' : Reads g) q (hq : q ∈ T.times) :
      C.sh.fit (fun θ => (p θ).flow q g) 0 := by
    refine C.sh.add (C.sh.const 0) (C.sh.tape (T := T) (A := 1) hU.length
      (v := fun θ => (p θ).speed g)
      (fun y hy => C.sh.const_mul (u * (U.get y.1).dur.col) (r' y hy)) (fam.speed g) ?_ hq)
    exact fun θ q hq => (C.legal hz (hδ.add (C.s.ni_ripple l fit θ))).speed
      hU unit_zero hu.le _ hq
  have all g : Reads g := by
    induction g with
    | letter k =>
      intro q hq
      change C.sh.fit (fun θ => k.1 z
        ((LaunchDepth.Rate.atSlot U q).turn (δ + C.s.ripple l r θ))) 0
      simp only [LaunchDepth.Visit.turn_add]
      exact k.2.sparse hz ((LaunchDepth.Rate.valid_slot hU hq).turn hδ) l r le
    | mul _ _ ih ik => exact fun q hq => C.sh.mul0 (ih q hq) (ik q hq)
    | prim _ ih => exact fun q hq => flow ih q (T.slots_subset_times hq)
  exact flow (all f) _ T.end_mem

private theorem signal (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) (f) :
    LaunchDepth.Rate.Signal C.d C.s LaunchDepth.Mask.clear C.sh
      (fun U δ => (C.run U u z δ).arrive f) where
  valid := C.valid
  m := C.m
  cap := C.cap
  notch := C.notch
  congr hU hV hδ hδ' len eq := congrFun (C.congr u hz hU hV hδ hδ' len eq) _
  ni hU hδ := (C.family hU u hz hδ).arrive f
  sparse := C.sparse f hu hz
  action hδ same := same _ rfl (C.legal hz hδ).laws hu unit_zero f

theorem endpoint (t : C.Tuned U) (hu : ‖u‖ < 1) :
    Plot (fun z => (C.run U u z 0).arrive) := by
  obtain ⟨V, hV, sym, sub⟩ := t.substitute
  have leg {z} (hz : ‖z‖ < 1) : Legal C.d.allowed (C.voice z (C.counter z)) :=
    C.legal hz (C.s.ni_ripple _ C.cap _)
  have plot : Plot (fun z => (C.run V u z (C.counter z)).arrive) :=
    (play_plot hV unit_zero.plot ((BDisc.const _).weaken hu.le)
      (fun _ => leg)
      (fun _ ho _ ht a => ⟨fun hr => a.2.disc (LaunchDepth.Screen.visit_valid ho ht) _ hr,
        fun hz => (leg hz).bound ho ht a⟩)).1
  intro f
  refine (plot f).congr fun z hz => ?_
  have ni : NearlyInternal (0 : Hyper ℕ → 𝓡) := .const 0
  have eq := (C.signal hu hz f).sweep hV ni (LaunchDepth.Rate.cyclic_all sym) (-(C.speed * z))
  rw [zero_add] at eq
  have h := C.legal hz ni
  exact eq.trans (sub _ rfl h.laws hu unit_zero f).symm

end Octave

/-! ## On the physical clock

Build a Source in the pigment sense. The actual duration multiplier β
need not be tiny. We represent each generated field up to one constant
factor by the reading of an expression on the same schedule at a tiny
**nonzero** clock. This is possible since we left additions out of the
expressions. -/

open Pigment

structure Showtime (a b : 𝓡) where
  U : Schedule Spot
  β : 𝓡
  positive : 0 < β
  tick : ℝ
  performs : U.Performs tick
  end_eq : a + β * U.time = b
  u : 𝓡
  small : ‖u‖ < 1
  ne : u ≠ 0

namespace Showtime
variable {a b : 𝓡} (E : Showtime a b)

abbrev T := E.U.runs
def date (t : 𝓡) := a + E.β * t
def undo (t : 𝓡) := (t - a) / E.β
def stamp (q : LaunchDepth.Slot) := E.date (E.T.stamp q.1 q.2)
def window := Iio E.U.length ×ˢ Icc (0 : 𝓡) 1

theorem len : E.T.n = E.U.length := E.performs.runs_n

theorem mono : StrictMono E.date :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h E.positive) a

theorem left : E.date E.T.start = a := by rw [E.performs.runs_start, date, mul_zero, add_zero]

theorem right : E.date E.T.stop = b := by rw [E.performs.runs_stop]; exact E.end_eq

include E in
theorem le : a ≤ b :=
  E.left.symm.trans_le ((E.mono E.T.start_lt_stop).le.trans_eq E.right)

theorem undo_eq (t) : E.date (E.undo t) = t := by
  rw [date, undo, mul_div_cancel₀ _ E.positive.ne', add_sub_cancel]

theorem mem_iff (t) : E.date t ∈ Icc a b ↔ t ∈ E.T.span := by
  change _ ↔ E.T.start ≤ t ∧ t ≤ E.T.stop
  rw [← E.mono.le_iff_le, E.left, ← E.mono.le_iff_le (a := t), E.right]
  rfl

theorem mem {q} (hq : q ∈ E.window) : E.stamp q ∈ Icc a b :=
  let hi : q.1 < E.T.n := E.len.symm ▸ hq.1
  (E.mem_iff _).mpr (E.T.seg_subset hi (E.T.stamp_mem hi hq.2))

theorem maps_undo : MapsTo E.undo (Icc a b) E.T.span :=
  fun x hx => (E.mem_iff _).mp (by rwa [E.undo_eq])

theorem phase {i} (hi : i < E.T.n) {t} (ht : E.undo t ∈ E.T.seg i) :
    (i, E.T.phase i (E.undo t)) ∈ E.window ∧
      E.stamp (i, E.T.phase i (E.undo t)) = t := by
  exact ⟨⟨E.len ▸ hi, E.T.phase_mem hi ht⟩, by rw [stamp, E.T.stamp_phase hi, E.undo_eq]⟩

theorem cover {t} (ht : t ∈ Icc a b) : ∃ q ∈ E.window, E.stamp q = t :=
  ⟨_, E.phase (E.T.idx_lt _) (E.T.seg_idx (E.maps_undo ht))⟩

theorem ni {f : 𝓡 → 𝓡} (h : NearlyInternalOn (fun q => f (E.stamp q)) E.window) :
    NearlyInternalOn f (Icc a b) := by
  have n (S) : NearlyInternalOn E.undo S :=
    (NearlyInternalOn.id.sub (.const _)).div (.const _) fun _ _ => E.positive.ne'
  refine E.T.niOn_idx (f := fun _ => f) (n _) E.maps_undo ?_ (fun _ _ _ _ _ => rfl)
  exact (h.comp (NearlyInternalOn.id.fst.prod (E.T.niOn_phase NearlyInternalOn.id.fst
    ((n univ).comp NearlyInternalOn.id.snd (fun _ _ => trivial)) (fun _ hp => hp.1)))
    (fun _ hp => (E.phase hp.1 hp.2.2).1)).congr fun _ hp =>
      congrArg f (E.phase hp.1 hp.2.2).2.symm

/-- Physical primitive as a trail on the schedule's grid and slots. -/
theorem trail {f : 𝓡 → 𝓡} (nf : NearlyInternalOn f (Icc a b)) :
    let g t := intervalIntegral a t f
    Follow.Trail E.U.length
      (fun i => g (E.date (E.T.t i)))
      (fun q => g (E.stamp q))
      (fun q => (E.β * E.T.dur q.1) * f (E.stamp q)) := by
  intro g
  have ng : NearlyInternalOn g (Icc a b) :=
    NearlyInternalOn.ci (nf.comp NearlyInternalOn.id.snd fun _ hp => from_start hp.1 hp.2)
      (.const _) .id
  rw [← E.len]
  have m {i} (hi : i < E.T.n) : MapsTo (fun r => E.stamp (i, r)) (Icc 0 1) (Icc a b) :=
    fun _ ht => E.mem ⟨E.len ▸ hi, ht⟩
  have nd : NearlyInternal E.date := (NearlyInternalOn.const _).add
    ((NearlyInternalOn.const _).mul NearlyInternalOn.id)
  refine {
    grid := ng.comp (nd.after E.T.ni)
      (fun _ hi => (E.mem_iff _).mpr ⟨E.T.mono zero_le hi, E.T.mono hi le_rfl⟩)
    slot {i} hi := ng.comp
      (nd.after (E.T.niOn_stamp (.const i) NearlyInternalOn.id (fun _ _ => hi))) (m hi)
    left _ := by rw [stamp, E.T.stamp_zero]
    right _ := by rw [stamp, E.T.stamp_one]
    der {i t} hi ht := ?_ }
  have d : HasDerivAt (fun r => E.stamp (i, r)) (E.β * E.T.dur i) t := by
    have d₀ := (hasDerivAt_id' t).const_mul (E.T.dur i)
    rw [mul_one] at d₀
    exact ((d₀.const_add (E.T.t i)).const_mul E.β).const_add a
  exact (hasDerivWithinAt_intervalIntegral ordConnected_Icc nf (left_mem_Icc.mpr E.le)
    (m hi ht)).scomp (h := fun r => E.stamp (i, r)) t d.hasDerivWithinAt (m hi)

variable (C : Octave)

abbrev run (z : 𝓡) := C.run E.U E.u z 0

structure Sounds (f : 𝓡 × 𝓡 → 𝓡) : Prop where
  raw : Raw a b f
  launch : Disc (fun z => f (a, z))
  gate : Disc (fun z => f (b, z))
  word : ∃ g c, ∀ z, ‖z‖ < 1 → ∀ q ∈ E.window,
    f (E.stamp q, z) = c * (E.run C z).read g q

theorem fit (t : C.Tuned E.U) {z} (hz : ‖z‖ < 1) :
    Follow.Fit C.d.allowed (E.run C z) :=
  (C.legal hz (show NearlyInternal (0 : Hyper ℕ → 𝓡) from .const _)).fit t.fits _ _

variable {E C} {f g : 𝓡 × 𝓡 → 𝓡}

theorem Sounds.mul (hf : E.Sounds C f) (hg : E.Sounds C g) :
    E.Sounds C (fun p => f p * g p) := by
  obtain ⟨u, c, h⟩ := hf.word
  obtain ⟨v, d, k⟩ := hg.word
  exact ⟨hf.raw.mul hg.raw, hf.launch.mul hg.launch, hf.gate.mul hg.gate,
    .mul u v, c * d, fun _ hz _ hq => by rw [h _ hz _ hq, k _ hz _ hq]; exact mul_mul_mul_comm ..⟩

theorem Sounds.primitive (hf : E.Sounds C f) (t : C.Tuned E.U) :
    E.Sounds C (prim a f) := by
  obtain ⟨g, c, h⟩ := hf.word
  let r := E.β * c / E.u
  have m (z) (hz : ‖z‖ < 1) :
      prim a f (b, z) = r * (E.run C z).arrive g ∧
      ∀ q ∈ E.window, prim a f (E.stamp q, z) = r * (E.run C z).read (.prim g) q := by
    let p := E.run C z
    have fit := E.fit C t hz
    have trail := E.trail (hf.raw.ni z hz)
    have path := (fit.runs g).smul r
    have z0 : prim a f (E.date (E.T.t 0), z) = r * p.flow (0, 0) g := by
      change prim a f (E.date E.T.start, z) = r * (E.run C z).flow (0, 0) g
      rw [E.left, prim, intervalIntegral_same, Follow.start]
      exact (mul_zero _).symm
    have e (q) (hq : q ∈ E.window) :
        E.β * E.T.dur q.1 * f (E.stamp q, z) = r * p.speed g q := by
      rw [h _ hz _ hq, E.performs.runs_dur hq.1]
      let d := (E.U.get q.1).dur.col
      let x := p.read g q
      change E.β * d * (c * x) = r * (E.u * d * x)
      rw [mul_mul_mul_comm, mul_assoc E.u, ← mul_assoc r,
        show r * E.u = _ from div_mul_cancel₀ _ E.ne]
    obtain ⟨k, l⟩ := trail.matching fit.small path z0 (fun q => e q)
    refine ⟨?_, fun _ hq => (l hq).symm⟩
    have right : E.date (E.T.t E.U.length) = b := E.len ▸ E.right
    exact (congrArg (fun x => prim a f (x, z)) right.symm).trans (k _ le_rfl).symm
  exact ⟨hf.raw.integrate, (Disc.const 0).congr (fun _ _ => (intervalIntegral_same ..).symm),
    ((Disc.const r).mul (C.endpoint t E.small g).disc).congr (fun z hz => (m z hz).1.symm),
    .prim g, r, fun z hz => (m z hz).2⟩

variable (E)

/-- Physical visit of a schedule slot. -/
def visit (q : LaunchDepth.Slot) := LaunchDepth.Screen.visit (E.U.get q.1).atom q.2

variable {E}

theorem slot_time {q} (hq : q ∈ E.window) :
    LaunchDepth.Reader.evtTime (E.U.get q.1) q.2 = q.2 :=
  ite_eq_right (E.performs.keeps _ (Hyper.get_mem hq.1)).pos.asymm

theorem Sounds.letter (t : C.Tuned E.U) (k : C.Letter)
    (eq : ∀ z, ‖z‖ < 1 → ∀ q ∈ E.window, f (E.stamp q, z) = k.1 z (E.visit q))
    (l : Disc (fun z => f (a, z))) (r : Disc (fun z => f (b, z))) :
    E.Sounds C f := by
  have val {q} (hq : q ∈ E.window) : C.Valid (E.visit q) :=
    LaunchDepth.Screen.visit_valid (t.fits.atom (Hyper.get_mem hq.1))
      (LaunchDepth.Icc_collar hq.2)
  refine ⟨⟨?_, 1, ?_⟩, l, r, .letter k, 1, ?_⟩
  · intro z hz
    have fam : LaunchDepth.Visit.Family E.visit E.window := by
      unfold visit
      exact LaunchDepth.Screen.visit_family (I := LaunchDepth.Slot) (S := E.window)
        (s := fun q => (E.U.get q.1).atom) (t := Prod.snd)
        (by ni_hyper; exact NearlyInternalOn.id.fst)
        NearlyInternalOn.id.snd
    exact E.ni ((k.2.family hz fam fun _ => val).congr fun _ => eq z hz _)
  · rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain ⟨q, hq, rfl⟩ := E.cover ht
    rw [eq _ hz _ hq]
    exact k.2.bound hz (val hq)
  · intro z hz q hq
    rw [eq _ hz _ hq, one_mul]
    change _ = k.1 z ((LaunchDepth.Screen.visit (E.U.get q.1).atom
      (LaunchDepth.Reader.evtTime (E.U.get q.1) q.2)).turn 0)
    rw [slot_time hq]
    change _ = k.1 z ((E.visit q).turn 0)
    simp [LaunchDepth.Visit.turn]

def source (t : C.Tuned E.U) : Source a b where
  le := E.le
  gen := E.Sounds C
  raw := Sounds.raw
  mul := Sounds.mul
  primitive h := h.primitive t
  ends h r hr := by
    rcases hr with rfl | hr
    · exact h.launch
    rw [mem_singleton_iff.mp hr]
    exact h.gate
  static {g} h := by
    have k : C.Hums (fun z _ => g z) 1 :=
      ⟨fun hz _ => h.norm_le hz, fun _ _ _ _ => rfl,
        fun _ _ _ => .const _, fun _ _ _ _ _ => C.sh.const _, fun _ => h.disc⟩
    exact Sounds.letter t ⟨_, k⟩ (fun _ _ _ _ => rfl) h.disc h.disc

theorem glows (t : C.Tuned E.U)
    {k M} (h : C.Hums k M)
    (eq : ∀ z, ‖z‖ < 1 → ∀ q ∈ E.window, f (E.stamp q, z) = k z (E.visit q))
    (l : Disc (fun z => f (a, z))) (r : Disc (fun z => f (b, z))) :
    (source t).hue.glows f :=
  Span.normalize M fun c hc => Span.basic
    (Sounds.letter t (h.normalize hc) (fun _ hz _ hq => congrArg (c * ·) (eq _ hz _ hq))
      ((Disc.const _).mul l) ((Disc.const _).mul r))

end Showtime
end PressureFeedback.MovingDomain.Ink

end

end OAI.MathematicalPhysics.NavierStokes
