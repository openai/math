module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFireAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI

-- internal

/-!
# Firing theorem

After Circuit.Pricing. Supply the open sockets; evaluating for the specified
depth produces a run, by synchronous (Jacobi) iteration from
zero. No need to check its transient states on the whole circuit:
prove stabilization and bounds together on the ready sockets, by
induction comparing two consecutive iterations. Plots and
agreement propagate for *all* runs obeying the equations and
budgets, not just canonical evaluations.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

-- begin internal

section
namespace Furnace
open scoped EvRW Price
open Ep
open scoped CircuitArithmetic

def loss [Epoch] (n : ℕ) := (8 : ℝ)^n * cutBudget

theorem margin : Usually (loss (depthMax+1) < runBudget) := by
  have k : Early 21000000 (loss (depthMax+1)) :=
    ((Early.num (show 17000000 < 21000000 by decide)).map
      (fun n v => (8 : ℝ)^(n^100+1) * v)).ap (Early.big (by decide))
  exact k.lt_big

variable [Epoch]

theorem loss_mono : Monotone loss :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (Epoch.big_pos _).le

theorem loss_base (n : ℕ) : cutBudget ≤ loss n := by
  simpa only [loss, pow_zero, one_mul] using loss_mono (Nat.zero_le n)

theorem loss_succ (n : ℕ) : loss (n+1) = 8 * loss n := by
  unfold loss
  rw [pow_succ', mul_assoc]

variable {x : ℝ} {g : ℋ Gate} {i : ℋ Addr}
  {f : ℋ LF} {c : ℋ (Socket → Tape)} {n : ℕ}

/-- Response to a run on a socket at receipt epoch. -/
def reply [Cur] (g : Gate) (i : Addr) (f : LF) (r : Run) (j : ℤ) :=
  let k := j - g.shift i
  g.step f k (r.input g k) i

theorem reply_at [Cur] (g : Gate) (i : Addr) (f : LF) (r : Run) (k : ℤ) :
    reply g i f r (k + g.shift i) = g.step f k (r.input g k) i := by
  simp only [reply, add_sub_cancel_right]

def frame [Cur] (f : LF) (c : Socket → Tape) (n : ℕ) : Run :=
  let out := (jacobi f c)^[n] 0
  ⟨f, drawn c out, out⟩

variable [Designed]

/-- Two consecutive iterations are stabilized on a tape. -/
structure Pair (x : ℝ) (n : ℕ) (v w : ℋ Tape) : Prop where
  first : TapeOK x (-loss n) v
  second : TapeOK x (-loss n) w
  similar : K.TSimilar v w

variable [Pricing]

omit [Designed] in
theorem match_step (hg : OnBoard g) (hi : Ev (i ∈ g.links)) (j : ℋ ℤ)
    {u v : ℋ Feed} {p : ℝ} (d : StepData x p g f u) (d' : StepData x p g f v)
    (e : FedEq g.ins u v) :
    K.TrSimilar (g.step f j u i) (g.step f j v i) := by
  have he : RefTime.here.Agrees (rootView (.gate g.addr) j) f f :=
    RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero
  simpa only [RefTime.here, add_zero] using
    (Pricing.step hg j hi).sync d d' he (RefTime.here_has _) e

variable [Ladder]

section
variable (hf : InputOK x f c) (hm : loss (depthMax+1) < runBudget)
include hf hm

omit [Designed] in
theorem next_pair (hn : n ≤ depthMax) (hg : OnBoard g) (hi : Ev (i ∈ g.links))
    {r r' : ℋ Run}
    (h : ∀ a : ℋ Addr, Ev (a ∈ g.ins) →
      Pair x n (r.take (g.consumes a)) (r'.take (g.consumes a))) :
    Pair x (n+1) (reply g i f r) (reply g i f r') := by
  have lo : -stepBudget ≤ -loss n := by
    price only [(loss_mono (Nat.le_succ_of_le hn)).trans hm.le]
  have hi' : -loss n ≤ -rowSlack := by price only [loss_base n]
  have step (r : ℋ Run)
      (ok : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → TapeOK x (-loss n) (r.take (g.consumes a))) :
      (∀ j : ℋ ℤ, StepData x (-loss n) g f (r.input g j)) ∧
      TapeOK x (-loss (n+1)) (reply g i f r) := by
    have d (j : ℋ ℤ) : StepData x (-loss n) g f (r.input g j) :=
      ⟨hg, hf.cap.2, lo, hf.good, fun ha => (ok _ ha j).safe⟩
    refine ⟨d, fun j => ?_⟩
    have p := Pricing.step hg (j - g.shift i) hi
    rw [loss_succ, ← mul_neg]
    exact ⟨p.safe (d _) hf.cap hi', p.real (d _) fun _ ha => (ok _ ha _).real⟩
  obtain ⟨d, ok⟩ := step r fun _ ha => (h _ ha).first
  obtain ⟨d', ok'⟩ := step r' fun _ ha => (h _ ha).second
  exact ⟨ok, ok', fun _ => match_step hg hi _ (d _) (d' _) fun _ ha => (h _ ha).similar _⟩

theorem fire_exec : Exec x (fire f c) := by
  let r (n : ℕ) : ℋ Run := frame f c n
  change Exec x (r (depthMax+1))
  have give (n : ℕ) {g : ℋ Gate} (hg : OnBoard g) {i : ℋ Addr} (hi : Ev (i ∈ g.links)) :
      Ev ((r (n+1)).give (g.sends i) = reply g i f (r n)) := by
    evt [hg.send hi] with e
    simp only [r, frame, Function.iterate_succ_apply', jacobi, e]
    rfl
  let T (n : ℕ) (s : ℋ Socket) := Pair x n ((r n).take s) ((r (n+1)).take s)
  let G (n : ℕ) (s : ℋ Socket) := Pair x n ((r n).give s) ((r (n+1)).give s)
  have op (n : ℕ) (s : ℋ Socket) (hs : Ev s.Open) :
      Ev ((r n).take s = c s) := by evt [hs]; exact ite_eq_left hs
  have wire (n : ℕ) (s : ℋ Socket) (hs : Ev (¬ s.Open)) :
      Ev ((r n).take s = (r n).give s) := by evt [hs]; exact ite_eq_right hs
  suffices h :
      (∀ s : ℋ Socket, Ev (s ∈ layout.takes) → T depthMax s) ∧
      (∀ s : ℋ Socket, Ev (s ∈ layout.gives) → G (depthMax+1) s) by
    refine ⟨hf.cap, hf.good, fun {s} hs => ?_, fun {s} hs => ?_, fun {g} hg j {i} hi => ?_,
      fun {_} _ hs => .of_eq (wire _ _ hs)⟩
    · exact (h.1 s hs.taken).second.mono le_rfl
        (neg_le_neg ((loss_mono (Nat.le_succ _)).trans hm.le))
    · exact (h.2 s hs).first.mono le_rfl (neg_le_neg hm.le)
    · have e := (h.2 _ (hg.sends hi)).similar (j + g.shift i)
      evrw [give (depthMax+1) hg hi] at e
      simp only [reply_at] at e
      exact e
  refine Installed.all.progress T G ?_ ?_ ?_
  · intro n _ s hs
    have o := Boundary.whole.mp hs
    have t := (hf.ok o).mono le_rfl (neg_le_neg (loss_base n))
    unfold T
    evrw [op n s o.2, op (n+1) s o.2]
    exact ⟨t, t, .refl⟩
  · intro n hn g hg t i hi s e
    unfold G
    evrw [← e, give n hg hi, give (n+1) hg hi]
    exact next_pair hf hm hn hg hi t
  · intro n _ s _ _ hs v
    unfold T
    evrw [wire (n+1) s hs, wire (n+1+1) s hs]
    exact v

end

/-! ## Plots and agreement propagation -/

omit [Pricing] [Ladder] [Designed] in
theorem response {r : ℋ Run} (hr : Exec x r) (hg : OnBoard g) (hi : Ev (i ∈ g.links)) :
    K.TSimilar (r.give (g.sends i)) (reply g i r.lf r) := by
  intro j
  simpa only [Run.output, sub_add_cancel] using! hr.eqn hg (j - g.shift i) hi

theorem plots {m : PlotKind} {r : ℋ (ℝ → Run)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Exec x (r t))
    (hf : lfView.Plot m (fun t => (r t).lf))
    (hc : ∀ s : ℋ Socket, OpenSocket s → K.TPlots m (fun t => (r t).take s)) :
    RunPlots m r := by
  let T (s : ℋ Socket) := K.TPlots m (fun t => (r t).take s)
  let G (s : ℋ Socket) := K.TPlots m (fun t => (r t).give s)
  suffices p : (∀ s : ℋ Socket, Ev (s ∈ layout.takes) → T s) ∧ (∀ s : ℋ Socket, Live s → G s) from
    ⟨hf, fun hs => p.1 _ hs.taken, fun hs => p.2 _ hs⟩
  refine Installed.all.propagate T G (fun s hs => hc s (Boundary.whole.mp hs)) ?_ ?_
  · intro g hg pt i hi s e
    unfold G
    evrw [← e]
    have out : K.TPlots m (fun t => reply g i (r t).lf (r t)) := by
      intro j
      exact (Pricing.step hg (j - g.shift i) hi).plot
        (u := fun t => (r t).input g (j - g.shift i))
        (fun t ht => (h t ht).core_data hg _) hf
        (fun a ha => pt a ha (j - g.shift i))
    exact out.of_similar fun t ht => (response (h t ht) hg hi).symm
  · intro s _ hs ne pg
    exact Scale.TPlots.of_similar pg fun t ht => ((h t ht).join hs ne).symm

omit [Pricing] [Ladder] in
theorem direction (hg : OnBoard g) (hi : Ev (i ∈ g.links)) : Ev (0 ≤ g.shift i) := by
  evt [hg.discipline, hi] with d hi
  have pos := lt_of_lt_of_le zero_lt_one (d.delay i hi).1
  have hp := Real.log_pos K.one_lt
  refine mark_strictMono.le_iff_le.mp ?_
  rw [mark_zero]
  exact ((div_pos_iff_of_pos_right hp).mp pos).le

theorem ok (hm : loss (depthMax+1) < runBudget) : Firing where
  exec h := fire_exec h hm
  plots := plots
  fire_plots h hf hc :=
    plots (fun t ht => fire_exec (h t ht) hm) hf fun s hs =>
      (hc s hs).of_similar fun t _ => .of_eq (hs.2.mono fun op => (take_fire _ _ _ op).symm)
  agree hg _ _ hf hf' ha j u v h i hi at_out :=
    have at_j := at_out.epoch (j := j)
      ((direction hg hi).mono fun l => le_add_of_nonneg_right l)
    have margin' : -stepBudget ≤ -runBudget := by price only
    (Pricing.step hg j hi).sync
      ⟨hg, le_rfl, margin', hf, fun hk => (h _ hk).1.safe⟩
      ⟨hg, le_rfl, margin', hf', fun hk => (h _ hk).2.1.safe⟩
      (ha j) at_out fun k hk => (h k hk).2.2 at_j
  sync := by
    intro l hl τ x y r r' hr hr' ha hb
    refine hl.propagate (fun s => τ.TSync (r.take s) (r'.take s))
      (fun s => τ.TSync (r.give s) (r'.give s)) hb ?_ ?_
    · intro g h take i hi s e
      evrw [← e]
      exact (ha g h).give_tape hr hr' (hl.member h) take hi
    · intro s hs _ shut out
      have v := hl.takes hs
      exact out.of_similar (hr.join v shut).symm (hr'.join v shut).symm
  through := by
    intro l hl x y r r' hr hr' he n hb
    refine hl.propagate (fun s => K.TThrough n (r.take s) (r'.take s))
      (fun s => K.TThrough n (r.give s) (r'.give s)) hb ?_ ?_
    · intro g h take i hi s e j at_j
      have hg := hl.member h
      evrw [← e]
      refine (response hr hg hi j).trans (Scale.TrSimilar.trans ?_ (response hr' hg hi _).symm)
      simp only [reply]
      have back : Ev (j - g.shift i ≤ n) := by
        evt [direction hg hi, at_j] with hd hj
        exact (sub_le_self _ hd).trans hj
      have d := (hr.core_data hg (j - g.shift i)).core_top
      have d' := (hr'.core_data hg (j - g.shift i)).core_top
      evrw [he] at d
      evrw [he]
      exact match_step hg hi _ d d' fun a wa => take a wa _ back
    · intro s hs _ shut out j at_j
      have v := hl.takes hs
      exact (hr.join v shut j).trans ((out j at_j).trans (hr'.join v shut _).symm)

end Furnace
end

-- end internal

/-- Run the circuit by finite iteration; plots; locality and causality. -/
public theorem firing : Usually Firing := /-impl-/
  ((Ep.beamOK.and pricing).and Furnace.margin).mono fun ⟨⟨_, _⟩, hm⟩ => Furnace.ok hm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
