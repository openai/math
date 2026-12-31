module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitLocus

/-!
# Open-circuit propagation

* `Installed.progress`, `.propagate`: induction on socket
  inputs/outputs, also in any installed sublayout. Start from
  sockets taken at boundary (includes **all open sockets taken**).
* `Boundary`: on a supply-zone build with no input interface,
  boundary sockets are cuts produced in the sublayout.
* `Firing`: execution, propagation of plots and of agreement.
  See `Circuit.Firing` for the proof of `Usually Firing`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K layout Designed design_ok RefTime)
variable [Epoch]

/-- External input needed to evaluate a subcircuit at its own gates.
Either the producer is omitted or this is an open socket. -/
@[expose]
def Boundary (l : ℋ Layout) (s : ℋ Socket) : Prop :=
  Ev (s ∈ l.takes) ∧ Ev (s ∉ l.gives ∨ s.Open)

namespace Installed

variable [Designed] {l : ℋ Layout}

theorem takes {s : ℋ Socket} (hl : Installed l) (hs : Ev (s ∈ l.takes)) : Live s := by
  evt [hl, hs, design_ok.wired] with hl hs w
  rw [← w.balance]
  obtain ⟨g, hg, h⟩ := Layout.mem_takes.mp hs
  exact Layout.mem_takes.mpr ⟨_, Multiset.mem_of_le hl hg, h⟩

omit [Epoch] [Designed] in
private theorem give_link {s : ℋ Socket} (hs : Ev (s ∈ l.gives)) :
    ∃ g : ℋ Gate, Ev (g ∈ l) ∧ ∃ a : ℋ Addr, Ev (a ∈ g.links) ∧ Ev (g.sends a = s) := by
  refine ⟨(l.send s).1, ?_, (l.send s).2, ?_, ?_⟩
  · evt [hs]; exact (Layout.send_spec hs).1
  · evt [hs]; exact (Layout.send_spec hs).2.1
  · evt [hs]; exact (Layout.send_spec hs).2.2

omit [Designed] in
private theorem flow_ready {n : ℕ} {s : ℋ Socket} (hs : Live s)
    (h : Ev (Flow 0 n layout)) :
    Ev (Ready 0 layout n s) := by
  evt [hs, h]
  exact h _ hs

/-- Forward induction, allowing a loss budget depending on round.
`take` done through `depthMax`, `give` through `depthMax+1` (only
positive rounds). No need to specify congruence of predicates
under internal equivalence; instead, `step` lets you use its output
on any equivalent socket. -/
theorem progress (hl : Installed l)
    (take give : ℕ → (ℋ Socket) → Prop)
    (base : ∀ n, n ≤ depthMax → ∀ s : ℋ Socket, Boundary l s → take n s)
    (step : ∀ n, n ≤ depthMax → ∀ g : ℋ Gate, Ev (g ∈ l) →
      (∀ b : ℋ Addr, Ev (b ∈ g.ins) → take n (g.consumes b)) →
      ∀ a : ℋ Addr, Ev (a ∈ g.links) →
        ∀ s : ℋ Socket, Ev (g.sends a = s) → give (n+1) s)
    (wire : ∀ n, n+1 ≤ depthMax → ∀ s : ℋ Socket, Ev (s ∈ l.takes) →
      Ev (s ∈ l.gives) → Ev (¬s.Open) → give (n+1) s → take (n+1) s) :
    (∀ s : ℋ Socket, Ev (s ∈ l.takes) → take depthMax s) ∧
    (∀ s : ℋ Socket, Ev (s ∈ l.gives) → give (depthMax + 1) s) := by
  have aux : ∀ n, n ≤ depthMax → ∀ s : ℋ Socket, Ev (s ∈ l.takes) →
      Ev (Ready 0 layout n s) → take n s := by
    intro n
    induction n with
    | zero =>
      intro hn s hs h
      refine base 0 hn s ⟨hs, ?_⟩
      evt [h]
      exact .inr (.inl (by simpa only [Ready, Multiset.notMem_zero, false_or] using h))
    | succ n ih =>
      intro hn s hs h
      by_cases he : Ev (s ∉ l.gives ∨ s.Open)
      · exact base _ hn s ⟨hs, he⟩
      obtain ⟨hsg, ho⟩ : Ev (s ∈ l.gives) ∧ Ev (¬s.Open) := by
        simpa only [not_or, not_not, Ev.and_iff] using Ev.not_iff.mpr he
      obtain ⟨g, hg, a, ha, heq⟩ := give_link hsg
      refine wire n hn s hs hsg ho (step n (by omega) g hg ?_ a ha s heq)
      intro b hb
      apply ih (by omega) _ (by evt [hg, hb]; exact Layout.consumes_mem hg hb)
      evt [hl.member hg, hb, ha, ho, h, heq, design_ok.wired] with hg hb ha ho h heq w
      rw [Ready] at h
      rcases h with (h | h) | ⟨g', hg', hs', hr⟩
      · cases Multiset.notMem_zero _ h
      · cases ho (.inl h)
      · obtain ⟨b', hb', heq'⟩ := Gate.mem_give.mp hs'
        obtain ⟨rfl, _⟩ := w.sends_uniq hg ha hg' hb' (heq.trans heq'.symm)
        exact hr _ (Gate.consumes_mem hb)
  have t : ∀ s : ℋ Socket, Ev (s ∈ l.takes) → take depthMax s :=
    fun s hs => aux _ le_rfl s hs (flow_ready (hl.takes hs) design_ok.flow)
  refine ⟨t, ?_⟩
  intro s hs
  obtain ⟨g, hg, a, ha, he⟩ := give_link hs
  exact step _ le_rfl g hg
    (fun b hb => t _ (by evt [hg, hb]; exact Layout.consumes_mem hg hb)) a ha s he

/-- Forward induction without round numbers. -/
theorem propagate (hl : Installed l)
    (take give : (ℋ Socket) → Prop)
    (base : ∀ s : ℋ Socket, Boundary l s → take s)
    (step : ∀ g : ℋ Gate, Ev (g ∈ l) →
      (∀ b : ℋ Addr, Ev (b ∈ g.ins) → take (g.consumes b)) →
      ∀ a : ℋ Addr, Ev (a ∈ g.links) →
        ∀ s : ℋ Socket, Ev (g.sends a = s) → give s)
    (wire : ∀ s : ℋ Socket, Ev (s ∈ l.takes) →
      Ev (s ∈ l.gives) → Ev (¬s.Open) → give s → take s) :
    (∀ s : ℋ Socket, Ev (s ∈ l.takes) → take s) ∧
    (∀ s : ℋ Socket, Ev (s ∈ l.gives) → give s) :=
  hl.progress (fun _ => take) (fun _ => give) (fun _ _ => base)
    (fun _ _ => step) (fun _ _ => wire)

end Installed

namespace Boundary

variable [Designed] {l : ℋ Layout} {s : ℋ Socket}

theorem live (h : Boundary l s) (hl : Installed l) : Live s :=
  hl.takes h.1

theorem whole : Boundary layout s ↔ OpenSocket s := by
  constructor
  · intro h
    have hl := h.live Installed.all
    refine ⟨hl, ?_⟩
    evt [hl, h.2] with hl hr
    exact hr.resolve_left (not_not_intro hl)
  · exact fun h => ⟨h.1.taken, by evt [h.2] with ho; exact .inr ho⟩

variable {r : ℋ Addr} {ys : ℋ (Multiset Socket)} {d : ℋ ℕ}

/-- If a sealed supply box, boundary inputs are cut sockets of
the allowed supply zones, and are produced there. -/
theorem sealed (h : Boundary l s) (hl : Installed l) {z : Zone} (hz : z.Supply)
    (hb : Build z r 0 ys d l) :
    Ev (s ∈ l.gives ∧ s.cut ∧ s.zone.Sub z) := by
  have hg : Ev (s ∈ l.gives) := by
    evt [h.1, hb.wiring] with ht w
    rw [w.takes, add_zero] at ht
    rw [w.gives]
    exact Multiset.mem_add.mpr (.inl ht)
  obtain ⟨g, hg', a, ha, he⟩ := Installed.give_link hg
  evt [hg', ha, he, hg, h.2, hb.scope, (hl.member hg').discipline]
    with hm ha he hg h scope discipline
  have hz' := (discipline.output _ ha).zone
  rw [he] at hz'
  have hsub := hz' ▸ scope _ hm
  refine ⟨hg, ?_, hsub⟩
  rcases h.resolve_left (not_not_intro hg) with h | h
  · exact h
  · rw [h.1] at hsub
    rcases hz with rfl | rfl <;> cases hsub

theorem bank (h : Boundary l s) (hl : Installed l)
    (hb : Build .bank r 0 ys d l) : CutOf .bank l s := by
  evt [h.sealed hl (z := .bank) (.inl rfl) hb] with h
  refine ⟨h.1, h.2.1, ?_⟩
  have h' := h.2.2
  cases e : s.zone
  · rfl
  all_goals simp [e, Zone.Sub] at h'

theorem supply (h : Boundary l s) (hl : Installed l)
    (hb : Build .dac r 0 ys d l) :
    CutOf .bank l s ∨ CutOf .dac l s := by
  apply Ev.or_iff.mp
  evt [h.sealed hl (z := .dac) (.inr rfl) hb] with h
  have h' := h.2.2
  cases e : s.zone
  · exact .inl ⟨h.1, h.2.1, rfl⟩
  · exact .inr ⟨h.1, h.2.1, rfl⟩
  all_goals simp [e, Zone.Sub] at h'

end Boundary

/-- Execution and propagation theorems. -/
class Firing : Prop where
  exec {x : ℝ} {f : ℋ LF} {c : ℋ (Socket → Tape)}
      (h : InputOK x f c) :
    Exec x (Ep.fire f c)

  plots {m : PlotKind} {x : ℝ} {r : ℋ (ℝ → Run)}
      (h : ∀ t : ℋ ℝ, K.PlotDom m t → Exec x (r t))
      (hf : Ep.lfView.Plot m (fun t => (r t).lf))
      (hc : ∀ s : ℋ Socket, OpenSocket s → K.TPlots m (fun t => (r t).take s)) :
    RunPlots m r

  fire_plots {m : PlotKind} {x : ℝ} {f : ℋ (ℝ → LF)} {c : ℋ (ℝ → Socket → Tape)}
      (h : ∀ t : ℋ ℝ, K.PlotDom m t → InputOK x (f t) (c t))
      (hf : Ep.lfView.Plot m f)
      (hc : ∀ s : ℋ Socket, OpenSocket s → K.TPlots m (fun t => c t s)) :
    RunPlots m (fun t => Ep.fire (f t) (c t))

  /-- Agreement of LF through the views of a step suffices. -/
  agree {τ : RefTime} {g : ℋ Gate} (hg : OnBoard g) {f f' : ℋ LF}
      (hf : Ep.LFGood 0.051 1.004 f)
      (hf' : Ep.LFGood 0.051 1.004 f')
      (ha : ∀ i : ℋ ℤ, τ.Agrees (Ep.rootView (.gate g.addr) i) f f') :
    SyncStep τ g f f'

  /-- Sync given step agreement and boundary tape agreement. -/
  sync {l : ℋ Layout} (hl : Installed l)
      {τ : RefTime} {x y : ℝ} {r r' : ℋ Run}
      (hr : Exec x r) (hr' : Exec y r')
      (ha : ∀ g : ℋ Gate, Ev (g ∈ l) → SyncStep τ g r.lf r'.lf)
      (hb : ∀ s : ℋ Socket, Boundary l s → τ.TSync (r.take s) (r'.take s)) :
    (∀ s : ℋ Socket, Ev (s ∈ l.takes) → τ.TSync (r.take s) (r'.take s)) ∧
    (∀ s : ℋ Socket, Ev (s ∈ l.gives) → τ.TSync (r.give s) (r'.give s))

  /-- Agreement through a cut epoch, for fixed LF. -/
  through {l : ℋ Layout} (hl : Installed l)
      {x y : ℝ} {r r' : ℋ Run}
      (hr : Exec x r) (hr' : Exec y r')
      (he : Ev (r.lf = r'.lf))
      {n : ℋ ℤ}
      (hb : ∀ s : ℋ Socket, Boundary l s → K.TThrough n (r.take s) (r'.take s)) :
    (∀ s : ℋ Socket, Ev (s ∈ l.takes) → K.TThrough n (r.take s) (r'.take s)) ∧
    (∀ s : ℋ Socket, Ev (s ∈ l.gives) → K.TThrough n (r.give s) (r'.give s))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
