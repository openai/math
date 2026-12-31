module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusPass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Installing the circuits

Assemble the passing packages; verify the hypotheses
about the installed board, including filters.

Import this only downstream of the layout-checking proofs. After assembly,
we can use the validity of the design throughout placement and programming.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

section
namespace Install
open Fifth

/-! ## Fitting the bus and sender together -/

variable [Epoch]

section

def leads [Cur] : Multiset Socket := memList + driveList

def block [Cur] (i : Bool) : Layout := cond i senderLayout busLayout
def input [Cur] (i : Bool) : Multiset Socket := cond i driveList memList
def output [Cur] (i : Bool) : Multiset Socket := cond i 0 leads
def start (i : Bool) : ℕ := cond i packageDepth 0

theorem eq [Cur] : ∑ i, block i = layout := by
  rw [Fintype.sum_bool, add_comm]; rfl

theorem depth (h : 1 < Epoch.num 17000000) :
    packageDepth + packageDepth ≤ depthMax := by
  have le : 2 ≤ Epoch.num 17000000 ^ 20 :=
    le_trans h (Nat.le_self_pow (by decide) _)
  unfold packageDepth depthMax
  rw [← two_mul, show (100 : ℕ) = 20 + 80 by rfl, pow_add]
  exact Nat.mul_le_mul_right _ le

theorem plan [Cur] (d : packageDepth + packageDepth ≤ depthMax) :
    JoinPlan [] 0 0 depthMax Finset.univ input output (fun _ => packageDepth) leads start where
  hin := by rw [Fintype.sum_bool, add_comm, add_zero]; rfl
  hout := by rw [Fintype.sum_bool, add_comm]; rfl
  nodup := Multiset.nodup_add.mpr ⟨Multiset.Nodup.map memSock_injective (Finset.univ.nodup),
    Multiset.Nodup.map driveSock_injective drives.nodup,
    Multiset.disjoint_left.mpr (by
      intro _ m r
      obtain ⟨i, rfl⟩ := mem_memList.mp m
      obtain ⟨j, _, e⟩ := mem_driveList.mp r
      exact memSock_ne_driveSock i j e.symm)⟩
  slots _ h := by
    rcases Multiset.mem_add.mp h with m | r
    · obtain ⟨_, rfl⟩ := mem_memList.mp m
      exact Addr.slot_mem _ _
    · obtain ⟨_, _, rfl⟩ := mem_driveList.mp r
      exact Addr.slot_mem _ _
  end_le i _ := by
    cases i
    · exact (Nat.add_le_add_right (Nat.zero_le _) _).trans d
    · exact d
  feed i _ _ h := by
    cases i
    · obtain ⟨_, rfl⟩ := mem_memList.mp h
      exact .inr (.inl rfl)
    · exact .inr (.inr ⟨false, Finset.mem_univ _, pow_pos (Epoch.num_pos _) _,
        (zero_add packageDepth).le, Multiset.mem_add.mpr (.inr h)⟩)

variable (bus : BusPass busLayout) (send : SenderPass senderLayout)

include bus

theorem guards (s : ℋ Socket) (h : Ev (s ∈ leads ∧ s.cut)) :
    Guard (∑ i, block i) s := by
  obtain ⟨i, e⟩ : ∃ i : ℋ FIndex, Ev (memSock i = s) := Ev.exists_iff.mp (by
    evt [h]
    rcases Multiset.mem_add.mp h.1 with m | r
    · exact mem_memList.mp m
    · obtain ⟨_, _, e⟩ := mem_driveList.mp r
      have cut := h.2
      rw [← e] at cut
      cases cut)
  refine (bus.2 i).extend ?_ e
  evt []
  rw [Fintype.sum_bool]
  exact fun _ h => Multiset.mem_add.mpr (.inr h)

include send

theorem blocks (i : ℋ Bool) :
    BoxPass (Addr.child [] i) (input i) (output i) packageDepth (block i) := by
  have c : Ev (i = false ∨ i = true) := by
    evt []; cases i <;> simp
  rcases Ev.or_iff.mp c with e | e
  · exact (bus.1.of_change (z' := .bus) (by
      evt [e]; rw [e]; exact ⟨.refl _, rfl, rfl, rfl, le_rfl, rfl⟩)).toBoxPass
  · exact (Build.of_change send (z' := .send true) (by
      evt [e]; rw [e]; exact ⟨.refl _, rfl, rfl, rfl, le_rfl, rfl⟩)).toBoxPass

theorem valid (d : packageDepth + packageDepth ≤ depthMax) : LayoutValid layout := by
  have h := (BoxPass.fold (ids := Finset.univ) (r := []) (inputs := input)
    (outputs := output) (depth := fun _ => packageDepth) (block := block)
    (Small.const _) (fun i _ => blocks bus send i) leads start (Ev.all (plan d)) (guards bus)).1
  have e : (fun [Cur] => ∑ i, block i) = (fun [Cur] => layout) := by
    funext; exact eq
  rw [e] at h
  refine ⟨h.wiring.mono Wiring.closed, h.flow, h.gate, fun s k => h.guard_cut s ?_, h.size⟩
  evt [k]
  simpa only [Layout.hidden, tsub_zero]

end

/-! ## From layout validity to Board / Book hypotheses -/

variable {l : ℋ Layout}

open Far (WirePath)

/-- Every gate address has correct recipe and discipline. -/
def localOK [Cur] (l : Layout) : Prop :=
  ∀ a ∈ l.board.gates,
    (l.book a).WF (l.board.node a).ins (l.board.node a).outs ∧
    (l.get a).Discipline

theorem local_ok (h : LayoutValid l) : Ev (localOK l) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun m =>
    let g := h.gate _ (m.mono (fun p => (Layout.get_spec p).1))
    Ev.and_iff.mpr ⟨g.clear.wf, g.discipline⟩

theorem clear (h : LayoutValid l) :
    Far.ClearBoard K l.board l.book l.optic :=
  fun _ m => (h.gate _ (m.mono (fun p => (Layout.get_spec p).1))).clear

section
variable [Cur] {m : Layout} {p : Port} (w : m.Wired) (v : localOK m)
include w

omit [Epoch] [Cur] in
theorem print_port (h : m.board.Printing p) :
    p.gate ∈ m.board.gates ∧ (m.get p.gate).Printing p.label := by
  have g := h.choose_spec.1.1
  exact ⟨g, (w.printing (Layout.get_spec g).1).mp (by rwa [Layout.port_get g])⟩

include v

theorem wf : m.board.WF where
  separate p a b := Finset.disjoint_left.mp (v _ a.1).1.disjoint a.2 b.2
  target p h := by
    rw [← (w.wire_socket h).2.2]
    exact (w.target_spec (w.wire_socket h).1).1
  onto p h := by
    obtain ⟨s, e⟩ := w.input_socket h
    obtain ⟨q, _, t⟩ := w.source_spec s
    exact ⟨_, q, t.trans e⟩
  inj p q hp hq e := by
    have u : m.givesAt p = m.givesAt q := by
      rw [← w.takesAt_dst hp, e, w.takesAt_dst hq]
    rw [← (w.wire_socket hp).2.1, u, (w.wire_socket hq).2.1]
  print_unique p q hp hq e :=
    Port.ext e ((v _ (print_port w hp).1).2.print_unique _ _
      (print_port w hp).2 (by rw [e]; exact (print_port w hq).2))
  not_detector p hp := by
    obtain ⟨g, i, b⟩ := print_port w hp
    have d := (v _ g).2
    exact Bool.eq_false_iff.mpr (fun t => by cases (d.detect t).symm.trans (d.prints _ i b))

end

/-! ## Filters

A sufficiently long path has a cut buffered by four transitions
on each side, by flow depth. Apply the guard of that cut to the
actual switches in the path, using wire uniqueness.
-/

def turn (m : Layout) (p : ℕ → Port) (i : ℕ) : Turn :=
  ⟨m.get (p (i+1)).gate, (m.board.dst (p i)).label, (p (i+1)).label⟩

structure Route (m : Layout) (p : ℕ → Port) (d : ℕ) : Prop where
  wiring : m.Wired
  path : WirePath m.board p d

namespace Route

omit [Epoch]

variable {m : Layout} {p : ℕ → Port} {d i : ℕ} (h : Route m p d)
include h

theorem mem (hi : i < d) : m.givesAt (p i) ∈ m.gives :=
  (h.wiring.wire_socket (h.path.1 i hi)).1

theorem gate (hi : i+1 < d) : (turn m p i).gate ∈ m :=
  (Layout.get_spec (h.path.1 _ hi).out.1).1

theorem output (hi : i+1 < d) : (turn m p i).b ∈ (turn m p i).gate.links :=
  h.wiring.wire_label (h.path.1 _ hi)

theorem input (hi : i+1 < d) : (turn m p i).a ∈ (turn m p i).gate.ins := by
  have w := h.wiring.wire_socket (h.path.1 i (by omega))
  have b : m.board.HasIn (m.board.dst (p i)) :=
    w.2.2 ▸ (h.wiring.target_spec w.1).1
  have c := b.2
  rw [h.path.2 i hi] at c
  exact c

theorem src (hi : i+1 < d) : (turn m p i).src = m.givesAt (p i) := by
  have e := h.wiring.takesAt_dst (h.path.1 i (by omega))
  rw [Layout.takesAt, h.path.2 i hi] at e
  exact e

theorem step (hi : i+1 < d) : Far.step m.board m.optic (p i) (p (i+1)) = (turn m p i).step := by
  have e : m.optic.label (m.board.dst (p i)) = (turn m p i).gate.label (turn m p i).a :=
    congrArg (fun a => (m.get a).label (turn m p i).a) (h.path.2 i hi)
  rw [Far.step, e]
  rfl

theorem rewind (hi : i+1 < d) {n : ℕ} (r : Ready 0 m (n+1) (m.givesAt (p (i+1))))
    (k : ¬ (m.givesAt (p (i+1))).cut) :
    Ready 0 m n (m.givesAt (p i)) := by
  rw [Ready] at r
  obtain ⟨g, hg, s, f⟩ := r.resolve_left (by simpa using k)
  obtain ⟨a, ha, e⟩ := Gate.mem_give.mp s
  obtain ⟨rfl, _⟩ := h.wiring.sends_uniq hg ha (h.gate hi) (h.output hi) e
  rw [← h.src hi]
  exact f _ (Gate.consumes_mem (h.input hi))

end Route

def Walk (l : ℋ Layout) (p : ℋ (ℕ → Port)) (d : ℕ) : Prop :=
  Ev (Route l p d)

namespace Walk

omit [Epoch]
variable {p : ℋ (ℕ → Port)} {d : ℕ} (h : Walk l p d)
include h

theorem cut (n : ℕ) (hn : 4+n < d)
    (r : Ev (Ready 0 l n (l.givesAt (p (4+n))))) :
    ∃ j ≤ n, Ev (l.givesAt (p (4+j))).cut := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, r.mono (by simp [Ready])⟩
  | succ n ih =>
    by_cases k : Ev (l.givesAt (p (4+n.succ))).cut
    · exact ⟨_, le_rfl, k⟩
    · obtain ⟨j, m, c⟩ := ih (by omega) (by
        evt [Ev.not_iff.mpr k, h, r] with k t r
        exact t.rewind hn r k)
      exact ⟨j, Nat.le_succ_of_le m, c⟩

def Match (l : ℋ Layout) (p : ℋ (ℕ → Port)) (i : ℕ) (t : ℋ Turn) : Prop :=
  Ev (t = turn l p i)

variable {P : (ℋ Turn) → Prop} {s : ℋ Socket}

theorem ahead (i : ℕ) (hi : i+1 < d) (e : Ev (s = l.givesAt (p i)))
    (a : Ahead l s P) :
    ∃ t : ℋ Turn, Match l p i t ∧ Ev (t.dst = l.givesAt (p (i+1))) ∧ P t := by
  obtain ⟨g, a, c, k⟩ := a
  let b : ℋ Addr := (p (i+1)).label
  obtain ⟨m, o⟩ : Match l p i ⟨g, a, b⟩ ∧ Ev (b ∈ g.links) := by
    rw [Match, ← Ev.and_iff]
    evt [e, c, h] with e c r
    obtain ⟨g', a'⟩ := r.wiring.consumes_uniq c.1 c.2.1 (r.gate hi) (r.input hi)
      (c.2.2.trans (e.trans (r.src hi).symm))
    rw [g', a']
    exact ⟨rfl, r.output hi⟩
  exact ⟨_, m, by evt [m]; rw [m]; rfl, k _ o⟩

theorem behind (i : ℕ) (hi : i+1 < d) (e : Ev (s = l.givesAt (p (i+1))))
    (a : Behind l s P) :
    ∃ t : ℋ Turn, Match l p i t ∧ Ev (t.src = l.givesAt (p i)) ∧ P t := by
  obtain ⟨g, b, c, k⟩ := a
  let a : ℋ Addr := (l.board.dst (p i)).label
  obtain ⟨m, o⟩ : Match l p i ⟨g, a, b⟩ ∧ Ev (a ∈ g.ins) := by
    rw [Match, ← Ev.and_iff]
    evt [e, c, h] with e c r
    obtain ⟨g', b'⟩ := r.wiring.sends_uniq c.1 c.2.1 (r.gate hi) (r.output hi) (c.2.2.trans e)
    rw [g', b']
    exact ⟨rfl, r.input hi⟩
  refine ⟨_, m, ?_, k _ o⟩
  evt [m, h] with m r
  rw [m]; exact r.src hi

variable {i : ℕ} {r s t : ℋ Turn}

omit h in
theorem pair (m : Match l p i r) (g : TurnGap r) :
    Far.PairStep K l.board l.book l.optic (p i) (p (i+1)) := by
  refine Far.PairGap.congr g ?_ ?_ ?_ ?_ ?_ <;> evt [m] <;> rw [m] <;> rfl

def Marked (l : ℋ Layout) (p : ℋ (ℕ → Port)) (d : ℕ) : Prop :=
  ∃ i : ℕ, i+3 < d ∧ Far.FiltersAt K l.board l.book l.optic
    (p i) (p (i+1)) (p (i+2)) (p (i+3))

theorem mark (hi : i+3 < d) (u : Match l p i r) (v : Match l p (i+1) s)
    (w : Match l p (i+2) t) (g : TripleGood r s t) :
    Marked l p d := by
  refine ⟨i, hi, pair u g.gap_p, pair v g.gap_q, pair w g.gap_r, ?_, ?_⟩
  · intro c hc
    evt [u, v, w, h, g.det c hc] with u v w a b
    rw [u, v, w] at b
    rw [Far.triple, a.step (by omega), a.step (by omega), a.step hi]
    exact b
  · evt [u, v, w, g.thick] with u v w k
    rw [u, v, w] at k
    exact k

variable {b : ℋ Socket}

theorem ahead3 (i : ℕ) (hi : i+3 < d) (e : Ev (b = l.givesAt (p i)))
    (a : Ahead3 l b) : Marked l p d := by
  obtain ⟨_, u, e, k⟩ := h.ahead i (by omega) e a
  obtain ⟨_, v, e, k⟩ := h.ahead (i+1) (by omega) e k
  obtain ⟨_, w, _, k⟩ := h.ahead (i+2) hi e k
  exact h.mark hi u v w k

theorem behind3 (i : ℕ) (hi : i+3 < d) (e : Ev (b = l.givesAt (p (i+3))))
    (a : Behind3 l b) : Marked l p d := by
  obtain ⟨_, w, e, k⟩ := h.behind (i+2) hi e a
  obtain ⟨_, v, e, k⟩ := h.behind (i+1) (by omega) e k
  obtain ⟨_, u, _, k⟩ := h.behind i (by omega) e k
  exact h.mark hi u v w k

theorem guarded (j : ℕ) (hj : j+4+4 < d)
    (g : Guard l (l.givesAt (p (j+4)))) : Marked l p d := by
  cases g with
  | before a => exact h.behind3 (j+1) (by omega) (Ev.all rfl) a
  | before4 a =>
    obtain ⟨_, _, e, k⟩ := h.behind (j+3) (by omega) (Ev.all rfl) a
    exact h.behind3 j (by omega) e k
  | after a => exact h.ahead3 (j+4) (by omega) (Ev.all rfl) a
  | after4 a =>
    obtain ⟨_, _, e, k⟩ := h.ahead (j+4) (by omega) (Ev.all rfl) a
    exact h.ahead3 (j+5) hj e k

end Walk

theorem filters (v : LayoutValid l) :
    Far.Filters K l.board l.book l.optic := by
  obtain ⟨D, f⟩ : ∃ D : ℕ, Ev (Flow 0 D l) := ⟨_, v.flow⟩
  let d := 4+D+5
  have n : 4+D < d := by omega
  refine ⟨d, fun p hp => ?_⟩
  have h : Walk l p d := by evt [v.wired, hp] with w p; exact ⟨w, p⟩
  obtain ⟨j, hj, c⟩ := h.cut D n (by
    evt [f, h] with f r
    exact f _ (r.mem n))
  rw [add_comm] at c
  exact h.guarded j (by omega) (v.guard_cut _ (by
    evt [h, c] with r c; exact ⟨r.mem (by omega), c⟩))

/-- A loop would furnish a constant path, which cannot be filtered. -/
theorem no_loop (v : LayoutValid l) : Ev l.board.NoLoop := by
  obtain ⟨d, f⟩ := filters v
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => Ev.not_iff.mpr fun he => ?_
  obtain ⟨_, _, k⟩ := f (fun _ => p) (by evt [hp, he]; exact ⟨fun _ _ => hp, fun _ _ => he⟩)
  have := k.thick
  exact Ev.not_iff.mp (by evt []; simp) this

theorem toDesign (v : LayoutValid layout) : Designed := by
  have b : Ev board.WF := by
    evt [v.wired, local_ok v] with w g; exact wf w g
  refine ⟨v, b, ?_, clear v, filters v⟩
  evt [b, no_loop v, local_ok v] with b n g
  exact ⟨b, n, fun a h => (g a h).1⟩

end Install
end

-- end internal

open scoped Tactic.Generic

/-- Correctness of the installed layout. -/
public theorem designed : Usually Designed := /-impl-/ by
  generic e =>
    have h := demand% (Early.const 17000000 (1 : ℕ)).lt_num
    exact Install.toDesign
      (Install.valid (demand% bus_pass) (demand% sender_pass) (Install.depth h))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
