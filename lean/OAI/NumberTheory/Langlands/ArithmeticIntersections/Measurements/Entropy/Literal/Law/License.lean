module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Law.Splice.Wire

/-!
# Designation bookkeeping for the composite step; alignment

`Splice.complete`: earn all the claims and hence suffice for the graft lemma,
given response conditions, Φ equality and replicas (as extra writes).
Disjointness & behind-witnesses: `claims_le`, `pool_ok`, `poolA`, `poolB`.

`Petals.step`: composite step, writing the replicas as in K.
`Petals.descendant` shows that they satisfy the requirements, given responses.
We include the disjointness lemmas to invoke the pricing results later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-!
## Combining reward designations
-/

section

namespace Law

variable {l : Law special}

/-- Summary of a batch with witnesses. Such claims add, provided we work
against a common set of witness records. -/
def Claim (l : Law special) (F : File V) (w q : Quiver V F.A.C F.L) (r : ℝ) : Prop :=
  ∃ b : l.Batch F, b.rods = q ∧ b.reward = r ∧ b.Behind w

variable {F : File V} {w q q' : Quiver V F.A.C F.L} {r r' : ℝ}

lemma Claim.add (h : l.Claim F w q r) (k : l.Claim F w q' r') :
    l.Claim F w (q + q') (r + r') := by
  obtain ⟨a, rfl, rfl, h⟩ := h
  obtain ⟨b, rfl, rfl, k⟩ := k
  let both : l.Batch F := {
    G := a.G ⊕ b.G
    rule := Sum.rec a.rule b.rule
    mem := Sum.rec a.mem b.mem
    offer := Sum.rec a.offer b.offer
  }
  refine ⟨both, ?_, ?_, Sum.rec h k⟩
  · exact fin_split (fun i => File.rods (both.offer i).pts)
  · exact fin_split (fun i => (both.rule i).reward)

lemma claim_fin {I : Type} [Finite I] {p : I → _} {e : I → ℝ}
    (h : ∀ i, l.Claim F w (p i) (e i)) :
    l.Claim F w (∑ᶠ i, p i) (∑ᶠ i, e i) := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨l.batchEmpty F, l.rods_batchEmpty F, l.reward_batchEmpty F,
      fun i => Empty.elim i⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def Retains (t : l.Ticket) (F : File V)
    (g : Route t.step.frame.C t.step.L F.A.C F.L) : Prop :=
  ∀ r ∈ t.batch.rods, ∀ o e, t.step.file.Response r o e → F.Response (g.pass r) o e

lemma Ticket.route_claim (t : l.Ticket)
    (g : Route t.step.frame.C t.step.L F.A.C F.L)
    (strict : ∀ i j, t.step.frame.lt i j → F.A.lt (g.slot i) (g.slot j))
    (surj : Function.Surjective g.peek)
    (le : g.route t.step.file.q ≤ F.q)
    (le_w : g.route t.pool ≤ w)
    (keep : Retains t F g) :
    l.Claim F w (g.route t.batch.rods) t.batch.reward := by
  obtain ⟨b, rod, rew, hb⟩ := t.batch.copy g.slot g.peek g.lift strict surj (g.inc le) keep
  exact ⟨b, rod, rew, hb _ _ t.allowed.behind (g.holds le_w)⟩

/-- New records not claimed. -/
def Ticket.free (t : l.Ticket) := t.step.outputs - t.batch.rods

lemma Ticket.leftover (t : l.Ticket) : t.batch.rods + t.free = t.step.outputs :=
  add_tsub_cancel_of_le t.allowed.used

lemma Ticket.pool_eq (t : l.Ticket) : t.pool = t.free + t.step.ports := by
  apply add_left_cancel (a := t.batch.rods)
  rw [t.in_pool_safe, ← add_assoc, t.leftover]

namespace Splice
variable (x : Splice l) (z : x.Addon)

def claims :=
  x.many x.base.batch.rods + x.sendB.route x.outer.batch.rods

def pool :=
  (x.sendB.route x.outer.free + (x.many x.base.pool + x.portsR)) + x.edge.route z.extras

lemma claims_le : x.claims ≤ (x.combine z).outputs := by
  rw [outputs]
  exact (add_le_add (x.many_mono x.base.allowed.used)
    (x.sendB.mono x.outer.allowed.used)).trans le_self_add

lemma pool_ok : (x.combine z).stage - x.claims = x.pool z := by
  apply add_left_cancel (a := x.claims)
  rw [add_tsub_cancel_of_le ((x.claims_le z).trans le_self_add)]
  rw [outputs, ports, claims, pool,
    ← x.base.leftover, ← x.outer.leftover, x.base.pool_eq]
  simp only [map_add]
  ac_rfl

lemma poolA (k) : (x.sendA k).route x.base.pool ≤ x.pool z :=
  (((x.part_many k _).trans le_self_add).trans le_add_self).trans le_self_add

lemma poolB : x.sendB.route x.outer.pool ≤ x.pool z := by
  rw [x.outer.pool_eq, map_add, portsB]
  exact (add_le_add le_rfl (add_le_add (x.many_mono (Multiset.singleton_le.mpr x.mem))
    le_rfl)).trans le_self_add

structure Success : Prop where
  phi : (x.combine z).file.phi = x.b.file.phi
  retainA (k) : Retains x.base (x.combine z).file (x.sendA k)
  retainB : Retains x.outer (x.combine z).file x.sendB

lemma payable (s : x.Success z) :
    l.Claim (x.combine z).file (x.pool z) x.claims
      (x.count * x.base.batch.reward + x.outer.batch.reward) := by
  unfold claims
  apply Claim.add
  · rw [← fin_rep]
    change l.Claim (x.combine z).file _ (∑ᶠ k, (x.sendA k).route x.base.batch.rods) _
    refine claim_fin fun k =>
      x.base.route_claim _ (x.strict_oldA k) ?_ (x.sendA_le z k) (x.poolA z k) (s.retainA k)
    intro a
    obtain ⟨b, h⟩ := x.full (fun _ => a)
    exact ⟨b, congrFun h k⟩
  · exact x.outer.route_claim _ x.strict_wire Function.surjective_id
      (x.sendB_le z) (x.poolB z) s.retainB

/-- Complete a graft once the extra writes provide the analytic conditions
and replicas. -/
lemma complete (s : x.Success z)
    (y : Petals x) (p : y.J → (x.combine z).file.Point)
    (le : File.rods p ≤ x.edge.route z.extras)
    (rep : ∀ j, Descendant special l.rigid (y.p j).bundle (p j).bundle (y.o j) (y.e j) x.count) :
    ∃ (t : l.Ticket) (p : y.J → t.step.file.Point),
      (∀ h, t.budget h = x.count * (x.base.budget h - h x.cut.bundle) + x.outer.budget h) ∧
      File.rods p ≤ t.pool ∧
      ∀ j, Descendant special l.rigid (y.p j).bundle (p j).bundle (y.o j) (y.e j) x.count := by
  obtain ⟨b, claimed, reward, behind⟩ := x.payable z s
  have left : (x.combine z).stage - b.rods = x.pool z := by rw [claimed, pool_ok]
  have allowed : Designates (x.combine z) b := {
    used := claimed.le.trans (x.claims_le z)
    behind := left.symm ▸ behind
  }
  refine ⟨⟨_, x.inp, x.gen, x.combine z, b, allowed⟩, p, ?_, ?_, rep⟩
  · intro h
    change (∑ᶠ i, h (x.inp i)) + (x.combine z).expense - b.reward = _
    rw [total_inp, x.combine_expense z s.phi, reward, Ticket.budget, Ticket.budget, total_outer]
    ring
  · exact le.trans (le_add_self.trans left.ge)

end Splice
end Law

end

/-!
## Aligning the unused outputs
-/

section

namespace Law.Petals
open Splice Posts

variable {l : Law special} {x : Splice l} (y : Petals x)

lemma seeds_le : File.rods y.p ≤ x.base.pool :=
  le_add_self.trans y.room

lemma member (j : y.J) : {(y.p j).rod} ≤ File.rods y.p :=
  part_fin (fun j => ({(y.p j).rod} : Quiver V _ _)) j

lemma mem (j : y.J) : (y.p j).rod ∈ x.base.pool :=
  Multiset.singleton_le.mp ((y.member j).trans y.seeds_le)

/-- Position relative to the cut. -/
def rel (j : y.J) : Dial x.tail.C :=
  Dial.wire x.ta (x.base.loc _ (y.mem j) - x.cutLoc)

/-- The copies have synchronized relative position in the composite step,
so any tip position relative to this common reference gives a valid target
depending only on new scales of the splice. -/
def spot (j : y.J) (d : Dial x.tip.C) := y.rel j + Dial.wire Sum.inr d

def start (x : Splice l) (k : x.K) : Dial x.tip.C :=
  Dial.wire Sum.inl (x.b.pos (.inl k))

def bell (x : Splice l) : x.tip.C := .inr (0 : Fin 1)

lemma choose_tip (j : y.J) : ∃ z, ∀ (ρ : x.tip.C → ℕ) k, Ahead ρ (y.o j) z (start x k) :=
  Ahead.common (fun k => x.b.pos (.inl k)) Sum.inl (bell x) _

def mid0 (j : y.J) := (y.choose_tip j).choose

def top0 (j : y.J) := y.mid0 j + (y.o j).sign • Dial.tick (bell x)

def middle (j : y.J) := y.spot j (y.mid0 j)
def upper (j : y.J) := y.spot j (y.top0 j)

def mid (j : y.J) := Dial.wire x.new (y.middle j)
def top (j : y.J) := Dial.wire x.new (y.upper j)

lemma sent_y (j : y.J) (k : x.K) :
    ((x.sendA k).pass (y.p j).rod).y = Dial.wire x.new (y.spot j (start x k)) := by
  change Dial.wire (x.oldA k) (y.p j).rod.y + Dial.wire x.new (x.target k) = _
  rw [← x.base.loc_eq _ (y.mem j)]
  unfold target
  rw [sub_eq_add_neg, add_comm _ (-_)]
  change _ + (Dial.wire x.new (-(Dial.wire x.ta x.cutLoc)) +
    Dial.wire x.new (Dial.wire x.tb (x.b.pos (.inl k)))) = _
  rw [← add_assoc]
  rfl

lemma ahead_mid (j : y.J) (k : x.K) (ρ) :
    Ahead ρ (y.o j) (y.mid j) (((x.sendA k).pass (y.p j).rod).y) := by
  rw [sent_y]
  unfold mid middle spot
  apply Ahead.wire
  apply Ahead.add_left
  apply Ahead.wire
  exact (y.choose_tip j).choose_spec _ k

lemma ahead_top (j : y.J) (ρ) : Ahead ρ (y.o j) (y.top j) (y.mid j) := by
  unfold top mid upper middle spot
  apply Ahead.wire
  apply Ahead.add_left
  apply Ahead.wire
  exact Ahead.tick _ _ _ _ _ rfl

/-- Time adjustment uses only later fresh scales and the final tick. -/
lemma spot_delta (j : y.J) (d) (k : x.K) :
    Dial.wire x.new (y.spot j d) - ((x.sendA k).pass (y.p j).rod).y =
      Dial.wire (x.new ∘ Sum.inr) (d - start x k) := by
  rw [sent_y]
  change (Dial.wire x.new (y.rel j) + Dial.wire (x.new ∘ Sum.inr) d) -
    (Dial.wire x.new (y.rel j) + Dial.wire (x.new ∘ Sum.inr) (start x k)) = _
  rw [add_sub_add_left_eq_sub]
  rfl

lemma delta_late (j : y.J) (d) (k : x.K) (σ τ : x.frame.C → ℝ)
    (h : ∀ c : x.tip.C, σ (x.new (.inr c)) = τ (x.new (.inr c))) :
    (Dial.wire x.new (y.spot j d) - ((x.sendA k).pass (y.p j).rod).y) σ =
    (Dial.wire x.new (y.spot j d) - ((x.sendA k).pass (y.p j).rod).y) τ := by
  rw [spot_delta, Dial.wire_apply, Dial.wire_apply]
  exact congrArg _ (funext h)

def code (j : y.J) : Code x.b.L :=
  ⨆ k, (y.p j).rod.code.pull (fun b => x.peek b k)

lemma code_le (j : y.J) : y.code j ≤ x.funds :=
  iSup_le fun k => (Code.pull_mono (x.base.reads _ (y.mem j)) _).trans (x.funds_a k)

/-- Add two copies of each tuple in formation. -/
def pair : x.Addon where
  extras := row y.middle y.code + row y.upper y.code
  reads := reads_both (reads _ _ _ y.code_le) (reads _ _ _ y.code_le)

lemma cost : y.pair.extras.cost = 0 := by
  unfold pair
  rw [Quiver.cost_add, Posts.cost, Posts.cost, add_zero]

lemma posts : x.edge.route y.pair.extras = row y.mid y.code + row y.top y.code := by
  unfold pair edge
  rw [map_add, sent, sent]
  rfl

abbrev step := x.combine y.pair

lemma cap : y.step.file.cap = x.b.file.cap := by
  rw [step, combine_cap, cost, add_zero]

lemma q : y.step.file.q =
    x.sendB.route x.b.file.q + (row y.mid y.code + row y.top y.code) := by
  rw [← posts]
  exact x.combine_q y.pair

lemma gen : Generated special y.step.file := .step _ _ x.gen

lemma wing_le (j) :
    row y.mid y.code + {Rod.post (y.top j) (y.code j)} ≤ y.step.file.q := by
  rw [q]
  exact (add_le_add le_rfl (contains _ _ j)).trans le_add_self

def wing (j : y.J) : y.step.file.Point where
  rod := Rod.post (y.top j) (y.code j)
  mem := Multiset.singleton_le.mp (le_add_self.trans (y.wing_le j))
  axial := rfl

lemma wing_rods : File.rods y.wing ≤ x.edge.route y.pair.extras := by
  rw [posts]
  exact le_add_self

lemma embed (j k) : (y.p j).bundle.Embeds (y.wing j).bundle (x.sendA k) := by
  refine ⟨x.injective_oldA k, x.strict_oldA k, fun σ τ h => ?_⟩
  exact y.delta_late j (y.top0 j) k σ τ fun c => h _ fun i => x.late (.inl k) i c

lemma descendant (j)
    (r : y.step.file.Response (y.wing j).rod (y.o j) (x.count * y.e j))
    (hs : ∀ k X e', X ≤ (y.p j).rod.code → x.a.file.Sends (y.p j).rod.y X (y.o j) e' →
      y.step.file.Sends (y.top j) (X.pull (x.sendA k).peek) (y.o j) e') :
    Descendant special l.rigid (y.p j).bundle (y.wing j).bundle (y.o j) (y.e j) x.count := by
  refine ⟨x.pos, y.gen, ⟨r, ?_⟩, x.sendA, x.full, y.embed j, rfl, x.many_le _, hs⟩
  exact Posts.back (le_tsub_of_add_le_right (y.wing_le j)) j _ (y.ahead_top j)

/-! ## Disjointness in the later recipe -/

/-- Carried replicas in that recipe (before synchronization). -/
def lifts :=
  ∑ᶠ k : x.K, (x.b.leg (.inl k)).route (File.rods y.p)

lemma fits_in :
    {x.cut.rod} + File.rods y.p ≤ x.a.file.q :=
  y.room.trans (le_add_self.trans x.base.claim_safe)

lemma separate_in (j) : {(y.p j).rod} + {x.cut.rod} ≤ x.a.file.q := by
  rw [add_comm]
  exact (add_le_add le_rfl (y.member j)).trans y.fits_in

lemma fits : x.b.ports + y.lifts ≤ x.b.incoming := by
  rw [Step.ports_eq, lifts, Step.cargo, fin_split, add_right_comm, ← fin_both, fin_split]
  apply add_le_add
  · refine fin_mono fun k => ?_
    rw [← map_add]
    exact (x.b.leg _).mono y.fits_in
  · exact fin_mono fun i => (x.b.leg _).mono (Multiset.singleton_le.mpr (x.later.other i).mem)

lemma separateB (r) (hr : r ∈ x.outer.batch.rods) :
    {r} + y.lifts ≤ x.b.file.q := by
  rw [add_comm, Step.file_q]
  exact add_le_add (le_add_self.trans y.fits) ((Multiset.singleton_le.mpr hr).trans x.outer.allowed.used)

omit y in
lemma separate_cut (r) (hr : r ∈ x.base.batch.rods) :
    {r} + {x.cut.rod} ≤ x.a.file.q :=
  (add_le_add (Multiset.singleton_le.mpr hr) (Multiset.singleton_le.mpr x.mem)).trans x.base.claim_safe

lemma separateA (r) (hr : r ∈ x.base.batch.rods) (k) :
    {(x.b.leg (.inl k)).pass r} + y.lifts ≤ x.b.file.q := by
  rw [Step.file_q, Step.cargo, fin_split, ← Route.singleton, lifts]
  refine le_trans ?_ (le_self_add.trans le_self_add)
  apply le_trans (add_le_add (part_fin (fun k => (x.b.leg (.inl k)).route {r}) k) le_rfl)
  rw [← fin_both]
  refine fin_mono fun k => ?_
  rw [← map_add]
  exact (x.b.leg _).mono ((add_le_add (Multiset.singleton_le.mpr hr) y.seeds_le).trans
    x.base.claim_safe)

end Law.Petals

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
