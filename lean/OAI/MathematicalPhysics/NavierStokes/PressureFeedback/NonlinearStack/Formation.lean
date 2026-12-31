module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.TrayTariff

/-!
# A three-island splice

There are two joints (`m`, `n`). Reserve goes first. Focus comes next
(none, some or all of its slots may be needed). These islands
have the same base and their tides add; disjoint shores let each
operate as if the other weren't present.
But, when reaching the next joint, **replace** the accumulated
reference from the reserve by a new base. Thus:

* a seam error here, to be budgeted;
* the halo, operating on this new base, only needs shore separation
  from focus (and will not be asked to sell if there's a nontrivial
  reserve).

This design also covers the simpler operation in P alone:
empty reserve, the two islands with the same base, zero seam error.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack
open Analysis.AsymptoticField DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} {J : ℕ} {Tray : Type}

/-- Ingredients for a volley. On each tray, run from node 0 through
`cut` at any `Fine` setting; quote the `slots` of the specified `island`.
See `Launchpad` for conditions. -/
structure Formation (w : World I) (J : ℕ) (Tray : Type) where
  m : Node J
  n : Node J
  reserve : Isle w J
  focus : Isle w J
  halo : Isle w J
  cut : Tray → Node J
  Fine : Tray → Rack I J → Prop
  island : Tray → Isle w J
  slots : Tray → Finset (Slot J)

namespace Formation
variable (v : Formation w J Tray) (b : Banner I J)

def vendor (i : Slot J) : Isle w J :=
  if i.succ ≤ v.m then v.reserve else if i.succ ≤ v.n then v.focus else v.halo

def jar (i : Slot J) := (v.vendor i).jar i

def F (x : Rack I J) (k : Node J) :=
  if k ≤ v.m then v.reserve.ref x k
  else if k < v.n then v.reserve.ref x v.m + v.focus.tide x k
  else v.focus.tide x v.n + v.halo.ref x k

def seam (x : Rack I J) := v.reserve.ref x v.m - v.halo.base

def pack (x : Rack I J) (root : DifferentialLayer.Defo w.Sym) : Batch w.Sym J where
  F := v.F x
  X i := ((v.jar i).knob (x i)).2
  m i := (v.jar i).m (x i)
  back i := (v.jar i).back (x i)
  root := root
  seed i := (v.jar i).knob (x i)

def program : Volley w J Tray where
  pack := v.pack
  choir x i := (v.jar i).reed.voice (x i)
  Fine := v.Fine
  share t := (v.island t).lot b (v.slots t)

end Formation

/-- Just the basic dial legality through a cut. -/
def Banner.Plays {J : ℕ} (b : Banner I J) (n : Node J) (x : Rack I J) : Prop :=
  ∀ i : Slot J, i.succ ≤ n → b.Legal i (x i)

theorem Banner.Plays.legal {x n} {b : Banner I J}
    (h : b.Plays n x) {u : Isle w J} {k} (hk : k ≤ n) : u.Legal b k x :=
  fun i _ hi => h i (hi.trans hk)

theorem Banner.Plays.mono {x m n} {b : Banner I J}
    (h : b.Plays n x) (e : m ≤ n) : b.Plays m x :=
  fun i hi => h i (hi.trans e)

lemma pathF_add (z) (F G : DifferentialLayer.Defo w.Sym) (t) :
    w.pathF z (F + G) t = w.pathF z F t + w.pathF z G t := rfl

/-- Frame claims: prefix location, price, analyticity. -/
structure FrameBill (b : Banner I J) (l : Pantry w) (n : Node J) (c : ℝ)
    (F : Rack I J → DifferentialLayer.Defo w.Sym) : Prop where
  pref {x} : b.Plays n x → DifferentialLayer.DPred ((b.staff w).stack.pref n) (F x)
  cost {x} : b.Plays n x → l.stock.F.B (F x) c
  disc {x : 𝓡 → Rack I J} :
    (∀ z : 𝓡, ‖z‖ < 1 → b.Plays n (x z)) →
    (∀ i, b.DiscKnurl (x · i)) →
    Disc (fun z => F (x z))

namespace FrameBill
variable {b : Banner I J} {l : Pantry w} {m n : Node J} {r : Terms J} {c : ℝ}

theorem base {F} (setup : Setup (b.staff w).stack l.stock r)
    (hp : DifferentialLayer.DPred ((b.staff w).stack.pref m) F)
    (hc : l.stock.F.B F c) (e : m ≤ n) :
    FrameBill b l n c (fun _ => F) where
  pref _ := DPred.mono hp (fun _ => Stack.Structure.pref_mono setup.toStructure e)
  cost _ := hc
  disc _ _ := Disc.const _

theorem add {F G} (setup : Setup (b.staff w).stack l.stock r) (hf : FrameBill b l n c F)
    (hg : FrameBill b l n c G) : FrameBill b l n c (fun x => F x + G x) where
  pref hx := (Stack.Structure.pref_inv setup.toStructure n).addD (hf.pref hx) (hg.pref hx)
  cost hx := (hf.cost hx).add (hg.cost hx)
  disc hx hd := (hf.disc hx hd).add (hg.disc hx hd)

theorem tide [Isle.Theory] {u : Isle w J}
    (setup : Setup (b.staff w).stack l.stock r) (hb : b.Heading l)
    (hu : u.Ready b l r c m) (e : m ≤ n) :
    FrameBill b l n c (fun x => u.tide x m) where
  pref hx := DPred.mono ((hu.tide hb).pref (hx.legal e))
    (fun _ => Stack.Structure.pref_mono setup.toStructure e)
  cost hx := (hu.tide hb).F (hx.legal e)
  disc hx hd := (hu.tide hb).disc (fun z hz => (hx z hz).legal e) fun i _ _ => hd i

end FrameBill

namespace Formation

variable (v : Formation w J Tray)
variable (b : Banner I J) (l : Pantry w) (r : Terms J) (c : ℝ)
variable (extra : Isle w J → Slot J → Prop)

/-- One island, through a given endpoint. The argument `extra`
allows carrying along any additional per-slot claims
(e.g., where the shore is). -/
structure Lane (u : Isle w J) (lo hi : Node J) : Prop where
  start : u.start = lo
  ready : u.Ready b l r c hi
  also (i : Slot J) : lo ≤ i.castSucc → i.succ ≤ hi → extra u i

/-- Standing terms, interval claims and the first island. -/
structure Rigging : Prop where
  setup : Setup (b.staff w).stack l.stock r
  pan : b.Heading l
  ell : b.ell = r.ell
  budget (i) : c ≤ r.p i
  plays {t x} : v.Fine t x → b.Plays (v.cut t) x
  sales {t i} : i ∈ v.slots t →
    v.island t = v.vendor i ∧ i.succ ≤ v.cut t ∧ (v.n < i.succ → v.m = 0)
  order : v.m < v.n
  first : Lane b l r c extra v.reserve 0 v.m
  pref : DifferentialLayer.DPred ((b.staff w).stack.pref 0) v.reserve.base
  cost : l.stock.F.B v.reserve.base c

/-- Conditions for running the spliced program through a particular node,
in support of any tray served within this range. -/
structure Launchpad (k : Node J) : Prop extends v.Rigging b l r c extra where
  middle : v.m < k → Lane b l r c extra v.focus v.m (min v.n k) ∧
    v.focus.base = v.reserve.base ∧ Disjoint v.focus.shore v.reserve.shore
  last : v.n ≤ k → Lane b l r c extra v.halo v.n k ∧
    DifferentialLayer.DPred ((b.staff w).stack.pref v.n) v.halo.base ∧
    l.stock.F.B v.halo.base c ∧ Disjoint v.halo.shore v.focus.shore
  drift {t x} : v.cut t ≤ k → v.n ≤ v.cut t → v.Fine t x →
    l.stock.F.B (v.seam x) (-r.a v.n)

/-- Why we can use slot `i` of an island in the joint program.
Includes the additional *marketing* property: prior to
the island's start all shores are disjoint from it (not
required for `halo` if there's a nonempty reserve). -/
structure Pass (i : Slot J) (u : Isle w J) : Prop where
  ready : u.Ready b l r c i.succ
  left : u.start ≤ i.castSucc
  also : extra u i
  inside {j : Slot J} : u.start ≤ j.castSucc → j.succ ≤ i.succ → v.vendor j = u
  apart : (v.n < i.succ → v.m = 0) →
    ∀ j : Slot J, j.castSucc < u.start → Disjoint u.shore (v.vendor j).shore
  site {x} : b.Plays i.castSucc x → ∀ z, z.1 ∈ w.W → z.1 ∈ u.shore →
    ∀ t ∈ w.U, w.pathF z (v.F x i.castSucc) t = w.pathF z (u.ref x i.castSucc) t
  jump (x) : v.F x i.castSucc + (u.jar i).offset (x i) - v.F x i.succ =
    if i.succ = v.n then v.seam x else 0

variable {v b l r c extra}

lemma Rigging.first_stage (h : v.Rigging b l r c extra) : v.Launchpad b l r c extra v.m :=
  { h with
    middle := fun e => e.false.elim
    last := fun e => (h.order.not_ge e).elim
    drift := fun early late => (h.order.not_ge (late.trans early)).elim }

lemma before {j} (x) (e : j ≤ v.m) : v.F x j = v.reserve.ref x j := ite_eq_left e

/-- If only the reserve island ran, we can still change
the rest of the formation (and adjust the cell core). -/
theorem agree_reserve (v v' : Formation w J Tray) (b : Banner I J)
    (m : v.m = v'.m) (same : v.reserve = v'.reserve)
    (s : Score w J) (x) :
    (∀ core F,
      Agree s.stack ({ s with core } : Score w J).stack (v.pack x F) (v'.pack x F) v.m) ∧
    ∀ i : Slot J, i.succ ≤ v.m → (v.program b).choir x i = (v'.program b).choir x i := by
  have jars (i : Slot J) (e : i.succ ≤ v.m) : v.jar i = v'.jar i := by
    simp only [jar, vendor, ite_eq_left e, ite_eq_left (e.trans m.le), same]
  have eq (n) (e : n ≤ v.m) : v.F x n = v'.F x n := by
    rw [before x e, before x (e.trans m.le), same]
  refine ⟨fun core F => ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro i e
    simp only [Batch.seat, pack, jars i e, eq _ (Fin.castSucc_lt_succ.le.trans e)]
  · intro i e
    simp only [pack, jars i e]
  · intro i e
    simp only [program, jars i e]

namespace Launchpad

variable {k : Node J} (h : v.Launchpad b l r c extra k) {j : Node J}
include h

lemma start (x) : v.F x 0 = v.reserve.base := by
  rw [before x (Fin.zero_le _), ← h.first.start, Isle.ref_start]

lemma during (ok : v.m < k) (x) (left : v.m ≤ j) (right : j < v.n) :
    v.F x j = v.reserve.ref x v.m + v.focus.tide x j := by
  rcases left.eq_or_lt with rfl | lt
  · rw [before x le_rfl, ← (h.middle ok).1.start, Isle.tide_start, add_zero]
  · rw [F, ite_eq_right lt.not_ge, ite_eq_left right]

lemma after (x) (e : v.n ≤ j) :
    v.F x j = v.focus.tide x v.n + v.halo.ref x j := by
  rw [F, ite_eq_right (h.order.trans_le e).not_ge, ite_eq_right e.not_gt]

variable [Isle.Theory]

private lemma reserve_bill {i} (le : i ≤ v.m) (e : i ≤ j) :
    FrameBill b l j c (fun x => v.reserve.ref x i) :=
  FrameBill.add h.setup (FrameBill.base h.setup h.pref h.cost (Fin.zero_le _))
    (FrameBill.tide h.setup h.pan (h.first.ready.mono le) e)

lemma bill (e : j ≤ k) : FrameBill b l j c (fun x => v.F x j) := by
  rcases le_or_gt j v.m with early | a
  · simp only [before _ early]
    exact h.reserve_bill early le_rfl
  have ok := a.trans_le e
  have mid := (h.middle ok).1.ready
  rcases lt_or_ge j v.n with d | d
  · simp only [h.during ok _ a.le d]
    exact FrameBill.add h.setup (h.reserve_bill le_rfl a.le)
      (FrameBill.tide h.setup h.pan (mid.mono (le_min d.le e)) le_rfl)
  · simp only [h.after _ d]
    obtain ⟨outer, pref, cost, -⟩ := h.last (d.trans e)
    exact FrameBill.add h.setup
      (FrameBill.tide h.setup h.pan (mid.mono (le_min le_rfl (d.trans e))) d)
      (FrameBill.add h.setup (FrameBill.base h.setup pref cost d)
        (FrameBill.tide h.setup h.pan (outer.ready.mono e) le_rfl))

/-- Go case by case (reserve/focus/halo). Check:
* stay with this island from its start;
* the marketing separation;
* locally the parent frame is just as for this island
  (use other island dormant);
* add the displacement to get the child frame — except reaching `n`.
-/
lemma pass (i : Slot J) (e : i.succ ≤ k) : v.Pass b l r c extra i (v.vendor i) := by
  have prev : i.castSucc < i.succ := Fin.castSucc_lt_succ
  unfold vendor
  split
  · rename_i d
    have left := h.first.start.le.trans (Fin.zero_le i.castSucc)
    refine ⟨h.first.ready.mono d, left, h.first.also i (Fin.zero_le _) d,
      fun _ le => ite_eq_left (le.trans d), ?_, ?_, ?_⟩
    · intro _ j lt
      exact (lt.not_ge (h.first.start.le.trans (Fin.zero_le _))).elim
    · intros
      rw [before _ (prev.le.trans d)]
    · intro x
      rw [before x d, before x (prev.le.trans d), v.reserve.ref_succ x left,
        sub_self, ite_eq_right (d.trans_lt h.order).ne]

  rename_i late
  have first : v.m < i.succ := not_le.mp late
  have ok := first.trans_le e
  obtain ⟨focus, base, sep⟩ := h.middle ok
  split
  · rename_i d
    have lo : v.m ≤ i.castSucc := Nat.le_of_lt_succ first
    have left := focus.start.le.trans lo
    refine ⟨focus.ready.mono (le_min d e), left, focus.also i lo (le_min d e),
      ?_, ?_, ?_, ?_⟩
    · intro j a u
      have bound := (focus.start.ge.trans a).trans_lt Fin.castSucc_lt_succ
      rw [vendor, ite_eq_right bound.not_ge, ite_eq_left (u.trans d)]
    · intro _ j a
      have le : j.succ ≤ v.m := a.trans_le focus.start.le
      rwa [vendor, ite_eq_left le]
    · intro x hx z hw hz t ht
      have zero := (h.first.ready.tide h.pan).dormant
        (hx.legal lo) hw (disjoint_left.mp sep hz) t ht
      rw [h.during ok x lo (prev.trans_le d), Isle.ref, Isle.ref, base, pathF_add,
        pathF_add, zero, add_zero, pathF_add]
    · intro x
      rw [h.during ok x lo (prev.trans_le d), add_assoc, ← v.focus.tide_succ x left]
      rcases d.eq_or_lt with eq | lt
      · have head : v.halo.ref x v.n = v.halo.base := by
          rw [← (h.last (eq.ge.trans e)).1.start, Isle.ref_start]
        rw [ite_eq_left eq, eq, h.after x le_rfl, head, add_comm _ v.halo.base,
          add_sub_add_right_eq_sub, seam]
      · rw [ite_eq_right lt.ne, h.during ok x first.le lt, sub_self]
  · rename_i d
    have lo : v.n ≤ i.castSucc := Nat.le_of_lt_succ (not_le.mp d)
    have after := (not_le.mp d).le
    obtain ⟨halo, -, -, apart⟩ := h.last (after.trans e)
    have left := halo.start.le.trans lo
    refine ⟨halo.ready.mono e, left, halo.also i lo e, ?_, ?_, ?_, ?_⟩
    · intro j a _
      have bound := (halo.start.ge.trans a).trans_lt Fin.castSucc_lt_succ
      rw [vendor, ite_eq_right (h.order.trans bound).not_ge, ite_eq_right bound.not_ge]
    · intro sale j a
      have first : v.m < j.succ :=
        ((sale (not_le.mp d)).le.trans (Fin.zero_le _)).trans_lt Fin.castSucc_lt_succ
      have le : j.succ ≤ v.n := a.trans_le halo.start.le
      rwa [vendor, ite_eq_right first.not_ge, ite_eq_left le]
    · intro x hx z hw hz t ht
      have ready := focus.ready.mono (le_min le_rfl (after.trans e))
      have zero := (ready.tide h.pan).dormant (hx.legal lo) hw (disjoint_left.mp apart hz) t ht
      rw [h.after x lo, pathF_add, zero, zero_add]
    · intro x
      rw [h.after x lo, h.after x after, add_assoc, ← v.halo.ref_succ x left,
        sub_self, ite_eq_right (not_le.mp d).ne']

end Launchpad

/-!
## Validating the three-island program

Run through a requested tray, given `Launchpad` through that cut
(and the easy arithmetic, `TrayTariff`).

* Each jar can run on the actual leading frames (`fit`).
* This gives full solver readiness and initial data
  claims, also analyticity.
* Marketed slots satisfy **more**: through each such slot
  the corresponding island is fully embedded in the batch.
  Thus its offer is exactly the leading stress for this solver step
  (`lead_eq`). This is not needed at non-marketed slots:
  we pay full price there, as seen in the discrepancy proof (`TrayTariff.item`).
* One island sale gives a deal for the whole leader.
-/

variable {price discount vol : ℝ} {lo : Node J} {t : Tray}

lemma Pass.step {i u} (p : v.Pass b l r c extra i u) : u.Step b l r c i :=
  p.ready _ p.left le_rfl

lemma Pass.facts [Isle.Theory] {i u} (p : v.Pass b l r c extra i u) : u.Facts b l r i :=
  p.ready.slot p.left le_rfl

lemma Lane.mono {u i j k} (h : Lane b l r c extra u i k) (e : j ≤ k) :
    Lane b l r c extra u i j where
  start := h.start
  ready := h.ready.mono e
  also n a d := h.also n a (d.trans e)

namespace Launchpad

lemma mono {j k} (h : v.Launchpad b l r c extra k) (e : j ≤ k) :
    v.Launchpad b l r c extra j :=
  { h with
    middle := fun ok =>
      let a := h.middle (ok.trans_le e)
      ⟨a.1.mono (min_le_min le_rfl e), a.2⟩
    last := fun ok =>
      let a := h.last (ok.trans e)
      ⟨a.1.mono e, a.2⟩
    drift := fun le => h.drift (le.trans e) }

variable [Isle.Theory] (h : v.Launchpad b l r c extra (v.cut t))
include h

theorem facts : ∀ i ∈ v.slots t, (v.island t).Facts b l r i := by
  intro i e
  rw [(h.sales e).1]
  exact (h.pass i (h.sales e).2.1).facts

variable [PantryAPI]

theorem play {x} (hx : v.Fine t x) (i : Slot J) (e : i.succ ≤ v.cut t) :
    (v.jar i).Play b l r i c (x i) :=
  (h.pass i e).step.issue.play (h.plays hx i e)

omit [PantryAPI] in
theorem suits {x} (hx : v.Fine t x) (i : Slot J) (e : i.succ ≤ v.cut t) :
    (v.jar i).cup.Suits (b.staff w) i (v.F x i.castSucc) := by
  have le := Fin.castSucc_lt_succ.le.trans e
  have hx' := (h.plays hx).mono le
  have p := h.pass i e
  exact p.facts.suits (hx'.legal le_rfl) ((h.bill le).pref hx') (p.site hx' _)

theorem fit {x} (hx : v.Fine t x) (i : Slot J) (e : i.succ ≤ v.cut t) :
    (v.jar i).Fit b l r i (x i) (v.F x i.castSucc) := by
  have le := Fin.castSucc_lt_succ.le.trans e
  have hx' := (h.plays hx).mono le
  exact (h.play hx i e).fit (h.suits hx i e)
    (((h.bill le).cost hx').mono (h.budget i))

theorem rep {x} (hx : v.Fine t x) (F) (i : Slot J) (hi : i.succ ≤ v.cut t) :
    (v.jar i).cup.Rep (b.staff w) (v.pack x F) i :=
  (h.fit hx i hi).rep rfl rfl

theorem ready {x F} (hx : v.Fine t x) (hf : Volley.Feed b l r v.reserve.base F) :
    Ready (b.staff w).stack l.stock r (v.pack x F) (v.cut t) where
  F_loc _ le := (h.bill le).pref ((h.plays hx).mono le)
  seat i e := (h.fit hx i e).ready
  seam i e := by
    have eq :
        ((b.staff w).stack.cell i).fChild ((v.pack x F).F i.castSucc) ((v.pack x F).X i).1 =
          v.F x i.castSucc + (v.jar i).offset (x i) :=
      (h.fit hx i e).child
    rw [eq]
    change l.stock.F.B (v.F x i.castSucc + _ - v.F x i.succ) _
    rw [jar, (h.pass i e).jump]
    split
    · rename_i edge
      rw [edge]
      exact h.drift le_rfl (edge.ge.trans e) hx
    · exact l.stock.F.zero
  root_loc := hf.pref
  root_close := by
    change l.stock.F.B (F - v.F x 0) _
    rw [h.start]
    exact hf.near
  seed_loc i e := (h.fit hx i e).ready.knob_loc
  seed_close _ _ := l.stock.knob.refl

omit [PantryAPI] in
private theorem marked {x : 𝓡 → Rack I J} (hx : ∀ z, ‖z‖ < 1 → v.Fine t (x z))
    (hd : ∀ i, b.DiscKnurl (x · i)) (i : Slot J) (e : i.succ ≤ v.cut t) :
    (v.jar i).Marked b l i (Mark.analytic w.Sym) (x · i) :=
  (h.pass i e).step.issue.mark (fun z hz => h.plays (hx z hz) i e) (hd i)

theorem lead_eq {x} (hx : v.Fine t x) (F) (i) (sold : i ∈ v.slots t) :
    lead (b.staff w).stack (v.pack x F) i = (v.island t).offer i (x i) := by
  obtain ⟨eq, right, late⟩ := h.sales sold
  rw [eq]
  have p := h.pass i right
  apply p.facts.embedded ((h.plays hx).legal right)
  have ok {j : Slot J} (e : j.castSucc < (v.vendor i).start) : j.succ ≤ v.cut t :=
    (e.trans_le p.left).trans_le (Fin.castSucc_lt_succ.le.trans right)
  refine ⟨fun j e => ⟨_, h.rep hx F j (ok e)⟩, ?_, ?_⟩
  · intro z hw hz j e active
    exact disjoint_left.mp (p.apart late j e) hz ((h.pass j (ok e)).step.shore hw active)
  · intro j a d
    rw [← p.inside a d]
    exact ⟨rfl, h.rep hx F j (d.trans right)⟩

variable [SolverTheory]

/-- In summary: all this tray's service conditions. -/
theorem service (H : TrayTariff r (v.slots t) lo (v.cut t) price discount)
    (speed : Slot J → ℝ) (pos : 0 ≤ vol)
    (volume : ∀ i : Slot J, i.succ ≤ v.cut t → ∀ z ∈ b.S, ‖(v.jar i).reed.v z‖ ≤ vol) :
    (v.program b).Service b l r (b.wallet speed) v.reserve.base t lo (v.cut t)
      vol price discount where
  root _ _ := rfl
  loud hx := {
    nonneg := pos
    voices i e := (h.play hx i e).voice
    bound i e z hz :=
      ((h.play hx i e).volume z hz).trans_le (volume i e z hz)
  }
  ready := h.ready
  launch _ _ _ _ := ⟨rfl, fun _ => rfl⟩
  item {x F} hx hf :=
    H.item h.setup (h.ready hx hf)
      (fun i => (b.ell i.castSucc) ^ 2 • (v.island t).offer i (x i))
      (fun i mem => by rw [h.ell, h.lead_eq hx F i mem])
  family hx hd hf := {
    cell i := (h.setup.cell i).analytic
    root := hf
    F _ e := Mark.ana.defo.mpr ((h.bill e).disc (fun z hz => (h.plays (hx z hz)).mono e) hd)
    knob i e := (h.marked hx hd i e).knob
    seed i e := (h.marked hx hd i e).knob
    back i e := (h.marked hx hd i e).back
  }
  mark hx hd := by
    apply Mark.ana.mat.mpr
    apply Disc.sum
    intro i e
    exact (Disc.const _).smul ((h.facts i e).disc
      (fun z hz => h.plays (hx z hz) i (h.sales e).2.1) (hd i))
  voices hx hd i e := (h.marked hx hd i e).voice

end Launchpad

variable [Fintype Tray] [LinearOrder Tray] {u : Tray}

def Separated (v : Formation w J Tray) : Prop :=
  ∀ t t', t' ≠ t → ∀ i ∈ v.slots t', i ∉ v.slots t

theorem markets (hd : v.Separated) (ht : t ≤ u) :
    (v.island t).Markets b (v.slots t) ((v.program b).leader u) := by
  intro x y h
  unfold Volley.leader
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem t (by simpa),
    map_sub]
  · rfl
  · intro t' _ ne
    rw [sub_eq_zero]
    exact congrArg w.draw (Isle.lot_congr fun i mem => h i (hd t t' ne i mem))

open Motor StressInverse

theorem Launchpad.deal [Isle.Theory] [Params] [HarmonicTransfer.Return.Baseline]
    {d : ProbeBudget} {R : Receipt} {speed fee : Slot J → ℝ} {x}
    (h : v.Launchpad b l r c extra (v.cut u))
    (hd : v.Separated) (order : Monotone v.cut) (ht : t ≤ u)
    (hx : v.Fine u x)
    (hp : ∀ i, 0 ≤ speed i)
    (sell : (v.island t).Shell b (v.slots t) d fee R)
    (fund : ∀ i ∈ v.slots t, fee i ≤ speed i)
    (radius : ℝ) :
    Deal d (b.wallet speed) x radius ((v.program b).leader u) R :=
  sell.deal (markets hd ht) (h.mono (order ht)).facts
    (fun i mem => (h.plays hx i ((h.sales mem).2.1.trans (order ht))).toRatchet) hp fund _

end Formation
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
