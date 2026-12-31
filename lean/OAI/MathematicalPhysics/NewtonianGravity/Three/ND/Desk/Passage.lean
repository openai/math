module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Cells
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.Three.Point

/-!
# Realization and accuracy on the success set (§CJ)

For a single scale under the hypotheses of `Cells`, prove the digital
specification given the loss bound. Follow the trace of the actual gates
in normalized coordinates and then identify endpoints in both the ordinary
and cell coordinate conventions. We work with every prefix of
the circuit (index `r`, number of gates through the checkpoint
under consideration); pulse index `a` into `w` runs through
the schedule of requests (`VGate`). `cut r` is the pulse index at the
checkpoint. `n` in the desk is the size index, not the
number of gates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk

open CJ Filter Topology Mech Set
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3

-- Use the single-scale hypotheses uniformly on helper lemmas.
set_option linter.unusedSectionVars false

-- Avoid expensive unfolding of bus and base encoding.
attribute [local irreducible] Bus.encode NBScale.base

variable {D : Dim}

/-!
## From successful runs to bounded passages (§CJ)

Use correctness of the schedule and the actual trip specifications on both
the trajectory itself and pairs of trajectories related by symmetry.
-/

section
variable (X : Desk D)

/-- Trace at pulse index a. Uses the packed ordinary input. -/
def tape (e : ℝ) (x : D.Box) (a : ℕ) : D.NPhase :=
  run X.T.act a (X.Pz e (X.ord e x))

/-- Running budget up to gate index r. -/
def spent (r : ℕ) : ℝ := (X.cut r : ℝ) * X.T.cost

/-- Indices of the checkpoints in this execution. -/
abbrev I := { r // r ≤ X.c.length }

abbrev first : X.I := ⟨0, Nat.zero_le _⟩

def dest (r : X.I) (e : ℝ) (x : D.Box) :=
  X.g.perm (X.c.take r) (X.bus e x.1) (X.label x)

abbrev ideal (r : X.I) := X.q.ideal (X.c.take r)
abbrev pass (r : X.I) := X.upto r
abbrev action (r : X.I) := X.proc.actionOf X.g (X.pass r)

lemma ideal_eq (r : X.I) (e x) :
    X.ideal r e x = (x.1, X.g.center (X.dest r e x) + X.g.offset x.2) := rfl

def endpoint (r : X.I) (e : ℝ) (x : D.Box) := X.tape e x (X.cut r)

/-- Delivery from the normalized seed at cell i. -/
def deliver (r : X.I) (i : X.g.Idx) :=
  run X.T.act (X.cut r) ∘ X.m.lift (X.g.center i)

/-- Delivery followed by decentering from cell j. Ideally identity. -/
def send (r : X.I) (i j : X.g.Idx) :=
  X.m.lift (-X.g.center j) ∘ X.deliver r i

def output (r : X.I) (e : ℝ) (x : D.Box) := X.pass r e (X.ord e x)

lemma output_eq (r : X.I) (e x) : X.output r e x = X.Uz (X.endpoint r e x) := rfl

abbrev bench := X.nb.bench X.coupling

end

lemma trip_chain {E : Type} {B : Bench D E} {a b : ℕ} {c : ℝ}
    (p : ℕ → E → D.State) (x : ℕ → E × E)
    (hab : a ≤ b)
    (h : ∀ i < b, Trip B true c (p i) (p (i + 1)) (x i) (x (i + 1))) :
    Trip B (decide (a < b)) (b * c - a * c) (p a) (p b) (x a) (x b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [decide_eq_false (lt_irrefl _), sub_self]
    exact Trip.refl ..
  | succ b hab ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_sub_right_comm, decide_eq_true (Nat.lt_succ_of_le hab)]
    simpa using (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).trans (h b (Nat.lt_succ_self _))

namespace Good

variable {X : Desk D} [X.k.Strong] (h : X.Good)
include h

variable (r : X.I) {e : ℝ} {x : D.Box}

lemma ordinary_pack (hx : x ∈ X.success e) :
    X.Pz e (X.ord e x) = X.m.lift (X.g.center (X.label x)) (X.raw e x) := by
  have eq : X.ord e x =
      X.lift e (X.g.center (X.label x)) (x.1, X.g.offset x.2) :=
    Prod.ext rfl (X.g.center_index_add_offset x.2).symm
  rw [eq]
  exact h.P_lift (x := (x.1, X.g.offset x.2)) (X.success_wide (x := x) hx)
    (h.tiny_center (h.success_offset hx) _)

lemma endpoint_eq (hx : x ∈ X.success e) :
    X.endpoint r e x = X.deliver r (X.label x) (X.raw e x) :=
  congrArg (run X.T.act (X.cut r)) (h.ordinary_pack hx)

lemma cut_le : X.cut r ≤ X.w.length :=
  (h.cuts.strict.monotone r.prop).trans_eq h.cuts.stop

/-- Correctness conclusions about the trace and its endpoint. -/
lemma trace_data (hx : x ∈ X.success e) :
    (∀ a ≤ X.cut r, X.tape e x a ∈ pad X.H (X.P e x.1)) ∧
    ABound X.tube
      (X.deliver r (X.label x) - X.m.lift (X.g.center (X.dest r e x)))
      (X.raw e x) X.err ∧
    ABound X.tube
      (X.send r (X.label x) (X.dest r e x) - id)
      (X.raw e x) X.err := by
  simp only [tape, h.ordinary_pack hx]
  have c := h.center (X.success_wide hx)
  have len : (X.w.take (X.cut r)).length = X.cut r :=
    List.length_take_of_le (h.cut_le r)
  have acc : X.m.Accurate X.H (X.R (-X.k.gate)) (X.P e x.1) (X.w.take (X.cut r)) X.T.act := by
    intro i hi
    rw [List.getElem_take]
    exact c.accurate _ _
  have est := h.cuts.implements _ r.prop X.m _ _ X.T.act c.regular acc hx.2 (X.label x)
  rw [len] at est
  exact est

lemma tape_bounds (hx : x ∈ X.success e) {a} (ha : a ≤ X.cut r) :
    (X.tape e x a).1 ∈ X.bases ∧ ‖(X.tape e x a).2‖ ≤ X.H :=
  let m := (h.trace_data r hx).1 a ha
  ⟨⟨_, _, X.success_wide hx, m.1⟩, m.2⟩

variable {e' : ℝ} {y : D.Box}

lemma trace_trip (hx : x ∈ X.success e) (hy : y ∈ X.success e')
    {a} (ha : a ≤ X.cut r) :
    Trip X.bench (decide (a < X.cut r)) (X.spent r - a * X.T.cost)
      (X.T.port a) (X.T.port (X.cut r))
      (X.tape e x a, X.tape e' y a) (X.endpoint r e x, X.endpoint r e' y) := by
  apply trip_chain X.T.port (fun i => (X.tape e x i, X.tape e' y i)) ha
  intro i hi
  have u := h.tape_bounds r hx hi.le
  have v := h.tape_bounds r hy hi.le
  exact h.trip (hi.trans_le (h.cut_le r)) _ _ u.1 v.1 u.2 v.2

lemma start_buffer (hx : x ∈ X.success e) : X.ord e x ∈ X.buffer e :=
  h.cells.ordinary_mem_buffer e hx.1

lemma start_phys (x : D.Box) : X.bench.phys (X.tape e x 0) := rfl

lemma start_inputs (hx : x ∈ X.success e) :
    X.bench.inputs (X.tape e x 0) = X.inp e := by
  have m := h.start_buffer hx
  change X.nb.phys (X.nb.par (X.P e (X.ord e x).1)) = _
  rw [h.par_P (X.pad_wide m.1), X.phys_par]

lemma endpoint_preserves (hx : x ∈ X.success e) (hy : y ∈ X.success e') :
    Preserves X.bench (X.tape e x 0, X.tape e' y 0) (X.endpoint r e x, X.endpoint r e' y) :=
  (h.trace_trip r hx hy (Nat.zero_le _)).keeps (h.start_phys x) (h.start_phys y)

lemma endpoint_inputs (hx : x ∈ X.success e) :
    X.bench.inputs (X.endpoint r e x) = X.inp e :=
  (h.endpoint_preserves r hx hx).fst_eq.trans (h.start_inputs hx)

lemma endpoint_par (hx : x ∈ X.success e) :
    X.nb.par (X.endpoint r e x).1 = X.par e :=
  have q := congrArg Prod.snd (h.endpoint_inputs r hx)
  Prod.ext (h.endpoint_preserves r hx hx).fst q

lemma output_pack (hx : x ∈ X.success e) : X.Pz e (X.output r e x) = X.endpoint r e x :=
  Prod.ext (h.P_U (h.tape_bounds r hx le_rfl).1 (h.endpoint_par r hx)) rfl

/-- The pair of trajectories is related when the ordinary inputs are. -/
lemma output_symm (hx : x ∈ X.success e) {g : D.Symmetry} (hg : g.Diag)
    (hy : y ∈ X.success (g.energy * e))
    (eq : X.ord (g.energy * e) y = g.vbox (X.ord e x)) :
    X.output r (g.energy * e) y = g.vbox (X.output r e x) := by
  have p := h.endpoint_preserves r hx hy
  have ep : X.endpoint r (g.energy * e) y = g.nPhase (X.endpoint r e x) := by
    apply p.symm g hg
    change X.Pz _ (X.ord _ y) = g.nPhase (X.Pz _ (X.ord _ x))
    rw [eq]
    exact Prod.ext (h.P_symm (X.pad_wide (h.start_buffer hx).1) hg) rfl
  rw [X.output_eq, X.output_eq, ep]
  have t := (h.base (h.tape_bounds r hx le_rfl).1).good
  exact Prod.ext (t.base_nb hg) rfl

lemma ideal_in (hx : x ∈ X.success e) : X.ideal r e x ∈ X.cylinder e :=
  ⟨hx.1.1, X.g.move_mem h.valid hx.1.2 _⟩

lemma ideal_lift (hx : x ∈ X.success e) :
    X.Pz e (X.ord e (X.ideal r e x)) =
      X.m.lift (X.g.center (X.dest r e x)) (X.raw e x) := by
  have off := h.success_offset hx
  have eq : X.ord e (X.ideal r e x) =
      X.lift e (X.g.center (X.dest r e x)) (x.1, X.g.offset x.2) := by
    rw [X.ideal_eq]
    exact X.proc.ordinary_center_add X.g e x.1 _ off
  rw [eq]
  exact h.P_lift (x := (x.1, X.g.offset x.2)) (X.success_wide (x := x) hx)
    (h.tiny_center off _)

lemma endpoint_dist (hx : x ∈ X.success e) :
    dist (X.endpoint r e x) (X.Pz e (X.ord e (X.ideal r e x))) ≤ X.err := by
  rw [h.endpoint_eq r hx, h.ideal_lift r hx, dist_eq_norm]
  exact (h.trace_data r hx).2.1.norm_le (by rates_pos)

lemma output_close (hx : x ∈ X.success e) :
    dist (X.output r e x) (X.ord e (X.ideal r e x)) ≤ X.tol := by
  let y := X.ord e (X.ideal r e x)
  have yw := X.pad_wide (h.cells.ordinary_mem_buffer e (h.ideal_in r hx)).1
  have off := h.norm_offset (h.success_offset hx)
  have pd : X.Pz e y ∈ pad X.H (X.P e x.1) := by
    unfold y
    rw [h.ideal_lift r hx]
    exact h.model_lift_pad (X.success_wide hx) (h.center_cap _) off
  have d := h.endpoint_dist r hx
  have m := (h.trace_data r hx).1 _ le_rfl
  rw [Prod.dist_eq, max_le_iff] at d ⊢
  refine ⟨?_, d.2.trans (by pay h)⟩
  have eq : X.U (X.Pz e y).1 = y.1 := h.U_P yw
  change dist (X.U (X.endpoint r e x).1) y.1 ≤ _
  rw [← eq]
  exact (h.U_lip (p := (X.endpoint r e x).1) (X.success_wide hx) m.1 pd.1).trans (by pay h [d.1])

lemma tol_small : X.tol ≤ X.lam ^ 2 / 2 := by pay h

lemma output_cell (hx : x ∈ X.success e) :
    (X.output r e x).2 ∈ X.g.box ∧ X.label (X.output r e x) = X.dest r e x ∧
    X.Inside (X.output r e x).2 := by
  have hd : dist (X.output r e x).2 (X.ideal r e x).2 ≤ X.digit :=
    ((le_max_right _ _).trans (h.output_close r hx)).trans (by pay h)
  have di : dist (X.ideal r e x).2 (X.g.center (X.dest r e x)) < X.g.mesh / 2 - X.digit := by
    simpa [X.ideal_eq, dist_eq_norm] using X.offset_lt hx
  apply h.inside_of_sub
  rw [← dist_eq_norm]
  apply (dist_triangle _ (X.ideal r e x).2 _).trans_lt
  exact (add_lt_add_of_le_of_lt hd di).trans_le (by rw [add_sub_cancel])

omit h in
lemma buffer_dist {q : Digital.Goal D} {e : ℝ} {y z : D.Box}
    (hy : y ∈ q.cylinder e) (hz : z.2 ∈ q.grid.box) (hd : dist z y ≤ q.lam ^ 2) :
    z ∈ q.buffer e := Digital.Goal.mem_buffer_of_dist hz hy.1 ((le_max_left _ _).trans hd)

lemma output_buffer (hx : x ∈ X.success e) : X.output r e x ∈ X.buffer e := by
  refine buffer_dist (h.ideal_in r hx) (h.output_cell r hx).1 ?_
  apply (dist_triangle _ (X.ord e (X.ideal r e x)) _).trans
  have d := (h.cells.ordinary.close e _ (X.q.cylinder_subset e (h.ideal_in r hx))).trans
    h.gap_half.le
  exact (add_le_add ((h.output_close r hx).trans h.tol_small) d).trans
    (by rw [add_halves]; exact le_rfl)

lemma point (hx : x ∈ X.success e) :
    X.T.port (X.cut r) (X.endpoint r e x) = X.ch.stop (X.cp r) X.wt e (X.output r e x) := by
  rw [← h.output_pack r hx]
  exact h.route.point _ (h.cut_le r) ..

lemma leg (m : X.I) (lt : r.val < m.val) (hx : x ∈ X.domain e) :
    X.q.leg e (X.spent m - X.spent r) (X.cp r) (X.pass r e x) (X.cp m) (X.pass m e x) := by
  obtain ⟨x, hx, rfl⟩ := hx
  have l := h.cuts.strict lt
  have t := h.trace_trip m hx hx l.le
  rw [decide_eq_true l, ← endpoint] at t
  have f := (h.endpoint_preserves r hx hx).fst
  have p := t.pass h.geometry.compose f f
  dsimp only at p
  rwa [h.endpoint_inputs r hx, h.point r hx, h.point m hx] at p

lemma cp_zero : X.cp 0 = .hatch false := by rw [cp, h.cuts.start, h.route.start]

lemma start (hx : x ∈ X.domain e) : X.pass X.first e x = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  change X.Uz (X.tape e y (X.cut 0)) = X.ord e y
  rw [h.cuts.start]
  exact Prod.ext (h.U_P (X.pad_wide (h.start_buffer hy).1)) rfl

lemma cost : X.spent r - X.spent 0 ≤ X.budget := by
  rw [spent, spent, h.cuts.start, Nat.cast_zero, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cut_le r)) h.route.nonneg).trans
    h.route.cost

lemma passed (pos : 0 < r.val) (hx : x ∈ X.domain e) :
    X.q.leg e X.budget (.hatch false) x (X.cp r) (X.pass r e x) := by
  have p := h.leg X.first r pos hx
  rw [h.start hx, show X.cp X.first = _ from h.cp_zero] at p
  exact Dim.Pass.mono p (h.cost r)

end Good

/-!
## The action on successful inputs (§CJ)

* The second endpoint estimate is in recentered normalized coordinates.
  We identify the seeds before and after as the input / output coordinates
  of this map.
* This gives both global injectivity and accuracy after returning through
  the packing maps.
-/

section
variable (X : Desk D) (r : X.I)

lemma action_cell (e x) : X.action r e x = X.cell e (X.output r e x) := rfl

lemma label_cell (e y) : X.label (X.cell e y) = X.label y := rfl

lemma cell_raw (e y) :
    X.raw e (X.cell e y) = X.Pz e (X.lift e (-X.g.center (X.label y)) y) := by
  refine Prod.ext rfl ?_
  change X.g.offset y.2 = -X.g.center (X.g.index y.2) + y.2
  rw [Grid.offset, sub_eq_neg_add]

def seat (i : X.g.Idx) (e : ℝ) (x : D.Box) : D.NPhase :=
  (X.P e x.1, x.2 - X.g.center i)

lemma seat_here (e x) : X.seat (X.label x) e x = X.raw e x := rfl

/-- Residual from the desired translation, on returning from normalized coordinates. -/
def resid (i j : X.g.Idx) (e : ℝ) (x : D.Box) : D.Box :=
  X.Uz (X.send r i j (X.seat i e x)) - X.Uz (X.seat i e x)

def delta (i j : X.g.Idx) : D.Box := (0, X.g.center j - X.g.center i)

lemma ideal_translate (e x) :
    X.ideal r e x = x + X.delta (X.label x) (X.dest r e x) := by
  rw [X.ideal_eq, delta, Grid.offset]
  exact Prod.ext (add_zero _).symm (add_sub_left_comm _ _ _)

end

namespace Good

variable {X : Desk D} [X.k.Strong] (h : X.Good)
include h

variable (r : X.I) {e : ℝ} {x : D.Box}

/-! ### Centered coordinates -/

lemma action_label (hx : x ∈ X.success e) : X.label (X.action r e x) = X.dest r e x := by
  rw [X.action_cell, X.label_cell, (h.output_cell r hx).2.1]

lemma action_wide (hx : x ∈ X.success e) : (X.action r e x).1 ∈ X.wide e := by
  rw [X.action_cell]; exact h.cell_wide (h.output_buffer r hx)

lemma action_raw (hx : x ∈ X.success e) :
    X.raw e (X.action r e x) = X.send r (X.label x) (X.dest r e x) (X.raw e x) := by
  have v : X.Tiny (-X.g.center (X.label (X.output r e x))) (X.output r e x).2 :=
    (h.tiny_index (h.output_cell r hx).1).neg
  rw [X.action_cell, X.cell_raw,
    h.P_lift (x := X.output r e x) (X.pad_wide (h.output_buffer r hx).1) v,
    h.output_pack r hx, h.endpoint_eq r hx, (h.output_cell r hx).2.1]
  rfl

lemma action_raw_close (hx : x ∈ X.success e) :
    dist (X.raw e (X.action r e x)) (X.raw e x) ≤ X.err := by
  rw [h.action_raw r hx, dist_eq_norm]
  exact (h.trace_data r hx).2.2.norm_le (by rates_pos)

lemma action_bus (hx : x ∈ X.success e) : X.bus e (X.action r e x).1 = X.bus e x.1 :=
  h.bus_eq hx ((le_max_left _ _).trans ((h.action_raw_close r hx).trans (by pay h)))

/-! ### Global injectivity -/

lemma seed_unique {y : D.Box} (hx : x ∈ X.success e) (hy : y ∈ X.success e)
    (hl : X.label x = X.label y) (hr : X.raw e x = X.raw e y) : x = y := by
  change (X.P e x.1, X.g.offset x.2) = (X.P e y.1, X.g.offset y.2) at hr
  obtain ⟨hf₀, hs⟩ := Prod.mk.inj hr
  have hf := congrArg X.U hf₀
  rw [h.U_P (X.success_wide hx), h.U_P (X.success_wide hy)] at hf
  rw [Grid.offset, Grid.offset, show X.g.index x.2 = _ from hl] at hs
  exact Prod.ext hf (sub_left_inj.mp hs)

omit h in
lemma injective_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a b : E} {r ε : ℝ}
    (hf : ABound r (f - id) a ε) (hr : 0 < r) (he : ε < r / 2)
    (hd : dist b a ≤ r / 2) (eq : f a = f b) : a = b := by
  have lip := lip_half hf hr hd ((dist_self _).le.trans (half_pos hr).le)
  simp only [Pi.sub_apply, id_eq, eq, dist_sub_left] at lip
  by_contra hab
  have lt := (div_lt_one (half_pos hr)).mpr he
  exact (mul_lt_of_lt_one_left (dist_pos.mpr (Ne.symm hab)) lt).not_ge lip

lemma action_inj (e : ℝ) : InjOn (X.action r e) (X.success e) := by
  intro x hx y hy eq
  have d : dist (X.raw e y) (X.raw e x) ≤ X.tube / 2 := by
    apply (dist_triangle _ (X.raw e (X.action r e y)) _).trans
    have m := (dist_comm ..).le.trans (h.action_raw_close r hy)
    have b := h.action_raw_close r hx
    rw [eq] at b
    exact (add_le_add m b).trans (by pay h)
  have p : X.dest r e x = X.dest r e y := by
    rw [← h.action_label r hx, ← h.action_label r hy, eq]
  have l : X.label x = X.label y := by
    unfold dest at p
    rw [← h.action_bus r hx, ← h.action_bus r hy, eq] at p
    exact (X.g.perm _ _).injective p
  refine h.seed_unique hx hy l (injective_near (h.trace_data r hx).2.2 (by rates_pos)
    (by pay h) d ?_)
  rw [← h.action_raw r hx, eq, h.action_raw r hy, l, p]

/-! ### Accuracy -/

lemma unseat (hb : x.1 ∈ X.wide e) :
    X.Uz (X.raw e x) = x - (0, X.g.center (X.label x)) :=
  Prod.ext ((h.U_P hb).trans (sub_zero _).symm) rfl

lemma resid_eq (hx : x ∈ X.success e) :
    X.resid r (X.label x) (X.dest r e x) e x = X.action r e x - X.ideal r e x := by
  rw [resid, X.seat_here, ← h.action_raw r hx, h.unseat (h.action_wide r hx),
    h.action_label r hx, h.unseat (X.success_wide hx), X.ideal_translate, delta,
    show (0, X.g.center (X.dest r e x) - X.g.center (X.label x)) =
      ((0, X.g.center (X.dest r e x)) : D.Box) - (0, X.g.center (X.label x))
      from Prod.ext (sub_zero _).symm rfl]
  abel

lemma resid_local (hx : x ∈ X.success e) :
    X.resid r (X.label x) (X.dest r e x) e =ᶠ[𝓝 x]
      fun y => X.action r e y - (y + X.delta (X.label x) (X.dest r e x)) := by
  filter_upwards [(h.success_open e).mem_nhds hx, h.stable hx] with y hy s
  have dj : X.dest r e y = X.dest r e x := by rw [dest, dest, s.1, s.2]
  rw [← dj, ← s.1, h.resid_eq r hy, X.ideal_translate]

lemma seat_bound (hx : x ∈ X.success e) :
    ABound (X.tube ^ 2) (fun y => X.seat (X.label x) e y - X.raw e x) x X.tube := by
  have id := ABound.sub_center (x := x) (r := X.tube ^ 2)
  have v := (h.ord (X.success_wide hx)).pack.variation
    (show X.tube ^ 2 ≤ _ by pay h)
  have p := v.comp (f := Prod.fst) id.fst (by rates_pos)
  have z := (p.prodMk id.snd).mono (show _ ≤ X.tube from max_le (by pay h) (by pay h))
  refine z.congr (fun y _ => Prod.ext rfl ?_)
  exact sub_sub_sub_cancel_right y.2 x.2 (X.g.center (X.label x))

-- Abstract conjugation estimate; avoids expensive reduction of the run.
lemma conjugate (f : D.Box → D.NPhase) (s : D.NPhase → D.NPhase)
    (m : ABound (X.tube ^ 2) (fun y => f y - f x) x X.tube)
    (hs : ABound X.tube (s - id) (f x) X.err)
    (u : ABound (2 * X.H⁻¹) X.U (f x).1 (X.R 0.01)) :
    ABound (X.tube ^ 2) (fun y => X.Uz (s (f y)) - X.Uz (f y)) x (X.tube ^ 3) := by
  let g := s ∘ f
  let p := f x
  have dg : ABound (X.tube ^ 2) (fun y => g y - f y) x X.err :=
    hs.comp (f := f) m (by rates_pos)
  have b : ABound (X.tube ^ 2) (fun y => g y - p) x (X.err + X.tube) := by
    simpa only [sub_add_sub_cancel] using dg.add m
  have a := u.comp_sub (M := X.H⁻¹) (f := fun y => (g y).1) (f' := fun y => (f y).1)
    (b.fst.mono (by pay h)) (m.fst.mono (by pay h)) dg.fst
    (lt_two_mul_self (by rates_pos))
  rw [two_mul, add_sub_cancel_right] at a
  exact (a.prodMk dg.snd).mono (max_le (by pay h) (by pay h))

lemma resid_bound (hx : x ∈ X.success e) :
    ABound (X.tube ^ 2) (X.resid r (X.label x) (X.dest r e x) e) x (X.tube ^ 3) :=
  h.conjugate (X.seat (X.label x) e) (X.send r (X.label x) (X.dest r e x))
    (h.seat_bound hx) (h.trace_data r hx).2.2 (h.center (X.success_wide hx)).unpack

lemma action_close (hx : x ∈ X.success e) :
    dist (X.action r e x) (X.ideal r e x) ≤ X.tol := by
  rw [dist_eq_norm, ← h.resid_eq r hx]
  exact ((h.resid_bound r hx).norm_le (by rates_pos)).trans (by pay h)

lemma action_buffer (hx : x ∈ X.success e) : X.action r e x ∈ X.buffer e :=
  buffer_dist (h.ideal_in r hx) (h.output_cell r hx).1
    ((h.action_close r hx).trans (h.tol_small.trans (half_le_self (sq_nonneg _))))

omit h in
lemma accuracy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : E → E} {x c : E} {r M : ℝ}
    (hr : 0 < r) (hf : ABound r f x M)
    (he : f =ᶠ[𝓝 x] fun y => g y - (y + c)) :
    AnalyticAt ℝ g x ∧ dist (fderiv ℝ g x) 1 ≤ M / r := by
  have eq : (fun y => f y + (y + c)) =ᶠ[𝓝 x] g :=
    he.mono fun _ hy => sub_eq_iff_eq_add.mp hy.symm |>.symm
  have a := hf.analyticAt hr
  refine ⟨(a.add (analyticAt_id.add analyticAt_const)).congr eq, ?_⟩
  have df := a.differentiableAt.hasFDerivAt
  have d : HasFDerivAt (fun y => f y + (y + c)) (fderiv ℝ f x + 1) x :=
    df.add ((hasFDerivAt_id x).add_const c)
  rw [← eq.fderiv_eq, d.fderiv, dist_eq_norm, add_sub_cancel_right]
  exact hf.norm_fderiv_le hr

lemma action_accuracy (hx : x ∈ X.success e) :
    AnalyticAt ℝ (X.action r e) x ∧ dist (fderiv ℝ (X.action r e) x) 1 ≤ X.tol := by
  have s := accuracy (by rates_pos) (h.resid_bound r hx) (h.resid_local r hx)
  exact ⟨s.1, s.2.trans (by pay h)⟩

/-!
## Passage on the success domain (§CJ)

Open success domain by the local inverse cell change; deduce analyticity
and symplecticity of the passage. Assemble the `Digital` fields given the
loss bound.
-/

variable {y : D.Box}

lemma cell_ord (hx : x ∈ X.buffer e) : X.cell e (X.ord e x) = x :=
  h.cells.ordinary.inverse e hx

lemma ord_cell (hx : x ∈ X.buffer e) : X.ord e (X.cell e x) = x :=
  h.cells.cell.inverse e hx

lemma at_dom (hy : y ∈ X.domain e) :
    y ∈ X.buffer e ∧ X.Inside y.2 ∧ X.cell e y ∈ X.success e := by
  obtain ⟨x, hx, rfl⟩ := hy
  change X.ord e x ∈ _ ∧ X.Inside (X.ord e x).2 ∧ X.cell e (X.ord e x) ∈ X.success e
  rw [h.cell_ord (X.success_buffer hx), show (X.ord e x).2 = x.2 from rfl]
  exact ⟨h.start_buffer hx, h.success_inside hx, hx⟩

lemma changes (hy : y ∈ X.buffer e) (hi : X.Inside y.2) :
    AnalyticAt ℝ (X.ord e) y ∧ AnalyticAt ℝ (X.cell e) y :=
  h.analytic_change (X.pad_wide hy.1) hy.2 hi.label

lemma domain_open (e) : IsOpen (X.domain e) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨b, i, s⟩ := h.at_dom hy
  have near : ∀ᶠ z in 𝓝 y, z ∈ X.buffer e := by
    have hp : IsOpen (X.q.pad e) := Metric.isOpen_thickening
    filter_upwards [continuousAt_fst.eventually (hp.mem_nhds b.1),
      continuousAt_snd.eventually i] with z hz hi using ⟨hz, hi.1⟩
  filter_upwards [near, (h.changes b i).2.continuousAt.eventually ((h.success_open e).mem_nhds s)]
    with z bz sz using ⟨X.cell e z, sz, h.ord_cell bz⟩

lemma action_inside (hx : x ∈ X.success e) : X.Inside (X.action r e x).2 :=
  (h.output_cell r hx).2.2

lemma pass_buffer (hy : y ∈ X.domain e) : X.pass r e y ∈ X.buffer e := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact h.output_buffer r hx

lemma conjugacy (hy : y ∈ X.domain e) :
    X.action r e (X.cell e y) = X.cell e (X.pass r e y) := by
  rw [X.action_cell, output, h.ord_cell (h.at_dom hy).1]

lemma pass_analytic (hy : y ∈ X.domain e) : AnalyticAt ℝ (X.pass r e) y := by
  obtain ⟨b, i, s⟩ := h.at_dom hy
  have co := (h.changes b i).2
  have ac := (h.action_accuracy r s).1
  have o := (h.changes (h.action_buffer r s) (h.action_inside r s)).1
  have m := o.comp_of_eq (ac.comp_of_eq co rfl) rfl
  apply m.congr
  filter_upwards [(h.domain_open e).mem_nhds hy] with z hz
  rw [Function.comp_apply, Function.comp_apply, h.conjugacy r hz, h.ord_cell (h.pass_buffer r hz)]

lemma pass_inj (e) : InjOn (X.pass r e) (X.domain e) := by
  intro y hy z hz eq
  obtain ⟨b, _, s⟩ := h.at_dom hy
  obtain ⟨b', _, s'⟩ := h.at_dom hz
  rw [← h.ord_cell b, ← h.ord_cell b']
  exact congrArg (X.ord e) (h.action_inj r e s s' (by rw [h.conjugacy r hy, h.conjugacy r hz, eq]))

lemma equivariant (g : D.Symmetry) (hg : g.Diag)
    (hy : y ∈ X.domain e) (hz : g.vbox y ∈ X.domain (g.energy * e)) :
    X.pass r (g.energy * e) (g.vbox y) = g.vbox (X.pass r e y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨z, sz, eq⟩ := hz
  rw [← eq]
  exact h.output_symm r hx hg sz eq

lemma pass_section (pos : 0 < r.val) (hy : y ∈ X.domain e) :
    Dim.IsSectionAt X.lam (X.S e) (X.pass r e) y := by
  have b := (h.at_dom hy).1
  have p := h.pass_buffer r hy
  exact h.geometry.isSectionAt
    (h.chartAt (.hatch false) (x := y) (X.pad_wide b.1) (h.box b.2))
    (h.chartAt (X.cp r) (x := X.pass r e y) (X.pad_wide p.1) (h.box p.2))
    (h.pass_analytic r hy).contDiffAt
    ((h.domain_open e).eventually_mem hy |>.mono fun _ hz => h.passed r pos hz)

lemma pass_carries (pos : 0 < r.val) (e j) :
    Carries (X.flux e j) (X.flux e j) (X.pass r e) (X.domain e) :=
  h.geometry.carries_flux X.lam_pos (h.domain_open e).measurableSet (h.pass_inj r e)
    (fun _ hy => h.pass_section r pos hy) j

lemma action_carries (pos : 0 < r.val) (e j) :
    Carries (X.flux e j) (X.flux e j) (X.action r e) (X.success e) := by
  have o := (h.cells.ordinary.carries e j).mono (h.success_open e).measurableSet
    (fun _ hx => X.success_buffer hx)
  have ps := (h.pass_carries r pos e j).comp o (mapsTo_image _ _)
  exact (h.cells.cell.carries e j).comp ps (fun _ hx => h.output_buffer r hx)

theorem motion (loss : X.LossOK) (pos : 0 < r.val) :
    Digital.Motion X.q X.proc (X.c.take r) (X.cp r) (X.pass r) where
  toCells := h.cells
  measurable_bus := h.measurable_bus
  bus_invariant _ hg _ _ hb hc := h.bus_symm hg (X.pad_wide hb) (X.pad_wide hc)
  success_in _ _ hx := hx.1
  success_open := h.success_open
  stable _ _ hx := h.stable hx
  domain_open := h.domain_open
  success_equivariant _ hg _ _ := h.success_equivariant hg
  omitted := loss
  action_in _ _ hx := h.action_buffer r hx
  action_analytic _ _ hx := (h.action_accuracy r hx).1
  destination _ _ hx := h.action_label r hx
  bus_kept _ _ hx := h.action_bus r hx
  passage_in _ _ hx := h.pass_buffer r hx
  passed _ _ hx := h.passed r pos hx
  passage_analytic _ _ hx := h.pass_analytic r hx
  symplectic _ _ hx := (h.pass_section r pos hx).preserves.pull_eq
  angular _ _ hx := (h.pass_section r pos hx).angular.self_of_nhds
  passage_carries := h.pass_carries r pos
  action_carries := h.action_carries r pos
  equivariant _ hg _ _ := h.equivariant r _ hg
  close _ _ hx := h.action_close r hx
  deriv_close _ _ hx := (h.action_accuracy r hx).2
  ordinary_close _ _ hx := h.output_close r hx

public theorem executes (loss : X.LossOK) : Digital.Executes X.q X.proc X.cp := by
  refine ⟨X.upto, X.spent, ?_⟩
  exact {
    length := h.cuts.length
    first := h.cp_zero
    last := by
      change X.cp X.c.length = .hatch true
      rw [cp, h.cuts.stop, h.route.stop]
    start := fun _ _ hx => h.start hx
    finish := rfl
    mono := fun _ _ e =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cuts.strict.monotone e)) h.route.nonneg
    cost := h.cost ⟨_, le_rfl⟩
    leg := fun _ _ lt le _ _ hx => h.leg ⟨_, lt.le.trans le⟩ ⟨_, le⟩ lt hx
    motion := fun i pos le => h.motion ⟨i, le⟩ loss pos
  }

end Good
end OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk
