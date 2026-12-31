module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFiber

/-!
A finite event schedule for proving `Process`. Gate time and one legal
Stamp entry (factored chartwise at events) fixed; caps and actual Gate not
yet fixed. We will get a production DAG, its contracted entry equal to
oscillator extraction, and (after damping) an upper price bound uniform in
caps and in Gates obeying a local bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

/-- Schedule with oscillator endpoints and cuts, stamp and panel factors and gate site.
Parameters include frame and penalty for the downstream DAG. -/
structure Plan (f : Frame s) (M : Osc p L) (d : Penalty) (l : L) (R : Rack s p L) where
  valid : M.Valid
  E : Type
  [finite : Fintype E]
  [order : LinearOrder E]
  time : E → ℝ
  mono : Monotone time
  gate : E
  lo : Var → E
  hi : Var → E
  cut : Var → E
  time_lo : ∀ o ∈ M.dom, time (lo o) = (M.port o).lo
  time_hi : ∀ o ∈ M.dom, time (hi o) = (M.port o).hi
  time_cut : ∀ o ∈ M.dom, time (cut o) = (M.port o).cut
  stamp : E → s.ι → Poly p Var
  tame : ∀ e, Tame s (fun i ↦ {stamp e i})
  here : ∀ e i, M.Here (time e) l (stamp e i)
  assign : R.I → E
  time_assign : ∀ j, time (assign j) = (R.cell j).time
  legal : R.Legal M

attribute [instance] Plan.finite Plan.order

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

abbrev panel (e : P.E) := (R.fiber P.assign e).gather (P.time e)

lemma legal_panel (e) : (P.panel e).Legal M :=
  Rack.legal_gather (R.fiber P.assign e) (fun j => P.legal j.1) _ fun j =>
    (P.time_assign j.1).symm.trans (congrArg _ j.2)

/-- Combined stamp at small-leg entry only (excluding rack). -/
def raw (i : s.ι) := ∏ e, P.stamp e i

/-- If `early`, gate event is before simultaneous low endpoints and panels.
Otherwise, it is after simultaneous high endpoints and panels. -/
def OrderGate (early : Bool) : Prop :=
  if early then
    (∀ o ∈ M.dom, (M.port o).lo = P.time P.gate → P.gate < P.lo o) ∧
    ∀ j, (R.cell j).time = P.time P.gate → P.gate < P.assign j
  else
    (∀ o ∈ M.dom, (M.port o).hi = P.time P.gate → P.hi o < P.gate) ∧
    ∀ j, (R.cell j).time = P.time P.gate → P.assign j < P.gate

/-- Participants at an event. -/
def part (e : P.E) : Finset Var :=
  M.dom.filter fun o ↦ P.lo o ≤ e ∧ e ≤ P.hi o

abbrev Pr (e : P.E) := ↥(P.part e)

variable {o : Var} {e : P.E}

lemma lo_lt_cut (ho : o ∈ M.dom) : P.lo o < P.cut o := by
  apply P.mono.reflect_lt
  rw [P.time_lo _ ho,P.time_cut _ ho]
  exact (P.valid.good _ ho).active.1

lemma cut_lt_hi (ho : o ∈ M.dom) : P.cut o < P.hi o := by
  apply P.mono.reflect_lt
  rw [P.time_cut _ ho,P.time_hi _ ho]
  exact (P.valid.good _ ho).active.2

lemma lo_lt_hi (ho : o ∈ M.dom) : P.lo o < P.hi o :=
  (P.lo_lt_cut ho).trans (P.cut_lt_hi ho)

lemma mem_part : o ∈ P.part e ↔ o ∈ M.dom ∧ P.lo o ≤ e ∧ e ≤ P.hi o :=
  Finset.mem_filter

lemma part_dom (h : o ∈ P.part e) : o ∈ M.dom := (P.mem_part.mp h).1

lemma active_part : M.active (P.time e) ⊆ P.part e := by
  rintro o ⟨ho,hl,hg⟩
  apply P.mem_part.mpr
  rw [← P.time_lo _ ho] at hl
  rw [← P.time_hi _ ho] at hg
  exact ⟨ho,(P.mono.reflect_lt hl).le,(P.mono.reflect_lt hg).le⟩

/-- Edge for an oscillator between consecutive events on its interval. -/
@[ext] structure Edge where
  var : Var
  src : P.E
  dst : P.E
  dom : var ∈ M.dom
  cover : src ⋖ dst
  left : P.lo var ≤ src
  right : dst ≤ P.hi var

instance : Fintype P.Edge :=
  Fintype.ofInjective (fun g ↦ ((⟨g.var,g.dom⟩ : M.dom),g.src,g.dst)) fun _ _ he ↦
    Edge.ext (congrArg (fun x ↦ x.1.val) he)
      (congrArg (fun x ↦ x.2.1) he) (congrArg (fun x ↦ x.2.2) he)

/-- Endpoint (`b=true`: low). -/
def endpoint (b : Bool) (o : Var) := if b then P.lo o else P.hi o

lemma part_endpoint (b) (ho : o ∈ M.dom) : o ∈ P.part (P.endpoint b o) := by
  cases b
  · exact P.mem_part.mpr ⟨ho,(P.lo_lt_hi ho).le,le_rfl⟩
  · exact P.mem_part.mpr ⟨ho,le_rfl,(P.lo_lt_hi ho).le⟩

namespace Edge
variable {P} (g : P.Edge)

/-- Event where this edge points in (`b=true`) or out. -/
def event (b : Bool) := if b then g.dst else g.src

lemma part (b) : g.var ∈ P.part (g.event b) := by
  cases b
  · exact P.mem_part.mpr ⟨g.dom,g.left,g.cover.lt.le.trans g.right⟩
  · exact P.mem_part.mpr ⟨g.dom,g.left.trans g.cover.lt.le,g.right⟩

lemma ne_endpoint (b) : g.event b ≠ P.endpoint b g.var := by
  cases b
  · exact (g.cover.lt.trans_le g.right).ne
  · exact (g.left.trans_lt g.cover.lt).ne'

lemma ext_event (h : P.Edge) (hv : g.var = h.var) {b : Bool}
    (he : g.event b = h.event b) : g = h := by
  cases b
  · change g.src = h.src at he
    exact Edge.ext hv he (le_antisymm (g.cover.ge_of_gt (he.trans_lt h.cover.lt))
      (h.cover.ge_of_gt (he.symm.trans_lt g.cover.lt)))
  · change g.dst = h.dst at he
    exact Edge.ext hv (le_antisymm (h.cover.le_of_lt (g.cover.lt.trans_eq he))
      (g.cover.le_of_lt (h.cover.lt.trans_eq he.symm))) he

end Edge

lemma exists_edge (ho : o ∈ P.part e) {b} (h : e ≠ P.endpoint b o) :
    ∃ g : P.Edge, g.var = o ∧ g.event b = e := by
  obtain ⟨ho,hl,hr⟩ := P.mem_part.mp ho
  cases b
  · obtain ⟨t,hc,hr⟩ := exists_covBy_le_of_lt (hr.lt_of_ne h)
    exact ⟨⟨o,e,t,ho,hc,hl,hr⟩,rfl,rfl⟩
  · obtain ⟨t,hl,hc⟩ := exists_le_covBy_of_lt (hl.lt_of_ne (Ne.symm h))
    exact ⟨⟨o,t,e,ho,hc,hl,hr⟩,rfl,rfl⟩

/-- Accounting for a side (input / output): external oscillator endpoints
or internal edges. -/
abbrev Pulse := ↥M.dom ⊕ P.Edge

def var : P.Pulse → Var := Sum.elim Subtype.val Edge.var

def event (b : Bool) : P.Pulse → P.E :=
  Sum.elim (fun o ↦ P.endpoint b o) (fun g ↦ g.event b)

lemma part_event (b) (x) : P.var x ∈ P.part (P.event b x) := by
  cases x with
  | inl o => exact P.part_endpoint b o.property
  | inr g => exact g.part b

lemma event_inj {x y : P.Pulse} (hv : P.var x = P.var y) {b}
    (he : P.event b x = P.event b y) : x = y := by
  rcases x with a|g <;> rcases y with c|h
  · exact congrArg _ (Subtype.ext hv)
  · exact (h.ne_endpoint b (he.symm.trans (congrArg (P.endpoint b) hv))).elim
  · exact (g.ne_endpoint b (he.trans (congrArg (P.endpoint b) hv.symm))).elim
  · exact congrArg _ (g.ext_event h hv he)

lemma exists_pulse (ho : o ∈ P.part e) (b) :
    ∃ x, P.var x = o ∧ P.event b x = e := by
  by_cases h : e = P.endpoint b o
  · exact ⟨.inl ⟨o,P.part_dom ho⟩,rfl,h.symm⟩
  obtain ⟨g,hg⟩ := P.exists_edge ho h
  exact ⟨.inr g,hg⟩

lemma part_of_event {b} {x : P.Pulse} (h : P.event b x = e) : P.var x ∈ P.part e :=
  h ▸ P.part_event b x

abbrev Fiber (b) (e : P.E) := {x // P.event b x = e}

def participants (b) (e) : P.Fiber b e ≃ P.Pr e :=
  Equiv.ofBijective (fun x ↦ ⟨P.var x.1, P.part_of_event x.2⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (P.event_inj (congrArg Subtype.val he) (x.2.trans y.2.symm))
    · intro u
      obtain ⟨x,hv,he⟩ := P.exists_pulse u.property b
      exact ⟨⟨x,he⟩,Subtype.ext hv⟩)

/-- We can choose a side separately per oscillator. -/
def rounds (b : Var → Bool) : P.Pulse ≃ Σ e, P.Pr e :=
  Equiv.ofBijective (fun x ↦ ⟨_,⟨_,P.part_event (b (P.var x)) x⟩⟩) (by
    constructor
    · intro x y h
      have hv : P.var x = P.var y := congrArg (fun i ↦ i.2.val) h
      have he : P.event (b (P.var x)) x = P.event (b (P.var y)) y := congrArg Sigma.fst h
      rw [hv] at he
      exact P.event_inj hv he
    · rintro ⟨e,⟨o,ho⟩⟩
      obtain ⟨x,rfl,rfl⟩ := P.exists_pulse ho (b o)
      exact ⟨x,rfl⟩)

@[to_additive]
lemma weave_prod (b : Var → Bool) {α : Type*} [CommMonoid α]
    (F : ∀ e, P.Pr e → α) :
    ∏ e, ∏ u, F e u =
      (∏ o : M.dom, F (P.endpoint (b o) o) ⟨o,P.part_endpoint _ o.property⟩) *
      ∏ g : P.Edge, F (g.event (b g.var)) ⟨g.var,g.part _⟩ := by
  have h := (P.rounds b).prod_comp (fun u ↦ F u.1 u.2)
  rw [Fintype.prod_sum_type,Fintype.prod_sigma] at h
  exact h.symm

/-- Is the row-facing wire an input? -/
def row (_ : Plan f M d l R) (o : Var) := (M.port o).rowFirst

def power (o : Var) := !P.row o

abbrev rowEnd (o : Var) := P.endpoint (P.row o) o

abbrev powerEnd (o : Var) := P.endpoint (P.power o) o

variable {P}

/-- Where the edge is the row-facing wire (farther from row endpoint). -/
abbrev Edge.far (g : P.Edge) := g.event (P.row g.var)

/-- Where the edge is the power-facing wire (nearer to row endpoint). -/
abbrev Edge.near (g : P.Edge) := g.event (P.power g.var)

variable (P)

def index : P.E ≃o Fin (Fintype.card P.E) :=
  (Fintype.orderIsoFinOfCardEq P.E rfl).symm

def height (e : P.E) : ℝ :=
  (P.index e).val / ((Fintype.card P.E : ℝ) + 1)

lemma height_mono : StrictMono P.height := by
  intro x y h
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (P.index.strictMono h)) (by positivity)

lemma height_mem (e) : 0 ≤ P.height e ∧ P.height e ≤ 1 := by
  unfold height
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    ((Nat.cast_le.mpr (P.index e).isLt.le).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- Slight wobble of the default depth, so wires decay. -/
def depth (e : P.E) (o : Var) : ℝ :=
  M.base o + if P.row o then 1 - P.height e else P.height e

lemma base_le (e o) : M.base o ≤ P.depth e o :=
  le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr (P.height_mem e).2) (P.height_mem e).1)

lemma depth_le (e o) : P.depth e o ≤ M.base o + 1 := by
  refine add_le_add le_rfl ?_
  split
  · exact sub_le_self _ (P.height_mem e).1
  · exact (P.height_mem e).2

variable {P}

lemma Edge.decay (g : P.Edge) : P.depth g.far g.var < P.depth g.near g.var := by
  have h := P.height_mono g.cover.lt
  cases hr : P.row g.var <;>
    simpa [depth,Edge.far,Edge.near,power,hr,Edge.event] using h

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
