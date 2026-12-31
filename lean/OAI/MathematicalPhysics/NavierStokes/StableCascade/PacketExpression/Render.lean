module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations


open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity SDK Book Set
open scoped FastVector

/-!
## DSL allocation

DAG reduction to tasks (each occupied once) and each task address assignment.
There are a shelf's worth of cells in the spatial cube. Take *all*
of these as a temporary board. Inputs and outputs each use the
lower half of the lane budget. To avoid any compatibility between
them (beyond sharing that cube), first evaluate into the upper
lanes, then copy back.
-/

section

variable {Γ : Ctx} {A : Alf} {F : Fam}

namespace Expr

/-- Add a fresh copy past the input leaves; thus every output computation
has a task that can use an upper lane. -/
abbrev wrap (x : Expr Γ A) : Expr Γ A := broad id x

theorem Fits.wrap {x : Expr Γ A} {R} (h : x.Fits R) : x.wrap.Fits R :=
  .broad h.size Proj.id h

/-- Needs a task cell. -/
def task : Expr Γ A → Prop
  | bit _ | src _ => False
  | _ => True

end Expr

open Expr

open Classical in
/-- Needed tasks for an array of computations. -/
def tasks (p : Prog Γ F) : Finset (Key Γ) :=
  (Finset.univ.biUnion fun i => (p i).wrap.nodes).filter fun e => e.2.task

theorem mem_tasks {p : Prog Γ F} {e} :
    e ∈ tasks p ↔ (∃ i, e ∈ (p i).wrap.nodes) ∧ e.2.task := by
  classical
  simp [tasks]

theorem wrap_task (p : Prog Γ F) (i : F.I) :
    (p i).wrap.key ∈ tasks p :=
  mem_tasks.mpr ⟨⟨i, key_mem _⟩, trivial⟩

theorem tasks_card {p : Prog Γ F} {H}
    (h : ∀ i, (p i).cost ≤ H) : ((tasks p).card : ℝ) ≤ F.count * (H + 1) := by
  classical
  have := (Finset.card_filter_le _ (fun e : Key Γ => e.2.task)).trans (Finset.card_biUnion_le
    (s := Finset.univ) (t := fun i => (p i).wrap.nodes))
  calc
    _ ≤ ∑ i, (p i).wrap.cost := by unfold Expr.cost; exact_mod_cast this
    _ ≤ ∑ _i : F.I, (H + 1) := Finset.sum_le_sum fun i _ =>
      (cost_broad ..).trans (add_le_add_left (h i) 1)
    _ = _ := by simp [Fam.count, mul_add]

/-- For evaluated set `m`: input leaves live, tasks live if evaluated. -/
def Live (m : Finset (Key Γ)) (x : Expr Γ A) : Prop :=
  x.task → x.key ∈ m

variable {m n : Finset (Key Γ)}

theorem Live.mono (h : m ⊆ n) {x : Expr Γ A} (hx : Live m x) :
    Live n x := fun ha => h (hx ha)

theorem live_of_mem {x : Expr Γ A} (hx : x.key ∈ m) : Live m x := fun _ => hx

theorem live_bit (i : Γ.b.I) : Live m (bit i) := fun h => h.elim

/-- Direct inputs are live. -/
def Ready (m : Finset (Key Γ)) : Expr Γ A → Prop
  | mix _ _ x y => Live m x ∧ Live m y
  | broad _ x | mean x | mul _ x => Live m x
  | _ => True

/-- Readiness only needs strictly smaller tasks, so persists through peeling a max. -/
theorem Ready.max {x : Expr Γ A} (h : Ready n x)
    (keep : ∀ e ∈ n, sizeOf e.2 < sizeOf x → e ∈ m) :
    Ready m x := by
  cases x with
  | mix _ _ x y =>
    exact ⟨fun ht => keep x.key (h.1 ht) (by simp [key]; omega),
      fun ht => keep y.key (h.2 ht) (by simp [key])⟩
  | broad _ x | mean x | mul _ x =>
    exact fun ht => keep x.key (h ht) (by simp [key])
  | _ => trivial

private theorem closure {x : Expr Γ A} (h : ∀ e ∈ x.nodes, Live m e.2) :
    ∀ e ∈ x.nodes, Ready m e.2 := by
  classical
  induction x <;> rw [nodes] at h ⊢
  case bit | src => rintro _ he; cases Finset.mem_singleton.mp he; trivial
  all_goals rw [Finset.forall_mem_insert] at h ⊢
  case mix _ _ _ x y ih jh =>
    rw [Finset.forall_mem_union] at h ⊢
    exact ⟨⟨h.2.1 _ x.key_mem, h.2.2 _ y.key_mem⟩, ih h.2.1, jh h.2.2⟩
  all_goals
    rename_i x ih
    exact ⟨h.2 _ x.key_mem, ih h.2⟩

theorem ready_tasks (p : Prog Γ F) :
    ∀ e ∈ tasks p, Ready (tasks p) e.2 := by
  intro e he
  obtain ⟨i, hi⟩ := (mem_tasks.mp he).1
  exact closure (fun _ h ht => mem_tasks.mpr ⟨⟨i, h⟩, ht⟩) e hi

variable {x : Expr Γ A}

/-! ### Assigning cells -/

/-- Total addressing map; used only at live keys. -/
structure Directory (Γ : Ctx) (C : Type) where
  addr : {A : Alf} → Expr Γ A → A.A → C

instance {C} : CoeFun (Directory Γ C) (fun _ => {A : Alf} → Expr Γ A → A.A → C) := ⟨Directory.addr⟩

variable {C : Type} {lookup : Directory Γ C} {loc : C → Place}

/-- Allocation invariant: for tasks through `m` (and inputs), rectangular;
task outputs don't alias anything else. -/
structure Stored (m : Finset (Key Γ)) (lookup : Directory Γ C) (loc : C → Place) : Prop where
  rect {A : Alf} {x : Expr Γ A} : Live m x → Rect (loc ∘ lookup x)
  fresh {A B : Alf} {x : Expr Γ A} {y : Expr Γ B} :
    Live m x → Live m y → x.task → x.key ≠ y.key → ∀ i j, lookup x i ≠ lookup y j

theorem Stored.inj (h : Stored m lookup loc) (hx : Live m x) :
    Function.Injective (lookup x) :=
  Function.Injective.of_comp (h.rect hx).injective

/-- The temporary board. -/
abbrev Rack (w n : ℕ) := {p : Place // p.Fits w n}

namespace Rack

variable {w k : ℕ}

instance : Fintype (Rack w k) := by
  classical
  let f (p : Rack w k) : Fin k × (Axis → Set.Ico (0 : ℤ) (2 ^ w)) :=
    (⟨p.val.lane, p.prop.1⟩, fun i => ⟨p.val.site i, p.prop.2 i⟩)
  refine Fintype.ofInjective f ?_
  rintro ⟨⟨l, s⟩, h⟩ ⟨⟨l', s'⟩, h'⟩ he
  have hl : l = l' := congrArg (fun z => z.1.val) he
  have hs : s = s' := congrArg (fun z i => (z.2 i).val) he
  subst l'; subst s'; rfl

abbrev home (hw : 0 < k) : Rack w k :=
  ⟨⟨0, fun _ => 0⟩, hw, fun _ => ⟨le_rfl, pow_pos (by decide) _⟩⟩

abbrev high (i : Rack w k) := k ≤ 2 * i.1.lane

theorem book (hs : A.size ≤ pages w) (l : Fin k) :
    ∃ f : A → Rack w k, Rect (Subtype.val ∘ f) ∧ ∀ i, (f i).val.lane = l := by
  have h : width A ≤ 3 * w := by
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    rw [← width_card]
    unfold Alf.size pages at hs
    exact_mod_cast hs
  obtain ⟨p, hr, hl, hc⟩ := exists_rect h l.val
  exact ⟨fun i => ⟨p i, (hl i).symm ▸ l.isLt, hc i⟩, hr, hl⟩

end Rack

structure Allocated {w k : ℕ} (m : Finset (Key Γ))
    (base : Γ.family.Slot → Place)
    (lookup : Directory Γ (Rack w k)) : Prop extends Stored m lookup Subtype.val where
  bit i j : (lookup (bit i) j).val = base ⟨.inl i, j⟩
  src i j : (lookup (src i) j).val = base ⟨.inr i, j⟩
  high {A : Alf} {x : Expr Γ A} : Live m x → x.task → ∀ i, Rack.high (lookup x i)

/-- Handling the two leaf constructors uniformly. -/
private def leaf {w k} (f : Γ.family.Slot → Rack w k) (d : Rack w k) :
    {A : Alf} → Expr Γ A → A.A → Rack w k
  | _, bit i => fun j => f ⟨.inl i, j⟩
  | _, src i => fun j => f ⟨.inr i, j⟩
  | _, _ => fun _ => d

/-- Assign a new lane per task; lay out a rectangle there. -/
theorem allocate {w k : ℕ} {base} (hl : Laid w k Γ.family base) (hk : 0 < k)
    (hc : 2 * m.card ≤ k) (hs : ∀ e ∈ m, e.1.size ≤ pages w) :
    ∃ lookup : Directory Γ (Rack w k), Allocated m base lookup := by
  classical
  let lane (e : m) : Fin k := ⟨(k + 1) / 2 + m.equivFin e, by have := (m.equivFin e).isLt; omega⟩
  choose atKey rect lane_eq using fun e : m => Rack.book (hs _ e.property) (lane e)
  let input (i : Γ.family.Slot) : Rack w k := ⟨base i, hl.fits i⟩
  let L : Directory Γ (Rack w k) := ⟨leaf input (Rack.home hk)⟩
  let get : Directory Γ (Rack w k) := ⟨fun x =>
    if h : x.task ∧ x.key ∈ m then atKey ⟨_, h.2⟩ else L x⟩
  have root {A} {x : Expr Γ A} (h : ¬ x.task) : get x = L x :=
    dite_eq_right (fun ht => h ht.1)
  have scratch {A} {x : Expr Γ A} (hv : Live m x) (h : x.task) :
      get x = atKey ⟨_, hv h⟩ :=
    dite_eq_left ⟨h, hv h⟩
  have high {A} {x : Expr Γ A} (hv : Live m x) (h : x.task) (i) : Rack.high (get x i) := by
    unfold Rack.high
    rw [scratch hv h, lane_eq]
    dsimp [lane]
    omega
  have low {A} {x : Expr Γ A} (h : ¬ x.task) (i) : ¬ Rack.high (get x i) := by
    rw [root h]
    cases x
    case bit b => exact (hl.half ⟨.inl b, i⟩).not_ge
    case src b => exact (hl.half ⟨.inr b, i⟩).not_ge
    all_goals exact (h trivial).elim
  exact ⟨get, {
    bit b i := by rw [root (x := bit b) (fun h => h)]; rfl
    src b i := by rw [root (x := src b) (fun h => h)]; rfl
    high := high
    rect := by
      intro A x hv
      by_cases h : x.task
      · rw [scratch hv h]
        exact rect _
      rw [root h]
      cases x
      case bit b => exact hl.rects (.inl b)
      case src b => exact hl.rects (.inr b)
      all_goals exact (h trivial).elim
    fresh := by
      intro A B x y hv hw hx hxy i j he
      have hy : y.task := by
        by_contra h
        apply low h j
        rw [← he]
        exact high hv hx i
      rw [scratch hv hx, scratch hw hy] at he
      have h := congrArg (fun z => z.val.lane) he
      rw [lane_eq, lane_eq] at h
      exact hxy <| congrArg Subtype.val <|
        m.equivFin.injective <| Fin.ext <| Nat.add_left_cancel h
  }⟩

end

/-!
## DSL interpreter: gauge update

During task evaluation there is one payload cell for each page of each
currently live expression. Maintain an offset between the cell's
actual payload and its value according to the `Vox` evaluation:
a gauge multiplier per cell. The gauge charges any passive transport
gains. Active gains are charged to expression nodes, updating the `Vox`
at one key at a time and absorbing also the gauge difference between
source and destination. Only the gauge really accumulates errors.
The expression language keeps all gains and sharing visible: there
is no need for any rounding or comparison to an ideal tape.

Here we define the gauge+Vox state and its updates. We prove
error, locality and test criteria for one update without reference
to payload evolution or solver details.
-/

open Expr

namespace Render

structure State (Γ : Ctx) (C : Type) where
  gauge : C → ℂ
  vox : Vox Γ

variable {Γ : Ctx} {C : Type} {E : ℝ} {i : ℕ} {m : Mode}

abbrev drift (E : ℝ) (i : ℕ) := (i : ℝ) * (2 * Book.ε E)
abbrev edge (E : ℝ) := tolerance E / 1000
abbrev tiny (E : ℝ) := edge E / 100000

/-- Margins at step `i`. -/
structure Margin (E : ℝ) (i : ℕ) : Prop where
  nonneg : 0 ≤ tolerance E
  unit : tolerance E ≤ 1
  step : Book.ε E ≤ tiny E
  budget : drift E i ≤ tiny E

open scoped PayErrors

private theorem Margin.small (h : Margin E i) : tiny E ≤ 1 / 100 := by pay [h.unit]

private theorem adjust {x y f d g : ℂ} (h : Margin E i)
    (hx : ‖x - 1‖ ≤ tiny E) (hy : ‖y - 1‖ ≤ tiny E)
    (hg : ‖g - 1‖ ≤ tiny E) (hd : ‖d‖ ≤ 1.5) (hf : ‖f - g * d‖ ≤ Book.ε E) :
    ‖f * x / y - d‖ ≤ edge E := by
  have hy' : y ≠ 0 := norm_pos_iff.mp (by pay [hy, h.unit])
  rw [div_sub' hy']
  calc
    _ = ‖((f - g * d) * x + d * ((g * x - 1) - (y - 1))) / y‖ := by congr 2; ring
    _ ≤ _ := by pay [hx, hy, hg, hd, hf.trans h.step, h.unit, h.nonneg]

/-- Interpreter invariants. Compare `Margin`: gauge errors through step `i`
are tiny compared to the target error, leaving room for charges on a
`Vox` edge (`adjust`). -/
structure Ok (E : ℝ) (i : ℕ) (x : State Γ C) : Prop where
  bit : FitsBox 1.5 x.vox.bit
  close : x.vox.Close (edge E)
  gauge c : ‖x.gauge c - 1‖ ≤ drift E i

theorem Ok.tiny {x : State Γ C} (hx : Ok E i x) (h : Margin E i) (c) :
    ‖x.gauge c - 1‖ ≤ tiny E := (hx.gauge c).trans h.budget

theorem Ok.nonzero {x : State Γ C} (hx : Ok E i x) (h : Margin E i) (c) :
    x.gauge c ≠ 0 := norm_pos_iff.mp (by pay [hx.tiny h c, h.small])

structure Checks (m : Mode) (x : ℂ → State Γ C) : Prop where
  gauge c : Test m (fun z => (x z).gauge c)
  vox : TestVox m (fun z => (x z).vox)

variable {vis : Bulletin Γ → Prop}

/-- For privacy, with the given visibility: propagate this relation on states. -/
structure Twin (vis : Bulletin Γ → Prop) (x y : State Γ C) : Prop where
  gauge : x.gauge = y.gauge
  vox : x.vox.Same vis y.vox

def start (C : Type) (b : Value Γ.b) : State Γ C where
  gauge _ := 1
  vox := {
    bit := b
    multi k _ := b k
    gmix _ _ _ _ _ _ := 1
    gbroad _ _ _ := 1
    gmean _ _ _ := 1
  }

theorem ok_start {b : Value Γ.b} (h : Margin E 0) (hb : FitsBox 1.5 b) :
    Ok E 0 (start C b) := by
  have : 0 ≤ edge E := by pay [h.nonneg]
  refine ⟨hb, ⟨⟨?_, ?_, ?_⟩, ?_⟩, by simp [start, drift]⟩ <;> simp [start, this]

theorem checks_start {b : ℂ → Value Γ.b} (hb : TestValue m b) :
    Checks m (fun z => start C (b z)) :=
  ⟨fun _ => .one, ⟨fun _ _ _ _ _ _ => .one, fun _ _ _ => .one, fun _ _ _ => .one⟩, hb,
   fun k _ => hb k⟩

theorem twin_start {b b' : Value Γ.b} (h : SameBits vis b b') :
    Twin vis (start C b) (start C b') :=
  ⟨rfl, rfl, h, fun i hi => funext (fun _ => h i hi)⟩

/-! ### Reading the final Voice -/

variable {F : Fam}

/-- Post gain includes wrapper, gauge at the final copy, and Keeper gain. -/
def read (p : Prog Γ F) (outlet : F.Slot → C) (x : State Γ C) (g : Value F) :
    Voice Γ F where
  vox := x.vox
  post k j := g k j * x.gauge (outlet ⟨k, j⟩) * x.vox.gbroad id (p k) j

variable (p : Prog Γ F) (outlet : F.Slot → C)

theorem reply_read (x : State Γ C) (g : Value F) (s) (k j) :
    (read p outlet x g).reply p s k j =
      g k j * (x.gauge (outlet ⟨k, j⟩) * (p k).wrap.eval x.vox s j) := by
  simp [eval, Voice.reply, read, mul_assoc]

theorem Checks.read {x : ℂ → State Γ C} {g : ℂ → Value F}
    (hx : Checks m x) (hg : TestValue m g) :
    Voice.Tested m (fun z => read p outlet (x z) (g z)) :=
  ⟨hx.vox, fun k j => ((hg k j).mul (hx.gauge _)).mul (hx.vox.gbroad id _ _)⟩

theorem Twin.read {x y : State Γ C} (hxy : Twin vis x y) (g : Value F) :
    Voice.Same vis (read p outlet x g) (read p outlet y g) :=
  ⟨hxy.vox, by simp only [Render.read, hxy.gauge, hxy.vox.air]⟩

theorem Ok.read {x : State Γ C} (hx : Ok E i x) (h : Margin E i)
    {g : Value F} (hg : ∀ k j, ‖g k j - 1‖ ≤ Book.ε E) :
    (read p outlet x g).Fresh E x.vox.bit where
  bit := rfl
  close := by
    have hε : edge E ≤ tolerance E := by pay [h.nonneg]
    exact ⟨⟨fun _ _ _ _ _ _ => (hx.close.gmix ..).trans hε,
      fun _ _ _ => (hx.close.gbroad ..).trans hε, fun _ _ _ => (hx.close.gmean ..).trans hε⟩,
      fun _ _ _ => (hx.close.multi ..).trans hε⟩
  post k j := by
    simp only [Render.read]
    pay [(hg k j).trans h.step, hx.tiny h (outlet ⟨k, j⟩),
      hx.close.gbroad id (p k) j, h.nonneg, h.unit]

/-! ### One instruction -/

/-- Shelf operation + Vox index + gauge routes.
When copying to a destination cell, route the gauge with the data;
otherwise (`route` at that cell is `none`) keep it there. Only for a
product will we assign a badge (`some`) and so use light. -/
structure Note (Γ : Ctx) (C : Type) where
  addr : Directory Γ C
  step : Step C
  badge : Bulletin Γ
  target : Option (Key Γ)
  route : C → Option C

namespace Note

variable (r : Note Γ C) {x y : State Γ C} {G : Gears C}

def Proper : Prop := ∀ k, Function.Injective (r.addr (bit k))

def light (x : State Γ C) : C → ℂ :=
  match r.badge with
  | none => 0
  | some k => Function.extend (r.addr (bit k))
      (fun j => x.gauge (r.addr (bit k) j) * x.vox.bit k j) 0

theorem light_on (hr : r.Proper) {k} (hk : r.badge = some k) (j) :
    r.light x (r.addr (bit k) j) = x.gauge (r.addr (bit k) j) * x.vox.bit k j := by
  rw [light, hk]
  exact (hr k).extend_apply ..

theorem light_eq (hxy : Twin vis x y) (hk : vis r.badge) : r.light x = r.light y := by
  unfold light
  split
  · rfl
  · rename_i k he
    rw [he] at hk
    simp only [hxy.gauge, hxy.vox.bit k hk]

private theorem light_cases (c) :
    (∀ x, r.light x c = 0) ∨
    ∃ k j d, ∀ x, r.light x c = x.gauge d * x.vox.bit k j := by
  cases h : r.badge
  · left; simp [light, h]
  rename_i k
  simp only [light, h, Function.extend]
  by_cases hr : ∃ j, r.addr (bit k) j = c
  · right
    exact ⟨k, _, _, fun x => dite_eq_left hr⟩
  · exact Or.inl fun x => dite_eq_right hr

theorem checks_light {x : ℂ → State Γ C} (hx : Checks m x) (c) :
    Test m fun z => r.light (x z) c := by
  rcases r.light_cases c with h | ⟨k, j, d, h⟩
  · simp only [h]; exact .zero
  · simp only [h]; exact (hx.gauge d).mul (hx.vox.bit ..)

theorem light_le (hx : Ok E i x) (h : Margin E i) (c) :
    ‖r.light x c‖ ≤ 2 := by
  rcases r.light_cases c with hh | ⟨k, j, d, hh⟩
  · rw [hh]; norm_num
  rw [hh, norm_mul]
  refine (mul_le_mul (norm_close ((hx.tiny h d).trans h.small) norm_one.le)
    (hx.bit k j) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def offset (x : State Γ C) (G : Gears C) (c : C) :=
  match r.route c with
  | none => G.idle c * x.gauge c
  | some d => G.arm false c * x.gauge d

/-- Adjust active gain by the source:destination gauge ratio. -/
def charge (x : State Γ C) (G : Gears C) (dest src : C) (f : ℂ) :=
  f * x.gauge src / r.offset x G dest

open Classical in
/-- Gauge update and Vox patch. Entry-centric view:
for each Vox slot, doesn't matter what program we're running; just
check if this instruction targets that node (and for multiplication,
also check the badge to enforce privacy). Actual single-node computations
can then look up data at exactly the right types. -/
def update (x : State Γ C) (G : Gears C) : State Γ C where
  gauge := r.offset x G
  vox := {
    bit := x.vox.bit
    gmix a b u v s j :=
      if r.target = some (mix a b u v).key then
        let d := r.addr (mix a b u v) j
        r.charge x G d (r.addr (cond s v u) j) (G.arm s d)
      else x.vox.gmix a b u v s j
    gbroad {_A B} f u j :=
      if r.target = some (broad (B := B) f u).key then
        let d := r.addr (broad (B := B) f u) j
        r.charge x G d (r.addr u (f j)) (G.arm false d)
      else x.vox.gbroad f u j
    gmean u i j :=
      if r.target = some u.mean.key then
        let c := r.addr u (i, j)
        r.charge x G (r.addr u.mean i) c (G.arm false c)
      else x.vox.gmean u i j
    multi k u j :=
      if r.target = some (mul k u).key ∧ r.badge = some k then
        r.charge x G (r.addr (mul k u) j) (r.addr u j)
          (G.factor (r.light x) (r.addr (bit k) j))
      else x.vox.multi k u j
  }

theorem gauge_idle {c} (hc : r.route c = none) :
    (r.update x G).gauge c = G.idle c * x.gauge c := by
  simp only [update, offset, hc]

theorem gauge_routed {c d} (hc : r.route c = some d) :
    (r.update x G).gauge c = G.arm false c * x.gauge d := by
  simp only [update, offset, hc]

theorem twin_update (hxy : Twin vis x y) (G) : Twin vis (r.update x G) (r.update y G) := by
  have he : r.offset x G = r.offset y G := by
    funext c
    simp only [offset, hxy.gauge]
  have hc : r.charge x G = r.charge y G := by
    funext d c f
    rw [charge, charge, he, hxy.gauge]
  refine ⟨he, ?_, hxy.vox.bit, ?_⟩
  · simp only [update, hc, hxy.vox.air]
  · intro k hk
    funext u j
    simp only [update, hc, hxy.vox.multi k hk]
    split
    · rename_i h
      rw [r.light_eq hxy (h.2.symm ▸ hk)]
    · rfl

private theorem test_ite {p : Prop} [Decidable p] {f g : ℂ → ℂ}
    (hf : Test m f) (hg : Test m g) :
    Test m fun z => if p then f z else g z := by
  by_cases h : p
  · simpa only [ite_eq_left h]
  · simpa only [ite_eq_right h]

theorem checks_update {x : ℂ → State Γ C} {G : ℂ → Gears C}
    (hx : Checks m x) (hg : Tested m G (fun z => r.light (x z)))
    (hne : ∀ z ∈ disk, ∀ c, (r.update (x z) (G z)).gauge c ≠ 0) :
    Checks m (fun z => r.update (x z) (G z)) := by
  classical
  have hoff (c) : Test m fun z => r.offset (x z) (G z) c := by
    cases h : r.route c <;> simp only [offset, h]
    · exact (hg.idle _).mul (hx.gauge c)
    · exact (hg.arm ..).mul (hx.gauge _)
  have charge {d c} {f : ℂ → ℂ} (hf : Test m f) :
      Test m fun z => r.charge (x z) (G z) d c (f z) :=
    (hf.mul (hx.gauge c)).div (hoff d) (fun z hz => hne z hz d)
  exact ⟨hoff, ⟨fun _ _ _ _ _ _ => test_ite (charge (hg.arm ..)) (hx.vox.gmix ..),
      fun _ _ _ => test_ite (charge (hg.arm ..)) (hx.vox.gbroad ..),
      fun _ _ _ => test_ite (charge (hg.arm ..)) (hx.vox.gmean ..)⟩,
    hx.vox.bit, fun _ _ _ => test_ite (charge (hg.factor ..)) (hx.vox.multi ..)⟩

theorem ok_update (hr : r.Proper) (hx : Ok E i x) (hg : G.Good (Book.ε E))
    (h : Margin E i) (h' : Margin E (i + 1)) :
    Ok E (i + 1) (r.update x G) := by
  have budget (d) : ‖r.offset x G d - 1‖ ≤ drift E (i + 1) := by
    have times {y : ℂ} (hy : ‖y - 1‖ ≤ Book.ε E) (c) :
        ‖y * x.gauge c - 1‖ ≤ drift E (i + 1) := by
      rw [mul_comm]
      refine (near_mul (hx.gauge _) hy ((h.budget.trans h.small).trans (by norm_num))).trans ?_
      unfold drift
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    unfold offset
    split
    · exact times (hg.idle _) _
    · exact times (hg.arm ..) _
  have near d := (budget d).trans h'.budget
  have arm d c s u : ‖r.charge x G d c (G.arm s u) - 1‖ ≤ edge E :=
    adjust (g := 1) h (hx.tiny h c) (near d)
      (by rw [sub_self, norm_zero]; pay [h.nonneg])
      (by norm_num) (by simpa using hg.arm s u)
  refine ⟨hx.bit, ⟨⟨?_, ?_, ?_⟩, ?_⟩, budget⟩
  · intros; simp only [update]; split
    · exact arm ..
    · exact hx.close.gmix ..
  · intros; simp only [update]; split
    · exact arm ..
    · exact hx.close.gbroad ..
  · intros; simp only [update]; split
    · exact arm ..
    · exact hx.close.gmean ..
  · intro k u j
    simp only [update]
    split
    · rename_i hp
      apply adjust h (hx.tiny h _) (near _) (hx.tiny h (r.addr (bit k) j)) (hx.bit k j)
      rw [← r.light_on hr hp.2]
      exact hg.factor _ (r.light_le hx h) _
    · exact hx.close.multi ..

/-- All existing evaluation certificates remain valid if the
only node patched was fresh. -/
theorem immune (x : State Γ C) (G : Gears C) (s : Value Γ.s) {m : Finset (Key Γ)}
    (ready : ∀ e ∈ m, Ready m e.2) (fresh : ∀ e ∈ m, r.target ≠ some e)
    {A : Alf} (u : Expr Γ A) (h : Live m u) :
    ∀ j, u.eval (r.update x G).vox s j = u.eval x.vox s j := by
  induction u with
  | bit | src => intro; rfl
  | mix a b u v ih jh =>
    have d := ready _ (h trivial)
    intro j
    rw [eval, eval, ih d.1, jh d.2]
    simp only [update, ite_eq_right (fresh _ (h trivial))]
  | broad _ _ ih | mean _ ih =>
    intro j
    simp only [eval, ih (ready _ (h trivial))]
    simp only [update, ite_eq_right (fresh _ (h trivial))]
  | mul _ _ ih =>
    intro j
    rw [eval, eval, ih (ready _ (h trivial))]
    simp only [update, ite_eq_right (mt And.left (fresh _ (h trivial)))]

theorem vox_copy (x : State Γ C) (G : Gears C) (h : r.target = none) :
    (r.update x G).vox = x.vox := by
  simp [update, h]

/-! ### One-node evaluation certificate

For each of the computational operations, prove if inputs
are in gauge semantics at the *updated* Vox then the new payload
is in gauge semantics too (with the gauge updated as well).
-/

variable {A B : Alf}
variable {p : C → ℂ} {s : Value Γ.s}

def In (x : State Γ C) (G : Gears C) (s : Value Γ.s) (p : C → ℂ) (u : Expr Γ A) :=
  ∀ j, p (r.addr u j) = x.gauge (r.addr u j) * u.eval (r.update x G).vox s j

def Out (x : State Γ C) (G : Gears C) (s : Value Γ.s) (p : C → ℂ) (u : Expr Γ A) :=
  ∀ j, r.step.eval G (r.light x) p (r.addr u j) =
    (r.update x G).gauge (r.addr u j) * u.eval (r.update x G).vox s j

structure Hit (u : Expr Γ A) : Prop where
  target : r.target = some u.key
  inj : Function.Injective (r.addr u)

variable (hne : ∀ c, (r.update x G).gauge c ≠ 0)
include hne

private theorem transfer {d c f w y}
    (h : w = r.charge x G d c f) :
    f * (x.gauge c * y) = (r.update x G).gauge d * (w * y) := by
  change _ = r.offset x G d * _
  change ∀ c, r.offset x G c ≠ 0 at hne
  rw [h, charge, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (hne d)]

private theorem transfer_mix {d c a f w y}
    (h : w = r.charge x G d c f) :
    a * f * (x.gauge c * y) = (r.update x G).gauge d * (a * w * y) := by
  rw [mul_assoc a f, r.transfer hne h, mul_assoc a w, mul_left_comm]

theorem out_mix {a b} {u v : Expr Γ A}
    (h : r.Hit (mix a b u v))
    (hr : r.step = .mix a b (r.addr u) (r.addr v) (r.addr (mix a b u v)))
    (hu : r.In x G s p u) (hv : r.In x G s p v) : r.Out x G s p (mix a b u v) := by
  intro j
  rw [hr, Step.eval, Gears.write_at h.inj, eval, mul_add, hu, hv]
  exact congrArg₂ _ (r.transfer_mix hne (ite_eq_left h.target))
    (r.transfer_mix hne (ite_eq_left h.target))

theorem out_broad {f : B → A} {u : Expr Γ A}
    (h : r.Hit (broad f u))
    (hr : r.step = .broad f (r.addr u) (r.addr (broad f u)))
    (hu : r.In x G s p u) : r.Out x G s p (broad f u) := by
  intro j
  rw [hr, Step.eval, Gears.write_at h.inj, eval, hu]
  exact r.transfer hne (ite_eq_left h.target)

theorem out_mul {k} {u : Expr Γ (Γ.b.P k)}
    (h : r.Hit (mul k u))
    (hr : r.step = .mul (r.addr (bit k)) (r.addr u) (r.addr (mul k u)))
    (hk : r.badge = some k)
    (hu : r.In x G s p u) : r.Out x G s p (mul k u) := by
  intro j
  rw [hr, Step.eval, Gears.write_at h.inj, eval, hu]
  exact r.transfer hne (ite_eq_left ⟨h.target, hk⟩)

omit hne in
set_option backward.isDefEq.respectTransparency false in
private theorem average_fst (f : A × B → ℂ) (i : A) :
    average Prod.fst f i = (∑ j : B, f (i, j)) / B.size := by
  let e : B ↪ (A × B) := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
  have h : fiber Prod.fst i = Finset.univ.map e := by
    ext ⟨i', j⟩
    simp [e, eq_comm]
  rw [average, h, Finset.sum_map, Finset.card_map]
  simp [e, Alf.size]

theorem out_mean {u : Expr Γ (A.prod B)}
    (h : r.Hit u.mean)
    (hr : r.step = .mean Prod.fst (r.addr u) (r.addr u.mean))
    (hu : r.In x G s p u) : r.Out x G s p u.mean := by
  intro i
  rw [hr, Step.eval, Gears.write_at h.inj, average_fst, eval, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [hu]
  exact r.transfer hne (ite_eq_left h.target)

end Note
end Render

end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes
