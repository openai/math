module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Ruler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PassWired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Building and dealing the time ruler

Each echo has a fixed finite schedule of gate and link events. For the
passage recipe we want to prescribe short-step cuts consistently across
all possible wires; in particular **all** intermediate link events should
be at cuts. We take steps on a fine periodic ruler.

By simultaneous approximation we can snap all generic events to a grid
with small relative errors. At link events only, we move that tick to
the exact time, which is shared across all tickets. Thus when running the
mark recipe on a feasible trial (Vn), even these moved ticks are computable,
by reading the link marks on that trial itself. The assignment of tick
indices is just fixed discrete advice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

noncomputable section

open Ultra Cal Param Code Stab
open Hb (Socket)

public section

class RulerPacked [Device] [Built] [Ruler] : Prop where
  large : Ev (2 ≤ Ruler.stride)
  packed : Ev (∀ x, 0 < Ruler.index x 0 ∧ Ruler.index x 0 < Ruler.stride)
  tick : Ev (∀ j, 0 ≤ j → j < (Ruler.stride : ℤ) →
    Ruler.tick j = j * (cal.P / Ruler.stride) ∨
    ∃ e ∈ circuit.links, j = Ruler.index (.link e .stable) 0)

end

namespace CutBuild

open Filter

lemma snap (P : ℝ) (M : Finset ℝ) :
    ∃ᶠ n : ℕ in atTop, ∃ k : ℝ → ℤ, ∀ x ∈ M, |n * (x / P) - k x| < (1:ℝ) / 100 := by
  let f (n : ℕ) (x : M) : unitInterval :=
    ⟨Int.fract (n * (x.val / P)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨_,g,hg,h⟩ := CompactSpace.tendsto_subseq f
  obtain ⟨a, ha⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (1/100) (by norm_num)
  apply frequently_atTop.2
  intro N
  let b := a + g a + N
  have hb : g a + N ≤ g b := le_trans (by dsimp [b]; omega) (hg.id_le b)
  refine ⟨g b - g a, by omega, fun x => ⌊g b * (x/P)⌋ - ⌊g a * (x/P)⌋, fun x hx => ?_⟩
  have h' := (dist_le_pi_dist _ _ (⟨x,hx⟩ : M)).trans_lt (ha b (by dsimp [b]; omega) a le_rfl)
  change |Int.fract (g b * (x/P)) - Int.fract (g a * (x/P))| < _ at h'
  rwa [Nat.cast_sub (by omega), Int.cast_sub, sub_mul, sub_sub_sub_comm]

/-- Table of snap indices. -/
structure Snap where
  n : ℕ
  bin : ℝ → ℤ
  deriving Inhabited

def Snap.size (s : Snap) (P : ℝ) : ℝ := P / s.n

structure Valid (s : Snap) (P d : ℝ) (M : Finset ℝ) : Prop where
  large : 2 ≤ s.n
  pos : 0 < s.size P
  small : s.size P < d / 4
  packed (x : ℝ) : 0 < s.bin x ∧ s.bin x < s.n
  err {x : ℝ} : x ∈ M → |x - s.bin x * s.size P| ≤ s.size P / 100
  inj : Set.InjOn s.bin M

lemma valid {P d : ℝ} {M : Finset ℝ} (p : 0 < P) (h : 0 < d)
    (inside : ∀ x ∈ M, x ∈ Set.Ioo 0 P) :
    ∃ s, Valid s P d M := by
  classical
  have tiny {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, P / n < r :=
    (tendsto_const_div_atTop_nhds_zero_nat P).eventually (gt_mem_nhds hr)
  have ends : ∀ᶠ n : ℕ in atTop, ∀ x ∈ M, P / n < x ∧ P / n < P - x :=
    (eventually_all_finset _).mpr fun x hx =>
      (tiny (inside x hx).1).and (tiny (sub_pos.mpr (inside x hx).2))
  have gaps : ∀ᶠ n : ℕ in atTop, ∀ x ∈ M, ∀ y ∈ M, x ≠ y → P / n < |x-y| :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      eventually_imp_distrib_left.mpr fun h => tiny (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨n,⟨k,hk⟩,hn,hsm,en,gap⟩ := ((snap P M).and_eventually <|
    (eventually_ge_atTop 2).and <| (tiny (by positivity : 0 < d/4)).and <| ends.and gaps).exists
  let b := fun x => if x ∈ M then k x else 1
  let r := P / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  have hr : 0 < r := div_pos p hn'
  have nr : n * r = P := mul_div_cancel₀ _ hn'.ne'
  have err (x : ℝ) (hx : x ∈ M) : |x - b x * r| ≤ r / 100 := by
    have h' := mul_le_mul_of_nonneg_right (hk x hx).le hr.le
    rwa [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, sub_mul, mul_right_comm,
      nr, mul_div_cancel₀ _ p.ne', div_mul_eq_mul_div, one_mul,
      ← show b x = k x from ite_eq_left hx] at h'
  refine ⟨⟨n, b⟩, hn, hr, hsm, ?_, err _, ?_⟩
  · intro x
    change 0 < b x ∧ b x < n
    by_cases hx : x ∈ M
    · obtain ⟨hx1,hx2⟩ : r < x ∧ r < P - x := en x hx
      obtain ⟨he1,he2⟩ := abs_le.mp (err x hx)
      have g1 : 0 < (b x : ℝ) := pos_of_mul_pos_left (by linarith only [he2, hx1, hr]) hr.le
      have g2 : (b x : ℝ) < n :=
        (mul_lt_mul_iff_left₀ hr).mp (by linarith only [nr, hr, hx2, he1])
      exact_mod_cast And.intro g1 g2
    · rw [show b x = 1 from ite_eq_right hx]
      omega
  · intro x hx y hy he
    change b x = b y at he
    by_contra ne
    have ex := err x hx
    rw [he] at ex
    have : |x-y| ≤ r/100 + r/100 := by
      rw [← sub_sub_sub_cancel_right x y ((b y : ℝ) * r)]
      exact (abs_sub _ _).trans (add_le_add ex (err y hy))
    have hw : r < |x-y| := gap x hx y hy ne
    linarith only [hw, this, hr]

namespace Snap

variable (s : Snap) (P : ℝ) (L : Finset ℝ)

def adjust (j : ℤ) : ℝ :=
  open Classical in
  if h : ∃ x ∈ L, s.bin x = j then h.choose - j * s.size P else 0

def tick (j : ℤ) : ℝ := j * s.size P + s.adjust P L (j % s.n)

end Snap

namespace Valid

variable {P d : ℝ} {M L : Finset ℝ} {s : Snap} (h : Valid s P d M)
include h

lemma echo (L : Finset ℝ) (j k : ℤ) :
    s.tick P L (j + k * s.n) = s.tick P L j + k * P := by
  have hn : (s.n : ℝ) ≠ 0 := by have := h.large; positivity
  rw [Snap.tick, Int.add_mul_emod_self_right, Snap.tick,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, add_right_comm, mul_assoc,
    Snap.size, mul_div_cancel₀ _ hn]

lemma order (x y : ℝ) {i j : ℤ} (g : i < j) :
    s.bin x + i * s.n + 2 ≤ s.bin y + j * s.n := by
  have := (h.packed x).2
  have := (h.packed y).1
  have : i * s.n + s.n ≤ j * s.n := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  omega

variable (l : L ⊆ M)
include l

lemma exact_tick {x : ℝ} (hx : x ∈ L) : s.tick P L (s.bin x) = x := by
  have a : ∃ y ∈ L, s.bin y = s.bin x := ⟨x,hx,rfl⟩
  have e := h.inj (l a.choose_spec.1) (l hx) a.choose_spec.2
  rw [Snap.tick, Int.emod_eq_of_lt (h.packed _).1.le (h.packed _).2, Snap.adjust,
    dite_eq_left a, e, add_sub_cancel]

lemma near (j : ℤ) : |s.tick P L j - j * s.size P| ≤ s.size P / 100 := by
  rw [Snap.tick, add_sub_cancel_left, Snap.adjust]
  split
  · rename_i a
    convert h.err (l a.choose_spec.1) using 1
    -- avoid dependent rw
    exact congrArg (fun k : ℤ => |a.choose - k * s.size P|) a.choose_spec.2.symm
  · rw [abs_zero]; have := h.pos; positivity

lemma close {x : ℝ} (hx : x ∈ M) :
    |x - s.tick P L (s.bin x)| ≤ s.size P / 50 := by
  rw [← sub_sub_sub_cancel_right x _ ((s.bin x:ℝ)*s.size P)]
  refine (abs_sub _ _).trans ((add_le_add (h.err hx) (h.near l (s.bin x))).trans ?_)
  exact le_of_eq (by ring)

lemma gap {i j : ℤ} (g : i ≤ j) :
    s.tick P L j - s.tick P L i ∈
      Set.Icc (0.9 * s.size P * (j-(i:ℝ))) (1.1 * s.size P * (j-(i:ℝ))) := by
  rcases g.eq_or_lt with rfl|g
  · simp
  have u : 1 ≤ j - (i:ℝ) := by exact_mod_cast show 1 ≤ j-i by omega
  obtain ⟨a,b⟩ := abs_le.mp (h.near l i)
  obtain ⟨c,d⟩ := abs_le.mp (h.near l j)
  have e := mul_le_mul_of_nonneg_left u h.pos.le
  constructor
  · linarith only [b,c,e,h.pos]
  · linarith only [a,d,e,h.pos]

end Valid

variable [Device] [Ch.Gait] [Built] [Bench] [Stock] [Colors]

def linkEvent : Hy (Link → ℝ) :=
  fun e => (Colors.face generic (.link e .stable) 0).center 0

def mkEvent (gate : Gate → ℝ) (link : Link → ℝ) : Socket → ℝ
  | .arm a => gate a.gate
  | .link e _ => link e

def event : Hy (Socket → ℝ) :=
  mkEvent (fun g => Colors.mark generic g 0 0) linkEvent

def all : Hy (Finset ℝ) := circuit.sockets.image event
def links : Hy (Finset ℝ) := circuit.links.image linkEvent

omit [Device] [Ch.Gait] in
lemma link_sub [UIdx] : links ⊆ all := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨.link e .stable, circuit.link_mem_sockets.mpr he, rfl⟩

def snapper : Hy Snap :=
  Classical.epsilon fun s => Valid s cal.P Ch.step all

@[instance_reducible] public def ruler : Ruler where
  tick := snapper.tick cal.P links
  index := fun x i => snapper.bin (event x) + i * snapper.n
  size := snapper.size cal.P
  stride := snapper.n

attribute [local instance] ruler

variable [Cal.Program] [ColorsOK]

omit [Ch.Gait] in
lemma generic_eq :
    Ev (∀ x ∈ circuit.sockets, (Colors.face generic x 0).center 0 = event x) := by
  filter_upwards [ColorsOK.good_generic.timing.center_arm,
    ColorsOK.good_generic.timing.center_link] with _ ha hl x hx
  cases x with
  | arm a =>
    rw [ha a (circuit.arm_mem_sockets.mp hx)]
    rfl
  | link e b =>
    cases b
    · rfl
    · rw [hl e (circuit.link_mem_sockets.mp hx)]
      rfl

variable [Ch.Tempo]

lemma v : Ev (Valid snapper cal.P Ch.step all) := by
  filter_upwards [generic_eq, ColorsOK.good_generic.timing.time_face,
    Ch.Tempo.step_pos] with _ eq h hp
  refine Classical.epsilon_spec (valid cal.P_pos hp (fun x hx => ?_))
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  rw [← eq z hz, ← zero_add cal.P, ← cal.time_zero, ← cal.time_add_one]
  exact h z hz 0

lemma law : Ev Ruler.Law := by
  filter_upwards [v] with _ hv
  refine ⟨hv.pos, hv.small, fun g => hv.gap link_sub g, fun i k => hv.echo _ i k,
    ?_, ?_, fun _ _ _ => rfl, fun _ _ {_ _} g => hv.order _ _ g⟩
  · intro x k
    simp only [Ruler.index, zero_mul, add_zero, Ruler.stride]
  · intro a b e
    simp only [Ruler.index, event, mkEvent, e]

public theorem packed : RulerPacked where
  large := v.mono Valid.large
  packed := by
    filter_upwards [v] with _ h x
    simpa only [Ruler.index, ruler, zero_mul, add_zero, Ruler.stride] using h.packed (event x)
  tick := by
    apply Ev.of_forall
    intro _ j hj hj'
    dsimp only [Ruler.tick, Ruler.index, Ruler.stride, ruler] at *
    rw [Snap.tick, Int.emod_eq_of_lt hj hj', Snap.adjust]
    split
    · right
      rename_i g
      obtain ⟨x,hx,e⟩ := g
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨z,hz, by rw [zero_mul, add_zero]; exact e.symm⟩
    · left; rw [add_zero]; rfl

variable [DeviceOK] [BuiltOK] [StockOK]

public theorem ok : RulerOK := by
  have l : Std YY linkEvent := by
    unfold linkEvent
    ustd [ColorsOK.std_face, StockOK.std_generic]
  have e : Std YY event := by
    unfold event
    ustd [ColorsOK.std_mark, StockOK.std_generic, l]
  have b : Std YY circuit := BuiltOK.std_layout.map _
  have s : Std YY snapper := by
    unfold snapper all
    ustd [std_cal_P, Ch.Tempo.step_std, b, e]
  refine ⟨?_, ?_, ?_, s.map Snap.n, law⟩
  · change Std YY (snapper.tick cal.P links)
    unfold links
    ustd [s, std_cal_P, b, l]
  · change Std YY (fun x (i : ℤ) => snapper.bin (event x) + i * snapper.n)
    ustd [s, e]
  · change Std YY (snapper.size cal.P)
    ustd [s, std_cal_P]

omit [DeviceOK] [BuiltOK] [StockOK] in
lemma dist : Ev (∀ x ∈ circuit.sockets, ∀ i,
    |(Colors.face generic x 0).center 0 + cal.time i -
      Ruler.tick (Ruler.index x i)| ≤ Ruler.size / 50) := by
  filter_upwards [v, generic_eq] with _ h e x hx i
  rw [e x hx]
  change |event x + i * cal.P -
    snapper.tick cal.P links (snapper.bin (event x) + i * snapper.n)| ≤ _
  rw [h.echo, add_sub_add_right_eq_sub]
  exact h.close link_sub (Finset.mem_image.mpr ⟨_,hx,rfl⟩)

public theorem colors : RulerColors where
  located {q} h := by
    rw [ev_forall]
    intro x
    rw [ev_imp]
    intro hx
    rw [ev_forall]
    intro i
    have m := (ColorsOK.good h).timing
    have near := (m.face_moment hx i).near
    have u := Budget.infinitesimal_level_iff.mp near (Ruler.size / 50)
      (ok.std_size.map (· / 50)) (law.mono (fun l => by have := l.pos; positivity))
    filter_upwards [u,hx,v,dist,m.time_link] with _ a hx h d e
    constructor
    · have w := d x hx i
      have p : 0 < Ruler.size := h.pos
      rw [abs_lt] at a
      rw [abs_le] at w ⊢
      constructor
      · linarith only [w.1, a.1, p]
      · linarith only [w.2, a.2, p]
    · intro z b eq
      rw [eq] at hx ⊢
      have hz := circuit.link_mem_sockets.mp hx
      rw [e z hz]
      change linkEvent z + i * cal.P =
        snapper.tick cal.P links (snapper.bin (linkEvent z) + i * snapper.n)
      rw [h.echo, h.exact_tick link_sub (Finset.mem_image.mpr ⟨_,hz,rfl⟩)]

end CutBuild

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Pass.CutBuild.ruler SmoothBranching.CPU.Pass.CutBuild.packed
  SmoothBranching.CPU.Pass.CutBuild.ok SmoothBranching.CPU.Pass.CutBuild.colors

/-! ## Prescribed cut indices on a focused passage -/

@[expose] public section
namespace Deck

open Ruler

/-- Fill in unused entries with zero. Used for interior cuts. -/
def feed (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 0 < k ∧ k ≤ n then f k else 0

lemma feed_in (n : ℕ) (f : ℕ → ℝ) (k : ℕ) (a : 0 < k) (b : k ≤ n) :
    feed n f k = f k := ite_eq_left ⟨a,b⟩

lemma feed_congr {n : ℕ} {f g : ℕ → ℝ} (h : ∀ k, 0 < k → k ≤ n → f k = g k) :
    feed n f = feed n g := by
  funext k
  unfold feed
  split
  · rename_i a; exact h k a.1 a.2
  · rfl

variable [Ruler] [Built]

section
variable [UIdx]

def jump (t : Trial) (p : Span) : ℤ := ⌊t.N p.island⌋

/-- Number of interior cuts. -/
def depth (t : Trial) (p : Span) : ℕ :=
  (index p.dst (jump t p) - index p.src 0 - 1).toNat

/-- Shifted tick sequence through the crossing and beyond. -/
def beat (p : Span) (i : ℤ) (k : ℕ) : ℝ :=
  tick (index p.src i + k)

variable [Device] [Ch.Gait] (h : Law)
include h

omit [Built] in
lemma echo_beat (p : Span) (i : ℤ) (k : ℕ) :
    beat p i k = beat p 0 k + cal.time i := by
  rw [beat, h.echo_index _ i, add_right_comm, h.echo_tick]
  rfl

lemma count (t : Trial) (p : Span) (pos : 0 < t.N p.island)
    (i j : ℤ) (sched : (i:ℝ) + t.N p.island = j) :
    index p.dst j - index p.src i = depth t p + (1:ℤ) := by
  have lt : i < j := by
    exact_mod_cast show (i:ℝ) < j by rw [←sched]; exact lt_add_of_pos_right _ pos
  have b := h.order p.src p.dst lt
  have e : jump t p = j - i := by
    rw [jump, ← sub_eq_of_eq_add' sched.symm, ← Int.cast_sub, Int.floor_intCast]
  have u : index p.dst (jump t p) - index p.src 0 = index p.dst j - index p.src i := by
    rw [e, h.echo_index _ (j-i), h.echo_index _ j, h.echo_index _ i, sub_mul]
    omega
  rw [depth, u]
  omega

lemma fitted (t : Trial) (p : Span) (pos : 0 < t.N p.island)
    (i j : ℤ) (sched : (i:ℝ) + t.N p.island = j) (g : Ch.Grid)
    (f : Fits g (index p.src i) (index p.dst j)) :
    g.hi = g.lo + depth t p + 1 ∧
    feed (depth t p) (fun k => g.time (g.lo+k)) = feed (depth t p) (beat p i) := by
  have a := f.count.trans (count h t p pos i j sched)
  refine ⟨by omega, feed_congr (fun k l r => ?_)⟩
  exact f.tick_eq (by omega) (by omega) (by omega)

end

variable [Device] [Cal.Program] [Ch.Gait] [RulerOK]

local notation "yc" => Budget.level YY

section
variable [Scale] {t : Hy Trial} {p : Hy Span} (h : InkSlot t p)
include h

omit [Ruler] [Ch.Gait] [RulerOK] in
lemma schedule (i : Hy ℤ) : Ev ((i:ℝ) + t.N p.island = ((i + jump t p : ℤ) : ℝ)) := by
  filter_upwards [h.2.integral] with _ ⟨n,e⟩
  rw [Int.cast_add, jump, e, Int.floor_natCast, Int.cast_natCast]

/-- Exact depth formula. Use the slip as a real number. -/
lemma depth_eq :
    Ev ((depth t p:ℝ) = index p.dst 0 + t.N p.island * stride - index p.src 0 - 1) := by
  filter_upwards [schedule h 0, h.2.1.pos _, RulerOK.law] with _ e a law
  have c := count law t p a _ _ e
  rw [law.echo_index _ (0+_)] at c
  rw [Int.cast_zero, zero_add] at e
  rw [e]
  exact_mod_cast ((eq_sub_of_add_eq c.symm))

end

omit [Cal.Program] in
lemma std_index [RulerPacked] (x : Hy Socket) : Std YY (index x 0) := by
  refine (RulerOK.std_stride.map (fun n => Set.Ioo (0:ℤ) n)).of_mem_finite
    (.of_forall (Set.finite_Ioo _ _)) ?_
  exact RulerPacked.packed.mono fun h => h _

section
open scoped Ultra.Grow
variable [Scale] {t : Hy Trial} {p : Hy Span} (h : InkSlot t p)
include h

lemma depth_short [DeviceOK] [RulerPacked] :
    ↑(depth t p) ≲[yc] L := by
  ugrow [depth_eq h, h.2.1.N p.island, h.2.1.ok.one_strict_L,
    ((std_index p.src).map ((↑) : ℤ → ℝ)).level_bound,
    ((std_index p.dst).map ((↑) : ℤ → ℝ)).level_bound,
    (RulerOK.std_stride.map ((↑) : ℕ → ℝ)).level_bound]

end

section
variable [Bench] [Stock] [Colors] [RulerColors]

/-- The deck leaves both endpoint times variable on small patches. -/
lemma spacing [Scale] {t : Hy Trial} {p : Hy Span} (h : InkSlot t p)
    {i j : Hy ℤ} (sched : Ev ((i:ℝ) + t.N p.island = j)) (a : Hy (ℕ → ℝ))
    {n : Hy ℕ} (d : Ev (n = depth t p))
    (left : a 0 - (Colors.face (factory t.req) p.src i).center 0 ≺[yc] 1)
    (right : a (n + 1) - (Colors.face (factory t.req) p.dst j).center 0 ≺[yc] 1)
    (middle : Ev (∀ k, 0 < k → k ≤ n → a k = beat p i k)) :
    Ev (∀ k l, k ≤ l → l ≤ n+1 →
      a l - a k ∈ Set.Icc (size / 2 * ↑(l-k : ℕ)) (2 * size * ↑(l-k : ℕ))) := by
  have tiny {r : Hy ℝ} (hr : r ≺[yc] 1) : Ev (|r| < size / 20) :=
    Budget.infinitesimal_level_iff.mp hr _ (RulerOK.std_size.map (· / 20))
      (RulerOK.law.mono fun law => by have := law.pos; positivity)
  filter_upwards [tiny left, tiny right, middle, RulerColors.located h.2.1.tiny,
    h.1, h.2.1.pos p.island, sched, RulerOK.law,d] with _ l r m loc ok pos sched law d k q e hk
  rw [d] at r m hk
  let g : Ch.Grid := { time := a, lo := 0, hi := depth t p + 1 }
  have f : Fits g (index p.src i) (index p.dst j) := by
    constructor
    · simpa [g] using (count law t p pos i j sched).symm
    · intro n
      simpa [g, beat] using m n
  have trans {x y z : ℝ} (u : |x-y| < size/20) (v : |y-z| ≤ size/20) :
      |x-z| ≤ size/10 :=
    (abs_sub_le x y z).trans ((add_le_add u.le v).trans (le_of_eq (by ring)))
  rw [Nat.cast_sub e]
  exact f.spacing law (trans l (loc _ ok.src i).near) (trans r (loc _ ok.dst j).near)
    (Nat.zero_le _) e hk

end

/-! ## Dealing times in execution -/

open Feas

variable [Session] [RulerPacked]
variable {prec : Precision} {W : Work}

omit [Cal.Program] in
lemma index_comp (x : Hy Socket) : Comp (plan prec) W (E := ℝ) (index x 0) :=
  Comp.int_std ((std_index x).mono YY_le_TicketLvl)

omit [Built] [Cal.Program] [RulerPacked] in
lemma stride_comp : Comp (plan prec) W (E := ℝ) stride :=
  Comp.nat_std (RulerOK.std_stride.mono YY_le_TicketLvl)

lemma depth_comp {t : Var Trial} (ht : Trial.Feasible prec W t) (p : Hy Span)
    (hp : ∀ [Point], Active W → InkSlot t p) : Comp (plan prec) W (E := ℝ) (depth t p) :=
  ((((index_comp p.dst).add ((ht.N p.island).mul stride_comp)).sub
    (index_comp p.src)).sub Comp.one).congr <|
      here_iff.mpr fun a => (depth_eq (hp a)).mono Eq.symm

variable [PeriodExec]

omit [Cal.Program] in
lemma step_comp : Comp (plan prec) W (cal.P / (stride:ℝ)) := by
  refine PeriodExec.period.div stride_comp (fun a => .of_le (.of_forall zero_le_one) ?_)
  filter_upwards [RulerPacked.large] with _ h
  exact_mod_cast show 1 ≤ stride by omega

variable [Bench] [Stock] [Colors] [RulerColors] [ColorsExec]
variable {t : Var Trial} (ht : Trial.Feasible prec W t)
include ht

lemma tick_small_comp (j : Hy ℕ) (hj : Ev (j < stride)) : Comp (plan prec) W (tick j) := by
  have hx : Ev (tick j = j * (cal.P / stride) ∨
      ∃ e ∈ circuit.links, (j:ℤ) = index (.link e .stable) 0) := by
    filter_upwards [RulerPacked.tick, hj] with _ h hj
    simpa only [Int.cast_natCast] using h j (by omega) (by omega)
  rcases ev_or.mp hx with a|a
  · have sj := RulerOK.std_stride.of_le (hj.mono le_of_lt)
    exact ((Comp.nat_std (sj.mono YY_le_TicketLvl)).mul step_comp).congr
      (.of_ev (a.mono Eq.symm))
  · obtain ⟨e,he⟩ := ev_exists.mp a
    let x : Hy Socket := .link e .stable
    have mem : Ev (x ∈ circuit.sockets) := he.mono fun he => circuit.link_mem_sockets.mpr he.1
    have cmp := (ColorsExec.socket_zero ht.req mem).center_zero
    refine (cmp.get (0,())).congr (here_iff.mpr fun u => ?_)
    filter_upwards [he, mem, RulerColors.located (ht.live u).tiny] with _ he mem l
    change (Colors.face (factory t.req) x 0).center 0 = tick j
    rw [he.2]
    exact (l x mem 0).link rfl

lemma tick_comp (k : Var ℕ) (hk : Comp (plan prec) W (E := ℝ) k) :
    Comp (plan prec) W (tick k) := by
  let j : Var ℕ := k % stride
  have r : Runs model W j := hk.safe.1.mod stride_comp.safe.1
  have b : Here W (j < stride) :=
    here_iff.mpr fun _ => RulerPacked.large.mono fun h => Nat.mod_lt _ (by omega)
  have s := RulerOK.std_stride.mono YY_le_TicketLvl
  have cj : Comp (plan prec) W (E := ℝ) j :=
    Comp.select_nat _ (fun n => (n:ℝ)) r s b fun _ hn =>
      Comp.nat_std (s.of_le (hn.mono le_of_lt))
  have ct : Comp (plan prec) W (tick j) :=
    Comp.select_nat _ (fun n => tick n) r s b (tick_small_comp ht)
  refine (ct.add ((hk.sub cj).mul step_comp)).congr (here_iff.mpr fun _ => ?_)
  filter_upwards [RulerOK.law, RulerPacked.large] with _ l h
  let q := k / stride
  have w : j + q * stride = k := by rw [mul_comm]; exact Nat.mod_add_div _ _
  have ns : (stride:ℝ) ≠ 0 := by positivity
  have w' : (k:ℝ) - j = q * (stride:ℝ) := sub_eq_of_eq_add' (by exact_mod_cast w.symm)
  rw [w', mul_assoc, mul_div_cancel₀ _ ns]
  have step := l.echo_tick j q
  rw [show (j : ℤ) + q * stride = k by exact_mod_cast w] at step
  simpa only [Calendar.time, Int.cast_natCast] using step.symm

/-- Compute interior ticks relative to the source echo. -/
lemma beat_comp (p : Hy Span) (i : Var ℤ) (k : Var ℕ) (hk : Comp (plan prec) W (E := ℝ) k) :
    Comp (plan prec) W (beat p i k - cal.time i) := by
  let r : Hy ℕ := (index p.src 0).toNat
  have cr : Comp (plan prec) W (E := ℝ) r :=
    Comp.nat_std (((std_index p.src).map Int.toNat).mono YY_le_TicketLvl)
  let a : Var ℕ := r + k
  have c : Comp (plan prec) W (E := ℝ) a := by
    dsimp only [a]
    simpa only [Nat.cast_add] using cr.add hk
  refine (tick_comp ht _ c).congr (here_iff.mpr fun _ => ?_)
  filter_upwards [RulerOK.law, RulerPacked.packed] with _ law h
  rw [echo_beat law, add_sub_cancel_right, beat]
  unfold a
  rw [Nat.cast_add]
  exact congrArg (fun a : ℤ => tick (a+k)) (Int.toNat_of_nonneg (h p.src).1.le)

end Deck

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
