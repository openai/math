module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.OnFiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Dust
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Limiting spine

For through itineraries (Ch, Cj, Vd).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.LocalTactic Ultra.LocalTools
open Ultra Param Code Set Filter Geometry Bichar
open Hb hiding Phase
open Stab (Venue Bench Stock Station generic)
open Generic

local notation "ly" => Budget.level YY

/-! ## The pinned geometry -/

structure Gem where
  cell : Cell
  offset : End → ℝ
  D : ℝ
  μ : ℝ
  deriving Inhabited

class Stone [Bench] where
  gem : Hy (Station → Node → Gem)

def day [Bench] [Stock] [Venue] : Hy Cal.Site := Venue.site generic

def sky [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] : Hy Scene :=
  ⟨circuit, day.program, day.i, day.shell.sheet, cal.P,
    fun n => (Stone.gem generic n).cell,
    fun n => (Stone.gem generic n).offset⟩

structure Firm (d : Scene) : Prop where
  dag : ∃ R ≥ 0.136, DAG d.c d.P R d.g d.H d.p.bridge
  about {n} : n ∈ d.c.nodes → (d.cell n).About d.P d.g (d.p.bridge n)

class Sky [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] : Prop where
  std : Std YY sky
  firm : Ev (Firm sky)

/-! ## Zoom samples

We zoom the geometry of a track around bounded intervals. A `View`
is a limiting sample (time and normalized phase), relative to a
time anchor given by a period index.
-/

@[ext] structure Sight where
  t : ℝ
  e : Phase
  deriving Inhabited

structure Sight.Ok (v : Sight) : Prop where
  unit : rad v.e.2 = 1
  rad : rad v.e.1 ≤ 0.13265

/-- A segment connection in the limit. -/
structure Sight.Join (d : Scene) (v w : Sight) : Prop where
  through : Through d.g (shell 0 0.13266) v.t v.e w.t
  dir : pRay d.g v.t v.e w.t = w.e

def speck [Cal.Device] (t : Hy ℝ) (i : Hy ℤ) (s : Hy ℝ) : Prop :=
  t - i * cal.P - s ≺[ly] 1

structure View [Cal.Device] (t : Hy ℝ) (f : Hy Track) (i : Hy ℤ) (v : Hy Sight) : Prop where
  std : Std YY v
  time : speck t i v.t
  dir : Close .fine (f.dir t) v.e

structure Floats [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] (l r : Hy ℝ) (f : Hy Track) : Prop where
  follows : Follows l r f
  join {t s : Hy ℝ} {i : Hy ℤ} {v w : Hy Sight} :
    Ev (t ∈ Icc l r) → Ev (s ∈ Icc l r) →
    View t f i v → View s f i w → Ev (Sight.Join sky v w)

open scoped Topology

namespace Close
variable {E : Type*} [NormedAddCommGroup E] {d : Dust} {x y : Hy E}

lemma fiber (h : Close d x y) (sy : Std YY y) :
    Ev (Tendsto @x (onFiber YY) (𝓝 y)) :=
  (fiber_nhds sy).mpr (by simpa only [dist_eq_norm] using h.tiny)

lemma of_fiber (sy : Std YY y) (h : Ev (Tendsto @x (onFiber YY) (𝓝 y))) :
    Close .fine x y := by
  show ‖x - y‖ ≺[ly] 1
  simpa only [dist_eq_norm] using (fiber_nhds sy).mp h

lemma eq (h : Close d x y) (sx : Std YY x) (sy : Std YY y) : Ev (x = y) := by
  have hx : Close d x x := .refl _
  filter_upwards [h.fiber sy, hx.fiber sx] with _ e f using tendsto_nhds_unique f e

lemma mem (h : Close d x y) (sy : Std YY y)
    {K : Hy (Set E)} (sk : Std YY K) (hc : Ev (IsClosed K)) (hx : Ev (x ∈ K)) :
    Ev (y ∈ K) := by
  filter_upwards [h.fiber sy, sk.fiber_eq, hx.fiber YY, hc] with _ he eq hx hc
  refine hc.mem_of_tendsto he ?_
  filter_upwards [eq, hx] with j eq hx
  exact eq ▸ hx

lemma mem_of_interior (h : Close d x y) (sy : Std YY y)
    {K : Hy (Set E)} (sk : Std YY K) (hy : Ev (y ∈ interior K)) :
    Ev (x ∈ K) := by
  apply (fiber_ev YY).mp
  filter_upwards [h.fiber sy, sk.fiber_eq, hy] with _ he eq hy
  filter_upwards [eq, he.eventually (mem_interior_iff_mem_nhds.mp hy)] with j eq hx
  exact eq.symm ▸ hx

lemma exists_close [ProperSpace E] (hx : Lim ‖x‖) :
    ∃ a : Hy E, Std YY a ∧ Close .fine x a := by
  obtain ⟨a, ha⟩ := NearStd.of_bounded hx
  refine ⟨a, ha.std, ?_⟩
  show ‖x - a‖ ≺[ly] 1
  simpa only [dist_eq_norm] using ha.close

end Close

lemma std_int {i : Hy ℤ} (hi : Lim (Int.cast i)) : Std YY i := by
  have hl : Lim ‖i‖ := by
    simpa only [Int.norm_eq_abs] using hi.abs
  obtain ⟨a, sa, h⟩ := Close.exists_close hl
  exact sa.congr ((h.mem_of_interior sa (sa.map ({·})) (.of_forall (by
    intro
    rw [(isOpen_discrete _).interior_eq]
    exact mem_singleton _))).mono fun e => (mem_singleton_iff.mp e).symm)

variable {i j : Hy ℤ} {s t l r : Hy ℝ} {f : Hy Track} {v w : Hy Sight}

section
variable [Cal.Device]

lemma speck.close {a : Hy ℝ} (h : speck t i a) :
    Close .fine (t - i * cal.P) a := .of_real h

lemma View.st (h : View t f i v) : Std YY v.t := h.std.map _
lemma View.se (h : View t f i v) : Std YY v.e := h.std.map _

lemma View.lim (h : View t f i v) : Lim (t - i * cal.P) := by
  simpa only [sub_add_cancel] using h.time.bound.add h.st.level_bound

lemma View.eq (h : View t f i v) (g : View t f i w) : Ev (v = w) :=
  filter_all _ => Sight.ext
    ¡((h.time.close.symm.trans g.time.close).eq h.st g.st)
    ¡((h.dir.symm.trans g.dir).eq h.se g.se)

lemma View.ok (h : View t f i v) (hf : Ev (f.Ok t)) : Ev v.Ok := by
  have unit := h.dir.snd.rad.mem (h.se.map fun e => rad e.2)
    (.const {1}) (.of_forall isClosed_singleton)
    (hf.mono fun he => rad_normed he.1)
  have rad := h.dir.fst.rad.mem (h.se.map fun e => rad e.1)
    (.const (Iic 0.13265)) (.of_forall isClosed_Iic) hf.right
  exact filter_all _ => ⟨¡unit, ¡rad⟩

lemma exists_view (hf : Ev (f.Ok t)) (hl : Lim (t - i * cal.P)) :
    ∃ v : Hy Sight, View t f i v := by
  have hdir : Ev (‖f.dir t‖ ≤ 1) := by
    filter_upwards [hf] with _ h
    rw [Prod.norm_def]
    exact max_le ((norm_le_rad _).trans (h.2.trans (by norm_num)))
      ((norm_le_rad _).trans (rad_normed h.1).le)
  have hd : Lim ‖f.dir t‖ := (ly).of_bound (.of_le (.of_forall (norm_nonneg _)) hdir)
  obtain ⟨e, se, he⟩ := Close.exists_close hd
  obtain ⟨u, su, hu⟩ := Close.exists_close (x := t - i * cal.P) hl.abs
  exact ⟨⟨u, e⟩, by ustd [su, se], hu.real, he⟩

variable [Cal.DeviceOK]

lemma view_any (hf : Ev (f.Ok t)) : ∃ (i : Hy ℤ) (v : Hy Sight), View t f i v :=
  ⟨_, exists_view hf (cycle_delay t)⟩

lemma stdP : Std YY cal.P := std_cal_P

lemma seam_shift (h : Lim (t - i * cal.P)) (g : Lim (t - j * cal.P)) :
    Std YY (j - i) := by
  have hl : Lim (↑(j-i) * cal.P) := by
    simpa only [sub_sub_sub_cancel_left, Int.cast_sub, sub_mul] using h.sub g
  apply std_int
  unfold Lim at hl ⊢
  ugrow [hl, (NearStd.refl stdP).order_one (.of_forall cal.P_pos.ne')]

lemma View.echo (h : View t f i v) (g : View t f j w) :
    Ev (v.t = w.t + ↑(j-i) * cal.P ∧ v.e = w.e) := by
  have s := seam_shift h.lim g.lim
  have hw : Close .fine (t - ↑i * cal.P) (w.t + ↑(j-i) * cal.P) := by
    apply Close.of_real
    exact g.time.close.real.congr (.of_forall (by intro; rw [Int.cast_sub]; ring))
  exact ((h.time.close.symm.trans hw).eq h.st (by ustd [s, g.st, stdP])).and
    ((h.dir.symm.trans g.dir).eq h.se g.se)

end

/-! ## Keys of a zoom sample

Either a bridge node, or `none` (“red”). For the forward key the
latter means not ending at any bridge, which if through into the
future means exactly lying on the lifted red horizon. The backward
key is defined similarly but we won't need to characterize “red”
any further in this case.
-/

abbrev Key := Option Node

def keys (c : Circuit) : Finset Key := insert none (c.nodes.image some)

/-- Order on keys, taking red least. -/
def Pre (c : Circuit) : Key → Key → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => c.Reaches a b

def Sight.key (d : Scene) (s : End) (v : Sight) : Key :=
  let p := fun n => n ∈ d.c.nodes ∧ EndsAt d.g s (d.p.bridge n) v.t v.e
  open Classical in if h : ∃ n, p n then some h.choose else none

def Sight.head (d : Scene) := Sight.key d .stable
def Sight.tail (d : Scene) := Sight.key d .unstable

def Sight.Forever (d : Scene) (v : Sight) : Prop :=
  ∀ u ≥ v.t, Through d.g (shell 0 0.13266) v.t v.e u

def Sight.Red (d : Scene) (v : Sight) : Prop :=
  d.H.defect v.t v.e = 0

def Sight.Center (d : Scene) (v : Sight) (n : Node) : Prop :=
  v.e = pRay d.g 0 (d.p.bridge n) v.t

section
variable {c : Circuit} {x y z : Key}

lemma keys_some {n : Node} : some n ∈ keys c ↔ n ∈ c.nodes := by simp [keys]

lemma Pre.trans (h : Pre c x y) (g : Pre c y z) : Pre c x z := by
  cases x; · trivial
  cases y; · contradiction
  cases z; · contradiction
  exact Circuit.Reaches.trans h g

lemma Pre.antisymm (h : Pre c x y) (g : Pre c y x) : x = y := by
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · exact congrArg some (Circuit.Reaches.antisymm h g)

lemma Pre.self (hx : x ∈ keys c) : Pre c x x := by
  cases x; · trivial
  exact c.reaches_refl (keys_some.mp hx)

lemma key_ext (h : ∀ n, x = some n ↔ y = some n) : x = y := by
  cases x
  · cases y
    · rfl
    · exact (h _).mpr rfl
  · exact ((h _).mp rfl).symm

end

namespace Firm
variable {d : Scene} {v w : Sight} {s : End} {m n : Node} (g : Firm d)

lemma key_node (h : v.key d s = some n) :
    n ∈ d.c.nodes ∧ EndsAt d.g s (d.p.bridge n) v.t v.e := by
  simp only [Sight.key] at h
  split at h
  · rename_i e
    rw [← Option.some.inj h]
    exact e.choose_spec
  · contradiction

lemma mem (d : Scene) (v : Sight) (s : End) : v.key d s ∈ keys d.c := by
  cases he : v.key d s
  · simp [keys]
  · exact keys_some.mpr (key_node he).1

include g

lemma closedRay (hn : n ∈ d.c.nodes) : ClosedRay d.P d.g (d.p.bridge n) := by
  obtain ⟨_, -, gd⟩ := g.dag
  exact gd.closedRay hn

lemma valid : d.H.Valid d.g := by
  obtain ⟨_, -, gd⟩ := g.dag
  exact gd.setting.valid

lemma per : d.H.Periodic d.g d.P := by
  obtain ⟨_, -, gd⟩ := g.dag
  exact gd.setting.periodic

section
variable [EndAPI]

lemma key_iff :
    v.key d s = some n ↔ n ∈ d.c.nodes ∧ EndsAt d.g s (d.p.bridge n) v.t v.e := by
  refine ⟨key_node, fun h => ?_⟩
  simp only [Sight.key]
  split
  · rename_i e
    obtain ⟨_, -, gd⟩ := g.dag
    have a := e.choose_spec
    exact congrArg some (gd.distinct a.1 h.1 (a.2.unique h.2 (g.closedRay a.1) (g.closedRay h.1)))
  · rename_i e; exact False.elim (e ⟨_, h⟩)

lemma key_move (s : End) (h : Sight.Join d v w) : v.key d s = w.key d s :=
  key_ext fun n => by rw [g.key_iff, g.key_iff, ← h.dir, endsAt_pRay h.through.lives]

lemma key_echo (s : End) (j : ℤ) (ht : v.t = w.t + j * d.P) (he : v.e = w.e) :
    v.key d s = w.key d s :=
  key_ext fun _ => by
    rw [g.key_iff, g.key_iff, ht, he]
    exact and_congr_right fun hn => (g.closedRay hn).endsAt_echo _

lemma red_of_head (hv : v.Ok) (hf : v.Forever d) (k : v.head d = none) : v.Red d := by
  obtain ⟨_, r, gd⟩ := g.dag
  rcases gd.future _ _ hv.unit (fun _ le => (hf _ le).mono (fun _ h =>
    ⟨h.1, h.2.trans ((by norm_num : (0.13266:ℝ) ≤ 0.136).trans r)⟩)) with h | ⟨n, hn⟩
  · exact h
  · cases k.symm.trans ((g.key_iff).mpr hn)

end

lemma center (hv : v.Ok) (h : v.tail d = some n) (k : v.head d = some n) : v.Center d n := by
  obtain ⟨_, -, gd⟩ := g.dag
  obtain ⟨hn,e⟩ := key_node h
  rcases gd.links _ _ hv.unit _ hn _ hn e (key_node k).2 with ⟨-, e⟩ | ⟨adj,-⟩
  · exact e
  · exact False.elim (adj.ne rfl)

lemma edge (hv : v.Ok) (h : v.tail d = some m) (k : v.head d = some n) (ne : m ≠ n) :
    Adjacent d.c m n ∧
      Peeled d.g .unstable (d.p.bridge m) v.t v.e ∧
      Peeled d.g .stable (d.p.bridge n) v.t v.e := by
  obtain ⟨_, -, gd⟩ := g.dag
  obtain ⟨hm, a⟩ := key_node h
  obtain ⟨hn, b⟩ := key_node k
  exact (gd.links _ _ hv.unit _ hm _ hn a b).resolve_left (fun e => ne e.1)

variable [DAGAPI]

lemma red_key (hv : v.Ok) (h : v.Red d) (s : End) : v.key d s = none := by
  cases k : v.key d s
  · rfl
  · obtain ⟨_, -, gd⟩ := g.dag
    obtain ⟨hn, a⟩ := key_node k
    have := gd.not_sheet hn a
    rw [normed_eq hv.unit] at this
    exact False.elim (this h)

lemma order [EndAPI] (hv : v.Ok) (hf : v.Forever d) :
    Pre d.c (v.tail d) (v.head d) := by
  cases k : v.head d
  · unfold Sight.tail
    rw [g.red_key hv (g.red_of_head hv hf k)]
    trivial
  · cases h : v.tail d
    · trivial
    · rename_i n m
      by_cases e : m = n
      · rw [e]; exact d.c.reaches_refl (key_node k).1
      exact (g.edge hv h k e).1.reaches

end Firm

/-- A closed test region for samples at period seams. -/
structure Shelf (d : Scene) (x : Key) (K : Set Phase) : Prop where
  closed : IsClosed K
  late {v : Sight} : v.Ok → v.Forever d → v.head d = x →
    ∀ᶠ j : ℤ in atTop, pRay d.g v.t v.e (j * d.P) ∈ interior K
  recover {v : Sight} :
    (∀ᶠ j : ℤ in atBot,
      Lives d.g v.t v.e (j * d.P) ∧ pRay d.g v.t v.e (j * d.P) ∈ K) →
    v.tail d = x
  core {v : Sight} : v.Ok → v.Forever d → v.t = 0 →
    v.tail d = x → v.head d = x → v.e ∈ interior K

namespace Firm
variable {d : Scene} (g : Firm d)
include g

lemma phase_echo (t : ℝ) (j : ℤ) (x : V 3) :
    d.H.phase (t + j * d.P) x = d.H.phase t x := by
  have per : Function.Periodic (fun s => d.H.phase s x) d.P := by
    intro s
    exact congrArg (fun H : Sheet => H.phase s x) g.per.sheet
  exact per.int_mul j t

lemma compact (t : ℝ) : IsCompact (range (d.H.phase t)) := by
  have e : d.H.phase t '' {x | rad x = 1} = range (d.H.phase t) :=
    le_antisymm (image_subset_range _ _) (by
      rintro _ ⟨x,rfl⟩
      exact ⟨angle x, rad_angle x, g.valid.canonical.phase t x⟩)
  rw [← e]
  refine (isCompact_rad_eq _).image_of_continuousOn fun x hx =>
    ContinuousAt.continuousWithinAt ((g.valid.reg.phase t hx).continuousAt.comp' ?_)
  exact continuousAt_const.prodMk continuousAt_id

lemma red_scope [EndAPI] [DAGAPI] : ∃ K, Shelf d none K := by
  let B := d.p.bridge '' (d.c.nodes : Set Node)
  have hB : IsClosed B := ((Finset.finite_toSet _).image _).isClosed
  have disj : range (d.H.phase 0) ⊆ Bᶜ := by
    rintro _ ⟨x, rfl⟩ ⟨n, hn, e⟩
    obtain ⟨_, -, gd⟩ := g.dag
    have h := g.closedRay hn
    have ha := gd.not_sheet hn (h.end_self .stable 0)
    rw [h.zero, normed_eq h.unit, e] at ha
    exact ha (g.valid.defect_phase ..)
  obtain ⟨U, hU, hi, out⟩ :=
    normal_exists_closure_subset (g.compact 0).isClosed hB.isOpen_compl disj
  have inner x : d.H.phase 0 x ∈ interior (closure U) :=
    interior_maximal subset_closure hU (hi (mem_range_self _))
  refine ⟨closure U, isClosed_closure, ?_, ?_, ?_⟩
  · intro v ok fore e
    refine .of_forall fun j => ?_
    have p := (g.valid.defect_eq_zero ..).mp (g.red_of_head ok fore e)
    rw [p, g.valid.invariant]
    simpa only [← g.phase_echo 0 j, zero_add] using inner _
  · intro v h
    cases k : v.tail d
    · rfl
    rename_i n
    obtain ⟨hn,a⟩ := key_node k
    have hb : d.p.bridge n ∈ closure U :=
      isClosed_closure.mem_of_tendsto (a.seam (g.closedRay hn)) (h.mono fun _ e => e.2)
    exact False.elim (out hb ⟨n, hn, rfl⟩)
  · intro v ok fore te _ e
    rw [(g.valid.defect_eq_zero ..).mp (g.red_of_head ok fore e), te]
    exact inner _

lemma scope [EndAPI] [DAGAPI] [CellAPI] {x : Key} (hx : x ∈ keys d.c) :
    ∃ K, Shelf d x K := by
  cases x
  · exact g.red_scope
  rename_i n
  have hn := keys_some.mp hx
  have a := g.about hn
  have i := a.valid.facts
  have b := g.closedRay hn
  have h : {d.p.bridge n} ⊆ {e | (d.cell n).inside e} := by
    rw [← a.center]
    exact singleton_subset_iff.mpr (i.inside_dir (by rw [norm_zero]; exact a.valid.chart.pos))
  obtain ⟨U, hU, hi, out⟩ := normal_exists_closure_subset isClosed_singleton i.isOpen_inside h
  have inner : d.p.bridge n ∈ interior (closure U) :=
    interior_maximal subset_closure hU (hi rfl)
  refine ⟨closure U, isClosed_closure, ?_, ?_, ?_⟩
  · intro v _ _ e
    exact ((key_node e).2.seam b).eventually (isOpen_interior.mem_nhds inner)
  · intro v ev
    obtain ⟨j, hj⟩ := eventually_atBot.mp ev
    exact (g.key_iff).mpr ⟨hn, (a.of_stuck (s := .unstable) (i := j) fun _ hk =>
      let hz := hj _ (Int.cast_le (R := ℝ) |>.mp (neg_le_neg_iff.mp hk))
      ⟨hz.1, out hz.2⟩).1⟩
  · intro v ok _ te e k
    rw [show v.e = _ from g.center ok e k, te, b.zero]
    exact inner

end Firm

def Long (s t : Hy ℝ) : Prop := Huge YY (t - s)
def Brief (s t : Hy ℝ) : Prop := Lim (t - s)

lemma lim_le {x : Hy ℝ} (h : Lim x) : ∃ c : Hy ℝ, Std YY c ∧ Ev (x ≤ c) := by
  obtain ⟨c, sc, -, g⟩ := Budget.bound_level_iff.mp h
  simpa only [abs_one, mul_one] using
    (show ∃ z : Hy ℝ, Std YY z ∧ Ev (x ≤ z * |1|) from
      ⟨c, sc, g.mono fun he => (le_abs_self _).trans he⟩)

lemma Brief.lim (h : Brief s t) : Lim (t - s) := h

lemma Brief.symm (h : Brief s t) : Brief t s := by
  unfold Brief
  simpa only [neg_sub] using h.lim.neg

lemma Brief.trans (h : Brief l s) (k : Brief s t) : Brief l t := by
  unfold Brief
  simpa only [sub_add_sub_cancel] using k.lim.add h.lim

lemma Brief.no (h : Brief s t) : ¬ Long s t := by
  obtain ⟨c, sc, g⟩ := lim_le h
  exact fun k => ev_not.mp ((k c sc).mono not_le.mpr) g

lemma Long.huge (h : Long s t) : Huge YY (t - s) := h

lemma Long.lt (h : Long s t) : Ev (s < t) := h.huge.pos.mono sub_pos.mp
lemma Long.le (h : Long s t) : Ev (s ≤ t) := h.lt.mono le_of_lt

lemma Long.after (h : Long s t) (g : Ev (t ≤ r)) : Long s r :=
  h.huge.mono (g.mono fun e => sub_le_sub_right e _)
lemma Long.before (h : Long s t) (g : Ev (l ≤ s)) : Long l t :=
  h.huge.mono (g.mono fun e => sub_le_sub_left e _)

lemma Long.trans (h : Long s t) (k : Long t r) : Long s r := h.after k.le

lemma Long.brief (h : Long s t) (g : Brief t r) : Long s r := by
  obtain ⟨c, sc, g⟩ := lim_le g.symm
  intro x sx
  filter_upwards [h (x+c) (by ustd [sx, sc]), g] with _ e g
  exact lt_of_sub_pos (by linarith only [e,g])

lemma Brief.long (g : Brief l s) (h : Long s t) : Long l t := by
  obtain ⟨c, sc, g⟩ := lim_le g.symm
  intro x sx
  filter_upwards [h (x+c) (by ustd [sx, sc]), g] with _ e g
  linarith only [e,g]

lemma brief_or (le : Ev (s ≤ t)) : Brief s t ∨ Long s t := by
  refine or_iff_not_imp_left.mpr fun h x sx => ?_
  by_contra bad
  have g : Ev (t-s ≤ x) := (ev_not.mpr bad).mono not_lt.mp
  exact h (((ly).of_bound (.of_le (le.mono sub_nonneg.mpr) g)).trans sx.level_bound)

section
variable [Cal.Device] [Cal.DeviceOK]

lemma time_add_brief (i : Hy ℤ) (sj : Std YY j) : Brief (cal.time i) (cal.time (i+j)) := by
  unfold Brief
  simpa only [Calendar.time_add, add_sub_cancel_left] using
    (show Std YY (cal.time j) by ustd [std_cal_time,sj]).level_bound

lemma cycle_brief (t : Hy ℝ) : Brief (cal.time (cal.cycle t)) t := cycle_delay t

end

@[local_rule] lemma locLong : local_pred% YY Long := by
  show_local

@[local_rule] lemma locBrief : local_pred% YY Brief := by
  show_local

section
variable [Cal.Device]

@[local_rule] lemma locView : local_pred% YY View := by
  local_fields; show_local

end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
variable {x y : Hy Key}

def Tag (s : End) (t : Hy ℝ) (f : Hy Track) (x : Hy Key) : Prop :=
  ∃ (i : Hy ℤ) (v : Hy Sight), View t f i v ∧ Ev (v.key sky s = x)

abbrev Head := Tag .stable
abbrev Tail := Tag .unstable

section
variable {a : End}

lemma Tag.mem (h : Tag a t f x) : Ev (x ∈ keys circuit) := by
  obtain ⟨_, _, -, e⟩ := h
  exact e.mono fun eq => Eq.subst (motive := (· ∈ keys circuit)) eq (Firm.mem sky _ _)

lemma Tag.congr (h : Tag a t f x) (e : Ev (x = y)) : Tag a t f y := by
  obtain ⟨i, v, v', k⟩ := h
  exact ⟨i, v, v', filter_all _ => (¡k).trans ¡e⟩

lemma View.tag (a : End) (v' : View t f i v) : Tag a t f (v.key sky a) :=
  ⟨_, _, v', .of_forall rfl⟩

variable [Cal.DeviceOK]

lemma tag_exists (a : End) (hf : Ev (f.Ok t)) : ∃ x : Hy Key, Tag a t f x := by
  obtain ⟨_, _, h⟩ := view_any hf
  exact ⟨_, h.tag _⟩

variable [Sky] [EndAPI]

lemma Tag.read (h : Tag a t f x) (v' : View t f i v) : Ev (v.key sky a = x) := by
  obtain ⟨_, _, w', k⟩ := h
  filter_upwards [Sky.firm, v'.echo w', k] with _ g e k
  exact (g.key_echo a _ e.1 e.2).trans k

lemma Tag.eq (h : Tag a t f x) (k : Tag a t f y) : Ev (x = y) := by
  obtain ⟨_, _, v', e⟩ := h
  exact filter_all _ => (¡e).symm.trans ¡(k.read v')

end

/-! ## Splitting -/

namespace Floats
variable (h : Floats l r f)
include h

lemma restrict (hs : Ev (l ≤ s)) (st : Ev (s ≤ t)) (ht : Ev (t ≤ r)) : Floats s t f := by
  refine ⟨h.follows.mono hs st ht, fun hu hv => h.join ?_ ?_⟩
  · exact filter_all _ => Icc_subset_Icc ¡hs ¡ht ¡hu
  · exact filter_all _ => Icc_subset_Icc ¡hs ¡ht ¡hv

lemma init (ht : Ev (t ∈ Icc l r)) : Floats l t f := h.restrict (.of_forall le_rfl) ht.left ht.right

lemma last (ht : Ev (t ∈ Icc l r)) : Floats t r f := h.restrict ht.left ht.right (.of_forall le_rfl)

lemma also (v' : View t f i v) (hs : Ev (s ∈ Icc l r)) (b : Brief t s) :
    ∃ w : Hy Sight, View s f i w :=
  exists_view (h.follows.ok hs) (Brief.trans v'.lim b)

variable [Sky]

lemma forever (lr : Long l r) (v' : View l f i v) :
    Ev (v.Forever sky) := by
  unfold Sight.Forever
  rw [Std.ev_forall (k := YY)]
  · intro u su
    rw [ev_imp]
    intro ge
    let t : Hy ℝ := l + (u - v.t)
    have b : Brief l t := by
      unfold Brief
      simpa only [t, add_sub_cancel_left] using su.level_bound.sub v'.st.level_bound
    have ht : Ev (t ∈ Icc l r) := (ge.mono fun g =>
      le_add_of_nonneg_right (sub_nonneg.mpr g)).and (b.symm.long lr).le
    obtain ⟨w, w'⟩ := h.also v' ht b
    have c : speck t i u := v'.time.close.real.congr (.of_forall (by intro; dsimp [t]; ring))
    filter_upwards [h.join h.follows.left ht v' w',
      (w'.time.close.symm.trans c.close).eq w'.st su] with _ j e
    rw [← e]; exact j.through
  · ustd [Sky.std, v'.std]

variable [Cal.DeviceOK]

omit [Sky] in
lemma seam (ht : Ev (t ∈ Icc l r)) (v' : View t f i v) (sj : Std YY j)
    (hm : Ev (cal.time (i+j) ∈ Icc l r)) :
    Ev (Lives sky.g v.t v.e (j * cal.P)) ∧
    Close .fine (f.dir (cal.time (i+j))) (pRay sky.g v.t v.e (j * cal.P)) := by
  have sb : Std YY (j * cal.P) := by ustd [sj,stdP]
  have e : Ev (cal.time (i+j) - i * cal.P = j * cal.P) :=
    .of_forall (by intro; unfold Calendar.time; push_cast; ring)
  have b : Lim (cal.time (i+j) - i * cal.P) :=
    .trans (.of_ev_eq e) sb.level_bound
  obtain ⟨w, w'⟩ := exists_view (h.follows.ok hm) b
  have a := (w'.time.close.symm.trans (.of_eq e)).eq w'.st sb
  have c := h.join ht hm v' w'
  constructor
  · filter_upwards [c, a] with _ c a; rw [← a]; exact c.through.lives
  · apply w'.dir.trans
    apply Close.of_eq
    filter_upwards [c, a] with _ c a; rw [← a]; exact c.dir.symm

omit [Cal.DeviceOK] in
lemma tag_move [EndAPI] {a : End} (ht : Ev (t ∈ Icc l r)) (hs : Ev (s ∈ Icc l r))
    (b : Brief t s) (tag : Tag a t f x) : Tag a s f x := by
  obtain ⟨i,v,v',k⟩ := tag
  obtain ⟨w,w'⟩ := h.also v' hs b
  exact ⟨i,w,w', filter_all _ =>
    ((¡Sky.firm).key_move a ¡(h.join ht hs v' w')).symm.trans ¡k⟩

lemma on_shelf {K : Hy (Set Phase)} (lr : Long l r)
    (sk : Std YY K) (shelf : Ev (Shelf sky x K))
    (through : ∀ i : Hy ℤ, Long l (cal.time i) → Ev (cal.time i < r) →
      Ev (f.dir (cal.time i) ∈ K)) :
    Tail r f x := by
  let i : Hy ℤ := cal.cycle r
  obtain ⟨v,v'⟩ := exists_view (h.follows.ok h.follows.right) (cycle_brief r)
  refine ⟨i,v,v', ?_⟩
  have hall : Ev (∀ j : ℤ, j < 0 → Lives sky.g v.t v.e (j * cal.P) ∧
      pRay sky.g v.t v.e (j * cal.P) ∈ K) := by
    rw [Std.ev_forall (k := YY)]
    · intro j sj
      rw [ev_imp]
      intro hj
      have lo := (lr.brief (cycle_brief r).symm).brief (time_add_brief i sj)
      have hi : Ev (cal.time (i+j) < r) :=
        hj.mono fun hj => (cal.time_strictMono (add_lt_of_neg_right i hj)).trans_le (cal.time_le r)
      obtain ⟨lives,c⟩ := h.seam h.follows.right v' sj (lo.le.and (hi.mono le_of_lt))
      exact lives.and (c.mem (by ustd [Sky.std,v'.std,sj,stdP]) sk
        (shelf.mono Shelf.closed) (through _ lo hi))
    · ustd [Sky.std,v'.std,sk,stdP]
  exact filter_all _ => (¡shelf).recover ((eventually_lt_atBot 0).mono ¡hall)

lemma exits {K : Hy (Set Phase)} (lr : Long l r)
    (sk : Std YY K) (shelf : Ev (Shelf sky x K))
    (v' : View l f (cal.cycle l) v) (k : Ev (v.head sky = x))
    (no : ¬ Tail r f x) :
    ∃ i : Hy ℤ, Long l (cal.time i) ∧ Ev (cal.time i < r) ∧
      Ev (f.dir (cal.time i) ∉ K) ∧ Tail (cal.time i) f x := by
  let j : Hy ℤ := cal.cycle l
  have eb : Ev (∃ b : ℤ, ∀ n : ℤ, b ≤ n → 0 < n ∧
      pRay sky.g v.t v.e (n * cal.P) ∈ interior K) := by
    · exact filter_all _ => eventually_atTop.mp ((eventually_gt_atTop 0).and
        ((¡shelf).late ¡(v'.ok (h.follows.ok h.follows.left)) ¡(h.forever lr v') ¡k))
  rw [Std.ev_exists (k := YY)] at eb
  swap; · ustd [Sky.std,v'.std,stdP,sk]
  obtain ⟨b,sb,hb⟩ := eb
  have low := (cycle_brief l).symm.trans (time_add_brief j sb)
  have after (i : Hy ℤ) (hi : Long l (cal.time i)) : Ev (j+b ≤ i) :=
    (low.symm.long hi).le.mono fun e => cal.time_strictMono.le_iff_le.mp e
  have a := mt (h.on_shelf lr sk shelf) no
  push Not at a
  obtain ⟨m,lm,mr,fm⟩ := a
  let F : Hy (ℤ → Prop) := fun i => j+b ≤ i ∧ f.dir (cal.time i) ∉ K
  have min : Ev (∃ i, (j+b ≤ i ∧ f.dir (cal.time i) ∉ K) ∧ cal.time i < r ∧
      ∀ n, F n → i ≤ n) := by
    filter_upwards [after m lm, mr, ev_not.mpr fm] with _ bm mr fm
    obtain ⟨i,fi,lo⟩ := Int.exists_least_of_bdd (P := F)
      ⟨_,fun _ hi => hi.1⟩ ⟨m,bm,fm⟩
    exact ⟨i,fi,(cal.time_strictMono.monotone (lo _ ⟨bm,fm⟩)).trans_lt mr,lo⟩
  obtain ⟨i,hi⟩ := ev_exists.mp min
  have a : Ev (0 < i-j ∧ pRay sky.g v.t v.e (↑(i-j) * cal.P) ∈ interior K) := by
    filter_upwards [hi.left.left,hb] with _ hi hb using hb _ (by omega)
  have le : Ev (l ≤ cal.time i) :=
    a.left.mono fun pos => (cal.cycle_lt_iff.mp (sub_pos.mp pos)).le
  have it := le.and (hi.right.left.mono le_of_lt)
  rcases brief_or le with b | far
  · have s : Std YY (i - cal.cycle l) := seam_shift (cycle_brief l) b.symm
    have ih : Ev (cal.time (j + (i-j)) ∈ Icc l r) := by
      simpa only [add_sub_cancel, mem_Icc] using it
    have close := (h.seam h.follows.left v' s ih).2
    simp only [add_sub_cancel] at close
    exfalso
    exact ev_not.mp hi.left.right (close.mem_of_interior (by ustd [v'.std,s,stdP,Sky.std]) sk a.right)
  · refine ⟨i, far, hi.right.left, hi.left.right, (h.init it).on_shelf far sk shelf ?_⟩
    intro n ln e
    filter_upwards [after n ln,e,hi.right.right] with _ ge lt lo
    by_contra bad
    exact lt.not_ge (cal.time_strictMono.monotone (lo n ⟨ge,bad⟩))

variable [EndAPI] [DAGAPI] [CellAPI]

lemma split (lr : Long l r) (k : Head l f x) (no : ¬ Tail r f x) :
    ∃ t : Hy ℝ, Long l t ∧ Long t r ∧ Tail t f x ∧ ¬ Head t f x := by
  obtain ⟨v,v'⟩ := exists_view (h.follows.ok h.follows.left) (cycle_brief l)
  have a := k.read v'
  have sx : Std YY x := (show Std YY (v.head sky) by ustd [Sky.std,v'.std]).congr a
  have ex : Ev (∃ K, Shelf sky x K) := filter_all _ => (¡Sky.firm).scope ¡(k.mem)
  obtain ⟨K,sk,q⟩ := (Std.ev_exists (k := YY) (by ustd [Sky.std,sx])).mp ex
  obtain ⟨i,la,ir,out,tail⟩ := h.exits lr sk q v' a no
  have le := ir.mono le_of_lt
  have it := la.le.and le
  have len := (brief_or le).resolve_left (fun b =>
    no (h.tag_move it h.follows.right b tail))
  refine ⟨_,la,len,tail, fun hd => ?_⟩
  obtain ⟨w,w'⟩ := exists_view (h.follows.ok it) (i := i) (by
    simp only [Calendar.time,sub_self]
    exact (ly).of_bound .zero)
  apply ev_not.mp out
  apply w'.dir.mem_of_interior w'.se sk
  have t0 : speck (cal.time i) i 0 := by unfold speck; simp only [Calendar.time,sub_self]; ugrow []
  exact filter_all _ => (¡q).core ¡(w'.ok (h.follows.ok it)) ¡((h.last it).forever len w')
    ¡((w'.time.close.symm.trans t0.close).eq w'.st (.const 0)) ¡(tail.read w') ¡(hd.read w')

end Floats

/-! ## Extraction of a spine -/

structure Spine where
  n : ℕ
  node : ℕ → Node
  seam : ℕ → ℝ
  deriving Inhabited

def Spine.left (p : Spine) := p.seam 0
def Spine.right (p : Spine) := p.seam (p.n+1)

structure Mid (l r : Hy ℝ) (f : Hy Track) (x : Hy Key) : Prop where
  long : Long l r
  head : Head l f x
  tail : Tail r f x

structure Path (l r : Hy ℝ) (f : Hy Track) (p : Hy Spine) : Prop where
  std : Std YY p.n
  left : Ev (p.left = l)
  right : Ev (p.right = r)
  mid {j : Hy ℕ} : Ev (j ≤ p.n) → Mid (p.seam j) (p.seam (j+1)) f (some (p.node j))
  adj {j : Hy ℕ} : Ev (j < p.n) → Ev (Adjacent circuit (p.node j) (p.node (j+1)))

@[local_rule] lemma locFloats : local_pred% YY Floats := by
  local_fields; show_local

@[local_rule] lemma locTag (a : End) : local_pred% YY (Tag a) := by
  show_local

@[local_rule] lemma locMid : local_pred% YY Mid := by
  local_fields; show_local

@[local_rule] lemma locPath : local_pred% YY Path := by
  local_fields; show_local

variable {p : Hy Spine} {n : Hy Node}

namespace Path

lemma singleton (h : Mid l r f (some n)) : ∃ p : Hy Spine, Path l r f p := by
  refine ⟨⟨0, fun _ => n, (Nat.casesOn · l (fun _ => r))⟩,
    .const 0, .of_forall rfl, .of_forall rfl, ?_, ?_⟩
  · intro j hj
    uswap h
    filter_upwards [hj] with _ hj
    rw [Nat.le_zero.mp hj]
    rfl
  · intro j hj; exact hj.mono fun h => (Nat.not_lt_zero _ h).elim

lemma first (h : Path l r f p) : Head l f (some (p.node 0)) := by
  uswap (h.mid (.of_forall (Nat.zero_le _))).head
  exact h.left

lemma last (h : Path l r f p) : Tail r f (some (p.node p.n)) := by
  uswap (h.mid (.of_forall le_rfl)).tail
  exact h.right

lemma prepend (h : Path t r f p) (e : Mid l t f (some n))
    (a : Ev (Adjacent circuit n (p.node 0))) : ∃ p : Hy Spine, Path l r f p := by
  let q : Hy Spine := ⟨p.n+1, (Nat.casesOn · n p.node), (Nat.casesOn · l p.seam)⟩
  refine ⟨q, h.std.map Nat.succ, .of_forall rfl, h.right, ?_, ?_⟩
  · intro j hj
    by_cases z : Ev (j = 0)
    · uswap e
      filter_upwards [z,h.left] with _ z a
      rw [z, ← a]
      rfl
    · have i : Ev (j-1 ≤ p.n) := hj.mono Nat.sub_le_iff_le_add.mpr
      uswap h.mid i
      filter_upwards [ev_not.mpr z] with _ z
      cases ej : j; · contradiction
      rfl
  · intro j hj
    by_cases z : Ev (j = 0)
    · filter_upwards [z,a] with _ z a
      rw [z]; exact a
    · have i : Ev (j-1 < p.n) := by
        filter_upwards [ev_not.mpr z,hj] with _ z hj
        change j < p.n + 1 at hj
        omega
      filter_upwards [ev_not.mpr z,h.adj i] with _ z a
      cases ej : j; · contradiction
      rw [ej] at a; exact a

lemma reach (h : Path l r f p) : Ev (circuit.Reaches (p.node 0) (p.node p.n)) := by
  have adj : Ev (∀ j < p.n, Adjacent circuit (p.node j) (p.node (j+1))) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.adj
  filter_upwards [h.first.mem,adj] with _ hi a
  suffices ∀ j ≤ p.n, circuit.Reaches (p.node 0) (p.node j) from this _ le_rfl
  intro j hj
  induction j with
  | zero => exact circuit.reaches_refl (keys_some.mp hi)
  | succ j ih => exact (ih (le_of_lt hj)).trans (a j hj).reaches

lemma rising (h : Path l r f p) :
    Ev (StrictMonoOn p.seam (Iic (p.n+1))) := by
  have m : Ev (∀ j ≤ p.n, p.seam j < p.seam (j+1)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hj => (h.mid hj).long.lt
  exact m.mono fun e => strictMonoOn_Iic_of_lt_succ (fun _ hj => e _ (Nat.le_of_lt_succ hj))

end Path

open Classical in
def rankN (c : Circuit) (n : Node) := (c.nodes.filter (c.Reaches n)).card

omit [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] in
lemma rankN_lt {c : Circuit} {n m : Node} (h : Adjacent c n m) : rankN c m < rankN c n := by
  classical
  refine Finset.card_lt_card ⟨fun _ hx => ?_, fun g => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a,h.reaches.trans b⟩
  · have hn := h.reaches.mem.1
    have := g (Finset.mem_filter.mpr ⟨hn,c.reaches_refl hn⟩)
    exact h.ne (h.reaches.antisymm (Finset.mem_filter.mp this).2)

section
variable [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI]

namespace Floats
variable (h : Floats l r f)
include h

lemma order (lr : Long l r) (k : Tail l f x) (a : Head l f y) : Ev (Pre circuit x y) := by
  obtain ⟨_,_,v'⟩ := view_any (h.follows.ok h.follows.left)
  filter_upwards [Sky.firm,v'.ok (h.follows.ok h.follows.left),h.forever lr v',
    k.read v',a.read v'] with _ g ok b e d
  rw [← e,← d]; exact g.order ok b

lemma next (lr : Long l r) (k : Tail l f (some n)) (no : ¬ Head l f (some n)) :
    ∃ m : Hy Node, Head l f (some m) ∧ Ev (Adjacent circuit n m) := by
  obtain ⟨i,v,v'⟩ := view_any (h.follows.ok h.follows.left)
  have ne : ¬ Ev (v.head sky = some n) := fun e => no ⟨i,v,v',e⟩
  have pre : Ev (Pre circuit (some n) (v.head sky)) := h.order lr k (v'.tag _)
  have ex : Ev (∃ m, v.head sky = some m ∧ Adjacent circuit n m) := by
    filter_upwards [pre,ev_not.mpr ne,k.read v',v'.ok (h.follows.ok h.follows.left),
      Sky.firm] with _ p ne e ok g
    cases a : v.head sky with
    | none => rw [a] at p; contradiction
    | some m =>
      have nm : n ≠ m := fun z => ne (z.symm ▸ a)
      exact ⟨m,rfl,(g.edge ok e a nm).1⟩
  obtain ⟨m,d⟩ := ev_exists.mp ex
  exact ⟨m,⟨i,v,v',d.left⟩,d.right⟩

variable [CellAPI]

lemma spine (lr : Long l r) (hd : Head l f (some n)) :
    ∃ p : Hy Spine, Path l r f p := by
  let P (j : Hy ℕ) := ∀ (l : Hy ℝ) (n : Hy Node), Ev (rankN circuit n < j) →
    Floats l r f → Long l r → Head l f (some n) → ∃ p : Hy Spine, Path l r f p
  have sc : Std YY circuit := Sky.std.map (·.c)
  have sn : Std YY n :=
    (sc.map (fun c => (c.nodes : Set Node))).of_mem_finite (.of_forall (Finset.finite_toSet _))
      (hd.mem.mono keys_some.mp)
  suffices ∀ j : Hy ℕ, Std YY j → P j from
    this (rankN circuit n + 1) (by ustd [sc,sn]) l n (.of_forall (Nat.lt_succ_self _)) h lr hd
  apply Local.induction
  · show_local
  · intro _ _ e
    exfalso
    exact ev_not.mp (.of_forall (Nat.not_lt_zero _)) e
  · intro j _ ih s m e g sr head
    by_cases no : Tail r f (some m)
    · exact Path.singleton ⟨sr,head,no⟩
    obtain ⟨t,st,tr,k,b⟩ := g.split sr head no
    have w := g.last (st.le.and tr.le)
    obtain ⟨a,u,adj⟩ := w.next tr k b
    obtain ⟨p,hp⟩ := ih t a
      (filter_all _ => (rankN_lt ¡adj).trans_le (Nat.le_of_lt_succ ¡e)) w tr u
    apply hp.prepend ⟨st,head,k⟩
    filter_upwards [adj,u.eq hp.first] with _ a e
    rw [← Option.some.inj e]; exact a

lemma compare (lr : Long l r) (head : Head l f x) (tail : Tail r f y) :
    Ev (Pre circuit x y) := by
  by_cases red : Ev (x = none)
  · filter_upwards [red] with _ e; rw [e]; trivial
  obtain ⟨n,e⟩ := ev_exists.mp ((ev_not.mpr red).mono Option.ne_none_iff_exists'.mp)
  obtain ⟨p,hp⟩ := h.spine lr (head.congr e)
  filter_upwards [head.eq hp.first,tail.eq hp.last,hp.reach] with _ a b reach
  rw [a,b]; exact reach

lemma middle (lt : Long l t) (tr : Long t r) (head : Head l f x) (tail : Tail r f x) :
    Head t f x ∧ Tail t f x := by
  have ht := lt.le.and tr.le
  obtain ⟨a,ha⟩ := tag_exists .unstable (h.follows.ok ht)
  obtain ⟨b,hb⟩ := tag_exists .stable (h.follows.ok ht)
  have xa := (h.init ht).compare lt head ha
  have g := h.last ht
  have ab := g.order tr ha hb
  have bx := g.compare tr hb tail
  exact ⟨hb.congr (filter_all _ => (¡bx).antisymm ((¡xa).trans ¡ab)),
    ha.congr (filter_all _ => ((¡ab).trans ¡bx).antisymm ¡xa)⟩

lemma head_mid (m : Mid l r f x) (lt : Ev (l ≤ t)) (tr : Long t r) :
    Head t f x := by
  rcases brief_or lt with b | a
  · exact h.tag_move h.follows.left (lt.and tr.le) b m.head
  · exact (h.middle a tr m.head m.tail).1

lemma tail_mid (m : Mid l r f x) (lt : Long l t) (tr : Ev (t ≤ r)) :
    Tail t f x := by
  rcases brief_or tr with b | a
  · exact h.tag_move h.follows.right (lt.le.and tr) b.symm m.tail
  · exact (h.middle lt a m.head m.tail).2

lemma submid (m : Mid l r f x) (ls : Ev (l ≤ s)) (st : Long s t) (tr : Ev (t ≤ r)) :
    Mid s t f x :=
  ⟨st,h.head_mid m ls (st.after tr),h.tail_mid m (st.before ls) tr⟩

lemma center (m : Mid l r f (some n)) (lt : Long l t) (tr : Long t r) (v' : View t f i v) :
    Ev (v.Center sky n) := by
  obtain ⟨a,b⟩ := h.middle lt tr m.head m.tail
  exact filter_all _ => (¡Sky.firm).center ¡(v'.ok (h.follows.ok (lt.le.and tr.le)))
    ¡(b.read v') ¡(a.read v')

end Floats
end

/-! ## Red prefixes -/

def Red (t : Hy ℝ) (f : Hy Track) : Prop :=
  ∃ (i : Hy ℤ) (v : Hy Sight), View t f i v ∧ Ev (v.Red sky)

@[local_rule] lemma locRed : local_pred% YY Red := by
  show_local

section
variable [Sky]

lemma Red.tag [DAGAPI] (h : Red t f) (ok : Ev (f.Ok t)) (s : End) : Tag s t f none := by
  obtain ⟨i,v,v',a⟩ := h
  exact ⟨i,v,v',filter_all _ => (¡Sky.firm).red_key ¡(v'.ok ok) ¡a s⟩

lemma Red.read [Cal.DeviceOK] (h : Red t f) (v' : View t f i v) : Ev (v.Red sky) := by
  obtain ⟨j,w,w',a⟩ := h
  filter_upwards [Sky.firm,v'.echo w',a] with _ g e a
  unfold Sight.Red
  rw [g.valid.defect_eq_zero, e.1, e.2, show cal.P = sky.P from rfl, g.phase_echo]
  exact (g.valid.defect_eq_zero ..).mp a

namespace Floats
variable (h : Floats l r f)
include h

lemma red_move (ht : Ev (t ∈ Icc l r)) (hs : Ev (s ∈ Icc l r))
    (b : Brief t s) (red : Red t f) : Red s f := by
  obtain ⟨i,v,v',a⟩ := red
  obtain ⟨w,w'⟩ := h.also v' hs b
  refine ⟨i,w,w',?_⟩
  filter_upwards [Sky.firm,h.join ht hs v' w',a] with _ g j a
  unfold Sight.Red
  rw [← j.dir, (g.valid.defect_eq_zero ..).mp a,g.valid.invariant,g.valid.defect_phase]

lemma red_of_head [EndAPI] (lr : Long l r) (hd : Head l f none) : Red l f := by
  obtain ⟨i,v,v',a⟩ := hd
  exact ⟨i,v,v',filter_all _ => (¡Sky.firm).red_of_head
    ¡(v'.ok (h.follows.ok h.follows.left)) ¡(h.forever lr v') ¡a⟩

variable [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI]

lemma red_curve (lr : Long l r) (k : Tail r f none) : Red l f := by
  obtain ⟨_,a⟩ := tag_exists .stable (h.follows.ok h.follows.left)
  exact h.red_of_head lr (a.congr ((h.compare lr a k).mono fun e => e.antisymm trivial))

lemma red_back (red : Red r f) : Red l f := by
  rcases brief_or h.follows.le with b | a
  · exact h.red_move h.follows.right h.follows.left b.symm red
  · exact h.red_curve a (red.tag (h.follows.ok h.follows.right) _)

lemma path_of_head (lr : Long l r) (no : ¬ Head l f none) :
    ∃ p : Hy Spine, Path l r f p := by
  obtain ⟨x,a⟩ := tag_exists .stable (h.follows.ok h.follows.left)
  have ne : ¬ Ev (x = none) := fun e => no (a.congr e)
  obtain ⟨_,e⟩ := ev_exists.mp ((ev_not.mpr ne).mono Option.ne_none_iff_exists'.mp)
  exact h.spine lr (a.congr e)

lemma path_of (lr : Long l r) (no : ¬ Red l f) : ∃ p : Hy Spine, Path l r f p :=
  h.path_of_head lr (mt (h.red_of_head lr) no)

lemma partition (lr : Long l r) :
    Mid l r f none ∨
    ∃ (t : Hy ℝ) (p : Hy Spine), (Ev (l = t) ∨ Mid l t f none) ∧ Path t r f p := by
  by_cases hd : Head l f none
  · by_cases k : Tail r f none
    · exact .inl ⟨lr,hd,k⟩
    · obtain ⟨t,lt,tr,e,no⟩ := h.split lr hd k
      obtain ⟨p,a⟩ := (h.last (lt.le.and tr.le)).path_of_head tr no
      exact .inr ⟨t,p,.inr ⟨lt,hd,e⟩,a⟩
  · obtain ⟨p,a⟩ := h.path_of_head lr hd
    exact .inr ⟨l,p,.inl (.of_forall rfl),a⟩

omit [CellAPI] in
lemma not_red {a : End} (ht : Ev (t ∈ Icc l r)) (k : Tag a t f (some n)) : ¬ Red t f :=
  fun red => ev_not.mp (.of_forall (Option.some_ne_none _)) (k.eq (red.tag (h.follows.ok ht) a))

lemma clear (m : Mid l r f (some n)) (ht : Ev (t ∈ Icc l r)) : ¬ Red t f :=
  fun red => h.not_red h.follows.left m.head ((h.init ht).red_back red)

end Floats
end

end

/-! ## Interpolation in (time, direction) -/

structure Blur (t : Hy ℝ) (f : Hy Track) (s : Hy ℝ) (g : Hy Track) : Prop where
  time : Close .fine t s
  dir : Close .fine (f.dir t) (g.dir s)

@[local_rule] lemma locBlur : local_pred% YY Blur := by
  local_fields; show_local

variable {g : Hy Track} {l' r' : Hy ℝ}

lemma Close.brief {d : Dust} (c : Close d t s) : Brief t s := c.symm.real.tiny.bound

lemma Blur.refl (t : Hy ℝ) (f : Hy Track) : Blur t f t f := ⟨.refl _,.refl _⟩

lemma Blur.symm (h : Blur t f s g) : Blur s g t f := ⟨h.time.symm,h.dir.symm⟩

lemma Blur.trans {m : Hy Track} (h : Blur t f s g) (k : Blur s g r m) :
    Blur t f r m := ⟨h.time.trans k.time,h.dir.trans k.dir⟩

variable [Cal.Device]

omit [Cal.Device] in
lemma Close.delta (c : Close .fine t s) (u : Hy ℝ) :
    Close .fine (t-u) (s-u) := .of_real (c.real.congr (.of_forall (by intro; ring)))

lemma Blur.view (h : Blur t f s g) (v' : View t f i v) : View s g i v :=
  ⟨v'.std,((h.time.symm.delta _).trans v'.time.close).real,h.dir.symm.trans v'.dir⟩

lemma blur_of_views (v' : View t f i v) (w' : View s g i w)
    (e : Ev (v = w)) : Blur t f s g := by
  refine ⟨?_, v'.dir.trans ((Close.of_eq (e.mono (congrArg Sight.e))).trans w'.dir.symm)⟩
  have c := v'.time.close.trans ((Close.of_eq (e.mono (congrArg Sight.t))).trans w'.time.close.symm)
  exact .of_real (c.real.congr (.of_forall (by intro; ring)))

lemma View.blur (v' : View t f i v) (w' : View s g i v) : Blur t f s g :=
  blur_of_views v' w' (.of_forall rfl)

lemma blur_of (v' : View t f i v) (w' : View s g i w) (c : Close .fine t s)
    (e : Ev (v.t = w.t → v.e = w.e)) : Blur t f s g :=
  have a := (v'.time.close.symm.trans ((c.delta _).trans w'.time.close)).eq v'.st w'.st
  blur_of_views v' w' (filter_all _ => Sight.ext ¡a ((¡e) ¡a))

variable [Built] [Bench] [Stock] [Venue] [Stone]
variable {x : Hy Key} {n : Hy Node}

lemma Red.blur (r : Red t f) (c : Blur t f s g) : Red s g :=
  let ⟨_,_,a,k⟩ := r
  ⟨_,_,c.view a,k⟩

lemma Tag.blur {a : End} (h : Tag a t f x) (c : Blur t f s g) : Tag a s g x :=
  let ⟨_,_,v',k⟩ := h
  ⟨_,_,c.view v',k⟩

lemma Mid.blur (h : Mid l r f x) (a : Blur l f l' g) (b : Blur r f r' g) : Mid l' r' g x :=
  ⟨(a.time.symm.brief.long h.long).brief b.time.brief, h.head.blur a, h.tail.blur b⟩

namespace Floats
variable [Cal.DeviceOK] (h : Floats l r f)
include h

lemma blur {m m' : Hy ℝ} (k : Floats l' r' g)
    (hm : Ev (m ∈ Icc l r)) (hm' : Ev (m' ∈ Icc l' r'))
    (ht : Ev (t ∈ Icc l r)) (hs : Ev (s ∈ Icc l' r'))
    (a : Blur m f m' g) (b : Brief m t) (c : Close .fine t s) : Blur t f s g := by
  obtain ⟨_,_,u⟩ := view_any (h.follows.ok hm)
  obtain ⟨v,v'⟩ := h.also u ht b
  obtain ⟨w,w'⟩ := exists_view (k.follows.ok hs) (Brief.trans v'.lim c.brief)
  apply blur_of v' w' c
  filter_upwards [h.join hm ht u v',k.join hm' hs (a.view u) w'] with _ j q e
  rw [← j.dir, ← q.dir,e]

lemma near (ht : Ev (t ∈ Icc l r)) (hs : Ev (s ∈ Icc l r))
    (c : Close .fine t s) : Blur t f s f :=
  h.blur h hs hs ht hs (.refl ..) c.symm.brief c

variable [Sky] [EndAPI] [DAGAPI] [CellAPI]

lemma interpolate (k : Floats l' r' g) (m : Mid l r f (some n))
    (a : Blur l f l' g) (b : Blur r f r' g)
    (ht : Ev (t ∈ Icc l r)) (hs : Ev (s ∈ Icc l' r'))
    (c : Close .fine t s) : Blur t f s g := by
  rcases brief_or ht.left with z | lt
  · exact h.blur k h.follows.left k.follows.left ht hs a z c
  rcases brief_or ht.right with z | tr
  · exact h.blur k h.follows.right k.follows.right ht hs b z.symm c
  obtain ⟨_,v,v'⟩ := view_any (h.follows.ok ht)
  obtain ⟨w,w'⟩ := exists_view (k.follows.ok hs) (Brief.trans v'.lim c.brief)
  have p := k.center (m.blur a b) ((a.time.symm.brief.long lt).brief c.brief)
    ((c.symm.brief.long tr).brief b.time.brief) w'
  apply blur_of v' w' c
  filter_upwards [h.center m lt tr v',p] with _ ev ew e
  unfold Sight.Center at ev ew
  rw [ev,ew,e]

end Floats

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
