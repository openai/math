module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserRayPlacement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.IVPoleClearance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Campaign selection

Apply node perturbation to a pool to separate all central rays
modulo echoes, clear webs, and obtain the whole laser layout.

Adapted from the selection section in Stab.Laser.Ray.Placement.
Here we simultaneously:
* build a larger fleet for the passive ports as well, with no
  passive fields injected; it's just a book-keeping device for
  clearance. The two fleets can be taken with identical widths
  and depths (not requiring a restriction theorem for fleets).
* secure agreement to the east by invoking `EastAPI`.

For the passive experimentation of IV Hp1, after choosing the roster
we need to work not just infinitesimally (disjoint *rays*), but using
actual clearance *after* the laser layout (outside the active lanes,
before prescribing the passive probe field's footprint). Hence
`Lounge.SimulAPI`, an internal interface between layout selection
and passive clearance on the **same widths**. We can now use:

* uniqueness of labels and ownership of diamonds in this larger ray
  system (`dia_clear`, `on_clear`), hence passive rays have open
  clearance;
* the full system's parametrization even deep in the tail (`deep`:
  surjectivity from drift, using the normal form of the address map).
  This is stated with ultrafilter-near points, hence uniform for
  sufficiently deep times and a sufficiently close unwound coordinate.
  This is what we need as our experiments vary and evaluate along the
  ever deeper tail despite loss of a fixed physical aperture.

No smallness comparison between selected neighborhoods and laser
frequency is needed at this point. All this is for a base station,
independent of ultimate laser frequencies or passive oscillations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

@[expose] public section

namespace Lounge
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Branching.Stab.Port SmoothBranching.Stab.Port Port.Control Cal

variable [Base]

def total (e : Env) : ℕ := Fintype.card (Base.Port e)

def index (e : Env) : Base.Port e ≃ Fin (total e) := Fintype.equivFin _

variable [Layout]

def lineup (e : Env) := Layout.port e ∘ (index e).symm

def shape (e : Env) (cone : Fin (total e) → Fan) : Shape (total e) :=
  ⟨Layout.L e, Layout.width e, cone⟩

class SimulAPI [Requested] : Prop where
  both {e} (he : Requested.valid e) :
    ∃ cone, Route e.farm (cap false) (Base.show0 e) (lineup e) (shape e cone)

end Lounge

end

public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter Branching.Stab.Port SmoothBranching.Stab.Port Cal Branching.Wedge SmoothBranching.Wedge Optics SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable {g : Shell} {U V' : Set (V 4)}

/-! ## Banned neighborhood by strict distance comparison -/

section

open Metric

def moat (U V : Set (SmoothBranching.V 4)) : Set (SmoothBranching.V 4) := {x | infEDist x U < infEDist x V}

lemma open_moat : IsOpen (moat U V') :=
  isOpen_lt continuous_infEDist continuous_infEDist

lemma Repeats.distance (h : Repeats g U) (x k) :
    infEDist (x + tick g k) U = infEDist x U := by
  have a : (· + tick g k) '' U = U :=
    Subset.antisymm (image_subset_iff.mpr fun x hx => h x hx k)
      fun _ hx => ⟨_, h.sub hx k, sub_add_cancel ..⟩
  simpa only [a] using infEDist_image (t := U) (x := x) (isometry_add_right (tick g k))

lemma repeats_moat (h : Repeats g U) (h' : Repeats g V') : Repeats g (moat U V') :=
  fun _ hx _ => by rw [moat, mem_ofPred_eq, h.distance, h'.distance]; exact hx

lemma sub_moat (d : Disjoint U V') (h : IsClosed V') : U ⊆ moat U V' :=
  fun _ hx => (infEDist_zero_of_mem hx).trans_lt (pos_iff_ne_zero.mpr
    ((mem_iff_infEDist_zero_of_closed h).not.mp (disjoint_left.mp d hx)))

lemma moat_gap (d : Disjoint U V') (h : IsClosed U) :
    Disjoint V' (closure (moat U V')) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  exact (show infEDist x V' < infEDist x U from sub_moat d.symm h hx).not_ge
    (closure_minimal (t := {x | infEDist x U ≤ infEDist x V'})
      (fun x (hm : x ∈ moat U V') => show infEDist _ _ ≤ _ from le_of_lt hm)
      (isClosed_le continuous_infEDist continuous_infEDist) hx')

end

/-! ## Clearing a transverse web -/

section
variable {φ : Farm} {R : ℝ} {s : Show φ.θ} {n : ℕ} {J : Fin n → Node}
variable {w : Threat}
local notation "S" => s.site.shell

lemma Wake.web {x : Hy (V 4)} {a} (hx : Wake s a x)
    (c : Crew φ R s) (t : w.Valid (S).P (S).red) :
    Ev (x ∈ w.green → x ∈ source S) := by
  obtain ⟨δ, pos, web⟩ := t.trans
  have near := c.coord_near.mp (hx.coord c)
  filter_upwards [hx.tangent c (half_pos pos),
    near.open (isOpen_lt continuous_norm continuous_const) (by simpa using pos)]
    with _ h small xw
  by_contra ne
  have le := web (x 0) (sp x) (by rwa [tx_sp]) small
  exact (le.trans h).not_gt (mul_lt_mul_of_pos_right (half_lt_self pos)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

lemma Route.on_web {q} (r : Route φ R s J q) (t : w.Valid (S).P (S).red)
    (clear : ∀ i l x, (packet s J q).size l ≤ 18 → radius x ≤ R →
      Trace S ((packet s J q).sky i l) x → x ∈ w.green → x ∈ source S) :
    closure (packet s J q).lanes ∩ w.green ⊆ source S := by
  rintro x ⟨hx, web⟩
  by_contra ne
  obtain ⟨i, k, l, hl, tr⟩ := r.audit hx ne
  rw [r.step, sub_eq_add_neg, ← tick_neg] at tr
  exact ne ((r.source_per x _).mp (clear i l _ (hl.trans (by norm_num))
    (by rw [radius_tick]; exact r.audit_radius hx) tr (t.green.period web _)))

lemma Draft.green [Node.Theory] {q : Hy (Shape n)} (d : Draft φ R s J q)
    (t : w.Valid (S).P (S).red)
    (miss : ∀ i, Disjoint (arc S R (J i)) w.green) :
    Ev (Route φ R s J q → closure (packet s J q).lanes ∩ w.green ⊆ source S) := by
  suffices Ev (∀ i l x, (packet s J q).size l ≤ 18 → radius x ≤ R →
      Trace S (jets S (J i) l) x → x ∈ w.green → x ∈ source S) from
    this.mono fun h (r : Route _ _ _ _ _) => r.on_web t h
  refine eventually_all.mpr fun i => ev_forall.mpr fun u => ev_forall.mpr fun x =>
    ev_imp.mpr fun hu => ev_imp.mpr fun hr => ev_imp.mpr fun tr => ?_
  rcases d.prospect (d.pod i).spray (d.label hu) tr (Near.const R) hr with
    ⟨y, near, trace, rad⟩|⟨wake, -⟩
  · have hy := disjoint_left.mp (miss i) (show y ∈ arc _ _ _ from
      ⟨(d.pod i).trace_zero.mp trace, rad⟩)
    exact (near.open t.green.closed.isOpen_compl hy).mono fun h hg => (h hg).elim
  · exact wake.web d.toRoster.toCrew t

lemma Draft.protect {q : Hy (Shape n)} (d : Draft φ R s J q)
    (p : Repeats S U) (c : IsClosed U) (h : ∀ i, (J i).event ∉ U) :
    Ev (Disjoint (closure (packet s J q).collision) U) :=
  (d.shelter (fun i => c.isOpen_compl.mem_nhds (h i)) p.compl).mono
    fun sub => disjoint_left.mpr (fun _ hx => sub hx)

end

/-! ## Simultaneous initiation -/

section

variable {φ : Farm} {R : ℝ} {s : Show φ.θ} {m n : ℕ} {I : Fin m → Node} {J : Fin n → Node}
  [LocalTheory]

lemma Roster.arbitrarily (r : Roster φ R s I) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∃ u, (packet s I ⟨L, w, u⟩).LocalOK :=
  LocalTheory.exists_local (r.period_eq ▸ r.period) (fun i => (r.pod i).good)
    (fun i => (r.pod i).launch_radius.trans (by norm_num)) r.distinct

lemma Roster.double (r : Roster φ R s I) (t : Roster φ R s J) :
    ∃ q, ∃ v : Hy (Fin n → Fan), Draft φ R s I q ∧ Draft φ R s J ⟨q.L, q.width, v⟩ := by
  have aux (d : ℝ) (hd : 0 < d) :
      ∃ q v, (packet s I q).LocalOK ∧ (packet s J ⟨q.L, q.width, v⟩).LocalOK ∧
        q.L ≤ d ∧ q.width ≤ d := by
    have b : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ d := (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨L, hL, h, h'⟩ := (b.and (r.arbitrarily.and t.arbitrarily)).exists
    obtain ⟨w, hw, ⟨u, hu⟩, v, hv⟩ := (b.and (h.and h')).exists
    exact ⟨⟨L, w, u⟩, v, hu, hv, hL, hw⟩
  obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨q, hq⟩ := ev_exists.mp (hd.mem_of_within.mono fun hd => aux _ hd)
  obtain ⟨v, hv⟩ := ev_exists.mp hq
  have a : Draft φ R s I q :=
    ⟨r, near_zero_le hd.of_within (hv.mono fun h => ⟨h.1.L_pos.le, h.2.2.1⟩),
      near_zero_le hd.of_within (hv.mono fun h => ⟨h.1.width_pos.le, h.2.2.2⟩), hv.left⟩
  exact ⟨q, v, a, t, a.depth, a.width, hv.right.left⟩

end

/-! ## Layout -/

namespace Selection

open Port.Control

private lemma distinct {x y P : ℝ} {k : ℤ}
    (hx : x ∈ Ioo 0 P) (hy : y ∈ Ioo 0 P) (h : x = y + k * P) :
    x = y := by
  have hp := (hx.1.trans hx.2).le
  rcases lt_trichotomy k 0 with neg | rfl | pos
  · have hn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hn hp, hx.1, hy.2, h]
  · simpa using h
  · have hn : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right hn hp, hx.2, hy.1, h]

def hazard {n} (f : Fleet n) := closure f.lanes ∪ closure f.collision

lemma Route_hazard {φ : Farm} {R} {s : Show φ.θ} {n} {J : Fin n → Node} {q}
    (r : Route φ R s J q) : Repeats s.site.shell (hazard (packet s J q)) := by
  refine .union (.closure ?_) (.closure ?_)
  · intro x hx k
    rw [← r.step (J := J) (q := q)]
    exact Fleet.add_mem_lanes hx k
  · rintro x ⟨i, j, h⟩ k
    rw [← r.step (J := J) (q := q)]
    exact ⟨i, j+k, by rwa [Fleet.step_add, add_sub_add_right_eq_sub]⟩

variable [Base]

/-- Per-campaign choice. -/
structure Manifest (e : Env) where
  ports : Base.Port e → Node
  shape : Shape (Base.count e)
  C : ℝ
  ε : ℝ

local instance (e : Env) : Nonempty (Manifest e) :=
  ⟨fun _ => 0, ⟨0, 0, fun _ => ⟨0,0,0,0,0,0,0⟩⟩, 0, 0⟩

variable [Threats] {e : Env}

local notation "s" => Base.show0 e
set_option quotPrecheck false in
local notation "S" => (s).site.shell
local notation "w" => Threats.threat e
local notation "R" => cap false

def Manifest.nodes (m : Manifest e) := m.ports ∘ Sum.inl

def Manifest.f (m : Manifest e) := packet s m.nodes m.shape

structure Manifest.Ready (m : Manifest e) : Prop where
  valid : (w).Valid (S).P (S).red
  pool : m.ports ∈ Base.pool e
  full : ∃ cone, Route e.farm R s (m.ports ∘ (Lounge.index e).symm)
    ⟨m.shape.L, m.shape.width, cone⟩
  sky : LongSky s (coat m.f)
  route : Route e.farm R s m.nodes m.shape
  framed : m.f.Framed
  green : closure m.f.lanes ∩ (w).green ⊆ source S
  collision_green : Disjoint (closure m.f.collision) (w).green
  port : Disjoint (closure m.f.collision) (w).port
  locus : Disjoint (closure m.f.collision) (s).setup.locus
  eps : 0 < m.ε
  tail : m.f.Tail (s).toTake m.C
  halo : m.f.Halo (s).toTake m.ε m.C
  license : m.f.License s m.ε

def chosen (e : Env) : Manifest e := Classical.epsilon Manifest.Ready

@[expose, instance_reducible]
def layout : Layout where
  port e := (chosen e).ports
  L e := (chosen e).shape.L
  width e := (chosen e).shape.width
  cone e := (chosen e).shape.cone
  cost e := (chosen e).C
  ε e := (chosen e).ε
  ban e := moat (Threats.threat e).bridge (hazard (chosen e).f)

@[expose, instance_reducible]
def suit : Layout.Suit where
  beam e := coat (chosen e).f

lemma Manifest.Ready.bridge {m : Manifest e} (h : m.Ready) :
    Disjoint (w).bridge (hazard m.f) := by
  refine disjoint_left.mpr fun x hx hz => ?_
  have g := h.valid.sub hx
  rcases hz with l | c
  · have eq := h.green ⟨l, g⟩
    apply h.valid.off (x 0)
    rwa [← show sp x = _ from eq, tx_sp]
  · exact disjoint_left.mp h.collision_green c g

variable [Requested] [Stage] [RenderBaseAPI] [CrewAPI] [PoolAPI] [ThreatOK]
  [Node.Theory] [LocalTheory] [LensAPI] [ChangeAPI] [MoldAPI] [Lor.PathCalc]
  [EastAPI]

theorem ready (he : Requested.valid e) : (chosen e).Ready := by
  apply Classical.epsilon_spec
  have v := RenderBaseAPI.rendered he
  have c := CrewAPI.crew v
  have p := PoolAPI.good he
  have t : (w).Valid (S).P (S).red := ThreatOK.valid he
  have pods : ∀ J ∈ Base.pool e, ∀ i, Pod e.farm R S (J i) := fun J hJ i =>
    let h := p.tuple hJ
    ⟨⟨c.toAtlas, h.beam i⟩, h.tube i, h.good i⟩
  obtain ⟨J, hJ, miss, apart⟩ := select c.compass p.isOpen p.nonempty pods
    (Thin.union t.green.thin t.port.thin)
  have h := p.tuple hJ
  have b {n} {idx : Fin n → Base.Port e} (hi : Function.Injective idx) :
      Roster e.farm R s (J ∘ idx) :=
    ⟨c, fun i => pods J hJ (idx i), fun i j _ eq =>
      hi (h.distinct (distinct (h.time _) (h.time _) eq)),
      fun i => h.clearX (idx i), fun {_ _} hn => apart (hi.ne hn)⟩
  have ne (i) : (J i).event ∉ (w).green ∪ (w).port :=
    disjoint_left.mp (miss i) ⟨(pods J hJ i).start,
      (pods J hJ i).launch_radius.le.trans (by norm_num [cap])⟩
  obtain ⟨closed, repeats⟩ := CrewAPI.locus v
  obtain ⟨q, u, d, d'⟩ :=
    (b Sum.inl_injective).double (b (Lounge.index e).symm.injective)
  have pg := d.protect (repeats_of_web t.green) t.green.closed
    fun i hx => ne (.inl i) (.inl hx)
  have pp := d.protect (repeats_of_web t.port) t.port.closed
    fun i hx => ne (.inl i) (.inr hx)
  have pl := d.protect repeats closed (fun i => h.notMem_locus (.inl i))
  have green := d.green t (fun i => (miss (.inl i)).mono_right subset_union_left)
  have fr := d.framing (fun i => h.time (.inl i))
  have sky := EastAPI.sky he hJ d
  obtain ⟨_, r', sky, r, fr, g, cg, cp, cl⟩ := (d'.route.and (sky.and (d.route.and
    (fr.and (green.and (pg.and (pp.and pl))))))).exists
  obtain ⟨C, ε, epos, tail, halo, lic⟩ := r.fees
  exact ⟨⟨J, _, C, ε⟩, t, hJ, ⟨_, r'⟩, sky, r, fr, g r, cg, cp, cl, epos, tail, halo, lic⟩

attribute [local instance] layout suit

theorem basic : @Layout.Basic _ _ layout :=
  ⟨fun he => (ready he).pool, fun he => (ready he).route.full.toGeometry,
    fun he => (ready he).framed, fun he => lt_trans (by norm_num) (ready he).tail.cost,
    fun he => (ready he).eps⟩

theorem world : @Layout.World _ layout _ suit _ := by
  constructor
  intro e he
  have h := ready he
  have gap := moat_gap h.bridge h.valid.bridge.closed
  refine ⟨h.route.safe, open_moat, ?_, sub_moat h.bridge (isClosed_closure.union isClosed_closure),
    h.green, gap.mono_left subset_union_left, gap.mono_left subset_union_right,
    h.collision_green, h.port, h.locus, h.sky⟩
  intro x hx k
  have hz := repeats_moat (repeats_of_web h.valid.bridge) (Route_hazard h.route) x hx k
  rw [← h.route.step (J := (chosen e).nodes) (q := (chosen e).shape)] at hz
  exact hz

theorem wedges : @Layout.Wedges _ _ layout :=
  ⟨fun he => (ready he).license, fun he => (ready he).tail⟩

theorem haloes : @Layout.Haloes _ _ layout :=
  ⟨fun he => (ready he).halo⟩

theorem simul : @Lounge.SimulAPI _ layout _ :=
  ⟨fun he => (ready he).full⟩

end Selection

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Ray.Selection.layout
  Stabilization.Branching.Stab.Laser.Ray.Selection.suit
  Stabilization.Branching.Stab.Laser.Ray.Selection.basic
  Stabilization.Branching.Stab.Laser.Ray.Selection.world
  Stabilization.Branching.Stab.Laser.Ray.Selection.wedges
  Stabilization.Branching.Stab.Laser.Ray.Selection.haloes
  Stabilization.Branching.Stab.Laser.Ray.Selection.simul

end

@[expose] public section

/-! ## Passive clearance -/

namespace Lounge
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Branching.Stab.Port SmoothBranching.Stab.Port Port.Control SmoothBranching.Bichar Branching.Wedge SmoothBranching.Wedge SmoothBranching.Ultra Cal Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable [Base] [Layout]
variable {e : Env} {k : Fin (total e) → Fan}

def club (e : Env) (k : Fin (total e) → Fan) :=
  packet (Base.show0 e) (lineup e) (shape e k)

local notation "s" => Base.show0 e
set_option quotPrecheck false in
local notation "S" => (s).site.shell
local notation "F" => club e k
local notation "A" => Layout.fleet e

structure Open (e : Env) (k : Fin (total e) → Fan) : Prop where
  route : Route e.farm (cap false) (Base.show0 e) (lineup e) (shape e k)

theorem admission [Requested] [SimulAPI] (he : Requested.valid e) : ∃ k, Open e k :=
  (SimulAPI.both he).imp fun _ => Open.mk

namespace Open
open SmoothBranching.Ultra.Extensions

lemma node_eq (i : Base.Port e) :
    (F).node (index e i) = Layout.port e i :=
  congrArg _ ((index e).symm_apply_apply i)

lemma echo {i j h l x} (hx : (A).Echo i j h l x) :
    (F).Echo (index e (.inl i)) j h l x := by
  unfold Fleet.Echo at *
  refine ⟨⟨hx.small, ?_, ?_⟩, ?_⟩
  · rw [Fleet.sky, node_eq]; exact hx.through
  · rw [Fleet.sky, node_eq]; exact hx.side
  · rw [Fleet.place, Fleet.fly, Fleet.sky, node_eq]; exact hx.eq

lemma diamond {i x} (hx : x ∈ (A).diamond i (A).maxT) :
    x ∈ (F).diamond (index e (.inl i)) (F).maxT := by
  rw [Fleet.diamond, Fleet.chart, node_eq]
  exact hx

variable {i : Pole.Passive e.n} {h : Half} {l : Label} {x : V 4}
local notation "J" => index e (Sum.inr i)
local notation "z" => Layout.spot e i

lemma sky_zero : (F).sky J 0 = z := by
  rw [Fleet.sky, node_eq]; rfl

variable (r : Open e k)
include r

lemma good : (Layout.extra e i).Good (S).i := by
  rw [Layout.extra, ← node_eq (k := k)]
  exact r.route.ok.good J

lemma spray : Spray e.farm (cap false) S ((F).sky J) 0 :=
  r.route.at_label J r.route.ok.zero_label

lemma nav : Nav e.farm (cap false) S z := by
  rw [← sky_zero (k := k)]
  exact r.spray.toNav

lemma strict : radius (z).1 < e.farm.rho := by
  rw [← sky_zero (k := k)]
  exact r.spray.strict

/-- Away even from all closed active collisions and lanes. -/
def Clear (e : Env) (x : V 4) :=
  x ∉ closure ((Layout.fleet e).collision ∪ (Layout.fleet e).lanes)

omit r [Layout] in
lemma ne {a} : J ≠ index e (.inl a) :=
  fun h => by cases (index e).injective h

lemma dia_clear (hx : x ∈ (F).diamond J (F).maxT) : Clear e x := by
  rw [Clear, mem_closure_iff_frequently, not_frequently]
  filter_upwards [(r.route.ok.diamond_open J le_rfl).mem_nhds hx] with y hy
  rintro (⟨_, _, hh⟩|⟨_, _, _, _, hh⟩)
  · have hy' : y - (F).step 0 ∈ (F).diamond J (F).maxT := by
      rw [Fleet.step_zero, sub_zero]; exact hy
    exact ne (r.route.ok.diamond_unique hy' (diamond hh)).1
  · exact ne (r.route.own (echo hh) hy).1.symm

variable [LensAPI]

lemma on_clear (hx : (F).On J h l x) : Clear e x := by
  rw [Clear, mem_closure_iff_frequently, not_frequently]
  filter_upwards [r.route.full.near_on hx] with y hy
  rintro (⟨_, m, hh⟩|⟨_, _, _, _, hh⟩)
  · have h := hy.add (-m)
    rw [Fleet.step_neg, ← sub_eq_add_neg] at h
    exact ne (r.route.own h (diamond hh)).1
  · exact ne (r.route.unique hy.echo (echo hh)).1

lemma via_clear (hl : l ∈ (F).labels) (hx : Via (S).i chamber ((F).sky J l) x) :
    Clear e x := by
  by_cases ht : x 0 = ((F).sky J l).t
  · apply r.dia_clear (i := i)
    have self (u : Sky) : atTime (S).i u u.t = u.1 := by
      simp only [atTime, event, ray_self, Sky.phase, Sky.t, tx_sp]
    rw [← at_via hx, ht, self]
    exact ⟨tx l.1 0, by simpa [dia] using! r.route.ok.label_time hl, (F).chart_center ..⟩
  · obtain ⟨_, h⟩ := Fleet.exists_pass hl hx.through ht
    exact r.on_clear ⟨h, at_via hx⟩

lemma center_clear (hx : Via (S).i chamber z x) : Clear e x :=
  r.via_clear (i := i) r.route.ok.zero_label (by rw [sky_zero]; exact hx)

/-! ## Inner seats -/

variable [Plan] [Fill.Rim] [Cusp.Engine] [Gear.Climate] [MoldAPI] [Tracks] [RegularityAPI]
local notation "M" => Plan.mold e
variable (v : Vocal (Base.show0 e) (Base.show0 e).toTake (Plan.mold e))
include v

lemma ray_seat (hl : l ∈ (F).labels) (hx : Via (S).i chamber ((F).sky J l) x)
    (hgap : (S).sheet.gap x ≤ 0) :
    ∀ᶠ y in 𝓝 x, Layout.OpenSeat e y := by
  have clear := r.via_clear hl hx
  have hrad : radius x < 0.11 := (r.route.gap_small hgap).trans (by norm_num)
  have two : |(-2 : ℝ)| ≤ 2 := by norm_num
  have near (N : Mold) :
      ∀ᶠ y in 𝓝 x, N.Built (s).ref → y ∈ N.D (s).view (-2) (-2) := by
    by_cases hb : N.Built (s).ref
    · obtain ⟨_, _, fit⟩ := MoldAPI.fit hb
      have hx' : x ∈ N.D (s).view (-2) (-2) :=
        r.route.in_D hb (by norm_num) (by norm_num) hgap ((r.route.at_label J hl).misses_via hx)
      filter_upwards [(fit.roomy_D two two).isOpen.mem_nhds hx'] with y hy _ using hy
    · exact Eventually.of_forall fun _ h => (hb h).elim
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds clear, near M, near (Fill.rim e),
    (isOpen_lt cont_radius continuous_const).mem_nhds hrad]
    with y hy hD' hi (hr : radius y < 0.11)
  have hD := hD' v.built
  have big := (M).D_subset (c := (s).view) r.route.weights
    (u' := 2) (w' := 2) (abs_le.mp two).2 (abs_le.mp two).2 hD
  have ki : sp y ∈ Ha.ki := hr.le.trans (by norm_num)
  exact ⟨hD, hi, fun h => hy (closure_mono subset_union_right h),
    fun h => hy (closure_mono subset_union_left h), r.route.D_away v.built hD, hr,
    v.base_on.studio.good _ _ ki, v.west ki, v.sounds.away.std_contDiffAt big, v.smooth_i big⟩

lemma checked (hx : Check S z x) (hgap : (S).sheet.gap x ≤ 0) :
    Via (S).i chamber z x ∧ ∀ᶠ y in 𝓝 x, Layout.OpenSeat e y := by
  have h := r.nav.chamber_iff.mpr ⟨hx, (r.route.gap_small hgap).trans (by norm_num)⟩
  exact ⟨h, r.ray_seat (i := i) v r.route.ok.zero_label (by rw [sky_zero]; exact h) hgap⟩

/-! ## Through the infinite tail -/

lemma deep {u : Hy (V 4)} (hu : Deep (Layout.seatLabel e i).1 (unwind (s).toTake u)) :
    Ev (Layout.OpenSeat e u) := by
  let zero : Label := 0
  have hzero : zero ∈ (F).labels := r.route.ok.zero_label
  suffices Ev (Layout.OpenSeat e (rewind (s).toTake (unwind (s).toTake u))) from
    this.mono fun hu => by rwa [r.route.rewind_unwind] at hu
  refine (r.route.drift (r.spray (i := i))).onto (P := fun x => Layout.OpenSeat e (rewind (s).toTake x))
    ?_ ?_
  · intro y hy
    filter_upwards [(Route.deep_label hy).open (F).labels_open hzero,
      r.route.deep_earlier J (Fleet.tags_of hzero) hy] with _ yl earlier
    rw [arrival, r.route.rewind_unwind]
    have n := (r.route.at_label J yl).toNav
    have hx := n.past_via earlier.le
    exact (r.ray_seat v yl hx (n.gap_past (n.chamber_iff.mp hx).1 earlier.le).le).self_of_nhds
  · rw [arrival₀_initial, pageSpot, Ray.index, sky_zero]
    exact hu

lemma deep_sky {p : Hy Sky} (hp : Near (𝓝 z) p) {t : Hy ℝ}
    (ht : Near atBot t) (hle : Ev (t ≤ p.t)) :
    Ev (Layout.OpenSeat e (atTime (S).i p t)) := by
  have hl := hp.map_nhds (r.route.cd_address r.nav).continuousAt
  have m := r.route.compass.mark (r.nav (i := i))
  have b := r.route.glides m.label.pos m.angle_ne ht hl
  have hh : Near (𝓝 (Layout.seatLabel e i)) (Frame.comoving (s).rates (s).ref.s t
      (Frame.ofLabel (s).site.i (s).rates (s).ref.s t (address s p))) := by
    have small := r.route.pace_small ht
    simp only [pace_eq] at small
    exact hl.trans_dist (near_zero_iff.mpr (by
      simp only [dist_eq_norm']
      exact (Budget.bound_base.mp b.back_est.val).trans_strict small))
  refine r.deep (i := i) v ⟨ht, hh.fst.congr ?_⟩
  filter_upwards [hp.ev (r.nav.near r.strict), hle] with _ n le
  exact (r.route.sp_arrival (fun _ => p) (tx t 0) n le).symm

lemma near_sky :
    ∀ᶠ p : Sky in 𝓝 z, ∀ t ≤ p.t, Layout.OpenSeat e (atTime (S).i p t) := by
  refine eventually_iff_near.mpr fun p hp => ev_forall.mpr fun t => ev_imp.mpr fun le => ?_
  by_cases ht : Near atBot t
  · exact r.deep_sky v hp ht le
  obtain ⟨a, ha⟩ : ∃ a, ¬ Ev (t ≤ a) := not_forall.mp fun h => ht (tendsto_atBot.mpr h)
  obtain ⟨b, hb⟩ := exists_gt (z).t
  have bd : Ev (t ∈ Icc a b) := by
    filter_upwards [ev_not.mpr ha, le, (hp.fst.apply 0).ev (eventually_le_nhds hb)]
      with _ ha le hb using ⟨le_of_not_ge ha, le.trans hb⟩
  obtain ⟨t₀, -, nt⟩ := isCompact_Icc.exists_near bd
  have hlt := nt.le (hp.fst.apply 0) le
  have past := (r.nav (i := i)).vi.past hlt
  have h := via_at past
  exact ((hp.prodMk nt).map_nhds (cd_at past.lives).continuousAt).ev
    (r.checked v h (r.nav.gap_past h hlt).le).2

lemma deep_comoving [Frame.ComoveAPI] (t : Hy ℝ) (l : Hy Phase)
    (ht : Near atBot t) (hl : Near (𝓝 (Layout.seatLabel e i)) l) :
    Ev (Layout.OpenSeat e (tx t (Frame.ofComoving (s).rates (s).ref.s t l).1)) := by
  refine r.deep (i := i) v ⟨ht, hl.fst.congr (.of_forall fun [_] => ?_)⟩
  rw [sp_unwind_ray, r.route.aligned.motion.right]

/-! ## Through the crossing -/

theorem clearance [Frame.ComoveAPI] (face : ∀ t x, 0 < (S).sheet.facing t x) :
    Layout.Clearance e i (Layout.duration e i) := by
  apply Classical.epsilon_spec
  have n := r.nav (i := i)
  let stop (t : ℝ) := atTime (S).i z t
  let ok (t : ℝ) := Via (S).i chamber z (stop t) ∧ ∀ᶠ y in 𝓝 (stop t), Layout.OpenSeat e y
  obtain ⟨x, ⟨hx, hg⟩, uniq⟩ := n.vi.hit
  have start := n.vi.hit_future hx hg
  have past (t) (ht : t ≤ x 0) : ok t := by
    have h : Check S z (stop t) := by
      rcases le_total t (z).t with ht'|ht'
      · exact via_at (n.vi.past ht')
      · exact via_at (hx.through.sub (mem_uIcc.mpr (.inl ⟨ht', ht⟩)))
    exact r.checked v h (n.gap_before h hx ht hg.le)
  have near : ∀ᶠ t in 𝓝 (x 0), ok t := by
    obtain ⟨h, hs⟩ := past _ le_rfl
    filter_upwards [h.through.extend (open_chamber.interior_eq.symm ▸ h.mem),
      (cont_at h).eventually hs.eventually_nhds] with _ ht seat using ⟨via_at ht, seat⟩
  obtain ⟨a, b, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨t, ht, tb⟩ := exists_between hb
  have end_eq : (z).t + (t - (z).t) = t := add_sub_cancel ..
  have ok' (u) (hu : u ≤ t) : ok u :=
    (le_total u (x 0)).elim (past u) fun h => sub ⟨ha.trans_le h, hu.trans_lt tb⟩
  have m := r.route.compass.mark n
  refine ⟨t - (z).t, {
    node := r.good
    pos := sub_pos.mpr (start.trans ht)
    ne := n.beam.sight.ne
    gap := n.gap_launch
    exit := ?_
    lives := fun u hu => (ok' u (end_eq ▸ hu)).1.through.lives
    seat := fun u hu => (ok' u (end_eq ▸ hu)).2
    no_hit := (r.near_sky (i := i) v).mono fun _ h t ht => (h t ht).collision
    label := m.label
    angle := m.angle_ne
    deep := r.deep_comoving v
  }⟩
  rw [end_eq]
  have h := (n.chamber_iff.mp (ok' t le_rfl).1).1
  refine lt_of_le_of_ne ?_ ?_
  · exact n.sheet.nonneg_after face hx.through.lives h.through.lives ht.le
      (show 0 ≤ (S).sheet.gap (stop (x 0)) from
        (show stop (x 0) = x from at_via hx) ▸ hg.ge)
  · intro eq
    exact ht.ne (congrFun (uniq _ ⟨h, eq.symm⟩).symm 0)

end Open

theorem clearanceAPI
    [Stage] [Requested] [SiteCore] [SiteData] [StoryAPI] [HeaderFace]
    [RenderBaseAPI] [LensAPI] [SimulAPI]
    [Cusp.Engine] [Gear.Climate] [Tracks] [Wedge.StageAPI] [RegularityAPI]
    [Frame.ComoveAPI] [MoldAPI] [Keys] [Album.Base] [Plan] [Fill.Rim] [Plan.API] :
    Layout.ClearanceAPI where
  clearance he i := by
    obtain ⟨_, r⟩ := admission he
    have b := RenderBaseAPI.rendered he
    have p := Plan.good he
    exact r.clearance (b.vocal p.built p.clears) b.bare.story.posture.header.setting.facing

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Ray.Lounge.clearanceAPI

end Lounge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
