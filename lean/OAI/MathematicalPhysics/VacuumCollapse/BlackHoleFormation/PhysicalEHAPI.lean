module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSettling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalTrappedSphere
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Restored
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Cross

/-!
# Reaching the late horizon

Consequences in the auxiliary spacetime that we want to feed to
the final dichotomy. We prove here the main lemma concerning horizon
points **early** in the spacetime: existence of rays and, when the
singularity is exposed, access from every point to the late part of
the horizon. Further properties using the late cylinder are packaged
as consequences (`EH.API`, at the end), proved in `EH.Proof`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
open SmoothBranching

/-!
## Horizon rays

Completing the visible set in the collar by adding Scri makes it
the causal past of Scri there. Consequently every horizon point in
the physical interior lies on an endless ray in the horizon. We also
record some facts for inferring presence or absence of a black hole
from this horizon.
-/

section
namespace Attachment
open Set Filter Topology SmoothBranching.Lor Physical Physical.Area

variable {M N : Mfd 4} {g : Lor M} {R : Set M}

/-- Face along with its visible region. -/
@[expose] def lit (a : Attachment M N) := a.seen ∪ a.scri

namespace Signal
variable {a : Attachment M N} {x y : N} (s : a.Signal g R)
include s

lemma lit_subset : a.lit ⊆ a.D :=
  union_subset (Bridge.seen_subset.trans s.subset) sdiff_subset

variable [PathTheory]

lemma past_scri : a.h.past a.D a.scri = a.lit := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_cases hp : x ∈ a.P
    · exact .inl (s.seen_of_causal hp hy hxy)
    · exact .inr ⟨hxy.left_mem, hp⟩
  · rintro (⟨-, y, hy, h⟩ | h)
    · exact ⟨y, hy, h.causal s.continuous⟩
    · exact ⟨x, h, .refl h.1⟩

lemma past_lit : a.h.PastSet a.D a.lit :=
  s.past_scri ▸ pastSet_past ..

variable [PushAPI]

lemma scri_subset_closure : a.scri ⊆ closure a.seen := by
  intro x hx
  exact mem_closure_iff_frequently.mpr <|
    (s.outflow.frequent hx.1).mono fun _ hy => s.seen_of_chron hy hx

lemma closure_lit : closure a.lit = closure a.seen :=
  (closure_minimal (union_subset subset_closure s.scri_subset_closure)
    isClosed_closure).antisymm (closure_mono subset_union_left)

lemma not_lit (hx : x ∈ a.hor) : x ∉ a.lit :=
  fun h => (h.resolve_left (s.not_seen hx)).2 hx.2

lemma hor_iff : x ∈ a.hor ↔ x ∈ a.D ∧ x ∈ closure a.lit \ a.lit := by
  rw [s.closure_lit]
  constructor
  · exact fun hx => ⟨s.subset hx.2, frontier_subset_closure hx.1, s.not_lit hx⟩
  · rintro ⟨hx, hc, hn⟩
    refine ⟨s.open_seen.frontier_eq.symm ▸ ⟨hc, fun h => hn (.inl h)⟩, ?_⟩
    by_contra hp; exact hn (.inr ⟨hx, hp⟩)

lemma seen_of_chron_closure (hxy : a.h.Chron a.D x y) (hy : y ∈ closure a.seen) :
    x ∈ a.seen :=
  let ⟨_, hz, hxz⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (eventually_nhdsWithin_iff.mp (s.outflow.eventually_right hxy))).exists
  s.past_seen ((hxz (s.subset hz.1)).causal s.continuous) hz

lemma past_closure_seen : a.h.PastSet a.D (closure a.seen) :=
  fun _ _ hxy hy => mem_closure_iff_frequently.mpr <|
    (s.outflow.frequent hxy.left_mem).mono fun _ hz =>
      s.seen_of_chron_closure (s.outflow.pushUp.left hz hxy) hy

/-- A causal successor in the closure of visibility is again on the horizon. -/
lemma successor (hx : x ∈ a.hor) (hxy : a.h.Causal a.D x y)
    (hy : y ∈ closure a.seen) : y ∈ a.hor :=
  s.hor_iff.mpr ⟨hxy.right_mem, s.closure_lit.symm ▸ hy,
    fun hy' => s.not_lit hx (s.past_lit hxy hy')⟩

lemma not_chron (hx : x ∈ a.hor) (hy : y ∈ a.hor) : ¬ a.h.Chron a.D x y :=
  fun hxy => s.not_seen hx (s.seen_of_chron_closure hxy (frontier_subset_closure hy.1))

lemma visible_of_no_hor (conn : IsPreconnected R) (hn : ¬ a.hor.Nonempty) :
    R ⊆ a.visible := by
  obtain ⟨x, hx⟩ := s.frame.connected.nonempty
  obtain ⟨y, hy⟩ := (mem_closure_iff_frequently.mp (s.scri_subset_closure hx)).exists
  have hv : a.map y ∈ a.visible := ⟨y, hy, rfl⟩
  intro z hz
  by_contra hnz
  have cover : R ⊆ closure a.visible ∪ a.visibleᶜ :=
    fun _ _ => (em _).imp (fun h => subset_closure h) id
  obtain ⟨w, hw, hc⟩ := isPreconnected_closed_iff.mp conn _ _
    isClosed_closure s.open_visible.isClosed_compl cover
    ⟨_, s.visible_subset hv, subset_closure hv⟩ ⟨_, hz, hnz⟩
  have hw' : w ∈ a.horizon R := ⟨s.open_visible.frontier_eq.symm ▸ hc, hw⟩
  obtain ⟨u, hu, -⟩ := s.image_hor.symm ▸ hw'
  exact hn ⟨u, hu⟩

lemma black_of_hor (hh : a.hor.Nonempty) : (interior (a.black R)).Nonempty := by
  obtain ⟨x, hx⟩ := hh
  have hr := s.iso.mapsTo hx.2
  have hg := s.spacetime.toGoodOn
  have ho := s.spacetime.isOpen
  obtain ⟨y, hy⟩ := (hg.frequent_chron (ho.mem_nhds hr)).1.exists
  refine ⟨y, mem_interior_iff_mem_nhds.mpr (mem_of_superset (hy.eventually_right hg ho) ?_)⟩
  intro z hz
  exact ⟨hz.right_mem, fun hv => s.not_seen hx
    ((s.map_visible hx.2).mp (s.past_visible (hz.causal hg) hv))⟩

variable [LimitAPI]

lemma ray_hor (hx : x ∈ a.hor) :
    ∃ q, a.h.Ray a.D q ∧ q 0 = x ∧ MapsTo q (Ici 0) a.hor := by
  obtain ⟨hd, hc⟩ := s.hor_iff.mp hx
  have hcl : closure a.scri ∩ a.D ⊆ a.scri :=
    fun _ h => ⟨h.2, closure_minimal (sdiff_subset_compl _ _) s.regular.isOpen.isClosed_compl h.1⟩
  obtain ⟨q, hq, e, m⟩ :=
    EH.ray s.continuous s.outflow.locallyClosed hcl s.past_scri hd hc
  exact ⟨q, hq, e, fun _ ht => s.hor_iff.mpr ⟨hq.mapsTo ht, m ht⟩⟩

lemma horizonW (compact : ∀ S, Slice g R S → IsCompact (S ∩ a.horizon R)) :
    HorizonW g R (a.horizon R) where
  compact := compact
  subset := inter_subset_right
  closed := fun _ h => ⟨closure_minimal inter_subset_left isClosed_frontier h.1, h.2⟩
  achronal := by
    rw [← s.image_hor]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact s.not_chron hx hy ((s.map_chron s.spacetime.toGoodOn hx.2 hy.2).mp h)
  more := by
    rw [← s.image_hor]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, rfl, m⟩ := s.ray_hor hx
    have h : ∃ t, 0 ≤ t ∧ q 0 ≠ q t := by
      by_contra! e
      exact hq.future _ (s.subset hx.2)
        (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono e))
    obtain ⟨t, ht, hn⟩ := h
    have hy := m ht
    exact ⟨_, ⟨q t, hy, rfl⟩, fun eq => hn (s.iso.injOn hx.2 hy.2 eq),
      (s.map_causal hx.2 hy.2).mpr (hq.causal le_rfl ht)⟩

end Signal
end Attachment
end

/-!
## Arrival at the late cylinder

A horizon ray cannot hit a regular deleted point (`no_finish`),
by the corner argument in `funnel`. Consequently the only issue
with following it up to strictly positive cylinder times would be
that it escapes towards the singularity. This can't happen in the
regime where the singularity is exposed (`reach`). (For the other
regime we will instead use compactness of horizon cuts.)
-/

section
namespace Physical.EH
open Set Filter Topology SmoothBranching.Lor

variable {S : Scene} (d : Deck S) (p : Place S.N) (f : News)

/-- Scene with retention, emission and signaling data. -/
structure Base : Prop where
  state : S.Restored p f
  em : Emission S.g S.R S.a S.γ
  signal : (d.sky p).Signal p.g univ

/-- A horizon ray, endless in the completed retained spacetime. -/
structure Ruling (q : ℝ → S.N) : Prop where
  ray : S.h.Ray S.D q
  hor : MapsTo q (Ici 0) (d.sky p).hor

/-- Tip rays are visible. -/
@[expose] def Exposed : Prop :=
  ∀ q, S.IsTip q → q 0 ∈ S.R → q 0 ∈ (d.sky p).seen

variable {d p f}

namespace Base
variable (h : Base d p f)
variable [PathTheory] [PushAPI] [LimitAPI]
variable {q : ℝ → S.N}
include h

lemma ruling {x} (hx : x ∈ (d.sky p).hor) : ∃ q, Ruling d p q ∧ q 0 = x :=
  let ⟨q, r, e, m⟩ := h.signal.ray_hor hx; ⟨q, ⟨r, m⟩, e⟩

variable [GeoAPI] [NormalAPI] [KAPI]

lemma no_finish (hq : Ruling d p q) {z} (hz : z ∈ S.A ∩ S.W) :
    ¬ Tendsto q atTop (𝓝 z) := by
  intro e
  have sh := h.state.toShape
  have s := h.signal
  have hzv : z ∈ closure (d.sky p).lit :=
    isClosed_closure.mem_of_tendsto e ((eventually_ge_atTop 0).mono fun _ ht =>
      (s.hor_iff.mp (hq.hor ht)).2.1)
  have past : S.h.PastSet S.A (d.sky p).lit :=
    fun _ _ hxy hy => s.past_lit (sh.pastD.causal hxy (s.lit_subset hy)) hy
  have escape (x) (hx : x ∈ (d.sky p).lit) :
      ∃ y ∈ (d.sky p).lit \ (S.A ∩ S.W), S.h.Causal S.A x y := by
    obtain ⟨y, hy, hxy⟩ := s.past_scri.symm ▸ hx
    exact ⟨y, ⟨.inr hy, fun hw => hy.2 ⟨hy.1, hw.2⟩⟩, hxy.mono sh.DA⟩
  obtain ⟨C, hC⟩ := exists_gt (S.g.kretsch z)
  have nbr : {x | S.g.kretsch x < C} ∈ 𝓝 z :=
    KAPI.kretsch_continuousAt (sh.regular.of_le (by decide)) hz (gt_mem_nhds hC)
  obtain ⟨K, hc, hk, funnel_to⟩ :=
    funnel sh.regular_h inter_subset_left sh.pastD past s.lit_subset escape
      hq.ray.causalOn (fun _ ht => ⟨hq.ray.mapsTo ht, s.not_lit (hq.hor ht)⟩)
      hz hzv e nbr
  obtain ⟨y, hy, hyz⟩ := sh.reaches_frontier
    ⟨⟨closure_mono s.lit_subset hzv, hz.1⟩, fun hd => hq.ray.future z hd e⟩
  obtain ⟨B, hb⟩ := h.state.bound_past hc hk
  obtain ⟨t, ht', ht⟩ := ((h.em.high true (max B C)).and_eventually
    (Ioo_mem_nhdsLT (sh.a_neg true))).exists
  have he := sh.emit_mem true ht
  obtain ⟨w, hw, hew⟩ := funnel_to (S.emit true t)
    (not_lt.mpr ((le_max_right B C).trans ht'.le))
    (((h.state.reaches true t ht y hy).causal sh.goodOn).trans hyz)
  have low := hb _ ⟨he.1.1, he.2⟩ ⟨w, hw, sh.pastD.causal hew (hk hw)⟩
  exact ht'.not_ge ((le_abs_self _).trans (low.trans (le_max_left ..)))

lemma enters (hv : Exposed d p) (hq : Ruling d p q) : ∃ t ≥ 0, q t ∉ S.E := by
  by_contra! he
  have m : MapsTo q (Ici 0) S.E0 :=
    fun t ht => (S.D_early (he t ht)).mp (hq.ray.mapsTo ht)
  have h0 := hq.hor self_mem_Ici
  apply h.signal.not_seen h0
  refine hv q ⟨hq.ray.mono S.E0D m, ?_⟩ h0.2
  intro x hx e
  have hc : x ∈ S.CH :=
    ⟨⟨mem_closure_of_tendsto e ((eventually_ge_atTop 0).mono fun _ ht => m ht), hx⟩,
      fun hd => hq.ray.future x (S.E0D hd) e⟩
  exact h.no_finish hq ⟨S.EA hx, h.state.physical hc⟩ e

lemma reach (hv : Exposed d p) {x} (hx : x ∈ (d.sky p).hor) :
    ∃ y ∈ (d.sky p).hor \ S.E, S.h.Causal S.D x y := by
  obtain ⟨q, hq, rfl⟩ := h.ruling hx
  obtain ⟨t, ht, hn⟩ := h.enters hv hq
  exact ⟨_, ⟨hq.hor ht, hn⟩, hq.ray.causal le_rfl ht⟩

end Base

end Physical.EH
end

/-!
## Consequences of the late cylinder analysis

See also `EH.Base.reach` for access to the late horizon in the short phase.
Provider in `EH.Proof`.
-/

namespace Physical.EH
open Set Area

structure Consequences {S : Scene} (D : Deck S) (p : Place S.N) (b C : ℝ) : Prop where
  account : b < C → (D.sky p).Account S.scri
  incomplete : b < C → D.Away S.R → ∀ w, p.g.UnitTime w → BddAbove (p.g.life univ w)
  black : C ≤ b → (D.sky p).hor.Nonempty
  late : C ≤ b → ∃ L a,
    Settling L a p.g univ (D.sky p) (b = C) ∧
    Horizon p.g univ ((D.sky p).horizon univ) ∧
    Late p.g univ ((D.sky p).horizon univ) (kerrCut L a)
  trapped : C < b → ∃ i, TrappedSphere p.g univ i ∧ range i ⊆ p.e '' S.R

class API : Prop where
  consequences : ∃ U ∈ Backdrop.spinning, ∀ {S : Scene} {D : Deck S} {p : Place S.N}
    {d : Backdrop} {b B C : ℝ} {f : News},
    d ∈ U → D.m = d.cyl.g → d.Phase D.f b B C → D.Ok →
    S.Restored p f → Emission S.g S.R S.a S.γ → D.Proper p → D.Sight p d b C →
    Consequences D p b C

end Physical.EH

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
