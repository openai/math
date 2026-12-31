module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossTall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Through PEC and back

We set up the passage from geometric regular solutions to raw CEFE,
through the boundary condition, and back again. The lift in stripped
gauge has a crucial property (via Cartan slice reconstruction): the
spatial fields on the bottom are uniquely prescribed by the physical
slice data.

In particular, formal compatibility is enough to read off a genuine
solution with the right data. Lift, solve PEC (corner compatibility from
the formal lift), impose the initial constraints by subsidiary propagation,
read off a geometric solution; the selector identity on spatial fields
takes care of the data, and the plate tracks the marking.

We also get geometric adhesion: uniqueness up to a local isometry
extending through the wall with marking. Compare PEC solutions in one
gauge after recoloring. Besides the wellposedness theory unique on
drained sets, we need a rigidity calculation: on the rim, the
lift of the marking to an isometry of tractor spaces (Nick) must be
the same in both solutions. The corresponding stability is useful in
the evolution with perturbations.

See ADf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Sweep Wall Cartan CEFE _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Sweep.Gauge

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Raw solutions -/

/-- A raw solution patch. -/
structure Fired (B : Plate) (u : V 4 → Raw) (k : ℕ∞ω) (U : Set (V 4)) : Prop where
  low : 3 ≤ k
  high : k ≤ ∞
  tube : RelOpen U tube
  sat : ∀ p ∈ U, B.Sat .unit k u p
  pos : ∀ p ∈ interior U, 0 < (u p).I.Ω

variable {B : Plate} {u : V 4 → Raw} {k : ℕ∞ω} {U : Set (V 4)}
  {W : Wall (flat 4)} {p : V 4} {x : V 3}

lemma raw_floor [InitialAPI] [SurfaceAPI] [SecondAPI]
    (hs : B.Sat .unit k u (tx 0 x)) (hk : 1 ≤ k)
    (ht : ∀ᶠ q in 𝓝 (tx 0 x), Tall (W.h.cone q))
    (ho : ∀ᶠ q in 𝓝 (tx 0 x), 0 < W.Ω q)
    (he : ∀ᶠ q in 𝓝 (tx 0 x), (u q).metric = W.h.mat q ∧ (u q).I.Ω = W.Ω q) :
    W.floorData x = selector (cutSp u 0) x := by
  have hu := (hs.reg.self_of_nhds.of_le hk).differentiableAt one_ne_zero
  rw [selector_cut hu hs.exact_eq hs.thread.toTimeFrame (by
    rw [he.self_of_nhds.2]
    exact ho.self_of_nhds.ne')]
  apply floor_read ht
  filter_upwards [ho, he] with p ho he
  change (W.g.cone p).g = _
  rw [g_cone ho, Cone.scale_g, Cap.physical, inv_pow]
  change (_ : ℝ) • W.h.mat p = ((u p).I.Ω ^ 2)⁻¹ • (u p).metric
  rw [he.1, he.2]

lemma tall_of_thread {v : Raw} (h : Thread v.cof 0) : Tall (Cone.ofSlice v.metric) :=
  Tall.of_upright ⟨h.sliced, (h.thread_iff _).mp h, by simp⟩

namespace Fired

variable (h : Fired B u k U)
include h

lemma rel : RelOpen U Drum.unit.tube := tall_tube.symm ▸ h.tube

lemma restrict {D} (hs : D ⊆ U) (hd : RelOpen D ADS.tube) : Fired B u k D :=
  ⟨h.low, h.high, hd, fun p hp => h.sat p (hs hp),
    fun p hp => h.pos p (interior_mono hs hp)⟩

variable [PlateAPI]

lemma marked : (B.marked u).Local k U :=
  recover_local h.low h.high h.rel h.sat h.pos

lemma pane (hi : InjOn (B.marked u).mark ((B.marked u).face U)) :
    (B.marked u).Pane k U :=
  (pane_iff_tall ⟨h.marked, hi⟩ h.tube).mpr fun p hp => tall_of_thread (h.sat p hp).thread

omit [PlateAPI] in
lemma floor [InitialAPI] [SurfaceAPI] [SecondAPI] (hm : tx 0 x ∈ interior U) :
    (B.marked u).floorData x = selector (cutSp u 0) x :=
  raw_floor (h.sat _ (interior_subset hm)) ((by decide : (1:ℕ∞ω) ≤ 3).trans h.low)
    ((show ∀ᶠ q in 𝓝 (tx 0 x), q ∈ U from mem_interior_iff_mem_nhds.mp hm).mono
      fun q hq => tall_of_thread (h.sat q hq).thread)
    ((eventually_mem_set.mpr (isOpen_interior.mem_nhds hm)).mono h.pos)
    (.of_forall fun _ => ⟨rfl,rfl⟩)

lemma sol (hp : p ∈ U) :
    (B.problem .unit).Sol .unit (writeState u) p :=
  (sol_writeState ((by decide : (2:ℕ∞ω) ≤ 3).trans h.low)
    (h.rel.subset hp) ((eventually_mem_set.mpr (h.rel.mem p hp)).mono h.sat)).1

end Fired

/-! ## Realization -/

lemma collect {X : Type} [TopologicalSpace X] {S K : Set X} {P : X → Prop}
    (hs : K ⊆ S)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[S] x, P y) :
    ∃ U, RelOpen U S ∧ K ⊆ U ∧ ∀ x ∈ U, P x := by
  refine ⟨{x ∈ S | ∀ᶠ y in 𝓝[S] x, P y}, ⟨fun _ hx => hx.1,
    fun x hx => inter_mem self_mem_nhdsWithin (eventually_eventually_nhdsWithin.mpr hx.2)⟩,
    fun x hx => ⟨hs hx, h x hx⟩, fun x hx => hx.2.self_of_nhdsWithin hx.1⟩

lemma sheet_drain {g : Lor (flat 4)} : Drained .unit g sheet :=
  drained_of_zero isCompact_sheet (tall_tube.symm ▸ sheet_subset_tube) fun _ hp =>
    (gloss_sheet.mp hp).1

lemma base_sheet (hx : x ∈ Drum.unit.base) : tx 0 x ∈ sheet :=
  ⟨x, tall_base ▸ hx, rfl⟩

lemma cd_sat_omega (h : B.Sat .unit k u p) :
    ContDiffAt ℝ k (fun p => (u p).I.Ω) p :=
  cd_rawIΩ h.reg.self_of_nhds

lemma vanishes [PlateAPI] (h : ∀ᶠ q in 𝓝[tube] p, B.Sat .unit k u q) :
    ∀ᶠ q in 𝓝 p, defZ q = 0 → (u q).I.Ω = 0 :=
  (eventually_nhdsWithin_iff.mp h).mono fun _ h hz =>
    zero_on_wall (h (defZ_nonneg.mp hz.ge)) (tall_wall.mpr hz)

/-- Recover the right side of the defining function from the bottom. -/
private lemma from_sheet [PlateAPI]
    (h : ∀ p ∈ sheet, ∀ᶠ q in 𝓝[tube] p, B.Sat .unit ∞ u q)
    (e : ∀ p ∈ sheet, (u p).I.Ω = defZ p) :
    ∃ U, sheet ⊆ U ∧ Fired B u ∞ U := by
  let Ω := fun q => (u q).I.Ω
  have hp : ∀ p ∈ sheet, ∀ᶠ q in 𝓝[tube] p, 0 < defZ q → 0 < Ω q := by
    intro p hp
    have hs := h p hp
    have hz := vanishes hs
    have hw := hs.self_of_nhdsWithin (sheet_subset_tube hp)
    have hr : ContinuousAt (ratioZ Ω) p :=
      (cd_ratioZ (k := ∞) le_rfl (cd_sat_omega hw) hz).continuousAt
    have he : ratioZ Ω p = 1 := by
      rcases hp with ⟨x,hx,rfl⟩
      have hf := mem_closure_iff_frequently.mp (closure_interior_disk.symm ▸ hx)
      apply tendsto_nhds_unique_of_frequently_eq
        (hr.comp (continuousAt_const.tx continuousAt_id)) tendsto_const_nhds
      refine hf.mono fun y hy => mul_right_cancel₀
        (defZ_pos (p := tx 0 y) |>.mpr (by simpa using hy)).ne' ?_
      have hy' : tx 0 y ∈ sheet := ⟨y, interior_subset hy, rfl⟩
      simpa [Ω, e _ hy'] using (ratioZ_mul (Ω := Ω) ((vanishes (h _ hy')).self_of_nhds)).symm
    apply nhdsWithin_le_nhds
    filter_upwards [hz, hr.eventually (lt_mem_nhds (show 0 < ratioZ Ω p by rw [he]; exact one_pos))]
      with q hz hp hq
    rw [ratioZ_mul (Ω := Ω) hz]
    exact mul_pos hp hq
  obtain ⟨U,hu,sub,h⟩ := collect sheet_subset_tube (fun p hmem => (h p hmem).and (hp p hmem))
  exact ⟨U, sub, by decide, le_rfl, hu, fun p hp => (h p hp).1,
    fun p hp => (h p (interior_subset hp)).2 ((inner_defZ hu).mp hp).2⟩

lemma write_thread (h : B.Sat .unit k u p) :
    Thread ((writeState u p).cof (B.a p)) 0 := by
  rw [writeState, ← h.temporal, stateOf_spatial_cof]
  exact h.thread

/-- Solve PEC using the Sat jets along the sheet as data. -/
private lemma solve_sheet [PlateAPI] [StateAPI] [WP] [Propagation]
    (h : ∀ x ∈ Drum.unit.base,
      (∀ᶠ p in 𝓝[Drum.unit.tube] (tx 0 x), B.Valid .unit ∞ p) ∧ B.Sat .unit ∞ u (tx 0 x))
    (hc : ∀ x ∈ Drum.unit.rim, (B.problem .unit).Corner .unit (writeState u ∘ tx 0) x)
    (e : ∀ p ∈ sheet, (u p).I.Ω = defZ p) :
    ∃ U v, sheet ⊆ U ∧ Fired B v ∞ U ∧ EqOn v u sheet := by
  let P := B.problem .unit
  let b := writeState u ∘ tx 0
  have hb (x) (hx : x ∈ Drum.unit.base) : SmoothNear b x := by
    have hs := (h x hx).2
    have hw := reg_writeState hs.reg hs.thread.toTimeFrame
    have ht : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) := contDiff_const.tx contDiff_id
    filter_upwards [ht.continuous.continuousAt.eventually hw] with y hy
    exact hy.comp y ht.contDiffAt
  obtain ⟨w, hw⟩ := WP.germ (P := P) (tall_base.symm ▸ isCompact_disk) Subset.rfl
    (fun x hx => (h x hx).1.mono fun _ hv => ⟨nice_problem hv, hv.reg⟩)
    hb (fun x hx => write_thread (h x hx).2)
    (fun _ _ => eventually_mem_nhdsWithin.mono hc)
  have hi (x) (hx : x ∈ Drum.unit.base) : P.Initial b 1 x := by
    have hs := (h x hx).2
    exact initial_writeState hs.exact_eq hs.thread.toTimeFrame rfl
      (hs.reg.self_of_nhds.differentiableAt (by decide)) rfl
  have hf : ∀ p ∈ sheet, ∀ᶠ q in 𝓝[Drum.unit.tube] p, P.Full w 1 q := by
    apply Propagation.full (b := b) rfl one_ne_zero sheet_drain.toEmpty
    · rintro _ ⟨x,hx,rfl⟩
      exact (hw x (tall_base.symm ▸ hx)).1.mono fun p hp => ⟨hp.1, rfl⟩
    · intro x hx
      refine eventually_mem_nhdsWithin.mono fun y hy => ?_
      exact ⟨(show ContDiffAt ℝ ∞ b y from
        mem_of_mem_nhds (hb y hy)).of_le (by decide),
        (hw y hy).2.self_of_nhdsWithin hy, hi y hy⟩
    · exact fun _ hp => hp.elim
  have he : EqOn (P.raw w) u sheet := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← tall_base] at hx
    rw [Problem.raw, (hw x hx).2.self_of_nhdsWithin hx]
    exact raw_writeState (h x hx).2
  obtain ⟨U, sub, hf⟩ := from_sheet (B := B) (u := P.raw w) (by
      rintro p hp; rw [← tall_tube]; have hf := hf p hp
      obtain ⟨x,hx,rfl⟩ := hp
      rw [← tall_base] at hx
      filter_upwards [hf, (hw x hx).1, (h x hx).1] with p hf hw hv
      exact sat_of_full hv hw.2 hw.1 hf)
    (fun p hp => by rw [he hp]; exact e p hp)
  exact ⟨U, _, sub, hf, he⟩

lemma lamp_face (h : W.Basic k U) (hu : RelOpen U tube) :
    W.face U = U ∩ Drum.unit.wall := by
  rw [h.face_eq]
  ext p
  change (p ∈ U ∧ p ∉ interior U) ↔ p ∈ U ∧ p ∈ Drum.unit.wall
  apply and_congr_right
  intro hp
  rw [tall_wall, inner_defZ hu, and_iff_right hp, not_lt]
  exact ⟨fun he => le_antisymm he (defZ_nonneg.mpr (hu.subset hp)), Eq.le⟩

lemma Fired.tag [PlateAPI] (h : Fired B u k U)
    (hp : p ∈ (B.marked u).face U) :
    p ∈ Drum.unit.wall ∧ cylMap ((B.marked u).mark p) = B.z p := by
  rw [lamp_face h.marked.toBasic h.tube] at hp
  exact ⟨hp.2, tag_marked (h.sat p hp.1).valid hp.2 u⟩

private lemma realize_sheet [SheetAPI] [LiftAPI] [FormalAPI] [PlateAPI] [StateAPI]
    [WP] [Propagation] [PaneAPI] [CurvatureAPI]
    [InitialAPI] [SurfaceAPI] [SecondAPI]
    {a : Rep} (ha : a.Compatible)
    (hw : Sheet .unit a.wall ∞ U) (sub : sheet ⊆ U) :
    ∃ b : Rep, b.Germ ∧ b.data = a.data := by
  let u := wallLift false a.wall 0
  have hl {p} (hp : p ∈ U) : Lifted a a.wall.Ω u p :=
    lifted false ((sheetLiftAt hw hp contDiffAt_const).of_le (by decide))
  obtain ⟨B, hz, hs, hc⟩ := formalLift false hw (tall_base.symm ▸ sub)
    (by rw [tall_base]; exact ha.formal)
  obtain ⟨D,v,sub',hf,e⟩ := solve_sheet hs hc (fun _ hp => (hl (sub hp)).scale)
  let T := B.marked v
  have hm {p} (hp : p ∈ T.face D) :
      T.mark p = a.wall.mark p ∧ cylMap (T.mark p) = p := by
    obtain ⟨hm,he⟩ := hf.tag hp
    rw [hz, tag, Drum.retract_eq hm] at he
    exact ⟨injective_cylMap he, he.trans (a.cylMap_mark (tall_wall.mp hm))⟩
  have hT : T.Pane ∞ D :=
    hf.pane fun _ hx _ hy h => (hm hx).2.symm.trans ((congrArg cylMap h).trans (hm hy).2)
  let b : Rep := (T.refinish (fun _ => 1) defZ a.wall.mark).h.mat
  have hg : T.GaugeChange b.wall ∞ D :=
    hT.refinish_gauge (k := ∞) (fun _ _ => Ratio.unit) (fun _ hp => (hm hp).1.symm)
  refine ⟨b, (hg.pane hT).germ sub', tall_data_floor.mpr fun x hx => ?_⟩
  have hp : tx 0 x ∈ sheet := ⟨x, interior_subset hx, rfl⟩
  have hi : tx 0 x ∈ interior D := hT.inner hx (sub' hp)
  rw [hg.floor hT.toBasic hi, hf.floor hi]
  have hu : selector (cutSp v 0) x = selector (cutSp u 0) x :=
    selector_congr ((show ∀ᶠ y in 𝓝 x, y ∈ disk from mem_interior_iff_mem_nhds.mp hx).mono
      fun y hy => congrArg Raw.spatial (e ⟨y,hy,rfl⟩))
  rw [hu]
  symm
  have hU : tx 0 x ∈ interior U :=
    hw.dirichlet.toBasic.interior_iff.mpr
      ⟨sub hp, defZ_pos.mpr (by simpa using hx)⟩
  have hmem : ∀ᶠ q in 𝓝 (tx 0 x), q ∈ U := mem_interior_iff_mem_nhds.mp hU
  apply raw_floor (hs x (tall_base.symm ▸ interior_subset hx)).2 (by decide)
  · exact hmem.mono fun q hq =>
      Tall.of_sliced (hw.dirichlet.toBasic.good hq) (hw.sliced q hq) (hw.time q hq)
  · filter_upwards [isOpen_interior.mem_nhds hU] with q hq using hw.dirichlet.toBasic.pos hq
  · exact hmem.mono fun q hq => ⟨(hl hq).metric, (hl hq).scale⟩

theorem compatibleAPI [SheetAPI] [LiftAPI] [FormalAPI] [PlateAPI] [StateAPI]
    [WP] [Propagation] [PaneAPI] [CurvatureAPI]
    [InitialAPI] [SurfaceAPI] [SecondAPI] : CompatibleAPI where
  realize {a} ha := by
    obtain ⟨U, sub, h⟩ := ha.regular
    have ho := h.toBasic.tall_region
    apply realize_sheet ha ⟨h.mono ho, tall_tube.symm ▸ ho.trans (a.open_iff.mp h.isOpen),
        fun _ hp => hp.2.time, fun _ hp => hp.2.sliced⟩
    exact ha.tall h.toBasic sub

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.compatibleAPI

/-! ## Stripped display -/

def glass (W : Wall (flat 4)) : V 4 → Raw :=
  wallLift true W.stripped 0

def plate (W : Wall (flat 4)) : Plate :=
  liftPlate .unit true W.stripped 0

def reflector (W : Wall (flat 4)) : Wall (flat 4) :=
  (plate W).marked (glass W)

lemma plate_z : (plate W).z = tag .unit W := rfl
lemma plate_a : (plate W).a p = (glass W p).A 0 := rfl

abbrev footRaw (W : Wall (flat 4)) := cutSp (glass W) 0

abbrev footLift (d : Data) := spLift (defZ ∘ tx 0) d

/-- A pane displayed as raw solution. Spatial fields have the canonical form. -/
structure Display (W : Wall (flat 4)) (k : ℕ∞ω) (U : Set (V 4)) : Prop
    extends Fired (plate W) (glass W) k U where
  paneW : W.Pane k U
  gauge : W.GaugeChange (reflector W) k U
  ambient (p : V 4) : p ∈ U → ∀ᶠ q in 𝓝 p,
    (glass W q).metric = W.stripped.h.mat q ∧ (glass W q).I.Ω = defZ q
  foot : ∀ x ∈ interior disk, tx 0 x ∈ U → footRaw W x = footLift W.floorData x

open Ultra

class DisplayAPI : Prop where
  display {W : Wall (flat 4)} {k U} (h : W.Pane (k+9) U) (low : 3 ≤ k) : Display W k U
  base_jet {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))} {p n}
      (h : BootChange (n+4) S S') (hp : p ∈ sheet) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => glass (@S' z.1)) Prod.snd (glass S) p

private lemma pane_display [SheetAPI] [LiftAPI] [PlateAPI] [PaneAPI] [CurvatureAPI]
    [SurfaceAPI] [SecondAPI] [LiftSliceAPI]
    (h : W.Pane (k+9) U) (low : 3 ≤ k) : Display W k U := by
  rw [show k + 9 = k + 8 + 1 by rw [add_assoc]; rfl] at h
  have two := (by decide : (2:ℕ∞ω) ≤ 3).trans low
  have hk : k + 1 ≤ k + 8 + 1 := add_le_add_left le_self_add 1
  have hw := h.downgrade two (le_self_add.trans hk)
  have s := h.stripped (two.trans le_self_add)
  have g := (h.downgrade (two.trans le_self_add) hk).stripped_gauge
  have hs : Sheet .unit W.stripped (k+8) U :=
    ⟨s.toDirichlet, tall_tube.symm ▸ s.tube, s.time, fun _ => s.sliced⟩
  have ha (p) (hp : p ∈ U) :=
    sheetLiftAt hs hp (s := 0) contDiffAt_const
  have he p (hp : p ∈ U) : ∀ᶠ q in 𝓝 p,
      (glass W q).metric = W.stripped.h.mat q ∧ (glass W q).I.Ω = defZ q := by
    filter_upwards [((ha p hp).of_le (low.trans le_self_add)).eventually (by decide)]
      with q hq using ⟨(lifted true hq).metric, (lifted true hq).scale⟩
  have hf : Fired (plate W) (glass W) k U := by
    refine ⟨low, hw.high, s.tube, fun p => sat_lift true hs s.toLocal, fun p hp => ?_⟩
    rw [(he p (interior_subset hp)).self_of_nhds.2]
    exact ((inner_defZ h.tube).mp hp).2
  refine ⟨hf, hw, ?_, he, ?_⟩
  · refine ⟨hf.marked.regularNear, hf.marked.cdNear, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨r,hr,ho,hc⟩ := g.scale p hp
      have e := (he p hp).self_of_nhds
      exact ⟨r, hr, e.2.trans ho, (congrArg Cone.ofSlice e.1).trans hc⟩
    · have hm : p ∈ (reflector W).face U := by
        rw [reflector, lamp_face hf.marked.toBasic h.tube, ← lamp_face hw.toBasic h.tube]
        exact hp
      obtain ⟨hm,e⟩ := hf.tag hm
      rw [plate_z, tag, Drum.retract_eq hm] at e
      exact injective_cylMap e
  · intro x hx hm
    have hi := s.inner hx hm
    have hs : ∀ᶠ y in 𝓝 x, tx 0 y ∈ interior U :=
      (continuousAt_const.tx continuousAt_id) (isOpen_interior.mem_nhds hi)
    have hsix : (6:ℕ∞ω) ≤ k + 8 := (by decide : (6:ℕ∞ω) ≤ 8).trans le_add_self
    refine (cut_wallLift (W := W.stripped) ((ha _ hm).of_le hsix) (s.toBasic.pos hi)
      (hs.mono fun y hy => ⟨_, (hf.sat _ (interior_subset hy)).exact_eq⟩)).trans ?_
    exact spLift_congr .rfl (hs.mono fun y hy =>
      (s.slices (interior_subset hy)).symm.trans (g.floor hw.toBasic hy))

private lemma stripped_sliced [CurvatureAPI] [PaneAPI] (h : Boot W) (hp : p ∈ sheet) :
    ∀ᶠ q in 𝓝 p, Sliced (W.stripped.h.mat q) := by
  obtain ⟨_, sub, hs⟩ := h.stripped
  exact (hs.ambient (sub hp)).mono fun _ h => h.2.sliced

theorem displayAPI [SheetAPI] [LiftAPI] [PlateAPI] [PaneAPI] [CurvatureAPI]
    [SurfaceAPI] [SecondAPI] [LiftSliceAPI] : DisplayAPI where
  display := pane_display
  base_jet h hp := by
    apply tendsJet_lift true (h.sheet_stripped hp)
      ((gloss_defZ _).contDiffAt.tendsJet (tendsto_snd.mono_right nhdsWithin_le_nhds))
      (TendsJet.fixed (c := 0)) _ (stripped_sliced h.base hp)
    filter_upwards [tendsto_fst.eventually h.boot,
      tendsto_snd.eventually eventually_mem_nhdsWithin] with _ hb hp using stripped_sliced hb hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.displayAPI

export DisplayAPI (display base_jet)

lemma display_smooth [DisplayAPI] (h : W.Pane ∞ U) : Display W ∞ U :=
  display h (by decide)

lemma cd_foot_slot : ContDiff ℝ k Raw.spatial := by
  let L : Raw →ₗ[ℝ] RawSp := ⟨⟨Raw.spatial, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact L.toContinuousLinearMap.contDiff

lemma tends_floor : Tendsto (tx 0 : V 3 → V 4) (𝓝[disk] x) (𝓝[tube] (tx 0 x)) :=
  (continuousAt_const.tx continuousAt_id).continuousWithinAt.tendsto_nhdsWithin
    (by rw [← tall_base, ← tall_tube]; exact fun _ hx => Drum.tx_mem_tube.mpr hx)

lemma floor_mem (hu : RelOpen U tube) (hx : tx 0 x ∈ U) : x ∈ disk := by
  rw [← tall_base]
  exact Drum.tx_mem_tube.mp (tall_tube.symm ▸ hu.subset hx)

lemma near_floor_mem (hu : RelOpen U tube) (hx : tx 0 x ∈ U) :
    ∀ᶠ y in 𝓝[disk] x, tx 0 y ∈ U :=
  tends_floor (hu.mem _ hx)

lemma Fired.cd_foot (h : Fired B u k U) (hx : tx 0 x ∈ U) :
    ContDiffAt ℝ k (cutSp u 0) x :=
  cd_foot_slot.contDiffAt.comp x
    ((h.sat _ hx).reg.self_of_nhds.comp x (contDiffAt_const.tx contDiffAt_id))

variable {U' : Set (V 4)} {v : V 4 → Raw} {l : ℕ∞ω} {W' : Wall (flat 4)}

lemma Display.foot_eq (h : Display W k U) (h' : Display W' l U')
    (hx : tx 0 x ∈ U) (hx' : tx 0 x ∈ U')
    (he : W.floorData =ᶠ[𝓝[interior disk] x] W'.floorData) :
    footRaw W =ᶠ[𝓝[disk] x] footRaw W' := by
  have he' : footRaw W =ᶠ[𝓝[interior disk] x] footRaw W' := by
    have mono : 𝓝[interior disk] x ≤ 𝓝[disk] x := nhdsWithin_mono x interior_subset
    filter_upwards [eventually_eventually_nhdsWithin.mpr he, eventually_mem_nhdsWithin,
      (near_floor_mem h.tube hx).filter_mono mono, (near_floor_mem h'.tube hx').filter_mono mono]
      with y he hy hm hm'
    rw [h.foot y hy hm, h'.foot y hy hm']
    rw [isOpen_interior.nhdsWithin_eq hy] at he
    exact spLift_congr .rfl he
  filter_upwards [near_floor_mem h.tube hx, near_floor_mem h'.tube hx', eventually_mem_nhdsWithin,
    ((eventually_nhdsWithin_iff.mp he').eventually_nhds).filter_mono nhdsWithin_le_nhds]
    with y hm hm' hy he
  apply tendsto_nhds_unique_of_frequently_eq
    (h.cd_foot hm).continuousAt (h'.cd_foot hm').continuousAt
  exact ((mem_closure_iff_frequently.mp (closure_interior_disk.symm ▸ hy)).and_eventually he).mono
    fun _ h => h.2 h.1

lemma Fired.unique [PlateAPI] [Propagation] (h : Fired B u k U) (h' : Fired B v l U')
    (hx : tx 0 x ∈ U) (hx' : tx 0 x ∈ U')
    (he : cutSp u 0 =ᶠ[𝓝[disk] x] cutSp v 0) :
    u =ᶠ[𝓝[ADS.tube] (tx 0 x)] v := by
  rw [← tall_tube]
  have hm : ∀ᶠ q in 𝓝[Drum.unit.tube] (tx 0 x), q ∈ U ∧ q ∈ U' :=
    inter_mem (h.rel.mem _ hx) (h'.rel.mem _ hx')
  have hs : writeState u =ᶠ[𝓝[Drum.unit.tube] (tx 0 x)] writeState v := by
    refine Propagation.unique (P := B.problem .unit) rfl
      (drained_of_zero isCompact_singleton (singleton_subset_iff.mpr (h.rel.subset hx))
        (by simp)).toEmpty ?_ ?_ (by simp) _ rfl
    · rintro _ rfl
      exact hm.mono fun _ hq => ⟨h.sol hq.1, h'.sol hq.2⟩
    · rintro y (heq : tx 0 y = tx 0 x)
      obtain rfl : y = x := by simpa using congrArg sp heq
      rw [tall_base]
      exact he.mono fun _ h => congrArg stateOf h
  filter_upwards [hm, hs] with q hq he
  rw [← raw_writeState (h.sat _ hq.1), ← raw_writeState (h'.sat _ hq.2),
    Problem.raw, Problem.raw, he]

/-! ## Recoloring around a foot -/

def MatchEdge (B B' : Plate) (x : V 3) : Prop :=
  ∀ᶠ w in 𝓝[Drum.unit.rim] x,
    B.z (tx 0 w) = B'.z (tx 0 w) ∧ B.H (tx 0 w) = B'.H (tx 0 w)

/-- A bottom germ of spatial data and tagging determines also
the Nick on the edge. -/
class EdgeAPI : Prop where
  edge {B B' : Plate} {u v : V 4 → Raw} {k l U U' x}
      (h : Fired B u k U) (h' : Fired B' v l U')
      (hx : tx 0 x ∈ U) (hx' : tx 0 x ∈ U')
      (he : cutSp u 0 =ᶠ[𝓝[disk] x] cutSp v 0)
      (hz : ∀ᶠ y in 𝓝[Drum.unit.rim] x, B.z (tx 0 y) = B'.z (tx 0 y)) :
    MatchEdge B B' x

variable {B' : Plate}

/-- Solve in another PEC gauge around the foot without changing the bottom. -/
lemma Fired.replate [RecolorAPI] (h : Fired B' v ∞ U)
    (hx : tx 0 x ∈ U)
    (hv : ∀ᶠ q in 𝓝[ADS.tube] (tx 0 x), B.Valid .unit ∞ q)
    (ht : Thread ((writeState v (tx 0 x)).cof (B.a (tx 0 x))) 0)
    (hm : MatchEdge B B' x) :
    ∃ D u y, tx 0 x ∈ D ∧ Fired B u ∞ D ∧
      (B.marked u).Emb (B'.marked v) ∞ D U y ∧
      (∀ w, tx 0 w ∈ D → y (tx 0 w) = tx 0 w) ∧
      cutSp u 0 =ᶠ[𝓝[disk] x] cutSp v 0 := by
  rw [← tall_tube] at hv
  obtain ⟨D,u,y,ho,hm,_,hs,hp,hy,he⟩ :=
    recolor h.low le_rfl h.rel hx h.sat h.pos hv ht hm
  rw [tall_tube] at ho
  exact ⟨D, u, y, hm, ⟨h.low, le_rfl, ho, hs, hp⟩, hy, fun _ h => (he _ h).1,
    (near_floor_mem ho hm).mono fun _ h => (he _ h).2⟩

private lemma same_plate [PlateAPI] [Propagation]
    (h : Display W ∞ U) (h' : Fired (plate W) v ∞ U')
    (hx : tx 0 x ∈ U) (hx' : tx 0 x ∈ U')
    (he : footRaw W =ᶠ[𝓝[disk] x] cutSp v 0) :
    ∃ D, tx 0 x ∈ D ∧ D ⊆ U ∧ RelOpen D tube ∧
      W.Emb ((plate W).marked v) ∞ D U' id := by
  obtain ⟨D, ho, hxD, he⟩ := collect (singleton_subset_iff.mpr (h.tube.subset hx))
    (P := fun q => q ∈ U ∧ q ∈ U' ∧ glass W q = v q)
    (by
      rintro _ rfl
      exact (eventually_mem_set.mpr (h.tube.mem _ hx)).and
        ((eventually_mem_set.mpr (h'.tube.mem _ hx')).and (h.unique h' hx hx' he)))
  have hD : D ⊆ U := fun _ h => (he _ h).1
  have hD' : D ⊆ U' := fun _ h => (he _ h).2.1
  have hb := (h'.restrict hD' ho).marked.toBasic
  have hg : W.GaugeChange ((plate W).marked v) ∞ D := by
    refine ⟨hb.regularNear, hb.cdNear, ?_, fun p hp => h.gauge.mark ⟨hD hp.1, hp.2⟩⟩
    intro p hp
    change ∃ a, 0 < a ∧ (v p).I.Ω = _ ∧ Cone.ofSlice (v p).metric = _
    rw [← (he _ hp).2.2]
    exact h.gauge.scale p (hD hp)
  exact ⟨D, hxD rfl, hD, ho,
    (hg.emb (h.paneW.toBasic.mono (ho.mono hD h.tube.subset))).restrict Subset.rfl hD'⟩

lemma plate_edge (hx : x ∈ Drum.unit.rim) :
    (plate W).z (tx 0 x) = cylMap (W.mark (tx 0 x)) := by
  rw [plate_z, tag, Drum.retract_eq (Drum.tx_mem_wall.mpr hx)]

theorem adhesionAPI [PlateAPI] [DisplayAPI] [EdgeAPI] [RecolorAPI] [Propagation] :
    AdhesionAPI where
  adhere {W W' U U' x} hw hw' hx hx' data mark := by
    have h := display_smooth hw
    have h' := display_smooth hw'
    have he := h.foot_eq h' hx hx' data
    have hedge := EdgeAPI.edge h.toFired h'.toFired hx hx' he
      (eventually_nhdsWithin_iff.mpr (mark.mono fun y hm hy => by
        rw [plate_edge hy, plate_edge hy, hm (tall_rim.mp hy)]))
    have ht : writeState (glass W') (tx 0 x) = writeState (glass W) (tx 0 x) :=
      congrArg stateOf (he.self_of_nhdsWithin (floor_mem h.tube hx)).symm
    obtain ⟨S,v,f,hxS,hs,hf,hbot,heq⟩ := h'.replate hx'
      ((eventually_mem_set.mpr (h.tube.mem _ hx)).mono fun q hq => (h.sat q hq).valid)
      (by rw [ht]; exact write_thread (h.sat _ hx)) hedge
    obtain ⟨D,hxD,sub,ho,hi⟩ := same_plate h hs hx hxS (he.trans heq.symm)
    have hb := hw.toBasic.mono (ho.mono sub h.tube.subset)
    have he' := (h'.gauge.pane_back hw'.toBasic).emb h'.marked.toBasic
    exact ⟨D, f, hxD, sub, ho, he'.comp (hf.comp hi hb) hb,
      fun _ hy => hbot _ (hi.maps hb hy)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.adhesionAPI

def rimPoint (x : V 3) : V 4 := tx 0 (Drum.unit.project x)

/-- For comparing initial-data topologies: smooth convergence of canonical
raw data on the spatial disk suffices to arrange small spacetime jets at
any one finite order. -/
class FootAPI : Prop where
  realize {a : Rep} {b : Hy Rep} (ha : a.Germ) (hb : Ev (Rep.Germ b))
      (near : ∀ n, ∀ x ∈ disk, TendsJet n (uf ×ˢ 𝓝[disk] x)
        (fun z => footRaw (Rep.wall (@b z.1))) Prod.snd (footRaw a.wall) x)
      (k : ℕ) :
    ∃ c : Hy Rep, Ev (Rep.Germ c ∧ Rep.data c = Rep.data b) ∧ Near (𝓝 (0:ℝ)) (Rep.size (c-a) k)

/-- Weaker hypothesis than `BootChange`: only spatial fields. -/
structure Step (m : ℕ) (S : Wall (flat 4)) (S' : Hy (Wall (flat 4))) : Prop where
  base : Boot S
  boot : Ev (Boot S')
  edge : Ev (S'.edgeMap = S.edgeMap)
  near : ∀ {n}, n + 4 ≤ m → ∀ {x}, x ∈ disk →
    TendsJet n (uf ×ˢ 𝓝[disk] x) (fun z => footRaw (@S' z.1)) Prod.snd (footRaw S) x

namespace Step
variable {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))} {m n : ℕ}

lemma of_le (h : Step m S S') (hn : n ≤ m) : Step n S S' :=
  ⟨h.base, h.boot, h.edge, fun hb => h.near (hb.trans hn)⟩

lemma change [DisplayAPI] (h : BootChange m S S') : Step m S S' := by
  refine ⟨h.base, h.boot, h.edge, fun {n} hn {x} hx => ?_⟩
  let ι := (tx 0 : V 3 → V 4)
  have a : ContDiffAt ℝ n ι x := contDiffAt_const.tx contDiffAt_id
  have t : Tendsto ι (𝓝[disk] x) (𝓝[sheet] (ι x)) :=
    a.continuousAt.continuousWithinAt.tendsto_nhdsWithin_image
  have b := base_jet (h.of_le hn) (p := ι x) ⟨x,hx,rfl⟩
  exact ((a.tendsJet (tendsto_snd.mono_right nhdsWithin_le_nhds)).andThen
    (b.reindex (tendsto_fst.prodMk (t.comp tendsto_snd)))).post cd_foot_slot.contDiffAt

end Step

class EdgeMoves : Prop where
  rim_moves {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))} {x : V 3} {n : ℕ}
      (h : Step (n+5) S S') (hx : x ∈ Drum.unit.rim) :
    TendsCAt n uf (fun i => (plate (@S' i)).H ∘ rimPoint) ((plate S).H ∘ rimPoint) x

end
end

noncomputable section

open Wall Cartan CEFE _root_.Set _root_.Filter Sweep.Gauge CEFE.Gauge Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Rim rigidity

On an open patch of the rim, the Nick lift H intertwines the spatial
connection (pulled back), and the tag determines it over the
distinguished ray. We show it is completely determined by the spatial
fields and tag, stably at fixed tag.

Here is the idea. We also know H on the shadow pole vector. By
differentiation, its action is prescribed on four further vectors from
the osculating space: X itself, two first derivatives of X, a pure second
derivative of X, all covariant along rim coordinates. Even the unknown
ray ratio is read off at the first order, by isometry. This leaves a
timelike line where time orientation decides.

Rather than working directly in this osculating frame, we compute the
*relative gauge* in parabolic coordinates.
-/

namespace Rim

open _root_.Matrix

abbrev Deck := (Fin 2 → Mat 6 6) × V 6

def leg (i : Fin 2) (a : Deck) : V 6 := a.1 i *ᵥ X

def legsOf (a : Deck) : Mat 4 2 := Matrix.of fun i j => middle (leg j a) i

def base (a : Deck) (s : ℝ := 1) : Mat 4 3 :=
  prependCol (middle a.2) (s • legsOf a)

def intensity (a : Deck) : ℝ := bil (eta 4) (middle (leg 0 a)) (middle (leg 0 a))

def accel (A : V 2 → Deck) (y : V 2) : V 6 :=
  pd 0 (leg 0 ∘ A) y + (A y).1 0 *ᵥ leg 0 (A y)

structure Ribbon (z : V 2 → V 4) (H : V 2 → Mat 6 6)
    (A : V 2 → Deck) (y : V 2) : Prop where
  cd : ContDiffAt ℝ 2 H y
  reg : DifferentiableAt ℝ A y
  entwine (i : Fin 2) : pd i H y = H y * (A y).1 i
  nick : Nick (z y) (H y)
  mapPole : (A y).2 = adj (H y) *ᵥ pole
  skewMat (i : Fin 2) : skew ((A y).1 i)
  space : (pull (eta 4) (base (A y))).PosDef

variable {z : V 2 → V 4} {H K : V 2 → Mat 6 6} {A B : V 2 → Deck} {y : V 2} {k : ℕ∞ω}

lemma cd_leg (i : Fin 2) : ContDiff ℝ k (leg i) :=
  ((contDiff_apply _ _ _).comp contDiff_fst).matrix_mulVec contDiff_const

namespace Ribbon

variable (h : Ribbon z H A y)
include h

lemma diff : DifferentiableAt ℝ H y := h.cd.differentiableAt (by decide)

lemma diff_leg (i : Fin 2) : DifferentiableAt ℝ (leg i ∘ A) y :=
  ((cd_leg (k := 1) i).differentiable one_ne_zero _).comp y h.reg

lemma power : 0 < intensity (A y) := by
  have hp := h.space.diag_pos (i := Fin.succ 0)
  rw [pull_apply, base, one_smul, prependCol_col_succ] at hp
  exact hp

lemma top (i : Fin 2) : leg i (A y) 0 = 0 := (h.skewMat i).mulVec_X_zero

lemma pd_X (i) : pd i (fun y => H y *ᵥ X) y = H y *ᵥ leg i (A y) := by
  rw [pd_matrix_mulVec h.diff (differentiableAt_const _), h.entwine, pd_const, mulVec_zero,
    add_zero, leg, mulVec_mulVec]

lemma pd_leg :
    pd 0 (fun y => H y *ᵥ (leg 0 ∘ A) y) y = H y *ᵥ accel A y := by
  rw [pd_matrix_mulVec h.diff (h.diff_leg 0), h.entwine, accel, mulVec_add, mulVec_mulVec]
  exact add_comm ..

end Ribbon

lemma accel_nonzero (ha : ∀ᶠ x in 𝓝 y, Ribbon z H A x) : accel A y 0 ≠ 0 := by
  have h := ha.self_of_nhds
  have he : (fun x => (leg 0 ∘ A) x 0) =ᶠ[𝓝 y] fun _ => 0 :=
    ha.mono fun _ h => h.top 0
  rw [accel, Pi.add_apply, ← pd_apply (h.diff_leg 0), he.pd_eq, pd_const, zero_add,
    ← pair_X_right (_ *ᵥ _), (h.skewMat 0).pair_left]
  change -pair _ (leg 0 (A y)) ≠ _
  rw [pair_slots, h.top, zero_mul, mul_zero, add_zero, zero_add, neg_ne_zero]
  exact h.power.ne'

def g (H K : V 2 → Mat 6 6) (x) := adj (H x) * K x

def r (H K : V 2 → Mat 6 6) (x) := (g H K x *ᵥ X) 1

def q (H K : V 2 → Mat 6 6) (x) := quotientMap (g H K x)

/-- Two ribbons compared at the same tag. -/
structure Span (z : V 2 → V 4) (H K : V 2 → Mat 6 6) (A B : V 2 → Deck) (y : V 2) : Prop where
  left : Ribbon z H A y
  right : Ribbon z K B y
  near : ∀ᶠ x in 𝓝 y, Ribbon z H A x ∧ Ribbon z K B x

lemma span_of_near
    (h : ∀ᶠ x in 𝓝 y, Ribbon z H A x ∧ Ribbon z K B x) :
    Span z H K A B y :=
  ⟨h.self_of_nhds.1, h.self_of_nhds.2, h⟩

lemma cancel {L : Mat 6 6} (h : IsOrtho L) (v) : adj L *ᵥ L *ᵥ v = v := by
  rw [mulVec_mulVec, isOrtho_iff_adj.mp h, one_mulVec]

namespace Span

variable (h : Span z H K A B y)
include h

lemma eventually : ∀ᶠ x in 𝓝 y, Span z H K A B x :=
  h.near.eventually_nhds.mono fun _ => span_of_near

lemma eq_g : K y = H y * g H K y := by
  rw [g, ← mul_assoc, mul_eq_one_comm.mpr (isOrtho_iff_adj.mp h.left.nick.ortho), one_mul]

lemma cd_r : ContDiffAt ℝ 2 (r H K) y :=
  (contDiff_apply _ _ _).contDiffAt.comp y
    (((cd_adj h.left.cd).matrix_mul h.right.cd).matrix_mulVec contDiffAt_const)

lemma diff_r : DifferentiableAt ℝ (r H K) y := h.cd_r.differentiableAt (by decide)

variable [PlateAPI]

lemma gauge : IsGauge (g H K y) :=
  (nick_gauge h.right.nick h.left.nick).1

lemma pos : 0 < r H K y :=
  inv_pos.mp (show 0 < factor (g H K y) from
    (nick_gauge h.right.nick h.left.nick).2.symm ▸ div_pos h.left.nick.pos h.right.nick.pos)

lemma line : K y *ᵥ X = r H K y • H y *ᵥ X := by
  conv_lhs =>
    rw [h.eq_g, ← mulVec_mulVec, h.gauge.map_X, factor, inv_inv, mulVec_smul]
  rfl

lemma slope (i : Fin 2) :
    K y *ᵥ leg i (B y) =
      pd i (r H K) y • (H y *ᵥ X) + r H K y • (H y *ᵥ leg i (A y)) := by
  have he : (fun x => K x *ᵥ X) =ᶠ[𝓝 y] fun x => r H K x • (H x *ᵥ X) :=
    h.eventually.mono fun _ h => h.line
  rw [← h.right.pd_X, he.pd_eq, pd_fun_smul h.diff_r
    (h.left.diff.matrix_mulVec (differentiableAt_const _)), h.left.pd_X]

lemma leg_map (i : Fin 2) :
    q H K y *ᵥ middle (leg i (B y)) = r H K y • middle (leg i (A y)) := by
  rw [q, ← h.gauge.middle_map (h.right.top _), g, ← mulVec_mulVec, h.slope,
    mulVec_add, mulVec_smul, mulVec_smul, cancel h.left.nick.ortho, cancel h.left.nick.ortho,
    middle_add, middle_smul, middle_smul, middle_X, smul_zero, zero_add]

lemma ratio : r H K y = Real.sqrt (intensity (B y) / intensity (A y)) := by
  have he : intensity (B y) / intensity (A y) = (r H K y)^2 := by
    apply (div_eq_iff h.left.power.ne').mpr
    have hp : pull (eta 4) (q H K y) = eta 4 := h.gauge.quotientMap_pull
    conv_lhs =>
      rw [intensity, ← hp, bil_pull, h.leg_map, bil_smul_left, bil_smul_right, ← mul_assoc,
        ← sq]
    rfl
  rw [he, Real.sqrt_sq h.pos.le]

lemma bend :
    middle (g H K y *ᵥ accel B y) =
      (pd 0 (r H K) y + pd 0 (r H K) y) • middle (leg 0 (A y)) +
        r H K y • middle (accel A y) := by
  have he : (fun x => K x *ᵥ (leg 0 ∘ B) x) =ᶠ[𝓝 y]
      fun x => pd 0 (r H K) x • (H x *ᵥ X) + r H K x • (H x *ᵥ (leg 0 ∘ A) x) :=
    h.eventually.mono fun _ h => h.slope 0
  have dd := (h.cd_r.pd 0 (m := 1) (by decide)).differentiableAt one_ne_zero
  have d1 := h.left.diff.matrix_mulVec (differentiableAt_const X)
  have d2 := h.left.diff.matrix_mulVec (h.left.diff_leg 0)
  rw [g, ← mulVec_mulVec, ← h.right.pd_leg, he.pd_eq,
    pd_fun_add (dd.fun_smul d1) (h.diff_r.fun_smul d2), pd_fun_smul dd d1,
    pd_fun_smul h.diff_r d2, h.left.pd_X, h.left.pd_leg]
  simp only [mulVec_add, mulVec_smul, cancel h.left.nick.ortho, middle_add, middle_smul,
    middle_X, smul_zero, zero_add, add_smul, Function.comp_apply, add_assoc]

/-- Quotient action on adjoint image of pole or gemTime. -/
lemma q_lift {v} (hv : pair (gem (z y)) v = 0) :
    q H K y *ᵥ middle (adj (K y) *ᵥ v) = middle (adj (H y) *ᵥ v) := by
  have top : (adj (K y) *ᵥ v) 0 = 0 := by
    rw [← pair_X_left (_ *ᵥ _), pair_adj_right, h.right.nick.ray,
      pair_smul_left, hv, mul_zero]
  rw [q, ← h.gauge.middle_map top, mulVec_mulVec, g, mul_assoc,
    mul_eq_one_comm.mpr (isOrtho_iff_adj.mp h.right.nick.ortho), mul_one]

variable [GemAPI]

lemma base_map : q H K y * base (B y) = base (A y) (r H K y) := by
  rw [base, one_smul, mul_prependCol, h.right.mapPole, h.q_lift (pair_gem_pole _),
    ← h.left.mapPole, base]
  congr 1
  apply Matrix.ext
  intro i j
  exact congrFun (h.leg_map j) i

lemma cone_map : (Cone.minkowski 4).pull (q H K y) = Cone.minkowski 4 := by
  have hq := h.q_lift (pair_gem_gemTime _)
  have ht {v} (hv : timelike v) : (Cone.minkowski 4).time v := by
    rw [Cone.minkowski_time, ← mdot_eq_bil]
    exact And.symm hv
  apply ((Cone.good_minkowski 4).pull h.gauge.det_quotientMap).eq_of_time
    (Cone.good_minkowski 4) h.gauge.quotientMap_pull _ (ht h.right.nick.time)
  rw [Cone.pull_time, ← q, hq]
  exact ht h.left.nick.time

end Span

def expand (b : Mat 4 3) :=
  prependCol ((Cone.minkowski 4).normal b) b

lemma expand_det {b} (h : (pull (eta 4) b).PosDef) : (expand b).det ≠ 0 :=
  (Cone.good_minkowski 4).prepend_det_ne h ((Cone.good_minkowski 4).normal_time h)

def gain (a b : Deck) : ℝ := Real.sqrt (intensity b / intensity a)

abbrev Pack := Mat 6 6 × (Deck × Deck) × (ℝ × ℝ) × V 6 × V 6

def pack (H : V 2 → Mat 6 6) (A B : V 2 → Deck) (y : V 2) : Pack :=
  let s := fun x => gain (A x) (B x)
  (H y, (A y, B y), (s y, pd 0 s y), accel A y, accel B y)

def look : Pack → Mat 6 6 :=
  fun (h,(a,b),(s,t),u,v) =>
    let m := expand (base a s) * (expand (base b))⁻¹
    let w := (t+t) • middle (leg 0 a) + s • middle u
    h * parabolic s⁻¹ m ((v 0)⁻¹ • (m⁻¹ *ᵥ w - middle v))

lemma Span.q_eq [PlateAPI] [GemAPI] (h : Span z H K A B y) :
    q H K y = expand (base (A y) (r H K y)) * (expand (base (B y)))⁻¹ := by
  have det : (q H K y).det ≠ 0 := h.gauge.det_quotientMap
  have pos : (pull (Cone.minkowski 4).g (q H K y * base (B y))).PosDef := by
    rw [pull_mul, q, Cone.minkowski_g, h.gauge.quotientMap_pull]
    exact h.right.space
  have normal := (Cone.good_minkowski 4).normal_pull det pos
  rw [h.cone_map, h.base_map] at normal
  have he : q H K y * expand (base (B y)) = expand (base (A y) (r H K y)) := by
    rw [expand, mul_prependCol, normal, h.base_map, expand]
  rw [← he, mul_assoc, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (expand_det h.right.space)), mul_one]

lemma Span.readout [PlateAPI] [GemAPI] (h : Span z H K A B y) :
    look (pack H A B y) = K y := by
  have he : (fun x => gain (A x) (B x)) =ᶠ[𝓝 y] r H K :=
    h.eventually.mono fun _ h => h.ratio.symm
  dsimp only [look, pack]
  rw [he.pd_eq, show gain (A y) (B y) = _ from he.self_of_nhds, ← h.q_eq, ← h.bend,
    h.gauge.middle_image, q, inv_mulVec_mulVec₀ h.gauge.det_quotientMap,
    add_sub_cancel_left, inv_smul_smul₀ (accel_nonzero (h.near.mono fun _ h => h.2))]
  rw [show (r H K y)⁻¹ = factor (g H K y) from rfl, h.gauge.parabolic_eq]
  exact h.eq_g.symm

lemma span_self (ha : ∀ᶠ x in 𝓝 y, Ribbon z H A x) : Span z H H A A y :=
  span_of_near (ha.and ha)

lemma Span.unique [PlateAPI] [GemAPI] (h : Span z H K A B y) (e : A =ᶠ[𝓝 y] B) :
    H y = K y := by
  have eg : (fun x => gain (A x) (A x)) =ᶠ[𝓝 y] fun x => gain (A x) (B x) :=
    e.mono fun _ he => by dsimp; rw [he]
  have ea : accel A y = accel B y := by
    have el : leg 0 ∘ A =ᶠ[𝓝 y] leg 0 ∘ B := e.fun_comp _
    rw [accel, el.pd_eq, e.self_of_nhds, accel]
  have ep : pack H A A y = pack H A B y := by
    dsimp only [pack]
    rw [ea, eg.pd_eq, e.self_of_nhds]
  rw [← (span_self (h.near.mono fun _ h => h.1)).readout, ep, h.readout]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma smooth_expand {a : E → Deck} {s : E → ℝ}
    (ha : ContDiffAt ℝ k a x) (hs : ContDiffAt ℝ k s x)
    (hp : (pull (eta 4) (base (a x) (s x))).PosDef) :
    ContDiffAt ℝ k (fun x => expand (base (a x) (s x))) x := by
  have hl : ContDiffAt ℝ k (fun x => legsOf (a x)) x :=
    contDiffAt_matrix.mpr fun i j => (contDiff_apply _ _ i).contDiffAt.comp x
      (cd_middle ((cd_leg j).contDiffAt.comp x ha))
  have hb : ContDiffAt ℝ k (fun x => base (a x) (s x)) x :=
    (cd_middle ha.snd).prependCol (hs.smul hl)
  exact (Cone.contDiffAt_normal continuousAt_const contDiffAt_const hb
    (Cone.good_minkowski 4) hp).prependCol hb

lemma smooth_intensity {a : E → Deck} (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun x => intensity (a x)) x :=
  let h := cd_middle ((cd_leg 0).contDiffAt.comp x ha)
  contDiffAt_const.bil h h

lemma smooth_look {h : E → Mat 6 6} {a b : E → Deck} {s t : E → ℝ} {u v : E → V 6}
    (ch : ContDiffAt ℝ k h x)
    (ca : ContDiffAt ℝ k a x) (cb : ContDiffAt ℝ k b x)
    (cs : ContDiffAt ℝ k s x) (ct : ContDiffAt ℝ k t x)
    (cu : ContDiffAt ℝ k u x) (cv : ContDiffAt ℝ k v x)
    (pa : (pull (eta 4) (base (a x) (s x))).PosDef)
    (pb : (pull (eta 4) (base (b x))).PosDef)
    (ps : s x ≠ 0) (pv : v x 0 ≠ 0) :
    ContDiffAt ℝ k (fun x => look (h x, (a x,b x), (s x,t x), u x,v x)) x := by
  have m := (smooth_expand ca cs pa).matrix_mul
    ((smooth_expand cb contDiffAt_const pb).matrix_inv (expand_det pb))
  have mi := m.matrix_inv (by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (expand_det pa) (inv_ne_zero (expand_det pb)))
  have w := ((ct.add ct).smul (cd_middle ((cd_leg 0).contDiffAt.comp x ca))).add
    (cs.smul (cd_middle cu))
  exact ch.matrix_mul (cd_parabolic (cs.inv ps) (inv_ne_zero ps) m
    ((((contDiff_apply _ _ _).contDiffAt.comp x cv).inv pv).smul
      ((mi.matrix_mulVec w).sub (cd_middle cv))))

end

lemma cd_look (ha : ∀ᶠ x in 𝓝 y, Ribbon z H A x) :
    ContDiffAt ℝ k look (pack H A A y) := by
  have i : ContDiffAt ℝ k id (pack H A A y) := contDiffAt_id
  have h := ha.self_of_nhds
  have eg : gain (A y) (A y) = 1 := by rw [gain, div_self h.power.ne', Real.sqrt_one]
  exact smooth_look i.fst i.snd.fst.fst i.snd.fst.snd i.snd.snd.fst.fst i.snd.snd.fst.snd
    i.snd.snd.snd.fst i.snd.snd.snd.snd
    (by change (pull _ (base (A y) (gain _ _))).PosDef; rw [eg]; exact h.space)
    h.space (by change gain _ _ ≠ 0; rw [eg]; exact one_ne_zero) (accel_nonzero ha)

variable {ι : Type} {l : Filter ι}
  {As : ι → V 2 → Deck} {Hs : ι → V 2 → Mat 6 6}

lemma tc_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 2 → E} {fs : ι → V 2 → E} (hf : TendsCAt (k+1) l fs f y) :
    TendsCAt k l (fun i => pd 0 (fs i)) (pd 0 f) y :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const.tendsCAt

lemma tc_accel (h : TendsCAt (k+1) l As A y) :
    TendsCAt k l (fun i => accel (As i)) (accel A) y := by
  have hw : ContDiff ℝ k (fun a : Deck => a.1 0 *ᵥ leg 0 a) :=
    ((contDiff_apply _ _ _).comp contDiff_fst).matrix_mulVec (cd_leg _)
  exact (tc_pd (h.post (cd_leg 0).contDiffAt)).add
    ((h.of_le le_self_add).post hw.contDiffAt)

attribute [local irreducible] intensity look

/-- Stability of the Nick at fixed tagging. -/
lemma stability [PlateAPI] [GemAPI]
    (ha : ∀ᶠ x in 𝓝 y, Ribbon z H A x)
    (hb : ∀ᶠ p in l ×ˢ 𝓝 y, Span z H (Hs p.1) A (As p.1) p.2)
    (h : TendsCAt (k+1) l As A y)
    (hr : ContDiffAt ℝ k H y) : TendsCAt k l Hs H y := by
  have h₀ := h.contDiffAt.tendsCAt (l := l)
  have hp := ha.self_of_nhds.power.ne'
  have cg : ContDiffAt ℝ (k+1) (fun a : Deck × Deck => gain a.1 a.2) (A y, A y) :=
    ((smooth_intensity contDiffAt_snd).div (smooth_intensity contDiffAt_fst) hp).sqrt
      (div_ne_zero hp hp)
  have ht := (h₀.prodMk h).post cg
  have cp : TendsCAt k l (fun i => pack H A (As i)) (pack H A A) y :=
    hr.tendsCAt.prodMk <| ((h₀.prodMk h).of_le le_self_add).prodMk <|
      ((ht.of_le le_self_add).prodMk (tc_pd ht)).prodMk ((tc_accel h₀).prodMk (tc_accel h))
  exact (cp.post (cd_look ha)).congr (hb.mono fun _ h => h.readout)
    (ha.eventually_nhds.mono fun _ h => (span_self h).readout)

end Rim

/-! ### Applying the ribbon calculation -/
namespace Rim

open _root_.Matrix

variable {y : V 2}

lemma nick_perp [GemAPI] {z H} (h : Nick z H) : pair pole (H *ᵥ X) = 0 := by
  rw [Cartan.pair_comm, h.ray, pair_smul_left, pair_gem_pole, mul_zero]

lemma add_pole [GemAPI] {z : V 2 → V 4} {H : V 2 → Mat 6 6} {a : Deck}
    (hd : DifferentiableAt ℝ H y)
    (hn : ∀ᶠ x in 𝓝 y, Nick (z x) (H x))
    (hp : a.2 = adj (H y) *ᵥ pole)
    (hs : ∀ i, skew (a.1 i))
    (he : ∀ i, pd i H y = H y * a.1 i)
    (hl : (pull (eta 4) (legsOf a)).PosDef) :
    (pull (eta 4) (base a)).PosDef := by
  have h := hn.self_of_nhds
  have top : a.2 0 = 0 := by
    rw [hp, ← pair_X_right (_ *ᵥ _), pair_adj_left, nick_perp h]
  have unit : bil (eta 4) (middle a.2) (middle a.2) = 1 := by
    have e : pair a.2 a.2 = 1 := by rw [hp, h.ortho.ortho_adj.pair_map, unit_pole]
    simpa [pair_slots, top] using e
  have perp (i) : bil (eta 4) (middle a.2) ((legsOf a).col i) = 0 := by
    have heq : (fun x => pair pole (H x *ᵥ X)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      hn.mono fun _ h => nick_perp h
    have e := heq.pd_eq (i := i)
    rw [pd_const, pd_pair (differentiableAt_const _)
      (hd.matrix_mulVec (differentiableAt_const _)), pd_const, pair_zero_left, zero_add,
      pd_matrix_mulVec hd (differentiableAt_const _), he, pd_const, mulVec_zero, add_zero,
      ← mulVec_mulVec, ← pair_adj_left, ← hp, pair_slots, top,
      (hs i).mulVec_X_zero, zero_mul, mul_zero, add_zero, zero_add] at e
    exact e
  refine posDef_iff_bil.mpr ⟨(isSymm_eta _).pull _, fun v hv => ?_⟩
  have hz : bil (eta 4) (middle a.2) ((legsOf a) *ᵥ sp v) = 0 := by
    have e : legsOf a *ᵥ sp v = ∑ i, (sp v i) • (legsOf a).col i := by
      ext; simp [mulVec, dotProduct, mul_comm]
    rw [e, bil_sum_right]
    exact Finset.sum_eq_zero fun i _ => by rw [bil_smul_right, perp, mul_zero]
  rw [bil_pull, base, one_smul, prependCol_mulVec, bil_add_left, bil_add_right,
    bil_smul_left, bil_smul_right, unit, bil_smul_left, hz, mul_zero, add_zero,
    bil_add_right, bil_smul_right, bil_comm (isSymm_eta _) _ (middle a.2), hz,
    mul_zero, zero_add, ← bil_pull, mul_one]
  by_cases h0 : v 0 = 0
  · have hs : sp v ≠ 0 := by
      intro heq
      exact hv (by conv_lhs => rw [← tx_sp v, h0, heq]; simp)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hl.bil_pos hs)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (hl.bil_nonneg _)

abbrev d : Drum := Drum.unit
variable {b : Bool} {k : ℕ∞ω}

lemma ball : d ≠ Drum.space := by intro h; cases h

def path (b : Bool) (y : V 2) : V 4 := tx 0 (d.surface b y)

lemma path_wall : path b y ∈ d.wall := Drum.tx_mem_wall.mpr (Drum.surface_mem ball b y)

lemma path_sheet : path b y ∈ sheet :=
  base_sheet (d.rim_subset_base (Drum.surface_mem ball b y))

lemma cd_path : ContDiff ℝ k (path b) := contDiff_const.tx (d.contDiff_surface b)

lemma diff_path : DifferentiableAt ℝ (path b) y :=
  (cd_path (k := 1)).contDiffAt.differentiableAt one_ne_zero

lemma pd_path (i) : pd i (path b) y = tx 0 (pd i (d.surface b) y) := by
  unfold path
  rw [pd_tx (differentiableAt_const _)
    ((d.contDiff_surface (k := 1) b).differentiable one_ne_zero _), pd_const]

lemma tang_path (i) : d.conormal (path b y) ⬝ᵥ pd i (path b) y = 0 := by
  have e : (d.depth ∘ sp) ∘ path b = fun _ => 0 :=
    funext fun _ => Drum.mem_rim.mp (Drum.mem_wall.mp path_wall)
  have hd : DifferentiableAt ℝ (d.depth ∘ sp) (path b y) :=
    ((Drum.contDiffAt_depth (k := 1) (Drum.mem_wall.mp path_wall)).comp _ contDiffAt_id.sp).differentiableAt
      one_ne_zero
  rw [← Drum.fderiv_depth_sp path_wall, ← pd_comp hd diff_path, e, pd_const]

lemma inj_jac : Function.Injective (jacmat (d.surface b) y).mulVec := by
  let α := d.angle b
  have e : α ∘ d.surface b = id := funext (Drum.angle_surface ball b)
  apply Function.LeftInverse.injective (g := (jacmat α (d.surface b y)).mulVec)
  intro v
  rw [mulVec_mulVec, ← jacmat_comp
      ((Drum.contDiffAt_angle (k := 1) (Drum.surface_mem_face ball b y)).differentiableAt one_ne_zero)
      ((d.contDiff_surface (k := 1) b).differentiable one_ne_zero _),
    e, jacmat_id, one_mulVec]

def deck (b : Bool) (p : V 2 × Raw) : Deck :=
  (fun i => evalOne p.2.conn (pd i (path b) p.1), p.2.I.vec)

lemma cd_deck {p : V 2 × Raw} : ContDiffAt ℝ k (deck b) p := by
  refine (contDiffAt_pi.mpr fun i => cd_evalOne (cd_rawconn contDiffAt_snd) ?_).prodMk
    (Tcr.cd_vec (cd_rawI contDiffAt_snd))
  exact ((cd_path (k := k+1)).contDiffAt.pd _ le_rfl).comp _ contDiffAt_fst

lemma space_deck {u : Raw} (ht : TimeFrame u.cof) :
    (pull (eta 4) (legsOf (deck b (y,u)))).PosDef := by
  have e : legsOf (deck b (y,u)) = u.cof * (sliceIncl 3 * jacmat (d.surface b) y) := by
    ext i j
    change middle (evalOne u.conn (pd j (path b) y) *ᵥ X) i =
      (u.cof *ᵥ sliceIncl 3 *ᵥ pd j (d.surface b) y) i
    rw [← evalOne_e, ← coframe_mulVec, u.coframe_conn, pd_path, sliceIncl_mulVec]
  rw [e, pull_mul, pull_mul]
  exact ht.sliced.sliceIncl_posDef.pull inj_jac

lemma deck_congr {u v : Raw} (he : u.spatial = v.spatial) :
    deck b (y,u) = deck b (y,v) := by
  have ea (i : Fin 3) : u.conn i.succ = v.conn i.succ :=
    congrArg (fun t => (RawSp.A t i).mat) he
  refine Prod.ext (funext fun i => ?_) (congrArg (fun t => (RawSp.I t).vec) he)
  change evalOne u.conn _ = evalOne v.conn _
  simp only [evalOne, pd_path, Fin.sum_univ_succ, ea, tx_zero, zero_smul]

def laid (b : Bool) (u : V 4 → Raw) (y : V 2) := deck b (y,u (path b y))

variable {B B' : Plate} {u v : V 4 → Raw} {U U' : Set (V 4)}

lemma cd_hat (hs : B.Valid .unit k (path b y)) :
    ContDiffAt ℝ k (B.H ∘ path b) y := by
  rw [show B.H ∘ path b = (B.H ∘ d.retract) ∘ path b from
    funext fun _ => (congrArg _ (Drum.retract_eq path_wall)).symm]
  exact ((hs.reg_H path_wall).self_of_nhds).comp y cd_path.contDiffAt

lemma near_path : Tendsto (path b) (𝓝 y) (𝓝[d.wall] (path b y)) :=
  tendsto_nhdsWithin_iff.mpr ⟨diff_path.continuousAt, .of_forall fun _ => path_wall⟩

variable [PlateAPI] [GemAPI]

lemma ribbon {z : V 2 → V 4} (h : Fired B u k U) (hy : path b y ∈ U)
    (hz : B.z (path b y) = z y) :
    Ribbon z (B.H ∘ path b) (laid b u) y := by
  have hs := (h.sat _ hy).of_le ((by decide : (2:ℕ∞ω) ≤ 3).trans h.low)
  have hh := cd_hat hs.valid
  have hd := (hs.valid.reg_H path_wall).self_of_nhds.differentiableAt (by decide)
  have hn := hs.valid.nick path_wall
  have hw := (tracks_iff path_wall (hn.mono fun _ h => h.ortho) hd _).mp (hs.tracks path_wall)
  have hnick := hn.self_of_nhdsWithin path_wall
  have hp : (laid b u y).2 = adj (B.H (path b y)) *ᵥ pole := by
    rw [← hw.1, cancel hnick.ortho]
    rfl
  have he (i) : pd i (B.H ∘ path b) y = B.H (path b y) * (laid b u y).1 i := by
    rw [show B.H ∘ path b = (B.H ∘ d.retract) ∘ path b from
      funext fun _ => (congrArg _ (Drum.retract_eq path_wall)).symm, pd_comp hd diff_path]
    exact hw.2 _ (tang_path i)
  have ha (i) : skew ((laid b u y).1 i) := skew_evalOne _ (Raw.skew_conn _) _
  refine ⟨hh, ?_, he, hz ▸ hnick, hp, ha, ?_⟩
  · exact ((cd_deck (b := b)).comp y (contDiffAt_id.prodMk
      (hs.reg.self_of_nhds.comp y cd_path.contDiffAt))).differentiableAt (by decide)
  · exact add_pole (z := B.z ∘ path b) (hh.differentiableAt (by decide))
      (near_path.eventually hn) hp ha he (space_deck hs.thread.toTimeFrame)

variable {l : ℕ∞ω}

lemma on_surface
    (h : Fired B u k U) (h' : Fired B' v l U')
    (hy : ∀ᶠ x in 𝓝 y,
      path b x ∈ U ∧ path b x ∈ U' ∧
      (u (path b x)).spatial = (v (path b x)).spatial ∧
      B.z (path b x) = B'.z (path b x)) :
    B.H (path b y) = B'.H (path b y) := by
  have hs : Span (B.z ∘ path b) (B.H ∘ path b) (B'.H ∘ path b)
      (laid b u) (laid b v) y :=
    span_of_near (hy.mono fun _ he => ⟨ribbon h he.1 rfl, ribbon h' he.2.1 he.2.2.2.symm⟩)
  exact hs.unique (hy.mono fun _ he => deck_congr he.2.2.1)

end Rim

open Rim

public theorem edgeAPI [PlateAPI] [GemAPI] : EdgeAPI where
  edge {B B' u v k l U U' x} h h' hx hx' he hz := by
    have ht : 𝓝[d.rim] x ≤ 𝓝[disk] x := nhdsWithin_mono _ (tall_base ▸ d.rim_subset_base)
    have near : ∀ᶠ w in 𝓝[d.rim] x,
        tx 0 w ∈ U ∧ tx 0 w ∈ U' ∧ cutSp u 0 w = cutSp v 0 w ∧ B.z (tx 0 w) = B'.z (tx 0 w) :=
      ((near_floor_mem h.tube hx).filter_mono ht).and
        (((near_floor_mem h'.tube hx').filter_mono ht).and ((he.filter_mono ht).and hz))
    unfold MatchEdge
    filter_upwards [hz, eventually_eventually_nhdsWithin.mpr near, eventually_mem_nhdsWithin]
      with w hz hn hw
    refine ⟨hz, ?_⟩
    obtain ⟨b,hb⟩ := Drum.face_cover hw
    let y := d.angle b w
    have ht : d.surface b y = w := Drum.surface_angle hw hb
    have htend : Tendsto (d.surface b) (𝓝 y) (𝓝[d.rim] w) :=
      ht ▸ tendsto_nhdsWithin_iff.mpr
        ⟨(d.contDiff_surface (k := 1) b).continuous.continuousAt,
          .of_forall (Drum.surface_mem ball b)⟩
    rw [← ht]
    exact on_surface (b := b) (y := y) h h' (htend.eventually hn)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.edgeAPI

public lemma tc_of_jet {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {l : Filter ι} {f : ι → E → F} {f₀ : E → F} {x : E}
    (h : TendsJet n (l ×ˢ 𝓝 x) (fun p => f p.1) Prod.snd f₀ x) :
    TendsCAt n l f f₀ x :=
  ⟨h.cd, fun hk _ => h.eventually_cd.mono fun _ hw => hw.of_le hk,
    fun k hk => h.iter k (by exact_mod_cast hk)⟩

public lemma tag_edge_eq {W W' : Wall (flat 4)}
    (he : W.edgeMap = W'.edgeMap) {x : V 3} (hx : x ∈ Drum.unit.rim) :
    (plate W).z (tx 0 x) = (plate W').z (tx 0 x) := by
  rw [plate_edge hx, plate_edge hx]
  exact congrArg cylMap (congrFun he ⟨x, tall_rim.mp hx⟩)

variable {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))}

lemma cd_incl {k : ℕ∞ω} : ContDiff ℝ k RawSp.incl := by
  refine contDiff_fst.prodMk ((contDiff_pi.2 ?_).prodMk
    (contDiff_const.prodMk contDiff_snd.snd))
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    simp only [Fin.cons_succ, RawSp.A]
    exact contDiff_pi.1 contDiff_snd.fst i

lemma deck_foot (S : Wall (flat 4)) (b : Bool) (y : V 2) :
    deck b (y, (footRaw S (d.surface b y)).incl) = laid b (glass S) y := by
  suffices e : ∀ u : RawSp, u.incl.spatial = u from deck_congr (e _)
  intro u
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp [Raw.spatial,Raw.A,RawSp.incl,tail,RawSp.A]

lemma moves_path [DisplayAPI] [PlateAPI] [GemAPI] {n : ℕ}
    (h : Step (n+5) S S') (b) (y : V 2) :
    TendsCAt n uf (fun i => (plate (@S' i)).H ∘ path b) ((plate S).H ∘ path b) y := by
  have c := (d.contDiff_surface (k := (n+1 : ℕ)) b).contDiffAt (x := y)
  have ht : Tendsto (d.surface b) (𝓝 y) (𝓝[disk] (d.surface b y)) := by
    rw [← tall_base]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨c.continuousAt, .of_forall fun _ => d.rim_subset_base (Drum.surface_mem ball b _)⟩
  have hx : d.surface b y ∈ disk := tall_base ▸ d.rim_subset_base (Drum.surface_mem ball b y)
  have tl : TendsCAt ((n:ℕ∞ω)+1) uf (fun i => laid b (glass (@S' i))) (laid b (glass S)) y := by
    rw [← Nat.cast_add_one]
    have t := tc_of_jet (f := fun i => footRaw (@S' i) ∘ d.surface b) ((c.tendsJet tendsto_snd).andThen
      ((h.near (n := n+1) le_rfl hx).reindex (tendsto_fst.prodMk (ht.comp tendsto_snd))))
    exact ((tendsCAt_id.prodMk (t.post cd_incl.contDiffAt)).post cd_deck).congr
      (.of_forall fun _ => deck_foot ..) (.of_forall fun _ => deck_foot ..)
  obtain ⟨U, sub, hs⟩ := h.base
  have hf := (display_smooth hs).toFired
  have ha x : Ribbon ((plate S).z ∘ path b) ((plate S).H ∘ path b) (laid b (glass S)) x :=
    ribbon hf (sub path_sheet) rfl
  refine Rim.stability (.of_forall ha) ?_ tl
    ((cd_hat (hf.sat _ (sub path_sheet)).valid).of_le (gloss_nat_inf n))
  filter_upwards [tendsto_fst.eventually h.boot, tendsto_fst.eventually h.edge]
    with _ hb he
  obtain ⟨U',sub',hs'⟩ := hb
  exact span_of_near (.of_forall fun _ => ⟨ha _, ribbon (display_smooth hs').toFired
    (sub' path_sheet) (tag_edge_eq he (Drum.surface_mem ball b _))⟩)

public theorem edgeMoves [DisplayAPI] [PlateAPI] [GemAPI] : EdgeMoves where
  rim_moves {S S' x n} h hx := by
    obtain ⟨b,hb⟩ := Drum.face_cover hx
    let α := d.angle b ∘ d.project
    have hb' : d.project x ∈ d.face b := by rwa [Drum.project_eq hx]
    have hc : ContDiffAt ℝ n α x :=
      (Drum.contDiffAt_angle hb').comp x (Drum.contDiffAt_project hx)
    have he : path b ∘ α =ᶠ[𝓝 x] rimPoint := by
      refine (Drum.tendsto_project hx).eventually (p := fun y => y ∈ d.rim ∧ y ∈ d.face b) ?_ |>.mono ?_
      · exact eventually_mem_nhdsWithin.and
          (eventually_mem_set.mpr (nhdsWithin_le_nhds ((d.isOpen_face b).mem_nhds hb)))
      · exact fun _ h => congrArg (tx 0) (Drum.surface_angle h.1 h.2)
    refine (hc.tendsCAt.andThen (moves_path h b _)).congr ?_ ?_
    · exact (tendsto_snd.eventually he).mono fun p he =>
        congrArg (plate (@S' p.1)).H he
    · exact he.mono fun _ he => congrArg (plate S).H he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gloss.edgeMoves

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss
