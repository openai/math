module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo.ShellFeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUShellExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Compactness along the station stream

First transport a few compactness properties along one ordinary
station stream (slot regularity, fine views, and slow/fast splitting,
all uniform in time). Then apply at the `YY` scale, for the annual
tickets, and establish the remaining geometry and regularity claims
for single tickets. We leave feasibility and twin coherence for later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo

set_option autoImplicit false
@[expose] public section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar
noncomputable section

open Filter Set Topology Ultra Param Stab Cusp
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast

sb_fix_matrix

section
open SmoothBranching.Extensions
variable {θ : Turf}
variable {ι : Type} {L : Filter ι} {o : ι}

private lemma center_cont {E : Type} [TopologicalSpace E]
    (h : pure o ≤ L) {f : ι → ℝ → E}
    (e : ∀ t, Tendsto (Function.uncurry f) (L ×ˢ 𝓝 t) (𝓝 (f o t))) :
    Continuous (f o) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (e t).comp ((tendsto_const_pure.mono_right h).prodMk tendsto_id)

private lemma across {P : ℝ} (hp : 0 < P) {E : Type} (f : ι → ℝ → E) (p : E → Prop)
    (per : ∀ᶠ i in L, Function.Periodic (f i) P)
    (h : ∀ t ∈ Icc 0 (0 + P), ∀ᶠ z in L ×ˢ 𝓝 t, p (f z.1 z.2)) :
    ∀ᶠ i in L, ∀ t, p (f i t) := by
  filter_upwards [per, isCompact_Icc.eventually_all (p := fun i t => p (f i t)) h] with i g e t
  have : f i t ∈ f i '' Icc 0 (0 + P) := (g.image_Icc hp 0).symm ▸ mem_range_self t
  obtain ⟨s, hs, eq⟩ := this
  exact eq ▸ e s hs

private lemma tend_pds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 4 → E} {g : V 4 → E} {x : V 4}
    (l : List (Fin 4)) (k : ℕ) (h : TendsCAt ↑(k + l.length) L f g x) :
    TendsCAt k L (fun i => pds l (f i)) (pds l g) x := by
  induction l generalizing k with
  | nil => exact h
  | cons j l ih =>
    have t := (ih (k+1) (by rwa [List.length_cons, ← Nat.add_assoc,
      Nat.add_right_comm] at h)).fderiv_right (m := k) (by simp)
    exact t.andThen (g := fun _ v => v (Pi.single j 1)) (g₀ := fun v => v (Pi.single j 1))
      ((contDiffAt_id.clm_apply contDiffAt_const).tendsCAt)

variable [Engine]

structure Bounds (n : ℕ) (τ : Take θ) (K : Set (View θ)) (b C : ℝ) : Prop where
  view (t : ℝ) : τ.tip.view t ∈ K
  q (t : ℝ) : jnorm n τ.tip.q t ≤ b
  split : τ.tip.Split C

structure FamilyLive (n : ℕ) (τ : ι → Take θ) (L : Filter ι) (o : ι) : Prop where
  two : 2 ≤ θ.xt / 20
  center : pure o ≤ L
  live : ∀ᶠ i in L, (τ i).Live ⊤
  fixed : ∀ᶠ i in L, (τ i).P = (τ o).P ∧ (τ i).tip.s = (τ o).tip.s
  q : TendsCOn n L (fun i => (τ i).tip.q) (τ o).tip.q univ
  rates : Tendsto (fun i => (τ i).tip.r) L (𝓝 (τ o).tip.r)
  u : TendsCOn (focus θ) L (fun i => (τ i).tip.u.uncurry) (τ o).tip.u.uncurry univ

namespace FamilyLive

variable {n : ℕ} {τ : ι → Take θ} (h : FamilyLive n τ L o)
include h

private theorem base : (τ o).Live ⊤ :=
  h.live.filter_mono h.center

private theorem periodic : ∀ᶠ i in L, (τ i).tip.Periodic (τ o).P := by
  filter_upwards [h.live, h.fixed] with i a b
  rw [← b.1]
  exact a.periodic

private theorem tip (t : ℝ) :
    Tendsto (fun z => (τ z.1).tip.tip z.2) (L ×ˢ 𝓝 t) (𝓝 ((τ o).tip.tip t)) :=
  have c : ContinuousAt (fun p : Frame.Slot θ.a × ℝ => p.1.pt p.2) ((τ o).tip.frame t, t) :=
    (Frame.Slot.cd_pt (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  without_expected_type c.tendsto.comp ((h.q t trivial).tendsto.fst_nhds.prodMk_nhds tendsto_snd)

private theorem views (t : ℝ) :
    Tendsto (fun z => (τ z.1).tip.view z.2) (L ×ˢ 𝓝 t) (𝓝 ((τ o).tip.view t)) :=
  (h.rates.comp tendsto_fst).prodMk_nhds ((h.q t trivial).tendsto.prodMk_nhds
    (without_expected_type (h.u _ trivial).tendsto.comp (tendsto_fst.prodMk (h.tip t))))

private theorem g (t : ℝ) :
    TendsCAt (focus θ) L (fun i => (τ i).tip.g) (τ o).tip.g ((τ o).tip.tip t) := by
  have c := (h.base.reg.base.tip (t := t) trivial).fst.of_le
    (show (focus θ : WithTop ℕ∞) ≤ buffer θ by
      exact_mod_cast (show focus θ ≤ buffer θ by unfold focus buffer; gcongr; decide))
  refine TendsCAt.prodMk (c.tendsCAt.congr ?_ .rfl) (h.u _ trivial)
  filter_upwards [tendsto_fst.eventually h.fixed] with p e
  rw [e.2]
  rfl

private theorem lenses (t : ℝ) :
    Tendsto (fun z => (τ z.1).tip.lens (focus θ) z.2) (L ×ˢ 𝓝 t)
      (𝓝 ((τ o).tip.lens (focus θ) t)) := by
  have j : Tendsto (fun z => jar (focus θ) (τ z.1).tip.g ((τ z.1).tip.tip z.2)) (L ×ˢ 𝓝 t)
      (𝓝 (jar (focus θ) (τ o).tip.g ((τ o).tip.tip t))) :=
    tendsto_pi_nhds.mpr fun s =>
      have len : 0 + s.val.toList.length ≤ focus θ := by
        simpa using Taylor.mem_through.mp s.property
      without_expected_type
        (tend_pds _ 0 ((h.g t).of_le (Nat.cast_le.mpr len))).tendsto.comp
          (tendsto_fst.prodMk (h.tip t))
  exact (h.rates.comp tendsto_fst).prodMk_nhds ((h.q t trivial).tendsto.prodMk_nhds j)

private theorem near_lenses (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ i in L, ∀ t, dist ((τ i).tip.lens (focus θ) t) ((τ o).tip.lens (focus θ) t) < δ := by
  let f i := (τ i).tip.lens (focus θ)
  refine across h.base.pos (fun i t => dist (f i t) (f o t)) (· < δ) ?_ ?_
  · filter_upwards [h.periodic] with i hi t
    dsimp only [f]
    rw [← Input.lens_shift, ← Input.lens_shift, hi.shift_eq, h.base.periodic.shift_eq]
  · intro t _
    have c := center_cont h.center (f := f) h.lenses
    exact ((h.lenses t).dist (c.tendsto t |>.comp tendsto_snd)).eventually
      (gt_mem_nhds (by simpa only [f, dist_self] using pos))

private theorem fine :
    ∃ K : Set (View θ), IsCompact K ∧ (∀ w ∈ K, w.Fine) ∧
      ∀ᶠ i in L, ∀ t, (τ i).tip.view t ∈ K := by
  have c := center_cont h.center (f := fun i => (τ i).tip.view) h.views
  have hk := (isCompact_Icc (a := 0) (b := 0 + (τ o).P)).image c
  obtain ⟨K, hK, e, k⟩ := exists_compact_between hk
    (show IsOpen {w : View θ | w.Fine} from
      isOpen_iff_mem_nhds.mpr fun w h => View.Fine.eventually h)
    (by rintro _ ⟨t, _, rfl⟩; exact h.base.reg.toFine.view trivial)
  refine ⟨K, hK, fun _ he => k he, across h.base.pos (fun i => (τ i).tip.view) (· ∈ K) ?_
    (fun t ht => (h.views t).eventually
      (mem_interior_iff_mem_nhds.mp (e (mem_image_of_mem _ ht)) ))⟩
  filter_upwards [h.periodic] with i hi t
  rw [← Input.view_shift, hi.shift_eq]

private theorem budget :
    ∃ b : ℝ, ∀ᶠ i in L, ∀ t, jnorm n (τ i).tip.q t ≤ b := by
  let f i := jnorm n (τ i).tip.q
  have t (t : ℝ) : Tendsto (Function.uncurry f) (L ×ˢ 𝓝 t) (𝓝 (f o t)) :=
    (h.q t trivial).tendsto_jnorm le_rfl
  obtain ⟨b, hb⟩ := ((isCompact_Icc (a := 0) (b := 0 + (τ o).P)).image (center_cont h.center t)).bddAbove
  refine ⟨b+1, across h.base.pos f (· ≤ b+1) ?_ (fun x hx =>
    (t x).eventually (ge_mem_nhds ((hb (mem_image_of_mem (f o) hx)).trans_lt
      (lt_add_one b))))⟩
  filter_upwards [h.periodic] with i hi t
  dsimp only [f]
  rw [← jnorm_comp_add_right, funext hi.q]

end FamilyLive

theorem motion {τ : Take θ} (h : τ.Live ⊤) (a : 2 ≤ θ.xt / 20) :
    τ.tip.Motion univ :=
  ⟨h.reg.baseReg, h.law, fun t ht => (h.slots t ht).of_le (by exact_mod_cast a)⟩

theorem FamilyLive.bounds [LocatorAPI] [LiftAPI] [TransportAPI]
    {n : ℕ} {τ : ι → Take θ} (h : FamilyLive n τ L o) :
    ∃ K : Set (View θ), ∃ b C, IsCompact K ∧ (∀ w ∈ K, w.Fine) ∧
      ∀ᶠ i in L, Bounds n (τ i) K b C := by
  have v := h.base.valid
  have m := motion h.base h.two
  obtain ⟨C, δ, pos, e⟩ := TransportAPI.split_near v (m.lamp v) h.base.pos
    h.base.periodic h.base.damped (LiftAPI.lift v .univ m)
    (continuous_iff_continuousAt.mpr fun t => (h.base.slots t trivial).continuousAt)
  obtain ⟨K, k, f, g⟩ := h.fine
  obtain ⟨b, a⟩ := h.budget
  refine ⟨K, b, C, k, f, ?_⟩
  filter_upwards [h.live, g, a, h.near_lenses δ pos] with i l g a r
  exact ⟨g, a, e _ ((motion l h.two).lamp v) (LiftAPI.lift v .univ (motion l h.two)) r⟩

end

/-! ## Application: all tickets in the halo of generic
(transfer compactness data at level `YY`) -/

open Cal
open Ultra.Budget (level)

/-- Two extra derivatives for LC chart transformations. -/
@[upar_def] abbrev depth : Hy ℕ := kfield + 10

lemma stdT : Std YY turf := by upar

lemma stdD : Std YY depth := by upar

lemma two : Ev (2 ≤ turf.xt / 20) := by unfold Turf.xt; upar

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine]

structure Nest (s : Hy Plate) : Prop where
  live : Ev ((take s).Live ⊤)
  cut : Ev ((take s).cut = Display.cut generic)
  stdCut : Std YY (take s).cut
  q (t : Hy ℝ) : VJet (level YY) depth 1 (inp s).q t
  view (t : Hy ℝ) : VWarm YY View.Fine ((inp s).view t)
  split : ∃ C : Hy ℝ, Std YY C ∧ Ev ((inp s).Split C)

class Cabin : Prop where
  nest (s : Hy Plate) : Nest s

section
omit [Engine] [Stock] [Annual]

private def lodge (n : ℕ) (θ : Turf) (L : Stream) (w : Set (View θ) × ℝ × ℝ) : Prop :=
  IsCompact w.1 ∧ (∀ z ∈ w.1, z.Fine) ∧
    ∀ᶠ i in L, Bounds n (view i.1 θ).toTake w.1 w.2.1 w.2.2

private def house (n : ℕ) (θ : Turf) (L : Stream) :=
  Classical.epsilon (lodge n θ L)

end

section
variable [SiteCore] [SiteData] [Tracks] [Stage] [Gear.Climate]
variable [CoreSeed] [Channel] [Program] [TransmissionChannel] [SurfaceChannel]
variable [LocatorAPI] [TransportAPI] [LiftAPI]
variable [Device] [ChannelOK]

omit [Annual] in
private lemma lodged : Ev (lodge depth turf current (house depth turf current)) := by
  have a : Ev (depth ≤ turf.S * 9 / 10) := by upar
  have b : Ev (focus turf ≤ turf.S - 200) := by unfold focus N; upar
  filter_upwards [TransmissionChannel.now, SurfaceChannel.now, ChannelOK.current_center,
    a, b, two] with i h g c a b l
  have r : Tendsto (viewReq turf) current (current.map (viewReq turf)) := le_rfl
  have w : FamilyLive depth (fun p : Station × Req => (view p.1 turf).toTake)
      current (generic, baseReq) := {
    two := l
    center := c
    live := (r.eventually h.live).mono fun _ z => z.golden.toLive
    fixed := (r.eventually h.fixed).mono fun _ z =>
      ⟨z.period, congrArg (fun s : _ => s.setup.localS) z.scene⟩
    q := fun t ht => ((h.slots t ht).reindex r).of_le (Nat.cast_le.mpr a)
    rates := g.rates
    u := fun x hx => (g.u x hx).of_le (Nat.cast_le.mpr b)
  }
  obtain ⟨K, b, C, e⟩ := w.bounds
  exact Classical.epsilon_spec (show ∃ w, lodge depth turf current w from ⟨(K, b, C), e⟩)

theorem cabin [Fork] [CoreSeedOK] [StockOK] [Built] [AnnualOK] : Cabin := by
  refine ⟨fun s => ?_⟩
  have tiny := (AnnualOK.late s).tiny
  have l : Ev ((take s).Live ⊤) :=
    (TransmissionChannel.ticket tiny).mono fun h => h.golden.toLive
  have c : Ev ((take s).cut = Display.cut generic) :=
    (TransmissionChannel.fixed_ticket tiny).mono (·.cut)
  let K : Family (Set (View turf)) := (house depth turf current).1
  let b : Hy ℝ := (house depth turf current).2.1
  let C : Hy ℝ := (house depth turf current).2.2
  have st : Std YY (depth, turf, current) := by ustd [stdD, stdT, ChannelOK.current_std]
  have sb : Std YY b := st.map fun p => (house p.1 p.2.1 p.2.2).2.1
  have h : Ev (Bounds depth (take s) K b C) :=
    (ChannelOK.current_near tiny).ev
      (st.map fun p (i : Station × Req) =>
        let w := house p.1 p.2.1 p.2.2
        Bounds p.1 (view i.1 p.2.1).toTake w.1 w.2.1 w.2.2)
      (lodged.mono (·.2.2))
  refine ⟨l, c, (StockOK.std_generic.map Display.cut).congr (c.mono Eq.symm),
    ?_, ?_, C, st.map (fun p => (house p.1 p.2.1 p.2.2).2.2), h.mono Bounds.split⟩
  · intro t
    have a : Ev (depth ≤ turf.xt / 20) := by unfold Turf.xt; upar
    constructor
    · exact filter_all _ => ((¡l).slots t trivial).of_le (Nat.cast_le.mpr ¡a)
    · refine Budget.Bound.trans (.of_abs_le ?_) sb.level_bound
      filter_upwards [h] with i h
      rw [abs_of_nonneg (jnorm_nonneg ..)]
      exact (h.q t).trans (le_abs_self _)
  · intro t
    exact (VWarm.of_compact (P := fun x => x ∈ K)
      (st.map fun p => vPTag (fun x => x ∈ (house p.1 p.2.1 p.2.2).1))
      (lodged.mono (·.1)) (h.mono fun h => h.view t)).mono (lodged.mono (·.2.1))

end

section
omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine]

variable {b : Budget} {n : Hy ℕ}

lemma jcen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Hy E) :
    JetAt b n 1 (fun y => y - x) x := by
  have h : JetAt b n 1 (fun y => y) (-x + x) := .id (by simp; exact .const _)
  simpa only [neg_add_eq_sub] using h.comp_add_left (-x)

lemma ray (t : Hy ℝ) :
    JetAt b n 1 (fun u => tx u (0 : V 3) - tx t 0) t := by
  simp only [← tx_sub, sub_self]
  exact ((jcen t).prodMk .zero).map (txCLE 3).toContinuousLinearMap

lemma dp : (level YY).PowClosed depth :=
  Budget.level_powers _ stdD

end

/-! ## Charts and local geometry -/

def C : Hy (Plate → V 4 → V 4) := fun s => Frame.chart (inp s).frame
def U : Hy (Plate → V 4 → V 4) := fun s => Frame.unchart (inp s).frame

namespace Nest
open scoped Ultra.Grow

variable {s : Hy Plate} (h : Nest s)
include h

lemma slot (t : Hy ℝ) : VWarm YY Frame.Slot.OK ((inp s).frame t) :=
  (h.view t).image (f := View.frame)
    (stdT.map fun θ => vFTag (View.frame (θ := θ)))
    (.of_forall fun _ e => ⟨e.ok, continuousAt_snd.fst.fst⟩)

private def both (a : ℕ) (z : Frame.Slot a × V 3) :=
  (z.1.X z.2, z.1.inv z.2)

private lemma both_jet {n : Hy ℕ} (sn : Std YY n)
    (t : Hy ℝ) {y : Hy (V 3)} (hy : Lim ‖y‖) :
    VJet (level YY) n 1 (both turf.a) ((inp s).frame t, y) :=
  ((h.slot t).prodMk (.of_limit (.const _) hy)).vJet
    (stdT.map fun θ => vFTag (both θ.a)) sn
    (.of_forall fun _ e => (Frame.Slot.cd_X contDiffAt_fst contDiffAt_snd).prodMk
      (Frame.Slot.cd_inv contDiffAt_fst contDiffAt_snd e.1))

lemma charts {x : Hy (V 4)} (hx : Lim ‖sp x‖) :
    JetAt (level YY) depth 1 (fun z => (sp (C s z), sp (U s z))) x :=
  ((((h.q (x 0)).fst.comp_centered (f := fun z => z 0)
      ((jcen x).apply 0).vJet dp).prodMk
      (JetAt.of_clm (L := spCLM 3) (.const _) hx).vJet).comp_left
    (h.both_jet stdD (x 0) hx) dp).jetAt

lemma space {n : Hy ℕ} (sn : Std YY n)
    (t : Hy ℝ) {y : Hy (V 3)} (hy : Lim ‖y‖) :
    JetAt (level YY) n 1 (fun z => (sp (C s (tx t z)), sp (U s (tx t z)))) y :=
  ((VJet.const (h.slot t).lim |>.prodMk (JetAt.id hy).vJet).comp_left
    (h.both_jet sn t hy) (Budget.level_powers _ sn)).jetAt

lemma cen {x : Hy (V 4)} (hx : Lim ‖sp x‖) :
    JetAt (level YY) depth 1 (fun z => C s z - C s x) x := by
  change JetAt _ _ _ (fun z => tx (z 0) (sp (C s z)) - tx (x 0) (sp (C s x))) _
  simp only [← tx_sub]
  have b := (h.charts hx).fst
  exact (((jcen x).apply 0).prodMk (b.sub (.const b.val))).map
    (txCLE 3).toContinuousLinearMap

lemma iz {x : Hy (V 4)} (hx : Lim ‖sp x‖) :
    JetAt (level YY) depth 1 (fun z => U s z - tx (x 0) 0) x := by
  change JetAt _ _ _ (fun z => tx (z 0) (sp (U s z)) - tx (x 0) 0) _
  simp only [← tx_sub, sub_zero]
  exact (((jcen x).apply 0).prodMk (h.charts hx).snd).map (txCLE 3).toContinuousLinearMap

lemma cut_pos : Ev (0 < (take s).cut) := h.live.mono (·.reg.pos)

lemma cut_same : (take s).cut ≐[level YY] 1 := by
  ugrow [h.cut_pos, h.stdCut.level_bound, (h.stdCut.map (·⁻¹)).level_bound]

lemma limit {x : Hy (V 4)} (hx : Ev (dome s x)) : Lim ‖sp x‖ :=
  Budget.Bound.trans (.of_abs_le
    (hx.mono (by intro _ b; rw [abs_norm]; exact le_trans b (le_abs_self _))))
    h.cut_same.1

lemma center (t : Hy ℝ) : Ev (dome s (tx t 0)) := by
  filter_upwards [h.cut_pos] with _ e
  simpa [dome] using e.le

end Nest

section
/-! ## On the aligned patch the bare operator is clean

In the interior coords the patch maps inside a region free of
ordinary station actuation (and clear of any damping). The CPU also
uses the scale feedback; here its actuation vanishes as well, by the
bias prescription.
-/
open Ha EAlg WJ
omit [Stock] [Annual]
variable {θ : Turf} (s : Station)
private abbrev castTake (θ : Turf) (s : Station) := (Stab.view s θ).toTake

private lemma dead (l : (castTake θ s).Live ⊤) :
    footprint ((sceneT s).act ((sceneT s).signals (Scope.u s))) ⊆ (castTake θ s).setup.locus := by
  let m := (sceneT s).signals (Scope.u s)
  have hp := l.studio.setup.periodic
  have e : m.scale = 0 := sub_eq_zero.mpr
    (hp.roll_valid.readScale hp.roll_span.symm (biasT s) _)
  have e' : (sceneT s).act m = (castTake θ s).setup.shrink.act m := by
    unfold Scene.act
    rw [e]
    simp only [Pi.zero_apply, zero_smul]
    rfl
  rw [e']
  refine (Scene.footprint_act _ _).trans ?_
  rw [Setup.shrink_senders]
  exact subset_union_right

omit [Engine] in
private lemma base (z : V 4) :
    (sceneT s).envBase.uncurry z = (castTake θ s).tip.env z := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact congrFun (Ground.uncurry_j1 (castTake θ s).setup.localS) z
  · refine (congrFun (Ground.uncurry_j1 (sceneT s).paint.dell) z).trans ?_
    change j1 (fun _ => Pi.single 0 (2 * -1)) z = (Pi.single 0 (-2), 0)
    simp [j1]
    funext
    simp [grad, pd]

omit [Bench] [Scope] [Venue] [Display] in
private lemma off {σ : Take θ} (l : σ.Live ⊤) (x : V 4) (hx : ‖sp x‖ ≤ σ.cut) :
    let z := Frame.chart σ.frame x
    rad (sp z) < 0.12 ∧ z ∉ σ.setup.locus ∧ sp z ∈ cube := by
  intro z
  have f : sp z ∈ σ.tip.footprint σ.cut (x 0) :=
    ⟨sp x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
  have p := l.foot _ trivial _ f
  have g := l.reg.small _ trivial f
  refine ⟨p.1, p.2.1, ?_⟩
  exact (Metric.mem_ball.mp g).le.trans (by norm_num)

private lemma equal (l : (castTake θ s).Live ⊤) (x : V 4) (hx : ‖sp x‖ ≤ (castTake θ s).cut) :
    (castTake θ s).tip.al (linT s) =ᶠ[𝓝 x] (castTake θ s).tip.alc := by
  let f := Frame.chart (castTake θ s).frame
  have w := (off l x hx).2
  have d := notMem_tsupport_iff_eventuallyEq.mp
    (fun e => w.1 (dead s l ⟨e, w.2⟩))
  have c : ContinuousAt f x := (Frame.cd_chart (l.slots _ trivial).fst).continuousAt
  filter_upwards [c.eventually d] with y e
  have a : envT s (f y) = (castTake θ s).tip.env (f y) :=
    (congrArg ((sceneT s).envBase.uncurry (f y) + ·) e).trans
      ((add_zero _).trans (base s _))
  exact congrArg (fun e =>
    (Reduced.form.lin (e, j2 (uT s) (f y))).push (j2 (Frame.unchart (castTake θ s).frame) (f y))) a

end

namespace Nest

variable {s : Hy Plate} (h : Nest s)
include h

lemma agree : Ev (∀ x, dome s x → act s =ᶠ[𝓝 x] (inp s).alc) :=
  h.live.mono (fun l => equal (ticket s) l)

lemma radC {x : Hy (V 4)} (hx : Ev (dome s x)) : Ev (rad (sp (C s x)) < 0.12) :=
  filter_all _ => (off ¡h.live _ ¡hx).1

end Nest

open WJ EAlg Low Bridge

/-! ## The aligned operator

The recharting uses derivatives of the inverse chart that are
well-controlled; to see this by bounded jet lemmas, just recenter
the inverse chart value in time (the push only uses its grad and
Hessian).
-/

def pushMap (j : Jet2 (V 4)) : LC SymIx ℝ →L[ℝ] LC SymIx ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun l => l.push j
    map_add' := fun _ _ => LC.add_push ..
    map_smul' := fun _ _ => LC.smul_push ..
  }

section
omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine]

private lemma push_cd {k : WithTop ℕ∞} : ContDiff ℝ k pushMap := by
  refine contDiff_clm_apply_iff.mpr fun l => ?_
  change ContDiff ℝ k (fun j => l.push j)
  exact LC.push_cd.comp (f := fun j => (l, j)) (contDiff_const.prodMk contDiff_id)

lemma push_sub (f : V 4 → V 4) (x y : V 4) (l : LC SymIx ℝ) :
    l.push (j2 (fun z => f z - y) x) = l.push (j2 f x) := by
  have e (i : Fin 4) : pd i (fun z => f z - y) = pd i f :=
    funext fun _ => pd_sub_const y
  have u : WJ.hess (fun z => f z - y) x = WJ.hess f x := funext fun _ => funext fun _ => by
    simp only [WJ.hess, e]
  simp only [LC.push, j2, j1, Jet1.jac, grad, e, u]

lemma sf : Std YY kfield := by upar
lemma pf : (level YY).PowClosed kfield := Budget.level_powers _ sf
lemma leF : Ev (kfield ≤ depth) := .of_forall (Nat.le_add_right ..)
lemma leR : Ev (kReader - 100 ≤ kfield) := by upar

end

def maskLC : Hy (Plate → V 4 → LC SymIx ℝ →L[ℝ] LC SymIx ℝ) :=
  fun s z => pushMap (j2 (U s) (C s z))

namespace Nest

variable {s : Hy Plate} (h : Nest s)
include h

lemma mask {x : Hy (V 4)} (hx : Lim ‖sp x‖) :
    JetAt (level YY) kfield 1 (maskLC s) x := by
  have j := ((h.iz (x := C s x) (h.charts hx).fst.val).of_le
    (show Ev (kfield + 2 ≤ depth) by upar)).j2.comp_centered (f := C s)
      ((h.cen hx).of_le leF) pf
  have v := (VWarm.of_limit (.const _) j.val).vJet
    (f := pushMap) (Std.const (vFTag pushMap)) sf
    (.of_forall fun _ _ => push_cd.contDiffAt)
  refine (j.comp_left v.jetAt pf).congr (.of_forall (fun [_] => ?_))
  exact Eventually.of_forall fun z => ContinuousLinearMap.ext fun l => (push_sub (U s) (C s z) (tx ((C s x) 0) 0) l).symm

variable [Device] [Cal.Program] [Built] [AnnualOK]

lemma clean {x : Hy (V 4)} (hx : Ev (dome s x)) :
    CleanAt (ticket s) (C s x) :=
  (cleanTicket (AnnualOK.late _).tiny).atPoint
    ((h.radC hx).mono fun e => e.le.trans (by norm_num))

variable [DrumClean]

lemma acting {x : Hy (V 4)} (hx : Ev (dome s x)) :
    JetAt (level YY) kfield 1 (act s) x := by
  have j := ((h.clean hx).lin_bound.of_le
    (show Ev (kfield ≤ health + 100) by upar)).comp_centered (f := C s)
      ((h.cen (h.limit hx)).of_le leF) pf
  exact ((h.mask (h.limit hx)).clm_apply j pf).mono (.const _)

omit [Device] [Cal.Program] [Built] [AnnualOK] [DrumClean] in
lemma tip (t : Hy ℝ) :
    JetAt (level YY) kfield 1 (fun r => (inp s).tip r - (inp s).tip t) t :=
  ((h.cen (h.limit (h.center t))).of_le leF).comp_centered
    (f := fun r => tx r 0) (ray _) pf

lemma field (t : Hy ℝ) :
    JetAt (level YY) kfield 1 (tipField s) t :=
  (((h.clean (h.center t)).field.of_le
    (show Ev (kfield + 1 ≤ health + 200) by upar)).j1).comp_centered
      (f := (inp s).tip) (h.tip t) pf

lemma view_jet (t : Hy ℝ) :
    VJet (level YY) kfield 1 (inp s).view t := by
  have w := (h.view t).lim
  exact (VJet.const ((Budget.Bound.of_abs_le (.of_forall (fun [_] => by
      rw [abs_norm, abs_norm]; exact norm_fst_le ((inp s).view t)))).trans w)).prodMk
    (((h.q t).of_le leF).prodMk (h.field t).fst.vJet)

end Nest

lemma lamp [LocatorAPI] {s : Hy Plate} (h : Nest s) : Ev ((inp s).Lamp univ) :=
  filter_all _ => (motion ¡h.live ¡two).lamp (¡h.live).valid

private def factor (θ : Turf) (x : View θ) : ℝ := -2 * x.mixed

namespace Nest

variable [LocatorAPI] [AlignAPI] {s : Hy Plate} (h : Nest s)
include h

private lemma mix_eq : Ev (mixer s = fun t => factor turf ((inp s).view t)) := by
  filter_upwards [h.live, lamp h, h.agree, h.cut_pos] with i l a e c
  funext t
  rw [mixer, (e _ (by simpa [dome] using c.le)).eq_of_nhds,
    (AlignAPI.aligned l.valid a trivial).mixed]
  rfl

variable [TransportAPI]

omit [LocatorAPI] [AlignAPI] in
private lemma factor_cd :
    Ev (∀ x : View turf, x.Fine →
      ContDiffAt ℝ kfield (factor turf) x ∧ factor turf x ≠ 0) := by
  filter_upwards [h.live] with i l x e
  exact ⟨(contDiffAt_const.mul (TransportAPI.smooth l.valid e).cd_mixed).of_le
      (WithTop.coe_le_coe.mpr le_top),
    mul_ne_zero (by norm_num) (TransportAPI.facts l.valid e).mixed.ne⟩

lemma mixed (t : Hy ℝ) : mixer s t ≐[level YY] 1 := by
  have w := (h.view t).image (Q := (· ≠ 0)) (f := factor turf)
    (stdT.map fun θ => vFTag (factor θ))
    (filter_all _ => fun _ x => ⟨((¡h.factor_cd) _ x).2, ((¡h.factor_cd) _ x).1.continuousAt⟩)
  have e : Ev (mixer s t = factor turf ((inp s).view t)) :=
    filter_all _ => congrFun ¡h.mix_eq t
  exact ⟨(.trans (.of_abs_le (filter_all _ => by rw [¡e, abs_norm, Real.norm_eq_abs])) w.lim),
    w.lower.trans (.of_ev_eq (e.mono Eq.symm))⟩

variable [Device] [Cal.Program] [Built] [AnnualOK] [DrumClean]

lemma mix (t : Hy ℝ) : JetAt (level YY) kfield 1 (mixer s) t :=
  ((h.view_jet t).comp_left ((h.view t).vJet (f := factor turf)
      (stdT.map fun θ => vFTag (factor θ)) sf
      (filter_all _ => fun _ x => ((¡h.factor_cd) _ x).1)) pf).jetAt.congr
    (h.mix_eq.mono (fun e => e ▸ EventuallyEq.rfl))

lemma mix_inv (t : Hy ℝ) : JetAt (level YY) kfield 1 (fun t => (mixer s t)⁻¹) t :=
  ((h.view_jet t).comp_left ((h.view t).vJet (f := fun z => (factor turf z)⁻¹)
      (stdT.map fun θ => vFTag (fun z => (factor θ z)⁻¹)) sf
      (filter_all _ => fun _ x =>
        ((¡h.factor_cd) _ x).1.inv ((¡h.factor_cd) _ x).2)) pf).jetAt.congr
    (filter_all _ => by rw [¡h.mix_eq])

omit [LocatorAPI] [AlignAPI] in
lemma lift_J (t : Hy ℝ) : JetAt (level YY) kfield 1 (lift s) t :=
  ((h.view_jet t).comp_left ((h.view t).vJet (f := View.J)
      (stdT.map fun θ => vFTag (View.J (θ := θ))) sf
      (filter_all _ => fun _ x =>
        (TransportAPI.smooth (¡h.live).valid x).cd_J.of_le
          (WithTop.coe_le_coe.mpr le_top))) pf).jetAt

end Nest

/-! ## Direction

This last step uses inputs at arbitrary specified cost. This is
why we isolated the linearity in the LC coefficient above.
-/

variable [Device] [Scale] {a : Hy ℝ} {m : Hy Fld} {x : Hy (V 4)}
variable [ClockOK]

omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine] in
lemma slope_jet {t : Hy ℝ} (g : SlopeInput m a t) (d : Lim (x 0 - t))
    (r : Ev (rad (sp x) ≤ 0.125)) : Jet kReader 0 a m x :=
  g.2.2 _ d x ⟨(Zone.of_lim g.2.1.ok d).alive g.2.1,
    Inner.of_le (by unfold Rcpu; norm_num) r⟩ (.of_forall rfl)

namespace Nest

variable {s : Hy Plate} (h : Nest s)
include h

lemma voice (g : SlopeInput m a (x 0)) (hx : Ev (dome s x)) :
    Voice (kReader - 100) a m (C s x) := by
  refine ⟨by upar, (slope_jet g ?_ ?_).of_le (by upar), fun y e =>
    (slope_jet g e.time (e.radius.mono fun b => b.trans (by norm_num))).of_le (by upar)⟩
  · change Lim (x 0 - x 0)
    simp only [sub_self]
    exact Budget.Bound.const _
  · exact (h.radC hx).mono fun b => b.le.trans (by norm_num)

variable [Cal.Program] [Built] [AnnualOK] [DrumClean]

lemma variation (g : SlopeInput m a (x 0)) (hx : Ev (dome s x)) :
    Ev (dab s m =ᶠ[𝓝 x] (inp s).al (dlinT (ticket s) m)) ∧
    Jet (kReader - 100) 0 a (dab s m) x := by
  let := g.2.1.ok.fact
  have k := h.clean hx
  have v := h.voice g hx
  have e := k.ticket.dlin_ext v
  constructor
  · filter_upwards [h.live, e] with i l e
    have c : ContinuousAt (C s) x := (Frame.cd_chart (l.slots _ trivial).fst).continuousAt
    exact (c.eventually e).mono fun z a =>
      congrArg (maskLC s z) a
  · rw [Jet.zero_iff]
    have pc := sub_powers v.std
    have j := (Jet.zero_iff.mp ((k.dlin_jet v).congr e)).comp_centered (f := C s)
      ((((h.cen (h.limit hx)).of_le leF).of_le leR).mono_budget level_le_sub) pc
    exact ((((h.mask (h.limit hx)).of_le leR).mono_budget level_le_sub).clm_apply j pc).mono
      (.of_ev_eq (.of_forall (one_mul _)))

lemma packet [LocatorAPI] [AlignAPI] [TransportAPI] : FrameCase s where
  live := h.live
  same_cut := h.cut
  cut := h.cut_same
  slots t := (h.q t).of_le leF
  chart hx := (h.charts hx).fst.of_le leF
  u := h.field
  tip := h.tip
  warm t := (h.view t).mono (.of_forall fun _ g => ⟨g.bright, g.ok, g.good⟩)
  agree := h.agree
  act hx := h.acting hx
  mixed := h.mixed
  mix := h.mix
  mix_inv := h.mix_inv
  dab g hx := h.variation g hx

end Nest

end

/-!
## Drive: runs-motor estimates

V.F, Cl. Derivative estimates for the slow projection and transport
are bootstrapped from the connection and the splitting estimates.
-/

noncomputable section

section

open Filter Set Topology Ultra Param Stab Cusp Cal EAlg WJ Bridge
open Ultra.Budget (level)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast

sb_fix_matrix

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ode (B : E →L[ℝ] E →L[ℝ] E) (a b : ℝ) (n : ℕ) :
    ∃ c : ℝ, ∀ (g y : ℝ → E) (x : ℝ),
      (∀ t, HasDerivAt y (B (g t) (y t)) t) →
      ContDiffAt ℝ n g x → jnorm n g x ≤ a → ‖y x‖ ≤ b →
        ContDiffAt ℝ n y x ∧ jnorm n y x ≤ c := by
  induction n with
  | zero =>
    refine ⟨b, fun _ _ _ h _ _ r => ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero, jnorm_zero]
    exact ⟨⟨_, univ_mem, fun x _ => (h x).continuousAt.continuousWithinAt⟩, r⟩
  | succ n ih =>
    let L := ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)
    obtain ⟨c, ih⟩ := ih
    refine ⟨max b (‖L‖ * (‖B‖ * (2 ^ n * a * c))), ?_⟩
    intro g y x h gg jj rr
    have e := gg.of_le (Nat.cast_le.mpr <| Nat.le_succ n)
    have j := (jnorm_mono (Nat.le_succ n)).trans jj
    obtain ⟨ey, jy⟩ := ih g y x h e j rr
    have cd := (B.contDiff.comp_contDiffAt x e).clm_apply ey
    have d (t) : HasFDerivAt y (L (B (g t) (y t))) t := h t
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt, jnorm_succ']
    refine ⟨⟨_, ⟨_, univ_mem, fun t _ => d t⟩, L.contDiff.comp_contDiffAt x cd⟩,
      max_le_max rr ?_⟩
    rw [show fderiv ℝ y = _ from funext fun t => (d t).fderiv]
    refine (jnorm_clm_comp _ cd).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (jnorm_bilinear _ e ey).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left j (by positivity)) jy
      (jnorm_nonneg ..) (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans j))

private lemma front (B : E →L[ℝ] E →L[ℝ] E) {g y : Hy (ℝ → E)} {x : Hy ℝ}
    (j : JetAt (level YY) kfield 1 g x) (h : Lim ‖y x‖)
    (d : Ev (∀ t, HasDerivAt y (B (g t) (y t)) t)) :
    JetAt (level YY) kfield 1 y x := by
  obtain ⟨a, sa, ha⟩ := (Budget.bound_one _).mp j.bound
  obtain ⟨b, sb, hb⟩ := (Budget.bound_one _).mp h
  have q := filter_all _ => (ode B a b kfield).choose_spec g y x ¡d ¡j.cd
    ((le_abs_self _).trans ¡ha) ((le_abs_self _).trans ¡hb)
  exact ⟨q.mono (fun _ e => e.1), .trans (.of_le (.of_forall (jnorm_nonneg ..)) (q.mono (fun _ e => e.2)))
    (((sa.map₂ sb Prod.mk).map₂ sf (fun p n => (ode B p.1 p.2 n).choose)).level_bound)⟩

private lemma mm {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    {f : Hy (E → Matrix m n ℝ)} {g : Hy (E → Matrix n p ℝ)} {x : Hy E}
    (h : JetAt (level YY) kfield 1 f x) (i : JetAt (level YY) kfield 1 g x) :
    JetAt (level YY) kfield 1 (fun z => f z * g z) x :=
  (h.bilinear isBoundedBilinearMap_matrix_mul.toContinuousLinearMap i pf).mono (.const _)

private lemma sm {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E → F)} {x : Hy E} {g : F → G} (cd : ∀ n : ℕ, ContDiff ℝ n g)
    (h : JetAt (level YY) kfield 1 f x) :
    JetAt (level YY) kfield 1 (fun z => g (f z)) x :=
  h.comp_left ((VWarm.of_limit (.const _) h.val).vJet (f := g) (Std.const (vFTag g)) sf
    (.of_forall fun _ _ => (cd kfield).contDiffAt)).jetAt pf

private lemma inverse (A : Matrix SymIx SymIx ℝ) (e : A.det ≠ 0) :
    JetAt (level YY) kfield 1 (fun X => X⁻¹) A :=
  ⟨.of_forall (contDiffAt_matrix_inv e),
    (sf.map fun n => jnorm n (fun X => X⁻¹) A).level_bound⟩

private def build (z : Frame.Rates × LC SymIx ℝ × ℝ) : Matrix SymIx SymIx ℝ :=
  z.1.κ • 1 - (-z.2.2) • z.2.1.b 1 - z.1.drift • 1

private lemma cd_build (n : ℕ) : ContDiff ℝ n build :=
  ((contDiff_fst.fst.smul contDiff_const).sub
    (contDiff_snd.snd.neg.smul ((contDiff_apply _ _ _).comp contDiff_snd.fst.snd.fst))).sub
    ((Frame.Rates.contDiff_drift.comp contDiff_fst).smul contDiff_const)

end

attribute [local instance] redRead

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine]

namespace Nest

variable {s : Hy Plate} (h : Nest s)
include h

lemma conn_eq : Ev (conn s = fun t => (act s (tx t 0)).R (inp s).r) := by
  filter_upwards [h.cut_pos, h.agree] with _ c e
  funext t
  rw [(e _ (by simpa [dome] using c.le)).eq_of_nhds]
  rfl

variable [Device] [Program] [Built] [AnnualOK] [DrumClean] [LocatorAPI] [AlignAPI] [TransportAPI]

lemma connection (t : Hy ℝ) :
    JetAt (level YY) kfield 1 (conn s) t := by
  have j := ((h.acting (h.center t)).comp_centered (f := fun u => tx u 0)
    (ray t) pf).prodMk (h.mix_inv t)
  refine (sm cd_build ((h.view_jet t).fst.jetAt.prodMk j)).congr ?_
  filter_upwards [h.conn_eq] with _ e
  rw [e]
  apply Eventually.of_forall
  intro z
  simp only [build, mixer, neg_mul, inv_neg, neg_neg]
  rfl

private lemma forward (t : Hy ℝ) :
    JetAt (level YY) kfield 1 ((inp s).K t) t := by
  obtain ⟨_, _, q⟩ := h.split
  refine front isBoundedBilinearMap_matrix_mul.toContinuousLinearMap (h.connection t) ?_
    (filter_all _ => (¡q).K_hdr _)
  simp only [Input.K_self]
  exact .const _

private lemma backward (t : Hy ℝ) :
    JetAt (level YY) kfield 1 (fun u => (inp s).K u t) t := by
  obtain ⟨_, _, q⟩ := h.split
  refine ((h.forward t).comp_left
    ((inverse 1 (by simp)).congr_point (.of_forall (Input.K_self _).symm)) pf).congr ?_
  filter_upwards [q] with _ g
  exact Eventually.of_forall fun z => (Matrix.inv_eq_left_inv
    ((g.K_mul ..).trans (Input.K_self ..))).symm

lemma slow (t : Hy ℝ) :
    JetAt (level YY) kfield 1 (RedRead.slow s) t := by
  obtain ⟨_, a, q⟩ := h.split
  have b : Lim ‖(inp s).slow t‖ :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡q).bounded t))
      a.level_bound
  have j := sm (fun _ => Frame.Rates.contDiff_rot)
    ((h.view_jet t).fst.jetAt.prodMk (jcen t))
  refine (mm (mm j (.const b)) (h.backward t)).congr ?_
  filter_upwards [q] with _ g
  apply Eventually.of_forall
  intro z
  change (inp s).slow z = ((inp s).r.rot (z-t) * _) * _
  rw [← g.slow_K, Matrix.mul_assoc, g.K_mul, Input.K_self, Matrix.mul_one]

private lemma full (t u : Hy ℝ) :
    JetAt (level YY) kfield ‖flow s t u‖ (Function.uncurry (flow s)) (t, u) := by
  have y := (h.forward t).comp_centered (f := Prod.fst) (jcen (t,u)).fst pf
  have z := (h.backward u).comp_centered (f := Prod.snd) (jcen (t,u)).snd pf
  have a := y.bilinear isBoundedBilinearMap_matrix_mul.toContinuousLinearMap
    (.const (c := (inp s).K u t) (.refl _)) pf
  have b := a.bilinear isBoundedBilinearMap_matrix_mul.toContinuousLinearMap z pf
  simp only [mul_one, one_mul] at b
  obtain ⟨_, _, q⟩ := h.split
  refine b.congr ?_
  filter_upwards [q] with _ g
  apply Eventually.of_forall
  intro x
  change (inp s).K x.2 x.1 = (inp s).K t x.1 * _ * _
  rw [g.K_mul, g.K_mul]

lemma continuous : Ev (Continuous (Function.uncurry (flow s))) := by
  simp only [continuous_iff_continuousAt]
  exact ev_forall.mpr fun x => (h.full x.1 x.2).cd.mono (·.continuousAt)

lemma flows {t u : Hy ℝ} (ht : Ev (u ≤ t)) :
    JetAt (level YY) kfield 1 (Function.uncurry (flow s)) (t, u) := by
  obtain ⟨_, a, q⟩ := h.split
  exact (h.full t u).mono (.trans (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => (¡q).K_bound _ _ ¡ht)) a.level_bound)

variable [Scale]

lemma run [Low.Playback] [Play.Plant]
    (center : Hy (Plate → ℝ → Bridge.Shell)) (base : Hy (Plate → Symbols))
    (slope : Hy (Plate → Fld →ₗ[ℝ] Symbols)) :
    letI := mkMotor center base slope
    RunsMotor s := by
  let := mkMotor center base slope
  obtain ⟨c, a, q⟩ := h.split
  have d : Ev (pulseJets+100 ≤ kfield) := by upar
  refine {
    left := q.mono (·.slow_J)
    continuous := h.continuous
    identity := .of_forall Input.K_self
    cocycle := q.mono (fun b _ _ _ => b.K_mul ..)
    deriv := q.mono (fun b _ _ => b.K_hdr ..)
    fast := ?_
    flow_jet := fun ht => jet_of_lim ((h.flows ht).of_le (by upar))
    slow_jet := fun t => jet_of_lim ((h.slow t).of_le d)
    lift_jet := fun t => jet_of_lim ((h.lift_J t).of_le d)
    conn_jet := fun t => jet_of_lim ((h.connection t).of_le d) }
  intro t u ht
  have small : Real.exp (-10 * (t-u)) ≲[sub] Real.exp (-4 * (t-u)) :=
    .of_le (.of_forall (Real.exp_pos _).le) (filter_all _ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr ¡ht)))
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((a.level_bound.mono level_le_sub).mul_left small)
  filter_upwards [Play.Plant.rates, q, ht] with _ e g htu
  rw [inj, e]
  exact g.K_sub _ _ htu

lemma red : OnRed s := by
  have k : Ev (giant 1252 ≤ kfield) := by upar
  have d : Ev (giant 1252 ≤ depth) := by upar
  have e : Ev (∀ t, ((inp s).frame t).OK) := (lamp h).mono fun l t => (l.view trivial).ok
  refine {
    chart := ⟨.of_forall fun _ => rfl,
      fun hx => (h.charts hx).fst.val, fun hx => jet_of_lim ((h.charts hx).fst.of_le d),
      fun t _ hy _ n => jet_of_lim (h.space n t hy).fst⟩
    unchart := ⟨.of_forall fun _ => rfl,
      fun hx => (h.charts hx).snd.val, fun hx => jet_of_lim ((h.charts hx).snd.of_le d),
      fun t _ hy _ n => jet_of_lim (h.space n t hy).snd⟩
    left := e.mono (fun g _ => Frame.unchart_chart (g _))
    right := e.mono (fun g _ => Frame.chart_unchart (g _))
    cut := fun hy _ n => jet_of_lim ((VWarm.of_limit (.const _) hy).vJet
      (h.stdCut.map fun r => vFTag (Cusp.mask r)) n
      (.of_forall fun _ _ => ((mask_cd _).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt)).jetAt
    cut_one := ?_
    mixed := h.mixed
    mixed_jet := fun t => jet_of_lim ((h.mix t).of_le k) }
  intro y hy
  have lt := Budget.infinitesimal_level_iff.mp hy.1 _
    (h.stdCut.map (· / 2)) (h.cut_pos.mono (half_pos ·))
  simp only [abs_norm, sub_zero] at lt
  exact filter_all _ => mask_one ¡h.cut_pos (¡lt).le

end Nest
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.ShellGeo.cabin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo
