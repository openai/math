module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Arrangement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Glue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.LiftProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.ScaleBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Centers

/-!
# A local test for a smooth crossing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff SmoothBranching.FastInstances
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## The hidden site in launch units

The starting example, before using it to plant sites.
`Registry` assembles this input using
the asymptotically flat, closed-face construction in SmoothBranching.
-/

@[expose] public section

/-- Leave room for the join to other data in the witness annulus. -/
def aperture := {x : V 3 | rad x < 0.13}

def hasPatch : DevPred :=
  fun N g U σ => ∃ a : Patch ⟨⟨N, g, U⟩, σ⟩, a.Raw .future aperture

/-- A center with static end and an adjoint witness, inside an open
set of data admitting the patch. -/
class SeedAPI : Prop where
  seed : ∃ (k : ℕ) (u : Set Data) (c : Data) (m R : ℝ), WideOpen k u ∧ c ∈ u ∧
    c.StaticEnd m R ∧ Launch.SpliceWitness c ∧ ∀ d ∈ u, HasDev hasPatch d

end

/-!
## A patch from the workspace below the fold

The winning closed-face workspace has a smooth crossing below the fold:
pick a point of negative longitudinal coordinate on any nonexceptional
generator. We restrict the passage there and choose signals from the
timelike emitter.

Any approach from inside MG to such a crossing is eventually in the
domain determined by the aperture. Indeed all causal predecessors are
below the fold, trapping initial shadows in the first chamber's disk.
-/

section

open SmoothBranching.World

/-- Marking on the inner disk. -/
def Marked (w : Workspace) : Prop :=
  ∀ x ∈ disk, w.σ x = w.ic.symm (tx 0 x)

variable {w : Workspace}

lemma label (fr : w.Frame) (hm : Marked w) (hi : Function.Injective w.σ)
    (p) (neg : w.fold (w.σ p) < 0) : p ∈ aperture := by
  obtain ⟨mem, start⟩ := fr.range_σ.subset (mem_range_self p)
  have either : w.σ p ∈ w.I ∪ w.leg :=
    fr.i_union.symm.subset ⟨mem, start.ge,
      le_of_not_gt fun hp => start.not_gt (fr.ring_pos mem hp)⟩
  have inner := either.resolve_right fun h => neg.not_ge h.2.2
  let x := w.ic (w.σ p)
  have hx : x 0 = 0 := (fr.start_i inner).mp start
  have disk_x := (fr.ibox.mapsTo inner).2
  have s := hm (sp x) disk_x
  rw [← hx, tx_sp] at s
  have e := hi (s.trans (fr.ibox.left_inv inner))
  exact e ▸ (mem_disk.mp disk_x).trans_lt (by norm_num [rim])

abbrev world (w : Workspace) (M : Set w.N) : Mission :=
  ⟨⟨_, w.g, M⟩, w.σ⟩

lemma below (fr : w.Frame) {x y}
    (xy : w.g.Causal w.P x y) (neg : w.fold y < 0) : w.fold x < 0 := by
  rw [fr.same.causal_rel] at xy
  exact fr.fold_cut.past_neg (xy.mono (fr.PD.trans fr.DW)) neg

lemma in_zone [Lor.PathTheory] (fr : w.Frame) (hm : Marked w)
    {M} (mg : w.g.MG M w.σ) (sub : M ⊆ w.P)
    {x} (hf : x ∈ w.g.chronFuture M (range w.σ)) (neg : w.fold x < 0) :
    x ∈ zone (world w M) .future aperture := by
  refine ⟨hf, Lor.chronFuture_subset hf, ?_⟩
  rintro p (px | xp)
  · exact label fr hm mg.embedding.injective p (below fr (px.mono sub) neg)
  · exact (mg.cauchy.acausal.not_mem_chronFuture mg.toGoodOn
      ⟨_, mem_range_self p, xp⟩ hf).elim

lemma restrict_panels {N : Mfd 4} {g : Lor N} {M S P : Set N}
    (hs : g.Panels M (S ∩ frontier M)) (sub : P ⊆ S) (ho : IsOpen P) :
    g.Panels M (P ∩ frontier M) := by
  rintro x ⟨hx, hxf⟩
  obtain ⟨f, U, op, mem, cd, panels⟩ := hs x ⟨sub hx, hxf⟩
  refine ⟨f, U ∩ P, op.inter ho, ⟨mem, hx⟩, cd.mono inter_subset_left, ?_⟩
  rintro y ⟨hy, yp⟩
  simpa only [mem_inter_iff, and_iff_right yp, and_iff_right (sub yp)] using panels y hy

lemma patch_of_causal [Lor.PathTheory] (fr : w.Frame) (hm : Marked w)
    {M} (mg : w.g.MG M w.σ) {k winding H S Hstar B F a γ}
    (h : CausalFacts k winding w.g M w.σ w.P H S Hstar w.h B w.D F a γ)
    {z} (hz : z ∈ Hstar) (neg : w.fold z < 0) :
    hasPatch w.N w.g M w.σ := by
  -- Keep only the part of the smooth passage below the fold (plus all of MG).
  let R := {x ∈ S | w.fold x < 0}
  have oR : IsOpen R := ContinuousOn.isOpen_inter_preimage
    (fr.fold_cut.continuousOn.mono (h.smaller.trans (fr.PD.trans fr.DW)))
    h.smooth.vacuum.isOpen isOpen_Iio
  let P := M ∪ R
  have sub : P ⊆ S := union_subset h.smooth.subset (fun _ hx => hx.1)
  have op : IsOpen P := mg.isOpen.union oR
  obtain ⟨zs, zf⟩ := h.smooth.frontier_eq.symm.subset hz
  have zH := (h.retained.symm.subset hz).2
  have good := fr.regular.toGoodOn

  -- Pick flashes in the strict future of the slice, with |K| > n.
  have emit := h.emitters true
  have sig := h.signals true
  have early : Ioo (a true) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT emit.neg
  have flashes (n : ℕ) : ∃ p ∈ w.g.chronFuture M (range w.σ), n < |w.g.kretsch p| ∧
      ∀ y ∈ H, w.g.Chron w.P p y := by
    obtain ⟨t, hk, ht, hf⟩ := ((emit.k n).and_eventually
      ((eventually_mem_set.mpr early).and sig.late)).exists
    exact ⟨_, hf, hk, sig.reach t ht⟩
  choose p pf pk reach using flashes

  refine ⟨⟨P, p⟩, {
    sub := subset_union_left
    ricciFlat := h.smooth.vacuum.toRicciFlat.mono op sub
    strong := h.smooth.strong.mono sub
    nonempty := ⟨z, Or.inr ⟨zs, neg⟩, zf⟩
    panels := restrict_panels (h.smooth.frontier_eq.symm ▸ h.panels) sub op
    blowup := tendsto_atTop_mono (fun n => (pk n).le) tendsto_natCast_atTop_atTop
    mem n := in_zone fr hm mg h.full.subset (pf n)
      (below fr ((reach n z zH).causal good) neg)
    near := ?_
  }⟩
  -- The final claim for nearby points: each flash reaches the horizon
  -- chronologically; paths from it to nearby points of MG stay in MG.
  rintro n x ⟨xp, xf⟩
  have xr : x ∈ R := (show x ∈ M ∨ x ∈ R from xp).resolve_left
    (mg.isOpen.frontier_eq.subset xf).2
  have xH := h.full.frontier_eq.subset ⟨h.smaller (sub xp), xf⟩
  filter_upwards [oR.mem_nhds xr, (reach n x xH).eventually_right good fr.regular.isOpen]
    with y yr reaches ym
  have py := h.full.past.chron good reaches ym
  obtain ⟨q, hq, qp⟩ := pf n
  exact ⟨in_zone fr hm mg h.full.subset ⟨q, hq, qp.trans py⟩ yr.2,
    py.causal mg.toGoodOn⟩

theorem extract [Lor.PathTheory] {r d gi ge rp G F s p} (hm : Marked w)
    (win : w.WinsA r d gi ge rp G F s p) : HasDev hasPatch d := by
  obtain ⟨a, γ, chips⟩ := win.chips
  obtain ⟨_, h, -⟩ := win.conclusion a γ chips
  -- Take a nonexceptional generator; at negative times it's in
  -- the annular chamber, below the fold.
  obtain ⟨_, ⟨_, θ⟩, ⟨_, hθ⟩, _⟩ := h.smooth.nonempty

  let t : ℝ := -1
  have ht : t < 0 := neg_neg_of_pos one_pos
  have sol := win.sol
  refine ⟨_, _, _, _, win.mg, sol.data, patch_of_causal sol.toFrame hm win.mg h
    ⟨(t, θ), ⟨ht.trans zero_lt_one, hθ⟩, rfl⟩ ?_⟩
  rw [w.cylinder_e_neg _ _ ht]
  let q := G.cyl (t, θ.val)
  have hr := rad_eq_one.mpr θ.2
  have qm := (sol.e_full (sol.basic.cyl_mem ht.le hr) (sol.basic.gap_cyl ht.le hr).le).1
  have qe := sol.ebox.mapsTo_symm qm
  have early : w.t (w.ec.symm q) < 0 := by
    rw [Workspace.t, sol.ebox.right_inv qm]
    exact ht
  refine lt_of_le_of_ne (sol.e_union.subset (Or.inl qe)).2.2 ?_
  exact fun eq => early.ne ((sol.fold_e qe).mp eq)

end

/-!
## Keeping the patch through launch

Like the original programmable-visibility proof, but at the run stage
use a localized conclusion; across the launch neighborhood, keep only
that conclusion.
-/

section

open SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Glue SmoothBranching.Middle

lemma marking {L : Layout} {k gi ge s c d} (h : L.Ok k gi ge s c d) :
    Marked (L.world c s) := by
  intro x hx
  have hd : x ∈ baseDisk := (radClock_nonpos.mpr hx).trans (by norm_num)
  rw [h.σ_eq, h.base.σ_disk hd]
  exact (h.base.ic_symm (h.base.trim.extent.slice_mem.mpr hd)).symm

attribute [local instance] makeWorlds

public theorem launched [Lor.PathTheory]
    [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts] [LayoutsOK]
    [Closed.Passage] [Skies] [Strips] [EmitterStart] [WinA] :
    ∀ᶠ n in atTop, HasDev hasPatch (Run.d n) := by
  filter_upwards [LayoutsOK.ok, WinA.success] with n h win
  exact extract (marking h) win

end

section

open SmoothBranching.Launch SmoothBranching.Interior

public theorem success [Target] [BaseStation] [BiGauge] [BiSeries] [Scene]
    [LaunchBase] [RestMass] [ReadyToSplice] [Matches] [WideAPI] [StrongLift] [RestTail]
    [Past.Stability] [CentersQuiet] [Ana.AnalyticDatumAPI] [Constraint.KID_API] [PositiveAPI]
    (ok : ∀ d : ℕ → Data,
      letI : Run := Target.run d
      ∀ [FlatRun] [LaunchMode] [LaunchConvergence] [StrongConvergence]
        [WaveRequest] [WaveLaunch], ∀ᶠ n in atTop, HasDev hasPatch (d n)) :
    SeedAPI := by
  obtain ⟨c, hc⟩ := ReadyToSplice.centers
  obtain ⟨n, k, h⟩ := (success_quiet (conclusion := fun _ => hasPatch)
    (fun d _ _ _ _ _ _ => (ok d).mono fun _ hd _ => hd) c hc).exists
  obtain ⟨u, _, _, hu, _, _, _, works, _, center, _, witness⟩ := h k le_rfl
  obtain ⟨m, R, _, tail, cu, -⟩ := center
  exact ⟨k, u, c n, m, R, hu, cu, tail, (witness _ cu).1, works⟩

end

/-! ## Reversing a maximal Cauchy development -/

public section

variable {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N} {k : ℕ∞ω}

theorem data_reverse [SurfaceAPI] (h : g.DevAt k U σ) :
    g.reverse.data σ = (g.data σ).flipK := by
  funext x
  exact Prod.ext rfl (Lor.reverse_dataK (M := flat 3) (g := g) (f := σ) (x := x)
    (h.good _ (h.mem x)) (h.spacelike x))

variable [Lor.PathTheory] [Lor.LimitAPI]

theorem devAt_reverse (h : g.DevAt k U σ) : g.reverse.DevAt k U σ :=
  ⟨h.toVacuum.reverse, h.cd, h.embedding, h.spacelike, h.cauchy.reverse⟩

theorem MG_reverse [SurfaceAPI] (h : g.MG U σ) : g.reverse.MG U σ := by
  refine ⟨devAt_reverse h.toDev, ?_⟩
  intro _ _ _ _ dev eq
  obtain ⟨f, hf, mark⟩ := h.terminal40 (devAt_reverse dev) (by
    rw [data_reverse dev, eq, data_reverse h.toDev, Data.flipK_flipK])
  exact ⟨f, by simpa only [Lor.reverse_reverse] using hf.reverse, mark⟩

end

/-! ## Getting both directions from a future example -/

section

variable [Lor.PathTheory] [Lor.LimitAPI] [SurfaceAPI]

lemma past_of_future {B : Ball} {d : Data} (h : model B .future d.flipK) :
    model B .past d := by
  obtain ⟨E, he, ho, hc, X, mg, hd, a, ra⟩ := h
  let Y : Mission := { X with g := X.g.reverse }
  refine ⟨E, he, ho, hc, Y, MG_reverse mg, ?_, ⟨a.P, a.signal⟩, ?_⟩
  · have eq : Y.data = X.data.flipK := data_reverse mg.toDev
    intro x hx
    rw [eq]
    change ((X.data x).1, -(X.data x).2) = _
    rw [hd hx]
    exact Prod.ext rfl (neg_neg _)
  have g : Dir.past.orient Y.g = X.g := X.g.reverse_reverse
  have zeq : zone Y .past E = zone X .future E := by
    have deq : Y.domain E = X.domain E := by
      have seq : Y.shadow = X.shadow := by
        ext
        change X.g.reverse.Causal X.U _ _ ∨ X.g.reverse.Causal X.U _ _ ↔ _
        rw [Lor.reverse_Causal, Lor.reverse_Causal]
        exact or_comm
      rw [Mission.domain, seq]
      rfl
    rw [zone, deq, g]
    rfl
  refine ⟨ra.sub, ra.ricciFlat.reverse, ra.strong.reverse, ra.nonempty, ?_, ra.blowup, ?_, ?_⟩
  · rw [g]; exact ra.panels
  · rw [zeq]; exact ra.mem
  · rw [g, zeq]; exact ra.near

/-- Test stability just in the ball. -/
def Persists (B : Ball) (s : Dir) (d : Data) : Prop :=
  ∀ {I : Type} {l : Filter I} {v : I → Data}, (∀ᶠ i in l, (v i).SmoothVac) →
    TendsCOn ∞ l v d B.disk → ∀ᶠ i in l, model B s (v i)

lemma persists_flip {B : Ball} {d : Data} (h : Persists B .future d) :
    Persists B .past d.flipK := by
  intro I l v hv ht
  refine (h (hv.mono fun _ hi => hi.flipK) ?_).mono fun _ => past_of_future
  intro x hx
  simpa only [Data.flipK_flipK] using (ht x hx).data_flipK

theorem directions
    (future : ∀ (B : Ball) (n : ℕ) {ε : ℝ}, 0 < ε → ∃ d : Data,
      Insert.Donor B n ε d ∧ Insert.Donor B n ε d.flipK ∧ Persists B .future d) :
    ModelAPI := by
  constructor
  intro B _ s n ε hε
  obtain ⟨d, hd, hp⟩ : ∃ d, Insert.Donor B n ε d ∧ Persists B s d := by
    obtain ⟨d, hd, hd', hp⟩ := future B n hε
    cases s
    · exact ⟨d, hd, hp⟩
    · exact ⟨_, hd', persists_flip hp⟩
  refine ⟨d, hd, fun _ eq _ _ _ hv ht => hp hv ?_⟩
  intro x hx
  exact (ht x trivial).congr (Eventually.of_forall fun _ => rfl)
    (eventually_of_mem (B.isOpen_disk.mem_nhds hx) fun _ hy => eq (B.disk_sub hy))

end

/-!
## Putting the seed in the unit ball

Only need the seed on the disk: nearby data can be joined to its tail
in the witness annulus, staying in the seed neighborhood. Thus get a
crossing whose approach depends only on the common inner data.
-/

section

open Joint.Insert

def unitDisk : Ball := ⟨0, 1, one_pos⟩

lemma aperture_connected : IsConnected aperture := by
  have h : Convex ℝ aperture := by
    intro x hx y hy a b ha hb sum
    refine (rad_add_le ..).trans_lt ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact convex_Iio (0.13 : ℝ) (show rad x < _ from hx) (show rad y < _ from hy) ha hb sum
  exact h.isConnected ⟨0, rad_zero.trans_lt (by norm_num)⟩

lemma eventually_mem [WideAPI] {k u c} (hu : WideOpen k u) (hc : c ∈ u)
    {I : Type} {l : Filter I} {v : I → Data} (hv : ∀ᶠ i in l, (v i).SmoothVac)
    (ht : TendsCOn ∞ l v c univ)
    {R : ℝ} (tail : ∀ᶠ i in l, ∀ x, R ≤ rad x → v i x = c x) :
    ∀ᶠ i in l, v i ∈ u := by
  obtain ⟨ε, hε, he⟩ := hu.isOpen _ hc
  filter_upwards [hv, (WideAPI.equal_tail (j := k)
    (fun x => (ht x trivial).of_le (by exact_mod_cast le_top)) tail).eventually
      (gt_mem_nhds hε)] with i hi heq
  exact he _ (Wide.of_sub hi (hu.wide _ hc) (heq.trans_le le_top)) heq

lemma local_site [SeedAPI] [WideAPI] [GlueAPI] :
    ∃ (c : Data) (m R : ℝ), c.SmoothVac ∧ c.StaticEnd m R ∧ Persists unitDisk .future c := by
  obtain ⟨k, u, c, m, R, hu, hc, static, ⟨W, wn, wo, wb, witness⟩, ok⟩ := SeedAPI.seed
  have cv := (hu.wide _ hc).toSmoothVac
  refine ⟨_, _, _, cv, static, ?_⟩
  intro I l v hv ht
  have wit : Witness c (shell 0 0.13 0.132) := by
    refine ⟨W, wo, wn, fun x hx => ?_, witness⟩
    obtain ⟨x1, x2⟩ := wb x hx
    change 0.13 ≤ rad (x - 0) ∧ rad (x - 0) ≤ 0.132
    rw [sub_zero]
    exact ⟨le_trans (by norm_num) x1.le, x2.le⟩
  obtain ⟨z, hz, joined⟩ := GlueAPI.zip (R := 1)
    (by norm_num) (by norm_num) (by norm_num) cv wit
    (hv.mono fun _ hi => hi.on _) ht
  have mem := eventually_mem hu hc (joined.mono fun _ hi => hi.1) hz (R := 1)
    (joined.mono fun _ hi x hx => hi.2.2 (by
      change 0.132 < rad (x - 0)
      rw [sub_zero]
      exact lt_of_lt_of_le (by norm_num) hx))
  filter_upwards [joined, mem] with i hi hmem
  obtain ⟨_, _, _, _, mg, data, patch⟩ := ok _ hmem
  refine ⟨aperture, ?_, isOpen_lt continuous_rad continuous_const, aperture_connected,
    ⟨⟨_, _, _⟩, _⟩, mg, ?_, patch⟩
  · intro x hx
    change rad (x - 0) < 1
    rw [sub_zero]
    exact lt_trans (show rad x < 0.13 from hx) (by norm_num)
  · unfold Mission.data
    rw [data]
    simpa only [aperture, sub_zero] using hi.2.1

end

/-!
## Planting the example at a small length scale

`inspect`: express ambient data in the example's coordinates and units;
`plant`: express example data in ambient coordinates and units.
-/

section
open SmoothBranching.Extensions

def embed (c : V 3) (a : ℝ) (x : V 3) := c + a • x

def offset (c : V 3) (a : ℝ) := -(a⁻¹ • c)

def inspect (c : V 3) (a : ℝ) (d : Data) : Data := fun x =>
  ((d (embed c a x)).1, a • (d (embed c a x)).2)

def plant (c : V 3) (a : ℝ) (d : Data) : Data :=
  inspect (offset c a) a⁻¹ d

variable {a : ℝ} {d : Data}

lemma coordinates (c : V 3) (x : V 3) :
    embed (offset c a) a⁻¹ x = a⁻¹ • (x - c) := by
  rw [embed, offset, smul_sub, neg_add_eq_sub]

def placement (c : V 3) (ha : 0 < a) : V 3 ≃ₜ V 3 where
  toFun := embed c a
  invFun := embed (offset c a) a⁻¹
  left_inv x := by rw [coordinates, embed, add_sub_cancel_left, inv_smul_smul₀ ha.ne']
  right_inv x := by rw [coordinates, embed, smul_inv_smul₀ ha.ne', add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_id.const_smul a)
  continuous_invFun := continuous_const.add (continuous_id.const_smul a⁻¹)

lemma left_inv (c : V 3) (ha : 0 < a) (x : V 3) :
    embed (offset c a) a⁻¹ (embed c a x) = x :=
  (placement c ha).left_inv x

/-- Put unit-disk points inside the donor ball. -/
lemma place {B : Ball} (ha : 0 < a) (h : a ≤ B.r) :
    MapsTo (embed B.c a) unitDisk.disk B.disk := by
  intro x hx
  change rad (x - 0) < 1 at hx
  rw [sub_zero] at hx
  change rad (_ - _) < _
  rw [embed, add_sub_cancel_left, rad_smul, abs_of_pos ha]
  exact (mul_lt_of_lt_one_right ha hx).trans_le h

lemma inspect_plant (c : V 3) (ha : 0 < a) :
    inspect c a (plant c a d) = d := by
  funext x
  simp only [plant, inspect, left_inv _ ha, smul_inv_smul₀ ha.ne', Prod.mk.eta]

lemma plant_agree {c : V 3} (ha : 0 < a) {v : Data} {E : Set (V 3)}
    (eq : EqOn d (inspect c a v) E) :
    EqOn (plant c a d) v (embed c a '' E) := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [plant, inspect, left_inv _ ha, eq hx, inv_smul_smul₀ ha.ne', Prod.mk.eta]

lemma inspect_vac [CurvatureAPI] (c : V 3) (ha : 0 < a) (hd : d.SmoothVac) :
    (inspect c a d).SmoothVac := by
  change Data.SmoothVac (fun x => (d.h (c + a • x), a • d.k (c + a • x)))
  rw [← Mission.focus_data ha]
  exact (Attach.Host.vac_pullback (Mission.focus_symm_cd ha c) (Mission.focus_cd ha c) hd).scale
    (inv_ne_zero ha.ne')

lemma inspect_tends {B : Ball} (ha : 0 < a) (h : a ≤ B.r)
    {I : Type} {l : Filter I} {v : I → Data}
    (ht : TendsCOn ∞ l v (plant B.c a d) B.disk) :
    TendsCOn ∞ l (fun i => inspect B.c a (v i)) d unitDisk.disk := by
  rw [← inspect_plant (d := d) B.c ha]
  intro x hx
  have cd : ContDiffAt ℝ ∞ (embed B.c a) x :=
    contDiffAt_const.add (contDiffAt_id.const_smul a)
  exact (cd.tendsCAt.andThen (ht _ (place ha h hx))).andThen
    (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul a)).tendsCAt

/-! ### Small discrepancy on the rim

By staticity, there we just have the Schwarzschild formula with mass
scaled to zero.
-/

lemma formula {m R : ℝ} (tail : d.StaticEnd m R)
    {c x : V 3} (ha : 0 < a) (hx : a * R ≤ rad (x - c)) :
    plant c a d x = Data.schwarzschild (a * m) (x - c) := by
  rw [plant, inspect, coordinates, tail, Data.schwarzschild, Data.schwarzschild]
  · simp only [smul_zero, rad_smul, abs_of_pos (inv_pos.mpr ha)]
    rw [show m / (2 * (a⁻¹ * rad (x - c))) = a * m / (2 * rad (x - c)) by
      rw [mul_left_comm (2 : ℝ), div_mul_eq_div_div, div_inv_eq_mul, mul_comm m a]]
  · rwa [rad_smul, abs_of_pos (inv_pos.mpr ha), le_inv_mul_iff₀ ha]

lemma tends {m R : ℝ} (tail : d.StaticEnd m R)
    {c x : V 3} (hx : 0 < rad (x - c)) :
    TendsCAt ∞ (𝓝[>] (0 : ℝ)) (fun a => plant c a d) Data.euclidean x := by
  let approx (z : ℝ × V 3) := Data.schwarzschild (z.1 * m) (z.2 - c)
  have rad_cd : ContDiffAt ℝ ∞ (fun z : ℝ × V 3 => rad (z.2 - c)) (0, x) :=
    (contDiffAt_rad (rad_eq_zero.not.mp hx.ne')).comp (f := fun z : ℝ × V 3 => z.2 - c) (0, x)
      (contDiffAt_snd.sub contDiffAt_const)
  have cd : ContDiffAt ℝ ∞ approx (0, x) :=
    (((contDiffAt_const.add ((contDiffAt_fst.mul contDiffAt_const).div
      (contDiffAt_const.mul rad_cd) (mul_pos zero_lt_two hx).ne')).pow 4).smul
      contDiffAt_const).prodMk contDiffAt_const
  have start : TendsCAt ∞ (𝓝[>] (0 : ℝ)) (fun a y => (a, y)) (fun y => (0, y)) x :=
    (tendsCAt_const (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk tendsCAt_id
  refine (start.andThen cd.tendsCAt).congr ?_ ?_
  · have small : ∀ᶠ z : ℝ × V 3 in 𝓝 (0, x), z.1 * R ≤ rad (z.2 - c) :=
      ((continuousAt_fst.mul continuousAt_const).eventually_lt rad_cd.continuousAt
        ((zero_mul R).trans_lt hx)).mono fun _ => le_of_lt
    rw [nhds_prod_eq] at small
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin,
      small.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl)]
      with z ha h using (formula tail ha h).symm
  · exact Eventually.of_forall fun _ => by simp [approx, Data.schwarzschild, Data.euclidean]

open Joint.Insert

/-- Both orientations are donors when planted sufficiently small. -/
lemma shrink [CurvatureAPI] {m R : ℝ} (hd : d.SmoothVac) (tail : d.StaticEnd m R)
    (B : Ball) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ B.r ∧ Donor B n ε (plant B.c a d) ∧
      Donor B n ε (plant B.c a d).flipK := by
  have hv : ∀ᶠ a in 𝓝[>] (0 : ℝ), (plant B.c a d).SmoothVac :=
    eventually_mem_nhdsWithin.mono fun _ ha => inspect_vac _ (inv_pos.mpr ha) hd
  have ht : TendsCOn ∞ (𝓝[>] (0 : ℝ)) (fun a => plant B.c a d) Data.euclidean
      (shell B.c B.r (4 * B.r)) :=
    fun _ hx => tends tail (B.pos.trans_le hx.1)
  have ht' : TendsCOn ∞ (𝓝[>] (0 : ℝ)) (fun a => (plant B.c a d).flipK) Data.euclidean
      (shell B.c B.r (4 * B.r)) := by
    have eq : Data.euclidean.flipK = Data.euclidean := by
      funext x
      exact Prod.ext rfl neg_zero
    rw [← eq]
    exact fun _ hx => (ht _ hx).data_flipK
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [Ioc_mem_nhdsGT B.pos,
    eventually_donor n hε (hv.mono fun _ h => h.on _) ht,
    eventually_donor n hε (hv.mono fun _ h => h.flipK.on _) ht']
    with a ha h h' using ⟨ha.1, ha.2, h, h'⟩

end

/-! ## Model crossings can be planted in any ball -/

open SmoothBranching.ADS.End.Rescale

/-- Fit a unit example into the donor ball. -/
lemma placed [SurfaceAPI] {a : ℝ} (ha : 0 < a) {B : Ball} (fits : a ≤ B.r)
    {d : Data} (h : model unitDisk .future (inspect B.c a d)) :
    model B .future d := by
  obtain ⟨E, he, ho, hc, X, mg, data, p, raw⟩ := h
  let E' := embed B.c a '' E
  let b := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  let v := offset B.c a
  refine ⟨E', image_subset_iff.mpr ((place ha fits).mono_left he),
    (placement B.c ha).isOpenMap _ ho,
    hc.image _ (placement B.c ha).continuous.continuousOn,
    X.zoom b v, mg.zoom hb v, ?_, ⟨p.P, p.signal⟩, ?_⟩
  · rw [mg.zoom_data hb v]
    exact plant_agree ha data
  have cones := X.zoom_cones hb v
  have pos := sq_pos_of_pos (inv_pos.mpr hb)
  have zeq : zone (X.zoom b v) .future E' = zone X .future E := by
    have ee : E' = Mission.focus hb v ⁻¹' E :=
      (placement B.c ha).image_eq_preimage_symm _
    rw [zone, orient_future, cones.chronFuture, X.zoom_slice hb, ee, X.zoom_domain hb]
    rfl
  refine ⟨raw.sub, raw.ricciFlat.scale pos, ?_, raw.nonempty, panels pos raw.panels, ?_, ?_, ?_⟩
  · rw [cones.stronglyCausal]; exact raw.strong
  · change Tendsto (fun n => |(X.g.scale (b⁻¹ ^ 2)).kretsch (p.signal n)|) _ _
    simp only [kretsch pos.ne', abs_mul, abs_sq]
    exact raw.blowup.const_mul_atTop (sq_pos_of_pos (inv_pos.mpr pos))
  · rw [zeq]; exact raw.mem
  · rw [orient_future, zeq, cones.causal_rel]; exact raw.near

public theorem modelAPI [Lor.PathTheory] [Lor.LimitAPI] [SurfaceAPI] [CurvatureAPI]
    [WideAPI] [Insert.GlueAPI] [SeedAPI] : ModelAPI := by
  apply directions
  intro B n ε hε
  obtain ⟨_, _, _, hd, tail, hp⟩ := local_site
  obtain ⟨a, ha, fits, h₁, h₂⟩ := shrink hd tail B n hε
  refine ⟨_, h₁, h₂, fun hv ht => ?_⟩
  exact (hp (hv.mono fun _ => inspect_vac _ ha) (inspect_tends ha fits ht)).mono
    fun _ => placed ha fits

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.LocalModel.modelAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.LocalModel
