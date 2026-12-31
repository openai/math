module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XStitchDefs

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- end internal

/-!
# Entering the annular collar

Stitching an approximation coming from outside with the slow
fields in the filled collar. In addition to the high accuracy here,
it will be important to retain the *exact* slow field around the
tapes so as to transfer the tape geometry.
See `StitchDefs`, `stitch`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate

open scoped Tactic.Generic

open ER Cyl Filter Topology

-- begin internal

/-! ### Collar construction (EXLow.5)

On work 60, gStar minus waves is close to gHost to many orders.
Indeed, in the cavity between wedge and work, no tapes are present,
so use the comparisons to station. Smooth this slow difference field
(gStar minus waves), retaining high accuracy through `cuffOrder`.

Switch to this field through the cuff using an inverse-subpower collar.
Further switch (a narrow cutoff with the same bandwidth as above)
to gHost on the wedge part of the cuff, so the halo can see exactly its
original host. This second change happens within the wedge and away
from the axis, so it is of high accuracy and within bandwidth too.
-/

namespace Sewing
open scoped Dominance Price

open Set Wedge View

structure Good [Epoch] : Prop where
  n : Nominal
  w : Wedges
  m : MarkersX
  u : UncutBook tuned
  t : TapeBook tuned
  ws : Workshop
  r : Reels

theorem tuned_unit [Epoch] : Ev (‖tuned‖ ≤ 1) :=
  Ev.all tuned_norm

theorem good : Usually Good := by
  generic e =>
    exact ⟨demand% nominal, demand% wedges, demand% markersX,
      (demand% uncutBook) _ tuned_unit, (demand% tapeBook) _ tuned_unit,
      demand% workshop, demand% reels⟩

variable [Epoch]

/-! ### Estimate tools -/

theorem hs {f : ℋ TenF} {n : ℕ∞} {c : ℋ (Fin 4 → ℝ)} {x : ℋ (X 4)} {y : ℋ ℝ}
    (h : K.g.Sym n f x c y) : H.g.Sym n f x c y :=
  ⟨h.uc, fun w hw _ => by dominance only [h.bound w hw]⟩

theorem hlow {f : ℋ TenF} {s : ℋ (Set (X 4))} {n : ℕ} {b b' : ℝ}
    (h : (of K s).Low n b f) (hle : b ≤ a * b') : (of H s).Low n b' f :=
  low_of.mpr fun _ hx => (hs (low_of.mp h _ hx)).mono (by dominance only [hle])

section
variable {φ : ℋ (X 4 → ℝ)} {f : ℋ TenF} {n : ℕ} {b c : ℝ}

theorem patch_low (hφ : (all H _).Low n b φ)
    (hf : (of H (tsupport φ)).Low n c f) :
    (all H _).Low n (b+c) (fun x => φ x • f x) :=
  .of_support ((hf.smul_left (hφ.restrict bare_sub_all)).restrict fun _ hx =>
    ⟨hx.2.mono (fun h => tsupport_smul_subset_left φ f h), .refl⟩)

theorem patch_band (hφ : (all H _).Band 0 c 0 φ)
    (hf : (of H (tsupport φ)).Band 0 c 0 f) :
    (all H _).Band 0 c 0 (fun x => φ x • f x) :=
  .of_supported ((hf.smul_left (hφ.restrict bare_sub_all)).grow (by norm_num))
    (.all fun h => tsupport_smul_subset_left φ f h)

end

/-! ### Through the cavity

A halo point in work is in the wedge. Indeed if not then it is
near-axis, so the halo sits in |v| < O(1)ρ and cannot breach the
upper barrier. Throughout the cavity there is thus no tape.
-/

local macro "level_ok" : tactic => `(tactic| norm_num [levels])

variable (G : Good)
include G

theorem halo {A : ℋ Rail} {t : ℋ ℝ} {x : ℋ (X 4)}
    (h : FitsCase A t x (chartInv x)) {a : ℝ} (ha : a ∈ levels) :
    Ev (x ∈ work a → x ∈ wedge a) := by
  let D : ℋ Drum := play chart a
  let z : ℋ (X 4) := chartInv x
  obtain ⟨_, hw⟩ := G.w.geom
  suffices hb : Ev (‖D.rel z‖ < rimPatch → D.v z ≤ D.hi (D.θ z)) by
    evt [hb, hw]
    have l := hw.level a ha
    exact fun hx => (l.wedge_mem x).2 ⟨(l.full x).1 hx, hb⟩
  apply Ev.imp_iff.mpr
  intro hp
  have hc : Cv (D.rel z) 0 :=
    squeeze_zero_norm' (hp.mono fun h => h.le) G.w.patchCv
  obtain ⟨C, hC⟩ : ordinary.Dom (D.v z) (D.ρ z) := h.cuff hc
  evt [hw, hp, hC, G.w.widthLarge ((C+1)/(0.01*a))] with hw hp hC hb
  have s : D.Sound := (hw.play hw.near a ha).sturdy.toSound
  have e := s.ρ_nonneg z
  have small : D.ρ z < 1 := s.patch_ρ ((X.norm_tail_le _).trans hp.le)
  have hpos : 0 < 0.01*a := by price only [ha.1]
  have hc' : C ≤ D.upper - 1 := le_sub_iff_add_le.mpr ((div_le_iff₀' hpos).mp hb)
  rw [Real.norm_eq_abs, abs_of_nonneg e] at hC
  exact (le_abs_self _).trans (hC.trans (Weights.mul_le_barrier s.weights small.le hc'))

abbrev seen : ℋ (Set (X 4)) := album.zone (uTubeOn tuned)

theorem innerProduct {i : ℋ Kit.Lens} (hi : Ev i.Ok) :
    ((uReel tuned).reed i).InnerProduct (rail i) ((uReel tuned).seed i) :=
  G.ws.inner hi (G.t.full.inner hi) (G.t.full.seed hi)

abbrev exactHost : ℋ (X 4 → Prop) :=
  fun x => gHost =ᶠ[𝓝 x] (uLoomOn tuned).G

theorem haloHost {A : ℋ Rail} {t : ℋ ℝ} {x : ℋ (X 4)}
    (h : FitsCase A t x (chartInv x)) : Ev (exactHost x) := by
  obtain ⟨_, hw⟩ := G.w.geom
  evt [hw, h.aligned, G.t.part.extends_host] with hw ha e
  have ci : ContinuousAt chartInv x :=
    (Source.unchart_reg (hw.near.reg _ trivial) ((hw.fits hw.near).valid _)).continuousAt
  exact Filter.mem_of_superset (ci (mem_interior_iff_mem_nhds.mp ha)) fun y hy =>
    (congrArg gHost (hw.right y)).symm.trans (e hy.1)

theorem tapes : Ev (∀ x ∈ work 60 ∩ seen, x ∈ wedge 60 ∧ exactHost x) := by
  suffices h : Ev (∀ i ∈ album.active, ∀ y ∈ (album i).box,
      let x := album.place (uTubeOn tuned) i y
      x ∈ work 60 → x ∈ wedge 60 ∧ exactHost x) by
    evt [h]
    rintro x ⟨hx, hz⟩
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hz
    obtain ⟨hi, y, hy, rfl⟩ := mem_iUnion.mp hi'
    exact h i hi y hy hx
  refine Ev.forall_imp.mpr fun i hi =>
    Ev.forall_imp.mpr fun y hy => ?_
  have ht : On (rail i) y := by
    evt [G.ws.legit, hi, hy] with hl hi hy
    exact ⟨hy.1, hy.2.1, hy.2.2.trans (sub_le_self _ (hl.width i hi).le)⟩
  have hf := ((innerProduct G hi).placed ht).2.1
  evt [halo G hf (a := 60) (by level_ok), haloHost G hf] with h h'
  exact fun hx => ⟨h hx, h'⟩

theorem sound : Ev (album.Sound (uTubeOn tuned)) :=
  (G.r.support G.t.full.toValid G.t.center).sound.mono fun h => h.sound

theorem silent : Ev (∀ x, x ∉ seen → uWavesOn tuned =ᶠ[𝓝 x] 0) :=
  (sound G).mono fun h _ hx => by
    unfold uWavesOn Ribbon.Album.waves
    exact h.absent hx _

theorem host_close :
    (of H (work 60)).Low kHost (-0.55) (gHost - station.g .inner) :=
  low_of.mpr fun x hx => hs (G.u.raw.host.close_tube x (hx.mono fun h => h.1))

theorem host_low :
    (of H (work 60)).Low kHost 0 gHost :=
  low_of.mpr fun x _ => by
    simp only [Real.rpow_zero]
    exact (G.u.raw.host.low x).of_ordinary

/-- Extracted slow field. -/
def slowField : ℋ TenF := gStar - uWavesOn tuned

/-- Accuracy reserve for stitching. -/
@[price_unfold] def budget : ℝ := 2000000*lowX

theorem in_wedge [Ladder] :
    (of H (wedge 60)).Low (root / 7) (-budget) (slowField - gHost) :=
  (hlow G.n.wedge_low (by price only)).congr <| G.t.total.mono fun h => by
    change gStar - gUOn tuned = gStar - uWavesOn tuned - gHostOn tuned
    rw [h, add_comm, ← sub_sub]

/-- Comparison to the raw host. -/
theorem through [Ladder] :
    (of H (work 60)).Low (root / 7) (-0.31) (slowField - gHost) := by
  let Q := of H (work 60 \ wedge 60)
  have hQ : Q.Low (root / 7) (-0.31) (slowField - gHost) := by
    have hn := G.n.cavity_close 60 (by evt []; norm_num)
    have hs : Q.Sub (of H (work 60)) := of_sub (Ev.all (fun h => h.1))
    apply ((hlow (hn.lower (by price only)) (by price only)).sub
      ((host_close G).weaken hs (by unfold kHost; price only) (by price only))).germ
    intro x hx
    evt [tapes G, silent G, hx] with h s hx
    have hz := s x (fun hz => hx.2 (h x ⟨hx.1, hz⟩).1)
    filter_upwards [hz] with y hy
    simp only [Pi.sub_apply, slowField, hy, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
  intro x hx
  by_cases hw : Ev (x ∈ wedge 60)
  · exact (in_wedge G).grow (by price only) x hw
  · exact hQ x (hx.and (Ev.not_iff.mpr hw))

/-! ### Collar geometry and bandwidth -/

@[price_unfold] def softness : ℝ := 0.1 * hostX

/-- Width for outer blend. -/
def broad : ℋ ℝ := rimDelta ^ 2
/-- Width for blurring and inner blend. -/
def fine : ℋ ℝ := H.val ^ (-softness)

omit G in
theorem soft_pos : 0 < softness :=
  mul_pos (by norm_num) (Epoch.tiny_pos _)

omit G in
theorem fine_mag : H.Mag (-softness) fine := by
  unfold fine; dominance only

omit G in
theorem fine_pos : Ev (0 < fine) := by
  unfold fine; dominance only

theorem broad_mag : H.Mag 0 broad := by
  unfold broad; dominance only [G.m.delta]

theorem broad_pos : Ev (0 < broad) :=
  G.w.deltaPos.mono fun h => pow_pos h _

theorem finer : Ev (fine ≤ broad) := by
  dominance only [soft_pos, fine_mag, broad_mag G, broad_pos G]

theorem margin {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b) :
    Ev (∀ x ∈ work a, Metric.closedBall x (2 * broad) ⊆ work b) := by
  obtain ⟨C, hw⟩ := G.w.geom
  have c1 : 1 ≤ C := Ev.const_iff.mp (hw.mono fun h => h.one_le)
  have he : 0 < (b-a)/C/2 := by price only [c1, hab]
  have hs : Ev (rimDelta ≤ (b-a)/C/2) := G.w.deltaCv.eventually (ge_mem_nhds he)
  evt [hw, hs]
  intro x hx
  refine (Metric.closedBall_subset_closedBall ?_).trans
    (((hw.work a ha).margin b hb hab x hx).trans interior_subset)
  unfold broad
  price only [hs, hw.delta, c1]

def backdrop : ℋ (X 4 → ℝ) := fog cuff broad
def overlay : ℋ (X 4 → ℝ) := fog (cuff ∩ wedge 35) fine

theorem periodic :
    Ev (Periodic backdrop Δ ∧ Periodic overlay Δ) := by
  obtain ⟨_, _, hm⟩ := G.m.point
  obtain ⟨_, hw⟩ := G.w.geom
  evt [hm, hw, broad_pos G, fine_pos] with hm hw b f
  have h (x) : x + X.cons Δ 0 ∈ cuff ↔ x ∈ cuff := by
    have e : rad (x + X.cons Δ 0) = rad x := rad_echo .inner Δ x
    simp only [cuff, tube, mem_ofPred_eq, e, (hm.start _).time x]
  refine ⟨fog_periodic b h, fog_periodic f fun x => and_congr (h x) ?_⟩
  exact eq_iff_iff.mp ((hw.level 35 (by level_ok)).echo x)

theorem cuff_work : Ev (cuff ⊆ work 35) := by
  obtain ⟨_, _, hm⟩ := G.m.point
  evt [hm]
  intro x hx
  refine ⟨hx.1, (div_le_iff₀ hm.delta_pos).mp ?_⟩
  rw [← hm.start_annulus]
  exact hx.2.2.trans (by norm_num)

theorem back_sub : Ev (tsupport backdrop ⊆ work 40) := by
  have m := margin G (a := 35) (b := 40) (by level_ok) (by level_ok) (by norm_num)
  evt [m, broad_pos G, cuff_work G] with m b s
  intro x hx
  obtain ⟨y, hy, d⟩ := near_of_mem_tsupport_fog b hx
  exact m y (s hy) d.le

/-- Inverse-subpower distance from the axis, by the start level. -/
theorem cuff_off {x : ℋ (X 4)} (hx : Ev (x ∈ cuff)) : OffAxis x := by
  obtain ⟨C, hw⟩ := G.w.geom
  obtain ⟨_, _, hm⟩ := G.m.point
  apply (G.w.off_pole x).mpr
  have e : Ev (0.07*rimDelta ≤ C * dist x (poleAxis (x 0))) := by
    evt [hx, hw, hm]
    have l := hw.level 0.1 (by level_ok)
    have lo := hx.2.1
    rw [hm.start_annulus, le_div_iff₀ hw.delta] at lo
    apply le_trans _ (hw.lip x _)
    rw [Real.dist_eq]
    apply le_trans _ (le_abs_self _)
    price only [lo, (l.subset (l.pole (x 0))).2]
  have pc : (0:ℝ) < 0.07 := by norm_num
  dominance only [pc, e, G.w.deltaMag, G.w.deltaPos]

omit G in
theorem fine_lt {δ : ℋ ℝ} (h : Fourth.Margin δ) : Ev (2*fine ≤ δ) := by
  have p : Ev (0 < δ) := h.1.mono fun hp => hp.1
  dominance only [h.2, p, fine_mag, soft_pos]

/-- On the support we can use even uncut host high derivative estimates.
The positive-power cutoff width lets us appeal directly to the available
margin results without an extra uniformization step. -/
theorem over {x : ℋ (X 4)} (hx : Ev (x ∈ tsupport overlay)) :
    Ev (x ∈ wedge 40) ∧ OffAxis x := by
  have hex : Ev (∃ y, y ∈ cuff ∧ y ∈ wedge 35 ∧ dist y x < 2*fine) := by
    evt [fine_pos, hx] with f hx
    obtain ⟨y, ⟨hy, hw⟩, d⟩ := near_of_mem_tsupport_fog f hx
    exact ⟨y, hy, hw, dist_comm x y ▸ d⟩
  simp only [Ev.exists_iff, Ev.and_iff] at hex
  obtain ⟨y, hc, h35, d⟩ := hex
  have off := cuff_off G hc
  have near {δ : ℋ ℝ} (h : Fourth.Margin δ) : Ev (dist y x ≤ δ) := by
    evt [fine_lt h, d] with lt d
    exact d.le.trans lt
  constructor
  · obtain ⟨_, h, m⟩ := G.w.margin (a := 35) (b := 40)
      (by level_ok) (by level_ok) (by norm_num) h35 off
    evt [m, near h] with m d
    rw [dist_comm] at d
    exact Wpunct_subset _ (m d)
  · obtain ⟨_, h, m⟩ := G.w.off_margin off
    exact m x (near h)

theorem over_sub : Ev (tsupport overlay ⊆ work 40 ∩ wedge 60) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨_, geom⟩ := G.w.geom
  evt [geom, (over G hx).1] with g h
  exact ⟨(g.level 40 (by level_ok)).subset h,
    g.mono (by level_ok) (by level_ok) (by norm_num) h⟩

theorem over_macro {x : ℋ (X 4)} (hx : Ev (x ∈ tsupport overlay)) :
    EuMacro tuned x := by
  obtain ⟨h, o⟩ := over G hx
  exact ⟨G.w.to_uncut (a := 40) (by level_ok) (by level_ok) (by norm_num) h,
    ((G.w.off_actual x).mp o).norm⟩

theorem sub : Ev (work 40 ⊆ work 60) :=
  G.w.work_mono (.all (by norm_num))

theorem access :
    (of H (work 40)).Access (of H (work 60)) (BlurWindow.omni.reach fine) := by
  apply of_access
  have m := margin G (a := 40) (b := 60) (by level_ok) (by level_ok) (by norm_num)
  evt [m, fine_pos, finer G] with m f e
  intro x hx
  rw [BlurWindow.omni_reach f.le]
  exact (Metric.closedBall_subset_closedBall (by price only [f, e])).trans (m x hx)

/-! ### Stitching

`lining` is the inner approximation at our desired bandwidth.
Form `garment`: add to the incoming field a term switching to
`lining` on the cuff, and another (`seam`) switching from
`lining` to the raw host on the cuff's wedge part. Cutoffs
are `backdrop`, `overlay` respectively. First we record
support and exact agreement.
-/

def lining : ℋ TenF := H.blur .omni fine slowField

def panels (f : ℋ TenF) : ℋ TenF :=
  fun x => backdrop x • (lining - f) x

def seam : ℋ TenF :=
  fun x => overlay x • (gHost - lining) x

def garment (f : ℋ TenF) : ℋ TenF :=
  f + panels f + seam

theorem on_cuff (f : ℋ TenF) :
    Ev (∀ x ∈ cuff, garment f =ᶠ[𝓝 x] lining + seam) := by
  evt [broad_pos G] with b
  intro x hx
  have h : backdrop =ᶠ[𝓝 x] 1 :=
    fog_eventually_one b hx (by simpa only [dist_self] using b.le)
  filter_upwards [h] with y hy
  simp only [garment, panels, Pi.add_apply, Pi.sub_apply, hy, Pi.one_apply, one_smul,
    add_sub_cancel]

theorem fit {A : ℋ Rail} {t : ℋ ℝ} {x : ℋ (X 4)}
    (f : ℋ TenF) (hx : Ev (x ∈ cuff)) (h : FitsCase A t x (chartInv x)) :
    Ev (garment f =ᶠ[𝓝 x] (uLoomOn tuned).G) := by
  evt [hx, halo G h (a := 35) (by level_ok), cuff_work G, fine_pos,
    on_cuff G f, haloHost G h] with hx hw hc p e s
  have he : overlay =ᶠ[𝓝 x] 1 :=
    fog_eventually_one p ⟨hx, hw (hc hx)⟩ (by simpa only [dist_self] using p.le)
  apply (e x hx).trans
  apply EventuallyEq.trans _ s
  filter_upwards [he] with y hy
  simp only [Pi.add_apply, seam, hy, Pi.one_apply, one_smul, Pi.sub_apply, add_sub_cancel]

theorem per {f : ℋ TenF} (hf : Cuffs f) : Ev (Periodic (garment f) Δ) := by
  evt [G.n.actual.periodic, G.t.periodic, G.u.raw.host.periodic,
    periodic G, hf.periodic] with s w h p f'
  have l : Periodic lining Δ := H.blur_periodic _ _ (Function.Periodic.sub s.time w.2)
  intro x
  simp only [garment, panels, seam, Pi.add_apply, Pi.sub_apply, f' x,
    p.1 x, p.2 x, l x, h x]

theorem off (f : ℋ TenF) : Ev (EqOn (garment f) f (work 40)ᶜ) := by
  evt [back_sub G, over_sub G] with b o
  intro x hx
  have eb : backdrop x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (b h)
  have eo : overlay x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (o h).1
  simp only [garment, panels, seam, Pi.add_apply, eb, eo, zero_smul, add_zero]

/-! ### Estimates on the stitch -/

theorem backdrop_band : (all H _).Band 0 0 0 backdrop :=
  fog_band (broad_pos G) (by simpa using (broad_mag G).lo) _

omit G in
theorem overlay_band : (all H _).Band 0 softness 0 overlay :=
  fog_band fine_pos fine_mag.lo _

theorem over_le : (of H (tsupport overlay)).Sub (of H (work 40)) :=
  of_sub ((over_sub G).mono fun h _ hx => (h hx).1)

variable [Ladder]

theorem low : (of H (work 60)).Low (root/7) 0 slowField :=
  ((host_low G).lower (by unfold kHost; price only)).of_sub
    ((through G).grow (by norm_num))

theorem lining_band :
    (of H (work 40)).Band 0 softness 0 lining :=
  ((low G).blur_band H.blurry_omni fine_pos fine_mag.lo (access G).of_reach).lower (Nat.zero_le _)

theorem accurate :
    (of H (work 40)).Low cuffOrder (-budget) (lining - slowField) := by
  apply ((low G).blur_error H.blurry_omni fine_pos soft_pos.le fine_mag.bd
    (access G) (by price only)).grow
  have bound : (root : ℝ)/8 ≤ ((root/7 : ℕ) : ℝ) := by price only
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_right bound _) soft_pos.le) 0).trans
    (by price only)

theorem host_band :
    (of H (tsupport overlay)).Band 0 softness 0 gHost := by
  apply (band_zero_of soft_pos.le).mpr
  intro x hx
  simp only [Real.rpow_zero]
  apply (hs (G.u.raw.host.high (over_macro G hx))).cost
  intro i
  change H.g.Dom (H.val ^ σI) (H.val ^ softness)
  dominance only

theorem band {f : ℋ TenF} (hf : Cuffs f) :
    (all H _).Band 0 softness 0 (garment f) := by
  have hb : (all H _).Band 0 softness 0 backdrop :=
    (backdrop_band G).widen (by price only)
  have hp : (all H _).Band 0 softness 0 (panels f) :=
    patch_band hb <| ((lining_band G).restrict (of_sub (back_sub G))).sub
      (hf.band.restrict of_sub_all)
  have hs : (all H _).Band 0 softness 0 seam :=
    patch_band overlay_band <| (host_band G).sub ((lining_band G).restrict (over_le G))
  exact (hf.band.add hp).add hs

theorem seam_low :
    (all H _).Low cuffOrder (-1000000 * lowX) seam := by
  have ow : Ev (tsupport overlay ⊆ wedge 60) :=
    (over_sub G).mono fun h _ hx => (h hx).2
  have h : (of H (tsupport overlay)).Low cuffOrder (-budget) (lining - gHost) :=
    Low.sub_trans ((accurate G).restrict (over_le G))
      (((in_wedge G).restrict (of_sub ow)).lower (by price only))
  exact (patch_low (overlay_band cuffOrder) h.sub_symm).grow (by
    rw [Nat.sub_zero, max_eq_left soft_pos.le]
    price only)

theorem lining_low :
    (of H (work 40)).Low cuffOrder (-0.1) (lining - station.g .inner) := by
  refine Low.sub_trans ((accurate G).grow (by price only)) ?_
  apply Low.restrict _ (of_sub (sub G))
  exact Low.sub_trans ((through G).mono (by price only) (by norm_num))
    ((host_close G).mono (by unfold kHost; price only) (by norm_num))

theorem garment_low {f : ℋ TenF} (hf : Cuffs f) :
    (of H (tube 1)).Low cuffOrder (-0.1) (garment f - station.g .inner) := by
  have tu : Ev (work 40 ⊆ tube 1) := Ev.all fun h => h.1
  have e : (of H (work 40)).Low cuffOrder (-0.1) (lining - f) :=
    (lining_low G).sub_trans (hf.low.sub_symm.restrict (of_sub tu))
  have hp : (all H _).Low cuffOrder (-0.1) (panels f) :=
    (patch_low (backdrop_band G cuffOrder) (e.restrict (of_sub (back_sub G)))).grow (by simp)
  apply ((hf.low.add (hp.restrict of_sub_all)).add
    (((seam_low G).restrict of_sub_all).grow (by price only))).congr
  evt []
  change f - station.g .inner + panels f + seam = f + panels f + seam - station.g .inner
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]

theorem wave (f : ℋ TenF) :
    (of H cuff).Low cuffOrder (-1000000 * lowX) (garment f + uWavesOn tuned - gStar) := by
  have sub : Ev (cuff ⊆ work 40) := by
    evt [cuff_work G, G.w.work_mono (a := 35) (b := 40) (.all (by norm_num))] with h w
    exact h.trans w
  apply (((seam_low G).restrict of_sub_all).add
    (((accurate G).restrict (of_sub sub)).grow (by price only))).germ
  intro x hx
  evt [on_cuff G f, hx] with h hx
  filter_upwards [h x hx] with y hy
  simp only [Pi.add_apply, Pi.sub_apply, hy, slowField]
  rw [← add_sub_assoc, add_comm (seam y), sub_sub_eq_add_sub]

end Sewing

-- end internal

public theorem stitch : Usually (
    ∀ f : ℋ TenF, Cuffs f →
      ∃ g : ℋ TenF, Stitched g ∧ Ev (Set.EqOn g f (work 40)ᶜ)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have h := demand% Sewing.good
    intro f hf
    refine ⟨Sewing.garment f, ?_, Sewing.off h f⟩
    exact
      { periodic := Sewing.per h hf
        band := Sewing.band h hf
        low := Sewing.garment_low h hf
        wave := Sewing.wave h f
        fit := Sewing.fit h f }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
