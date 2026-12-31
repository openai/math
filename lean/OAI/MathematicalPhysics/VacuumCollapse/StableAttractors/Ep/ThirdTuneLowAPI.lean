module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowBook

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowExact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow

-- internal

/-!
# Proof of the low-pass estimates (Tune.LowBook)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic
open ER Topology

-- begin internal

namespace LowPass
open scoped Dominance Price VDom

open scoped Accelerate FastAdditive

variable [Epoch]

/-- Typical hypotheses used from previous steps. -/
class Ready : Prop where
  fill : Fill.Nominal
  W : Wedges
  U : UncutBook tuned

def zone (r : ℝ) : View K (X 4) :=
  (View.of K (wedge r)).restrict OffAxis

theorem width_pos [Cur] : 0 < width :=
  Real.rpow_pos_of_pos K.pos _

theorem width_ev : Ev (0 < width) := Ev.all width_pos

theorem width_mag : K.Mag (-z) width := K.pow_mag _

theorem z_pos : 0 < z := Epoch.tiny_pos _

theorem g0_eq [Cur] : g0 = base + restore := rfl

/-! ## Geometric support -/

variable [Ready]

theorem zone_of_mem {x : ℋ (X 4)} (hx : Ev (x ∈ region)) :
    (zone 58).has x := by
  refine ⟨hx.mono (fun hx => hx.1), (Ready.W.off_pole x).mpr ?_⟩
  have hx' : Ev (rimDelta ≤ dist x (poleAxis (x 0))) :=
    hx.mono fun hx => hx.2
  dominance only [hx', Ready.W.deltaMag, Ready.W.deltaPos]

omit [Ready] in
theorem width_fits {δ : ℋ ℝ} (hδ : Fourth.Margin δ) :
    Ev (2 * width < δ) := by
  dominance only [z_pos, width_mag, hδ.2, hδ.1.mono (fun a => a.1)]

theorem zone_larger {r t : ℝ} (hr : r ∈ levels) (ht : t ∈ levels)
    (hrt : r < t) {x y : ℋ (X 4)} (hx : (zone r).has x)
    (hy : Ev (dist y x ≤ 2 * width)) :
    (zone t).has y := by
  constructor
  · obtain ⟨_, ha, hb⟩ := Ready.W.margin hr ht hrt hx.1 hx.2
    evt [hy, width_fits ha, hb] with hy ha hb
    exact Wpunct_subset _ (hb (hy.trans ha.le))
  · obtain ⟨_, ha, hb⟩ := Ready.W.off_margin hx.2
    apply hb
    evt [hy, width_fits ha] with hy ha
    exact (dist_comm ..).le.trans (hy.trans ha.le)

/-- No restoration outside the good zone. -/
theorem restore_support {x : ℋ (X 4)} (hx : Ev (x ∈ tsupport restore)) :
    (zone 59).has x := by
  have hm : Ev (x ∈ tsupport mask) :=
    hx.mono fun hx => tsupport_smul_subset_left mask (gStar - base) hx
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp
    (hm.mono fun hx => near_of_mem_tsupport_fog width_pos hx)
  exact zone_larger (levN 58) (levN 59) (by norm_num) (zone_of_mem (hy.mono And.left))
    (hy.mono fun h => h.2.le)

theorem exact_away (x : ℋ (X 4)) (hw : Ev (x ∈ work 58))
    (hx : ¬ Cv (dist x (station.orbit.ray (x 0))) 0) :
    Ev (g0 =ᶠ[𝓝 x] gStar) := by
  have hxw := Ready.W.away_cavity (levEv 58) hw hx
  rw [cv_zero_iff] at hx
  have hxd : Ev (rimDelta ≤ dist x (poleAxis (x 0))) := by
    have hp : ¬ K.Lo 0 (dist (poleAxis (x 0)) (station.orbit.ray (x 0))) := Ready.W.close _
    vdom [hp, hx, cv_zero_iff.mp Ready.W.deltaCv]
  evt [hxw, hxd]
  have hm : mask =ᶠ[𝓝 x] 1 :=
    fog_eventually_one width_pos (show x ∈ region from ⟨Wpunct_subset _ hxw, hxd⟩)
      (by simp [width_pos.le])
  refine hm.mono fun y hy => ?_
  change base y + mask y • (gStar y - base y) = _
  rw [hy, Pi.one_apply, one_smul, add_sub_cancel]

theorem periodic : Ev (Cyl.Periodic g0 Δ) := by
  obtain ⟨_, hw⟩ := Ready.W.geom
  evt [hw, Ready.fill.actual.periodic] with hw hs
  let v : X 4 := X.cons Δ 0
  have hp (t : ℝ) : poleAxis (t + Δ) = poleAxis t + v := by
    have he : X.cons (t + Δ) Cyl.focus = X.cons t Cyl.focus + v := by
      simpa using X.cons_add t Δ Cyl.focus 0
    have hch : chart (X.cons t Cyl.focus + v) - (X.cons t Cyl.focus + v) =
        chart (X.cons t Cyl.focus) - X.cons t Cyl.focus :=
      hw.chart _
    unfold poleAxis
    rw [he, sub_eq_iff_eq_add.mp hch, ← add_assoc, sub_add_cancel]
  have hr (x : X 4) : x + v ∈ region ↔ x ∈ region := by
    have he : (x + v ∈ wedge 58) = (x ∈ wedge 58) := (hw.level 58 (levN 58)).echo _
    change (_ ∧ rimDelta ≤ dist (x + v) (poleAxis (x 0 + Δ))) ↔ _
    rw [he, hp, dist_add_right]
    rfl
  have hm : Cyl.Periodic mask Δ := fog_periodic width_pos hr
  have hb : Cyl.Periodic base Δ := K.blur_periodic .omni width hs.time
  intro x
  change base _ + mask _ • (gStar _ - base _) = _
  rw [hb, hm, hs.time]
  rfl

theorem smooth : Ev (COn ⊤ g0 Set.univ) := by
  evt [Ready.fill.actual.smooth] with hs
  intro x hx
  have hb : CAt ⊤ base x :=
    K.blur_cAt BlurWindow.omni_valid width_pos fun y _ =>
      (hs y (Set.mem_univ _)).continuousAt.continuousWithinAt
  have hm : CAt ⊤ mask x := fog_cAt width_pos _ _
  exact hb.add (hm.smul ((hs x hx).sub hb))

/-! ## Restoration does not change the power estimates -/

variable [Ladder]

theorem zone_cap : (zone 60).Cap (4 * a) gStar := by
  refine ⟨0, View.Band.of_sym ?_⟩
  intro x hx
  obtain ⟨hmacro, he⟩ := filled_exact Ready.W Ready.fill hx.1 hx.2
  change K.g.Sym _ _ _ _ (1 * K.val ^ (0 : ℝ))
  simp only [Real.rpow_zero, one_mul]
  exact ((Ready.U.nice.u.high hmacro).congr he).cost fun _ => by dominance only

theorem zone_null : (zone 59).Null (gStar - base) := by
  have ha : (zone 59).Access (zone 60) (BlurWindow.omni.reach width) := by
    intro x hx y hy
    refine ⟨zone_larger (levN 59) (levN 60) (by norm_num) hx ?_, Gauge.Dom.refl (a := 1)⟩
    exact hy.mono fun hy => BlurWindow.omni_valid.reach_bound width_pos.le hy
  exact (zone_cap.blur_error K.blurry_omni width_ev (by price only) width_mag.bd ha).symm

theorem restore_null : (View.all K (X 4)).Null restore := by
  have hm : (zone 59).bare.Cap z mask :=
    (fog_band width_ev width_mag.lo region).cap.restrict View.bare_sub_all
  have hn : (zone 59).Null restore := zone_null.smul_left hm
  exact fun n q => View.Low.of_support fun x hx => hn n q x (restore_support hx.2)

theorem null_away : (zone 58).Null (gStar - g0) := by
  have hs : (zone 58).Sub (zone 59) := by
    intro x hx
    refine ⟨zone_larger (levN 58) (levN 59) (by norm_num) hx ?_, .refl⟩
    exact Ev.all (by intro; simp [width_pos.le])
  simp_rw [g0_eq, ← sub_sub]
  exact (zone_null.restrict hs).sub
    (restore_null.restrict fun x _ => ⟨trivial, .refl⟩)

/-! ## Global estimates -/

theorem cap : (View.all K (X 4)).Band 0 z 0 g0 := by
  have hb : (View.all K (X 4)).Band 0 z 0 base := by
    refine (View.band_zero_all z_pos.le).mpr fun x => ?_
    simp only [Real.rpow_zero]
    refine (K.blurry_omni.blur_sym width_ev ?_ (fun y _ => (Ready.fill.low y).val)).cost
      fun _ => by dominance only [width_mag]
    evt [Ready.fill.actual.smooth] with hs
    exact fun y _ => (hs y (Set.mem_univ _)).continuousAt.continuousWithinAt
  exact hb.add_null restore_null

theorem sym (x : ℋ (X 4)) : K.g.Sym ⊤ g0 x (fun _ => K.val ^ z) 1 := by
  simpa only [Real.rpow_zero] using cap.all_sym z_pos.le x

theorem low (x : ℋ (X 4)) :
    K.g.Sym (root / 7 : ℕ) g0 x (fun _ => H.val ^ (4 : ℝ)) 1 := by
  have hn := View.low_all.mp (restore_null (root / 7) 0) x
  simp only [Real.rpow_zero] at hn
  have hb : K.g.Sym (root / 7 : ℕ) base x (fun _ => H.val ^ (4 : ℝ)) 1 :=
    K.blurry_omni.blur_preserve width_ev fun y _ => Ready.fill.low y
  exact hb.add (hn.cost fun _ => by dominance only)

theorem band : (View.all K (X 4)).Band (root - 120) z
    (a * Epoch.big 47_065_000) g0 :=
  (Ready.fill.band.low.blur_band K.blurry_omni width_ev width_mag.lo
    View.all_access).add_null restore_null

theorem gap : (View.all K (X 4)).Low (root / 5) (-(0.7 * s * z)) (gStar - g0) := by
  have hm : root / 5 ≤ root - 120 := by price only
  have hb : (View.all K (X 4)).Low (root / 5) (-(0.7 * s * z)) (base - gStar) :=
    (Ready.fill.band.low.blur_error K.blurry_omni width_ev z_pos.le width_mag.bd
      View.all_access hm).grow (by
        -- Plenty of width powers to pay the band constant.
        have reserve : 0.75 * s ≤ ((root - 120 : ℕ) : ℝ) - (root / 5 : ℕ) := by price only
        price only [mul_le_mul_of_nonneg_right reserve z_pos.le])
  simp_rw [g0_eq, ← sub_sub]
  exact hb.sub_symm.sub (restore_null _ _)

theorem budget : (View.all K (X 4)).Band root eps0 (0.11 * b) (gStar - g0) :=
  (((Ready.fill.band.sub (band.widen (by price only))).trade root).grow
    (by
      rw [show root - (root - 120) = 120 by price only]
      price only)).widen (by price only)

theorem tensor_gap (x : ℋ (X 4)) :
    K.Bd (-(0.7 * s * z)) (tensor gStar x - tensor g0 x) :=
  .of_dom ((gap.bd.all_val x).dom.clm unpackCLM)

theorem tensor_close (x : ℋ (X 4)) (hx : Ev (x ∈ work 60)) :
    K.Bd (-0.31*a) (tensor g0 x - station.G .inner x) := by
  have h : K.Bd (-0.31*a) (tensor gStar x - station.G .inner x) :=
    .of_dom ((Ready.fill.close.of_val x hx).dom.clm unpackCLM)
  exact (h.sub ((tensor_gap x).mono (by price only))).congr (.all (sub_sub_sub_cancel_left ..))

theorem result : LowBook := by
  obtain ⟨C, hC⟩ := Ready.fill.actual.size
  obtain ⟨δ, hδ, hs⟩ := temporal_stable 3 C
  have he : Ev (∀ x, Temporal (tensor g0 x) ∧ temporalSize (tensor g0 x) ≤ C + 1) := by
    refine Ev.forall_iff.mpr fun x => ?_
    have ht : Ev (dist (tensor g0 x) (tensor gStar x) < δ) := by vdom [tensor_gap x, hδ]
    evt [Ready.fill.actual.temporal, hC, ht] with hf hC ht
    exact hs _ _ (hf x) (hC x) (unpack_swap _) ht
  exact {
    smooth := smooth
    periodic := periodic
    temporal := he.mono fun he x => (he x).1
    size := ⟨C + 1, he.mono fun he x => (he x).2⟩
    cap := cap
    sym := sym
    low := low
    band := band
    gap := gap
    budget := budget
    exact_away := exact_away
    null_away := null_away
    tensor_close := tensor_close
  }

end LowPass

-- end internal

public theorem lowBook : Usually LowBook := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : LowPass.Ready := {
      fill := demand% Fill.nominal
      W := demand% wedges
      U := (demand% uncutBook) tuned (Ev.all tuned_norm)
    }
    exact LowPass.result

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
