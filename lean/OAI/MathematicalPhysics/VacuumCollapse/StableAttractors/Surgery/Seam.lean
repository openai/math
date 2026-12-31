module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCompat

/-!
# Seaming the two metrics

Here we start with filled inner solution and solution in enlarged outer chart.
On the inner side, glue the latter onto the former (definition `Rim.inner`).
The enlarged outer solution itself gives the metric on the outer side (through
old radius 1). Thus `Rim.glue`. We get solutions of the original laws
(`innerWave`, `outerWave`), assuming temporality. Also outer stability.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open scoped Price Source.Config

open Set Filter
open scoped Topology

open Cyl ER Wedge

variable {c : Source.Config} {s : Station c} {D : Drum} {η : ℝ}
  {p : Aug.Play c} {r : Rim} {f e : TenF} {x : X 4}

namespace Rim

/-- From rim forward in overlap (outer coords). -/
@[expose] def skirt (r : Rim) := ann 0.5 r.R
/-- From rim forward (inner coords). -/
@[expose] def fore (r : Rim) := {x ∈ tube 1 | r.ρ x ≤ r.R}

namespace Chart

variable {L : ℝ} (h : r.Chart L)
include h

lemma skirt_back : r.skirt ⊆ r.backSet :=
  fun _ hx => ⟨hx.2.trans h.buffer.le, hx.1⟩

lemma fore_near : r.fore ⊆ r.near := fun _ hx =>
  ⟨hx.1, hx.2.trans h.buffer.le⟩

lemma out_skirt : MapsTo r.out r.fore r.skirt := by
  intro x hx
  have hn := h.fore_near hx
  exact ⟨(h.maps_out hn).2, (h.radius x hn).trans_le hx.2⟩

lemma back_fore : MapsTo r.back r.skirt r.fore := by
  intro x hx
  have hn := h.skirt_back hx
  exact ⟨(h.maps_back hn).1, (h.ρ_back hn).trans_le hx.2⟩

lemma enclosed_core : r.enclosed ⊆ r.core :=
  fun _ hx => ⟨hx.1, (sub_le_self _ h.width.le).trans hx.2⟩

end Chart
end Rim

/-- Filled inner solution and matching solution in enlarged outer chart. -/
structure Seam (s : Station c) (D : Drum) (η : ℝ)
    (p : Aug.Play c) (r : Rim) (f e : TenF) : Prop extends r.Atlas s where
  filled : Filled s D η p r f
  annex : Annex s r (pullTen r.back f) e

namespace Seam

variable (h : Seam s D η p r f e)
include h

local notation "gi" => (r.inner f e)
local notation "go" => (r.outer f e)

private lemma both (hx : x ∈ tube 1) (ha : |r.ρ x - r.R| < r.d / 8) :
    gi =ᶠ[𝓝 x] f ∧ gi =ᶠ[𝓝 x] pullTen r.out e := by
  have hd := h.width
  have hr : rad x < 1 :=
    (h.core_rad ⟨hx, by price only [hd, (abs_lt.mp ha).1]⟩).trans (by norm_num)
  have he : ∀ᶠ y in 𝓝 x, gi y = f y ∧ gi y = pullTen r.out e y := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr),
      ((h.reg _ hx).continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds ha)]
      with y (hy : rad y < 1) (hy' : |r.ρ y - r.R| < _)
    have hn : y ∈ r.near := ⟨hy.le, by price only [hd, (abs_lt.mp hy').2]⟩
    have hy'' := h.annex.match_rim _ (by rw [h.radius _ hn]; exact hy'.le)
    have eq := pullTen_congr Filter.EventuallyEq.rfl hy''
    rw [h.pull_out f hn] at eq
    simp [Rim.inner, eq]
  exact eventually_and.mp he

lemma inner_more (hx : x ∈ tube 1) (ha : r.R - r.d / 8 < r.ρ x) : gi =ᶠ[𝓝 x] f := by
  rcases le_or_gt (r.ρ x) r.R with hp | hp
  · exact (h.both hx (abs_lt.mpr (by constructor <;> price only [hp, ha, h.width]))).1
  filter_upwards [(h.reg _ hx).continuousAt.eventually (lt_mem_nhds hp)] with y hy
  rw [Rim.inner, ite_eq_left (le_of_lt hy)]

lemma enclosed (hx : x ∈ r.enclosed) : gi =ᶠ[𝓝 x] f :=
  h.inner_more hx.1 (by price only [hx.2, h.width])

lemma fore (hx : x ∈ r.fore) : gi =ᶠ[𝓝 x] pullTen r.out e := by
  rcases hx.2.eq_or_lt with hp | hp
  · exact (h.both hx.1 (by rw [hp, sub_self, abs_zero]; price only [h.width])).2
  filter_upwards [(h.reg _ hx.1).continuousAt.eventually (gt_mem_nhds hp)] with y hy
  rw [Rim.inner, ite_eq_right (not_le.mpr hy)]

lemma skirt : EqOn e (pullTen r.back gi) r.skirt := by
  intro x hx
  rw [pullTen_congr Filter.EventuallyEq.rfl (h.fore (h.back_fore hx)).eq_of_nhds,
    h.pull_back e (h.skirt_back hx)]

lemma outer (hx : x ∈ tube 1) : go =ᶠ[𝓝 x] e := by
  change rad x ≤ 1 at hx
  rcases hx.eq_or_lt with hx | hx
  · have hx' : x ∈ over := ⟨by rw [hx]; norm_num, hx.le⟩
    have lo : 0.5 < rad x := by rw [hx]; norm_num
    have hi := hx.trans_lt h.one
    filter_upwards [(h.back_eq _ hx').eventually_nhds,
      continuous_rad.continuousAt.eventually (Ioo_mem_nhds lo hi)] with y hy hy'
    rw [Rim.outer, ← pullTen_congr hy (h := gi) rfl, ← h.skirt ⟨hy'.1.le, hy'.2.le⟩, ite_self]
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [Rim.outer, ite_eq_left (le_of_lt hy)]

lemma cross_outer (hx : 0.5 ≤ rad x) :
    go x = pullTen (cross .outer) gi x := by
  rw [Rim.outer]
  split_ifs with hi
  · rw [← pullTen_congr (h.back_eq _ ⟨hx, hi⟩) (h := gi) rfl]
    exact h.skirt ⟨hx, hi.trans h.one.le⟩
  · rfl

lemma innerPeriodic : Periodic gi s.L := by
  intro x
  unfold Rim.inner
  rw [h.periodic, h.filled.periodic, h.per_out h.annex.periodic]

lemma gluePeriodic : ∀ a, Periodic (r.glue f e a) s.L := by
  have p := Rim.Chart.pull_periodic h.innerPeriodic (cross_tick .outer _)
  rintro (_ | _)
  · exact h.innerPeriodic
  intro x
  change go _ = go _
  unfold Rim.outer
  rw [show rad (x + X.cons _ _) = rad x from rad_echo .inner s.L x, p, h.annex.periodic]

omit h in
lemma split (hx : x ∈ tube 1) : x ∈ r.enclosed ∨ x ∈ r.fore :=
  (le_total _ _).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)

lemma innerReg {k : ℕ∞} (hf : COn k f r.enclosed) (he : COn k e (tube r.R)) :
    COn k gi (tube 1) := by
  intro x hx
  rcases split (r := r) hx with hx | hx
  · exact (hf x hx).congr (h.enclosed hx)
  exact (cAt_pullTen ((h.reg_out _ (h.fore_near hx)).lower le_top)
    (he _ (h.out_skirt hx).2)).congr (h.fore hx)

lemma glueReg {k : ℕ∞} (hk : k ≤ Aug.mid c) (he : COn k e (tube r.R)) :
    ∀ a, COn k (r.glue f e a) (tube 1) := by
  rintro (_ | _)
  · exact h.innerReg (fun _ hx => (h.filled.reg _ (h.enclosed_core hx)).lower hk) he
  · exact fun _ hx => (he _ (le_trans hx h.one.le)).congr (h.outer hx)

variable [c.Ready]

lemma low (k : ℕ∞) (hk : k ≤ (5*c.M : ℕ)) :
    ∀ a, COn k (r.glue f e a) (tube 1) :=
  h.glueReg (hk.trans (by budget c [])) (h.annex.reg.lower hk)

lemma ereg : COn 2 e (tube r.R) := h.annex.reg.lower (by budget c [])

lemma outerReg : COn 2 go (tube 1) := h.low 2 (by budget c []) .outer

lemma eUnit : COn 2 e (tube 1) := fun _ hx => h.ereg _ (le_trans hx h.one.le)

lemma outerWave (hx : x ∈ tube 1) : (s.law .outer).F go x = 0 := by
  rw [← h.F_old h.eUnit h.outerReg (fun _ hy => (h.outer hy).eq_of_nhds.symm) hx]
  exact h.annex.wave _ (le_trans hx h.one.le)

lemma stable : Wave.Dies ((s.law .outer).linF go) 30 .supp (ball 1) 0 s.L :=
  (h.dies_old h.eUnit h.outerReg (fun _ hy => (h.outer hy).eq_of_nhds.symm)).mp
    (h.dies_restrict h.one.le h.annex.stable)

/-- Solve the inner law: localize the channels to enclosed region;
on the skirt use the transformation law without channels. -/
lemma innerWave
    (hi : ∀ x ∈ tube 1, Temporal (tensor gi x))
    (he : ∀ x ∈ tube r.R, Temporal (tensor e x))
    (hx : x ∈ tube 1) : (s.law .inner).F gi x = 0 := by
  rcases split (r := r) hx with hx | hx
  · have hm : Match r.enclosed 0 gi f := Match.at0_iff.mpr fun _ => h.enclosed
    obtain ⟨_, hs⟩ := (Contact.inner h.bg.setup.inner h.pos).seamed
    have hl := hs.localize (D := r.enclosed) fun _ _ _ hy =>
      interior_subset (h.room_enclosed (h.gap_in_repeat hy.1))
    exact ((hl.F hm).eqOn hx).trans (h.filled.wave _ (h.enclosed_core hx))
  have m := h.chart_F h.skirt_back (Rim.ann_thick (by price only [h.one]) (by price only [h.one]))
    (fun _ hy => h.low 2 (by budget c []) .inner _ (h.back_fore hy).1)
    (fun _ hy => h.ereg _ hy.2)
    (fun _ hy => hi _ (h.back_fore hy).1) (fun _ hy => he _ hy.2)
    h.skirt (h.out_skirt hx)
  simpa only [Rim.glue, h.back_out' (h.fore_near hx)] using m.mp (h.annex.wave _ (h.out_skirt hx).2)

end Seam

variable [c.Ready]

/-- Prior to solving in the exterior, transfer through the collar the other way. -/
lemma Filled.trace (h : Filled s D η p r f) (a : r.Atlas s)
    (avoid : ∀ x ∈ r.near, x ∉ range p.ray)
    (temp : ∀ x ∈ r.collar, Temporal (tensor (pullTen r.back f) x)) :
    CollarTrace s r (pullTen r.back f) := by
  have reg : COn (↑(c.r + 400 : ℕ)) (pullTen r.back f) r.collar :=
    fun _ hx => cAt_pullTen ((a.reg_back _ (a.collar_backSet hx)).lower le_top)
      (h.high _ ⟨a.collar_core hx, avoid _ (a.maps_back (a.collar_backSet hx))⟩)
  refine ⟨a.per_back h.periodic, reg, temp, fun x hx => ?_⟩
  have thick := Rim.ann_thick (a := r.R - r.d) (b := r.R + r.d)
    (by price only [a.width, a.one]) (by price only [a.width])
  exact (a.chart_F a.collar_backSet thick
    (fun _ hy => (h.reg _ (a.collar_core hy)).lower (by budget c []))
    (reg.lower (by budget c [])) (fun _ hy => h.temporal _ (a.collar_core hy)) temp
    (fun _ _ => rfl) hx).mpr (h.wave _ (a.collar_core hx))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
