module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Validation of the pocket envelope

Check that pocket coordinates accommodate the envelope, including
the small-shift tolerance needed for the tape. Use the validation to
complete the general tape rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
public section
noncomputable section

open ZoomCalc T.Glide Geo

namespace Cloud.Valid

variable [Zoom] {c : Cloud} {p : K4} {w d : ℝ} (v : c.Valid w)

include v

theorem rolls : c.Rolls := by
  intro t z
  obtain ⟨a, b, e⟩ := Spring.exists_wheel v.reg t z
  rw [e]
  exact ⟨![a,b,0,0], rfl, rfl, fun p hp => (Spring.slide_chart v.reg hp a b).symm⟩

theorem pose {x} (hx : x ∈ c.Z) : ∃ p d, c.sees p d ∧ c.b.pocketChart p = x := by
  obtain ⟨pos, small⟩ := v.depth _ hx
  have tube := Door.tube v.reg (by rw [abs_of_pos pos]; exact small)
  obtain ⟨d, hd⟩ := exists_exact pos.ne'
  obtain ⟨p, hp, rfl⟩ := Door.exists_pocket v.reg tube
  rw [Door.level_chart v.reg hp] at hd
  exact ⟨p, d, ⟨hp, hx, hd⟩, rfl⟩

theorem cheap (hp : c.sees p d) (i) : c.t d ≤ (c.stool p d).fee i := by
  obtain ⟨hd, _, hy, hx, _⟩ := v.fee _ _ hp
  have ht : c.t d ≤ c.t d + 0.004 * d := by linarith only [hd, v.reg.width]
  fin_cases i
  exacts [le_rfl, le_rfl, ht.trans hx, ht.trans hy]

theorem local_box (hp : c.sees p d) {r} (hr : r ≤ 1e6 * w) :
    c.booth p d ⊆ disc r p := by
  rw [← box_const]
  exact box_anti (fun i => hr.trans ((v.fee _ _ hp).2.1.trans (v.cheap hp i)))

theorem row (hp : c.sees p d) {q} (hq : q ∈ (c.stool p d).rows) : c.sees q d := by
  obtain ⟨hd, _, _, _, dx, _⟩ := v.fee _ _ hp
  have x : High (c.rx d) (q 2 - p 2) := hq.1
  have ex : ExactPrice d (q 2) := by
    rw [show q 2 = p 2 + (q 2 - p 2) by abel]
    exact hp.2.2.add (x.mono dx)
  exact ⟨Cove.band v.reg (ex.price.high hd), v.rows _ _ hp q hq, ex⟩

theorem shape [ArcTheory] : c.Shape where
  pose := v.pose
  pos hp h := Door.level_chart v.reg hp ▸ (v.depth _ h).1
  row := v.row
  hol hp := ((Spring.chart v.reg).hol _ hp.1).mono
    (v.local_box hp (by linarith only [v.reg.width]))

private theorem boss :
    ∃ C, 0 ≤ C ∧ ∀ p d, c.sees p d → ∀ i, (c.stool p d).fee i ≤ C := by
  obtain ⟨C, h⟩ := v.cap
  refine ⟨max 0 (max C (c.ry C)), le_max_left .., fun p d hp i => le_max_of_le_right ?_⟩
  have x := h p d hp
  have t := (v.cheap hp 2).trans x
  have y := v.mono.2.2 ((v.fee _ _ hp).2.2.2.2.1.trans x)
  fin_cases i
  exacts [le_max_of_le_left t, le_max_of_le_left t, le_max_of_le_left x, le_max_of_le_right y]

variable [ArcTheory]

theorem drift : ∃ k, c.Drifts k := by
  obtain ⟨C, pos, cap⟩ := v.boss
  let r := C + 6 * w
  have rw : 6 * w ≤ r := le_add_of_nonneg_left pos
  have lt : r < r + 1 := lt_add_one r
  have move {h : K4} (ph : Price (r + 1) h) {p d} (hp : c.sees p d) :
      Spring.patch c.b (p, h) ∈ c.booth p d ∧
      c.b.pocketChart (Spring.patch c.b (p, h)) = c.b.pocketChart p + h := by
    obtain ⟨_, lift, cost⟩ := Spring.patch_lifts v.reg (hp.2.2.price.high (v.fee _ _ hp).1)
      (ph.high lt) (by linarith only [rw, v.reg.width])
    exact ⟨disc_subset_box (cap _ _ hp) (cost.mono (by unfold r; linarith only [v.reg.width])),
      lift⟩
  refine ⟨r + 1, ?_, ?_⟩
  · intro h ph x hx
    obtain ⟨p, d, hp, rfl⟩ := v.pose hx
    obtain ⟨box, lift⟩ := move ph hp
    rw [← lift]
    exact (v.row hp (booth_row box)).2.1
  · intro h ph p d hp a ha ma
    have shift i (hi : i ∈ delta) := move ph (v.row hp (booth_row (ma hi)))
    refine ⟨fun i => Spring.patch c.b (a i, h), ?_,
      fun i hi => (booth_eq (ma hi)).subset (shift i hi).1, fun i hi => (shift i hi).2⟩
    apply (Spring.patch_rate v.reg).hol (p,0) ⟨hp.1, rfl⟩ (ha.pair (.const h))
    rw [disc_prod]
    exact fun _ hi => ⟨v.local_box hp (by linarith only [v.reg.width]) (ma hi),
      show h ∈ disc _ 0 by rw [mem_disc, sub_zero]; exact (ph.high lt).mono rw⟩

theorem complete : c.Complete := ⟨⟨_, v⟩, v.shape, v.drift⟩

end Cloud.Valid

theorem press [ArcTheory] [Echo.FlowTheory] [HullTheory] : Press where
  bank v _ := by
    obtain ⟨_, d⟩ := v.drift
    exact Cloud.banking v v.shape d
  cool v := Cloud.cool_of_rays v.shape
  real _ := Cloud.real_of_cool
  pull v := Cloud.clad_iff v.shape v v.rolls

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.press

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
