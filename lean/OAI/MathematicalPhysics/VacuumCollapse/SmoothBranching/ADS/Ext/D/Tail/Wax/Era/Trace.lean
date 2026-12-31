module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Torque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Horizontal closeout

Given sharp oracles and criteria on the palette:

1. Optics and earning the scan.
2. Horizontal comparison of the oracle, including
   * the two-tier price aperture (and angular curtain),
   * tests for gating, pricing, and purity,
   * tracking with sharp regularity,
   * flux comparison through complex colors.
3. Closeout criterion (`Access.filled`): we obtain all
   earnings, adapting soft metric and optics.

## Optics in the edited wake

We splice a new optical energy through the sweep corridor.
Here we can exploit that the mixed generator is still exactly zero
throughout the corridor with plenty of margin, and we only need
accuracy tests for *unit* momenta.

Use two strip masks:

* A wide taper, to define a global film from a test effective
  Hamiltonian and the edited metric.
* A narrower taper, to edit the energy on the plate via the
  reading of the film. On its support we're reading exactly
  from test data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Doors

section
open Ultra ZoomCalc Silo
open scoped Matrix
open Plate

variable [Request] [Design] [Forecast] [Zoom]

open Campaign.Smear

section
variable (e : Era)

abbrev fade := e.strip (0.104e-6 * e.W) (0.108e-6 * e.W) (2.4 * e.u) (2.44 * e.u)
abbrev filterMask := e.strip (0.111e-6 * e.W) (0.13e-6 * e.W) (2 * e.u) (2.39 * e.u)

abbrev clear := e.win (0.11e-6 * e.W) (2.4 * e.u)
abbrev bright := e.win (0.13e-6 * e.W) (2 * e.u)

theorem wd_op : e.wd ≤ e.opWidth := by unfold wd opWidth; split <;> gilt e

theorem op_pos : 0 < e.opWidth := e.wd_pos.trans_le e.wd_op

theorem op_out : 10 * e.opWidth ≤ e.plateOut := by
  unfold opWidth plateOut
  split <;> gilt e

theorem op_plate : e.opWidth ≤ e.plateOut :=
  le_trans (le_mul_of_one_le_left e.op_pos.le (by norm_num)) e.op_out

theorem in_out : e.plateIn ≤ e.plateOut := by unfold plateIn plateOut; split <;> gilt e

theorem in_fade_J : e.win (0.103e-6 * e.W) (2.5 * e.u) ⊆ e.J :=
  fun _ hx => in_J.mpr (by doors [hx])

theorem filterMask_price (x) : Price 0 (e.filterMask x) := e.strip_price ..

namespace Calibrated
variable {e} (h : e.Calibrated)
include h

theorem clear_J : e.clear ⊆ e.J :=
  fun _ hx => in_J.mpr (by unfold clear at hx; doors [hx, h.lengths])

theorem clear_fade {x} (hx : x ∈ e.clear) :
    x ∈ e.win (0.108e-6 * e.W) (2.4 * e.u) := by
  unfold clear at hx
  doors [hx, h.lengths]

theorem fade_ok :
    e.Strip (0.103e-6 * e.W) (2.5 * e.u)
      (0.104e-6 * e.W) (0.108e-6 * e.W) (2.4 * e.u) (2.44 * e.u) := by
  refine ⟨⟨h, ?_, ?_, ?_⟩, ⟨h, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> doors [h.lengths]

theorem filter_ok :
    e.Strip (0.11e-6 * e.W) (2.4 * e.u)
      (0.111e-6 * e.W) (0.13e-6 * e.W) (2 * e.u) (2.39 * e.u) := by
  refine ⟨⟨h, ?_, ?_, ?_⟩, ⟨h, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> doors [h.lengths]

theorem filtered {x} (hx : e.filterMask x ≠ 0) : x ∈ e.clear := h.filter_ok.win hx

theorem filter_eq {x} (hx : x ∈ e.bright) : e.filterMask x = 1 := h.filter_ok.one hx

end Calibrated
end

/-! ## Film -/

abbrev Screen := K → FullFn K

def qFilm (g : Bed) : Screen :=
  fun v z => quadForm (g v z.1) z.2

def glaze (e : Era) (g : Bed) (H : Screen) : Screen :=
  fun v z => qFilm g v z + e.fade z.1 * (H v z - qFilm g v z)

theorem glaze_eq {e : Era} (h : e.Calibrated) (g : Bed) (H : Screen)
    (v z) (hx : z.1 ∈ e.clear) :
    e.glaze g H v z = H v z := by
  rw [glaze, fade, h.fade_ok.one (h.clear_fade hx), one_mul, add_sub_cancel]

omit [Request] [Design] [Forecast] in
theorem quad_uniform [ArcTheory] {g : Bed} {w} (bg : UniformZ w (Function.uncurry g))
    (hg : ∀ v x, Healthy (g v x)) :
    UniformZ w (Function.uncurry (qFilm g)) where
  hol z := by
    have hg' := (bg.hol (z.1, z.2.1)).comp
      (U := disc w z) (Hol.id.fst.pair Hol.id.snd.fst)
      (fun _ h => by rw [disc_prod]; exact ⟨h.fst, h.snd.fst⟩)
    refine Hol.id.snd.snd.dotZ ((hg'.matrix_invZ (p := 0) ?_).mulVecZ Hol.id.snd.snd)
    intro x _
    have g' := hg x.1 x.2.1
    exact ⟨by simpa only [mul_zero] using! g'.price.detZ, g'.det_low⟩
  lifts := by
    refine ⟨fun z => z.2.2 ⬝ᵥ ((bg.lifts.model (z.1,z.2.1))⁻¹ *ᵥ z.2.2), ?_⟩
    intro x _ z hz
    have g' := (bg.lifts.models trivial (hz.fst.pair hz.snd.fst)).inv_mat (hg _ _).det_neg.ne
    exact Reads.sum (s := Finset.univ) (fun i _ => (hz.snd.snd i).mul (g'.mulVec hz.snd.snd i))

/-- What we need of the edited metric and its test Hamiltonian,
for making a new plate. -/
structure Polaroid (e : Era) (g : Bed) (H : Screen) : Prop where
  cal : e.Calibrated
  skin : e.Skin g
  mist : e.Mist H
  quad (v z) : z ∈ e.Ω → Price (100 * e.opWidth) (H v z - qFilm g v z)

theorem Polaroid.film [ArcTheory] [RawTheory] [Warden.RepairTheory]
    {e : Era} {g H} (p : e.Polaroid g H) :
    Prize.Film e.opWidth (100 * e.opWidth) g (e.glaze g H) := by
  have hg := p.skin.gross.width.mono e.wd_op
  have q := quad_uniform hg p.skin.healthy
  let f := p.cal.fade_ok
  let diff := Function.uncurry (H - qFilm g)
  refine ⟨e.op_pos, le_rfl, p.skin.healthy, hg, ?_, ?_, ?_⟩
  · intro z hz
    refine (q.hol z).add (f.hol (z := z.2.1) (f := diff) Hol.id.snd.fst
      (fun _ h => disc_anti (e.rwth_wd.trans e.wd_op) h.snd.fst) ?_)
    exact fun h => (p.mist.hol z.1 z.2 ⟨hz, e.in_fade_J h⟩).sub (q.hol z)
  · refine (q.lifts.mono (Set.subset_univ _)).add (f.lift (f := diff) LiftsOn.id.snd.fst ?_)
    exact (p.mist.lifts.mono (fun _ h => ⟨trivial, h.1, e.in_fade_J h.2⟩)).sub
      (q.lifts.mono (Set.subset_univ _))
  · intro v z hz
    change Price _ (_ - qFilm g v z)
    rw [glaze, add_sub_cancel_left]
    by_cases off : e.fade z.1 = 0
    · rw [off, zero_mul]; exact .zero
    have fprice : Price 0 (e.fade z.1) := e.strip_price ..
    rw [← zero_add (100 * _)]
    exact fprice.mul (p.quad v z ⟨hz, e.in_fade_J (f.win off)⟩)

/-! ## Changing plate -/

structure Lamp (e : Era) (F : Plate.Family K) : Prop where
  joint : Joint e.plateOut F
  time (v z) : z ∈ slit → z.1 ∈ e.clear → ∀ s t, Round e.y.time.inherited e.y.time.slow s t →
    F (v + s) (Plate.shift t z) = F v z
  axial (v z) : z ∈ slit → z.1 ∈ e.clear → AxialAt (F v) z

section
variable (e : Era)

def polish (F : Plate.Family K) : Plate.Suite K :=
  fun v => ⟨(e.plate v).S, fun z =>
    (e.plate v).H z + e.filterMask z.1 * (F v z - (e.plate v).H z)⟩

theorem polish_H (F v z) : (e.polish F v).H z =
    (e.plate v).H z + e.filterMask z.1 * (F v z - (e.plate v).H z) := rfl
end

variable {e : Era}

theorem Calibrated.polish_unchanged (h : e.Calibrated) (F v z) (hx : z.1 ∉ e.clear) :
    (e.polish F v).H z = (e.plate v).H z := by
  rw [polish_H, not_not.mp (mt h.filtered hx), zero_mul, add_zero]

omit [Request] [Design] [Forecast] in
private theorem slide (t) (z : Pt K) :
    Plate.shift t z = (AxK.shiftT t z.1, z.2) := by
  refine Prod.ext ?_ rfl
  funext i
  cases i using Fin.cases <;> simp [Plate.shift, AxK.shiftT, ksp]

private theorem joint_filterMask [ArcTheory] [Warden.RepairTheory] (h : e.Calibrated) :
    Joint0 e.plateOut (fun _ z => e.filterMask z.1) := by
  have ok := h.filter_ok.width
  have le := e.rwth_wd.trans (e.wd_op.trans e.op_plate)
  have pos := e.op_pos.le.trans e.op_plate
  exact
    ⟨pos, fun _ _ _ _ _ => rfl,
     fun x _ => (ok.hol x.2.1).comp Hol.id.snd.fst (fun _ hy => disc_anti le hy.snd.fst),
     LiftsOn.id.snd.fst.post ok.lifts,
     fun _ _ _ => (e.filterMask_price _).mono (neg_nonpos.mpr pos)⟩

namespace Lamp
variable (h : e.Calibrated) {F} (lit : e.Lamp F)
include lit h

omit lit in
private theorem same (v z v' z')
    (filter_eq : e.filterMask z'.1 = e.filterMask z.1)
    (same : (e.plate v').H z' = (e.plate v).H z)
    (same' : z.1 ∈ e.clear → F v' z' = F v z) :
    (e.polish F v').H z' = (e.polish F v).H z := by
  rw [polish_H, polish_H, filter_eq, same]
  by_cases off : e.filterMask z.1 = 0
  · rw [off, zero_mul, zero_mul]
  · rw [same' (h.filtered off)]

variable {pr : Vach} {reach : Reach} (t : e.Tender pr reach)
include t

theorem polish_periods : Periods e.hall e.y fun v => (e.polish F v).H where
  round s u r v z hz :=
    same h _ _ _ _ (by rw [slide]; exact h.filter_ok.time ..)
      (t.periods.round s u r _ hz) (fun hx => lit.time v z hz hx s u r)
  spin v θ r z hz :=
    same h _ _ _ _ (h.filter_ok.rot θ z.1)
      (t.periods.spin v θ r _ hz) (fun hx => lit.axial v z hz hx θ)

theorem polish_axial (v z) (hz : z ∈ slit) (hx : |e.level z.1| ≤ 3 * e.u) :
    AxialAt (e.polish F v).H z :=
  fun θ => same h _ _ _ _ (h.filter_ok.rot θ z.1) (t.axial v z hz hx θ)
    (fun hclear => lit.axial v z hz hclear θ)

theorem polish_works [ArcTheory] [Warden.RepairTheory] : Works e.plateOut (e.polish F) := by
  have w := t.works.mono e.in_out
  have gap := lit.joint.sub w.graph
  refine ⟨w.mix, w.graph.add (gap.mask (joint_filterMask h) ?_), w.safe⟩
  intro v z hz
  simpa only [zero_add] using! (e.filterMask_price z.1).mul (gap.paid v z hz)

end Lamp

namespace Tender
variable [Plate.Theory]
variable (h : e.Calibrated) {pr : Vach} {reach : Reach} (t : e.Tender pr reach)
include h t

theorem still (v z) (hz : z ∈ band) (hx : z.1 ∈ e.clear) :
    (e.plate v).back z = z ∧ (e.plate v).target z = (e.plate v).H z := by
  refine (t.works.valid v).read.still (band_subset_slit hz) ?_
  filter_upwards [disc_mem_nhdsZ (Scope.width e.y)] with x hx'
  have hb := disc_subset_band hz e.width_pos.le hx'
  have w := h.J_win (h.room_J _ (h.clear_J hx) hx'.fst)
  refine t.near v x (band_subset_slit hb) ?_
  rw [abs_of_pos (by doors [h.lengths, w])]
  doors [h.lengths, w]

private theorem back_in (v z) (hz : z ∈ band) (hx : ((e.plate v).back z).1 ∈ e.clear) :
    z.1 ∈ e.clear := by
  have r := (t.works.valid v).read
  have hb := r.back_map.band_mem hz
  have pos := r.pos_back (band_subset_slit hb)
  rw [(t.still h _ _ hb hx).1, r.pos_back (band_subset_slit hz)] at pos
  rw [pos]
  exact hx

theorem target_id (F v z) (hz : z ∈ band) :
    (e.polish F v).target z = (e.plate v).target z +
      e.filterMask z.1 * (F v z - (e.plate v).target z) := by
  have edit : (e.polish F v).target z = (e.plate v).target z +
      e.filterMask ((e.plate v).back z).1 *
        (F v ((e.plate v).back z) - (e.plate v).H ((e.plate v).back z)) :=
    add_right_comm _ _ _
  rw [edit]
  by_cases hx : z.1 ∈ e.clear
  · rw [(t.still h v z hz hx).1, (t.still h v z hz hx).2]
  · rw [not_not.mp (mt h.filtered hx),
      not_not.mp (mt h.filtered (mt (t.back_in h v z hz) hx)),
      zero_mul, zero_mul]

/-- Accuracy for the old plate needed only off the brightness zone;
for the new patch only in the clearance zone. -/
theorem target_cost (F v z) (hz : z ∈ band) {r} (b)
    (old : z.1 ∉ e.bright → Price r ((e.plate v).target z - b))
    (new : z.1 ∈ e.clear → Price r (F v z - b)) :
    Price r ((e.polish F v).target z - b) := by
  rw [t.target_id h F v z hz]
  by_cases on : z.1 ∈ e.bright
  · rw [h.filter_eq on, one_mul, add_sub_cancel]
    exact new (h.filtered (by rw [h.filter_eq on]; exact one_ne_zero))
  rw [add_sub_right_comm]
  refine (old on).add ?_
  by_cases off : e.filterMask z.1 = 0
  · rw [off, zero_mul]; exact .zero
  rw [← zero_add r]
  exact (e.filterMask_price _).mul ((new (h.filtered off)).sub_trans (old on).sub_symm)

end Tender

/-! ## Earning the scan -/

open T.Glide

section
variable (e : Era)

/-- The costlier scan demands stay off the aperture during this edit. -/
def Gate (reach : Reach) : Prop :=
  ∀ v j x, x ∈ e.clear → 0 ≤ j → reach v j x ≤ 0.976 → ¬ e.Aperture 230 x

abbrev lockRate := 10 * e.topRate

/-- Lock to old calculation, on upper regions where metric is unedited. -/
def Lock (pr : Vach) (prize : Bed → Vach) : Prop :=
  ∀ g, e.Skin g →
    ∀ a, 1.51 * e.u ≤ a → a ≤ 1.95 * e.u → e.TailEq g a →
      ∀ v x, Fuzzy a (e.level x) →
        Price e.lockRate ((prize g v).E x - (pr v).E x) ∧
        ∀ p, ExactPrice 0 p →
          Price e.lockRate ((prize g v).graph (x,p) - (pr v).graph (x,p))

/-- Goal in the clearance zone, before splicing. -/
def Wins (F : Plate.Family K) (prize : Vach) : Prop :=
  ∀ i v x, x ∈ e.clear → x ∈ e.sector i →
    Price (e.net i) ((prize v).E x) ∧
    ∀ p, p ⬝ᵥ p = 1 → Price (e.net i) (F v (x,p) - (prize v).graph (x,p))

theorem p_mono (e : Era) : Monotone e.y.year.p :=
  fun _ _ k => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) k)
    (by change 0 ≤ e.y.f * e.y.page.v 234.5; gilt e)

theorem p_pos (j) : 0 < e.y.year.p j :=
  lt_of_lt_of_le (by gilt e) (e.p_mono (Fin.zero_le _))

theorem rank_gold (j) : 54.6 * e.y.year.p j ≤ e.net .gold := by
  rw [net]
  change _ ≤ 8.21 * (e.y.year.p 31 * 10^15)
  have k := e.p_mono (show j ≤ 31 from Fin.le_last _)
  calc
    _ ≤ 54.6 * e.y.year.p 31 := by gcongr
    _ ≤ _ := by
      rw [mul_comm (e.y.year.p _) (10^15), ← mul_assoc 8.21]
      refine mul_le_mul_of_nonneg_right ?_ (e.p_pos _).le
      norm_num

theorem rank_lock (j) : 54.6 * e.y.year.p j ≤ e.lockRate :=
  (e.rank_gold j).trans (by rw [net]; unfold lockRate; gilt e)

theorem pay_lock (i) : e.pay i ≤ e.lockRate := by
  unfold lockRate
  cases i <;> rw [pay] <;> gilt e

abbrev scan := e.hall.Scan e.y.X (-0.01)
abbrev cone := e.hall.coneWidth e.y.X

end

namespace Calibrated
variable (h : e.Calibrated)
include h

theorem bright_clear : e.bright ⊆ e.clear := by
  unfold bright clear
  intro x hx
  doors [h.lengths, hx]

private theorem deep_scan {x} (sx : e.scan x) (hx : x ∉ e.bright) :
    2 * e.u ≤ e.level x := by
  have k : 0.995e-6 * e.W ≤ e.level x := by
    convert sx.1 using 1
    unfold Hall.front W
    ring
  exact le_of_not_gt (fun y => hx ⟨by doors [k, h.lengths], y.le⟩)

private theorem broader {x} (sx : e.scan x) :
    e.hall.Scan e.y.X (-0.02) x ∧ e.cone (-0.01) ≤ e.cone (-0.02) := by
  have x_pos := h.X_pos
  have w_pos : 0 < Hall.collar e.y.X := h.W_pos
  refine ⟨⟨le_trans ?_ sx.1, fun hm => le_trans (sx.2 hm) ?_⟩, ?_⟩
  · unfold Hall.front; gcongr; norm_num
  · unfold Hall.rim; gcongr; norm_num
  · unfold cone Hall.coneWidth; gcongr; norm_num

theorem clear_sector (i) {x} (hx : x ∈ e.clear) (k : i = .gold → ¬ e.Aperture 230 x) :
    x ∈ e.sector i := by
  refine ⟨?_, k⟩
  unfold clear at hx
  unfold ledgeTop
  doors [h.lengths, hx, h.tiers i]

private theorem bid {reach} (gate : e.Gate reach)
    (v) (j : Year.Rank) {x} (hx : x ∈ e.clear) (r : reach v ((j.val : ℤ) - 1) x ≤ 0.976) :
    ∃ i, x ∈ e.sector i ∧ 54.6 * e.y.year.p j ≤ e.net i := by
  by_cases z : j = 0
  · subst j
    exact ⟨.bronze, h.clear_sector _ hx (by simp), by rw [net]; gilt e⟩
  · have n : 0 < j.val := Fin.pos_of_ne_zero z
    exact ⟨.gold, h.clear_sector _ hx (fun _ => gate _ _ x hx (by omega) r), e.rank_gold j⟩

end Calibrated

omit [Request] [Design] [Forecast] in
private theorem unit_band {x p} (hp : p ⬝ᵥ p = 1) : (x,p) ∈ band :=
  sphere_subset_band hp

namespace Lock
variable (h : e.Calibrated) {pr prize reach} (l : e.Lock pr prize) (t : e.Tender pr reach)
variable {g} (s : e.Skin g)
include h l t s

private theorem high_fit (v) (j : Year.Rank) {x} (sx : e.scan x)
    (r : reach v ((j.val : ℤ) - 1) x ≤ 0.976) (hx : x ∉ e.bright) :
    (prize g v).Fits e.hall (e.cone (-0.01)) (54.6 * e.y.year.p j) (e.plate v) x := by
  have k := h.deep_scan sx hx
  obtain ⟨k', le⟩ := h.broader sx
  have paid := t.upper v j x (by doors [k, h.lengths]) k' (r.trans (by norm_num))
  obtain ⟨m,n⟩ := l _ s _ (by doors [h.lengths]) le_rfl
    (fun _ _ hy => s.thru _ _ (by doors [h.lengths, hy]))
    v x (by doors [k, h.lengths])
  refine (paid.mono le ?_).change_prize (fun i j' => (m.entry i j').mono (e.rank_lock j))
    (fun p hp _ => (n p (unit_band (x := x) hp)).mono (e.rank_lock j))
  exact mul_le_mul_of_nonneg_right (by norm_num) (e.p_pos _).le

/-- For the sweep engine, the effective density is already expensive
on the top overlap. -/
theorem top (i) {a} (lo : 1.51 * e.u ≤ a) (hi : a ≤ 1.95 * e.u)
    (tail : e.TailEq g a) (v x) (hx : x ∈ e.apron i) (up : Fuzzy a (e.level x)) :
    Price (e.pay i) ((prize g v).E x) := by
  have wx := h.J_win hx.1
  have wx' : x ∈ e.win e.u (3 * e.u) := by doors [wx, lo, up, h.lengths]
  have old : Price (e.pay i) ((pr v).E x) := by
    intro j k
    cases i
    · exact ((t.inlet v x wx').1 j k).mono (by rw [pay]; gilt e)
    · exact ((t.gold v x wx' (hx.2 rfl)).1 j k).mono (by rw [pay]; gilt e)
  have cost := (l _ s _ lo hi tail v x up).1.mono (e.pay_lock i)
  simpa only [sub_add_cancel] using cost.add old

end Lock

theorem Wins.earns [Plate.Theory] [ArcTheory] [Warden.RepairTheory]
    (h : e.Calibrated) {pr} {prize : Bed → Vach} {reach F g}
    (w : e.Wins F (prize g)) (lit : e.Lamp F) (s : e.Skin g)
    (t : e.Tender pr reach) (gate : e.Gate reach) (l : e.Lock pr prize) :
    e.Earns g (e.polish F) (prize g) reach where
  toSkin := s
  works := lit.polish_works h t
  periods := lit.polish_periods h t
  mix _ := rfl
  thru_plate := h.polish_unchanged F
  axial := lit.polish_axial h t
  earns v j x sx r := by
    have high := l.high_fit h t s v j sx r
    have k := fun hx => h.bid gate v j hx r
    constructor
    · by_cases hx : x ∈ e.bright
      · obtain ⟨i, own, cost⟩ := k (h.bright_clear hx)
        exact (w i v x (h.bright_clear hx) own).1.mono cost
      · exact (high hx).1
    · intro p hp hc
      refine t.target_cost h F v (x,p) (unit_band hp) _ (fun hx => (high hx).2 p hp hc)
        (fun hx => ?_)
      obtain ⟨i, own, cost⟩ := k hx
      exact ((w i v x hx own).2 p hp).mono cost
  fresh v x hx ext := by
    have bright : x ∈ e.bright := by
      unfold Era.bright; doors [h.lengths, hx]
    have c := h.bright_clear bright
    have sec := h.clear_sector .gold c (fun _ ap =>
      ext (ap.mono e.y.scale.Δ_pos.le (by norm_num)))
    obtain ⟨val, graph⟩ := w _ v x c sec
    have le : 6 * e.topRate ≤ e.net .gold := by rw [net]; gilt e
    exact ⟨val.mono le, fun p hp =>
      t.target_cost h F v (x,p) (unit_band hp) _ (fun k => (k bright).elim)
        (fun _ => (graph p hp).mono le)⟩

/-! ## Reading the film

Read on the sphere only; rehang by homogeneity.
No Euler requirement for the test Hamiltonian. -/

abbrev energy (e : Era) (g : Bed) (H : Screen) (v : K) :=
  Prize.read (g v) (e.glaze g H v)

def lamp (e : Era) (g : Bed) (H : Screen) (v : K) :=
  rehang 1 (e.energy g H v)

namespace Polaroid
variable {g H} (p : e.Polaroid g H)
include p

private theorem equiv (v z v' z') (hz : z ∈ band) (hx : z.1 ∈ e.clear)
    (hz' : z' ∈ band) (hx' : z'.1 ∈ e.clear)
    (g₀ : Prize.N (g v') z' = Prize.N (g v) z)
    (h : ∀ τ, hang z τ ∈ e.Ω → H v' (hang z' τ) = H v (hang z τ)) :
    e.energy g H v' z' = e.energy g H v z := by
  refine top_congr hz' hz g₀ (fun τ hτ => ?_)
  rw [glaze_eq p.cal _ _ _ _ (show (hang z' τ).1 ∈ _ from hx'),
      glaze_eq p.cal _ _ _ _ (show (hang z τ).1 ∈ _ from hx)]
  exact h τ ⟨Prize.hang_band hz hτ, p.cal.clear_J hx⟩

private theorem time (v z) (hz : z ∈ band) (hx : z.1 ∈ e.clear)
    (s t) (hs : Round e.y.time.inherited e.y.time.slow s t) :
    e.energy g H (v+s) (Plate.shift t z) = e.energy g H v z := by
  rw [slide]
  refine p.equiv _ _ _ _ hz hx hz ?_ ?_ (fun τ hτ => p.mist.time _ _ hτ _ _ hs)
  · change _ ≤ e.level (AxK.shiftT t _) ∧ _
    rw [p.cal.time]
    exact hx
  · exact congrArg (fun a => OpticK.root a z.2) (p.skin.gross.time hs v z.1)

private theorem rot [AxK.Theory] (v z) (hz : z ∈ band) (hx : z.1 ∈ e.clear) (θ) :
    e.energy g H v (Plate.rot θ z) = e.energy g H v z := by
  refine p.equiv _ _ _ _ hz hx (rot_mem_band θ hz) ?_ ?_ ?_
  · change _ ≤ e.level (AxK.rot θ z.1) ∧ e.level (AxK.rot θ z.1) ≤ _
    rw [p.cal.rot]
    exact hx
  · have w : z.1 ∈ e.win (0.04e-6 * e.W) e.ceiling := by
      unfold clear at hx
      doors [p.cal.lengths, p.cal.ceiling_lo, hx]
    change OpticK.root (g v (AxK.rot θ z.1)) _ = _
    rw [p.skin.warm.axial _ _ w θ]
    exact Rain.root_rot ..
  · intro τ hτ
    have r := p.mist.axial v _ hτ θ
    change H v (_, AxK.rotM θ *ᵥ ktx τ z.2) = _ at r
    rw [AxK.rotM_mulVec, rot_ktx] at r
    exact r

variable [Warden.LowTheory] [Foyer.FrameTheory] [ShellTheory]
variable [ArcTheory] [RawTheory] [Warden.RepairTheory]

private theorem joint [ElemTheory] : Joint e.plateOut (e.lamp g H) := by
  refine Joint.mono ⟨?_, ?_, ?_, ?_, ?_⟩ e.op_out
  · exact mul_nonneg (by norm_num) e.op_pos.le
  · exact fun _ => degree_one.mp (degree_rehang ..)
  · intro ⟨v,z⟩ hz
    exact hol_rehang_joint (F := e.energy g H) _ hz (mul_nonneg (by norm_num) e.op_pos.le)
      (p.film.shellGroup.laws.hol (snapUnit_mem_band (band_subset_slit hz)))
  · have k := lifts_rehang_joint (F := e.energy g H) (U := Set.univ) 1
      (p.film.shellGroup.laws.lifts.mono (fun _ hx => sphere_subset_band hx.2))
    exact k.mono (fun _ hx => ⟨trivial, band_subset_slit hx⟩)
  · intro v
    refine (paid_rehang 1 (fun _ hz => ?_)).mono
      (neg_nonpos.mpr (mul_nonneg (by norm_num) e.op_pos.le))
    exact ((p.film.frame v).exact_read (sphere_subset_band hz)).price

theorem lamp [AxK.Theory] [ElemTheory] : e.Lamp (e.lamp g H) where
  joint := p.joint
  time v z hz hx s t hs := by
    unfold Era.lamp rehang
    rw [len_shift, snapUnit_shift,
        p.time _ _ (snapUnit_mem_band hz) hx s t hs]
  axial v z hz hx θ := by
    unfold Era.lamp rehang
    have snap : snapUnit (Plate.rot θ z) = Plate.rot θ (snapUnit z) := by
      rw [snapUnit, len_rot, ← rot_zoom]; rfl
    rw [len_rot, snap,
        p.rot _ _ (snapUnit_mem_band hz) hx θ]

/-- Test the comparison price pointwise. No derivative losses. -/
theorem lamp_price (v z) (hz : z ∈ sphere) (hx : z.1 ∈ e.clear)
    {H' : FullFn K} {w r q} (f : Prize.Frame w r (g v) H')
    (k : ∀ ξ, ExactPrice 0 ξ → Price q (H v (z.1, ξ) - H' (z.1, ξ))) :
    Price q (e.lamp g H v z - Prize.read (g v) H' z) := by
  rw [Era.lamp, rehang_sphere _ _ hz]
  have band := sphere_subset_band hz
  refine f.compare (p.film.frame v) band (by rw [sub_self]; exact .zero) ?_
  rw [glaze_eq p.cal _ _ _ _ (show (Plate.shell _ z).1 ∈ _ from hx)]
  rw [← sub_zero (H v _), ← f.zero band]
  exact k _ (f.band_read band)

end Polaroid

end

/-!
# Horizontal comparison of the oracle

Aligning the trim to the full portfolio, and checking purity
for flux recovery.
-/

open Ultra ZoomCalc Silo
open scoped Matrix
open Invoice Campaign.Smear

section
variable [Request] [Design] [Forecast] [Zoom]

section
variable (e : Era)

/-- Price of comparing through a ledger. -/
def premium : Tier → ℝ
  | .bronze => 58 * e.p0
  | .gold => 20 * e.topRate

theorem pay_premium (i) : e.pay i ≤ e.premium i := by
  cases i <;> rw [pay, premium] <;> gilt e

theorem basic_premium (i) : e.basic ≤ e.premium i := by
  cases i <;> rw [premium] <;> gilt e

/-- Region for alignment. -/
def behind : Tier → Set K4
  | .bronze => Set.univ
  | .gold => e.V

abbrev spot (i) := e.focus.loc (e.behind i) (e.premium i)

end

section
open scoped XPay

/-! ## Widths and margins -/

variable {e : Era}

theorem Calibrated.page (h : e.Calibrated) : e.y.page.Next e.z.page :=
  h.step.page ▸ h.zcut.page

theorem world_w (e : Era) : e.world.w = e.z.x * c 191 := rfl

theorem world_e (e : Era) : e.world.e = e.z.f * e.z.page.v 241 := rfl

/-- Paying across years. -/
scoped macro "ogive " e:term:max h:term:max : tactic =>
  `(tactic| xpay ($e).y.pos
     [($e).rate0, ($e).rate31, ($e).stipend, ($e).wd_range,
      ($h).page, ($h).step.x, ($e).world_w, ($e).world_e])

namespace Calibrated

variable (h : e.Calibrated)
include h

theorem pay_margin (i) :
    e.pay i + 10 ^ 50 * e.world.w ≤ e.premium i := by
  cases i <;> rw [pay, premium] <;> ogive e h

theorem spot_margin (i) :
    e.premium i + 10 ^ 6 * e.world.w ≤ e.world.e := by
  cases i <;> rw [premium] <;> ogive e h

theorem spot_budget (i) : e.premium i ≤ e.world.e := by
  cases i <;> rw [premium] <;> ogive e h

theorem width_w : Scope.width e.y ≤ e.world.w := by ogive e h

theorem wd_w : e.wd ≤ e.world.w := by ogive e h

theorem sector_width (k : Scope.Weather e.ann e.y) (i) :
    Scope.Room (Scope.width e.y) (e.sector i) := by
  have base : Fuzzy (0.10e-6 * e.y.nextDial.W) (e.inset i) := by
    rw [← h.W_next]
    doors [h.tiers i, h.lengths]
  have hi : Fuzzy (0.10e-6 * e.y.nextDial.W) e.ledgeTop := by
    rw [← h.W_next]
    unfold ledgeTop
    doors [h.lengths]
  intro x hx y hy
  refine ⟨k.room_strip k.width_fee' (Scope.Weather.wax_low base)
    (Scope.Weather.wax_low hi) _ hx.1 hy, ?_⟩
  intro g ap
  apply hx.2 g
  refine k.admit_perturb k.width_fee' ap (h.tube ?_) (by rw [← neg_sub]; exact High.neg hy)
  -- level of x in sector
  have w := h.J_win (h.sector_apron i hx).1
  rw [abs_of_pos (by doors [w, h.lengths])]
  doors [w, h.lengths]

theorem apron_behind (i) : e.apron i ⊆ e.behind i := by
  cases i
  · exact Set.subset_univ _
  · exact fun _ hx => (h.J_V hx.1).mpr (hx.2 rfl)

theorem sector_gold : e.sector .gold ⊆ e.V :=
  (h.sector_apron _).trans (h.apron_behind .gold)

theorem behind_width (k : Scope.Weather e.ann e.y) (i) :
    Scope.Room (Scope.width e.y) (e.behind i) := by
  cases i
  · exact fun _ _ => Set.subset_univ _
  · exact h.room_V k

theorem spot_width (k : Scope.Weather e.ann e.y) (i) {w}
    (hw : Scope.width e.y ≤ w) :
    Avg.Wide w (e.spot i).Ω :=
  fun _ hz _ hd => ⟨h.room_Ω _ hz.1 (disc_anti hw hd),
    ((h.behind_width k _).mono hw) _ hz.2 (High.fst hd)⟩

end Calibrated

theorem cheap99_mono (e : Era) :
    Monotone (fun i => 0.99 * e.y.year.cheap i) :=
  fun _ _ k => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (e.p_mono k) (by positivity)) (by positivity)

theorem basic_cheap (e : Era) (i : Year.Rank) :
    e.basic ≤ 0.99 * e.y.year.cheap i :=
  le_trans (by gilt e) (e.cheap99_mono (Fin.zero_le _))

theorem Calibrated.bronze_cheap (h : e.Calibrated) {i : Year.Rank} (hi : i ≠ 0) :
    e.premium .bronze + 10 ^ 6 * e.world.w ≤ 0.99 * e.y.year.cheap i :=
  le_trans
    (by
      change _ ≤ 0.99 * ((e.y.f * e.y.page.v 234.5 * (10 ^ 32) ^ 1) / 10 ^ 14)
      rw [premium]
      ogive e h)
    (e.cheap99_mono (show 1 ≤ i from (Fin.pos_of_ne_zero hi)))

end

/-! ## Angular curtain for the second pass -/

section
open T.Glide

variable {e : Era}

abbrev pitchCost (e : Era) := e.y.x * Dial.room e.y.oldPage

theorem pitch_pos (e : Era) : 0 < e.pitchCost := by gilt e

theorem pitch_low (e : Era) : Low e.pitchCost e.y.dial.Δ :=
  (ExactPrice.mon _).low

/-- Whole or shaded sector. -/
abbrev angles (e : Era) (i : Tier) :=
  {y | i = .gold → ¬ e.y.dial.Ap e.ann 230 y}

theorem pitch_ok (e : Era) : e.pitchCost ≤ e.ry e.du := by
  unfold pitchCost ry du
  split <;> gilt e

namespace Calibrated
variable (h : e.Calibrated)
include h

theorem sector_ok (i : Tier) :
    (e.window i).Sector (e.inset i) e.ledgeTop (e.sector i) := by
  refine ⟨⟨(h.inset_order i).1, (h.inset_order i).2, le_rfl⟩,
    h.sector_zone i, e.angles i, ?_, ?_⟩
  · intro d k y hy z hz g ap
    exact hy g (ap.perturb e.y.scale.Δ_pos.le e.pitch_low (by
      rw [← neg_sub]
      exact High.neg (High.mono hz (e.pitch_ok.trans (e.ry_mono k.1)))))
  · intro p hp
    rw [show (e.window i).b = e.ann from rfl]
    change (_ ∧ (_ → ¬ e.y.dial.Admit _ _ (e.ann.pocketChart p))) ↔ _
    rw [Dial.admit_pocket h.regular hp, h.chart hp, and_assoc]
    rfl

private theorem bronze_curtain :
    e.Curtain .bronze (fun _ => 1) :=
  ⟨fun _ => Price.one, fun _ _ => rfl, fun _ hx _ => ⟨h.zone_J _ hx, by simp⟩,
   fun _ _ => rfl, fun _ _ => rfl, LiftsOn.const _, fun _ _ _ _ _ _ => Hol.const _, h.sector_ok _⟩

private theorem bay_near {i x} (hx : x ∈ (e.window i).zone) :
    e.ann.Near (e.ann.pitch x) := by
  have k := h.J_win (h.zone_J _ hx)
  apply h.near
  rw [abs_of_pos (by doors [k, h.lengths])]
  doors [k, h.lengths]

variable {φ : K → K} {β : KV 4 → K} {p : ℝ}
variable (m : Visor e.y.dial e.ann 235 e.pitchCost φ) (r : Draped e.ann p φ β)

include m r

private theorem draped_wx {q d} (k : e.Center q d) (hu : Fuzzy (q 2) (5 * e.u)) (v) :
    Hol (fun z => β (e.ann.pocketChart z.2)) (e.ball v q d) := by
  have chart {q'} (c : e.Center q' d) : β (e.ann.pocketChart q') = φ (q' 3) := by
    have n : e.ann.Near ((e.ann.pocket q') 2) := by
      have b : e.ann.pocket q' ∈ e.ann.band := c.band
      rw [← h.regular.pitch_chart b]
      exact h.near (show |e.level (e.ann.pocketChart q')| ≤ _ from
        (h.chart c.band).symm ▸ c.bound)
    change β (e.ann.chart _) = _
    rw [r.near _ n]
    congr 1
    exact mul_div_cancel₀ _ h.regular.a.pos.ne'
  refine Hol.congr ((m.uniform.hol (q 3)).comp (Hol.id.snd.apply 3) ?_)
    (fun _ hz => (chart (k.move hz.2)).symm)
  exact fun _ hz => (hz.2 3).mono (e.pitch_ok.trans (e.ry_mono (k.du hu)))

private theorem gold_curtain : e.Curtain .gold (fun x => 1 - β x) where
  price x := Price.one.sub (Price.one.of_abs_le (by
    rw [abs_of_nonneg (r.range x).1, abs_one]
    exact (r.range x).2))
  time t x := by rw [r.time]
  rot t x := by rw [r.rot]
  lifts := (LiftsOn.const 1).sub r.uniform.lifts
  wx v q hq hx d hd := by
    have w := h.J_win (h.zone_J _ hx)
    change _ ≤ e.level _ ∧ e.level _ ≤ _ at w
    rw [h.chart hq] at w
    exact (Hol.const 1).sub (h.draped_wx m r ⟨h,
      by doors [w, h.lengths], by doors [w, h.lengths], hd⟩ (by doors [w, h.lengths]) v)
  on x hx := by
    have n := h.bay_near (h.sector_zone _ hx)
    obtain ⟨q, hq, rfl⟩ := h.regular.onto (h.regular.near_wide n)
    rw [h.regular.pitch_chart hq] at n
    have off : φ (e.ann.a * q 3) = 0 := by
      by_contra on
      exact hx.2 rfl ⟨_, hq, rfl, (m.support on).mono e.y.scale.Δ_pos.le (by norm_num)⟩
    rw [r.near q n, off, sub_zero]
  support x hx on := by
    refine ⟨h.zone_J _ hx, fun _ hp => on ?_⟩
    have n := h.bay_near hx
    obtain ⟨q, hq, rfl, a⟩ := hp
    rw [h.regular.pitch_chart hq] at n
    rw [r.near q n, m.on (a.mono e.y.scale.Δ_pos.le (by norm_num)), sub_self]
  sectorOK := h.sector_ok _

omit m r

theorem curtain [VisorTheory] (i) : ∃ w, e.Curtain i w := by
  cases i
  · exact ⟨_, h.bronze_curtain⟩
  obtain ⟨_, m⟩ := VisorTheory.visor h.regular e.pitch_pos e.y.scale.Δ_pos e.pitch_low
    (show (0 : K) ≤ 235 by positivity)
  obtain ⟨_, r⟩ := VisorTheory.drape h.regular e.pitch_pos.le m.uniform m.range m.turn m.rev
  exact ⟨_, h.gold_curtain m r⟩

end Calibrated

end

/-! ## Criteria on the packets

These are properties of the full portfolio and the delivery
programs, irrespective of the metric we choose in a pass. Tested
only at active annual gauges, and only in the phase regions of use.
-/

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Office]

structure Tests (e : Era) : Prop where
  cal : e.Calibrated
  weather : Scope.Weather e.ann e.y
  fenced (v a) (ha : a ∈ e.active) : (e.panel v a).Gated e.V
  hush (v a) (ha : a ∈ e.active) (drop : a ∉ e.retained) :
    (e.panel v a).Hushed e.V (e.premium .gold)
  clean (v a) (ha : a ∈ e.active) :
    (e.panel v a).Clean e.V (e.premium .gold)
  pale (v a) (ha : a ∈ e.active) (rank : a.rank = 0) :
    (e.panel v a).Clean e.U (e.premium .bronze)
  guest_gated : e.guest.Gated (e.spot .gold) e.V
  guest_visible (i) : e.guest.Visible (e.spot i)
  guest_expensive : e.guest.Expensive e.basic
  guest_clean (i) : e.guest.Clean e.world (e.sector i) (e.premium i)

variable {e : Era}

omit [Pen.Press] [Pen.Chief] in
theorem fullLedger_all {P : Invoice.Entry → Prop} (v) :
    (∀ a ∈ e.fullLedger v, P a) ↔ P e.guest ∧ ∀ a ∈ e.active, P (.pen (e.panel v a)) := by
  rw [fullLedger, List.forall_mem_cons, pens, Ledger.forall_cells]

theorem full_valid {v W} (h : (e.fullLedger v).Valid W) :
    e.guest.Valid W ∧ ∀ a ∈ e.active, (e.panel v a).Valid W :=
  (fullLedger_all v (P := fun a => a.Valid W)).mp h

namespace Tests
variable (t : e.Tests)
include t

theorem visible (i v a) : (e.panel v a).Visible (e.spot i) :=
  t.cal.spot_width t.weather _ (Scope.width_lt_pen e.y a 0).le

theorem behind_wide (i) : e.world.Wide (e.behind i) :=
  (t.cal.behind_width t.weather i).mono t.cal.width_w

theorem sector_wide (i) : e.world.Wide (e.sector i) :=
  (t.cal.sector_width t.weather i).mono t.cal.width_w

theorem gated (i v a) (ha : a ∈ e.active) :
    (e.panel v a).Gated (e.behind i) := by
  cases i
  · exact Panel.Gated.univ _
  · exact t.fenced v a ha

variable [Guarantee]

private theorem costly {v} {a : Year.Cell} (nz : a.rank ≠ 0) (good : (e.panel v a).Good) :
    (e.panel v a).Expensive (e.premium .bronze + 10 ^ 6 * e.world.w) :=
  good.expensive99.mono (t.cal.bronze_cheap nz)

private theorem skip {v a} (i) (ha : a ∈ e.active) (drop : a ∉ e.retained)
    (good : (e.panel v a).Good) :
    Entry.Skip (e.spot i) (e.behind i) (.pen (e.panel v a)) := by
  cases i with
  | bronze =>
    have nz : a.rank ≠ 0 := fun r => drop ((e.mem_retained).mpr ⟨ha, .inl r⟩)
    refine .expensive ((t.costly nz good).mono ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (e.width_pos.le.trans t.cal.width_w))
  | gold =>
    exact .gated (t.fenced v a ha) ((t.hush v a ha drop).expensiveOn good)

theorem align {v i} (valid : (e.fullLedger v).Valid (e.spot i)) :
    Align (e.spot i) (e.behind i) (e.keepLedger v) (e.fullLedger v) := by
  obtain ⟨guest, pens⟩ := full_valid valid
  have g : e.guest.Gated (e.spot i) (e.behind i) := by
    cases i
    · exact guest.gated
    · exact t.guest_gated
  refine (Align.pair (Entry.Pair.refl g (.inl (t.guest_visible i)))).append
    (r' := e.pens e.active v) (l' := e.pens e.retained v) ?_
  exact Align.cells
    (fun _ ha drop => (drop (e.retained_sub ha)).elim)
    (fun _ ha drop => t.skip _ ha drop (pens _ ha).toGood)
    (fun _ _ ha => .pair (.pen (.refl (t.gated _ v _ ha) (t.visible i v _))))

theorem pure (i) {v} (valid : (e.fullLedger v).Valid e.world) :
    (e.fullLedger v).Pure e.world (e.sector i) (e.premium i) := by
  refine (fullLedger_all _ (P := fun a => a.Pure _ _ _)).mpr ⟨.inl (t.guest_clean i), ?_⟩
  intro a ha
  have wide : Avg.Wide ((e.panel v a).w 0) (e.sector i) :=
    (t.cal.sector_width t.weather i).mono (Scope.width_lt_pen e.y a 0).le
  cases i with
  | bronze =>
    by_cases r : a.rank = 0
    · exact .inl ((t.pale v a ha r).restrict (fun _ hx =>
        J_sub (t.cal.sector_apron _ hx).1) wide)
    · exact .inr ⟨t.cal.spot_margin _, t.costly r ((full_valid valid).2 _ ha).toGood⟩
  | gold =>
    exact .inl ((t.clean v a ha).restrict t.cal.sector_gold wide)

theorem expense {v} (valid : (e.fullLedger v).Valid e.world) :
    ∀ a ∈ e.fullLedger v, a.Expensive e.basic :=
  (fullLedger_all _).mpr ⟨t.guest_expensive, fun _ ha =>
    ((full_valid valid).2 _ ha).expensive99.mono (e.basic_cheap _)⟩

end Tests

/-! ## Tracking -/

variable [D.G.Maker]

structure Paid (e : Era) (g : Bed) : Prop where
  receipt (v) : Invoice.Answer (e.fullLedger v) e.world
    (Call.tint (g v)) ((e.royal g).E v) ((e.royal g).H v)
  real (v x i j) : star ((e.royal g).E v x i j) = (e.royal g).E v x i j
  width : UniformZ (Bundle.width e.y.year) (Function.uncurry (e.royal g).E)
  film : Prize.Film (Bundle.width e.y.year) (Bundle.wage e.z.year) g (e.royal g).Hre

/-- A version with sharp estimates. Agreement with the full portfolio
at two levels of accuracy. -/
structure Tracks (e : Era) (g F : Bed) (H : K → Plate.FullFn K) : Prop where
  froth : e.Froth F
  mist : e.Mist H
  density (i v x) : x ∈ e.apron i →
    Price (e.premium i) (Call.tint (F v) x - (e.royal g).E v x)
  phase (i v x p) : x ∈ e.apron i → ExactPrice 0 p →
    Price (e.premium i) (H v (x, p) - (e.royal g).Hre v (x, p))

section
variable [RawTheory] [Guarantee]

namespace Trim
variable {g F : Bed} {H : K → Plate.FullFn K} {v : K} {f : MF} {G : OH}
variable (t : e.Trim g F H v f G) (tests : e.Tests) (paid : e.Paid g)

include t tests paid

private theorem compare (i) :
    Raw.PriceOn (e.behind i) (e.premium i) (f - (e.royal g).E v) ∧
      Raw.PriceOn (e.spot i).Ω (e.premium i) (G - (e.royal g).H v) := by
  have wide : e.focus.Wide (e.behind i) := tests.behind_wide i
  have bud : e.premium i ≤ e.focus.e := tests.cal.spot_budget _
  have l := t.answer.loc wide bud
  have j : e.world.Wide e.J := tests.cal.room_J.mono tests.cal.width_w
  have r := ((paid.receipt v).loc j le_rfl).loc wide bud
  exact l.agree_of_eq r wide (e.focus.loc_views ..) (tests.align r.valid) rfl

private theorem price_density (i) {x} (hx : x ∈ e.apron i) :
    Price (e.premium i) (Call.tint (F v) x - (e.royal g).E v x) := by
  have k : Price (e.premium i) (F v x - (f x).map KC.re) := by
    cases i
    · exact t.density x hx.1
    · rw [t.exact_f x hx.1 (tests.cal.apron_behind .gold hx), sub_self]
      exact Price.zero
  have c := (t.compare tests paid i).1 _ (tests.cal.apron_behind i hx)
  intro a b
  have p : Price (e.premium i) (F v x a b - ((e.royal g).E v x a b).re) :=
    (k.entry a b).sub_trans ((KC.sub_re ..) ▸ (c.entry a b).re)
  have cast {z : KC} (h : star z = z) : KC.ofK z.re = z := by
    have hi : -z.im = z.im := (KC.conj_im z).symm.trans (congrArg _ h)
    exact KC.ext (KC.ofK_re _) (by rw [KC.ofK_im]; linarith only [hi])
  have q := p.ofK
  rw [KC.ofK_sub, cast (paid.real v x a b)] at q
  exact q

private theorem price_ham (i) {x} (hx : x ∈ e.apron i) {p} (hp : ExactPrice 0 p) :
    Price (e.premium i) (H v (x, p) - (e.royal g).Hre v (x, p)) := by
  have j := tests.cal.apron_behind i hx
  have z : (x, p) ∈ e.Ω := in_Ω.mpr ⟨hp, hx.1⟩
  have k : Price (e.premium i) (H v (x, p) - (G (x, p)).re) := by
    cases i
    · exact t.ham _ z
    · rw [t.exact_h _ z j, sub_self]
      exact Price.zero
  have c := (t.compare tests paid i).2 _ ⟨z, j⟩
  exact k.sub_trans ((KC.sub_re ..) ▸ c.re)

end Trim

theorem Oracle.tracked (o : e.Oracle) {g} (s : e.Skin g)
    (tests : e.Tests) (paid : e.Paid g) :
    ∃ F H, e.Tracks g F H := by
  obtain ⟨F, H, hf, hh, trim⟩ := o g s
  refine ⟨F, H, hf, hh, ?_, ?_⟩
  · intro i v x hx
    obtain ⟨_, _, t⟩ := trim v
    exact t.price_density tests paid i hx
  · intro i v x p hx hp
    obtain ⟨_, _, t⟩ := trim v
    exact t.price_ham tests paid i hx hp

/-- A choice of tracked version for each Skin. None of our arguments
will require any other consistency from one Skin to another. -/
theorem Oracle.family (o : e.Oracle) (tests : e.Tests) (paid : ∀ g, e.Skin g → e.Paid g) :
    ∃ (F : Bed → Bed) (H : Bed → K → Plate.FullFn K), ∀ g, e.Skin g → e.Tracks g (F g) (H g) := by
  have one (g) : ∃ f h, e.Skin g → e.Tracks g f h := by
    by_cases s : e.Skin g
    · obtain ⟨f, h, k⟩ := o.tracked s tests (paid g s)
      exact ⟨_, _, fun _ => k⟩
    · exact ⟨0, 0, fun k => False.elim (s k)⟩
  choose f h k using one
  exact ⟨f, h, k⟩

end

namespace Tracks
variable {g F : Bed} {H : Screen}
variable (t : e.Tracks g F H)

include t

omit [D.G.Office] in
theorem density_price (i v x) (hx : x ∈ e.apron i) {r} (le : r ≤ e.premium i) :
    Price r (F v x) ↔ Price r ((e.royal g).E v x) := by
  have cost := (t.density i v x hx).mono le
  rw [← price_cmat_iff]
  constructor
  · intro h
    simpa only [sub_add_cancel] using cost.sub_symm.add (show Price r (Call.tint (F v) x) from h)
  · intro h
    change Price r (Call.tint (F v) x)
    simpa only [sub_add_cancel] using cost.add h

theorem polaroid (h : e.Calibrated) (s : e.Skin g) (p : e.Paid g) :
    e.Polaroid g H := by
  have low : 100 * e.opWidth ≤ Bundle.wage e.z.year := by
    change _ ≤ e.z.x * e.z.page.v 214
    unfold opWidth; split <;> ogive e h
  have bronze : 100 * e.opWidth ≤ e.premium .bronze := by
    unfold opWidth; rw [premium]; split <;> gilt e
  refine ⟨h, s, t.mist, ?_⟩
  rintro v ⟨x,ξ⟩ hz
  obtain ⟨hp, hx⟩ := in_Ω.mp hz
  exact ((t.phase .bronze v x ξ ⟨hx, by simp⟩ hp).mono bronze).sub_trans
    ((p.film.price _ _ hz.1).mono low)

variable [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [ArcTheory] [RawTheory] [Warden.RepairTheory]

theorem wins (h : e.Calibrated) (s : e.Skin g) (p : e.Paid g)
    (swept : ∀ i v x, x ∈ e.sector i → Price (e.net i) (F v x)) :
    e.Wins (e.lamp g H) (e.prize g) := by
  intro i v x hx k
  have le : e.net i ≤ e.premium i := by
    cases i <;> rw [net, premium] <;> gilt e
  have b := h.sector_apron i k
  exact ⟨(t.density_price i v x b le).mp (swept _ _ _ k),
    fun ξ u => (t.polaroid h s p).lamp_price v (x,ξ) u hx (p.film.frame v)
      (fun η hp => (t.phase i v x η b hp).mono le)⟩

end Tracks
end

/-! ## Moving through complex colors

The raw ledger uses KC; we use its real color for evolution.
Here we check that first order flux moves, too.
-/

open Cal EE.Spot
variable [Zoom]

private theorem slice_hol {Y : Type} [Arcs Y] {f : K → K4 → Y} {v x w}
    (h : Hol (Function.uncurry f) (disc w (v,x))) : Hol (f v) (disc w x) := by
  rw [disc_prod] at h
  exact h.comp ((Hol.const v).pair Hol.id) (fun _ hd => ⟨mem_disc_self, hd⟩)

private theorem raw_vol {g : Cloth K} (h : ∀ x, Healthy (g x)) :
    Raw.vol (Call.tint g) = fun x => KC.ofK (vol g x) := by
  ext x : 1
  have n := (h x).det_neg
  change KC.sqrt (-(KC.cmat (g x)).det) = KC.ofK (K.sqrt |(g x).det|)
  rw [abs_of_neg n, ← KC.c_det, ← KC.ofK_neg]
  exact KC.sqrt_ofK (neg_pos.mpr n)

section
variable [Cal.ZoomTheory] [RawTheory] [RawTune]

/-- Flux transfer through close densities. We only need one bare
error estimate for the difference; we apply it by augmenting with a
bare field. -/
private theorem flux_tint {Λ} {g F : Cloth K} {R : MF} {w q p x}
    (patch : Raw.Patch w (Call.tint g) x)
    (bare : Hol (Raw.E Λ (Call.tint g)) (disc w x))
    (hg : niceM g x)
    (fresh : Hol F (disc w x))
    (full : Hol R (disc w x))
    (gap : Raw.PriceOn (disc w x) q (Call.tint F - R))
    (flux : Price p (Raw.div (Call.tint g) R x))
    (le : p ≤ q - 10000 * w) :
    Price p (divDen g F x) := by
  let G := Call.tint g
  let C := Call.tint F
  let B := Raw.E Λ G
  let D := C - R
  have lin := divDen_linear G
  have hi : Hol C (disc w x) := fresh.cmat
  have hd : Hol D (disc w x) := hi.sub full
  have add : Raw.div G (D+B) x = Raw.div G D x + Raw.div G B x :=
    lin.add (niceM_zoom.mpr ⟨_, hd⟩) (niceM_zoom.mpr ⟨_, bare⟩)
  have sub : Raw.div G D x = Raw.div G C x - Raw.div G R x :=
    lin.sub (niceM_zoom.mpr ⟨_, hi⟩) (niceM_zoom.mpr ⟨_, full⟩)
  have vac : Raw.div G B x = 0 := RawTune.div_E patch Λ
  have val : Price p (Raw.div G (D+B) x) := by
    apply (Raw.div_of_error (Λ := Λ) patch (show Hol (D+B) _ from hd.add bare) _).mono le
    change Raw.PriceOn _ _ (D+B-B)
    rw [add_sub_cancel_right]
    exact gap
  rw [add, vac, add_zero, sub] at val
  have end_ : Price p (Raw.div G C x) := by
    change Price p (Raw.div G R x) at flux
    simpa only [sub_add_cancel] using val.add flux
  intro i
  have map : Raw.div G C x i = KC.ofK (divDen g F x i) :=
    (scalarMap_algebraMap K KC).divDen_map hg (niceM_zoom.mpr ⟨_, fresh⟩) i
  rw [← price_ofK_iff, ← map]
  exact end_.apply i

end

variable [Request] [Design] [Forecast] {e : Era} {g F : Bed}

private theorem Skin.nice (s : e.Skin g) (v x) : niceM (g v) x :=
  niceM_zoom.mpr ⟨_, slice_hol (s.gross.width.hol _)⟩

private theorem Skin.bare [Cal.ZoomTheory] (s : e.Skin g) (v) :
    Raw.E e.world.Λ (Call.tint (g v)) = Call.tint (e.bareOp g v) := by
  unfold Raw.E
  rw [raw_vol (s.healthy v)]
  exact funext fun x => (scalarMap_algebraMap K KC).density_map e.lam (vol (g v)) (s.nice v x)

section
variable [Campaign.SmearTheory]

private theorem Bay.slice (h : e.Footing) (i) {M : Bed} (m : (e.window i).Reg M)
    {x} (hx : x ∈ e.sector i) (v) : Hol (M v) (disc e.world.w x) :=
  (slice_hol (Campaign.SmearTheory.hol (h.bay i).good m.wx (h.sector_zone i hx) v)).mono
    (disc_anti h.wd_w)

end

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Office] [D.G.Maker]
variable {H : Screen}

theorem Paid.full (p : e.Paid g) (h : e.Calibrated) (v x) :
    Hol ((e.royal g).E v) (disc e.world.w x) :=
  (slice_hol (p.width.hol _)).mono (disc_anti (by
    change e.y.x * c 164 ≤ _
    ogive e h))

/-- Price-preserving flux recovery from full-portfolio purity. -/
def Recovers (e : Era) : Prop :=
  ∀ {g}, e.Paid g → e.Tests → ∀ i v p, p ≤ e.premium i →
    Raw.PriceOn (e.sector i) p ((e.royal g).E v) →
    Raw.PriceOn (e.sector i) p (Raw.div (Call.tint (g v)) ((e.royal g).E v))

namespace Tracks
variable [Cal.ZoomTheory] [RawTheory]
variable (t : e.Tracks g F H) (s : e.Skin g) (p : e.Paid g) (ts : e.Tests)
include t s p ts

theorem flux [Campaign.SmearTheory] [RawTune]
    (h : e.Footing) (recov : e.Recovers)
    (i) {q} (le : q ≤ e.pay i) (ok : ∀ v x, x ∈ e.sector i → Price q (F v x))
    (v x) (hx : x ∈ e.sector i) :
    Price q (divDen (g v) (F v) x) := by
  have b := h.bay i
  have m := le.trans (e.pay_premium _)
  have br := Campaign.SmearTheory.reg_bare b.good (b.sound s) e.lam
  have fx := recov p ts i v q m fun y hy =>
    (t.density_price i v y (h.sector_apron i hy) m).mp (ok _ _ hy)
  refine flux_tint (Λ := e.world.Λ) (q := e.premium i) ((p.receipt v).patch x)
    ?_ (s.nice v x) (Bay.slice h i (t.froth.reg ts.cal i) hx v) (p.full ts.cal _ _)
    ?_ (fx x hx) ?_
  · rw [s.bare v]
    exact (Bay.slice h i br hx v).cmat
  · intro y hy
    exact t.density i v y (h.sector_apron i (ts.sector_wide i _ hx hy))
  · linarith only [le, ts.cal.pay_margin i, (p.receipt v).ok.pos]

variable [Guarantee]

theorem bare_price [RawTune] (v x) (hx : x ∈ e.J) :
    Price e.basic (F v x - e.bareOp g v x) := by
  have cheap := e.basic_premium .bronze
  have a := p.receipt v
  have d := a.expensive (cheap.trans (ts.cal.spot_budget _)) (ts.expense a.valid)
  rw [s.bare] at d
  rw [← price_cmat_iff, KC.cmat_sub]
  exact ((t.density .bronze v x ⟨hx, by simp⟩).mono cheap).sub_trans (d.1.apply x)

theorem lip {g' F' H'} (t' : e.Tracks g' F' H') (s' : e.Skin g') (p' : e.Paid g')
    (i) {q} (gap : ∀ v x, Price q (g v x - g' v x)) (v x) (hx : x ∈ e.apron i) :
    Price (min (e.pay i) q) ((F v x - e.bareOp g v x) - (F' v x - e.bareOp g' v x)) := by
  have a := p.receipt v
  have k := a.self_vac (q := q) (p'.receipt v) (fun y => by
    change Price q (KC.cmat (g v y) - KC.cmat (g' v y))
    rw [← KC.cmat_sub]
    exact (gap _ _).cmat)
  have le := e.pay_premium i
  have d := k.vac
  rw [s.bare, s'.bare] at d
  have main := (d x (Set.mem_univ x)).mono (min_le_min (le.trans (ts.cal.spot_budget i))
    (le_add_of_nonneg_right a.ok.gain_pos.le))
  have low := (t.density i v x hx).sub (t'.density i v x hx)
  rw [← price_cmat_iff, KC.cmat_sub, KC.cmat_sub, KC.cmat_sub]
  rw [sub_sub_sub_comm] at low ⊢
  simp only [Pi.sub_apply] at main
  rw [sub_sub_sub_comm] at main
  exact (low.mono ((min_le_left ..).trans le)).sub_trans main

end Tracks

variable [Relay.Loom]

/-! ## Closeout criterion -/

/-- Credentials before invoking the oracle. Besides Base and local
footing: horizontal tests, clearance, receipts and overlap price. -/
structure Access (e : Era) : Prop where
  base : e.Base
  footing : e.Footing
  tests : e.Tests
  paid {g : Bed} : e.Skin g → e.Paid g
  lock : e.Lock e.plain e.prize
  gate : e.Gate e.reach

def Glows (e : Era) : Prop :=
  e.pb = false → e.Warm (e.win e.u (3 * e.u)) e.g

def Filled (e : Era) : Prop :=
  ∃ g P, e.Earns g P (e.prize g) e.reach

variable [Cal.ZoomTheory] [RawTheory] [RawTune] [Guarantee] [Campaign.SmearTheory]

variable [VisorTheory]

namespace Access
variable (r : e.Access) (recov : e.Recovers) (wx : e.Glows)
include r recov wx

private theorem engine {fam : Bed → Bed} {pr : Bed → Screen}
    (f : ∀ g, e.Skin g → e.Tracks g (fam g) (pr g)) :
    e.Engine fam where
  primed := e.primed r.base.tender r.footing wx
  curtain := r.tests.cal.curtain
  froth s := (f _ s).froth
  bare s := (f _ s).bare_price s (r.paid s) r.tests
  lip i _ _ _ s s' := (f _ s).lip s (r.paid s) r.tests (f _ s') s' (r.paid s') i
  top i _ _ s lo hi tail v x hx up := by
    have h := r.tests.cal
    exact ((f _ s).density_price i v x hx (e.pay_premium _)).mpr
      (r.lock.top h r.base.tender s i lo (by doors [h.lengths, hi]) tail v x hx up)
  flux i _ _ s := (f _ s).flux s (r.paid s) r.tests r.footing recov i

variable [ArcTheory] [Warden.LowTheory] [ElemTheory] [Warden.RepairTheory]
variable [Foyer.FrameTheory] [Plate.ShellTheory] [Plate.Theory] [AxK.Theory]

theorem filled (o : e.Oracle) : e.Filled := by
  obtain ⟨_, _, f⟩ := o.family r.tests (fun _ => r.paid)
  obtain ⟨g, s, sweep⟩ := (r.engine recov wx f).finish
  have t := f g s
  have p := r.paid s
  have h := r.tests.cal
  exact ⟨g, _, (t.wins h s p sweep).earns h (t.polaroid h s p).lamp s r.base.tender r.gate r.lock⟩

end Access

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
