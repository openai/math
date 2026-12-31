module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Geometry for the ordinary reading

Towards `Digit` contract. Make the slab geometry: chart widths,
frame, and Rosen propagation identities. Identify clock integration
against the lane mask. Show the geometric and frequency claims
through a reading, including changes of mask/time coordinates,
through dark slots as well. The pilot equation is not used here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen DSL PoseChart ZoomCalc.KC
open WZ (Slip Coupon Leaf)
open scoped Matrix

variable [Zoom] {s : Staff} {a : Seat} {u : Slip s} {r : Stave.Gear}

local notation "p" => u.snap
local notation "d" => a.chart u.snap
local notation "k" => u.k
local notation "C" => a.stage u
local notation "Scope" => PoseChart.domain d k

/-- The fees for a reading reduce to the key. -/
scoped macro "digitfee" : tactic => `(tactic|
  (try dsimp only [Tariff.R, Seat.stage, Seat.scene, Seat.tariff]) <;> penfee [])

/-- Any reading on this seat has the following resources. -/
structure Page (a : Seat) (u : Slip s) (r : Stave.Gear) : Prop where
  fits : a.Fits u
  built : u.snap.Built u.k r
  porch : (a.chart u.snap).Porch u.k r u.snap a.e (u.k.w 400000)
  atTime (t) : Armor.Chamber u.k r u.snap a.e (a.perch t)

theorem start [Armor.PorchTheory] (h : a.Fits u) (h' : (p).Ready k) :
    ∃ r, Page a u r := by
  obtain ⟨r,b⟩ := h'.built
  exact ⟨r,h,b,h.porch b,fun _ => Armor.PorchTheory.chamber b h.face⟩

theorem tariff : (C).toTariff.Good := by constructor <;> digitfee

theorem put_slide (y t) : put y t = slide y t := by
  rw [put_eq, slide, PoseChart.axis]
  congr 1
  ext i
  by_cases e : i = 3
  · simp [e]
  simp [e]

variable {y : K4}

/-- Patches stay in the panel. -/
theorem panel {b : ℝ} (hy : y ∈ Scope) {z} (hz : z ∈ patch (C).R b y) :
    trans z ∈ Armor.span k ∧ z 3 ∈ disc b (y 3) := by
  refine ⟨?_, hz 3⟩
  have w : High (-(k).w 113000) (trans z - trans y) :=
    high_pi_iff.mpr (fun i => disc_anti (by
      rw [rate, ite_eq_right (show i.castSucc ≠ 3 from i.castSucc_ne_last)]; digitfee) (hz i.castSucc))
  simpa only [sub_add_cancel] using! w.add hy.1

theorem patch_bay (hy : y ∈ Scope) :
    patch (C).R (C).g y ⊆ bay k (y 3) :=
  fun _ hz => ⟨span_sub (panel hy hz).1, disc_anti (by digitfee) (panel hy hz).2⟩

namespace Page
variable (h : Page a u r)
include h

theorem cell (hy : y ∈ Scope) : y ∈ (d).cell ((k).w 400000) :=
  h.porch.yard_sub ((d).domain_sub hy)

theorem stable : Stable Scope (C).R (C).g :=
  fun _ hy _ hz => ⟨(panel hy hz).1, h.porch.wide hy.2 (patch_bay hy hz).2⟩

omit h in
theorem clearQ {A R : Type} [Arcs A] [Prices A] [Reps A R] {f : K4 → A}
    (w : (d).Clear k f) :
    Quality Scope (C).R (C).g (-(k).w 50) f :=
  ⟨fun _ hy => (w.hol hy.2).mono (patch_bay hy),
   w.lifts.mono (d).domain_sub, fun _ hy => w.price ((d).domain_sub hy)⟩

theorem slab : (C).toSlab.Good (C).toTariff where
  stable := h.stable
  hinge := (clearQ h.porch.switch).mono (by digitfee)
  maps {y} hy := by
    intro t ht
    rw [put_slide]
    have g := h.porch.rail hy a.pin
    exact g.maps (ht.elim (fun hl => g.left hl) (fun hr => g.right hr))
  left _ _ _ _ := by
    change (d).endpt _ _ _ = (d).endpt _ _ _
    rw [put_slide, endpt, trans_slide]
    rfl
  right _ _ _ _ := by
    change (d).endpt _ _ _ = (d).endpt _ _ _
    rw [put_slide, endpt, trans_slide]
    rfl
  left_price _ hy := (h.porch.rail hy a.pin).price_left.mono (by digitfee)
  right_price _ hy := (h.porch.rail hy a.pin).price_right.mono (by digitfee)

omit h in
private theorem gold {A R : Type} [Arcs A] [Prices A] [Reps A R] {f : K4 → A}
    (w : (d).Clear k f) : (C).Gold f :=
  (clearQ w).mono (by digitfee)

private theorem mc {ι κ : Type} {f : K4 → Matrix ι κ K}
    (w : (d).Light r ((k).w 400000) f) : (d).Clear k (fun y => cmat (f y)) :=
  let g := h.porch.clear w
  { lifts := .matrix (fun i j => (g.lifts.entry i j).ofK)
    hol := fun hy => (g.hol hy).cmat
    price := fun hy => (g.price hy).cmat }

private theorem sc {f : K4 → K}
    (w : (d).Light r ((k).w 400000) f) : (d).Clear k (fun y => ofK (f y)) :=
  let g := h.porch.clear w
  { lifts := g.lifts.ofK
    hol := fun hy => (g.hol hy).linear (Algebra.linearMap K KC)
    price := fun hy => (g.price hy).ofK }

private theorem qc {f : K4 → K}
    (w : (d).Light r ((k).w 400000) f) : (d).Clear k (fun y => ofK (f y ^ 2)) :=
  let g := h.porch.clear w
  { lifts := (g.lifts.pow 2).ofK
    hol := fun hy => ((g.hol hy).pow 2).linear (Algebra.linearMap K KC)
    price := fun hy => ((w.price (h.porch.yard_sub hy)).pow 2).ofK.mono
      (by penfee [h.porch.fee_le]) }

omit h in
theorem vol_eq : (C).μ y = (C).ν y := by
  dsimp only [Scene.ν, Seat.stage, Seat.scene]
  simp

theorem posed (hy : y ∈ Scope) :
    (d).f.Posed r (p).nom ((d).Z y) ((d).a y) :=
  h.porch.posed ((d).domain_sub hy)

section
variable [ArcTheory]

omit h [ArcTheory] in
private theorem dm_of {f : K4 → Matrix (Fin 2) (Fin 2) KC} {v}
    (hf : HasDifZ f y (Pi.single 3 1) v) : EE.Spot.dm f y 3 = v := by
  ext i j : 1
  rw [EE.Spot.dm_apply, Cal.D_zoom]
  exact ((hf.rowM i).apply j).difZ

open Filter EE SW.Rosen

-- Fourth-root propagation; as for a Rosen profile, but on chart.

omit h [ArcTheory] in
private theorem damp {Γ : K4 → Mat2 KC} {G} {amp : K4 → KC} {dΓ da}
    (ig : Γ y * G = 1) (sy : ∀ᶠ z in nhdsZ y, (Γ z).IsSymm)
    (hn : ∀ᶠ z in nhdsZ y, amp z ^ 4 * (Γ z).det = 1)
    (hg : HasDifZ Γ y (Pi.single 3 1) dΓ) (ha : HasDifZ amp y (Pi.single 3 1) da) :
    da = -slope G dΓ * amp y := by
  have hs := hg.isSymmM sy
  have e := (((ha.pow 4).mul (hg.detM' ig)).congr (g := fun _ => 1) hn).difZ.symm
  have tr : (G * dΓ).trace = pair G dΓ :=
    Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (G i j * ·) (hs.apply i j)
  rw [difZ_const, tr] at e
  rw [SW.Rosen.slope, show (half : KC) = 2⁻¹ by simp [half]]
  linear_combination amp y / 4 * e -
    (da + pair G dΓ * amp y / 4) * (of_eventually_nhdsZ hn)

theorem ready (hy : y ∈ Scope) : (C).Ready y := by
  have w := h.porch.vista ((d).domain_sub hy)
  have hp := (h.posed hy).profile_good
  have dΓ : HasDifZ (C).Γ y (Pi.single 3 1)
      (cmat (difZ ((d).screen (p).nom) y (PoseChart.axis 1))) :=
    (((clearQ (h.porch.clear h.porch.valid.screen)).width.atZ hy).hasDifZ _).cmat
  refine {
    bg_symm := ?_
    det := ?_
    vol := ?_
    bg := ?_
    μ := by rw [vol_eq, sub_self]; exact Price.zero
    amp_ne := hp.amp_ne
    symm := hp.symm
    inv := hp.inv
    pol := hp.ortho
    dpol := ?_
    damp := ?_
    taper := (h.porch.taper _).ofK.mono (by digitfee)
  }
  · dsimp only [Seat.stage, Seat.scene]
    rw [Matrix.IsSymm, ← cmat_transpose, w.symm]
  · dsimp only [Seat.stage, Seat.scene]
    rw [← c_det]
    exact (map_ne_zero (algebraMap K KC)).mpr
      (h.porch.valid.pulled_low (h.cell hy)).ne_zero
  · dsimp only [Seat.stage, Seat.scene]
    rw [← c_det, ← ofK_neg, ← w.density_sq, ← ofK_pow, ← w.density, _root_.sq_abs]
  · dsimp only [Scene.m, Seat.stage, Seat.scene]
    rw [← c_metric, ← cmat_sub]
    exact (h.porch.near ((d).domain_sub hy)).cmat.mono (by digitfee)
  · have dpol : HasDifZ (C).pol y (Pi.single 3 1)
        (cmat (difZ (d).pol y (PoseChart.axis 1))) :=
      (((clearQ (h.porch.clear h.porch.valid.pol)).width.atZ hy).hasDifZ _).cmat
    rw [dm_of dpol, dm_of dΓ, w.dif_pol, c_evolve]; rfl
  · rw [Cal.D_zoom, dm_of dΓ]
    have hz : ∀ᶠ z in nhdsZ y, z ∈ Scope := h.stable.near hy
    exact damp hp.inv (hz.mono fun _ e => (h.posed e).profile_good.symm)
      (hz.mono fun _ e => (h.posed e).profile_norm)
      dΓ (((gold (h.sc h.porch.valid.quarter_inv)).width.atZ hy).hasDifZ _)

theorem scene : (C).Good where
  tariff := tariff
  slab := h.slab
  n := h.built.fine.dials.n.ofK
  Λ := ((h.porch.boost.ofK.price.pow 2).mul h.fits.Λ).mono (by digitfee)
  bg := gold (h.mc h.porch.valid.pulled)
  bg_inv := (gold (h.mc h.porch.valid.pulled_inv)).congr h.stable fun _ _ => cmat_inv _
  μ := gold (h.qc h.porch.valid.quarter)
  μ_inv := (gold (h.qc h.porch.valid.quarter_inv)).congr h.stable fun _ _ => by
    dsimp only
    rw [inv_pow, ofK_inv]; rfl
  Γ := gold (h.mc h.porch.valid.screen)
  G := gold (h.mc h.porch.valid.screen_inv)
  pol := gold (h.mc h.porch.valid.pol)
  amp := gold (h.sc h.porch.valid.quarter_inv)
  amp_inv := (gold (h.sc h.porch.valid.quarter)).congr h.stable fun _ _ => by
    dsimp only [Seat.stage, Seat.scene]
    rw [ofK_inv, inv_inv]
  ready _ hy := h.ready hy

private theorem fixed {A R : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A R] {f : K4 → A}
    (w : (d).Clear k f) (hy : y ∈ Scope) {j} (hj : j ≠ 3) :
    Price (2 * (C).N) (Cal.D j f y) :=
  (h.porch.clear_trans w ((d).domain_sub hy) hj).mono (by digitfee)

theorem still (hy : y ∈ Scope) {j} (hj : j ≠ 3) : (C).Still y j where
  bg := h.fixed (h.mc h.porch.valid.pulled) hy hj
  μ := h.fixed (h.qc h.porch.valid.quarter) hy hj
  Γ := h.fixed (h.mc h.porch.valid.screen) hy hj
  G := h.fixed (h.mc h.porch.valid.screen_inv) hy hj
  pol := h.fixed (h.mc h.porch.valid.pol) hy hj
  amp := h.fixed (h.sc h.porch.valid.quarter_inv) hy hj

end

theorem frame (hy : y ∈ Scope) : ((d).boostFrame y).Fit ((k).w 400000) :=
  h.porch.valid.fit h.porch.boost (by digitfee)
    (h.porch.fee_le.trans (by digitfee)) (h.cell hy)

theorem metric (y) :
    (C).bg y = ((d).boostFrame y).metric (u.venue ((d).hit y)) := by
  rw [h.fits.venue]
  exact ((d).boostFrame_metric _ _).symm

theorem rawvol (x) : Raw.vol u.venue x = ofK (Stave.volume ((p).nom x)) := by
  rw [Raw.vol, h.fits.venue]
  change KC.sqrt (-(cmat _).det) = _
  rw [← c_det, ← ofK_neg]
  exact sqrt_ofK (neg_pos.mpr (h.built.legal.nominal.det_neg _))

theorem volume (hy : y ∈ Scope) :
    (C).μ y = ((d).boostFrame y).volume (Raw.vol u.venue ((d).hit y)) := by
  rw [h.rawvol]
  exact ((h.posed hy).boost_volume h.built.legal.nominal h.porch.boost.ne_zero).symm

end Page

/-! ## Clock mask and slots -/

section
open Set

section
variable {n : ℕ}

theorem bell_mono (i : Fin n) : StrictMono (bell i) :=
  fun _ _ e => add_lt_add_right (mul_lt_mul_of_pos_left e (by unfold Badge.step; positivity)) _

theorem bell_bounds (i : Fin n) : 0 < bell i (-3) ∧ bell i 3 < 1 := by
  have hi : (0 : K) ≤ i.val := by positivity
  have he : (i.val : K) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold bell Badge.center Badge.step
  constructor <;> field_simp <;> linarith

theorem bell_window (i : Fin n) {v} (hv : v ∈ bank) :
    bell i v ∈ Icc (bell i (-3)) (bell i 3) :=
  ⟨(bell_mono i).monotone hv.1, (bell_mono i).monotone hv.2⟩

theorem bell_unit (i : Fin n) {v} (hv : v ∈ bank) : bell i v ∈ Ioo (0 : K) 1 :=
  ⟨(bell_bounds i).1.trans_le (bell_window i hv).1,
    (bell_window i hv).2.trans_lt (bell_bounds i).2⟩

theorem bell_gap {i j : Fin n} (e : i < j) : bell i 3 < bell j (-3) := by
  have he : (i.val : K) + 1 ≤ j.val := by exact_mod_cast (show i.val < j.val from e)
  unfold bell Badge.center Badge.step
  field_simp
  linarith

end

section
variable {n : ℕ} [IntegrationTheory]
    {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] {f : K → B}

/-- Integration against a masked family. -/
private theorem slot_sum (hf : Lifts f) (P : Finset (Fin n)) {b : K}
    (hb : 0 ≤ b) (hP : ∀ i ∈ P, bell i 3 ≤ b)
    (hs : ∀ t ∈ Icc 0 b, f t ≠ 0 → ∃ i ∈ P, t ∈ Ioo (bell i (-3)) (bell i 3)) :
    integralZ (boxZ 0 b) f = ∑ i ∈ P, integralZ (boxZ (bell i (-3)) (bell i 3)) f := by
  have nil {x y} (e : x ≤ y) (z : ∀ t ∈ Icc x y, f t = 0) : integralZ (boxZ x y) f = 0 :=
    (integralZ_congr (by rw [boxZ_set_k, uIcc_of_le e]; exact fun _ h => z _ h)).trans
      (integralZ_zero _)
  induction P using Finset.induction_on_max generalizing b with
  | empty =>
    rw [Finset.sum_empty]
    exact nil hb (fun t ht => by simpa using hs t ht)
  | insert i P hi ih =>
    have hi₀ := (bell_bounds i).1.le
    have hi₁ := hP i (Finset.mem_insert_self ..)
    have gap := ((bell_mono i) (by norm_num : (-3 : K) < 3)).le
    have ih' := ih hi₀ (fun j hj => (bell_gap (hi j hj)).le)
      (fun t ht ne => by
        obtain ⟨j, hj, jt⟩ := hs t ⟨ht.1, ht.2.trans (gap.trans hi₁)⟩ ne
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (jt.1.not_ge ht.2).elim
        exact ⟨j,hj,jt⟩)
    rw [Finset.sum_insert (fun e => lt_irrefl _ (hi _ e)),
      ← boxZ_add_k (b := bell i 3) (hf.mono (subset_univ _)), nil hi₁, add_zero,
      ← boxZ_add_k (b := bell i (-3)) (hf.mono (subset_univ _)), ih', add_comm]
    intro t ht
    by_contra ne
    obtain ⟨j, hj, jt⟩ := hs t ⟨(hi₀.trans gap).trans ht.1, ht.2⟩ ne
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact jt.2.not_ge ht.1
    exact jt.2.not_ge ((bell_gap (hi j hj)).le.trans (gap.trans ht.1))

private theorem slot_scale (hf : Lifts f) (i : Fin n) :
    integralZ (boxZ (bell i (-3)) (bell i 3)) f =
      Badge.step n • wash (fun v => f (bell i v)) := by
  have g : Lifts (fun t => f (t + Badge.center i)) :=
    hf.comp (LiftsOn.id.add (.const _)) (mapsTo_univ ..)
  simp_rw [bell, add_comm (Badge.center i), ← smul_eq_mul]
  rw [← boxZ_translate (hf.mono (subset_univ _)),
      ← boxZ_scale (a := -3) (b := 3) (c := Badge.step n) (g.mono (subset_univ _))]
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = _; simp, pow_one]
  rfl

end

private theorem reindex : Cart.Reindex (fun z : Clock (Fin 1) => z 0) := by
  refine ⟨?_, ?_⟩
  · change Unit ≃ Σ _ : Fin 1, Unit
    exact { toFun := fun i => ⟨0,i⟩
            invFun := fun w => w.2
            left_inv := fun _ => rfl
            right_inv := by rintro ⟨i,j⟩; fin_cases i; rfl }
  exact fun _ _ => rfl

namespace Page

theorem clock (h : Page a u r) (y t) : IntK (u.ct - (p).clkT a.e ((d).spot y t)) :=
  (Armor.clkT_spot (q := a.perch 0) y t).symm ▸ h.fits.clock

theorem chamber (h : Page a u r) (i : s.Lane) (v) :
    Armor.Chamber k r p a.e (a.anchor i v) :=
  h.atTime _

theorem fit (h : Page a u r) (y t) :
    (p).fit a.e ((d).hit y) u.ct ((p).clkM a.e (a.perch t)) ((d).walk p y t) :=
  ⟨rfl, h.clock _ _, sub_eq_zero.mpr (Armor.clkM_walk y).symm ▸ IntK.zero⟩

variable [SpotTheory] (h : Page a u r)
include h

theorem same {cm e i} (hy : y ∈ Scope)
    (hf : (p).hardFoot e i ((d).hit y) u.ct cm) : e = a.e := by
  obtain ⟨q, f, g⟩ := hf
  have w := h.built.spotAPI
  have j := w.face g.1
  have j' := w.face (h.porch.faces ((d).domain_sub hy) 0)
  exact w.separate (fun _ => h.built.mast) j.lit j.positive f.1 f.2.1
    j'.lit j'.positive rfl (h.clock y 0)

theorem hard (hy : y ∈ Scope) (e i t) :
    (p).hardFoot e i ((d).hit y) u.ct ((p).clkM a.e (a.perch t)) ↔
      e = a.e ∧ (p).live a.e i (a.perch t) := by
  have w := h.built.spotAPI
  have hw : (p).face a.e ((d).walk p y t) := h.porch.faces ((d).domain_sub hy) _
  have he := (w.live_iff (w.face hw).lit (h.fit y t) i).symm.trans
    ((h.atTime t).walk_live hy i)
  exact ⟨fun hf => by obtain rfl := h.same hy hf; exact ⟨rfl,he.mp hf⟩,
    fun ⟨e',g⟩ => by rw [e']; exact he.mpr g⟩

theorem slot {t i} (ht : t ∈ Icc 0 1) (hi : (p).live a.e i (a.perch t)) :
    t ∈ Ioo (bell i (-3)) (bell i 3) := by
  have w := h.built.spotAPI.badge a.e i (a.perch t)
  have z := w.on ((w.taper_one hi.2).symm ▸ one_ne_zero)
  let v := ((p).badge a.e i (a.perch t)).v
  have hv : |v| < 3 := z.v.trans_lt (by norm_num)
  have b := bell_unit i (abs_le.mp hv.le)
  have hi' : IntK (t - bell i v) := by
    unfold bell
    rw [mul_comm, ← z.v_eq, ← sub_sub]
    change IntK (_ - ((t - Badge.center i) - _))
    rw [sub_sub_cancel]
    exact .floor _
  have e : t = bell i v := by
    rcases lt_trichotomy t (bell i v) with e|e|e
    · linarith only [b.2, ht.1, hi'.add_one_le IntK.zero (sub_neg.mpr e)]
    · exact e
    · linarith only [b.1, ht.2, IntK.zero.add_one_le hi' (sub_pos.mpr e)]
  rw [e]
  exact ⟨bell_mono i (abs_lt.mp hv).1, bell_mono i (abs_lt.mp hv).2⟩

theorem lane {i v} (hv : v ∈ bank) {j} (hj : (p).live a.e j (a.anchor i v)) : j = i := by
  have ht := bell_unit i hv
  have hw := h.slot ⟨ht.1.le,ht.2.le⟩ hj
  have b := bell_window i hv
  rcases lt_trichotomy j i with e | e | e
  · exact False.elim ((hw.2.trans (bell_gap e)).not_ge b.1)
  · exact e
  · exact False.elim (((bell_gap e).trans hw.1).not_ge b.2)

theorem range [ArcTheory] [IntegrationTheory] : a.Range u where
  scene := h.scene
  metric _ := h.metric _
  volume := h.volume
  frame := h.frame
  same := h.same
  mask := by
    intro B R _ _ _ _ _ _ _ _ _ f y hy hp hf P hs
    let m := -((d).f.mask (p).mill.toDials.ratio a.z a.l)
    have g : Lifts (fun t => f (t+m)) := hf.comp (LiftsOn.id.add (.const _)) (mapsTo_univ ..)
    have e (t) : (p).clkM a.e (a.perch t) = t + m := sub_eq_add_neg _ _
    rw [unitZ_reindex reindex (hf.mono (subset_univ _)), ← unitZ_translate m hp hf]
    refine (slot_sum g P zero_le_one (fun i _ => (bell_bounds i).2.le) ?_).trans ?_
    · intro t ht ne
      obtain ⟨i,hi,b,w⟩ := hs _ ne
      rw [← e, h.hard hy] at w
      exact ⟨i,hi,h.slot ht w.2⟩
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [slot_scale g]
      simp_rw [← e]
      rfl

end Page

end

/-! ## Voices through a reading -/

section
open Finset
omit [Zoom]
variable {solo : Bool} {I : Finset (Leaf solo)}

theorem wz (h : Proper I) : WZ.Proper I :=
  ⟨card_pos.mp h.1, by rintro rfl; simpa using h.2⟩

theorem cardinal (solo) :
    Fintype.card (Leaf solo) = 24 ∨ Fintype.card (Leaf solo) = 2 := by
  rw [Leaf.card]; cases solo <;> decide

theorem txn (h : Fintype.card (Leaf solo) = 24) : solo = false := by
  rw [Leaf.card] at h
  cases solo
  · rfl
  · contradiction

theorem txn_virtual (h : Virtual I) : solo = false :=
  txn ((cardinal solo).resolve_right (by unfold Virtual at h; omega))

theorem solo_all (h : solo = true) (n : Bool) :
    Leaf.voice n (univ : Finset (Leaf solo)) = 0 := by subst solo; exact Leaf.voice_solo_full n

theorem tx_all (h : solo = false) (n : Bool) :
    Leaf.voice n (univ : Finset (Leaf solo)) = if n then -1 else 1 := by
  subst solo; funext i
  rw [Leaf.voice_transaction, ite_eq_left (mem_univ _)]
  cases n <;> rfl

/-- For these subsets the phase is either canonical or canonical plus
the whole packet. -/
theorem canon_cases (n : Bool) (I : Finset (Leaf solo)) :
    let V := Leaf.voice n I
    V = V.label.canon ∨ V = V.label.canon + Leaf.voice n (univ : Finset (Leaf solo)) := by
  dsimp only
  cases solo
  · rw [Label.canon, Label.miss_label]
    generalize (if (Leaf.voice n I).label 0 = (Leaf.voice n I).label 12 then 0 else Fin.last 23) = j
    by_cases q : j ∈ I
    · right; funext i
      rw [Pi.add_apply, Leaf.voice_transaction n I j, ite_eq_left q, Leaf.voice_transaction n univ,
          ite_eq_left (mem_univ _), sub_add_cancel]
    · left; funext i
      rw [Leaf.voice_transaction n I j, ite_eq_right q, sub_zero]
  · left
    have e : I = ∅ ∨ I = univ ∨ ∃ i, I = {i} := by revert I; decide
    rcases e with rfl|rfl|⟨i,rfl⟩
    · rw [Leaf.voice_empty, Voice.label_zero, Label.canon_zero]
    · rw [Leaf.voice_solo_full, Voice.label_zero, Label.canon_zero]
    · rw [Leaf.voice_singleton]
      exact (Label.canon_single ..).symm

/-- Interior labels are virtual. -/
theorem virtual (h : Virtual I) (n : Bool) : ¬(Leaf.voice n I).label.Vertex := by
  obtain rfl := txn_virtual h
  have hc (J : Finset (Leaf false)) (hJ : 2 ≤ J.card) (i : Fin 24) :
      ∃ j ∈ J, j ≠ i := by
    by_contra! e
    have hx : J ⊆ {i} := fun _ hx => mem_singleton.mpr (e _ hx)
    simpa using hJ.trans (card_le_card hx)
  rintro ⟨i,c,_,e⟩
  obtain ⟨j,hj,ji⟩ := hc I h.1 i
  obtain ⟨l,hl,li⟩ := hc Iᶜ (by rw [card_compl]; unfold Virtual at h; omega) i
  have g := congrFun (congrArg (Label.miss l) e) j
  rw [Label.single, Label.miss_label, Label.miss_label] at g
  dsimp only at g
  rw [Voice.single_ne ji, Voice.single_ne li,
    Leaf.voice_transaction, Leaf.voice_transaction, ite_eq_left hj, ite_eq_right (mem_compl.mp hl)] at g
  cases n <;> revert g <;> decide

end

/-- Reading a lane. -/
structure Run [Chief] (r : Stave.Gear) (t : Ticket s) (a : Seat) {u : Slip s} (c : Coupon u) :
    Prop extends Page a u r where
  good : c.Good
  ticket : t.Issued a u

/-- Reading a line of the lane. -/
structure Pass [Chief] (r : Stave.Gear) (t : Ticket s) (a : Seat) {u : Slip s}
    (c : Coupon u) (v : K) : Prop extends Run r t a c where
  bank : v ∈ bank

variable [Chief]
variable {t : Ticket s} {c : Coupon u} {v : K} {I : Finset u.Leaves}

open Finset Pen.Armor

local notation "Q" => a.anchor t.i v
local notation "X" => a.actual u.snap t.i v
local notation "L" => t.line a c v
local notation "cm" => a.cm u.snap t.i v
local notation "live" => u.snap.live a.e t.i Q
local notation "ph" => u.snap.part a.e t.i Q
local notation "V" => Leaf.voice u.neg
local notation "B" => t.band a u
local notation "P" => t.paint u

theorem Run.pass (h : Run r t a c) (hv : v ∈ bank) : Pass r t a c v := ⟨h,hv⟩

namespace Pass

-- Intentionally keeping reading parameters, to disambiguate
-- the seat, charging ticket, coupon and anchor in equations.

set_option linter.unusedSectionVars false

variable (h : Pass r t a c v)
include h

theorem box : Chamber k r p a.e Q := h.chamber _ _

theorem solo : s.solo t.i = u.solo := u.solo_lane h.ticket.batch

theorem fitsSpot (y) : (p).fit a.e ((d).hit y) u.ct cm (X y) :=
  h.fit _ _

theorem walk (hy : y ∈ Scope) : (p).live a.e t.i (X y) ↔ live :=
  h.box.walk_live hy t.i

theorem present [SpotTheory] (hy : y ∈ Scope) :
    u.present cm ((d).hit y) ↔ live := by
  constructor
  · rintro ⟨i,e,_,hi⟩
    have he := ((h.hard hy _ _ _).mp hi).2
    exact (h.lane h.bank he) ▸ he
  · exact fun hx => ⟨t.i,a.e,h.ticket.batch,(h.hard hy _ _ _).mpr ⟨rfl,hx⟩⟩

theorem clkM (y) : (p).clkM a.e (X y) = cm :=
  Armor.clkM_walk (q := Q) _

theorem phase (I y) : (L).phase I y = ph (V I) y := by
  simp only [Line.phase, Ticket.line, Leaf.voice, Snap.part_sum, prod_singleton]

theorem copy (hl : live) (hy : y ∈ Scope) (I) :
    (L).phase I y = (p).copy a.e t.i (V I) (X y) := by
  rw [h.phase]; exact h.box.walk_exact hl hy _

theorem copy_axis (z I) :
    (L).phase I (Solo.axis z) =
      (p).copy a.e t.i (V I) (plot t.i a.z (a.l,z) v) := by
  rw [h.phase]; exact h.box.part_axis ..

theorem pay_solo (hs : u.solo = true) (y) : (L).payment y = 1 := by
  rw [Line.payment, h.phase, solo_all hs, Snap.part_zero]

theorem pay_tx (hs : u.solo = false) (y) :
    (L).payment y =
      KC.phase ((sign u.neg : K) * contract ((d).w y) ((p).mix a.e t.i Q)) := by
  have e : ph 1 y = KC.phase (contract ((d).w y) ((p).mix a.e t.i Q)) :=
    h.box.payment (h.solo.trans hs) y
  rw [Line.payment, h.phase, tx_all hs]
  cases u.neg
  · rw [ite_eq_right (by decide), e]
    simp [sign]
  · rw [ite_eq_left rfl, Snap.part_neg, e]
    simp [sign, KC.phase_neg]

theorem bill_tx (hs : u.solo = false) (z) :
    (L).payment (Solo.axis z) = bill p a.e t.i (plot t.i a.z (a.l,z) v) u.neg := by
  rw [h.pay_tx hs, PoseChart.w, axis_eq, Z_axis, a_axis]
  rfl

theorem phase_exact (I y) : ExactPrice 0 ((L).phase I y) := by
  rw [h.phase]
  exact (p).price_part ..

theorem payment [ArcTheory] {z} (hz : z ∈ (d).times) :
    Hol (L).payment (row k ((k).w 1500) z) := by
  rcases (Bool.eq_false_or_eq_true u.solo).symm with hs|hs
  · have e := h.box.payment_hol (h.solo.trans hs) z hz
    rw [show (L).payment = ph (if u.neg then -1 else 1) from
      funext fun _ => by rw [Line.payment, h.phase, tx_all hs]]
    split
    · exact (e.inv (fun _ _ => (p).price_part ..)).congr (fun _ _ => (Snap.part_neg ..).symm)
    · exact e
  rw [funext (h.pay_solo hs)]
  exact .const _

theorem payment_width [ArcTheory] : Width Scope (C).R (C).p (L).payment :=
  fun _ hy => (h.payment hy.2).mono (fun _ hz =>
    ⟨span_sub (panel hy hz).1, disc_anti (by digitfee) (panel hy hz).2⟩)

/-- Canonical oscillation. -/
theorem canonical (hl : live) (hy : y ∈ Scope) (I) :
    ph (u.label I).canon y = (p).rep a.e t.i (u.label I) (X y) :=
  h.box.walk_exact hl hy _

/-- Slow quotient. -/
theorem slow_cases (I) :
    (L).phase I = ph (u.label I).canon ∨
      (∀ y, (L).phase I y = ph (u.label I).canon y * (L).payment y) := by
  rcases canon_cases u.neg I with e|e
  · left; exact funext fun _ => by rw [h.phase,e]; rfl
  · right; intro y
    rw [h.phase,e, Snap.part_add, Line.payment, h.phase]; rfl

theorem slow [ArcTheory] {z} (hz : z ∈ (d).times) (I) :
    Hol (fun y => (L).phase I y / ph (u.label I).canon y) (row k ((k).w 1500) z) := by
  have ne (y) : ph (u.label I).canon y ≠ 0 := ((p).price_part ..).ne_zero
  rcases h.slow_cases I with e|e
  · refine (Hol.const 1).congr fun y _ => (div_eq_one_iff_eq (ne y)).mpr (congrFun e y) |>.symm
  exact (h.payment hz).congr fun y _ => (eq_div_iff (ne y)).mpr ((mul_comm ..).trans (e y).symm)

end Pass

omit [Chief] in
theorem disc_patch : disc ((k).w 105000) y ⊆ patch (C).R (C).w y :=
  fun _ hz i => disc_anti (by unfold rate; split <;> digitfee) (High.apply hz i)

namespace Pass

-- Intentionally keeping reading parameters, to disambiguate
-- the seat, charging ticket, coupon and anchor in equations.

set_option linter.unusedSectionVars false

variable (h : Pass r t a c v)
include h

theorem disc_scope (hy : y ∈ Scope) :
    ZoomCalc.disc ((k).w 105000) y ⊆ Scope :=
  Set.Subset.trans disc_patch ((h.stable.mono le_rfl (by digitfee)) hy)

theorem ratio [ArcTheory] (hl : live) (hy : y ∈ Scope) (I) :
    Hol (fun z => (L).phase I z / (p).rep a.e t.i (u.label I) (X z))
      (disc ((k).w 105000) y) := by
  refine ((h.slow hy.2 I).mono ?_).congr ?_
  · exact fun _ hz => ⟨span_sub (h.disc_scope hy hz).1, disc_anti (by digitfee) (High.apply hz 3)⟩
  · intro z hz
    dsimp only
    rw [h.canonical hl (h.disc_scope hy hz)]

theorem retouch (y z) : (p).retouch a.e (X y) (X z).a (X z).t = X z := by
  refine Prod.ext ?_ rfl
  let g := ((p).wing a.e).theta
  change a.z + (g (X y).l - g a.l) + (g (X z).l - g (X y).l) =
    a.z + (g (X z).l - g a.l)
  abel

theorem timeHol : Hol (fun z => (X z).t) Scope :=
  (Hol.const _).add (h.box.jump_hol.comp
    (hol_pi_iff.mpr fun i => Hol.id.apply i.castSucc)
    (fun _ hz => span_sub hz.1))

theorem coords : Hol (fun z => ((X z).a, (X z).t)) Scope :=
  ((h.porch.valid.L_hol.comp (hol_pi_iff.mpr fun i => Hol.id.apply i.castSucc)
    (fun _ hz => h.porch.reach_sub (span_sub hz.1))).pair (Hol.id.apply 3)).pair h.timeHol

theorem closeT (hy : y ∈ Scope) :
    (X y).t ∈ disc ((k).w 101000) (Q).t := by
  change High _ ((Q).t + (d).jump _ _ - (Q).t)
  rw [add_sub_cancel_left]
  exact (h.box.jump_price hy.1).high (by digitfee)

private theorem closeL (hy : y ∈ Scope) :
    (X y).l ∈ disc ((k).w 101000) a.l :=
  (h.porch.L_near (span_sub hy.1)).high (by digitfee)

theorem close (hy : y ∈ Scope) {z} (hz : z ∈ disc ((k).w 105000) y) :
    ((X z).a, (X z).t) ∈ disc ((k).w 101000) ((X y).a, (X y).t) := by
  have gz := h.disc_scope hy hz
  change (( (X z).l, z 3), _) ∈ disc _ (((X y).l,y 3),_)
  rw [disc_prod,disc_prod,disc_eq (h.closeL hy),disc_eq (h.closeT hy)]
  exact ⟨⟨h.closeL gz, disc_anti (by digitfee) (High.apply hz 3)⟩, h.closeT gz⟩

end Pass

/-! ## Frequencies and gauges -/

/-- Aim the Armor window at this subset. -/
def aim (t : Ticket s) (a : Seat) (u : Slip s) (v : K) (I : Finset u.Leaves) : Aim s :=
  ⟨a.e, .hard t.i (u.label I), a.anchor t.i v, a.pin⟩

abbrev winOf (t : Ticket s) (a : Seat) (u : Slip s) (v : K) (I : Finset u.Leaves) :=
  (aim t a u v I).window u.k u.snap

local notation "W" => u.snap.weights a.e t.i Q
local notation "sg" => Leaf.sign u.neg
local notation "G" => (fun y => (PoseChart.screen d u.snap.nom y)⁻¹)
local notation "M" => Moment.count (Paint.t P) (Paint.wt P)
local notation "Ma" => Moment.count (Paint.t P) W
local notation "A" => aim t a u v
local notation "win" => winOf t a u v

omit [Chief] in
theorem sign_exact (j : Bool) : ExactPrice 0 (sign j : K) := by
  cases j
  · simpa [sign] using (ExactPrice.one : ExactPrice 0 (1 : K))
  · simpa [sign] using (ExactPrice.one : ExactPrice 0 (1 : K)).neg

namespace Pass

-- Intentionally keeping reading parameters, to disambiguate
-- the seat, charging ticket, coupon and anchor in equations.

set_option linter.unusedSectionVars false

variable (h : Pass r t a c v)
include h

theorem fine : (P).Fine k (s.solo t.i) :=
  h.built.fine.paint _

theorem tx (hs : u.solo = false) : (P).Transaction k :=
  h.fine.txn (h.solo.trans hs)

theorem hz (j) : ExactPrice 0 ((L).hz j) := by
  simpa only [zero_add] using!
    ((sign_exact (sg j)).mul (h.box.weights _ (Leaf.species j))).ofK

theorem hz_sub (j) : Price ((C).N - (C).p) ((L).hz j - (B).refHz j) := by
  change Price _ (ofK (_ * _) - ofK (_ * _))
  rw [← ofK_sub, ← mul_sub]
  exact ((sign_exact _).price.mul ((h.box.detune t.i).apply _)).ofK.mono (by digitfee)

theorem refHz (j) : ExactPrice 0 ((B).refHz j) := by
  simpa only [sub_sub_cancel] using (h.hz j).sub ((h.hz_sub j).high (by digitfee))

theorem velocity (j) : Price 0 ((B).v j) :=
  (h.fine.t.apply _).cvec

theorem allowed (hi : Proper I) : (A I).f.allowed k :=
  ⟨u.label_proper (wz hi), u.takes h.ticket.batch _⟩

theorem gallery [PorchTheory] (hi : Proper I) : (A I).Gallery k p :=
  PorchTheory.gallery h.built.ready (h.fits.anchor _ _) (h.allowed hi)

theorem secular (hi : Virtual I) : ¬(A I).f.secular :=
  virtual hi _

theorem m (I y) : (win I).m y = (C).m y :=
  SW.Rosen.c_metric _

theorem up (I y) : (win I).u y = (C).u y := by
  rw [winOf, Aim.window_u, SW.Rosen.c_metric]; rfl

theorem model (hi : Virtual I) :
    (A I).f.model p a.e Q = M (V I) := by
  rw [show (A I).f = .hard t.i (u.label I) from rfl,
    WZ.Slip.label, Flavor.model_virtual _ _ _ _ (virtual hi _)]
  exact Moment.match_label (h.tx (txn_virtual hi)).balance (Label.label_canon _)

theorem press (I y) :
    (B).total C I y = cvec ((M (V I)).press (G y)) := by
  apply Eq.symm
  change cvec (Moment.pressure _ _) = ∑ j ∈ I, _
  rw [Leaf.voice, map_sum, map_sum]
  funext i
  rw [cvec_apply, Finset.sum_apply, ofK_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  change ofK ((M _).press _ _) = _
  rw [Moment.count_single, Moment.press_single, ← cvec_apply, SW.Rosen.c_mom]
  rfl

theorem conserve (y) : (B).total C univ y = 0 := by
  have z : M (V (univ : Finset u.Leaves)) = 0 := by
    rcases Bool.eq_false_or_eq_true u.solo with hs|hs
    · rw [solo_all hs, map_zero]
    · have e : M 1 = 0 :=
        (Moment.count_one ..).trans (Moment.balanced (h.tx hs).balance)
      rw [tx_all hs]
      split
      · rw [map_neg,e,neg_zero]
      exact e
  rw [h.press, z]
  change cvec (Moment.pressure _ 0) = _
  rw [map_zero,cvec_zero]

theorem momentum (hi : Virtual I) (y) :
    (win I).p y = (B).total C I y := by
  rw [winOf, Aim.window_p, h.press]
  change cvec (((A I).f.model p a.e Q).press _) = _
  rw [h.model hi]; rfl

theorem gauge (hi : Virtual I) (y) :
    (win I).v y = (B).gauge I y := by
  rw [winOf,Aim.window_v]
  change cvec (((A I).f.model p a.e Q).gauge _ _) = _
  rw [h.model hi]; rfl

theorem sq_wave (hi : Virtual I) (y) : (win I).q y = (B).sq C I y := by
  rw [Axis.Window.q, h.up, h.momentum hi]; rfl

theorem inverse (hi : Virtual I) (y) : ((win I).q y)⁻¹ = (B).iq C I y := by
  rw [h.sq_wave hi]; rfl

section
variable [PorchTheory]

theorem iq_clear (hi : Virtual I) : (d).Clear k ((B).iq C I) := by
  rw [← funext (h.inverse hi)]
  exact (h.gallery hi.proper).iq

theorem band [ArcTheory] : (B).Good C where
  scene := h.scene
  size := cardinal _
  v i := (h.velocity i).mono (by digitfee)
  refHz i := (h.refHz i).price.mono (by digitfee)
  refHz_low i := (h.refHz i).low.mono (by digitfee)
  conserve _ _ := h.conserve _
  gauge I hi := by
    have w : (d).Clear k ((B).gauge I) := by
      rw [← funext (h.gauge hi)]
      exact (h.gallery hi.proper).gauge
    exact (Page.clearQ w).mono (by digitfee)
  gauge_pair _ _ hi hy := by
    rw [← h.gauge hi, ← h.momentum hi]
    exact ((h.gallery hi.proper).setup ((d).domain_sub hy)).gauge
  iq _ hi := (Page.clearQ (h.iq_clear hi)).mono (by digitfee)
  sq_ne _ _ hi hy := by
    rw [← h.sq_wave hi]
    exact (h.gallery hi.proper).virtual (h.secular hi) _ ((d).domain_sub hy)

end

theorem detune (j y) :
    (L).detune C B j y = cvec ((Ma (V {j})).press (G y)) := by
  rw [Leaf.voice_singleton, Moment.count_single, Moment.press_single, SW.Rosen.c_mom]
  rfl

theorem frequency (j : u.Leaves) : Frequency k d (p).nom (Ma (V {j})) :=
  h.box.frequency (h.box.cheap ..)

theorem pitch [ArcTheory] : (L).Pitch C B where
  hz j := (h.hz j).price.mono (by digitfee)
  hz_low j := (h.hz j).low.mono (by digitfee)
  hz_sub := h.hz_sub
  tune j := (h.hz j).price.mono (by digitfee)
  tune_low j := (h.hz j).low.mono (by digitfee)
  tune_sub := h.hz_sub
  theta _ _ _ := (p).price_part ..
  lifts j := by
    have e := (h.box.part_lifts t.i (V {j})).comp (U := Scope)
      ((LiftsOn.const (Q).t).pair LiftsOn.id)
      (fun _ hy => ⟨Set.mem_univ _, (d).domain_sub hy⟩)
    exact e
  hol _ _ hy := h.box.part_hol _ _ ((d).domain_sub hy)
  diff i _ hy j := by rw [Cal.D_zoom]; exact h.box.part_dif t.i (V {i}) ((d).domain_sub hy) j
  «k» j := by
    have r := (Page.clearQ (h.frequency j).kx).width
    exact fun _ hy => (r.mono le_rfl (by digitfee) hy).cvec
  k_lifts j := .pi fun i => (((Page.clearQ (h.frequency j).kx).lifts).apply i).ofK
  detune j y hy := by
    rw [h.detune]
    change Price _ (cvec _ - cvec _)
    rw [← cvec_sub]
    exact ((h.frequency j).near ((d).domain_sub hy)).cvec.mono (by digitfee)
  payment := h.payment_width

theorem lit [SpotTheory] : ((p).wing a.e).Lit (Q).a :=
  (h.built.spotAPI.face (h.fits.anchor _ _)).lit

omit [Chief] h in
private theorem momentum_all {solo : Bool} (hs : solo = false)
    (n : Bool) (w : Weights K) (v' : Velocity K) :
    (∑ j : Leaf solo, notes w n j •
      Matrix.vecMulVec (cvec (v' j.species)) (cvec (v' j.species))) =
        (sign n : KC) • cmat (momentL v' w) := by
  subst solo
  have e (j : Leaf false) : Leaf.sign n j = n := rfl
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    notes, e, cvec_apply, ofK_mul, ofK_intCast, cmat_apply, momentL, Matrix.of_apply,
    ofK_sum, mul_assoc, mul_sum]
  rfl

theorem moment [SpotTheory] (hs : u.solo = false) :
    (C).n • (∑ j, (L).hz j • Matrix.vecMulVec ((B).v j) ((B).v j)) =
      (sign u.neg : KC) • cmat ((p).mix a.e t.i Q) := by
  have bal : momentL (P).t W = (p).mill.n⁻¹ • (p).mix a.e t.i Q :=
    ((h.built.spotAPI.payment h.lit t.i).balance (h.solo.trans hs)).matrix
  have ne : ofK (p).mill.n ≠ 0 := h.built.fine.dials.n.ofK.ne_zero
  change ofK (p).mill.n • (∑ j, notes W u.neg j • Matrix.vecMulVec
    (cvec ((P).t j.species)) (cvec ((P).t j.species))) = _
  rw [momentum_all hs, bal, cmat_smul, ofK_inv, smul_comm, smul_inv_smul₀ ne]

end Pass

/-! ## Lane dependence -/

section
open SlotAperture
omit [Chief]

private theorem lifts_ramp {Z R : Type} [Reps Z R] {f : Z → K} (hf : Lifts f)
    (x y : K) : Lifts (fun z => ramp x y (f z)) := by
  simp only [ramp, div_eq_mul_inv]
  exact ((hf.sub (.const _)).mul (.const _)).smoothTransition

private theorem lifts_offset (m : Stave K) (x y : K) :
    Lifts (fun z => cap x y (m.offset z)) := by
  unfold Stave.offset
  split
  · have f : Lifts (fun z => cap x y (z / m.port)) :=
      let w : Lifts (fun z => z / m.port) := by
        simp only [div_eq_mul_inv]; exact LiftsOn.id.mul (.const _)
      (lifts_ramp w.neg ..).mul (lifts_ramp w ..)
    have e := lifts_comp_cfrac f (by rw [neg_div, cap, neg_neg, cap, mul_comm])
    exact e.comp (LiftsOn.id.sub (.const _)) (Set.mapsTo_univ ..)
  exact .const _

end

namespace Run

local notation "slice" => (SProd.sprod bank Scope)

-- Intentionally keeping reading parameters, to disambiguate
-- the seat, charging ticket, coupon and anchor in equations.

set_option linter.unusedSectionVars false

variable (h : Run r t a c)
include h

theorem bell_lifts : Lifts (bell t.i) :=
  (LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id)

theorem anchor_lifts : Lifts (a.anchor t.i) :=
  (LiftsOn.const _).pair ((LiftsOn.const _).pair h.bell_lifts)

private theorem trans_lifts : LiftsOn (fun x : K × K4 => trans x.2) slice :=
  .pi fun _ => LiftsOn.id.snd.apply _

theorem actual_lifts :
    LiftsOn (fun x => a.actual p t.i x.1 x.2) slice := by
  have f := h.trans_lifts
  have g := (h.atTime 0).jump_lifts
  exact (h.porch.valid.offset_lifts.comp f (fun _ hx => h.porch.reach_sub (span_sub hx.2.1))).pair
    (((h.porch.valid.L_lifts.comp f
        (fun _ hx => h.porch.reach_sub (span_sub hx.2.1))).pair (LiftsOn.id.snd.apply _)).pair
      ((h.bell_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).add
        (g.comp f (fun _ hx => span_sub hx.2.1))))

theorem theta (j) : LiftsOn (fun x => (t.line a c x.1).theta j x.2) slice := by
  have e := ((h.atTime 0).part_lifts t.i (V {j})).comp (U := slice)
    ((h.bell_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair LiftsOn.id.snd)
    (fun _ hx => ⟨Set.mem_univ _, (d).domain_sub hx.2⟩)
  exact e

theorem wave_k (j) : LiftsOn (fun x => (t.line a c x.1).k j x.2) slice := by
  have e := ((h.atTime 0).kx_lifts t.i (V {j})).comp (U := slice)
    ((h.bell_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair LiftsOn.id.snd)
    (fun _ hx => ⟨Set.mem_univ _, (d).domain_sub hx.2⟩)
  exact .pi fun i => (e.apply i).ofK

variable [SpotTheory]

theorem freq (j) : LiftsOn (fun x => (t.line a c x.1).hz j) slice := by
  have e := (h.built.spotAPI.lifts.weights a.e t.i).comp h.anchor_lifts (Set.mapsTo_univ ..)
  exact ((LiftsOn.const _).mul
    ((e.apply (Leaf.species j)).comp LiftsOn.id.fst (Set.mapsTo_univ ..))).ofK

theorem cm_lifts : Lifts (a.cm p t.i) :=
  (h.built.spotAPI.lifts.clkM a.e).comp h.anchor_lifts (Set.mapsTo_univ ..)

private theorem glow_lifts : Lifts (glow p a.e t.i) := by
  have w := h.built.spotAPI
  have e := (w.rich.pen a.e).smooth
  have ca : Lifts (fun q : Spot => ((p).wing a.e).canvas q.a) :=
    e.canvas.lifts.comp LiftsOn.id.snd.fst (Set.mapsTo_univ ..)
  have sh : Lifts (fun q : Spot => ((p).wing a.e).shine q.l) :=
    e.shine.lifts.comp LiftsOn.id.snd.fst.fst (Set.mapsTo_univ ..)
  exact (((lifts_ramp ca ..).mul ((lifts_ramp sh ..).mul
    ((lifts_offset (p).stave ..).comp LiftsOn.id.fst (Set.mapsTo_univ ..)))).mul
    (w.lifts.glow a.e t.i)).ofK

private theorem seed_lifts (j) : Lifts (fun q => t.seed a u q j) := by
  unfold Ticket.seed; dsimp only
  apply h.glow_lifts.mul
  split
  · have w := h.built.spotAPI.lifts
    have f : Lifts (fun q => reg p a.e t.i q (t.code (sg j))) :=
      ((w.flare a.e t.i).ofK).mul
        ((h.ticket.bills ‹_›).lifts.comp (w.take a.e t.i) (Set.mapsTo_univ ..))
    split
    · exact f
    · exact ((LiftsOn.const _).mul (w.leg a.e t.i)).phase.mul f
  exact .const _

theorem input (j) :
    LiftsOn (fun x => (t.line a c x.1).input j x.2) slice := by
  refine .pi fun l => ?_
  simp only [Ticket.input, Pi.single_apply]
  split
  · exact (h.seed_lifts j).comp h.actual_lifts (Set.mapsTo_univ ..)
  exact .const _

open SlotAperture

theorem glow_price (q) : Price 0 (glow p a.e t.i q) :=
  let b := h.built.spotAPI.badge a.e t.i q
  price_of_mem (mul_mem (mul_mem (Wing.fringe_mem ..) (Stave.glow_mem ..)) b.glow) |>.ofK

theorem seed_price (q j) : Price (-(k).w 1999) (t.seed a u q j) := by
  unfold Ticket.seed; dsimp only
  refine zero_add (-(k).w 1999) ▸ (h.glow_price q).mul ?_
  split
  · have b := h.built.spotAPI.badge a.e t.i q
    have f : Price (-(k).w 1999) (reg p a.e t.i q (t.code (sg j))) :=
      zero_add (-(k).w 1999) ▸ ((price_of_mem b.flare).ofK.mul ((h.ticket.bills ‹_›).price.apply _))
    split
    · exact f
    · exact zero_add (-(k).w 1999) ▸ ((ExactPrice.phase _).price.mul f)
  exact Price.one.mono (by digitfee)

theorem input_price (j y) : Price (-(C).p) ((L).input j y) := by
  intro l
  rw [Ticket.input, Pi.single_apply]
  split
  · exact (h.seed_price ..).mono (by digitfee)
  exact Price.zero

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit
