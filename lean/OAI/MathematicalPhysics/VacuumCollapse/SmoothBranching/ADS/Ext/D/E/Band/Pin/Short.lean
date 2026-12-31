module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.PinTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window.Corridor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Screen

/-!
# Short radial geometry for an acquisition day

Proof of `PinTheory`: geometry, operator regularity, principal gain,
fixed-point effects, symmetries. Cf. F.A12, D9–10;
ADS dann, short evolution.
We use the corridor machinery with level always at the same price,
and a wedge from the `Fulcrum` file on each sector.

The Cartesian patches for the wedge are precisely the images of pocket
boxes in the corridor. In particular at these points, the width tested
by a weather probe for the day is exactly the box width. Probes from the
outside don't reach the corridor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc T.Glide Place Campaign.Smear
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b} {T B : ℝ}

local notation "w" => window a T B

structure Setup (a : Atlas b) (T B : ℝ) : Prop where
  base : Shelter a
  t_lo : b.blank ≤ T
  b_lo : b.blank ≤ B
  t_hi : T ≤ b.d
  b_hi : B ≤ b.d / 1000
  visor : Visor a (cover a)

namespace Setup

/-!
## Levels of the corridor

The two edges of the corridor are strictly beyond where
the final mask has any support.
-/

variable (h : Setup a T B)
include h

lemma B_pos : 0 < B :=
  (blank_pos b).trans_le h.b_lo

omit h in
lemma left (a : Atlas b) (T B : ℝ) : Gap b (window a T B).l (rear b) := by
  rw [rear_near]
  exact near_gap b (by norm_num) (by norm_num)

lemma right : Gap b (a.depth (-2)) (w).u := by
  have := h.base.day_gap (t := -2) (t' := -3)
    ((by norm_num : (-2 : ℝ) < 0).trans (by positivity)) (by norm_num)
  rw [map_neg, map_ofNat, map_neg, map_ofNat] at this
  exact this

lemma gap : Gap b (w).l (w).u := by
  have := h.base.day_gap (t := -1) (t' := -2)
    ((by norm_num : (-1 : ℝ) < 0).trans (by positivity)) (by norm_num)
  rw [map_neg, map_one, map_neg, map_ofNat] at this
  exact ((((left a T B).trans (rear_floor b)).trans h.base.floor_fund).trans this).trans h.right

lemma support {x} (e : cover a x ≠ 0) : x ∈ (w).zone :=
  ⟨(h.visor.support _ e).1.trans_left (left a T B).lt.le,
    (h.visor.support _ e).2.trans_right h.right.lt.le⟩

lemma fund_sub : fund a ⊆ (w).zone :=
  fun x hx => h.support ((h.visor.one x hx).symm ▸ one_ne_zero)

lemma mark {r} (hr : r ∈ (w).levels) : Mark b r :=
  span h.gap.left h.gap.right hr.1 hr.2

lemma good : (w).Good where
  fee_pos := mul_pos (by norm_num) h.base.w_pos
  regular := by
    change b.ann.Regular (10000 * b.w / 10000)
    rw [mul_div_cancel_left₀ _ (by norm_num)]
    exact h.base.regular
  pos := h.gap.left.pos
  order := h.gap.lt.le
  price_l := h.gap.left.cost
  price_u := h.gap.right.cost
  mv := h.t_hi.trans (show b.d ≤ 2.01 * b.d by zprice [d_pos b])
  mono_t := fun _ _ _ _ _ => le_rfl
  mono_x := fun _ _ _ _ _ => le_rfl
  mono_y := fun _ _ _ _ _ => le_rfl
  chain p hp := by
    obtain rfl : p = 2 * b.d := le_antisymm hp.2 hp.1
    dsimp only [window]
    exact ⟨le_trans (by zprice [h.base.w_ap, h.base.w_pos, (fee_order b).2.1]) h.t_lo,
      h.t_hi.trans (le_add_of_nonneg_right h.B_pos.le),
      by zprice [h.b_hi, h.base.w_d, d_pos b],
      by zprice [h.B_pos],
      by zprice [h.b_hi, h.base.w_d, d_pos b]⟩

lemma tiny : (w).fee ≤ (frame a).fee := by
  show 10000 * b.w ≤ 2 * b.d / 10000
  zprice [h.base.w_d, d_pos b]

/-!
## Widths for day probes
-/

section Probes
open G.Wx

variable {p q : K4}

lemma field_room (hp : p ∈ (w).room) : p ∈ (dayScope b.yr T B).zone := by
  refine Fuzzy.of_le ?_
  have m := h.mark hp
  rw [abs_of_pos m.pos]
  exact m.le_H.le.trans (le_mul_of_one_le_left (m.pos.trans m.le_H).le (by norm_num))

lemma width_room (hp : p ∈ (w).room) :
    (dayScope b.yr T B).width p = (w).cost p := by
  suffices kappa b.yr (p 2) / 2 = b.d by
    dsimp only [dayScope, scope, Scope.width]
    rw [this]
    rfl
  have : kappa b.yr (p 2) = 2 * b.d :=
    kappa_of_price _ (h.mark hp).cost.price
  rw [this, mul_div_cancel_left₀ _ (by norm_num)]

/-- A probe from outside the room cannot reach the zone.
Throughout the probe we are in the pocket band: this uses that the
day's radial width-price is higher than the clipped depth price. -/
lemma outside (hp : p ∈ (dayScope b.yr T B).zone) (e : p ∉ (w).room)
    (hq : q ∈ box ((dayScope b.yr T B).width p) p) : b.ann.pocketChart q ∉ (w).zone := by
  let r := (dayScope b.yr T B).width p
  have c : kappa b.yr (p 2) ≤ 2 * b.d := kappa_le ..
  have k : kappa b.yr (p 2) ≤ r 2 := by
    show _ ≤ b.d + B + _ / 2
    zprice [c, h.B_pos]
  have P : Price (largeCost b) (p 2) := by
    have g : Fuzzy |p 2| (2.5 * b.dial.Hdiam) := hp
    refine Price.of_abs_le (b := |p 2|) ?_ (abs_abs _).ge
    apply g.price (abs_nonneg _)
    rw [← real_scientific]
    simpa only [zero_add] using!
      (ExactPrice.real (by norm_num : (2.5:ℝ) ≠ 0)).price.mul b.yr.nextScale.Hdiam.price
  have Q : Price (largeCost b) (q 2) := by
    have m := ((le_kappa b.yr).mpr ⟨small_cost b, P⟩).trans k
    simpa using ((mem_box.mp hq 2).price.mono m).add P
  have L : Low (r 2) (p 2) ∨ (w).dl ≤ r 2 := by
    rcases c.eq_or_lt with c|c
    · exact .inr (c.ge.trans k)
    · exact .inl ((low_kappa _ c).mono k)
  have bp := h.base.pocket P
  exact h.good.box_outside bp (fun i => e (h.good.of_zone bp i)) L _ hq (h.base.pocket Q)

variable {X : Type} [Arcs X] [ArcTheory]

lemma patch_of_hood (hp : p ∈ (w).room) {f : K4 → X}
    (hf : Hol (fun q => f (b.ann.pocketChart q)) ((w).hood p)) : Hol f ((w).patch p) := by
  obtain ⟨i, t⟩ := h.good.branch hp
  have e := h.good.fee_pos
  have s := (h.good.patch_near hp).trans (disc_anti
    (show (w).fee / 25 ≤ _ by zprice [e]))
  refine (hf.comp (t.hol.mono s) ?_).congr fun x hx => congrArg f (t.right (s hx))
  rintro _ ⟨q, hq, rfl⟩
  rwa [t.left (disc_anti (by zprice [e]) (h.good.hood_sub hp hq))]

lemma patch_of_test {f : KV 3 → K4 → X}
    (hf : Test b.ann (day b.yr T B) f)
    (v) (hp : p ∈ (w).room) : Hol (f v) ((w).patch p) := by
  apply h.patch_of_hood hp
  intro q arc m
  have h0 := m zero_mem_delta
  have k := h.good.inside hp h0
  refine hf (Set.mem_singleton _) ⟨Fair.const v, arc, h.field_room k, ?_⟩
  rw [h.width_room k]
  change Set.MapsTo q delta ((w).hood (q 0))
  exact (h.good.hood_eq hp h0).symm ▸ m

end Probes

end Setup

/-!
## A wedge on each sector
-/

variable (a T B)

/-- Wedge with pocket patches for the indicated sector. -/
def spanWedge (U : Set K4) : Wedge :=
  spindle a U ((w).patch '' {p ∈ (w).room | b.ann.pocketChart p ∈ U})

abbrev whole : Wedge := spanWedge a T B (w).zone

variable {a T B}

namespace Setup

variable (h : Setup a T B) {U : Set K4} {l u : K}
include h

lemma entire : (w).Sector (w).l (w).u (w).zone where
  order := ⟨le_rfl, h.gap.lt.le, le_rfl⟩
  subset := Set.Subset.rfl
  aperture := by
    refine ⟨Set.univ, fun _ _ _ _ => Set.subset_univ _, ?_⟩
    intro p hp
    simp only [Window.zone, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [Door.level_chart h.good.regular hp]

lemma patch_box {p} (hp : p ∈ (w).room) : (w).patch p ∈ (whole a T B).boxes :=
  ⟨p, ⟨hp, h.good.zone_of hp⟩, rfl⟩

lemma patches {X : Type} [Arcs X] {f : K4 → X} :
    (whole a T B).WX f ↔ ∀ p ∈ (w).room, Hol f ((w).patch p) :=
  ⟨fun s _ hp => s _ (h.patch_box hp),
    by rintro s _ ⟨_, ⟨hp, _⟩, rfl⟩; exact s _ hp⟩

variable [ArcTheory]

lemma weather {f} (hf : Weather b T B f) : (spanWedge a T B U).WX f := by
  rintro _ ⟨p, ⟨hp, _⟩, rfl⟩
  exact h.patch_of_test hf.test 0 hp

variable [Geo.StaffTheory]

lemma wedge (s : (w).Sector l u U) : (spanWedge a T B U).Good := by
  have g := h.good
  have f := g.fee_pos
  have t : (w).fee ≤ (spanWedge a T B U).fee := h.tiny
  exact {
    d_pos := mul_pos (by norm_num) (d_pos b)
    sub := by
      rintro _ ⟨p, ⟨hp, e⟩, rfl⟩
      exact g.patch_sector s hp e
    stable := by
      rintro _ ⟨p, ⟨hp, _⟩, rfl⟩ x hx
      refine Set.Subset.trans (disc_anti ?_) (g.patch_wide hp hx)
      show 2.01 * b.d ≤ 1.01 * (2 * b.d)
      zprice [d_pos b]
    n := by rintro _ ⟨_, ⟨hp, _⟩, rfl⟩; exact g.patch_n hp
    c := by rintro _ ⟨_, ⟨hp, _⟩, rfl⟩; exact g.patch_c hp
    pay_n := fun _ hx => (g.n_fair (s.subset hx)).price.mono (by zprice [f, t])
    pay_c := fun _ hx => (g.c_fair (s.subset hx)).price.mono (by zprice [f, t])
    pay_Nc := fun _ hx =>
      let i := s.subset hx
      ((g.c_fair i).price_difZ (g.n_fair i).price).mono (by zprice [f, t])
    test := by
      intro x hx i
      obtain ⟨p, hp, rfl⟩ := g.pocket (s.subset hx)
      obtain ⟨j, r, low, e, arc, m, d⟩ := g.test u U hp i
      rw [Room.Radial.Strip.tangent, dotProduct_single, mul_one] at d
      refine ⟨_, ⟨p, ⟨hp, hx⟩, rfl⟩, j, r, low.mono ?_, e, arc, m, d⟩
      show b.d + B + 10000 * b.w ≤ 0.54 * (2 * b.d)
      zprice [d_pos b, h.base.w_d, h.b_hi]
  }

lemma full : (whole a T B).Good :=
  h.wedge h.entire

/-- Linear depth path (the strip paths for general corridors instead
interpolate in log depth). -/
lemma path [TransferTheory] [FilterTheory] [Geo.Locate]
    (s : (w).Sector l u U) :
    (spanWedge a T B U).Pathal {x ∈ U | b.ann.level x = u} where
  inlet _ hx := hx.1
  n := h.good.lifts_n.mono s.subset
  c := h.good.lifts_c.mono s.subset
  path := by
    intro x hx
    have g := h.good
    obtain ⟨p, hp, rfl⟩ := g.pocket (s.subset hx)
    obtain ⟨A, _, m⟩ := s.aperture
    obtain ⟨L, H, ang⟩ := (m _ (g.band hp)).mp hx
    have hu : u ∈ (w).levels :=
      ⟨(L.trans H).trans_left s.order.1, .of_le s.order.2.2⟩
    let r := p 2 - u
    let f (t : K) := u + r * t
    let q (t : K) := Window.row p (f t)
    have lo (t) (ht : t ∈ Set.Icc (0 : K) 1) : Fuzzy l (f t) ∧ Fuzzy (f t) u := by
      have e : f t ∈ Set.uIcc u (p 2) := Window.between ht
      rcases Set.mem_uIcc.mp e with i|i
      · exact ⟨(L.trans H).trans_right i.1, H.trans_left i.2⟩
      · exact ⟨L.trans_right i.1, .of_le i.2⟩
    have room (t) (ht : t ∈ Set.Icc (0 : K) 1) : q t ∈ (w).room :=
      ⟨(lo t ht).1.trans_left s.order.1, (lo t ht).2.trans_right s.order.2.2⟩
    have maps : Set.MapsTo (fun t => (w).b.pocketChart (q t)) (Set.Icc 0 1) U :=
      fun t ht => (m _ (g.band (room t ht))).mpr ⟨(lo t ht).1, (lo t ht).2, ang⟩
    have z : (0 : K) ∈ Set.Icc (0 : K) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨fun t => (w).b.pocketChart (q t), r,
      ⟨maps z, (g.chart_level (room 0 z)).trans ?_⟩, ?_, maps,
      (h.mark hp).cost.price.sub (h.mark hu).cost.price, ?_, ?_⟩
    · show u + r * 0 = u
      rw [mul_zero, add_zero]
    · simp only [q, f, r, mul_one, add_sub_cancel, Window.row_self]
    · have F : LiftsOn f (Set.Icc 0 1) :=
        (LiftsOn.const _).add ((LiftsOn.const _).mul .id)
      exact g.chart.lifts.comp
        (Window.row_lifts.comp ((LiftsOn.const p).pair F) (fun _ _ => Set.mem_univ _))
        (fun _ ht => g.band (room _ ht))
    intro t ht
    have k := room t (Set.Ioo_subset_Icc_self ht)
    change HasDifZ _ _ _ (r • (w).n _)
    rw [g.n_chart k, ← (g.chart_at k).difZ_dir_smul]
    refine HasDifZ.comp ?_ (g.chart_at k)
    rw [hasDifZ_pi_iff]
    intro i
    simp only [Pi.smul_apply, Pi.single_apply, q, Window.row]
    split
    · rw [smul_eq_mul, mul_one]
      exact ((HasDifZ.const _).add ((HasDifZ.const r).mul .id)).congr_value (by simp)
    · rw [smul_zero]
      exact HasDifZ.const _

end Setup

/-!
## Backdrop

The impulse uses the volume branch and the non-null normal square of
the metric. Here both are real and invertible on our corridor.
-/

/-- Volume and conormal factor on the inverse symbol. -/
def factor (a : Atlas b) (x : K4) : KC :=
  (-Raw.vol (backdrop b) x)⁻¹ *
    (SW.sq (backdrop b x)⁻¹ ((frame a).ful x).c)⁻¹

abbrev density (b : Book) (x : K4) : K :=
  (-(b.ann.gCart x).det).sqrt

abbrev normalSq (a : Atlas b) (x : K4) : K :=
  Room.Radial.Strip.sq (b.ann.gCart x) ((frame a).c x)

namespace Setup
variable {x p : K4}

lemma backdrop_det (b : Book) (x : K4) :
    (backdrop b x).det = KC.ofK (b.ann.gCart x).det :=
  ((algebraMap K KC).map_det _).symm

variable (h : Setup a T B)
include h

lemma positive (hx : x ∈ (w).zone) : 0 < -(b.ann.gCart x).det :=
  neg_pos.mpr (h.good.regular.cart_det (h.good.tube hx))

lemma volume (hx : x ∈ (w).zone) :
    Raw.vol (backdrop b) x = KC.ofK (density b x) := by
  rw [Raw.vol, backdrop_det, ← KC.ofK_neg]
  exact KC.sqrt_ofK (h.positive hx)

lemma inverse (hx : x ∈ (w).zone) :
    (backdrop b x)⁻¹ = (algebraMap K KC).mapMatrix (b.ann.gCart x)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  change (algebraMap K KC).mapMatrix (b.ann.gCart x) * _ = _
  rw [← map_mul, Matrix.mul_nonsing_inv, map_one]
  exact isUnit_iff_ne_zero.mpr (neg_pos.mp (h.positive hx)).ne

lemma square (hx : x ∈ (w).zone) :
    SW.sq (backdrop b x)⁻¹ ((frame a).ful x).c = KC.ofK (normalSq a x) := by
  let f := algebraMap K KC
  let c := (frame a).c x
  let m := (b.ann.gCart x)⁻¹
  rw [h.inverse hx]
  change f ∘ c ⬝ᵥ m.map f *ᵥ (f ∘ c) = f (c ⬝ᵥ m *ᵥ c)
  rw [f.map_dotProduct, show f ∘ (m *ᵥ c) = _ from funext (f.map_mulVec m c)]

lemma weight (hx : x ∈ (w).zone) :
    factor a x = KC.ofK ((-density b x)⁻¹ * (normalSq a x)⁻¹) := by
  rw [factor, h.volume hx, h.square hx, KC.ofK_mul, KC.ofK_inv, KC.ofK_inv, KC.ofK_neg]

lemma lifts_backdrop : LiftsOn (backdrop b) (w).zone := by
  have m := h.good.regular.cart_reg.lifts.mono (fun _ hx => h.good.tube hx)
  exact .matrix fun i j => (m.entry i j).ofK

lemma fair (hx : x ∈ (w).zone) : FairZ ((w).fee / 10000) x (backdrop b) :=
  let m := h.good.cart_fair hx
  ⟨m.nonneg, fun _ t i => arc_matrix_iff.mpr fun j k =>
    ((m.hol.entryZ j k).arc t i).ofK, fun _ i j k => (m.bound _ i j k).ofK⟩

lemma vol_low (hx : x ∈ (w).zone) : Low (w).fee (density b x) :=
  ((h.good.det_low hx).neg.sqrt (h.positive hx).le).mono (by zprice [h.good.fee_pos])

lemma lifts_density : LiftsOn (density b) (w).zone := by
  apply LiftsOn.sqrt
  apply LiftsOn.neg
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  apply LiftsOn.sum
  intro σ _
  have m := h.good.regular.cart_reg.lifts.mono (fun _ hx => h.good.tube hx)
  exact (LiftsOn.const _).mul
    ((((m.entry _ _).mul (m.entry _ _)).mul (m.entry _ _)).mul (m.entry _ _))

lemma lifts_normal [TransferTheory] [FilterTheory] : LiftsOn (normalSq a) (w).zone := by
  have c := h.good.lifts_c
  have m := h.good.regular.cart_inv_reg.lifts.mono (fun _ hx => h.good.tube hx)
  exact .sum (s := Finset.univ) fun i _ => (c.apply i).mul ((m.mulVec c).apply i)

variable [ArcTheory]

lemma hol_backdrop (hp : p ∈ (w).room) : Hol (backdrop b) ((w).patch p) :=
  (h.fair (h.good.zone_of hp)).hol.mono
    ((h.good.patch_near hp).trans (disc_anti (by zprice [h.good.fee_pos])))

lemma hol_density [ElemTheory] (hp : p ∈ (w).room) :
    Hol (fun x => (-density b x)⁻¹) ((w).patch p) := by
  have g := h.good
  obtain ⟨d, e⟩ := g.cart.patch_det g hp
  have m := g.hol_patch g.cart.wx hp 0
  have j : Hol (density b) ((w).patch p) := by
    intro r t i
    have v := e _ (i zero_mem_delta) 0
    exact (m.detZ.neg.arc t i).sqrt v.low.neg
      (fun _ ht => (e _ (i ht) 0).price.neg.sub v.price.neg)
  exact j.neg.inv (fun x hx =>
    ((e x hx 0).neg.sqrt (h.positive (g.patch_sub hp hx)).le).neg)

lemma hol_normal (hp : p ∈ (w).room) :
    Hol (normalSq a) ((w).patch p) := by
  have g := h.good
  have c := g.patch_c hp
  have m := (g.regular.cart_inv_reg.hol _ (g.tube (g.zone_of hp))).mono
    ((g.patch_near hp).trans (disc_anti (by zprice [g.fee_pos])))
  exact c.dotZ (m.mulVecZ c)

variable [Geo.StaffTheory]

/-- On this corridor the normal is uniformly non-null. -/
lemma normal :
    ∃ d ≤ (w).fee, ∀ x ∈ (w).zone, ExactPrice d (normalSq a x) :=
  let ⟨_, i, e⟩ := h.good.cart.normal h.good
  ⟨_, i, fun _ hx => e _ hx 0⟩

lemma sq_low (hx : x ∈ (w).zone) : Low (w).fee (normalSq a x) :=
  let ⟨_, i, e⟩ := h.normal
  (e _ hx).low.mono i

lemma lifts_weight [TransferTheory] [FilterTheory] :
    LiftsOn (factor a) (w).zone :=
  let u := h.lifts_density.neg.inv (fun _ hx => (h.vol_low hx).neg.ne_zero)
  let v := h.lifts_normal.inv (fun _ hx => (h.sq_low hx).ne_zero)
  (u.mul v).ofK.congr (fun _ hx => (h.weight hx).symm)

lemma hol_weight [ElemTheory] (hp : p ∈ (w).room) :
    Hol (factor a) ((w).patch p) := by
  obtain ⟨_, _, e⟩ := h.normal
  have k := h.good.patch_sub hp
  have u := h.hol_density hp
  have v := (h.hol_normal hp).inv (fun _ hx => e _ (k hx))
  exact fun _ t i => ((u.mul v).arc t i).ofK.congr (fun _ ht => (h.weight (k (i ht))).symm)

lemma gentle (hx : x ∈ (w).zone) :
    ((frame a).ful x).Gentle (frame a).fee (backdrop b x) (Raw.vol (backdrop b) x) := by
  have g := h.good
  have t := h.tiny
  have f := g.fee_pos
  have i : - (frame a).fee ≤ - ((w).fee / 10000) := by zprice [t, f]
  have k : Low (w).fee (SW.sq (backdrop b x)⁻¹ ((frame a).ful x).c) :=
    (h.square hx).symm ▸ (h.sq_low hx).ofK
  rw [h.volume hx]
  exact {
    toPaid := h.full.paid hx
    g_symm := (g.cart.symm 0 _ hx).map KC.ofK
    inv := by
      apply Matrix.mul_nonsing_inv
      rw [backdrop_det]
      exact isUnit_iff_ne_zero.mpr (g.det_low hx).ofK.ne_zero
    gauge := by
      let m := algebraMap K KC
      change m ∘ (w).conormal x ⬝ᵥ m ∘ (w).n x = 1
      rw [← m.map_dotProduct, g.normed hx, map_one]
    sq := k.ne_zero
    mu := (h.vol_low hx).ofK.ne_zero
    feeG := (h.fair hx).price.mono i
    u := by
      rw [h.inverse hx]
      have j := g.regular.cart_inv_reg.val _ (g.tube hx) _ mem_disc_self
      exact fun l m => (j.mono i l m).ofK
    feeMu := by
      have m := (g.cart_fair hx).price.detZ
      norm_num at m
      exact (m.neg.sqrt.mono (by zprice [t, f])).ofK
    lowMu := (h.vol_low hx).ofK.mono t
    lowSq := k.mono t
  }

lemma calm {Λ : KC} (l : Price (-(b.d/10000)) Λ) (hx : x ∈ (w).zone) {U} :
    (spanWedge a T B U).Calm Λ (backdrop b) x := by
  have t : (w).fee ≤ (spanWedge a T B U).fee := h.tiny
  have f := h.good.fee_pos
  have m := h.fair hx
  exact {
    toGentle := h.gentle hx
    lam := l.mono (show - (2 * b.d / 10000) ≤ _ by zprice [d_pos b])
    dm := fun i k r => ((m.entry k r).dif (Window.basis_price i)).price.mono
      (by zprice [t, f])
    ddm := fun i j k r =>
      (((m.entry k r).dif (Window.basis_price j)).dif (Window.basis_price i)).price.mono
        (by zprice [t, f])
  }

lemma sector [TransferTheory] [FilterTheory] [Geo.Locate] {l u U} (s : (w).Sector l u U) :
    ∃ boxes, Sectorial T B a U {x ∈ U | b.ann.level x = u} boxes :=
  ⟨(spanWedge a T B U).boxes, h.wedge s, h.path s, h.weather,
    fun _ i _ hx => h.calm i (s.subset hx)⟩

end Setup

/-!
# The soft radial operator

Here we verify regularity of the short radial pull on the chosen corridor.
The angular patches discovered above go all the way through the radial
primitive; the test with varying sky parameter is handled by Hartogs.
We mask after integration. This is part of our version of the short
evolution; see ADS dann; F.D9–10.
-/

/-- Two radial primitives, before masking. -/
abbrev twice (a : Atlas b) (g : MF) := along a (along a g)

/-- The wedge discrepancy integrand on our background. -/
abbrev source (a : Atlas b) := (frame a).kernel (backdrop b)

lemma pull_eq (a : Atlas b) (d f : MF) (x) :
    pull a d f x = cover a x • twice a (source a d f) x := rfl

lemma along_eq (T B : ℝ) (g : MF) (x) :
    along a g x = ∫ᶻ s in (window a T B).u..(window a T B).b.level x,
      g ((window a T B).warp x s) := rfl

/-- Regularity in the corridor, for families of fields. The spectator
appears here only in liftability. Motion through the family (or indeed
with a free parameter) gets a separate check. -/
structure Scene (a : Atlas b) (T B : ℝ) (d : KV 3 → MF) : Prop where
  lifts : LiftsOn (Function.uncurry d) (Set.univ ×ˢ (window a T B).zone)
  wx (v) : (whole a T B).WX (d v)

lemma Scene.slice {d} (hd : Scene a T B d) (v) : LiftsOn (d v) (w).zone :=
  hd.lifts.comp ((LiftsOn.const v).pair .id) (fun _ hx => ⟨Set.mem_univ _, hx⟩)

namespace Setup

local notation "W" => whole a T B

variable (h : Setup a T B) {x : K4}
include h

lemma off {d f} (hx : x ∉ (w).zone) : pull a d f x = 0 := by
  have e : cover a x = 0 := by_contra fun i => hx (h.support i)
  rw [pull_eq, e, zero_smul]

variable [ArcTheory]

lemma still {d} (hd : Weather b T B d) : Scene a T B (fun _ => d) :=
  ⟨hd.lift.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _), fun _ => h.weather hd⟩

lemma scene {d k} (hd : Front b T B k d) : Scene a T B d :=
  ⟨hd.joint.lifts.mono (Set.subset_univ _),
    fun v => h.patches.mpr fun _ hp => h.patch_of_test hd.test v hp⟩

variable [Geo.Locate]

section Source

variable [Geo.StaffTheory] [TransferTheory] [FilterTheory]

lemma scene_N {d} (hd : Scene a T B d) : Scene a T B (fun v => (W).N (d v)) where
  wx v := h.full.wx_N (hd.wx v)
  lifts :=
    LiftsOn.difZ_family (f := fun z : KV 3 × K4 => d z.1)
      (hd.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ i => ⟨i.1.1, h.full.wide i.1.2 i.2⟩))
      (fun _ i => h.full.hol (hd.wx _) i.2) LiftsOn.id.snd
      (h.good.lifts_n.comp LiftsOn.id.snd (fun _ i => i.2))

lemma scene_source [ElemTheory] {d f} (hd : Scene a T B d) (hf : Scene a T B f) :
    Scene a T B (fun v => source a (d v) (f v)) := by
  have j := h.scene_N (h.scene_N hd)
  constructor
  · let U := (Set.univ : Set (KV 3)) ×ˢ (w).zone
    let e (z : KV 3 × K4) := (W).ful z.2
    have i : Set.MapsTo Prod.snd U (w).zone := fun _ hz => hz.2
    have c : LiftsOn (fun z => (e z).c) U :=
      .pi fun k => ((h.good.lifts_c.comp LiftsOn.id.snd i).apply k).ofK
    have n : LiftsOn (fun z => (e z).n) U :=
      .pi fun k => ((h.good.lifts_n.comp LiftsOn.id.snd i).apply k).ofK
    exact (Fulcrum.pin_lifts c n j.lifts).sub
      (Fulcrum.seesaw_lifts c n (h.lifts_backdrop.comp LiftsOn.id.snd i)
        (h.lifts_weight.comp LiftsOn.id.snd i) hf.lifts)
  intro v
  apply h.patches.mpr
  intro p hp r t m
  let e (s : K) := (W).ful (r s)
  have c : Arc (fun s => (e s).c) :=
    arc_pi_iff.mpr fun k => (((h.good.patch_c hp).arc t m).apply k).ofK
  have n : Arc (fun s => (e s).n) :=
    arc_pi_iff.mpr fun k => (((h.good.patch_n hp).arc t m).apply k).ofK
  have i := h.patch_box hp
  exact (Fulcrum.pin_arc c n ((j.wx v _ i).arc t m)).sub
    (Fulcrum.seesaw_arc c n ((h.hol_backdrop hp).arc t m)
      ((h.hol_weight hp).arc t m) ((hf.wx v _ i).arc t m))

end Source

/-!
## Through one radial primitive

For the spatial width, run an arc in a patch. Integration along the
line evaluates the integrand in other patches lying radially higher.
This is the same method as for real coefficients in the corridor.
-/

lemma radial {d} (hd : Scene a T B d) (v) (hx : x ∈ (w).zone) :
    LiftsOn (fun s => d v ((w).warp x s)) (w).levels :=
  (hd.slice v).comp (h.good.warp_lifts.comp
    ((LiftsOn.const x).pair .id) (fun _ i => ⟨hx, i⟩)) (fun _ i => h.good.warp_zone i)

variable [IntegrationTheory]

lemma scene_along {d} (hd : Scene a T B d) : Scene a T B (fun v => along a (d v)) := by
  have g := h.good
  constructor
  · exact liftsOn_boxZ (f := fun (z : KV 3 × K4) s => d z.1 ((w).warp z.2 s))
      (LiftsOn.const (w).u) (g.level_lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))
      (hd.lifts.comp (LiftsOn.id.fst.fst.pair
        (g.warp_lifts.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)
          (fun _ i => ⟨i.1.2, Window.across i.1.2 i.2⟩)))
        (fun _ i => ⟨i.1.1, g.warp_zone (Window.across i.1.2 i.2)⟩))
  intro v
  apply h.patches.mpr
  intro p hp
  apply h.patch_of_hood hp
  intro q arc m
  have k := fun z (hz : z ∈ delta) => g.inside hp (m hz)
  let F z s := d v ((w).warp ((w).b.pocketChart (q z)) s)
  refine (arc_boxZ (f := F) (Arc.const (w).u) (arc.apply 2) ?_ ?_).congr ?_
  · intro z hz
    exact (h.radial hd v (g.zone_of (k z hz))).mono (Window.across (k z hz))
  · intro t ht
    obtain ⟨e, i⟩ := g.hood_row hp ht
    refine ((hd.wx v _ (h.patch_box e)).arc
      ((g.hol_chart e).arc (Window.Good.row_arc arc (w).u t) (i.comp m))
      (fun _ hz => ⟨_, i (m hz), rfl⟩)).congr ?_
    intro z hz
    exact congrArg (d v) (g.warp_chart (k z hz) (Window.across (k z hz)
      (Cart.mapsTo_boxMap (w).u (q z 2) ht))).symm
  · intro z hz
    change _ = along a _ ((w).b.pocketChart _)
    rw [along_eq T B, g.chart_level (k z hz)]

lemma dif_along [Geo.StaffTheory] {d} (hd : Scene a T B d) (v) (hx : x ∈ (w).zone) :
    (W).N (along a (d v)) x = d v x := by
  have g := h.good
  have hj := h.full.holAt ((h.scene_along hd).wx v) hx
  have i : HasDifZ (fun s => along a (d v) ((w).warp x s)) ((w).b.level x) 1
      ((W).N (along a (d v)) x) :=
    ((g.warp_dif hx).comp (by rwa [g.warp_self hx])).congr_value
      (by rw [g.warp_self hx]; rfl)
  have e := hasDifZ_primitive (a := (w).u) (h.radial hd v hx)
    (fun _ ht => (Window.above hx ht).2) (g.near_level hx)
  rw [g.warp_self hx] at e
  refine (i.congr ?_).uniq e
  filter_upwards [mem_nhdsZ.mpr (g.near_level hx)] with t ht
  rw [along_eq T B, g.warp_level ht]
  exact integralZ_congr' (fun _ hs => congrArg (d v) (g.warp_warp ht (Window.across ht hs)))

/-!
## With an outside parameter

Suppose we've got regularity at each individual parameter, and
arc motion of the parameter tested pointwise. The motion goes
through differentiation by a limit argument, and through radial
primitives by Hartogs/integration. No joint lift needed.
-/

structure Playing (a : Atlas b) (T B : ℝ) (d : K → MF) : Prop where
  reg : ∀ t ∈ delta, Scene a T B (fun _ => d t)
  move : ∀ x ∈ (window a T B).zone, Arc (fun t => d t x)

variable {d f : K → MF}

lemma playing_along (hd : Playing a T B d) : Playing a T B (fun t => along a (d t)) where
  reg t ht := h.scene_along (hd.reg t ht)
  move x hx :=
    arc_integralZ_finite (f := fun t s => d t ((w).warp x s))
      (μ := boxZ (w).u ((w).b.level x))
      (fun _ i => hd.move _ (h.good.warp_zone (Window.across hx i)))
      (fun _ j => (h.radial (hd.reg _ j) 0 hx).mono (Window.across hx))

variable [Geo.StaffTheory] [TransferTheory] [FilterTheory]

omit [IntegrationTheory] in
lemma playing_N (hd : Playing a T B d) : Playing a T B (fun t => (W).N (d t)) where
  reg _ ht := h.scene_N (hd.reg _ ht)
  move x hx := by
    refine arc_of_hasDifZ (f := d) (fun t ht =>
      (h.full.holAt ((hd.reg t ht).wx 0) hx).hasDifZ ((W).n x)) ?_
    obtain ⟨q, i⟩ := exists_price ((W).n x)
    filter_upwards [disc_mem_nhdsZ (1.01 * (W).d - q)] with s hs
    apply hd.move
    apply h.full.wide hx
    rw [mem_disc, add_sub_cancel_left]
    simpa only [sub_zero, sub_add_cancel] using (mem_disc.mp hs).smul_price i

variable [ElemTheory]

omit [IntegrationTheory] in
lemma playing_source (hd : Playing a T B d) (hf : Playing a T B f) :
    Playing a T B (fun t => source a (d t) (f t)) where
  reg _ ht := h.scene_source (hd.reg _ ht) (hf.reg _ ht)
  move x hx :=
    let e := (W).ful x
    (((h.playing_N (h.playing_N hd)).move x hx).linear (e.pin.restrictScalars K)).sub
      ((hf.move x hx).linear
        ((e.impulse (backdrop b x) (Raw.vol (backdrop b) x)).restrictScalars K))

lemma arc (hd : Playing a T B d) (hf : Playing a T B f) :
    Arc (fun t => pull a (d t) (f t)) := by
  refine arc_pi_iff.mpr fun x => ?_
  by_cases hx : x ∈ (w).zone
  · exact (Arc.const (cover a x)).smul
      ((h.playing_along (h.playing_along (h.playing_source hd hf))).move x hx)
  · exact (Arc.const 0).congr (fun _ _ => (h.off hx).symm)

end Setup

/-!
## Global output

Lift the masked answer globally by gluing in level. The regions for
gluing use strict inequalities away from the mask support. We keep the
same isotropic width, and pass all day probes (including those outside
the corridor).
-/

lemma Scene.const {d} (hd : Scene a T B d) (v) : Scene a T B (fun _ => d v) :=
  ⟨(hd.slice v).comp LiftsOn.id.snd (fun _ i => i.2), fun _ => hd.wx v⟩

namespace Setup
local notation "W" => whole a T B

variable (h : Setup a T B)
include h

lemma lifts_mask {g : KV 3 → MF} (j : Scene a T B g) :
    Lifts (fun z : KV 3 × K4 => cover a z.2 • g z.1 z.2) := by
  have m := left a T B
  obtain ⟨l, ll, lr⟩ := Window.Gap.between m.separate m.left.pos
  obtain ⟨u, ul, ur⟩ := Window.Gap.between h.right.separate h.right.left.pos
  have t : Lifts (fun z : KV 3 × K4 => (w).b.level z.2) :=
    h.good.level_lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)
  refine LiftsOn.glue₂ ((DetectOn.lt (.const (w).l) t).and (.lt t (.const (w).u)))
    ((DetectOn.lt t (.const l)).or (.lt (.const u) t)) ?_ ?_ ?_
  · intro z _
    rcases lt_or_ge (w).l ((w).b.level z.2) with i|i
    · rcases lt_or_ge ((w).b.level z.2) (w).u with q|q
      · exact .inl ⟨i, q⟩
      · exact .inr (.inr (ur.lt.trans_le q))
    · exact .inr (.inl (i.trans_lt ll.lt))
  · exact (h.visor.wide.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)).smul
      (j.lifts.mono (fun _ i => ⟨Set.mem_univ _, .of_le i.2.1.le, .of_le i.2.2.le⟩))
  refine (LiftsOn.const 0).congr ?_
  intro z hz
  have e : cover a z.2 = 0 := by
    by_contra ne
    obtain ⟨s, t⟩ := h.visor.support _ ne
    exact hz.2.elim (fun i => lr (s.trans_right i.le)) (fun i => ul (t.trans_left i.le))
  simp only [e, zero_smul]

lemma symm_along {g : MF} (j : ∀ x ∈ (w).zone, (g x).IsSymm)
    (x) (hx : x ∈ (w).zone) : (along a g x).IsSymm := by
  let e := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K KC).toLinearMap
  change e (along a g x) = _
  rw [along_eq T B, map_integralZ]
  exact integralZ_congr' (fun _ i => j _ (h.good.warp_zone (Window.across hx i)))

variable [ArcTheory] {k : ℝ} {d f : KV 3 → MF}

lemma playing_fair (hd : Front b T B k d) {v}
    (hv : G.Wx.Fair b.ann (G.Wx.dayScope b.yr T B).toGauge v) :
    Playing a T B (fun t => d (v t)) where
  reg _ _ := (h.scene hd).const _
  move x hx := by
    obtain ⟨p, hp, rfl⟩ := h.good.pocket hx
    exact hd.test (Set.mem_singleton _) (hv.probe_const (h.field_room hp))

lemma playing_disc (hd : Front b T B k d) {v c}
    (hv : Arc v) (m : Set.MapsTo v delta (disc k c)) :
    Playing a T B (fun t => d (v t)) where
  reg _ _ := (h.scene hd).const _
  move x _ := by
    have hol := hd.joint.hol (c, x)
    rw [disc_prod] at hol
    exact hol.arc (hv.pair (.const x)) (fun _ i => ⟨m i, mem_disc_self⟩)

variable [Geo.StaffTheory]

lemma symm [SW.Theory] (d f : MF) (x) : (pull a d f x).IsSymm := by
  by_cases hx : x ∈ (w).zone
  · have j : ∀ y ∈ (w).zone, (source a d f y).IsSymm := fun _ hy =>
      let i := (h.gentle hy).gauge
      (Fulcrum.slice_pin i _).1.sub (Fulcrum.slice_impulse i _ _ _).1
    exact (h.symm_along (h.symm_along j) x hx).smul _
  · rw [h.off hx]
    exact Matrix.isSymm_zero

lemma front [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [Geo.Locate]
    [SW.Theory] (hk : 100 * b.d ≤ k)
    (hd : Front b T B k d) (hf : Front b T B k f) :
    Front b T B k (fun v => pull a (d v) (f v)) := by
  have j := h.scene_along (h.scene_along (h.scene_source (h.scene hd) (h.scene hf)))
  -- Spatial width of the masked field.
  have cover_wx : (W).WX (cover a) :=
    h.patches.mpr fun _ hp => h.patch_of_test (h.visor.wx T B h.b_lo) 0 hp
  have wx (v) : (W).WX (pull a (d v) (f v)) :=
    fun _ i => (cover_wx _ i).smul (j.wx v _ i)
  refine ⟨⟨h.lifts_mask j, ?_⟩, ?_, fun v => h.symm (d v) (f v)⟩
  · rintro ⟨c, x⟩
    rw [disc_prod]
    intro r t m
    have i : Set.MapsTo (fun s => (r s).1) delta (disc k c) := fun _ g => (m g).1
    have move := h.arc (h.playing_disc hd t.fst i) (h.playing_disc hf t.fst i)
    have bound : 1.01 * (W).d ≤ k := by
      show 1.01 * (2 * b.d) ≤ k
      zprice [hk, d_pos b]
    refine arc_diag (fun s u => pull a (d (r s).1) (f (r s).1) (r u).2) ?_
      (fun u _ => move.apply (r u).2)
    intro s _
    by_cases hx : x ∈ (w).zone
    · exact (h.full.hol (wx _) hx).arc t.snd (fun _ g => disc_anti bound (m g).2)
    · refine (Arc.const 0).congr fun _ g => (h.off (fun e => hx ?_)).symm
      exact h.full.wide e ((mem_disc.mp (m g).2).sub_symm.mono bound)
  · intro s hs v p hp
    obtain rfl : s = G.Wx.dayScope b.yr T B := hs
    have move := h.arc (h.playing_fair hd hp.fair) (h.playing_fair hf hp.fair)
    refine arc_diag (fun s u => pull a (d (v s)) (f (v s)) (b.ann.pocketChart (p u))) ?_
      (fun u _ => move.apply _)
    intro s _
    by_cases i : p 0 ∈ (w).room
    · have m := hp.move
      rw [h.width_room i] at m
      exact ((wx (v s)) _ (h.patch_box i)).arc ((h.good.hol_chart i).arc hp.arc m)
        (fun _ g => ⟨_, m g, rfl⟩)
    · exact (Arc.const 0).congr fun _ g => (h.off (h.outside hp.zone i (hp.move g))).symm

end Setup

/-!
# Consequences for the soft radial pull

The gain relative to the input is from the principal-symbol cancellation
and the width ratio. At fixed point the normal gauge holds (normal
components pinned for the second radial derivative), and we have
recovered the tested equation.
-/

namespace Setup
local notation "W" => whole a T B

variable {d d' f f' g : MF} {U : Set K4}

omit [Request] [Design] [Forecast] in
lemma vanishing_N (q : Wedge) (j : WideZ U) (e : Set.EqOn d 0 U) : Set.EqOn (q.N d) 0 U := by
  intro x hx
  have i := Filter.eventually_of_mem (mem_nhdsZ.mpr (j.near hx)) e
  exact (difZ_congr i (q.n x)).trans (difZ_const 0 _ _)

variable (h : Setup a T B)
include h

lemma vanishing_along (u : Upper a U) (e : Set.EqOn d 0 (U ∩ (w).zone)) :
    Set.EqOn (along a d) 0 (U ∩ (w).zone) := by
  have g := h.good
  rintro x ⟨hx, i⟩
  obtain ⟨p, hp, rfl⟩ := g.pocket i
  rw [along_eq T B, g.chart_level hp]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rw [boxZ_set_k]
  intro s hs
  obtain ⟨fuz, k⟩ := Window.above hp hs
  rw [g.warp_chart hp k]
  have j : Window.row p s ∈ (w).room := k
  exact e ⟨u.reaches (g.band hp) (g.band j) i (g.zone_of j) rfl fuz hx, g.zone_of j⟩

/-- Causality from above, for regions stable under increasing level
at fixed angle. -/
lemma zero (u : Upper a U) (i : Set.EqOn d 0 U) (j : Set.EqOn f 0 U) :
    Set.EqOn (pull a d f) 0 U := by
  intro x hx
  by_cases hz : x ∈ (w).zone
  · have e : Set.EqOn (source a d f) 0 (U ∩ (w).zone) := by
      intro y hy
      have z := vanishing_N (frame a) u.wide (vanishing_N (frame a) u.wide i) hy.1
      rw [source, Wedge.kernel, z, j hy.1, Pi.zero_apply, map_zero, map_zero, sub_zero]
    have k := h.vanishing_along u (h.vanishing_along u e) ⟨hx, hz⟩
    rw [pull_eq, twice, k, Pi.zero_apply, smul_zero]
  · exact h.off hz

lemma along_sub (e : Set.EqOn g (d - d') (w).zone) :
    Set.EqOn (along a g) (along a d - along a d') (w).zone := by
  intro x hx
  rw [Pi.sub_apply, along_eq T B, along_eq T B, along_eq T B, ← integralZ_sub]
  exact integralZ_congr' (fun _ i => e (h.good.warp_zone (Window.across hx i)))

variable [ArcTheory] [Geo.StaffTheory]

lemma N_sub (i : (W).WX d) (j : (W).WX d') (e : Set.EqOn g (d - d') (w).zone) :
    Set.EqOn ((W).N g) ((W).N d - (W).N d') (w).zone := by
  intro x hx
  have k := h.full
  exact (difZ_congr ((k.eventually hx).mono (fun _ hy => e hy)) _).trans
    ((k.holAt i hx).difZ_sub (k.holAt j hx) _)

lemma sub (hd : Weather b T B d) (hd' : Weather b T B d') :
    pull a (d - d') (f - f') = pull a d f - pull a d' f' := by
  funext x
  rw [Pi.sub_apply]
  by_cases hx : x ∈ (w).zone
  · have e : Set.EqOn (source a (d - d') (f - f')) (source a d f - source a d' f')
          (w).zone := by
      intro y hy
      have i : (W).WX d := h.weather hd
      have j : (W).WX d' := h.weather hd'
      have k := h.N_sub (h.full.wx_N i) (h.full.wx_N j) (h.N_sub i j (Set.eqOn_refl ..)) hy
      change (W).kernel _ _ _ _ = (W).kernel _ _ _ _ - (W).kernel _ _ _ _
      simp only [Wedge.kernel, k, Pi.sub_apply, map_sub]
      exact sub_sub_sub_comm _ _ _ _
    have k := h.along_sub (h.along_sub e) hx
    simp only [pull_eq, twice, k, Pi.sub_apply, smul_sub]
  · rw [h.off hx, h.off hx, h.off hx, sub_zero]

/-!
## The gain

In applying the symbol estimate it's crucial not to estimate the effective
density just by its price: its second derivatives share the principal
radial term. The wedge measures the error in replacing by the radial
symbol at cost 1.57 times the radial width-price, against a gain of
twice that width-price in integration.
-/

variable [Geo.Locate]

omit [Geo.StaffTheory] in
lemma price_along [IntegrationTheory] [GenericAPI.BoundTheory] {d} (hd : Scene a T B d) (v) {p}
    (e : Raw.PriceOn (w).zone p (d v)) :
    Raw.PriceOn (w).zone ((W).d + p) (along a (d v)) := by
  intro x hx
  rw [along_eq T B]
  refine price_integralZ_finite ?_ ((h.radial hd v hx).mono (Window.across hx))
    (fun _ i => e _ (h.good.warp_zone (Window.across hx i)))
  rw [boxZ_mass_k]
  exact (h.mark hx).cost.price.sub h.good.price_u.price

variable [TransferTheory] [FilterTheory] [ElemTheory]

lemma source_reg (hd : Weather b T B d) (hf : Weather b T B f) :
    Scene a T B (fun _ => source a d f) :=
  h.scene_source (h.still hd) (h.still hf)

variable [IntegrationTheory]

section Price
variable [GenericAPI.BoundTheory] {p : ℝ}

lemma via_price (hd : Weather b T B d) (hf : Weather b T B f) {q}
    (fee : p ≤ (W).d + ((W).d + q)) (e : Raw.PriceOn (w).zone q (source a d f)) :
    Price p (pull a d f) := by
  have g := h.source_reg hd hf
  intro x
  by_cases hx : x ∈ (w).zone
  · rw [pull_eq]
    have i := h.price_along (h.scene_along g) 0 (h.price_along g 0 e) x hx
    exact ((h.visor.price x).smul i).mono (by rw [zero_add]; exact fee)
  · rw [h.off hx]
    exact Price.zero

/-- Crude bound without symbol cancellation. -/
lemma price (hd : Weather b T B d) (hf : Weather b T B f)
    (i : Price p d) (j : Price p f) :
    Price (p - 10 * b.d) (pull a d f) := by
  apply h.via_price (q := p - 3 * (W).d) hd hf
  · change _ ≤ 2 * b.d + (2 * b.d + (p - 3 * (2 * b.d)))
    zprice [d_pos b]
  intro x hx
  have s : (W).WX d := h.weather hd
  have k := h.full.price_N (h.full.wx_N s) (fun _ => h.full.price_N s (fun y _ => i y)) hx
  have c := (h.calm (U := (w).zone) Price.zero hx).toGentle
  exact ((c.toPaid.pin k).mono (by zprice [h.full.d_pos])).sub
    ((c.impulse (j x)).mono (by zprice [h.full.d_pos]))

lemma symbol [SW.Theory] {Λ : KC} (l : Price (-(b.d/10000)) Λ)
    (hd : Weather b T B d) (hf : Weather b T B f)
    (i : Price p d) (j : Raw.PriceOn (w).zone p (f - Raw.L Λ (backdrop b) d)) :
    Price (p + b.d/2) (pull a d f) := by
  apply h.via_price (q := p - 1.57 * (W).d) hd hf
  · change _ ≤ 2 * b.d + (2 * b.d + (p - 1.57 * (2 * b.d)))
    zprice [d_pos b]
  intro x hx
  have c : (W).Calm Λ (backdrop b) x := h.calm l hx
  have k := h.full.symbol_gain (h.weather hd) (fun _ _ => hd.symm _)
    (fun y _ => i y) hx c
  have t := k.sub ((c.toGentle.impulse (j x hx)).mono (by zprice [h.full.d_pos]))
  rw [Wedge.kernel, Pi.sub_apply, map_sub, sub_sub_sub_cancel_right] at t
  exact t

end Price

/-- At fixed point we have both the gauge on the normal components
and the equation on the tangential ones. Indeed the normal second
derivative is the integrand here, and we have the algebraic fixed
point identity at the chosen point. -/
lemma fixed [SW.Theory] (i : WideZ (fund a)) (hd : Weather b T B d)
    (hf : Weather b T B f) (e : d = pull a d f) (x) (hx : x ∈ fund a) :
    Normal a d x ∧ ((frame a).ful x).test (f x) = 0 := by
  have g := h.source_reg hd hf
  have k : Set.EqOn ((W).N d) (along a (source a d f)) (fund a) := by
    intro y hy
    refine (difZ_congr ?_ _).trans (h.dif_along (h.scene_along g) 0 (h.fund_sub hy))
    filter_upwards [mem_nhdsZ.mpr (i.near hy)] with z hz
    refine (congrFun e z).trans ?_
    rw [pull_eq, h.visor.one z hz, one_smul]
  have xz := h.fund_sub hx
  have j : (W).N ((W).N d) x = source a d f x :=
    (difZ_congr (Filter.eventually_of_mem (mem_nhdsZ.mpr (i.near hx)) k) _).trans
      (h.dif_along g 0 xz)
  exact (h.gentle xz).toRight.fixed j

end Setup

/-!
## Symmetries
-/

namespace Setup
local notation "W" => whole a T B
open Rotate
open scoped ComplexConjugate

/-- How the corridor data transform under an isometry. -/
structure Spin (a : Atlas b) (T B : ℝ) (i : Iso) : Prop where
  mask (x) : cover a (i.pos x) = cover a x
  level (x) : b.ann.level (i.pos x) = b.ann.level x
  warp {x s} : x ∈ (window a T B).zone → s ∈ (window a T B).levels →
    (window a T B).warp (i.pos x) s = i.pos ((window a T B).warp x s)
  n {x} : x ∈ (window a T B).zone → (frame a).n (i.pos x) = i.m *ᵥ (frame a).n x
  c {x} : x ∈ (window a T B).zone → (frame a).c (i.pos x) = i.m *ᵥ (frame a).c x
  metric {x} : x ∈ (window a T B).zone → backdrop b (i.pos x) = i.mat (backdrop b x)

variable {i : Iso} {x : K4}

lemma Spin.zone (g : Spin a T B i) : i.pos x ∈ (w).zone ↔ x ∈ (w).zone := by
  show b.ann.level (i.pos x) ∈ (w).levels ↔ _
  rw [g.level]
  rfl

lemma Spin.turn (g : Spin a T B i) (hx : x ∈ (w).zone) :
    ((frame a).ful x).Turn ((frame a).ful (i.pos x)) i.mc := by
  have cast (u v : K4) (e : v = i.m *ᵥ u) :
      i.mc *ᵥ (fun j => KC.ofK (u j)) = (fun j => KC.ofK (v j)) := by
    rw [e]
    exact (funext ((algebraMap K KC).map_mulVec i.m u)).symm
  exact ⟨i.orth_mc, cast _ _ (g.c hx), cast _ _ (g.n hx)⟩

lemma Spin.volume (g : Spin a T B i) (hx : x ∈ (w).zone) :
    Raw.vol (backdrop b) (i.pos x) = Raw.vol (backdrop b) x := by
  unfold Raw.vol
  rw [g.metric hx, Iso.mat, Matrix.det_mul, Matrix.det_mul,
    mul_comm i.mc.det, mul_assoc, ← Matrix.det_mul, i.orth_mc', Matrix.det_one, mul_one]

variable (h : Setup a T B)
include h

lemma spin [ArcTheory] (t z) : Spin a T B (Iso.az t z) := by
  have g := h.good
  have r : Window.Move (fun _ _ => True) (Iso.az 0 z) 0 := .inl ⟨rfl, z, rfl⟩
  have s : Window.Move (fun _ _ => True) (Iso.az t 0) 0 := .inr ⟨t, rfl, trivial⟩
  have k {x} (hx : x ∈ (w).zone) := (g.move_zone r).mpr hx
  have e := Iso.az_add 0 z t 0
  rw [zero_add, add_zero] at e
  exact {
    mask x := by rw [Iso.pos_az_eq]; exact h.visor.period t z x
    level x := by
      rw [e, Iso.pos_trans]
      exact (g.move_level s).trans (g.move_level r)
    warp := by
      intro x v hx hv
      rw [e, Iso.pos_trans, Iso.pos_trans, g.move_warp s (k hx) hv, g.move_warp r hx hv]
    n := by
      intro x hx
      rw [e, Iso.pos_trans, Iso.m_trans]
      change (w).n _ = _
      rw [g.move_n s (k hx), g.move_n r hx, Matrix.mulVec_mulVec]
      rfl
    c := by
      intro x hx
      rw [e, Iso.pos_trans, Iso.m_trans]
      change (w).conormal _ = _
      rw [g.move_c s (k hx), g.move_c r hx, Matrix.mulVec_mulVec]
      rfl
    metric := by
      intro x hx
      have rot := k hx
      rw [Iso.pos_az_rot] at rot
      have cart : (w).b.gCart ((Iso.az t z).pos x) =
          (Iso.az t z).m * (w).b.gCart x * (Iso.az t z).mᵀ := by
        rw [Iso.pos_az_eq, Iso.m_az, Iso.azMat_eq_rotM,
          (g.regular.toric (g.tube rot)).time]
        exact (g.regular.toric (g.tube hx)).axial z
      change (algebraMap K KC).mapMatrix ((w).b.gCart _) = _
      rw [cart, map_mul, map_mul]
      rfl
  }

omit h [Request] [Design] [Forecast] in
lemma scalar_comm (φ : Map) (L : KM → KM)
    (e : ∀ f, (L f).map conj = L (f.map conj)) (f) :
    (L f).map φ.scalar = L (f.map φ.scalar) := by
  cases s : φ.star
  · have j (d : KM) : d.map φ.scalar = d := Matrix.ext fun _ _ => by
      rw [Matrix.map_apply, Map.scalar_apply, s]
      rfl
    rw [j, j]
  · have j (d : KM) : d.map φ.scalar = d.map conj := Matrix.ext fun _ _ => by
      rw [Matrix.map_apply, Map.scalar_apply, s]
      rfl
    rw [j, j, e]

omit h [Request] [Design] [Forecast] in
lemma real (q : Wedge) (x) : (q.ful x).Real :=
  ⟨fun _ => KC.conj_ofK _, fun _ => KC.conj_ofK _⟩

variable {φ : Map} (s : Spin a T B φ.iso)
include s

omit h in
lemma match_pin (hx : x ∈ (w).zone) (f) :
    φ.mat (((frame a).ful x).pin f) = ((frame a).ful (φ.iso.pos x)).pin (φ.mat f) := by
  rw [Map.mat_apply, Map.mat_apply, scalar_comm φ _ (real _ _).pin]
  exact (s.turn hx).pin _

lemma match_impulse (hx : x ∈ (w).zone) (f) :
    φ.mat (((frame a).ful x).impulse (backdrop b x) (Raw.vol (backdrop b) x) f) =
      ((frame a).ful (φ.iso.pos x)).impulse (backdrop b (φ.iso.pos x))
        (Raw.vol (backdrop b) (φ.iso.pos x)) (φ.mat f) := by
  rw [s.volume hx, s.metric hx, Map.mat_apply, Map.mat_apply, scalar_comm]
  · exact (s.turn hx).impulse _ _ _
  · have g : (backdrop b x).map conj = backdrop b x :=
      Matrix.ext fun _ _ => KC.conj_ofK _
    have r : conj (factor a x) = factor a x := by rw [h.weight hx]; exact KC.conj_ofK _
    exact (real _ _).seesaw g r

variable {d f d' f' : MF}

lemma match_along (j : FieldMatch φ (w).zone d d') :
    FieldMatch φ (w).zone (along a d) (along a d') := by
  intro x hx
  have e : (w).b.level (φ.iso.pos x) = _ := s.level x
  rw [along_eq T B, along_eq T B, e]
  symm
  refine (map_integralZ _ _ φ.mat.toLinearMap).trans (integralZ_congr' ?_)
  intro u i
  have k := Window.across hx i
  change φ.mat _ = d' ((w).warp _ _)
  rw [s.warp hx k]
  exact (j (h.good.warp_zone k)).symm

variable [ArcTheory] [Geo.StaffTheory]

lemma match_N (hd : (W).WX d) (hd' : (W).WX d') (j : FieldMatch φ (w).zone d d') :
    FieldMatch φ (w).zone ((W).N d) ((W).N d') := by
  intro x hx
  have e := (Window.pos_dif φ.iso x ((frame a).n x)).comp
    (h.full.holAt hd' (s.zone.mpr hx))
  rw [← s.n hx] at e
  exact (e.congr ((h.full.eventually hx).mono (fun _ i => j i))).uniq
    (((h.full.holAt hd hx).hasDifZ _).linear φ.mat.toLinearMap)

lemma match_global (hd : Weather b T B d) (hd' : Weather b T B d')
    (j : FieldMatch φ Set.univ d d') (k : FieldMatch φ Set.univ f f') :
    FieldMatch φ Set.univ (pull a d f) (pull a d' f') := by
  have u : (W).WX d := h.weather hd
  have v : (W).WX d' := h.weather hd'
  have t := h.match_N s (h.full.wx_N u) (h.full.wx_N v) (h.match_N s u v (fun _ _ => j trivial))
  have m : FieldMatch φ (w).zone (source a d f) (source a d' f') := by
    intro x hx
    unfold source Wedge.kernel
    have e : (frame a).N ((frame a).N d') (φ.iso.pos x) =
        φ.mat ((frame a).N ((frame a).N d) x) := t hx
    rw [map_sub, match_pin s hx, h.match_impulse s hx, e, k trivial]
  intro x _
  by_cases hx : x ∈ (w).zone
  · rw [pull_eq, pull_eq, s.mask, map_smul, twice, twice, h.match_along s (h.match_along s m) hx]
  · rw [h.off hx, h.off (s.zone.not.mpr hx), map_zero]

end Setup

theorem Setup.lesson [ArcTheory] [Geo.StaffTheory] [Geo.Locate] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [GenericAPI.BoundTheory] [SW.Theory]
    (h : Setup a T B) : Lesson a T B where
  window := h.good
  sector := h.sector
  cover := h.visor
  wx := h.front
  sub i _ j _ := h.sub i j
  price := h.price
  symbol := h.symbol
  arc i j k :=
    h.arc ⟨fun _ e => h.still (k _ e).1, fun x _ => i.apply x⟩
      ⟨fun _ e => h.still (k _ e).2.1, fun x _ => j.apply x⟩
  zero_on _ _ := h.zero
  match_global i _ j _ u v e :=
    let ⟨_, _, E⟩ := e
    h.match_global (E.symm ▸ h.spin _ _) i j u v
  fixed := h.fixed

omit [Zoom] in
public theorem pinTheory [ArcTheory] [Geo.StaffTheory] [Geo.Locate] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [GenericAPI.BoundTheory] [SW.Theory] :
    PinTheory := by
  constructor
  intro _ b a T B h t₁ b₁ t₂ b₂
  refine Setup.lesson ⟨h, t₁, b₁, t₂, b₂, ?_⟩
  obtain ⟨f, l, o, z⟩ := h.radial_cover
  exact Classical.epsilon_spec
    (show ∃ f, Visor a f from ⟨f, l.wx, l.wide, l.period, l.price, o, z⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Pin.pinTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin
