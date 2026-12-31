module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radial geometry for conormal apertures

Provider for `SpoolTheory`. Geometry of the apertures, stability of
halos under conormal increments. Tangential test by precomposition;
stability of radial integration paths by a no-cancellation argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SpoolProof

set_option autoImplicit false

section

open ZoomCalc AxK Set
open scoped FastAdd FastOrder

section
variable [Zoom]

/-! ## Radial identities -/

variable {p q r f : ℝ} {x y : KV 4} {t : K}
  {S : Set (KV 4)} {b : Ticks K} {e : K}

theorem srad_pos_of_exact (h : ExactPrice 0 (srad x)) : 0 < srad x :=
  lt_of_le_of_ne (K.sqrt_nonneg _) (Ne.symm h.ne_zero)

noncomputable abbrev base : Mesh (KV 4) :=
  Mesh.disc 0 {x | ExactPrice 0 (srad x)}

section
variable [AxK.Theory]

theorem z_price_sub (h : Price p (y-x)) : Price p (z y - z x) := by
  rw [z,z,sub_sub_sub_cancel_left]
  exact (price_srad_sub h).sub_symm

theorem exists_z (ht : t < K.pi/2) : ∃ x, z x = t := by
  let q : KV 4 := vec4 0 0 (K.pi/2-t) 0
  have hq : q ∈ polarDom :=
    ⟨sub_pos.mpr ht, show |(0:K)| < _ by rw [abs_zero]; exact half_pos K.pi_pos⟩
  refine ⟨polar q, ?_⟩
  rw [z, srad_polar hq]
  exact sub_sub_cancel _ _

omit [AxK.Theory] in
theorem ksp_set (hx : 0 < srad x) (t) : ksp (setZ t x) = (K.pi/2 - t) • sdir x := by
  have h : srad x • sdir x = ksp x := smul_inv_smul₀ hx.ne' _
  rw [setZ,ksp_add,ksp_smul,dr,ksp_ktx,← sdir,← h,← add_smul, z,
    ← add_sub_assoc,add_sub_cancel]

theorem srad_set (hx : 0 < srad x) (ht : t < K.pi/2) :
    srad (setZ t x) = K.pi/2 - t := by
  have h : sdir x ⬝ᵥ sdir x = 1 := by
    simpa only [dr, ktx_dotProduct, zero_mul, zero_add, sdir] using dr_dot_self hx
  rw [srad,ksp_set hx,smul_dotProduct,dotProduct_smul,h,smul_eq_mul,smul_eq_mul,
    mul_one,← sq]
  exact K.sqrt_sq (sub_pos.mpr ht).le

theorem z_setZ (hx : 0 < srad x) (ht : t < K.pi/2) : z (setZ t x) = t := by
  rw [z,srad_set hx ht,sub_sub_cancel]

theorem dr_setZ (hx : 0 < srad x) (ht : t < K.pi/2) : dr (setZ t x) = dr x := by
  rw [dr,srad_set hx ht,ksp_set hx,inv_smul_smul₀ (sub_pos.mpr ht).ne']
  rfl

theorem fringe_srad : Fringe base.pad 0 srad :=
  .mesh (lifts_srad .id) (fun _ hx => ExactPrice.price hx)
    (fun _ hx => hol_srad (ExactPrice.low hx))

theorem fringe_dr : Fringe base.pad 0 dr :=
  .mesh ⟨_,model_dr.mono (fun _ => srad_pos_of_exact)⟩
    (fun x _ => price_dr x) (fun _ hx => hol_dr (ExactPrice.low hx))

end

theorem z_high [AxK.Theory] (h : High p (y-x)) : High p (z y - z x) :=
  let ⟨_,d,w⟩ := h
  (z_price_sub w).high d

theorem omega_lower (hx : 0 ≤ z x) : z x / 2 ≤ omega x := by
  have aux (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ Real.pi / 2) : a/2 ≤ Real.sin a := by
    have d : 1/2 ≤ 2 / Real.pi :=
      (div_le_div_iff₀ zero_lt_two Real.pi_pos).mpr (by
        rw [one_mul]; exact Real.pi_le_four.trans (by norm_num))
    rw [div_eq_inv_mul, ← one_div]
    exact (mul_le_mul_of_nonneg_right d ha).trans (Real.mul_le_sin ha hb)
  have hi : z x ≤ K.pi/2 := sub_le_self _ (K.sqrt_nonneg _)
  have hc := ((Reads.rep (z x)).max .zero).min
    (Reads.pi_const.div (.ofNat 2) two_ne_zero)
  rw [max_eq_left hx, min_eq_left hi] at hc
  rw [omega_eq]
  exact (hc.div (.ofNat 2) two_ne_zero).le hc.sin (.of_forall
    (aux _ (le_min (le_max_right ..) (half_pos Real.pi_pos).le) (min_le_right ..)))

/-! ## Hood equivalence and saturation -/

theorem cozy [AxK.Theory] (rate : r ≤ f)
    (sat : (Mesh.cord r f S).Sat S) : (Mesh.cord r f S).Cozy where
  sub hx _ hy := (sat hx hy).mpr hx
  eq {x y} _ h := by
    obtain ⟨q,a⟩ := exists_exact_cordDepth f x
    have b := cord_exact h a
    obtain ⟨d,l⟩ := (cord_mem_iff a).mp h
    refine Set.ext fun u => ?_
    rw [cord_mem_iff b, cord_mem_iff a]
    exact ⟨fun i => ⟨i.1.sub_trans d,i.2.sub_trans l⟩,
      fun i => ⟨i.1.sub_trans d.sub_symm,i.2.sub_trans l.sub_symm⟩⟩
  disc _ _ h := cord_mem (low_cordDepth _ _) ((mem_disc.mp h).mono rate) (z_high h)

-- A threshold priced at the final width can test either the position
-- or its negative; order modulo the halo is invariant. Indeed one can
-- coarsen the halo price to the actual depth: if that is strictly cheaper,
-- the position and threshold are separated even at that coarser scale.

theorem coarse {a c} (s : |a| = |z x|) (d : ExactPrice q (cordDepth f x))
    (pc : Price f c) : Haze f a c ↔ Haze q a c := by
  rcases (price_cordDepth.mp d.price).2.eq_or_lt with h|h
  · rw [h]
  refine ⟨fun i => i.mono h.le,fun i => .inl (i.le ?_)⟩
  intro j
  have ha : High q a := by simpa only [sub_add_cancel] using j.add (pc.high h)
  exact d.low (show High q (|z x| + mon f) by
    rw [← s]; exact ha.abs.add ((Price.mon _).high h))

theorem coarse' {c} (d : ExactPrice q (cordDepth f x)) (pc : Price f c) :
    Haze f c (z x) ↔ Haze q c (z x) := by
  have n (t) : Haze t c (z x) ↔ Haze t (-(z x)) (-c) :=
    ⟨fun i => i.neg,fun i => by simpa only [neg_neg] using i.neg⟩
  rw [n, n, coarse (abs_neg _) d pc.neg]

theorem stable {c} (h : y ∈ (Mesh.cord r f S).hood x) (pc : Price f c) :
    Haze f (z y) c ↔ Haze f (z x) c := by
  obtain ⟨_,d⟩ := exists_exact_cordDepth f x
  rw [coarse rfl (cord_exact h d) pc, coarse rfl d pc]
  have m := cord_high h d.price
  exact ⟨Haze.trans (.inr m.sub_symm), Haze.trans (.inr m)⟩

theorem stable' {c} (h : y ∈ (Mesh.cord r f S).hood x) (pc : Price f c) :
    Haze f c (z y) ↔ Haze f c (z x) := by
  obtain ⟨_,d⟩ := exists_exact_cordDepth f x
  rw [coarse' (cord_exact h d) pc, coarse' d pc]
  have m := cord_high h d.price
  exact ⟨fun i => i.trans (.inr m), fun i => i.trans (.inr m.sub_symm)⟩

theorem width {a} (pa : Price 0 a) : Price f (a * mon f) :=
  (pa.mul (Price.mon _)).mono (zero_add _).ge

theorem sat_yard : (Mesh.cord r f S).Sat (YardAt f) := by
  intro _ _ _ h
  have p := width (f := f) (Price.ofNat 8)
  rw [yard_haze, yard_haze]
  exact and_congr (stable' h p.neg) (stable h p)

theorem sat_foam {a} (pa : Price 0 a) : (Mesh.wall r S).Sat (Foam a) := by
  intro _ _ _ h
  rw [foam_haze, foam_haze]
  exact stable h (width pa)

theorem srad_high [AxK.Theory] (h : High p (y-x)) : High p (srad y - srad x) := by
  simpa only [z, sub_sub_sub_cancel_left] using (z_high h).sub_symm

theorem half_low : Low 0 (1/2 : K) := by
  simpa only [map_div₀, map_one, map_ofNat] using
    (ExactPrice.real (by norm_num : (1/2 : ℝ) ≠ 0)).low

theorem haze_lt_left {a b c : K} (h : Haze p b c) (ha : a < b) (l : Low p (b-a)) : a < c :=
  neg_lt_neg_iff.mp (h.neg.lt (neg_lt_neg ha) (by rwa [neg_sub_neg]))

theorem low_touch {a b} (h : Haze p a b) (ha : 0 < a) (l : Low p a) : Low p b := by
  intro d
  have k : Haze p a 0 := h.trans (.inr (by rwa [sub_zero]))
  exact ha.not_ge (k.le (by rwa [sub_zero]))

theorem low_of_le {a b : K} (l : Low p a) (ha : 0 < a) (h : a ≤ b) : Low p b :=
  low_touch (.inl h) ha l

section Ice
variable [AxK.Theory] (bG : b.Good) (bF : b.Frugal 0) (he : e ∈ Icc (-1) 1)
include bG bF he

theorem sat_ice (hr : 0 ≤ r) : (Mesh.wall r S).Sat (b.Ice e) := by
  intro _ _ _ h
  rw [ice_haze bG bF he, ice_haze bG bF he]
  have m := srad_high (h.1.mono hr)
  exact and_congr ⟨fun i => i.trans (.inr m), fun i => i.trans (.inr m.sub_symm)⟩
    (stable' h (width (.ofNat _)).neg)

theorem sat_sea (hr : 0 ≤ r) : (Mesh.wall r S).Sat (b.Sea e) := by
  intro _ _ hx h
  rw [sea_haze, sea_haze]
  have p : Price 0 (1/8 : K) := by
    simpa only [map_div₀, map_one, map_ofNat] using Price.real (1/8)
  exact and_congr (sat_ice bG bF he hr hx h) (stable' h (width p))

omit [AxK.Theory] in
theorem exact_ice (hx : x ∈ b.Ice e) : ExactPrice 0 (srad x) := by
  have g : Haze 0 b.m (srad x) :=
    Haze.trans (.inl (laneLow_mem bG he).1) ((ice_haze bG bF he).mp hx).1
  exact ⟨(Price.ofNat 3).of_abs_le (by
    rw [abs_of_nonneg (show 0 ≤ srad x from K.sqrt_nonneg _)]
    exact (srad_ice_le hx).trans (le_abs_self _)),
    low_touch g bG.m_pos (exact_lane_m bG bF).low⟩

theorem ice_disc_dom (hx : x ∈ b.Ice e) {d} (hd : d ≤ 1) :
    disc 0 x ⊆ b.Dom d := by
  obtain ⟨lo,w⟩ := (ice_haze bG bF he).mp hx
  intro y hy
  constructor
  · let j := d/2 - 2
    have hj : (1/2 : K) ≤ e - j :=
      le_trans (by norm_num) (sub_le_sub he.1 (sub_le_sub_right
        (div_le_div_of_nonneg_right hd zero_le_two) 2))
    have hhalf : (0:K) < 1/2 := by norm_num
    have hprice := (low_of_le half_low hhalf hj).mul (exact_lane_gap bG bF).low
    rw [← laneLow_sub, zero_add] at hprice
    have lt := haze_lt_left (lo.trans (.inr (srad_high hy).sub_symm))
      (laneLow_lt bG (sub_pos.mp (hhalf.trans_le hj))) hprice
    have ej : 10 + j = 8 + d/2 := by
      rw [show j = d/2 - 2 from rfl, sub_eq_add_neg, add_comm _ (-2), ← add_assoc]
      norm_num
    rw [Ticks.laneLow, ej] at lt
    exact lt.le
  · have w' : Haze 0 0 (z y) := by
      refine Haze.trans ?_ ((w.mono wallFee_pos.le).trans (.inr (z_high hy).sub_symm))
      exact .inr (by
        rw [zero_sub, neg_neg]
        exact (width (.ofNat _)).high wallFee_pos)
    have k := haze_lt_left w' (neg_neg_of_pos bG.halo_pos)
      (by rw [zero_sub, neg_neg]; exact (exact_lane_halo bG bF).low)
    have g : 1 ≤ 2-d := le_trans (by norm_num) (sub_le_sub_left hd 2)
    calc
      srad y ≤ K.pi/2 + b.halo := by
        rw [← sub_neg_eq_add]
        exact (lt_sub_comm.mp k).le
      _ ≤ _ := add_le_add_right (le_mul_of_one_le_left bG.halo_pos.le g) _

end Ice

/-! ## Belt verification -/

def Filled (S : Set (KV 4)) : Prop :=
  ∀ ⦃x y w⦄, x ∈ S → y ∈ S → z x ≤ z w → z w ≤ z y → w ∈ S

theorem belt [AxK.Theory] (hr : r ∈ Icc 0 f) (s : (Mesh.cord r f S).Sat S)
    (d : ∀ x ∈ S, ExactPrice 0 (srad x))
    (lo : ∀ x ∈ S, -(10 * mon f) ≤ z x) (fill : Filled S) : Belt r f S where
  rate := hr
  cozy := cozy hr.2 s
  exact_srad := d _
  lower := lo _
  fill {x y t} hx hy ht := by
    have k : ∀ w ∈ S, z w < K.pi/2 :=
      fun _ hw => sub_lt_self _ (srad_pos_of_exact (d _ hw))
    have h : z (setZ t x) ∈ uIcc (z x) (z y) := by
      rwa [z_setZ (srad_pos_of_exact (d x hx))
        (ht.2.trans_lt (max_lt (k x hx) (k y hy)))]
    rcases mem_uIcc.mp h with a|a
    · exact fill hx hy a.1 a.2
    · exact fill hy hx a.1 a.2

theorem yard_lower (hx : x ∈ YardAt f) : -(10 * mon f) ≤ z x :=
  (abs_le.mp ((yard_bound hx).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le))).1

theorem anchor_yard [AxK.Theory] (hf : 0 < f) {a : K} (ha : |a| ≤ 8) :
    a * mon f ∈ z '' YardAt f := by
  have p : Price 0 a := (Price.ofNat 8).of_abs_le (ha.trans (le_abs_self _))
  have t := ((width p).high hf).abs_lt_mon
  rw [mon_zero] at t
  obtain ⟨x,h⟩ := exists_z ((abs_lt.mp t).2.trans_le piHalf_mem.1)
  refine ⟨x,mem_yard ?_,h⟩
  rw [h,abs_mul,abs_of_pos (mon_pos _)]
  exact mul_le_mul_of_nonneg_right ha (mon_pos _).le

theorem belt_yard [AxK.Theory] (hf : 0 < f) (hr : r ∈ Icc 0 f) :
    Belt r f (YardAt f) := by
  refine belt hr sat_yard ?_ (fun _ => yard_lower) ?_
  · intro x hx
    obtain ⟨lo,hi⟩ := srad_yard hf hx
    have h : (0:K) < 1/2 := by norm_num
    exact ⟨(Price.ofNat 3).of_abs_le (by
      rw [abs_of_pos (h.trans_le lo)]
      exact hi.trans (le_abs_self _)),
      low_of_le half_low h lo⟩
  · exact fun _ _ _ hx hy lo hi => yard_haze.mpr
      ⟨(yard_haze.mp hx).1.trans (.inl lo), Haze.trans (.inl hi) (yard_haze.mp hy).2⟩

theorem ice_lower (hx : x ∈ b.Ice e) : -(10 * wallUnit) ≤ z x := by
  rcases hx with ⟨_,_,_,hi⟩|h
  · exact le_trans (neg_nonpos.mpr (mul_nonneg (by norm_num) wallUnit_pos.le))
      (sub_nonneg.mpr hi)
  · exact yard_lower h

section
variable (bG : b.Good) (bF : b.Frugal 0) (he : e ∈ Icc (-1) 1)
include bG bF he

theorem filled_ice : Filled (b.Ice e) :=
  fun _ _ _ hx hy lo hi => (ice_haze bG bF he).mpr
    ⟨((ice_haze bG bF he).mp hy).1.trans (.inl ((sub_le_sub_iff_left _).mp hi)),
      ((ice_haze bG bF he).mp hx).2.trans (.inl lo)⟩

variable [AxK.Theory] (hr : r ∈ Icc 0 wallFee)
include hr

theorem belt_ice : Belt r wallFee (b.Ice e) :=
  belt hr (sat_ice bG bF he hr.1) (fun _ => exact_ice bG bF he)
    (fun _ => ice_lower) (filled_ice bG bF he)

theorem belt_sea : Belt r wallFee (b.Sea e) :=
  belt hr (sat_sea bG bF he hr.1) (fun _ hx => exact_ice bG bF he hx.1)
    (fun _ hx => ice_lower hx.1)
    (fun _ _ _ hx hy lo hi => sea_haze.mpr
      ⟨filled_ice bG bF he hx.1 hy.1 lo hi,(sea_haze.mp hx).2.trans (.inl lo)⟩)

end

theorem locked_z_sea : (Mesh.wall r (b.Sea e)).pad.Locked wallFee z := by
  intro g hg
  have hx : g 0 ∈ b.Sea e := hg.zero
  obtain ⟨q,d⟩ := exists_exact (sea_pos hx).ne'
  have hq : q ≤ wallFee := by
    have k : Low 0 (1/8 : K) := by
      simpa only [map_div₀, map_one, map_ofNat] using
        (ExactPrice.real (by norm_num : (1/8 : ℝ) ≠ 0)).low
    exact d.price.le (low_touch (sea_haze.mp hx).2 (mul_pos (by norm_num) wallUnit_pos)
      (by simpa only [zero_add] using k.mul wallUnit_exact.low))
  refine ⟨q,hq,fun t ht => ?_⟩
  have m := cord_high (hg.plot.2 ht) (price_cordDepth.mpr ⟨d.price,hq⟩)
  simpa only [add_sub_cancel] using d.add m

theorem locked_omega_sea : (Mesh.wall r (b.Sea e)).pad.Locked wallFee omega := by
  intro g hg
  obtain ⟨q,hq,d⟩ := locked_z_sea hg
  refine ⟨q,hq,fun t ht => ?_⟩
  have h := d t ht
  have hz := sea_pos (hg.maps ht)
  constructor
  · rw [omega_eq]
    simpa only [K.sin_zero, sub_zero] using (h.price.sub Price.zero).sin_sub
  · refine low_of_le ?_ (half_pos hz) (omega_lower hz.le)
    simpa only [sub_zero] using h.low.div (.ofNat 2) two_ne_zero

/-! ## Sweeps on a punctured space -/

theorem cozy_base [AxK.Theory] : base.Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => by
    simpa only [add_sub_cancel, mem_ofPred_eq] using ExactPrice.add hx (srad_high hy)

theorem fringe_z [AxK.Theory] : Fringe base.pad 0 z :=
  let p : Price 0 (K.pi / 2) := Price.ofNat 2 |>.of_abs_le (by
    rw [abs_of_pos (zero_lt_one.trans_le piHalf_mem.1)]
    exact piHalf_mem.2.trans (le_abs_self _))
  (Fringe.const p).sub fringe_srad

variable {c : K}

theorem fringe_offset [AxK.Theory] (pc : Price 0 c) (pt : Price 0 t) :
    Fringe base.pad 0 (fun x => (z x - mixZ c t (z x)) • dr x) :=
  (Fringe.smul (fringe_z.sub ((Fringe.const pc).add
    (((Fringe.const pt).mul (fringe_z.sub (.const pc))).mono (zero_add _).ge)))
    fringe_dr).mono (zero_add _).ge

theorem high_sweep [AxK.Theory] [ArcTheory] (pc : Price 0 c) (pt : Price 0 t) (hr : 0 ≤ r)
    (hx : x ∈ base.s) (hy : High r (y-x)) :
    High r (sweep c t y - sweep c t x) := by
  have F := fringe_offset pc pt
  have h : Hol _ (disc 0 x) := F.hol cozy_base hx
  rw [sweep,sweep,setZ,setZ,add_sub_add_comm]
  exact hy.add ((h.high_sub_disc (fun _ ha => F.price (cozy_base.sub hx ha))
    (hy.mono hr) mem_disc_self hy).mono (by rw [sub_zero, zero_add]))

/-! ## Tangential cost

Precompose with projection back to fixed depth. Any radial restriction
on the neighborhood is respected automatically, while the test disc
for the composite is of tangential size. We do not need full
rectification by charts. -/

section
variable [AxK.Theory] [ArcTheory]

theorem tangent_deriv (hx : x ∈ base.s) (v) :
    HasDifZ (setZ (z x)) x v (tangent x v) := by
  have hr := (fringe_srad.holAt cozy_base hx).hasDifZ v
  rw [difZ_srad (srad_pos_of_exact hx)] at hr
  have hz : HasDifZ z x v (-(dr x ⬝ᵥ v)) := by
    rw [← zero_sub]; exact (HasDifZ.const _).sub hr
  have hd := (fringe_dr.holAt cozy_base hx).hasDifZ v
  have h := HasDifZ.id.add ((hz.sub (.const (z x))).smul hd)
  rw [sub_zero,neg_smul,sub_self,zero_smul,add_zero,← sub_eq_add_neg] at h
  exact h

theorem projection (hr : 0 ≤ r) (hx : x ∈ base.s) :
    MapsTo (setZ (z x)) (disc r x) ((Mesh.cord r f S).hood x) := by
  intro y hy
  have h := high_sweep (fringe_z.price hx) Price.zero hr hx hy
  rw [sweep_zero, sweep_zero, setZ_self] at h
  have hy' := cozy_base.sub hx ((mem_disc.mp hy).mono hr)
  refine ⟨h,?_⟩
  rw [z_setZ (t := z x) (srad_pos_of_exact hy') (sub_lt_self _ (srad_pos_of_exact hx)),
    sub_self,zero_div]
  exact High.zero

theorem tangent_price (belt : Belt r f S)
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {g : KV 4 → B} {v} (hx : x ∈ S) (hol : Hol g ((Mesh.cord r f S).hood x))
    (hp : ∀ y ∈ (Mesh.cord r f S).hood x, Price p (g y)) (hv : Price q v) :
    Price (p+q-r) (difZ g x (tangent x v)) := by
  have a := belt.exact_srad hx
  have k : Hol (setZ (z x)) (disc 0 x) := Hol.id.add
    (((fringe_z.hol cozy_base a).sub (.const (z x))).smul (fringe_dr.hol cozy_base a))
  have m := projection (f := f) (S := S) belt.rate.1 a
  have d := (hol.comp (k.mono (fun _ hy => (mem_disc.mp hy).mono belt.rate.1)) m).price_difZ_disc
    (fun _ hy => hp _ (m hy)) mem_disc_self hv
  have hg : HolAt g (setZ (z x) x) := by
    rw [setZ_self]
    exact ⟨_,hol.mono (belt.cozy.disc hx)⟩
  rwa [((tangent_deriv a v).comp hg).difZ, setZ_self] at d

end

/-! ## Sweeping a conormal hood

After shifting up the depth coordinate by ten widths, we interpolate
between nonnegative heights. Thus t times the source height costs no
more than the destination height (no cancellation). In particular t
times the source cord depth costs no more than the destination depth.
This is precisely the stability needed for sweeping the relative z
constraint of a hood. -/

section

theorem t_price (ht : t ∈ Icc 0 1) : Price 0 t :=
  Price.one.of_abs_le (by rw [abs_one,abs_of_nonneg ht.1]; exact ht.2)

theorem mix_depth (hc : -(10 * mon f) ≤ c) (hx : -(10 * mon f) ≤ z x)
    (ht : t ∈ Icc 0 1) (hf : p ≤ f) (h : Price p (mixZ c t (z x))) :
    Price p (t * cordDepth f x) := by
  let d := 10 * mon f
  have pd : Price p d := (width (.ofNat _)).mono hf
  have k : Price p (t * (z x + d)) := by
    apply (h.add pd).of_abs_le
    rw [abs_of_nonneg (mul_nonneg ht.1 (neg_le_iff_add_nonneg.mp hx))]
    apply le_trans _ (le_abs_self _)
    rw [show mixZ c t (z x) + d = (c+d) + t * ((z x+d)-(c+d)) by
      rw [mixZ,add_sub_add_right_eq_sub,add_right_comm]]
    rw [mul_sub]
    have l : t * (c+d) ≤ c+d :=
      mul_le_of_le_one_left (neg_le_iff_add_nonneg.mp hc) ht.2
    rw [← add_sub_assoc, le_sub_iff_add_le']
    exact add_le_add_left l _
  have j := (k.sub (((t_price ht).mul pd).mono (zero_add _).ge)).abs
  rw [mul_add, add_sub_cancel_right, abs_mul, abs_of_nonneg ht.1] at j
  rw [cordDepth, mul_add]
  exact j.add (((t_price ht).mul (Price.mon _)).mono (by rwa [zero_add]))

variable [AxK.Theory]

theorem sweep_ok (belt : Belt r f S) (hc : c ∈ z '' S)
    (ht : t ∈ Icc 0 1) (hx : x ∈ S) :
    sweep c t x ∈ S ∧ z (sweep c t x) = mixZ c t (z x) := by
  obtain ⟨y,hy,rfl⟩ := hc
  have m := mixZ_mem (z y) (z x) ht
  have k : ∀ a ∈ S, z a < K.pi/2 :=
    fun _ ha => sub_lt_self _ (srad_pos_of_exact (belt.exact_srad ha))
  exact ⟨belt.fill hx hy (by rwa [uIcc_comm]),
    z_setZ (srad_pos_of_exact (belt.exact_srad hx))
      (m.2.trans_lt (max_lt (k y hy) (k x hx)))⟩

variable [ArcTheory]

theorem sweep_hood (belt : Belt r f S) (hc : c ∈ z '' S)
    (ht : t ∈ Icc 0 1) (hx : x ∈ S) (hy : y ∈ (Mesh.cord r f S).hood x) :
    sweep c t y ∈ (Mesh.cord r f S).hood (sweep c t x) := by
  obtain ⟨p,d⟩ := exists_exact_cordDepth f (sweep c t x)
  obtain ⟨hz,hf⟩ := price_cordDepth.mp d.price
  obtain ⟨a,ha,ea⟩ := hc
  have pc : Price 0 c := ea ▸ fringe_z.price (belt.exact_srad ha)
  refine cord_mem d.low (high_sweep pc (t_price ht) belt.rate.1 (belt.exact_srad hx) hy.1) ?_
  have hc : c ∈ z '' S := ⟨a,ha,ea⟩
  rw [(sweep_ok belt hc ht hx).2] at hz ⊢
  rw [(sweep_ok belt hc ht (belt.cozy.sub hx hy)).2,
    mixZ,mixZ,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right]
  have h := mix_depth (ea ▸ belt.lower ha) (belt.lower hx) ht hf hz
  have l : High 0 ((z y - z x) / cordDepth f x) := hy.2
  have j := l.mul_price h
  rwa [zero_add,mul_left_comm,div_mul_cancel₀ _ (cordDepth_pos ..).ne'] at j

theorem sweep_path (belt : Belt r f S) (hc : c ∈ z '' S)
    (ht : t ∈ Icc 0 1) {g} (hg : (Mesh.cord r f S).pad.Path g) :
    (Mesh.cord r f S).pad.Path (fun u => sweep c t (g u)) := by
  have pc : Price 0 c :=
    let ⟨_,ha,ea⟩ := hc
    ea ▸ fringe_z.price (belt.exact_srad ha)
  have d := (fringe_offset pc (t_price ht)).arc (Mesh.pad_mono belt.cord_le hg)
  exact ⟨⟨hg.plot.1.add d,fun _ hu => sweep_hood belt hc ht hg.zero (hg.plot.2 hu)⟩,
    fun _ hu => (sweep_ok belt hc ht (hg.maps hu)).1⟩

theorem map_sweep (belt : Belt r f S) (hc : c ∈ z '' S) :
    let M := Mesh.cord r f S
    (M.pad.prod (.loose (Icc 0 1))).Map M.pad (fun xt => sweep c xt.2 xt.1) := by
  intro M
  constructor
  · have h : LiftsOn (fun xt : KV 4 × K => z xt.1) (M.pad.prod (.loose (Icc 0 1))).s :=
      lifts_z LiftsOn.id.fst
    exact LiftsOn.id.fst.add ((h.sub ((LiftsOn.const _).add
      (LiftsOn.id.snd.mul (h.sub (.const _))))).smul
        (fringe_dr.lift.comp LiftsOn.id.fst (fun _ hx => belt.exact_srad hx.1)))
  · intro g hg
    exact (sweep_path belt hc hg.zero.2 hg.fst).congr fun u hu =>
      congrArg (fun t => sweep c t (g u).1) (hg.snd.plot u hu).symm

end

end

public theorem theory [ArcTheory] [AxK.Theory] : SpoolTheory where
  z_price_sub := z_price_sub
  srad_pos_of_exact := srad_pos_of_exact
  z_setZ := z_setZ
  dr_setZ := dr_setZ
  cozy_cord h := cozy h (fun _ _ _ _ => iff_of_true trivial trivial)
  sat_yard := @sat_yard
  sat_foam := sat_foam
  anchor_yard hf := anchor_yard hf
  belt_yard := belt_yard
  sat_ice bG bF _ hr _ he _ := sat_ice bG bF he hr.1
  sat_sea_in_ice bG bF _ hr _ he := sat_sea bG bF he hr.1
  belt_ice bG bF _ hr _ he := belt_ice bG bF he hr
  belt_sea bG bF _ hr _ he := belt_sea bG bF he hr
  ice_disc_dom bG bF _ he := ice_disc_dom bG bF he
  fringe_srad := fringe_srad
  fringe_dr := fringe_dr
  omega_lower := omega_lower
  locked_z_sea := fun h => locked_z_sea h
  locked_omega_sea := fun h => locked_omega_sea h
  price_difZ_tangent belt := tangent_price belt
  map_sweep belt := map_sweep belt

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.SpoolProof.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SpoolProof
