module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.VintageCurb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Pupil geometry

This is a star lemma for the layout used on the private lane of
the reflecting construction (ADS `tprivate`). The pupil is cut by
a level `F = 0` in the quiet collar; the radial gauge works uniformly
and has the required analytic width, though `F` need not even be
differentiable on the whole disk.

In `F`, distances are in loop units, so the rim is at radius about
one. The scale `L` converts from these units into those of the extension
argument (`T.Soft.Cup`). `Shape` gives sufficient conditions;
`Shape.good_cup` is the regularity conclusion. Existence and uniqueness
of the polar graph use `Curb`; transversality yields width via the zoom
implicit-function technique.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Soft Set
namespace Rim

variable [Zoom]
variable {x y : KV 2} {s t : K} {w : ℝ}

/-! ## Radial tools -/

def ray (y : KV 2) : KV 2 := (KSph.toSph y).1

lemma ray_dot (y : KV 2) : ray y ⬝ᵥ ray y = 1 := (KSph.toSph y).2

lemma krad_ray (y : KV 2) : krad (ray y) = 1 := KSph.krad_val _

lemma price_ray (y : KV 2) : Price 0 (ray y) := KSph.price_zero _

lemma ray_recover (y : KV 2) : krad y • ray y = y := KSph.krad_smul_toSph y

lemma krad_sqrt (y : KV 2) : krad y = (y ⬝ᵥ y).sqrt := by
  rw [← krad_sq, K.sqrt_sq (krad_nonneg _)]

lemma krad_smul (h : 0 ≤ t) (y : KV 2) : krad (t • y) = t * krad y := by
  apply (sq_eq_sq₀ (krad_nonneg _) (mul_nonneg h (krad_nonneg _))).mp
  rw [mul_pow, krad_sq, krad_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]

lemma krad_zero : krad (0 : KV 2) = 0 := by
  simpa only [zero_smul, zero_mul] using krad_smul (le_refl 0) 0

lemma abs_coord_le (x : KV 2) (i) : |x i| ≤ krad x := by
  conv_lhs => rw [← ray_recover x]
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (krad_nonneg x)]
  exact mul_le_of_le_one_right (krad_nonneg _) (KSph.abs_le_one _ _)

lemma ray_smul (ht : 0 < t) (x : KV 2) : ray (t • x) = ray x := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [smul_zero]
  apply smul_right_injective _ (mul_ne_zero ht.ne' (KSph.krad_ne h))
  dsimp only
  rw [← krad_smul ht.le, ray_recover, krad_smul ht.le, mul_smul, ray_recover]

lemma ray_dot_le (x y : KV 2) : ray x ⬝ᵥ ray y ≤ 1 := by
  have h := sq_nonneg (krad (ray x - ray y))
  rw [krad_sq] at h
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ray_dot, ray_dot, dotProduct_comm (ray y)] at h
  karith [h]

lemma price_krad_sub (h : Price w (x - y)) : Price w (krad x - krad y) := by
  suffices g : ∀ x y : KV 2, Price w (x - y) → krad y ≤ krad x → Price w (krad x - krad y) from
    (le_total _ _).elim (g x y h) fun he => (g y x h.sub_symm he).sub_symm
  intro x y h he
  have p : Price w (ray x ⬝ᵥ (x - y)) := by zprice [price_ray x, h]
  apply p.of_le (sub_nonneg.mpr he)
  have hx : ray x ⬝ᵥ x = krad x := by
    conv_lhs => rhs; rw [← ray_recover x]
    rw [dotProduct_smul, ray_dot, smul_eq_mul, mul_one]
  rw [dotProduct_sub, hx]
  apply sub_le_sub_left
  conv_lhs => rw [← ray_recover y]
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_le_of_le_one_right (krad_nonneg _) (ray_dot_le x y)

lemma krad_sub (h : y ∈ disc w x) : krad y ∈ disc w (krad x) :=
  let ⟨q, hq, p⟩ := h
  ⟨q, hq, price_krad_sub p⟩

lemma exact_krad (hx : ExactPrice 0 x) : ExactPrice 0 (krad x) := by
  constructor
  · have p := price_krad_sub (y := 0) (by rw [sub_zero]; exact hx.price)
    simpa only [krad_zero, sub_zero] using p
  · intro e
    have g := e.smul_price (price_ray x)
    rw [ray_recover, zero_add] at g
    exact hx.low g

lemma exact_disc (hw : 0 ≤ w) (hx : ExactPrice 0 x) (hy : y ∈ disc w x) : ExactPrice 0 y := by
  simpa only [add_sub_cancel] using hx.add (mem_disc.mp hy |>.mono hw)

lemma ray_near (hx : ExactPrice 0 x) (hy : y ∈ disc w x) :
    ray y ∈ disc w (ray x) := by
  have hr : High w (krad x • (ray y - ray x)) := by
    have h1 := (mem_disc.mp (krad_sub hy)).sub_symm.smul_price (price_ray y)
    rw [add_zero, sub_smul, ray_recover] at h1
    rw [smul_sub, ray_recover]
    exact h1.sub_trans hy
  have ex := exact_krad hx
  have h := ex.low.inv.smul_high hr
  rw [inv_smul_smul₀ ex.ne_zero, neg_zero, zero_add] at h
  exact h

lemma ray_hol [ArcTheory] [ElemTheory] : Hol ray {x | ExactPrice 0 x} := by
  intro f hf hm
  have he (t) (ht : t ∈ delta) : ExactPrice 0 (krad (f t)) := exact_krad (hm ht)
  have hd (t) (ht : t ∈ delta) : ExactPrice 0 (f t ⬝ᵥ f t) := by
    rw [← krad_sq, sq]
    simpa only [zero_add] using (he _ ht).mul (he _ ht)
  have a : Arc (fun t=> f t ⬝ᵥ f t) := Arc.sum (fun i _ => (hf.apply i).mul (hf.apply i))
  have r : Arc (fun t=>krad (f t)) := by
    simp_rw [krad_sqrt]
    exact a.sqrt (hd _ zero_mem_delta).low (fun t ht =>
      (hd t ht).price.sub (hd _ zero_mem_delta).price)
  exact ((r.inv (fun t ht => (he t ht).price) (he _ zero_mem_delta).low).smul hf).congr
    (fun t ht => (KSph.val_toSph (ExactPrice.ne_zero (hm ht))).symm)

lemma ray_lifts : LiftsOn ray {x | ExactPrice 0 x} :=
  ⟨fun x => (sph.toSph x).1, fun _ h _ r => (r.toSph (ExactPrice.ne_zero h)).ksph_val⟩

/-! ## Shape hypothesis and definitions -/

/-- Sufficient conditions for the construction. Here `δ` is any half
bandwidth; `w` pays for resolving both the bandwidth and all fine features
of `F`. The basic analytic control is no-loss continuity at price `w` and
width-`w` holomorphicity (latter needed only in the band). -/
structure Shape (F : KV 2 → K) (L δ : K) (w : ℝ) : Prop where
  pos : 0 < L
  exact : ExactPrice 0 L
  nonneg : 0 ≤ w
  clearance : 0 < δ
  low : Low w δ
  lifts : LiftsOn F {y | krad y ≤ 4}
  center : 0 ≤ F 0
  far {y : KV 2} : krad y = 4 → F y ≤ 0
  radius {y : KV 2} : krad y ≤ 4 → |F y| < δ → |krad y - 1| ≤ 0.001
  hol {y : KV 2} : krad y ≤ 4 → |F y| < δ → Hol F (disc w y)
  lip {y : KV 2} : krad y ≤ 4 → MapsTo F (disc w y) (disc w (F y))
  gradient {y : KV 2} : krad y ≤ 4 → |F y| < δ → ∀ i,
    |difZ F y (Pi.single i 1) + y i| ≤ 0.001

def scan (F : KV 2 → K) (x : KV 2) (t : K) : K := F (t • ray x)

def reach (F : KV 2 → K) (x : KV 2) : K :=
  Classical.epsilon fun t => t ∈ Icc 0 4 ∧ scan F x t = 0

def cup (F : KV 2 → K) (L : K) : Cup := ⟨fun x => L * reach F x⟩

variable {F : KV 2 → K}

lemma scan_rad (ht : 0 ≤ t) (x) : krad (t • ray x) = t := by
  rw [krad_smul ht, krad_ray, mul_one]

lemma reach_smul (ht : 0 < t) (x) : reach F (t • x) = reach F x := by
  unfold reach scan
  rw [ray_smul ht]

lemma cup_height (F) (L) (ht : 0 < t) (x) :
    (cup F L).height (t • x) = (cup F L).height x :=
  congrArg (L * ·) (reach_smul ht x)

/-! ## Root estimate -/

namespace Shape
variable {L δ : K} (H : Shape F L δ w)
include H

lemma lift_scan (x) : LiftsOn (scan F x) (Icc 0 4) :=
  H.lifts.comp (.smul .id (.const (ray x))) fun _ ht =>
    (scan_rad ht.1 x).trans_le ht.2

section
variable [IntegrationTheory]

lemma root (x) : reach F x ∈ Icc 0 4 ∧ scan F x (reach F x) = 0 := by
  have h4 : (0 : K) ≤ 4 := by karith
  have h0 : 0 ≤ scan F x 0 := by rw [scan, zero_smul]; exact H.center
  refine Classical.epsilon_spec (p := fun t => t ∈ Icc 0 4 ∧ scan F x t = 0) ?_
  rw [← uIcc_of_le h4]
  apply intermediate_valueZ
  · rw [uIcc_of_le h4]
    exact H.lift_scan x
  · exact ⟨(min_le_right _ _).trans (H.far (scan_rad h4 x)), h0.trans (le_max_left _ _)⟩

lemma span (x) : reach F x ∈ Icc 0.999 1.001 := by
  obtain ⟨⟨hl, hu⟩, e⟩ := H.root x
  unfold scan at e
  have g := scan_rad hl x
  have r := H.radius (g.trans_le hu) (by rw [e, abs_zero]; exact H.clearance)
  rw [g, abs_le] at r
  exact ⟨by karith [r.1], by karith [r.2]⟩

lemma reach_pos (x) : 0 < reach F x :=
  lt_of_lt_of_le (by karith) (H.span x).1

lemma exact_reach (x) : ExactPrice 0 (reach F x) :=
  ⟨(show Price 0 (1.001 : K) by zprice []).of_le (H.reach_pos x).le (H.span x).2,
    (show Low 0 (0.999 : K) by zprice []).of_abs_le
      (by rw [abs_of_nonneg (show (0 : K) ≤ 0.999 by karith)]
          exact (H.span x).1.trans (le_abs_self _))⟩

end

omit H in
private lemma tilted (U : KV 2 →ₗ[K] K) (ht : 0.999 ≤ t) (x : KV 2)
    (h : ∀ i, |U (Pi.single i 1) + (t • ray x) i|≤0.001) :
    U (ray x) ≤ -0.5 := by
  set v := ray x
  let e (i : Fin 2) : KV 2 := Pi.single i 1
  have dec : (∑ i, v i • e i) = v := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have p (i : Fin 2) : v i * U (e i) + t * (v i * v i) ≤ 0.001 := calc
    _ = v i * (U (e i) + t * v i) := by karith
    _ ≤ _ := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (KSph.abs_le_one _ i)).trans (h i)
  have b : U v + t ≤ ∑ _ : Fin 2, (0.001 : K) := by
    have d : (∑ i, v i * v i) = 1 := ray_dot _
    calc
      _ = U (∑ i, v i • e i) + t * ∑ i, v i * v i := by rw [d, mul_one, dec]
      _ ≤ _ := by
        rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by rw [map_smul]; exact p i
  rw [Fin.sum_univ_two] at b
  karith [b, ht]

variable [ArcTheory]

lemma fall (x) : Curb.Band 0 4 (-δ) δ (-0.5) (scan F x) := by
  refine ⟨H.lift_scan _, ?_, by karith⟩
  intro t ht hx
  have hr := scan_rad ht.1.le x
  have hm := hr.trans_le ht.2.le
  have hv : |F (t • ray x)| < δ := abs_lt.mpr hx
  have hard := H.radius hm hv
  rw [hr, abs_le] at hard
  have large : 0.999 ≤ t := by karith [hard.1]
  have ho : HolAt F (t • ray x) := ⟨_, H.hol hm hv⟩
  have df : HasDifZ (fun s : K=>s • ray x) t 1 (ray x) :=
    (HasDifZ.id.smul (.const _)).congr_value (by rw [one_smul, smul_zero, add_zero])
  exact ⟨_, tilted ho.difZLinear large x (H.gradient hm hv), df.comp ho⟩

variable [IntegrationTheory] [ElemTheory]

lemma pos_scan (ht : t ∈ Icc 0 4) (ht' : t < reach F x) : 0 < scan F x t := by
  obtain ⟨hr, e⟩ := H.root x
  exact e ▸ (H.fall x).lt_backward (by karith) ht hr ht'
    (by rw [e]; exact ⟨neg_neg_of_pos H.clearance, H.clearance⟩)

lemma neg_scan (ht : t ∈ Icc 0 4) (ht' : reach F x < t) : scan F x t < 0 := by
  obtain ⟨hr, e⟩ := H.root x
  exact e ▸ (H.fall x).lt_forward (by karith) hr ht ht'
    (by rw [e]; exact ⟨neg_neg_of_pos H.clearance, H.clearance⟩)

lemma eq_scan (x) (ht : t ∈ Icc 0 4) : scan F x t = 0 ↔ t = reach F x := by
  constructor
  · intro e
    rcases lt_trichotomy t (reach F x) with h | h | h
    · exact False.elim ((H.pos_scan ht h).ne' e)
    · exact h
    · exact False.elim ((H.neg_scan ht h).ne e)
  · rintro rfl
    exact (H.root x).2

omit [ArcTheory] [ElemTheory] in
lemma inside_le (x) :
    L • x ∈ (cup F L).inside ↔ krad x ≤ reach F x := by
  change krad (L • x) / (L * reach F (L • x)) ≤ 1 ↔ _
  rw [krad_smul H.pos.le, reach_smul H.pos, mul_div_mul_left _ _ H.pos.ne',
    div_le_one (H.reach_pos _)]

lemma inside_iff (x) :
    L • x ∈ (cup F L).inside ↔ krad x ≤ 4 ∧ 0 ≤ F x := by
  have ht := krad_nonneg x
  obtain ⟨hr, e⟩ := H.root x
  have ef : scan F x (krad x) = F x := congrArg F (ray_recover x)
  rw [H.inside_le, ← ef]
  constructor
  · intro h
    have b := h.trans hr.2
    refine ⟨b, ?_⟩
    rcases h.eq_or_lt with h | h
    · rw [h, e]
    · exact (H.pos_scan ⟨ht, b⟩ h).le
  · exact fun ⟨b, h⟩ => le_of_not_gt fun g => h.not_gt (H.neg_scan ⟨ht, b⟩ g)

lemma through (hx : L • x ∈ (cup F L).through w)
    {b : K} (hb : 0 < b) (hb' : Low w b) :
    krad x ≤ 1.002 ∧ -b < F x := by
  obtain ⟨z, hz, hn⟩ := hx
  let y := L⁻¹ • z
  have e : L • y = z := smul_inv_smul₀ H.pos.ne' _
  have h : x ∈ disc w y := by
    have p := H.exact.low.inv.smul_high (show High w (L • x - z) from hn)
    rw [smul_sub, inv_smul_smul₀ H.pos.ne', neg_zero, zero_add] at p
    exact p
  have hy : L • y ∈ (cup F L).inside := e.symm ▸ hz
  obtain ⟨r, g⟩ := (H.inside_iff y).mp hy
  constructor
  · have d : High 0 (krad x - krad y) := (mem_disc.mp (krad_sub h)).mono H.nonneg
    have m := d.abs_lt (show Low 0 (0.001 : K) by zprice [])
    rw [abs_of_nonneg (show (0 : K) ≤ 0.001 by karith), abs_lt] at m
    have l := ((H.inside_le y).mp hy).trans (H.span y).2
    karith [l, m.2]
  · have d : High w (F x - F y) := H.lip r h
    have m := d.abs_lt hb'
    rw [abs_of_pos hb, abs_lt] at m
    karith [m.1, g]

/-! ## Width of the radial function -/

lemma lifts_reach : LiftsOn (reach F) {x | ExactPrice 0 x} := by
  have hf : LiftsOn (Function.uncurry (scan F)) ({x | ExactPrice 0 x} ×ˢ Icc 0 4) :=
    H.lifts.comp (.smul (.snd .id) (ray_lifts.comp (.fst .id) (fun _ h => h.1)))
      fun _ h => (scan_rad h.2.1 _).trans_le h.2.2
  have c : CompactZ (Icc (0 : K) 4) := by
    rw [← uIcc_of_le (show (0 : K) ≤ 4 by karith), ← boxZ_set_k]
    exact MeasureZ.compact_set _
  exact hf.solve c (fun x _ => (H.root x).1) (fun x _ _ ht => H.eq_scan x ht)

omit [ArcTheory] [ElemTheory] in
lemma tube (hx : ExactPrice 0 x) (hy : y ∈ disc w x) (ht : t ∈ disc w (reach F x)) :
    t • ray y ∈ disc w (reach F x • ray x) := by
  have a := (mem_disc.mp ht).smul_price (price_ray y)
  have b := (H.exact_reach x).price.smul_high (mem_disc.mp (ray_near hx hy))
  rw [add_zero, sub_smul] at a
  rw [zero_add, smul_sub] at b
  exact a.sub_trans b

omit [ArcTheory] [ElemTheory] in
lemma center_rad (x) : krad (reach F x • ray x) ≤ 4 :=
  (scan_rad (H.reach_pos x).le x).trans_le (H.root x).1.2

omit [ArcTheory] [ElemTheory] in
lemma small (hx : ExactPrice 0 x) (hy : y ∈ disc w x) (ht : t ∈ disc w (reach F x)) :
    High w (scan F y t) := by
  have p := mem_disc.mp (H.lip (H.center_rad x) (H.tube hx hy ht))
  have e : F (reach F x • ray x) = 0 := (H.root x).2
  rw [e, sub_zero] at p
  exact p

lemma rescue (hx : ExactPrice 0 x) (hy : y ∈ disc w x) (ht : t ∈ disc w (reach F x))
    {p : ℝ} (h : Price p (scan F y t)) :
    Price p (reach F y - t) := by
  have ht' : t ∈ Icc 0 4 := by
    have m := ((mem_disc.mp ht).mono H.nonneg).abs_lt (show Low 0 (0.1 : K) by zprice [])
    rw [abs_of_nonneg (show (0 : K) ≤ 0.1 by karith), abs_lt] at m
    obtain ⟨lo, hi⟩ := H.span x
    exact ⟨by karith [lo, m.1], by karith [hi, m.2]⟩
  have i := (H.small hx hy ht).abs_lt H.low
  rw [abs_of_pos H.clearance, abs_lt] at i
  obtain ⟨hr, e⟩ := H.root y
  have d := (H.fall y).compare_abs ht' hr i (by rw [e]; exact ⟨neg_neg_of_pos H.clearance, H.clearance⟩)
  rw [e, zero_sub, abs_neg] at d
  have p2 : Price p ((2 : K) * scan F y t) := by zprice [h]
  apply p2.of_abs_le
  rw [abs_mul, abs_of_nonneg (show (0 : K) ≤ 2 by karith)]
  karith [d]

lemma near_reach (hx : ExactPrice 0 x) (hy : y ∈ disc w x) :
    reach F y ∈ disc w (reach F x) := by
  obtain ⟨p, hp, h⟩ := H.small hx hy mem_disc_self
  exact ⟨p, hp, H.rescue hx hy mem_disc_self h⟩

lemma hol_reach (hx : ExactPrice 0 x) : Hol (reach F) (disc w x) := by
  intro f hf hm
  have a := ray_hol hf (fun _ ht => exact_disc H.nonneg hx (hm ht))
  refine arc_implicit w w (fun v => scan F (f v)) (.const (reach F x))
    (H.near_reach hx (hm zero_mem_delta)) (fun _ _ => (H.root _).2) ?_
    (fun _ hv _ ht => (H.small hx (hm hv) ht).price)
    (fun _ hv _ ht _ _ => H.rescue hx (hm hv) ht)
  intro y g gm
  have e : F (reach F x • ray x) = 0 := (H.root x).2
  exact H.hol (H.center_rad x) (by rw [e, abs_zero]; exact H.clearance)
    (g.smul a) (fun _ hv => H.tube hx (hm hv) (gm _ hv))

lemma regular_height : RegularZ w (cup F L).height {x | ExactPrice 0 x} := by
  refine ⟨(LiftsOn.const L).mul (H.lifts_reach.mono ?_), fun x hx =>
    (Hol.const L).mul (H.hol_reach hx)⟩
  rintro y ⟨x, hx, hy⟩
  exact exact_disc H.nonneg hx hy

/-- The pupil bordered by the given level can be used as a Seeley pupil. -/
theorem good_cup : (cup F L).Good w := by
  refine ⟨H.nonneg, fun _ => mul_pos H.pos (H.reach_pos _), ?_, fun ht x => cup_height F L ht x,
    H.regular_height, ?_⟩
  · intro y _
    change ExactPrice 0 (L * reach F y)
    simpa only [zero_add] using H.exact.mul (H.exact_reach y)
  · intro x hx v hv
    let h := (cup F L).height
    have ho : Hol h (disc w x) := H.regular_height.hol x hx
    have hb (y) (hy : y ∈ disc w x) : Price w (h y - h x) := by
      have p := H.exact.price.mul (mem_disc.mp (H.near_reach hx hy)).price
      rw [zero_add, mul_sub] at p
      exact p
    have p := (ho.sub (.const (h x))).price_difZ_disc hb mem_disc_self hv
    rw [add_zero, sub_self, (((ho.at_disc mem_disc_self).hasDifZ v).sub (.const (h x))).difZ, sub_zero] at p
    exact p

end Shape
end Rim

/-! ## Placed sleeve

Application to the pitch function. `shore` is just a little way on the
quiet side of the depth origin. `gauge` is positive further in,
negative further out. Here we work with *any* positioned private loop
and an adequate budget `w` for meridian width. The annulus is `a`;
the belt `b` gives fixed units and coordinates. -/

namespace Sleeve
open Rim Glide
open ZoomCalc.GenericAPI

variable [Zoom]

lemma length_eq (x : KV 2) : length2 x = krad x := (krad_sqrt x).symm

lemma size_le [SizeTheory] (x : KV 2) : Cart.size x ≤ krad x :=
  Cart.size_le_iff.mpr ⟨krad_nonneg _, fun ⟨i, _⟩ => abs_coord_le x i⟩

lemma pitch_disc [SizeTheory] {a : Spine K} {w r d : ℝ} (h : a.Charted w)
    (hl : Low d a.len) {x y : KV 4} (hy : y ∈ disc (r + d) x) :
    a.pitch y ∈ disc r (a.pitch x) := by
  have hx := h.pitch_lip y x (Cart.size (y - x))
    (fun i => Cart.abs_coord_le_size (y - x) (show Cart.Index (KV 4) from ⟨i, ()⟩))
  have high := Cart.high_size.mpr (mem_disc.mp hy)
  have fee : High r (100 * Cart.size (y - x) / a.len) := by zprice [high, hl]
  exact fee.of_abs_le (hx.trans (le_abs_self _))

variable [Request] [Design] [Block] [Ridge] [Loop]

def scale (b : Belt) : K := K.real (Loop.L b.lane)
def shore (a : Ann K) : K := a.pdag - 0.02 * a.quiet
def gauge (a : Ann K) (b : Belt) (x : KV 2) : K := a.pitch (b.send 0 0 x) - shore a
def pupil (a : Ann K) (b : Belt) : Cup := cup (gauge a b) (scale b)

omit [Request] [Design] [Block] in
lemma scale_pos [Loop.Layout] (b : Belt) : 0 < scale b :=
  lt_of_eq_of_lt (map_zero K.real).symm (K.real_strictMono (Loop.Layout.L_pos _))

omit [Request] [Design] [Block] in
lemma scale_price [Loop.Layout] (b : Belt) : ExactPrice 0 (scale b) :=
  ExactPrice.real (Loop.Layout.L_pos _).ne'

/-- Conditions to place the sleeve, charging at most `w` for
width in meridian coordinates. Includes just the belt chart facts
needed here. -/
structure Placed (a : Ann K) (b : Belt) (w : ℝ) : Prop where
  reg : a.Regular w
  pos : a.toSpine.Position b
  private_lane : b.lane ≠ .main
  find (x) (hx : krad x ≤ 4) : b.find (b.send 0 0 x) = x
  roll (t z x) : b.send t z x = AxK.shiftT t (AxK.rot z (b.send 0 0 x))
  chart : Adapted w {x | krad x ≤ 4} (b.send 0 0)
  width : ∃ d : ℝ, 0 ≤ d ∧ Low d b.len ∧ ∀ x, krad x ≤ 4 →
    MapsTo (b.send 0 0) (disc w x) (disc (w + d) (b.send 0 0 x))

namespace Placed

variable {a : Ann K} {b : Belt} {w : ℝ} (P : Placed a b w)
variable {x : KV 2} {X : KV 4}
include P

lemma orient : a.orient = 1 := P.pos.orient.trans (ite_eq_right P.private_lane)

lemma level_eq (X) : a.level X = a.pitch X - a.pdag := by
  rw [Ann.level, Ann.x, P.reg.a_one P.orient, one_mul]

lemma depth_eq (t z) (x) : a.level (b.send t z x) = gauge a b x - 0.02 * a.quiet := by
  rw [P.level_eq, P.roll t z, P.reg.pitch_time, P.reg.pitch_rot, gauge, shore]
  karith

lemma offset : |shore a - a.p₀| ≤ 0.1 * a.wide := by
  have h := abs_le.mp P.reg.pdag
  rw [shore, abs_le]
  have hc : 10 * a.quiet < a.wide := by karith [P.reg.quiet_small, P.reg.near_small, P.reg.near.pos]
  constructor <;> karith [hc, P.reg.quiet.pos, h.1, h.2]

lemma center : 0 ≤ gauge a b 0 := by
  have h := P.pos.center 0 0 (z := 0) (by rw [length_eq, krad_zero]; karith)
  rw [P.orient] at h
  rw [gauge]
  karith [h, (abs_le.mp P.offset).2, P.reg.wide.pos]

lemma above (hx : shore a ≤ a.pitch X) :
    krad (b.find X) < 1.1 ∧ ∃ t z, b.send t z (b.find X) = X := by
  have h : -(1.25 * a.wide) ≤ a.orient * (a.pitch X - a.p₀) := by
    rw [P.orient]
    karith [hx, (abs_le.mp P.offset).1, P.reg.wide.pos]
  obtain ⟨l, s, _⟩ := P.pos.exterior h
  rw [length_eq] at l
  exact ⟨l, s⟩

lemma far (hx : krad x = 4) : gauge a b x ≤ 0 := by
  by_contra! h
  have g : shore a < a.pitch (b.send 0 0 x) := sub_pos.mp h
  have l := (P.above g.le).1
  rw [P.find x hx.le, hx] at l
  karith [l]

lemma tube (hg : |gauge a b x| < 0.5 * a.wide) :
    b.send 0 0 x ∈ a.toSpine.tube := by
  rw [gauge, abs_lt] at hg
  obtain ⟨lo, hi⟩ := abs_le.mp P.offset
  exact abs_lt.mpr ⟨by karith [hg.1, lo, P.reg.wide.pos], by karith [hg.2, hi, P.reg.wide.pos]⟩

lemma hol_pitch (hx : krad x ≤ 4) (hg : |gauge a b x| < 0.5 * a.wide) :
    Hol (a.pitch ∘ b.send 0 0) (disc w x) := by
  obtain ⟨d, hd, _, m⟩ := P.width
  exact (P.reg.pitch_reg.hol _ (P.tube hg)).comp (P.chart.hol _ hx)
    (fun _ hy => disc_anti (le_add_of_nonneg_right hd) (m x hx hy))

variable [SizeTheory] [ArcTheory] [Loop.Layout]

lemma shape : Shape (gauge a b) (scale b) (0.5 * a.wide) w where
  pos := scale_pos _
  exact := scale_price _
  nonneg := P.reg.width
  clearance := by karith [P.reg.wide.pos]
  low := by zprice [P.reg.wide.pos, P.reg.wide.inv, P.reg.width]
  lifts :=
    (P.reg.pitch_lifts.comp P.chart.lifts (mapsTo_univ ..)).sub (.const _)
  center := P.center
  far := P.far
  radius {_} hx hg := by
    rw [← length_eq]
    exact P.pos.radius ((size_le _).trans hx) (P.tube hg)
  hol hx hg := (P.hol_pitch hx hg).sub (.const _)
  lip {x} hx y hy := by
    obtain ⟨_, _, l, m⟩ := P.width
    rw [← P.pos.len] at l
    have h := pitch_disc P.reg.toCharted l (m x hx hy)
    rw [mem_disc, gauge, gauge, sub_sub_sub_cancel_right]
    exact h
  gradient {x} hx hg i := by
    have ha : HolAt (a.pitch ∘ b.send 0 0) x := ⟨_, P.hol_pitch hx hg⟩
    have hd : difZ (gauge a b) x (Pi.single i 1) =
        difZ (a.pitch ∘ b.send 0 0) x (Pi.single i 1) - 0 :=
      ((ha.hasDifZ _).sub (.const (shore a))).difZ
    have g := P.pos.gradient ((size_le _).trans hx) (P.tube hg) i
    rw [P.orient, one_mul] at g
    rw [hd, sub_zero]
    exact g

variable [ElemTheory] [IntegrationTheory]

lemma good : (pupil a b).Good w := P.shape.good_cup

lemma bottom (hx : scale b • x ∈ (pupil a b).through w) :
    krad x ≤ 1.002 ∧ ∀ t z, -0.021 * a.quiet ≤ a.level (b.send t z x) := by
  have h : Low w (0.001 * a.quiet) := by zprice [P.reg.quiet.inv, P.reg.quiet.pos]
  obtain ⟨r, g⟩ := P.shape.through hx (by karith [P.reg.quiet.pos]) h
  refine ⟨r, fun t z => ?_⟩
  rw [P.depth_eq]
  karith [g]

lemma contains (hx : -0.02 * a.quiet ≤ a.level X) :
    ∃ x t z, scale b • x ∈ (pupil a b).through w ∧ b.send t z x = X := by
  have g : shore a ≤ a.pitch X := by
    rw [P.level_eq] at hx
    rw [shore]
    karith [hx]
  obtain ⟨r, t, z, e⟩ := P.above g
  refine ⟨_, t, z, subset_kThick ((P.shape.inside_iff _).mpr ⟨by karith [r], ?_⟩), e⟩
  have l := P.depth_eq t z (b.find X)
  rw [e] at l
  karith [hx, l]
end Placed
end Sleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
