module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.ExteriorRHarborLighthouse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Moored
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAuroraOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools

/-!
# The pilot

Round metric on the belt, joined to its normalized end.
Also describes the chart going from compact coordinates into
the pilot, and continuing over the photon band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Set Cal Shoal Screen
open scoped Gear

variable [Request] [Design] [Block]
variable {x : KV 4}

private theorem schwarz_form (u : K) (hr : 0 < srad x) :
    schwarz u x = keta 4 +
      (2*u / srad x) • KerrK.square dt +
      (2*u / (srad x - 2*u)) • KerrK.square (dr x) := by
  have j : (1:K) - 2*u * (srad x)⁻¹ = (srad x - 2*u) / srad x := by
    rw [sub_div, div_self hr.ne', div_eq_mul_inv]
  rw [schwarz, schwarzFar, j, ← div_eq_mul_inv, div_div_div_cancel_right₀ hr.ne']
  rfl

variable [Gear]

theorem schwarz_eq (hr : 2 < srad x) :
    schwarz 1 x = KerrK.bl 0 x := by
  rw [schwarz_form _ (by karith [hr]), KerrK.bl_zero hr, mul_one]

theorem price_bl_change (hr : 2.2 ≤ srad x) :
    Price T.sVal (kerr x - schwarz 1 x) := by
  have cost (y : K × KV 4) (hy : y ∈ disc 0 ((0:K), x)) :
      Price 0 (KerrK.bl y.1 y.2) := by
    have ⟨h, k⟩ := high_prod_iff.mp (mem_disc.mp hy)
    have hs : High 0 y.1 := by
      change High 0 (y.1 - 0) at h
      rwa [sub_zero] at h
    have d := small (high_srad (show High 0 (y.2 - x) from k))
    exact KerrK.price_bl ((small hs).trans (by karith)) (by karith [(abs_le.mp d).1, hr])
  have d : Price T.sVal ((spinRef, x) - ((0:K), x)) :=
    price_prod_iff.mpr
      ⟨show Price _ (spinRef - 0) by rw [sub_zero]; exact spin_price.price,
       show Price _ (x - x) by rw [sub_self]; exact .zero⟩
  have h := KerrK.hol_bl (show |(0:K)| ≤ 1/2 by rw [abs_zero]; karith)
    (show 2.1 ≤ srad x by karith [hr])
  have p := h.price_sub_disc cost (mem_disc.mpr (d.high (by eprice []))) mem_disc_self d
  rw [schwarz_eq (by karith [hr])]
  simpa only [zero_add, sub_zero] using! p

theorem early_price [Morn] [Morn.Ready] (hx : x ∈ wide 4.4) :
    Price T.sVal (Morn.early x - schwarz 1 x) :=
  ((early_belt.close _ hx).mono (by eprice [])).sub_trans
    (price_bl_change (by karith [wide_lower hx]))

variable {p : ℝ}

theorem schwarz_hol (hr : 2.2 ≤ srad x) (hx : ExactPrice p (srad x)) :
    Hol (schwarz 1) (disc p x) := by
  have hs : Hol srad (disc p x) := hol_srad hx.low
  have r (y : KV 4) (hy : y ∈ disc p x) : ExactPrice p (srad y) := by
    have h := hx.add (high_srad hy)
    rwa [add_sub_cancel] at h
  have u (y : KV 4) (hy : y ∈ disc p x) : ExactPrice p (srad y - 2*1) := by
    have d : ExactPrice p (srad x - 2*1) := by
      kgrow [hr, hx]
    have t := d.add (high_srad hy)
    rwa [sub_add_eq_add_sub, add_sub_cancel] at t
  have square : Hol (fun y => KerrK.square (dr y)) (disc p x) :=
    fun _ e m i j => (hol_dr hx.low e m i).mul (hol_dr hx.low e m j)
  have a := ((Hol.const ((2:K)*1)).mul (hs.inv r)).smul (Hol.const (KerrK.square dt))
  have b := ((Hol.const ((2:K)*1)).mul ((hs.sub (.const _)).inv u)).smul square
  refine (((Hol.const (keta 4)).add a).add b).congr (fun y hy => ?_)
  have h := (srad_nonneg y).lt_of_ne (r y hy).ne_zero.symm
  rw [schwarz_form _ h, div_eq_mul_inv, div_eq_mul_inv]

omit [Gear] in
private theorem square_price {v : KV 4} (h : Price 0 v) : Price 0 (KerrK.square v) :=
  price_matrix_iff.mpr fun i j =>
    (add_zero (0:ℝ)) ▸ (h.apply i).mul (h.apply j)

theorem schwarz_change {u : K} (hr : 2.2 ≤ srad x) (hx : ExactPrice p (srad x))
    (hu : Price (2*T.sVal) (u - 1)) :
    Price (2*T.sVal - p) (schwarz u x - schwarz 1 x) := by
  let c := srad x
  have a : Price (2*T.sVal-p) (2*u/c - 2*1/c) := by
    rw [← sub_div, ← mul_sub]
    unfold c
    ezprice [hx, hu]
  have d : ExactPrice p (c - 2*1) := by unfold c; kgrow [hx, hr]
  have h : High p (2*(u-1)) := by
    have t : p ≤ 0 := by kgrow [hr, hx]
    ezprice [hu, t]
  have e : ExactPrice p (c - 2*u) := by
    have k : c - 2*u = (c-2*1) - 2*(u-1) := by karith
    rw [k]
    exact d.sub h
  have b : Price (2*T.sVal-p) (2*u/(c-2*u) - 2*1/(c-2*1)) := by
    have k : 2*u*(c-2*1) - (c-2*u)*(2*1) = 2*(u-1)*c := by karith
    rw [div_sub_div _ _ e.ne_zero d.ne_zero, k]
    ezprice [show ExactPrice p c from hx, d, e, hu]
  have hp : 0 < srad x := by karith [hr]
  rw [schwarz_form _ hp, schwarz_form _ hp, add_sub_add_comm, add_sub_add_left_eq_sub,
    ← sub_smul, ← sub_smul]
  simpa only [add_zero, c] using
    (a.smul (square_price price_dt)).add (b.smul (square_price (price_dr x)))

open Filter

open EE.Spot in
theorem ricci_congr {g g' : Pot} (h : HolAt g x) (e : g =ᶠ[nhdsZ x] g') :
    ricci g x = ricci g' x := by
  have e' : g =ᶠ[hood x] g' := e
  have a : niceM g x := fun _ _ =>
    let ⟨_, h⟩ := h
    ⟨_, fun _ j m => h j m _ _⟩
  rw [ricci, ricci, hood_self e', dm_congr a e', ddm_congr a e']

namespace Faro

structure Caliber (g : Pot) (x : KV 4) (p : ℝ) : Prop where
  hol : Hol g (disc (width-p) x)
  symm : (g x).IsSymm
  vacuum : EE.Spot.ricci g x = 0
  toric : ToricAt g x
  even : EvenAt g x
  bound : ∀ j ≤ (2:ℕ), ∀ v, Price 0 v →
    Price (s 260 + (1 + j)*p) (iterZ j (g - schwarz 1) x v)

theorem Caliber.congr {g g' : Pot} (h : Caliber g x p)
    (he : EqOn g g' (disc (width-p) x))
    (he' : ∀ y, srad y = srad x → g y = g' y) :
    Caliber g' x p := by
  have e := he' x rfl
  have d : g =ᶠ[nhdsZ x] g' := mem_nhdsZ.mpr ⟨_, he⟩
  refine ⟨h.hol.congr he, e ▸ h.symm, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← ricci_congr ⟨_, h.hol⟩ d]
    exact h.vacuum
  · intro t
    rw [← he' _ (srad_shiftT ..), ← e]
    exact h.toric.time t
  · intro z
    rw [← he' _ (srad_rot ..), ← e]
    exact h.toric.axial z
  · rw [EvenAt, ← he' _ (srad_parity ..), ← e]
    exact h.even
  · intro j hj v hv
    have u : g - schwarz 1 =ᶠ[nhdsZ x] g' - schwarz 1 :=
      d.mono (fun _ h' => congrArg (· - _) h')
    rw [← iterZ_congr u]
    exact h.bound j hj v hv

variable {y : KV 4}

theorem clear_past (hr : 4.25 ≤ srad x) (hx : ExactPrice p (srad x))
    (hy : y ∈ disc p x) : y ∈ Iris.endDom := by
  show 4.2 ≤ srad y
  have t : Low p (0.001 * srad x) := by kgrow [hx]
  have h := (high_srad hy).abs_lt t
  rw [abs_of_nonneg (show 0 ≤ 0.001*srad x by karith [hr])] at h
  karith [hr, (abs_lt.mp h).1]

open G.Tide

section
omit [Gear]

private theorem even_entry (v : KMat 4 4) (i j : Fin 4) :
    timeEven v i j = if (i = 0 ↔ j = 0) then v i j else 0 := by
  simp only [timeEven, keta, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.val_eq_zero_iff]
  by_cases a : i = 0 <;> by_cases b : j = 0 <;>
    simp [a, b] <;> karith

theorem timeEven_price {v : KMat 4 4} {u : K} {n : KV 3}
    (h : Price p (v - u • spinTerm n)) :
    Price p (timeEven v) := by
  refine price_matrix_iff.mpr (fun i j => ?_)
  rw [even_entry]
  split
  next e =>
    have dt_off (i : Fin 4) (hi : i ≠ 0) : dt i = 0 := by
      fin_cases i
      · exact (hi rfl).elim
      all_goals rfl
    have k : spinTerm n i j = 0 := by
      simp only [spinTerm, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.vecMulVec_apply]
      by_cases hi : i = 0
      · rw [hi, e.mp hi, axis, vec4_0, mul_zero, zero_mul, add_zero, mul_zero]
      · rw [dt_off i hi, dt_off j (mt e.mpr hi), zero_mul, mul_zero, add_zero, mul_zero]
    simpa only [Matrix.sub_apply, Matrix.smul_apply, k, smul_zero, sub_zero]
      using price_matrix_iff.mp h i j
  · exact .zero

private theorem cross_price {v w : KV 4} (h : Price 0 v) (g : Price 0 w) :
    Price 0 (Matrix.vecMulVec v w) :=
  price_matrix_iff.mpr fun i j => (add_zero (0:ℝ)) ▸ (h.apply i).mul (g.apply j)

private theorem axis_price {v : KV 4} (h : Price 0 v) : Price 0 (axis v) := by
  refine price_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact Price.zero
  · exact (h.apply 2).neg
  · exact h.apply 1
  · exact Price.zero
end

theorem spinTerm_price (x : KV 4) : Price 0 (spinTerm (sdir x)) :=
  let h := axis_price (price_dr x)
  (add_zero (0:ℝ)) ▸ (show Price 0 (-2:K) by kgrow []).smul
    ((cross_price price_dt h).add (cross_price h price_dt))

variable [Morn] [Iris]

section End
variable [Iris.Glow]

private theorem minus_spin (hr : x ∈ Iris.endDom)
    (hx : ExactPrice (-p) (srad x)) (hp : 0 ≤ p) :
    Price (2*T.sVal + p) ((Iris.star x - schwarz 1 x) -
      (((srad x)^2)⁻¹ * spinRef) • spinTerm (sdir x)) := by
  have hm := schwarz_change (by karith [show 4.2 ≤ srad x from hr]) hx Iris.Glow.mass_price
  rw [sub_neg_eq_add] at hm
  have hs := (hx.pow 2).inv.price.smul (Iris.Glow.close _ hr)
  rw [smul_sub, inv_smul_smul₀ (pow_ne_zero _ hx.ne_zero), smul_smul] at hs
  rw [sub_right_comm] at hs ⊢
  exact (hs.mono (by eprice [hp])).sub_trans hm

private theorem star_cost (hr : x ∈ Iris.endDom)
    (hx : ExactPrice (-p) (srad x)) (hp : 0 ≤ p) :
    Price (T.sVal + p) (Iris.star x - schwarz 1 x) :=
  price_of_diff ((minus_spin hr hx hp).mono (by eprice []))
    ((((hx.pow 2).inv.price.mul spin_price.price).smul (spinTerm_price x)).mono (by eprice [hp]))

variable [AFTheory]

theorem caliber_end (hr : 4.25 ≤ srad x) (hx : ExactPrice (-p) (srad x)) (hp : 0 ≤ p) :
    Caliber Iris.star x p := by
  have m : x ∈ Iris.endDom := clear_past hr hx mem_disc_self
  have h := Iris.Glow.hol _ m
  rw [discAF_eq hx, zero_sub] at h
  refine ⟨h.mono (disc_anti (by karith [Crest.width_pos])),
    Iris.Glow.symm _ m, Iris.Glow.vacuum _ m, Iris.Glow.toric _ m, Iris.Glow.even _ m, ?_⟩
  intro j _ v hv
  have t (y : KV 4) (hy : y ∈ disc (-p) x) :
      Price (T.sVal + p) (Iris.star y - schwarz 1 y) := by
    have d := hx.add (high_srad hy)
    rw [add_sub_cancel] at d
    exact star_cost (clear_past hr hx hy) d hp
  have g := h.sub (schwarz_hol (by karith [hr]) hx)
  exact (g.price_iterZ_disc' t mem_disc_self j hv).mono
    (by karith [show (s 260 : ℝ) ≤ T.sVal by eprice []])
end End

def inlet : Pot := chart swell light
def proxy : Pot := chart swell kerr

variable [Morn.Ready]

section
omit [Iris]

omit [Gear] [Morn] [Morn.Ready] in
private theorem hl : (0:ℝ) ≤ s 271 := by eprice []

omit [Morn] [Morn.Ready] in
private theorem good (hx : 2.2 ≤ srad x) (hy : y ∈ disc (s 271) x) :
    2.1 ≤ srad y := by
  karith [hx, (abs_le.mp (small (high_srad (disc_anti hl hy)))).1]

theorem proxy_cost (hx : 2.2 ≤ srad x) :
    Price (T.sVal - s 271) (proxy x - schwarz 1 x) :=
  ((swell_drift x).chart_cost ((kerr_hol (good hx mem_disc_self)).mono (disc_anti hl))
    (fun _ hy => kerr_price (good hx hy))).sub_trans
      ((price_bl_change hx).mono (by karith [hl]))

theorem proxy_hol (hx : x ∈ cape) : Hol proxy (disc (s 271) x) :=
  holChart (swell_drift x).hol
    (kerr_hol (outer_lagoon.lower (swell_maps hx)))
    (fun _ hy => disc_anti hl ((swell_drift x).maps hy))

section
omit [Morn] [Morn.Ready]
theorem cape_price (hx : x ∈ cape) : ExactPrice 0 (srad x) := by
  kgrow [cape_lagoon.upper hx, cape_lagoon.lower hx]

omit [Gear] in
theorem cape_pos (hx : x ∈ cape) : 0 < srad x := by
  karith [AF_lower hx.1]

theorem cape_schwarz (hx : x ∈ cape) : Hol (schwarz 1) (disc 0 x) :=
  schwarz_hol (by karith [AF_lower hx.1]) (cape_price hx)
end

private theorem proxy_jet (hx : x ∈ cape) {j : ℕ} (hj : j ≤ 2) {v} (hv : Price 0 v) :
    Price (s 260) (iterZ j proxy x v - iterZ j (schwarz 1) x v) := by
  rw [← HolAt.iterZ_sub ⟨_, proxy_hol hx⟩ ⟨_, cape_schwarz hx⟩]
  have g := (proxy_hol hx).sub ((cape_schwarz hx).mono (disc_anti hl))
  have t (y : KV 4) (hy : y ∈ disc (s 271) x) : 2.2 ≤ srad y := by
    karith [AF_lower hx.1, (abs_le.mp (small (high_srad (disc_anti hl hy)))).1]
  exact (g.price_iterZ_disc' (fun y hy => proxy_cost (t y hy)) mem_disc_self j hv).mono
    (by eprice [hj])
end

variable [Iris.Glow]

theorem inlet_reg : RegularZ width inlet cape :=
  regChart (swell_reg.mono (subset_univ _)) (light_belt.reg outer_lagoon)
    swell_maps (fun x _ => facts.toRaw.disc heightWidth_le x)

theorem inlet_proxy (hx : x ∈ cape) :
    Price (2*T.hVal) (inlet x - proxy x) :=
  chart_cost (swell_drift x).jac_price (light_belt.close _ (swell_maps hx))

private theorem full_jet (hx : x ∈ cape) {j : ℕ} (hj : j ≤ 2) {v} (hv : Price 0 v) :
    Price (s 260) (iterZ j (inlet - schwarz 1) x v) := by
  have g := inlet_reg.hol _ hx
  have k := proxy_hol hx
  have h := (g.sub (k.mono (disc_anti heightWidth_le))).price_iterZ_disc'
    (fun _ hy => inlet_proxy (cape_lagoon.thick hx hy)) mem_disc_self j hv
  rw [HolAt.iterZ_sub ⟨_, g⟩ ⟨_, k⟩] at h
  change Price _ (iterZ j (fun y => inlet y - schwarz 1 y) x v)
  rw [HolAt.iterZ_sub ⟨_, g⟩ ⟨_, cape_schwarz hx⟩]
  exact (h.mono (by unfold width; eprice [hj])).sub_trans (proxy_jet hx hj hv)

theorem caliber_cape (hx : x ∈ cape) : Caliber inlet x 0 := by
  have hy := swell_maps hx
  have f (y : KV 4) (_ : y ∈ cape) : HolAt swell y := ⟨_, (swell_drift y).hol⟩
  exact {
    hol := by rw [sub_zero]; exact inlet_reg.hol _ hx
    symm := chart_symm (light_belt.symm _ hy)
    vacuum := chart_vacuum (light_belt.metric outer_lagoon hy)
      (swell_drift x).isChart (light_belt.vacuum _ hy)
    toric := cape_lagoon.toric hx f (fun _ _ _ => facts.toRaw.shift ..)
      (fun _ _ h => swell_axial (cape_pos h) _) (light_belt.toric _ hy)
    even := cape_lagoon.even hx f (fun _ h => swell_flip (cape_pos h))
      (Iris.Glow.lit.even outer_lagoon lit_belt hy)
    bound := fun _ hj _ hv => by rw [mul_zero, add_zero]; exact full_jet hx hj hv
  }

omit [Iris] [Iris.Glow] in
private theorem swell_far (hx : 4.2 ≤ srad x) :
    swell =ᶠ[nhdsZ x] fun y => y :=
  mem_nhdsZ.mpr ⟨0, fun _ hy => facts.toRaw.off (fun h => by
    karith [hx, h.2, (abs_le.mp (small (high_srad hy))).1])⟩

theorem overlap (hx : srad x ∈ Icc 4.2 4.4) : inlet x = Iris.star x := by
  rw [inlet, chart_congr (swell_far hx.1) (rfl (a := light _)), chart_id]
  exact (Iris.Glow.match_end _ hx).symm

def pilot : Pilot where
  g x := if srad x ≤ 4.3 then inlet x else Iris.star x
  mass := Iris.mass
  spin := Iris.spin
  width := width

theorem pilot_inlet (hx : srad x ≤ 4.4) : pilot.g x = inlet x := by
  rcases le_or_gt (srad x) 4.3 with h|h
  · exact ite_eq_left h
  · rw [overlap ⟨by karith [h], hx⟩]
    exact ite_eq_right (not_le_of_gt h)

theorem pilot_star (hx : 4.2 ≤ srad x) : pilot.g x = Iris.star x := by
  rcases le_or_gt (srad x) 4.3 with h|h
  · rw [← overlap ⟨hx, by karith [h]⟩]
    exact ite_eq_left h
  · exact ite_eq_right (not_le_of_gt h)

theorem pilot_lifts : LiftsOn pilot.g (extAF width) := by
  have r : LiftsOn srad (extAF width) := model_srad.lifts.mono (subset_univ _)
  refine LiftsOn.glue₂ (.lt r (.const 4.4)) (.lt (.const 4.2) r)
    (fun _ _ => or_iff_not_imp_left.mpr (fun h =>
      lt_of_lt_of_le (by karith) (le_of_not_gt h))) ?_ ?_
  · exact (inlet_reg.liftsOn.mono (fun _ h => ⟨h.1, Or.inl h.2.le⟩)).congr
      (fun _ h => (pilot_inlet h.2.le).symm)
  · exact (Iris.Glow.lifts.mono (fun _ h => h.2.le)).congr (fun _ h => (pilot_star h.2.le).symm)

variable [AFTheory]

theorem caliber (hx : x ∈ extAF width) (hr : ExactPrice (-p) (srad x)) :
    Caliber pilot.g x p := by
  rcases le_total (srad x) 4.25 with h|h
  · have hc : x ∈ cape := ⟨hx, Or.inl (by karith [h])⟩
    have e : p = 0 := by kgrow [cape_price hc, hr]
    subst p
    apply (caliber_cape hc).congr
    · intro y hy
      have t := small (high_srad (disc_anti (by karith [Crest.width_pos]) hy))
      exact (pilot_inlet (by karith [(abs_le.mp t).2, h])).symm
    · exact fun _ e => (pilot_inlet (by karith [e, h])).symm
  · apply (caliber_end h hr (by kgrow [h, hr])).congr
    · intro y hy
      exact (pilot_star (clear_past h hr (disc_anti (by karith [Crest.width_pos]) hy))).symm
    · exact fun _ e => (pilot_star (by karith [e, h])).symm

private theorem caliber_exists (hx : x ∈ extAF width) : ∃ p, Caliber pilot.g x p :=
  let ⟨_, _, h⟩ := exists_cost Crest.width_pos.le hx
  ⟨_, caliber hx h⟩

omit [Gear] [Morn.Ready] [AFTheory] in
theorem pilot_spin : ExactPrice T.sVal pilot.spin := by
  have h := spin_price.add (Iris.Glow.spin_price.high (by eprice []))
  rw [add_sub_cancel] at h
  exact h

omit [Gear] [Morn] [Morn.Ready] [Iris] [Iris.Glow] [AFTheory] in
private theorem far_mem (hx : 6 ≤ srad x) : x ∈ extAF width :=
  Or.inl (by karith [hx])

theorem weather : Weather pilot (s 260) T.sVal where
  close _ hx _ h := (caliber hx h).bound
  far _ hx := by
    obtain ⟨_, hp, hr⟩ := exists_cost Crest.width_pos.le (far_mem hx)
    have h := le_trans (show (4.2 : K) ≤ 6 by karith) hx
    rw [pilot_star h]
    exact (star_cost h hr hp).mono (by karith [hp])
  far_even _ hx := by
    obtain ⟨_, hp, hr⟩ := exists_cost Crest.width_pos.le (far_mem hx)
    have h := le_trans (show (4.2 : K) ≤ 6 by karith) hx
    rw [pilot_star h]
    exact (timeEven_price (minus_spin h hr hp)).mono (by eprice [hp])

theorem pilot_tail : pilot.HasTail := by
  obtain ⟨e, g, k, m⟩ := Iris.Glow.tail
  refine ⟨e, g, k, fun x hx hr => ?_⟩
  have h : 4.2 ≤ srad x := by
    by_contra! hu
    have hl := AF_lower hx
    have c : ExactPrice 0 (srad x) := by kgrow [hu, hl]
    kgrow [hr, c]
  rw [pilot_star h]
  exact m x (extAF_mono Crest.width_pos.le hx) hr

theorem worthy : pilot.Worthy where
  width := Crest.width_pos.le
  mass := Iris.Glow.mass_price.high (by eprice [])
  spin := pilot_spin.price.high (by eprice [])
  symm _ hx := let ⟨_, h⟩ := caliber_exists hx; h.symm
  toric _ hx := let ⟨_, h⟩ := caliber_exists hx; h.toric
  even _ hx := let ⟨_, h⟩ := caliber_exists hx; h.even
  reg := {
    lifts := pilot_lifts
    hol _ hx := by
      obtain ⟨_, _, hr⟩ := exists_cost Crest.width_pos.le hx
      rw [discAF_eq hr]
      exact (caliber hx hr).hol
  }
  far _ hx := by
    obtain ⟨_, _, hr⟩ := exists_cost Crest.width_pos.le (far_mem hx)
    apply (Iris.Glow.hol _ (show 4.2 ≤ _ by karith [hx])).congr
    rw [discAF_eq hr, zero_sub]
    exact fun _ hy => (pilot_star (clear_past (by karith [hx]) hr hy)).symm
  close := ⟨_, by eprice [], weather.close⟩
  tail := pilot_tail
  ricci _ hx := let ⟨_, h⟩ := caliber_exists hx; h.vacuum
  width_lo := by change _ ≤ width; unfold width; eprice []
  width_hi := by change width ≤ _; unfold width; eprice []
  spin_ne := pilot_spin.ne_zero
  spin_cost := pilot_spin.inv.price.mono (by eprice [])

@[instance_reducible] def beacon : Beacon where
  pilot := pilot

attribute [local instance] aurora beacon

theorem beaconOK : Wave.BeaconOK := ⟨worthy⟩

variable [Iris.Mass]

omit [AFTheory] in
theorem moored : Moored where
  far _ hx := pilot_star hx
  mass := .of_forall rfl

omit [AFTheory] in
theorem round (h : Landfall x) :
    G.Aurora.round x = (polarJac x)ᵀ * pilot.g (polar x) * polarJac x := by
  have hu : x 2 ≤ 4.4 := by
    have a : x 2 + buoy (x 3) ≤ 3.01 := (yard_range h.yard).2
    karith [a, (abs_le.mp (buoy_abs (x 3))).1]
  have e : Shoal.slope (swell (polar x)) = light (swell (polar x)) :=
    blend_one (by karith [pos, h.clears])
  change chart above (chart polar Shoal.slope) x = _
  rw [h.pull, pilot_inlet (by rwa [srad_polar h.dom])]
  simp only [inlet, chart, jac_polar, e]

theorem auroraOK : G.Aurora.OK where
  pilot := worthy.toGood
  mass := Iris.Mass.reads
  gap := rfl
  spin := pilot_spin
  weather := weather
  match_round _ h k := round ⟨h, k⟩

end Faro

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Faro.beacon
  SmoothBranching.ADS.Ext.Harbor.Faro.beaconOK
  SmoothBranching.ADS.Ext.Harbor.Faro.moored
  SmoothBranching.ADS.Ext.Harbor.Faro.auroraOK

end

/-! ## Carrying the compact coordinates into the round pilot -/

open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Shoal Set Cal Filter
open scoped Gear

namespace Warp
open scoped KArith.Vector
variable [Request] [Design] [Block]

/-- Turn off the shift near the exit to the outer solution. -/
def taper (x : KV 4) : K := K.smoothTransition ((4.30 - srad x) * 20)

variable {x y : KV 4}

theorem taper_one (h : srad x ≤ 4.25) : taper x = 1 :=
  K.smoothTransition.one_of_one_le (by karith [h])

theorem taper_price (x : KV 4) : Price 0 (taper x) :=
  Price.smoothTransition _

theorem taper_hol [Gear] (hx : Low 0 (srad x)) :
    Hol taper (disc 0 x) :=
  (hol_smoothTransition ((4.30 - srad x) * 20)).comp
    (((Hol.const _).sub (hol_srad hx)).mul (.const _))
    (fun _ hy => by
      rw [mem_disc, ← sub_mul, sub_sub_sub_cancel_left]
      rw [← add_zero (0:ℝ)]
      exact (high_srad hy).sub_symm.mul_price (by kgrow []))

variable [Morn] [Iris]

def band : Shift := blend Iris.shift Iris.wisp

def ribbon (x : KV 4) := taper x • band x

/-- Before screw, the round chart out of unrounded compact
coordinates. -/
def slip (x : KV 4) := ebb (slide ribbon x)

theorem ribbon_on (h : srad x ≤ 4.25) : ribbon x = band x := by
  rw [ribbon, taper_one h, one_smul]

theorem ribbon_over (h : 2*κ ≤ level x) : ribbon x = taper x • Iris.wisp x :=
  congrArg _ (blend_one h)

variable [Gear] [Morn.Ready] [Iris.Glow]

theorem band_reg : RegularZ width band (wide 4.4) :=
  blend_reg (Iris.Glow.early.reg wide_lagoon) (Iris.Glow.lit.reg outer_lagoon)

theorem ribbon_hol (hx : x ∈ wide 4.4) : Hol ribbon (disc width x) :=
  ((taper_hol (wide_low hx)).mono (disc_anti Crest.width_pos.le)).smul
    (band_reg.hol _ hx)

omit [Iris.Glow] [Morn.Ready] in
private theorem band_fixed (hx : x ∈ wide 4.4)
    (e : veil y = veil x)
    (a : Iris.shift y = Iris.shift x)
    (b : x ∈ outer 4.4 → Iris.wisp y = Iris.wisp x) :
    band y = band x := by
  unfold band blend
  rw [e, a]
  by_cases h : veil x = 0
  · rw [h, zero_smul, zero_smul]
  rw [b (veil_active hx h)]

theorem band_sym : SymShift (wide 4.4) band where
  time t _ h := band_fixed h (veil_time ..) (Iris.Glow.early.sym.time t h)
    (fun _ => Iris.Glow.lit.sym.time t ‹_›)
  axial z _ h := band_fixed h (veil_axial h z) (Iris.Glow.early.sym.axial z h)
    (fun _ => Iris.Glow.lit.sym.axial z ‹_›)
  odd x hx := by
    unfold band blend
    rw [veil_flip hx, Iris.Glow.early.odd _ hx, smul_neg, neg_add]
    by_cases h : veil x = 0
    · rw [h, zero_smul, zero_smul, neg_zero]
    rw [Iris.Glow.lit.odd _ (veil_active hx h), smul_neg]

theorem ribbon_sym : SymShift (wide 4.4) ribbon where
  time t _ h := by unfold ribbon taper; rw [srad_shiftT, band_sym.time t h]
  axial z _ h := by unfold ribbon taper; rw [srad_rot, band_sym.axial z h]
  odd _ h := by unfold ribbon taper; rw [srad_parity, band_sym.odd h, smul_neg]

omit [Morn.Ready] in
theorem band_small (hx : x ∈ wide 4.4) : Price (2*T.hVal-width) (band x) := by
  have a := Iris.Glow.early.small _ hx
  by_cases e : veil x = 0
  · rw [band, blend_zero e]
    exact a
  have b := Iris.Glow.lit.small _ (veil_active hx e)
  rw [← zero_add (2*_ - _)]
  exact ((complement_price _).smul a).add ((veil_price _).smul b)

omit [Morn.Ready] in
theorem ribbon_small (hx : x ∈ wide 4.4) : Price (2*T.hVal-width) (ribbon x) := by
  rw [← zero_add (2*_ - _)]
  exact (taper_price _).smul (band_small hx)

theorem drift (hx : x ∈ wide 4.4) :
    Drift width (2*T.hVal-width) (slide ribbon) x :=
  drift_slide Crest.width_pos.le (by unfold width; eprice [])
    (wide_lagoon.upper hx) (ribbon_hol hx)
    (fun _ hy => ribbon_small (wide_cove.thick hx hy))

theorem slip_hol (hx : x ∈ wide 4.4) : Hol slip (disc width x) :=
  (ebb_reg.hol _ trivial).comp (drift hx).hol (drift hx).maps

theorem slip_disc (hx : x ∈ wide 4.4) :
    MapsTo slip (disc width x) (disc width (slip x)) :=
  (facts.fromRaw.disc heightWidth_le _).comp (drift hx).maps

theorem slip_jac (hx : x ∈ wide 4.4) :
    Price 0 (Jac slip x) ∧ Low 0 (Jac slip x).det := by
  have a := drift hx
  have b := ebb_drift (slide ribbon x)
  unfold slip
  rw [Jac_comp b.isChart.nice a.isChart.nice, Matrix.det_mul, ← add_zero (0:ℝ)]
  exact ⟨b.jac_price.mul a.jac_price, b.low.mul a.low⟩

theorem slip_time (hx : x ∈ wide 4.4) (t : K) :
    slip (shiftT t x) = shiftT t (slip x) := by
  rw [slip, ribbon_sym.slide_time _ _ hx]
  exact facts.fromRaw.shift ..

omit [Iris.Glow] [Iris] in
private theorem ebb_axial (hx : x ∈ wide 4.4) (z : K) :
    ebb (rot z x) = rot z (ebb x) := by
  have b : 0 < srad (ebb x) := positive (low_disc (wide_low hx) (facts.fromRaw.high x))
  apply swell_injective
  rw [swell_axial b]
  simp only [swell, ebb, facts.right]

theorem slip_axial (hx : x ∈ wide 4.4) (z : K) :
    slip (rot z x) = rot z (slip x) := by
  rw [slip, ribbon_sym.slide_axial _ _ hx]
  exact ebb_axial (wide_cove.slide_mem _ hx) z

/-- Through and slightly past the raw weld. -/
def bank : Set (KV 4) :=
  {x | 0 < srad x ∧ x ∈ within 4.365 ∧ Shore (11.8*κ) (level x)}

section
omit [Iris] [Iris.Glow]

section
omit [Gear] [Morn.Ready]

theorem bank_intro (hl : 0 < srad x) (hu : srad x ≤ 4.365) (hd : 11.8*κ ≤ level x) :
    x ∈ bank :=
  ⟨hl, Or.inl hu, .of_le hd⟩

theorem bank_level (hx : x ∈ bank) : 11.5*κ ≤ level x := by
  rcases hx.2.2 with h|h
  · karith [h, pos]
  · have a : ExactPrice width (0.1*κ) := by kgrow []
    have t := h.abs_lt a.low
    rw [abs_of_nonneg (show 0 ≤ 0.1*κ by karith [pos])] at t
    karith [(abs_lt.mp t).2, pos]

theorem bank_high (hx : x ∈ bank) : 2*κ ≤ level x := by
  karith [bank_level hx, pos]

theorem bank_upper (hx : x ∈ bank) : srad x ≤ 4.366 := by
  karith [within_bound hx.2.1, tiny, south_small]

theorem bank_outer (hx : x ∈ bank) : x ∈ outer 4.4 :=
  outer_mem.mpr ⟨.of_le (by karith [bank_upper hx]),
    hx.1, .of_le (by karith [bank_high hx, pos])⟩

end

theorem bank_wide (hx : x ∈ bank) : x ∈ wide 4.4 :=
  outer_wide (bank_outer hx)

theorem bank_cove : Cove width bank where
  thick _ hx _ hy :=
    have u := wide_low (bank_wide hx)
    ⟨positive (low_disc u (disc_anti Crest.width_pos.le hy)),
      Shore.trans (Or.inr (high_srad hy)) hx.2.1,
      hx.2.2.trans (Or.inr (level_high u hy).sub_symm)⟩
  time _ _ hx := by
    simp only [bank, within, mem_ofPred_eq, level, srad_shiftT, rise_time]
    exact hx
  axial _ _ hx := by
    simp only [bank, within, mem_ofPred_eq, level, srad_rot, rise_axial _ hx.1]
    exact hx
  flip _ hx := by
    simp only [bank, within, mem_ofPred_eq, level, srad_parity, rise_flip hx.1]
    exact hx

theorem ebb_level_bound (hx : x ∈ bank) :
    srad (ebb x) ∈ Icc (3 + 11.5*κ) 4.367 := by
  have ⟨a, b⟩ : -0.00001 ≤ srad (ebb x) - srad x ∧ srad (ebb x) - srad x ≤ 0.00001 :=
    abs_le.mp (small (high_srad (facts.fromRaw.high x)))
  refine ⟨?_, by karith [b, bank_upper hx]⟩
  rcases le_total (srad x) 3.59 with h|h
  · have e := ebb_level (x := x) ⟨by karith [wide_lower (bank_wide hx)], h⟩
    karith [e, bank_level hx]
  · karith [h, a, tiny, south_small]
end

omit [Iris.Glow] in
theorem slip_bound (hx : x ∈ bank) :
    srad (slip x) ∈ Icc (3 + 11.5*κ) 4.367 :=
  ebb_level_bound (bank_cove.slide_mem _ hx)

/-- The stationary comparison, unrounded but before the screw change. -/
def glow : Pot := chart (slide ribbon) light

theorem glow_hol (hx : x ∈ bank) : Hol glow (disc width x) :=
  let d := drift (bank_wide hx)
  holChart d.hol (light_belt.hol _ (outer_cove.slide_mem _ (bank_outer hx))) d.maps

theorem glow_toric (hx : x ∈ bank) : ToricAt glow x :=
  wide_cove.toric (bank_wide hx) (fun _ h => ⟨_, (drift h).hol⟩)
    ribbon_sym.slide_time ribbon_sym.slide_axial
    (light_belt.toric _ (outer_cove.slide_mem _ (bank_outer hx)))

theorem glow_reversible (hx : x ∈ bank) : ReversibleAt glow x :=
  wide_cove.reversible (bank_wide hx) (fun _ h => ⟨_, (drift h).hol⟩)
    (ribbon_sym.slide_rev wide_cove)
    (light_belt.rev _ (outer_cove.slide_mem _ (bank_outer hx)))

theorem slip_pilot (hx : x ∈ bank) :
    chart slip Faro.pilot.g x = glow x := by
  have h := Faro.pilot_inlet (x := slip x) (by karith [(slip_bound hx).2])
  rw [chart_congr EventuallyEq.rfl h, Faro.inlet,
    ← chart_comp ⟨_, (swell_drift _).hol⟩ ⟨_, slip_hol (bank_wide hx)⟩]
  simp only [swell, slip, ebb, facts.right, glow]

theorem glow_lit (hx : x ∈ bank) (hr : srad x ≤ 4.249) : glow x = Morn.lit x := by
  have e : slide ribbon =ᶠ[nhdsZ x] slide Iris.wisp :=
    mem_nhdsZ.mpr ⟨width, fun y hy => by
      have h := small ((high_srad hy).mono Crest.width_pos.le)
      change slide ribbon y = _
      unfold slide
      rw [ribbon_over (bank_high (bank_cove.thick hx hy)),
        taper_one (by karith [hr, (abs_le.mp h).2]), one_smul]⟩
  rw [glow, chart_congr e rfl]
  exact Iris.Glow.lit.cancel outer_lagoon (bank_outer hx)

section Far
omit [Iris.Glow] [Iris]

/-- Collar where AF normalization gives access to zero-fee discs. -/
def Isle (x : KV 4) : Prop := srad x ∈ Icc 4.21 4.37

omit [Morn] [Morn.Ready] in
theorem Isle.range (hx : Isle x) (hy : y ∈ disc 0 x) :
    srad y ∈ Icc 4.2 4.38 :=
  let t := abs_le.mp (small (high_srad hy))
  ⟨by karith [t.1, hx.1], by karith [t.2, hx.2]⟩

theorem Isle.over (hx : Isle x) (hy : y ∈ disc 0 x) :
    y ∈ outer 4.4 ∧ 2*κ ≤ level y := by
  obtain ⟨a, b⟩ := hx.range hy
  have h := outer_of_far (x := y) (r := 4.4)
    (by karith [a]) (Or.inl (by karith [b]))
  exact ⟨h, by unfold level; karith [a, (rise_size h.2.1).2, tiny, south_small]⟩

theorem Isle.outer (hx : Isle x) : x ∈ Harbor.outer 4.4 :=
  (hx.over mem_disc_self).1

omit [Morn] [Morn.Ready] [Gear] in
theorem Isle.radius (hx : Isle x) : ExactPrice 0 (srad x) := by kgrow [hx.1, hx.2]

end Far

omit [Morn.Ready] in
theorem Isle.wisp_price (hx : Isle x) (hy : y ∈ disc 0 x) :
    Price (2*T.hVal) (Iris.wisp y) :=
  (Iris.Glow.wisp_far _ ⟨by karith [(hx.range hy).1], (hx.range hy).2⟩).2

theorem Isle.drift (hx : Isle x) : Drift 0 (2*T.hVal) (slide ribbon) x := by
  have h := (Iris.Glow.wisp_far x ⟨by karith [hx.1], by karith [hx.2]⟩).1
  exact drift_slide le_rfl height_price_pos hx.radius.price
    (((taper_hol hx.radius.low).smul h).congr (fun _ hy => (ribbon_over (hx.over hy).2).symm))
    (fun y hy => by
      rw [ribbon_over (hx.over hy).2, ← zero_add (2*_)]
      exact (taper_price _).smul (hx.wisp_price hy))

theorem Isle.cost (hx : Isle x) : Price (2*T.hVal) (glow x - kerr x) := by
  have g := hx.drift.chart_cost (kerr_hol (outer_lagoon.lower hx.outer))
    (fun _ hy => kerr_price (outer_lagoon.lower (hx.over hy).1))
  rw [sub_zero] at g
  exact (chart_cost hx.drift.jac_price
    (light_belt.close _ (outer_cove.slide_mem _ hx.outer))).sub_trans g

theorem Isle.hol [Screen.AFTheory] (hx : Isle x) : Hol glow (disc 0 x) := by
  have h := Iris.Glow.hol x (show 4.2 ≤ _ by karith [hx.1])
  have e : ExactPrice (-0) (srad x) := by rw [neg_zero]; exact hx.radius
  rw [Screen.discAF_eq e, sub_zero] at h
  have t : Hol light (disc 0 x) := h.congr (fun y hy =>
    Iris.Glow.match_end y ⟨(hx.range hy).1, by karith [(hx.range hy).2]⟩)
  exact holChart hx.drift.hol t (fun _ hy =>
    (mem_disc.mp (hx.drift.maps hy)).sub_trans hx.drift.inside)

theorem glow_cost (hx : x ∈ bank) : Price (2*T.hVal) (glow x - kerr x) := by
  rcases le_total (srad x) 4.249 with h|h
  · rw [glow_lit hx h]
    exact lit_belt.close _ (bank_outer hx)
  · exact Isle.cost ⟨by karith [h], by karith [bank_upper hx]⟩

theorem glow_jet [Screen.AFTheory] (hx : x ∈ bank)
    (hr : srad x ∈ Icc 3.19 4.4) (j : ℕ) (hj : j ≤ s 210) (v) (hv : Price 0 v) :
    Price (2*T.hVal) (iterZ j (glow - kerr) x v) := by
  rcases le_total (srad x) 4.24 with h|h
  · have e : glow - kerr =ᶠ[nhdsZ x] Morn.lit - kerr :=
      mem_nhdsZ.mpr ⟨width, fun y hy => congrArg (· - kerr y) (glow_lit (bank_cove.thick hx hy)
        (by karith [h, (abs_le.mp (small ((high_srad hy).mono Crest.width_pos.le))).2]))⟩
    rw [iterZ_congr e]
    exact Morn.Ready.far x hr j hj v hv
  · have b (y) (hy : y ∈ disc 0 x) : Isle y :=
      let t := abs_le.mp (small (high_srad hy))
      ⟨by karith [t.1, h], by karith [t.2, bank_upper hx]⟩
    have t := ((b _ mem_disc_self).hol.sub (kerr_hol (by karith [h]))).price_iterZ_disc'
      (fun y hy => (b y hy).cost) mem_disc_self j hv
    rw [sub_zero, mul_zero, add_zero] at t
    exact t

/-! ## Continuation -/

theorem band_drift (hx : x ∈ wide 4.4) :
    Drift width (2*T.hVal-width) (slide band) x :=
  drift_slide Crest.width_pos.le (by unfold width; eprice [])
    (wide_lagoon.upper hx) (band_reg.hol _ hx)
    (fun _ hy => band_small (wide_cove.thick hx hy))

omit [Morn.Ready] in
theorem band_change (hx : x ∈ wide 4.4) (hc : ExactPrice 0 (cylrad x)) :
    Price Morn.toll (band x - Iris.shift x) := by
  by_cases h : veil x = 0
  · rw [band, blend_zero h, sub_self]
    exact .zero
  have a := Iris.Glow.agree _ (veil_active hx h) hc
  have e : band x - Iris.shift x = veil x • (Iris.wisp x - Iris.shift x) := by
    rw [band, blend, sub_smul, one_smul, smul_sub]
    abel
  rw [e, ← zero_add Morn.toll]
  exact (veil_price _).smul a

theorem band_polar (hx : x ∈ wide 4.4) (hc : ExactPrice 0 (cylrad x)) :
    Price (2*T.hVal) (band x) :=
  price_of_diff
    ((band_change hx hc).mono ((show 2*T.hVal ≤ s 410 by eprice []).trans Morn.Ready.toll_large))
    (Iris.Glow.early.polar _ hx hc)

def wake : Pot := chart (slide band) Shoal.slope

theorem wake_reg : RegularZ width wake (wide 4.4) :=
  regChart
    ⟨lifts_slide band_reg.lifts, fun _ hx => (band_drift hx).hol⟩
    slope_reg (wide_cove.slide_mem _) (fun _ hx => (band_drift hx).maps)

theorem wake_symm (hx : x ∈ wide 4.4) : (wake x).IsSymm :=
  chart_symm (slope_symm (wide_cove.slide_mem _ hx))

theorem wake_toric (hx : x ∈ wide 4.4) : ToricAt wake x :=
  wide_cove.toric hx (fun _ h => ⟨_, (band_drift h).hol⟩)
    band_sym.slide_time band_sym.slide_axial
    (slope_toric _ (wide_cove.slide_mem _ hx))

omit [Morn] [Morn.Ready] [Iris] [Iris.Glow] in
private theorem cyl_disc (h : ExactPrice 0 (cylrad x)) (hy : y ∈ disc width x) :
    ExactPrice 0 (cylrad y) := by
  obtain ⟨_, a, b⟩ := mem_disc.mp hy
  have t := h.add (show High 0 (cylrad y - cylrad x) from
    ⟨_, Crest.width_pos.trans a, price_cylrad_sub b⟩)
  rwa [add_sub_cancel] at t

private theorem band_correct (hx : x ∈ wide 4.4)
    {D g t} (hx' : x ∈ D) (u : ShiftGood D g t)
    (c : Lagoon D) (b : Belt D g)
    (h : ∀ y ∈ disc width x, Price Morn.toll (band y - t y)) :
    Price (Morn.toll-width) (chart (slide band) (shifted t g) x - g x) := by
  have db := band_drift hx
  have dt := u.drift c hx'
  have bg := u.belt c b
  have cost (y) (hy : y ∈ disc width x) :=
    slide_cost (wide_lagoon.upper (wide_cove.thick hx hy)) (h y hy)
  rw [← u.cancel c hx']
  apply chart_change db.jac_price dt.jac_price
    (bg.cheap c (c.slide_mem _ hx')) (jac_cost db.hol dt.hol cost)
  simpa only [zero_add] using (bg.hol _ hx').price_sub_disc
    (fun _ hy => bg.cheap c (c.thick hx' hy))
    db.inside dt.inside (cost _ mem_disc_self)

theorem continuity_cost (hx : x ∈ wide 4.4) (hc : ExactPrice 0 (cylrad x)) :
    Price (Morn.toll-width) (wake x - Morn.early x) := by
  have a (y) (hy : y ∈ disc width x) :=
    band_change (wide_cove.thick hx hy) (cyl_disc hc hy)
  have e : Price (Morn.toll-width) (chart (slide band) dawn x - Morn.early x) :=
    band_correct hx hx Iris.Glow.early wide_lagoon early_belt a
  have equiv : veil (slide band x) = veil x := by
    rw [slide, veil_axial (wide_cove.time _ hx), veil_time]
  rw [wake, Shoal.slope, blend_chart equiv]
  by_cases h : veil x = 0
  · rw [blend_zero h]
    exact e
  have hx' := veil_active hx h
  have b := band_correct hx hx' Iris.Glow.lit outer_lagoon lit_belt (fun y hy =>
    (a y hy).sub_trans (Iris.Glow.agree _ (outer_cove.thick hx' hy) (cyl_disc hc hy)).sub_symm)
  have op := Morn.Ready.opening _ (outer_mono (by karith) hx')
  have d : Price (Morn.toll-width) (chart (slide band) light x - Morn.early x) :=
    b.sub_trans (op.mono (by karith [Crest.width_pos]))
  have eq (f g : Pot) (m : KMat 4 4) : blend f g x - m =
      (1 - veil x) • (f x - m) + veil x • (g x - m) := by
    unfold blend
    kmodule K
  rw [eq, ← zero_add (_ - _)]
  exact ((complement_price _).smul e).add ((veil_price _).smul d)

/-! ## Description in the optical band -/

def mark (q : K × K) := vec4 (0 : K) 0 q.1 q.2
def reed (q : K × K) := band (polar (mark q))

def cross (x : KV 4) : KV 4 :=
  let t := band (polar x)
  vec4 (x 0 + t.1) (x 1 + t.2) (x 2 - buoy (x 3)) (x 3)

open G.Aurora (yard)

omit [Morn] [Morn.Ready] [Iris] [Iris.Glow] [Gear] in
private theorem hol_mark {U} : Hol mark U := by
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact Hol.const _
  · exact Hol.const _
  · exact Hol.id.fst
  · exact Hol.id.snd

omit [Morn] [Morn.Ready] [Iris] [Iris.Glow] [Gear] in
theorem mark_disc (p : ℝ) (q : K × K) : MapsTo mark (disc p q) (disc p (mark q)) := by
  intro y hy
  obtain ⟨a, b⟩ := high_prod_iff.mp (mem_disc.mp hy)
  have h : High p ((0:K) - 0) := by rw [sub_self]; exact .zero
  refine high_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact h
  · exact h
  · exact a
  · exact b

theorem angular_hol (hx : x ∈ yard) :
    Hol (fun y => band (polar y)) (disc width x) := by
  have a := (band_reg.hol _ (yard_maps hx)).comp
    ((hol_polar x).mono (disc_anti Crest.width_pos.le))
    (fun _ => polar_high (yard_price hx) Crest.width_pos.le)
  exact a

variable {q : K × K}

theorem reed_hol (h : mark q ∈ yard) : Hol reed (disc width q) :=
  (angular_hol h).comp hol_mark (mark_disc ..)

theorem reed_cost (h : mark q ∈ yard) : Price (2*T.hVal) (reed q) :=
  band_polar (yard_maps h) (yard_cyl h)

theorem baseline {r : K} (h : mark (r, 0) ∈ yard) : reed (r, 0) = 0 := by
  have e : rev (polar (mark (r, 0))) = polar (mark (r, 0)) := by
    simp only [← polar_polarRev, polarRev, mark, vec4_0, vec4_1, vec4_2, vec4_3, neg_zero]
  have s := band_sym.reverse wide_cove (yard_maps h)
  rw [e] at s
  exact neg_eq_self.mp s.symm

theorem reed_at (hx : polar x ∈ wide 4.4) :
    reed (x 2, x 3) = band (polar x) := by
  have e : mark (x 2, x 3) = AxK.shiftZ (-x 1) (shiftT (-x 0) x) := by
    exact ext4 (add_neg_cancel _).symm (add_neg_cancel _).symm rfl rfl
  rw [reed, e, polar_shiftZ, polar_shiftT,
    band_sym.axial _ (wide_cove.time _ hx), band_sym.time _ hx]

theorem cross_hol (hx : x ∈ yard) : Hol cross (disc width x) := by
  have a := angular_hol hx
  have b := (buoy_hol (x 3)).comp (Hol.id.apply 3) (U := disc width x)
    (fun _ h => high_pi_iff.mp (disc_anti heightWidth_le h) 3)
  refine hol_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact (Hol.id.apply 0).add a.fst
  · exact (Hol.id.apply 1).add a.snd
  · exact (Hol.id.apply 2).sub b
  · exact Hol.id.apply 3

omit [Morn.Ready] [Iris.Glow] in
private theorem cross_eq (x : KV 4) :
    polar (above (cross x)) = slide band (polar x) := by
  rw [slide, ← polar_shiftT, ← polar_shiftZ]
  simp only [above, cross, vec4_0, vec4_1, vec4_2, vec4_3, sub_add_cancel]
  rfl

theorem round_trip (hx : x ∈ yard) :
    chart cross (chart above sky) x = chart polar wake x := by
  rw [← chart_comp ⟨_, above_hol _⟩ ⟨_, cross_hol hx⟩]
  have d : HolAt above (cross x) := ⟨_, above_hol _⟩
  have e : HolAt (fun y => above (cross y)) x := d.comp ⟨_, cross_hol hx⟩
  rw [sky, ← chart_comp (polar_holAt _) e, funext cross_eq, wake]
  exact chart_comp ⟨_, (band_drift (yard_maps hx)).hol⟩ (polar_holAt _) _

end Warp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
