module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.Berth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDirection

/-!
# Exterior metric estimates through the wall

For the calibrated compactified metric (`suit`, i.e. `Aria.g` with
`Tune.aria`). Estimates from the compact region to the wall halo,
including comparison with several references. These will also be
needed for the real fields through and even beyond the iteration.

Tools:

* Analytic width on windows (at spatial scale the annulus,
  but also through larger temporal scales).
* Multipole estimates for the pilot. In particular absolute
  accuracy versus Schwarzschild after using the correct mass.
* Reaching the wall and a little beyond by analyticity.
* Slot arithmetic: paying with analytic width for derivatives
  in many places, but using stronger low derivative estimates
  in others.

The region for the compactification estimates is typically
`Deck` (which includes a wall halo).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Analytic estimates in window variables

Tools for the through-wall metric estimates. The window has size
about the spatial radius, at unit time scale.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

open Filter

variable {x y z : KV 4} {ρ w p q : ℝ} {n : ℕ}

/-- Window shifts at width w. -/
structure Drift (ρ w : ℝ) (x y : KV 4) : Prop where
  time : High w (y 0 - x 0)
  space : High (w+ρ) (ksp y - ksp x)

def port (ρ w : ℝ) (x : KV 4) : Set (KV 4) := {y | Drift ρ w x y}

/-- Unit variation in a window. -/
def Probe (ρ : ℝ) (v : KV 4) : Prop :=
  Price 0 (v 0) ∧ Price ρ (ksp v)

namespace Drift

lemma self : Drift ρ w x x :=
  ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

lemma mono (h : Drift ρ w x y) (hp : p ≤ w) : Drift ρ p x y :=
  ⟨h.time.mono hp, h.space.mono (add_le_add_left hp _)⟩

lemma trans (h : Drift ρ w x y) (g : Drift ρ w y z) : Drift ρ w x z where
  time := by simpa only [sub_add_sub_cancel] using g.time.add h.time
  space := by simpa only [sub_add_sub_cancel] using g.space.add h.space

lemma symm (h : Drift ρ w x y) : Drift ρ w y x :=
  ⟨by simpa only [neg_sub] using h.time.neg, by simpa only [neg_sub] using h.space.neg⟩

lemma of_disc (hw : w ≤ p) (hρ : w+ρ ≤ p) (d : y ∈ disc p x) : Drift ρ w x y :=
  ⟨((mem_disc.mp d).apply 0).mono hw, (mem_disc.mp d).ksp.mono hρ⟩

lemma disc (h : Drift ρ w x y) (hc : 0 ≤ ρ) : y ∈ ZoomCalc.disc w x := by
  have e := h.time.ktx (h.space.mono (le_add_of_nonneg_right hc))
  rwa [ktx_sub, ktx_ksp, ktx_ksp] at e

lemma wide : WideZ (port ρ w x) :=
  ⟨_, fun _ h _ d => trans h (of_disc (le_max_left ..) (le_max_right ..) d)⟩

lemma neighbors : port ρ w x ∈ nhdsZ x :=
  mem_nhdsZ.mpr (wide.near self)

lemma reset (h : Drift ρ w x y) : ktx (x 0) (ksp y) ∈ ZoomCalc.disc (w+ρ) x := by
  have e := (High.zero (A := K)).ktx h.space
  have i := ktx_sub (x 0) (x 0) (ksp y) (ksp x)
  rw [sub_self, ktx_ksp] at i
  rwa [i] at e

lemma radial [AxK.Theory] (h : Drift ρ w x y) : High (w+ρ) (srad y - srad x) := by
  have g := high_srad_sub h.reset
  simpa only [srad, ksp_ktx] using g

lemma exact [AxK.Theory] (h : Drift ρ w x y) (hx : ExactPrice ρ (srad x)) (hw : 0 ≤ w) :
    ExactPrice ρ (srad y) := by
  have g := hx.add (h.radial.mono (le_add_of_nonneg_left hw))
  rwa [add_sub_cancel] at g

lemma line {v : KV 4} (hv : Probe ρ v) {t : K} (ht : High w t) : Drift ρ w x (x+t•v) where
  time := by
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (ht.mul_price hv.1).mono (add_zero w).ge
  space := by
    rw [ksp_add, add_sub_cancel_left]
    exact ht.smul_price hv.2

end Drift

lemma probe_valid (h : Price ρ (srad x)) (i) : Probe ρ (probe x i) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨(Ann.price_basis 0) 0, fun j => ?_⟩
    rw [ksp_apply, Ann.probe_time, Ann.basis, Pi.single_eq_of_ne j.succ_ne_zero]
    exact .zero
  | succ i =>
    constructor
    · rw [probe, Pi.single_eq_of_ne (Ne.symm i.succ_ne_zero)]
      exact .zero
    · rw [Ann.probe_test i.succ_ne_zero]
      exact (Ann.price_test h _).ksp

section
variable {A : Type} [Prices A] [Arcs A]

/-- Analytic through drift width w on a window with radius price ρ.
Field bounded with price p there. Each window derivative costs w. -/
structure Range (ρ w p : ℝ) (f : KV 4 → A) (x : KV 4) : Prop where
  hol : Hol f (port ρ w x)
  price : ∀ y, Drift ρ w x y → Price p (f y)

namespace Range
variable {f g : KV 4 → A}

lemma val (h : Range ρ w p f x) : Price p (f x) := h.price x .self

lemma mono (h : Range ρ w p f x) (hp : q ≤ p) : Range ρ w q f x :=
  ⟨h.hol, fun y d => (h.price y d).mono hp⟩

lemma width (h : Range ρ w p f x) (hp : w ≤ q) : Range ρ q p f x :=
  ⟨h.hol.mono (fun _ d => Drift.mono d hp), fun y d => h.price y (d.mono hp)⟩

variable [AddCommGroup A] [Module K A] [Cart A]

lemma add (a : Range ρ w p f x) (b : Range ρ w p g x) :
    Range ρ w p (fun y => f y + g y) x :=
  ⟨a.hol.add b.hol, fun y d => (a.price y d).add (b.price y d)⟩

lemma sub (a : Range ρ w p f x) (b : Range ρ w p g x) :
    Range ρ w p (fun y => f y - g y) x :=
  ⟨a.hol.sub b.hol, fun y d => (a.price y d).sub (b.price y d)⟩

lemma smul {k : KV 4 → K} (a : Range ρ w p k x) (b : Range ρ w q f x) :
    Range ρ w (p+q) (fun y => k y • f y) x :=
  ⟨a.hol.smul b.hol, fun y d => (a.price y d).smul (b.price y d)⟩

variable [ArcTheory]

lemma d (a : Range ρ w p f x) {v} (hv : Probe ρ v) :
    Range ρ w (p-w) (fun y => difZ f y v) x := by
  refine ⟨a.hol.hol_difZ_const Drift.wide _, fun y d =>
    a.hol.price_difZ_scaled a.price ?_⟩
  intro t ht
  rw [neg_neg, ← mul_smul]
  exact d.trans (.line hv (((mem_delta.mp ht).mul_price (Price.mon w)).mono (zero_add w).ge))

lemma jet (a : Range ρ w p f x) (v : Fin n → KV 4) (hv : ∀ i, Probe ρ (v i)) :
    Price (p-n*w) (iterZ n f x v) := by
  induction n generalizing p f with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact a.val
  | succ n ih =>
    rw [iterZ_succ', Nat.cast_succ, add_mul, one_mul, add_comm _ w, ← sub_sub]
    exact ih (a.d (hv _)) _ (fun i => hv i.castSucc)

lemma beat (a : Range ρ w p f x) (hx : Price ρ (srad x)) (hw : 0 ≤ w)
    (hp : q ≤ p-n*w) : Ann.Beat n q f x :=
  ⟨a.hol.atZ (Drift.wide.near Drift.self), fun _ hl _ =>
    (a.jet _ (fun _ => probe_valid hx _)).mono (hp.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hw) p))⟩

end Range
end

/-! ### Elementary ingredients -/

variable [AxK.Theory]

lemma port_srad (hx : Low ρ (srad x)) : Hol srad (port ρ 0 x) := by
  intro z a m
  simp only [srad]
  simpa only [srad, ksp_ktx] using
    (hol_srad hx ((Arc.const (x 0)).ktx a.ksp)
      (fun _ ht => zero_add ρ ▸ Drift.reset (m ht)))

lemma port_dr (hx : Low ρ (srad x)) : Hol dr (port ρ 0 x) := by
  intro z a m
  simp only [dr, srad]
  simpa only [dr, sdir, srad, ksp_ktx] using
    (hol_dr hx ((Arc.const (x 0)).ktx a.ksp)
      (fun _ ht => zero_add ρ ▸ Drift.reset (m ht)))

lemma port_rr (hx : Low ρ (srad x)) : Hol Ann.rr (port ρ 0 x) :=
  fun _ a m i j => ((port_dr hx a m).apply i).mul ((port_dr hx a m).apply j)

end

/-!
# The stationary contribution

Practical estimates in compact-unit and macro variables, including
absolute AF accuracy through two weighted derivatives (after using
the mass at infinity).
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

open Ann Filter

/-! ### AF black reference -/

variable {x y z : KV 4} {σ p w : ℝ} {μ : K}

lemma mink [AxK.Theory] : keta 4 = 1 - tt - tt := by
  ext i j
  rw [keta, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.sub_apply, tt,
    KerrK.square, Matrix.vecMulVec_apply, Matrix.one_apply,
    dt_eq, Pi.single_apply, Pi.single_apply]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i j; rw [ite_eq_left rfl, ite_eq_left rfl, Fin.val_zero, ite_eq_left rfl]; karith
    · subst i; rw [ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hj), ite_eq_right hj]; karith
  rw [ite_eq_right hi, zero_mul, sub_zero, sub_zero]
  split
  · exact ite_eq_right (fun e => hi (Fin.ext e))
  rfl

def twice (μ : K) (x : KV 4) := 2*μ*(srad x)⁻¹

lemma lapse_eq (μ : K) (x) : lapse μ x = 1 - twice μ x := by rw [Ann.lapse, div_eq_mul_inv, twice]

lemma ref_eq (μ : K) (x) :
    schwarz μ x = keta 4 + twice μ x • tt +
      (twice μ x / (1 - twice μ x)) • rr x :=
  rfl

lemma schwarz_eq [AxK.Theory] (h : 1 - twice μ x ≠ 0) :
    schwarz μ x = black μ x := by
  have g : twice μ x / (1 - twice μ x) = (1 - twice μ x)⁻¹ - 1 := by
    rw [div_eq_mul_inv]
    karith [mul_inv_cancel₀ h]
  rw [ref_eq, mink, black, lapse_eq, tan, g, neg_sub, sub_smul, sub_smul,
    one_smul, one_smul]
  abel

lemma D_pos : 0 < D := by eprice []

lemma lapse_ex (hm : Price D (μ-1)) (hx : 2.9 ≤ srad x) : ExactPrice 0 (1 - twice μ x) := by
  have e : μ-1 ≤ 0.01 := by kgrow [hm]
  have u : μ ≤ 1.01 := by karith [e]
  have i : 0 < srad x := by karith [hx]
  have tt : twice μ x ≤ 0.7 := by
    rw [twice]
    karith [hx * inv_pos.mpr i, u * inv_pos.mpr i, mul_inv_cancel₀ i.ne', inv_pos.mpr i]
  have p : Price 0 (twice μ x) := by rw [twice]; kgrow [hm, hx]
  kgrow [tt, p]

lemma one_mass : Price D (1 - (1:K)) := by rw [sub_self]; exact .zero

lemma fraction (a b : K) (ga : (1-a) ≠ 0) (gb : (1-b) ≠ 0) :
    a/(1-a) - b/(1-b) = (a-b)/((1-a)*(1-b)) := by
  rw [div_sub_div _ _ ga gb]
  congr 1
  karith

lemma reference_diff [AxK.Theory] (hm : Price D (μ-1)) (hx : 2.9 ≤ srad x) :
    Price D (schwarz μ x - schwarz 1 x) := by
  have p : Price D (twice μ x - twice 1 x) := by
    rw [twice, twice, ← sub_mul, ← mul_sub]
    kgrow [hm, hx]
  rw [ref_eq, ref_eq, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
    fraction _ _ (lapse_ex hm hx).ne_zero (lapse_ex one_mass hx).ne_zero]
  have m := p.div ((lapse_ex hm hx).mul (lapse_ex one_mass hx)).low
  exact ((p.smul (price_square price_dt)).mono (by karith)).add
    ((m.smul (price_square (price_dr x))).mono (by karith))

/-! ### Compact estimates -/

/-- Annulus with inverse radius price σ. Compact coordinates. -/
structure Hold (σ : ℝ) (x : KV 4) : Prop where
  ex : ExactPrice (-σ) (srad x)
  three : 3 ≤ srad x

namespace Hold

lemma cost (h : Hold σ x) : 0 ≤ σ := by kgrow [h.ex, h.three]

lemma inv (h : Hold σ x) : ExactPrice σ (srad x)⁻¹ := by simpa only [neg_neg] using h.ex.inv

lemma radial (h : Hold σ x) : 2.9 ≤ srad x := (by karith : (2.9:K) ≤ 3).trans h.three

variable [AxK.Theory]

lemma drift (h : Hold σ x) (d : Drift (-σ) 0 x y) :
    0.99 * srad x ≤ srad y := by
  have e : -(0.01*srad x) ≤ srad y - srad x := by kgrow [h.ex, h.three, d.radial]
  karith [e]

lemma near (h : Hold σ x) (d : Drift (-σ) 0 x y) : 2.9 ≤ srad y :=
  (by karith [h.three] : 2.9 ≤ 0.99*srad x).trans (h.drift d)

lemma far (h : Hold σ x) (hx : 6 ≤ srad x) (d : Drift (-σ) 0 x y) :
    Hold σ y where
  ex := d.exact h.ex le_rfl
  three := (by karith [hx] : 3 ≤ 0.99*srad x).trans (h.drift d)

omit [AxK.Theory] in
lemma six (h : Hold σ x) (hs : 0 < σ) : 6 ≤ srad x := by kgrow [h.ex,h.three,hs]

lemma schwarz_black (h : Hold σ x) (hm : Price D (μ-1)) :
    schwarz μ =ᶠ[nhdsZ x] black μ :=
  mem_of_superset (Drift.neighbors (ρ := -σ) (w := 0)) fun _ d =>
    schwarz_eq (lapse_ex hm (h.near d)).ne_zero

lemma black_hol [ArcTheory] (h : Hold σ x) (hm : Price D (μ-1)) :
    Hol (schwarz μ) (port (-σ) 0 x) := by
  have k : Hol (twice μ) (port (-σ) 0 x) :=
    (Hol.const _).mul ((port_srad h.ex.low).inv (fun _ d => Drift.exact d h.ex le_rfl))
  exact ((Hol.const _).add (k.smul (Hol.const _))).add
    ((k.div ((Hol.const _).sub k) (fun _ d => lapse_ex hm (h.near d))).smul (port_rr h.ex.low))

omit [AxK.Theory] in
lemma af_fin [Beacon] (h : Hold σ x) : x ∈ extAF Beacon.pilot.width :=
  Or.inl h.three

omit [AxK.Theory] in
lemma to_disc (h : Hold σ x) (d : Drift (-σ) w x y) :
    y ∈ discAF w x := by
  have m : High (w + -σ) (y-x) := by
    have p := (d.time.mono (by karith [h.cost] : w + -σ ≤ w)).ktx d.space
    rwa [ktx_sub, ktx_ksp, ktx_ksp] at p
  exact (h.inv.price.smul_high m).mono (by karith)

lemma price_spin (x : KV 4) : Price 0 (spinTerm (sdir x)) := by
  have a : Price 0 (axis (dr x)) := by
    intro i
    fin_cases i
    · exact Price.zero
    · exact (price_dr x 2).neg
    · exact price_dr x 1
    · exact Price.zero
  intro i j
  have p := ((price_dt i).mul (a j)).add ((a i).mul (price_dt j))
  exact ((show Price 0 (-2 : K) by zprice []).mul p).mono (by karith)

abbrev nug : ℝ := s 250

variable [Beacon] [Aurora] [Aurora.OK]

local notation "P" => Beacon.pilot

omit [AxK.Theory] in
lemma weather (h : Hold σ x) : Price (D+σ) ((P).g x - schwarz 1 x) :=
  (charge h.af_fin Aurora.OK.weather.close h.ex).mono (by karith)

lemma value (h : Hold σ x) : Price (2*σ+nug) ((P).g x - schwarz (P).mass x) := by
  rcases le_total σ nug with hh | hh
  · have p := ((h.weather.mono (show D ≤ D+σ by karith [h.cost])).sub
      (reference_diff mass_price h.radial)).mono (by eprice [hh] : 2*σ+nug ≤ D)
    rwa [sub_sub_sub_cancel_right] at p
  have i := h.inv.price.high ((by eprice [] : 0 < nug).trans_le hh)
  obtain ⟨e, _, b, f⟩ := Aurora.OK.pilot.tail
  have d := (b ((srad x)⁻¹, sdir x)
    ⟨i, show High _ (sdir x ⬝ᵥ sdir x - 1) by
      rw [dir_dot (by karith [h.three] : 0 < srad x), sub_self]
      exact .zero⟩).2
  rw [f x h.af_fin i, add_assoc, add_sub_cancel_left]
  exact ((((h.inv.price.pow 2).mul Aurora.OK.spin.price).smul (price_spin x)).mono
    (by eprice [])).add
    (((h.inv.price.pow 3).smul d).mono (by eprice [hh]))

variable [ArcTheory]

omit [AxK.Theory] [ArcTheory] in
lemma pilot_hol (h : Hold σ x) : HolAt (P).g x :=
  ((Aurora.OK.pilot.reg.hol x h.af_fin).mono (fun _ => h.to_disc)).atZ
    (Drift.wide.near Drift.self)

lemma far_hold (h : Hold σ x) (hs : 0 < σ) :
    Range (-σ) 0 (2*σ+nug) ((P).g - schwarz (P).mass) x where
  hol :=
    ((Aurora.OK.pilot.far x (h.six hs)).mono (fun _ => h.to_disc)).sub
      (h.black_hol mass_price)
  price _ d := (h.far (h.six hs) d).value

lemma delta_mass (h : Hold σ x) : Beat 2 D (schwarz (P).mass - schwarz 1) x := by
  have m : Range (-σ) 0 D (schwarz (P).mass - schwarz 1) x :=
    ⟨(h.black_hol mass_price).sub (h.black_hol one_mass),
      fun _ d => reference_diff mass_price (h.near d)⟩
  exact m.beat h.ex.price le_rfl (by rw [mul_zero, sub_zero])

lemma pilot_beat (h : Hold σ x) : Beat 2 (2*σ+nug) ((P).g - schwarz (P).mass) x := by
  rcases h.cost.eq_or_lt with e | e
  · subst σ
    have b : Beat 2 D ((P).g - schwarz 1) x := by
      refine ⟨h.pilot_hol.sub ((h.black_hol one_mass).atZ (Drift.wide.near Drift.self)),
        fun l hl v => ?_⟩
      have p := Aurora.OK.weather.close x h.af_fin 0 h.ex l hl (probe x ∘ v)
      rw [mul_zero, add_zero] at p
      refine p fun j => ?_
      have val := probe_valid (show Price 0 (srad x) from h.ex.price.mono (by karith)) (v j)
      have d := val.1.ktx val.2
      rwa [ktx_ksp] at d
    apply ((b.sub h.delta_mass).mono (by eprice [])).congr
    exact Eventually.of_forall fun _ => sub_sub_sub_cancel_right ..
  · exact (h.far_hold e).beat h.ex.price le_rfl (by rw [mul_zero, sub_zero])

lemma air [GenericAPI.SizeTheory] (hx : 3 ≤ srad x) :
    Tempo 2 (mon (s 245) / srad x ^ 2) ((P).g - black (P).mass) x := by
  have i : 0 < srad x := by karith [hx]
  obtain ⟨t,e⟩ := exists_exact i.ne'
  have h : Hold (-t) x := ⟨by rwa [neg_neg], hx⟩
  have b := h.pilot_beat.congr
    (Filter.EventuallyEq.sub (.refl _ (P).g) (h.schwarz_black mass_price))
  exact .of_beat b (div_nonneg (mon_pos _).le (sq_nonneg _))
    ((ExactPrice.mon _).div (e.pow 2)).low (by eprice [])

end Hold

/-! ### Pilot in macro variables -/

variable {ρ : ℝ}

/-- A macro annulus point (price ρ). -/
structure Spot (ρ : ℝ) (x : KV 4) : Prop where
  exact : ExactPrice ρ (srad x)
  three : 3 ≤ r x

lemma Spot.r_ex (h : Spot ρ x) : ExactPrice (-(E-ρ)) (r x) := by
  rw [neg_sub]
  exact h.exact.div size_ex

lemma Spot.le (h : Spot ρ x) : ρ ≤ E := by kgrow [h.r_ex, h.three]

lemma Deck.black_size (h : Deck x) : 2.9 * size ≤ srad x := by karith [h.three,size_pos]

lemma Deck.spot (h : Deck x) (e : ExactPrice ρ (srad x)) : Spot ρ x :=
  ⟨e, by karith [h.r_lower,gap_pos]⟩

variable [AxK.Theory]

namespace Spot

lemma hold (h : Spot ρ x) : Hold (E-ρ) (inner x) :=
  ⟨by rw [srad_inner]; exact h.r_ex, by rw [srad_inner]; exact h.three⟩

lemma change (h : Spot ρ x) (d : Drift ρ 0 x y) : 0.99 * r x ≤ r y := by
  have p : 0 < srad x := size_mul_r x ▸ mul_pos size_pos (by karith [h.three])
  have e : -(0.01*srad x) ≤ srad y - srad x := by kgrow [h.exact,p,d.radial]
  apply le_of_mul_le_mul_left _ size_pos
  karith [e, size_mul_r x, size_mul_r y]

lemma far (h : Spot ρ x) (hx : 6 ≤ r x) (d : Drift ρ 0 x y) : Spot ρ y :=
  ⟨d.exact h.exact le_rfl,
   (by karith [hx] : 3 ≤ 0.99*r x).trans (h.change d)⟩

end Spot

section
omit [AxK.Theory]

lemma reset_drift (d : Drift ρ w x y) :
    Drift (-(E-ρ)) w (inner x) (inner (ktx (x 0) (ksp y))) where
  time := by
    change High _ (size⁻¹ * x 0 - size⁻¹ * x 0)
    rw [sub_self]
    exact .zero
  space := by
    simp only [Weave.inner, ksp_smul, ksp_ktx, ← smul_sub]
    exact (size_ex.low.inv.smul_high d.space).mono (by karith)

lemma rigid {A : Type} {f : KV 4 → A} (h : StationaryAt f x) (t : K) :
    f (ktx t (ksp x)) = f x := by
  have e := h (t-x 0)
  simpa only [shiftT, add_sub_cancel] using e

lemma rigid_inner {A : Type} {f : KV 4 → A}
    (h : StationaryAt f (inner x)) (t : K) :
    f (inner (ktx t (ksp x))) = f (inner x) := by
  rw [Weave.inner, ← ktx_smul]
  exact rigid h _

lemma schwarz_stationary (μ : K) (x : KV 4) : StationaryAt (schwarz μ) x := by
  intro t
  simp only [schwarz, sdir, srad, shiftT, ksp_ktx]

end

lemma dr_inner (x : KV 4) : dr (inner x) = dr x := by
  have b : (srad (inner x))⁻¹ * size⁻¹ = (srad x)⁻¹ := by
    rw [srad_inner, r, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc,
      mul_inv_cancel₀ size_pos.ne', mul_one]
  rw [dr]
  simp only [Weave.inner, ksp_smul, ← mul_smul]
  rw [show size⁻¹ • x = inner x from rfl, b]
  rfl

namespace Spot

lemma ref (h : Spot ρ x) : schwarz 1 (inner x) = black size x := by
  have k : Ann.lapse 1 (inner x) = Ann.lapse size x := by
    rw [Ann.lapse, srad_inner, r, div_div_eq_mul_div, mul_one]
    rfl
  rw [schwarz_eq (lapse_ex one_mass h.hold.radial).ne_zero]
  simp only [black, k, tan, rr, dr_inner]

variable [Beacon] [Aurora] [Aurora.OK]

lemma light (h : Spot ρ x) : Price (D + (E-ρ)) (Voice.station x - black size x) :=
  h.ref ▸ h.hold.weather

lemma station_price (h : Spot ρ x) : Price 0 (Voice.station x) :=
  from_sub (h.hold.weather.mono (by eprice [h.le])) (price_schwarz h.hold.three)

lemma station_hol (h : Spot ρ x) (hx : 6 ≤ r x) :
    Hol Voice.station (port ρ 0 x) := by
  intro z a m
  have s := Aurora.OK.pilot.far (inner x) (by rwa [srad_inner])
  apply (s ((Arc.const size⁻¹).smul ((Arc.const (x 0)).ktx a.ksp))
    (fun _ ht => h.hold.to_disc (reset_drift (m ht)))).congr
  exact fun _ ht => rigid_inner (Aurora.OK.pilot.toric _ (h.far hx (m ht)).hold.af_fin).time _

lemma station_range (h : Spot ρ x) (hx : 6 ≤ r x) : Range ρ 0 0 Voice.station x :=
  ⟨h.station_hol hx, fun _ d => (h.far hx d).station_price⟩

lemma weather_range [ArcTheory] (h : Spot ρ x) (hx : 6 ≤ r x) :
    Range ρ 0 D (Voice.station - black size) x := by
  refine ⟨(h.station_hol hx).sub ?_, fun _ d =>
    (h.far hx d).light.mono (by karith [h.le])⟩
  intro z a m
  apply (h.hold.black_hol one_mass
    ((Arc.const size⁻¹).smul ((Arc.const (x 0)).ktx a.ksp))
    (fun _ ht => reset_drift (m ht))).congr
  exact fun _ ht =>
    (rigid_inner (schwarz_stationary 1 _) _).trans (h.far hx (m ht)).ref

end Spot

section
variable [Beacon] [Aurora] [Aurora.OK] [ArcTheory]

/-- Through two window derivatives: weather comparison for the pilot.
Stationarity saves what macro time scaling alone might lose. -/
lemma Deck.weather (h : Deck x) : Beat 2 D (Voice.station - black size) x := by
  obtain ⟨ρ,e⟩ := exists_exact h.pos.ne'
  have b := h.spot e
  let f := Beacon.pilot.g - schwarz 1
  let g (y : KV 4) := f (inner y)
  have u {y} (d : y ∈ disc beam x) : Spot ρ y :=
    (h.near d).spot (by
      have k := e.add ((high_srad_sub d).mono (by eprice [b.le]))
      rwa [add_sub_cancel] at k)
  have a : HolAt f (inner x) := b.hold.pilot_hol.sub
    ((b.hold.black_hol one_mass).atZ (Drift.wide.near Drift.self))
  have ah : HolAt g x := a.comp ((HolAt.const _).smul HolAt.id)
  have sta : ∀ᶠ y in nhdsZ x, StationaryAt g y := by
    filter_upwards [disc_mem_nhdsZ beam] with y d
    intro t
    simp only [g, inner_shiftT]
    exact congrArg₂ (· - ·)
      ((Aurora.OK.pilot.toric _ (u d).hold.af_fin).time _) (schwarz_stationary ..)
  have ref : g =ᶠ[nhdsZ x] Voice.station - black size := by
    filter_upwards [disc_mem_nhdsZ beam] with y d
    exact congrArg (_ - ·) (u d).ref
  refine Beat.congr ⟨ah, fun l hl v => ?_⟩ ref
  rw [stationary_probes sta]
  change Price D (iterZ _ (fun y => f (size⁻¹ • y)) _ _)
  rw [scaling (inv_ne_zero size_pos.ne') ah, ← div_eq_inv_mul]
  have c := Aurora.OK.weather.close _ b.hold.af_fin _ b.hold.ex l hl (basis ∘ v)
    (fun _ => price_basis _)
  exact ((b.r_ex.price.pow l).smul c).mono (by karith [b.le])

lemma Deck.station_tempo [GenericAPI.SizeTheory] (h : Deck x) :
    Tempo 2 (10^16) Voice.station x := by
  have v := Tempo.of_beat h.weather (zero_le_one' K) ExactPrice.one.low D_pos
  apply ((v.add (tempo_black size_pos h.black_size)).mono (by karith)).congr
  exact Eventually.of_forall fun _ => sub_add_cancel ..

end

end

/-!
# Spanning the exterior window estimates

Here we show how to reach every point (even through a wall halo)
by analytic estimates from either the calibration region or
the unmodified far region. This costs some analytic width,
but the generous slots will leave enough for many derivatives.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

open Ann Filter

abbrev fee : ℝ := Voice.distantFee
abbrev smooth : ℝ := (s 400 : ℝ) * c 170
abbrev notch : ℝ := s 550

lemma fee_pos : 0 < fee := by eprice []
lemma fee_le : W ≤ fee := by eprice []

/-- Annulus point on deck, for going through the wall. -/
structure Frame (ρ : ℝ) (x : KV 4) : Prop where
  deck : Deck x
  exact : ExactPrice ρ (srad x)

variable {x y z : KV 4} {ρ : ℝ}

lemma Deck.frame (h : Deck x) : ∃ ρ, Frame ρ x :=
  (exists_exact h.pos.ne').imp fun _ e => ⟨h,e⟩

namespace Frame

lemma spot (h : Frame ρ x) : Spot ρ x := h.deck.spot h.exact

lemma nonneg (h : Frame ρ x) : 0 ≤ ρ := by kgrow [h.exact,h.deck.price]
lemma upper (h : Frame ρ x) : ρ ≤ E := h.spot.le

variable [AxK.Theory]

lemma drift_brim (h : Frame ρ x) (d : Drift ρ fee x y) : Brim y := by
  rcases h.upper.eq_or_lt with e|e
  · subst ρ
    exact h.deck.toBrim.change (d.radial.mono (by eprice []))
  · apply Brim.of_lower
    kgrow [e, d.exact h.exact fee_pos.le, srad_nonneg y, size_ex, exact_gap]

lemma drift_spot (h : Frame ρ x) (d : Drift ρ fee x y) : Spot ρ y :=
  ⟨d.exact h.exact fee_pos.le, by karith [(h.drift_brim d).r_lower,gap_pos]⟩

lemma drift_radial (h : Frame ρ x) (d : Drift ρ fee x y) : srad y ≤ 2 := by
  have g : srad y - srad x ≤ 0.1 := by kgrow [d.radial,h.nonneg]
  karith [g,h.deck.le]

lemma drift_deck (h : Frame ρ x) (d : Drift ρ fee x y) (hy : srad y ≤ K.pi/2) : Deck y :=
  Deck.of_bounds (h.drift_brim d) (hy.trans (by karith [mon_pos (s 870)]))

lemma inside [Beacon] [Aurora] [Aurora.OK] (h : Frame ρ x)
    (d : Drift ρ fee x y) (hy : srad y ≤ K.pi/2) : y ∈ body6 :=
  ⟨(h.drift_deck d hy).body.1, hy⟩

/-! ### The wall -/

lemma reach_wall (h : Frame ρ x) (d : Drift ρ fee x y) (hy : K.pi/2 < srad y) :
    High (fee+ρ) (srad y - K.pi/2) := by
  have e : 0 < srad y - K.pi/2 := sub_pos.mpr hy
  have g := h.deck.le_roof
  rw [roof] at g
  have m := d.radial.add ((Price.mon beam).high (by eprice [h.upper]))
  exact m.of_abs_le (by rw [abs_of_pos e]; apply le_trans _ (le_abs_self _); karith [g])

lemma bridge (h : Frame ρ x) (d : Drift ρ fee x y) :
    ∃ (b : K → KV 4), Arc b ∧
      Set.MapsTo b delta (port ρ fee x) ∧
      (∀ t ∈ delta, 0 < t → srad (b t) ≤ K.pi/2) ∧
      y ∈ b '' delta := by
  rcases le_or_gt (srad y) (K.pi/2) with iy | oy
  · exact ⟨_, .const y, fun _ _ => d, fun _ _ _ => iy, 0, zero_mem_delta, rfl⟩
  have e := h.reach_wall d oy
  let s := mon (fee+ρ)
  let a (t) := K.pi/2 - s*t
  have p : 0 < srad y := by karith [oy,pi_l]
  have an {t} (ht : t ∈ delta) : High (fee+ρ) (s*t) :=
    ((Price.mon _).mul_high (mem_delta.mp ht)).mono (by karith)
  have se : ExactPrice (fee+ρ) s := .mon _
  refine ⟨fun t => back y (y 0) (a t),
    (Arc.const _).ktx (((Arc.const _).sub ((Arc.const _).mul .id)).smul (.const _)),
    fun t ht => ?_, fun t ht tp => ?_, -(srad y-K.pi/2)/s, ?_, ?_⟩
  · apply d.trans
    constructor
    · change High _ (y 0 - y 0)
      rw [sub_self]
      exact .zero
    · have g := ((e.add (an ht)).neg.smul_price (dir_price y)).mono (by karith : fee+ρ ≤ _)
      rw [show -(srad y - K.pi/2 + s*t) = a t - srad y by dsimp only [a]; karith,
        sub_smul, spatial p, ← back_space y (y 0)] at g
      exact g
  · have g : s*t ≤ 0.1 := by kgrow [an ht,h.nonneg]
    have ap : 0 < a t := by dsimp only [a]; karith [pi_l,g]
    rw [back_rad p ap]
    exact sub_le_self _ (mul_pos (mon_pos _) tp).le
  · rw [mem_delta, div_eq_mul_inv]
    exact (e.neg.mul_price se.inv.price).mono (by karith)
  · dsimp only [a]
    rw [mul_div_cancel₀ _ se.ne_zero, sub_neg_eq_add, add_sub_cancel, back_same p]

lemma basept (h : Frame ρ x) : ∃ y, Drift ρ fee x y ∧ srad y ≤ K.pi/2 := by
  obtain ⟨_,_,m,i,_⟩ := h.bridge Drift.self
  have a : size ∈ delta := size_ex.price.high E_pos
  exact ⟨_, m a, i _ a size_pos⟩

/-- For analytic fields it's enough to test prices on the inside.
Use continuation on an arc reaching the test point. -/
lemma price_out [ArcTheory] {f : KV 4 → KMat 4 4} {p : ℝ} (h : Frame ρ x)
    (g : Hol f (port ρ fee x))
    (b : ∀ y, Drift ρ fee x y → srad y ≤ K.pi/2 → Price p (f y)) :
    Range ρ fee p f x := by
  refine ⟨g, fun y d => ?_⟩
  obtain ⟨_,a,m,i,t,ht,rfl⟩ := h.bridge d
  exact (g a m).price_of_pos (fun _ ht tp => b _ (m ht) (i _ ht tp)) ht

end Frame

/-! ### Leading pieces -/

lemma Range.congr {w p : ℝ} {f g : KV 4 → KMat 4 4}
    (a : Range ρ w p f x) (e : ∀ y, Drift ρ w x y → f y = g y) :
    Range ρ w p g x :=
  ⟨a.hol.congr (fun _ d => e _ d), fun y d => e _ d ▸ a.price y d⟩

lemma Range.val_tempo [ArcTheory] [GenericAPI.SizeTheory] {p q : ℝ} {w : ℝ}
    {f : KV 4 → KMat 4 4} (a : Range ρ w p f x) (e : Price ρ (srad x))
    (w0 : 0 ≤ w) {C : K} (c : 0 ≤ C) (l : Low q C) (b : q < p-2*w) :
    Tempo 2 C f x :=
  .of_beat (a.beat e w0 (by rw [Nat.cast_ofNat])) c l b

variable [AxK.Theory]

namespace Frame

lemma rad_hol (h : Frame ρ x) : Hol srad (port ρ fee x) :=
  (port_srad h.exact.low).mono (fun _ d => Drift.mono d fee_pos.le)

lemma rad (h : Frame ρ x) : ∀ y ∈ port ρ fee x, ExactPrice ρ (srad y) :=
  fun _ d => Drift.exact d h.exact fee_pos.le

lemma rad_path (h : Frame ρ x) {v : K → KV 4} (m : Set.MapsTo v delta (port ρ fee x))
    (t) (ht : t ∈ delta) : Price 0 (srad (v t) - srad (v 0)) :=
  (((h.rad _ (m ht)).price).sub ((h.rad _ (m zero_mem_delta)).price)).mono h.nonneg

lemma rr_hol (h : Frame ρ x) : Hol rr (port ρ fee x) :=
  (port_rr h.exact.low).mono (fun _ d => Drift.mono d fee_pos.le)

lemma rad_charge (h : Frame ρ x) (d : Drift ρ fee x y) (k : ℕ) :
    Price (2*ρ) ((10:K)^k * (srad y)^2) := by
  have i : Price 0 (10:K) := by zprice []
  exact ((i.pow k).mul ((h.rad _ d).price.pow 2)).mono (by eprice [])

variable [ArcTheory] [ElemTheory] [GenericAPI.SizeTheory]

lemma curvature (h : Frame ρ x) : Range ρ fee (2*ρ) bend x := by
  have a : Hol sine (port ρ fee x) := fun _ b m => (h.rad_hol b m).sin (h.rad_path m)
  have k := a.div h.rad_hol h.rad
  exact ⟨((k.pow 2).sub (Hol.const _)).smul
    (((Hol.const _).sub (Hol.const _)).sub h.rr_hol),
    fun _ d => ((tempo_bend (h.drift_brim d).pos (h.drift_radial d)).beat (h.rad_charge d _)).val⟩

lemma wrapping (h : Frame ρ x) : Range ρ fee (2*ρ) (fun y => wrap y - 1) x :=
  ⟨fun _ b m => (((h.rad_hol b m).cos (h.rad_path m)).pow 2).sub (Arc.const _),
   fun _ d => ((tempo_wrap_sub (h.drift_brim d).pos (h.drift_radial d)).beat
    (h.rad_charge d _)).val⟩

omit [ArcTheory] [ElemTheory] [GenericAPI.SizeTheory] in
lemma rosy (h : Frame ρ x) (g : srad x ≤ 0.2) (y) (d : y ∈ port ρ fee x) :
    ExactPrice 0 (wrap y) := by
  have u : srad y - srad x ≤ 0.1 := by kgrow [Drift.radial d,h.nonneg]
  have i : (srad y)^2 ≤ 0.2 := by
    have p : srad y ≤ 0.3 := by karith [g,u]
    karith [p,p * srad_nonneg y]
  have c := abs_le.mp ((cos_small (srad y)).trans i)
  have e : ExactPrice 0 (K.cos (srad y)) := by
    have pos : 0.5 ≤ K.cos (srad y) := by karith [c.1]
    kgrow [pos, Price.cos (srad y)]
  simpa only [mul_zero,wrap] using e.pow 2

lemma unwrap (h : Frame ρ x) (g : srad x ≤ 0.2) :
    Range ρ fee 0 (fun y => (wrap y)⁻¹) x := by
  have k := h.wrapping.hol.add (Hol.const 1)
  simp only [sub_add_cancel] at k
  exact ⟨k.inv (h.rosy g), fun y d => by
    simpa only [neg_zero] using (h.rosy g _ d).low.inv⟩

end Frame

lemma rr_price (x) : Price 0 (rr x) := price_square (price_dr x)
lemma tt_price : Price 0 tt := price_square price_dt

section
variable [Beacon] [Aurora] [Aurora.OK]

lemma Frame.mass [ArcTheory] (h : Frame ρ x) :
    Range ρ fee (E-ρ) Voice.massDiag x := by
  have k : Hol r (port ρ fee x) :=
    h.rad_hol.div (Hol.const _) (fun _ _ => size_ex)
  have z := (Hol.const Beacon.pilot.mass).div k (fun _ d => (h.drift_spot d).r_ex)
  have m : Price 0 Beacon.pilot.mass :=
    from_sub (mass_price.mono D_pos.le) .one
  refine ⟨z.smul ((Hol.const _).smul ((Hol.const _).add h.rr_hol)), fun y d => ?_⟩
  have f : Price 0 (monopole (sdir y)) :=
    ((show Price 0 (2:K) by zprice []).smul (tt_price.add (rr_price y))).mono (by karith)
  exact ((m.div (h.drift_spot d).r_ex.low).smul f).mono (by karith)

lemma Spot.decay (h : Spot ρ x) :
    Price (E-ρ) (Voice.station x - keta 4) := by
  have k := h.hold
  rw [← sub_add_sub_cancel _ (schwarz 1 (inner x))]
  refine (k.weather.mono (by eprice [])).add ?_
  have m : Price (E-ρ) (twice 1 (inner x)) := by rw [twice]; zprice [k.inv]
  rw [ref_eq, add_assoc, add_sub_cancel_left]
  exact ((m.smul tt_price).mono (by karith)).add
    (((m.div (lapse_ex one_mass k.radial).low).smul (rr_price _)).mono (by karith))

end

/-! ### Beyond calibration: exterior estimates -/

structure OuterFrame (ρ : ℝ) (x : KV 4) : Prop extends Frame ρ x where
  far : 1.5*rc ≤ r x

def amp (ρ : ℝ) := min E (2*(E-ρ))

variable [Beacon] [Voice] [Tide.GaugeTheory] [Loom] [Dress]

/-- Deviation of the compactified metric from station,
allowing also for bending by the empty AdS. -/
def residual (x : KV 4) := suit x - Voice.station x - bend x

def tail (x : KV 4) := suit x - Voice.fill x - Voice.massDiag x

namespace OuterFrame

section
omit [Beacon] [Voice] [Tide.GaugeTheory] [Loom] [Dress]

lemma outside (h : OuterFrame ρ x) (d : Drift ρ fee x y) : rc ≤ r y :=
  (by karith [h.far,rc_pos] : rc ≤ 0.99*r x).trans (h.spot.change (d.mono fee_pos.le))

lemma away (h : OuterFrame ρ x) (d : Drift ρ fee x y) : rc/3 ≤ r y :=
  (by karith [rc_pos] : rc/3 ≤ rc).trans (h.outside d)

lemma six (h : OuterFrame ρ x) : 6 ≤ r x := by kgrow [h.outside Drift.self,rc_pos,rc_ex]

lemma drift (h : OuterFrame ρ x) (d : Drift ρ fee x y) :
    port ρ fee x ⊆ Voice.distantDisc y := by
  intro z e
  have k := d.symm.trans e
  exact ⟨k.time, ((h.rad _ d).low.inv.smul_high k.space).mono (by karith)⟩

end

variable [Aurora] [Aurora.OK] [Seat] [Voice.OK]

omit [Tide.GaugeTheory] in
lemma fill (h : OuterFrame ρ x) : Hol Voice.fill (port ρ fee x) := by
  obtain ⟨y,d,m⟩ := h.basept
  exact (perf.fill_reg.hol y (h.inside d m)).mono (fun _ e => (d.symm.trans e).disc h.nonneg)

omit [Voice] [Tide.GaugeTheory] [Loom] [Dress] [Seat] [Voice.OK] in
lemma station (h : OuterFrame ρ x) : Range ρ fee 0 Voice.station x :=
  (h.spot.station_range h.six).width fee_pos.le

variable [ArcTheory] [ElemTheory]

lemma off (h : OuterFrame ρ x) (d : Drift ρ fee x y) : suit y = Voice.g y :=
  suit_off (mem_of_superset (Drift.neighbors (ρ := ρ) (w := fee)) fun _ e =>
    h.outside (d.trans e))

lemma hol (h : OuterFrame ρ x) : Hol suit (port ρ fee x) := by
  obtain ⟨y,d,m⟩ := h.basept
  exact ((perf.distant _ (h.inside d m) (h.away d)).mono (h.drift d)).congr
    (fun _ e => (h.off e).symm)

lemma leading (h : OuterFrame ρ x) : Range ρ fee (amp ρ - fee) tail x := by
  refine h.price_out ((h.hol.sub h.fill).sub h.mass.hol) fun y d m => ?_
  have k := perf.leading _ (h.inside d m) (h.away d)
  have n : Price (amp ρ) (size + (r y ^ 2)⁻¹) :=
    (size_ex.price.mono (min_le_left ..)).add
      (((h.drift_spot d).r_ex.pow 2).low.inv.mono
        ((min_le_right ..).trans (by karith)))
  have p := n.smul k
  rw [smul_inv_smul₀
    (add_pos_of_pos_of_nonneg size_pos (inv_nonneg.mpr (sq_nonneg (r y)))).ne'] at p
  rw [tail, h.off d]
  exact p

variable [GenericAPI.SizeTheory]

lemma sharp (h : OuterFrame ρ x) :
    Range ρ fee (2*ρ+smooth) residual x := by
  refine h.price_out ((h.hol.sub h.station.hol).sub h.curvature.hol) fun y d m => ?_
  have p := (h.rad _ d).pow 2
  have k := p.price.smul (perf.far _ (h.inside d m) (h.away d))
  rw [smul_inv_smul₀ p.ne_zero] at k
  rw [residual, h.off d]
  exact k.mono (by eprice [])

lemma smooth_tail (h : OuterFrame ρ x) :
    Range ρ fee notch residual x := by
  rcases le_total E (2*ρ) with big | end_
  · exact h.sharp.mono (by eprice [big])
  refine h.price_out h.sharp.hol fun y d m => ?_
  have l := (h.leading.price y d).mono (show notch ≤ amp ρ - fee by
    rw [amp, min_eq_left (by karith [end_])]
    eprice [])
  have k : Price notch (Voice.fill y - keta 4 - bend y) :=
    (perf.fill_gap _ (h.inside d m)).mono (by eprice [])
  have g : notch ≤ E - ρ := by eprice [end_]
  have b := (((l.add ((h.mass.price y d).mono g)).add k).sub ((h.drift_spot d).decay.mono g))
  rw [tail, sub_add_cancel, ← add_sub_assoc, ← add_sub_assoc, sub_add_cancel,
    sub_right_comm, sub_sub_sub_cancel_right] at b
  exact b

end OuterFrame

def tail_phys (x : KV 4) :=
  (wrap x)⁻¹ • suit x - (wrap x)⁻¹ • Voice.fill x - Voice.massDiag x

variable [Aurora] [Aurora.OK] [Seat] [Voice.OK] [ArcTheory] [ElemTheory]
variable [GenericAPI.SizeTheory]

lemma OuterFrame.leading_phys (h : OuterFrame ρ x) (g : srad x ≤ 0.2) :
    Range ρ fee (amp ρ - fee) tail_phys x := by
  have p : amp ρ - fee ≤ 2*ρ + (E-ρ) := by
    have q : amp ρ ≤ E := min_le_left ..
    karith [q,h.nonneg,fee_pos]
  have k := (h.unwrap g).smul (h.leading.sub ((h.wrapping.smul h.mass).mono p))
  rw [zero_add] at k
  refine k.congr fun y d => ?_
  rw [tail_phys, tail, sub_smul, one_smul, sub_sub, add_sub_cancel,
    smul_sub, inv_smul_smul₀ (h.rosy g _ d).ne_zero, smul_sub]

omit [GenericAPI.SizeTheory] in
lemma rise_wall (h : Frame 0 x) :
    Range 0 fee (E-fee) (suit - Voice.fill) x := by
  have b : OuterFrame 0 x := ⟨h, by kgrow [h.spot.three,h.spot.r_ex,rc_ex]⟩
  have e : E-fee ≤ amp 0-fee := by
    rw [amp,min_eq_left (by karith [E_pos])]
  exact ((b.leading.mono e).add (h.mass.mono (by karith [fee_pos]))).congr
    (fun _ _ => sub_add_cancel ..)

end

/-!
# Through the whole body

Consequences of the annulus analysis used at initialization, for the
absolute estimates, and in passing to the matched solution.
-/

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

open Ann Filter

variable {x y : KV 4} {ρ : ℝ}

lemma Frame.regions (h : Frame ρ x) : Here ρ x ∨ OuterFrame ρ x :=
  (le_total (r x) (1.5*rc)).imp (h.deck.here h.exact) (fun g => ⟨h,g⟩)

lemma Deck.bound (h : Deck x) : srad x ≤ 2 := h.le.trans (by karith)

variable [AxK.Theory]

lemma Drift.move (d : Drift ρ fee x y) : Move ρ x 0 y where
  theta := .zero
  time := d.time.mono (by eprice [])
  space := by
    rw [neg_zero, rot_zero, add_comm]
    exact (d.mono fee_le).space

lemma Fly.width {A : Type} [Arcs A] {f : KV 4 → A} (h : Fly ρ x f) :
    Hol f (port ρ fee x) :=
  fun _ a m => h ⟨.const _, a, fun _ ht => Drift.move (m ht)⟩

variable [Beacon] [Aurora] [Aurora.OK] [ArcTheory]

namespace Frame

lemma station (h : Frame ρ x) : Range ρ fee 0 Voice.station x := by
  rcases h.regions with a | b
  · exact ⟨a.station_fly.width, fun _ d => (a.move d.move).station⟩
  · exact b.station

variable [Voice] [Loom] [Dress] [Tide.GaugeTheory] [Seat] [Voice.OK] [ElemTheory]

lemma calibrated (h : Frame ρ x) (a : Here ρ x) (d : Drift ρ fee x y) :
    suit y = compact y := by
  have b := a.move d.move
  exact (h.drift_deck d (b.le.trans (by karith [pi_l]))).compact b

lemma calibrated_gap (h : Frame ρ x) (a : Here ρ x) (d : Drift ρ fee x y) :
    suit y - Voice.station y =
      wake y + (wrap y - 1) • Voice.station y := by
  rw [h.calibrated a d, wake, sub_smul, one_smul, sub_add_sub_cancel]

variable [GenericAPI.SizeTheory]

lemma gap (h : Frame ρ x) : Range ρ fee (2*ρ) (suit - Voice.station) x := by
  rcases h.regions with a | b
  · have k : Range ρ fee (2*ρ) wake x :=
      ⟨a.wake_fly.width, fun _ d => (a.move d.move).wake_price⟩
    have w := h.wrapping.smul h.station
    rw [add_zero] at w
    exact (k.add w).congr (fun _ d => (h.calibrated_gap a d).symm)
  · exact ((b.sharp.mono (by eprice [])).add h.curvature).congr
      (fun _ _ => sub_add_cancel ..)

def physical (x : KV 4) := (wrap x)⁻¹ • suit x

lemma gap_phys (h : Frame ρ x) (g : srad x ≤ 0.2) :
    Range ρ fee (2*ρ) (physical - Voice.station) x := by
  have w := h.wrapping.smul h.station
  rw [add_zero] at w
  have p := (h.unwrap g).smul (h.gap.sub w)
  rw [zero_add] at p
  refine p.congr fun y d => ?_
  rw [Pi.sub_apply, sub_smul, one_smul, sub_sub_sub_cancel_right,
    smul_sub, inv_smul_smul₀ (h.rosy g _ d).ne_zero]
  rfl

lemma difference (h : Frame ρ x) : Range ρ fee notch residual x := by
  rcases h.regions with a | b
  · exact (h.gap.sub h.curvature).mono (by eprice [a.bounds.1])
  · exact b.smooth_tail

lemma fitted (h : Frame ρ x) : Range ρ fee 0 suit x :=
  ((h.gap.mono (by karith [h.nonneg])).add h.station).congr
    (fun _ _ => sub_add_cancel ..)

end Frame

variable [Voice] [Loom] [Dress] [Tide.GaugeTheory] [Seat] [Voice.OK] [ElemTheory]
variable [GenericAPI.SizeTheory]

lemma Deck.suit_hol (h : Deck x) : Hol suit (disc beam x) := by
  obtain ⟨_,k⟩ := h.frame
  exact k.fitted.hol.mono (fun _ => Drift.of_disc (by eprice []) (by eprice [k.upper]))

lemma Deck.suit_price (h : Deck x) : Price 0 (suit x) :=
  let ⟨_,k⟩ := h.frame
  k.fitted.val

/-! ### Absolute comparisons -/

/-- Through two window derivatives: absolute bound versus
station at scale χ². -/
lemma tempo_gap : ∃ C : ℕ, ∀ x, Deck x →
    Tempo 2 (C*srad x^2) (suit - Voice.station) x := by
  obtain ⟨C,c⟩ := tempo_wake
  refine ⟨C + 10^29, fun x k => ?_⟩
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨ρ,h⟩ := k.frame
  rcases h.regions with a | b
  · have u := tempo_wrap_sub k.pos k.bound
    refine (((c a).add (u.smul k.station_tempo)).mono
      (by karith [sq_nonneg (srad x)])).congr ?_
    exact mem_of_superset Drift.neighbors fun _ d => (h.calibrated_gap a d).symm
  · have p := b.sharp.val_tempo h.exact.price fee_pos.le
      (sq_nonneg _) (h.exact.pow 2).low (by eprice [])
    exact ((p.add (tempo_bend k.pos k.bound)).mono
      (by karith [sq_nonneg (srad x), (Nat.cast_nonneg (α:=K) C)*sq_nonneg (srad x)])).congr
      (Eventually.of_forall fun _ => sub_add_cancel ..)

omit [AxK.Theory] [Aurora] [Aurora.OK] [ArcTheory] [Seat] [Voice.OK] [ElemTheory]
  [GenericAPI.SizeTheory] in
lemma split (b : Ticks K) (hb : b.m = size) :
    suit - b.sch = residual + (Voice.station - black size) := by
  funext x
  rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply,
    ← black_add_bend b, hb, residual]
  abel

lemma Deck.versus (h : Deck x) (b : Ticks K) (hb : b.m = size) :
    Beat 2 D (suit - b.sch) x := by
  obtain ⟨_,k⟩ := h.frame
  rw [split b hb]
  exact (k.difference.beat k.exact.price fee_pos.le (by eprice [])).add h.weather

/-! ### High jet comparison, on windows above r=6 -/

lemma Frame.compare (h : Frame ρ x) (hx : 6 ≤ r x) (b : Ticks K) (hb : b.m = size)
    {n} (hn : n ≤ s 210) (v : Fin n → KV 4) (hv : ∀ i, Probe ρ (v i)) :
    Price D (iterZ n (suit - b.sch) x v) := by
  have s := h.spot.weather_range hx
  have g := h.difference
  have a := g.hol.atZ (Drift.wide.near Drift.self)
  have u := s.hol.atZ (Drift.wide.near Drift.self)
  rw [split b hb]
  change Price D (iterZ _ (fun y => residual y + (Voice.station - black size) y) _ _)
  rw [a.iterZ_add u]
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) fee_pos.le
  exact ((g.jet v hv).mono ((show D ≤ notch - Block.s 210 * fee by eprice []).trans
    (sub_le_sub_left e _))).add ((s.jet v hv).mono (by rw [mul_zero,sub_zero]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune
