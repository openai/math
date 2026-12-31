module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrismAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump

/-!
# Screen preliminaries

Calculations on the wide band of frequencies (slightly wider than
the statement, to allow smoothing for symbol estimates). Tests of
frequency behavior via tunes: includes both fine shifts and radial
dilation. Spatial domains for analysis, principal approximation, and
calibration. Also local geometry tools within a print patch, in
particular composition of low-cost charts (see `Sends`).

Prerequisites for all this: `Epoch`, `Ladder` (scale inequalities)
and `Ep.PrismWindow` (prism exponents); weaker assumptions where
possible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Ep (K l)
open PS
open scoped Accelerate FastAdditive EstAuto

/-! ## Band and domains -/

theorem dir_mul {k : X 3} (h : ell k ≠ 0) : ell k • Aim.dir k = k :=
  smul_inv_smul₀ h k

theorem dir_zero {k : X 3} (h : ell k ≠ 0) : Aim.dir k 0 = -1 := by
  change (-k 0)⁻¹ * k 0 = -1
  unfold ell at h
  simpa only [mul_neg, neg_eq_iff_eq_neg] using (inv_mul_cancel₀ h)

theorem ell_smul (a : ℝ) (k : X 3) : ell (a • k) = a * ell k := by
  simp only [ell, Pi.smul_apply, smul_eq_mul, mul_neg]

theorem ell_delta {k₁ k₂ : ℋ (X 3)} {d : ℝ} (h : K.Bd d (k₁ - k₂)) :
    K.Bd d (ell k₁ - ell k₂) := by
  simpa only [Pi.sub_apply, ell, ← neg_sub'] using (h.coord 0).neg

section
variable [Epoch]

/-- Abbreviation of Ret.Small for local estimates. -/
abbrev Here {E : Type} [Norm E] (x : ℋ E) : Prop :=
  K.Bd (-0.8 * l) x

/-- Indistinguishable up to print patch radius. -/
abbrev Around {E : Type} [NormedAddCommGroup E] (a x : ℋ E) := Here (x - a)

section
variable [Ladder]

theorem gaps (c : Tint) :
    100 * Ep.j < c.h ∧ 10000 * c.h < c.x ∧
    0.999 * c.r < c.x ∧ c.x ≤ c.r ∧ c.r < 0.00001 := by
  cases c <;> dsimp only [Tint.h, Tint.x, Tint.r] <;> price

theorem height (c : Tint) : 100 * Ep.j < c.h := (gaps c).1

theorem cap_small (c : Tint) : ∀ i, c.cap i < 10000 := by
  rintro (i | i) <;> dsimp only [Tint.cap, Sum.elim_inl, Sum.elim_inr] <;> price only [gaps c]

end

variable {c : Tint} {p : ℋ (Canvas c)} {k : ℋ (X 3)}

/-! ### Target and central frequency -/

namespace Ready

theorem seat (hp : Ready p) {j : ℋ (Fin 3)} (hj : Ev (j ∈ p.aim.slots)) : Seated (p.seat j) :=
  ⟨hp, hj⟩

theorem origin_box (hp : Ready p) : Ep.TestBox p.aim.origin :=
  ⟨hp.where_, hp.dir⟩

theorem w_zero (hp : Ready p) : Ev (p.aim.w 0 = -1) :=
  hp.pos.mono fun h => dir_zero h.ne'

theorem wide (hp : Ready p) (hk : Aim.Band p.aim c k) : Wide p k := by
  refine ⟨hp, ⟨0.21, by price only, ?_⟩, hk.angle⟩
  evt [hk.radial] with h
  change |(-k 0 / _) - 1| ≤ _
  price only [h]

theorem central (hp : Ready p) : Wide p p.aim.ξ := by
  refine hp.wide ⟨?_, ?_⟩
  · evt [hp.pos] with h
    rw [show -p.aim.ξ 0 = p.aim.L from rfl, div_self h.ne']
    price only
  · simp only [Aim.w, sub_self]
    exact .zero

variable [Ep.PrismWindow]

theorem z_bd (hp : Ready p) : K.Bd (-(10 * l)) p.aim.z :=
  hp.where_.bd

theorem w_bd (hp : Ready p) : K.Bd 0 p.aim.w :=
  hp.dir.bd

theorem w_close (hp : Ready p) : K.Bd (-(10 * l)) (p.aim.w - pole) := by
  apply Scale.Bd.pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [pole, Pi.sub_apply, X.cons, Fin.cons_zero]
    evrw [hp.w_zero]
    simp only [sub_self]
    exact .zero
  | succ i =>
    simp only [pole, Pi.sub_apply, X.cons, Fin.cons_succ, Pi.zero_apply, sub_zero]
    exact (hp.dir.angle i).mono (neg_le_neg (Ep.PrismWindow.p i).1)

theorem z_here (hp : Ready p) : Here p.aim.z :=
  hp.z_bd.mono (by price only [show 0 < l from Epoch.tiny_pos _])

end Ready

/-! ### Frequency estimates -/

namespace Wide
open scoped BdRewrite

theorem lam_icc (hk : Wide p k) : Ev (p.lam k ∈ Set.Icc 0.75 1.25) := by
  obtain ⟨_, hb, h⟩ := hk.within
  evt [h]
  price only [h, hb]

theorem lam_mag (hk : Wide p k) : K.Mag 0 (p.lam k) := by
  vdom [hk.lam_icc]

theorem lam_mul (hk : Wide p k) : Ev (p.lam k * p.aim.L = ell k) :=
  hk.pos.mono fun h => div_mul_cancel₀ _ h.ne'

theorem ell_pos (hk : Wide p k) : Ev (0 < ell k) := by
  evrw [← hk.lam_mul]
  evt [hk.pos, hk.lam_icc] with h h'
  price only [h, h']

theorem ell_mag (hk : Wide p k) : K.Mag c.x (ell k) := by
  evrw [← hk.lam_mul]
  dominance only [hk.lam_mag, hk.mag]

theorem smul_dir (hk : Wide p k) : Ev (ell k • Aim.dir k = k) :=
  hk.ell_pos.mono fun h => dir_mul h.ne'

variable [Ladder] [Ep.PrismWindow]

theorem dir_bd (hk : Wide p k) : K.Bd 0 (Aim.dir k) := by
  vdom [hk.angle, hk.w_bd, height c]

theorem dir_close (hk : Wide p k) : K.Bd (-(10 * l)) (Aim.dir k - pole) := by
  vdom [hk.angle, hk.w_close, height c]

theorem bd (hk : Wide p k) : K.Bd c.x k :=
  ((hk.ell_mag.1.smul hk.dir_bd).congr hk.smul_dir).mono (by price only)

theorem dir_here (hk : Wide p k) : Around pole (Aim.dir k) :=
  hk.dir_close.mono (by price only)

theorem testDir (hk : Wide p k) : Ep.TestDir (Aim.dir k) where
  neg := hk.ell_pos.mono fun h => by rw [dir_zero h.ne']; exact neg_one_lt_zero
  mag := by
    evrw [hk.ell_pos.mono fun h => dir_zero h.ne']
    dominance only
  angle i := by
    have h := hk.angle.coord i.succ
    simp only [Pi.sub_apply] at h
    vdom [h, hk.dir.angle i, height c, (Ep.PrismWindow.p i).2]

/-! ### Stability of the wide band -/

/-- Comparing directions and longitudinal frequencies, even after radial scaling. -/
theorem delta {j : ℋ (X 3)} (hk : Wide p k) {d : ℝ} (hd : 0 < d)
    {r : ℋ ℝ} (hr : K.Mag 0 r) (h : K.Bd (c.x - d) (j - r • k)) :
    K.Bd (c.x - d) (ell j - r * ell k) ∧ K.Bd (-d) (Aim.dir j - Aim.dir k) := by
  have he := ell_delta h
  simp only [ell_smul] at he
  refine ⟨he, ?_⟩
  have hem : K.Mag c.x (ell j) := by
    bdrew [he] only [hd]
    dominance only [hr, hk.ell_mag]
  have hem' : Ev (ell j ≠ 0) := by dominance only [hem]
  -- Work in physical scaling.
  have step : K.Bd (c.x - d) (ell j • (Aim.dir j - Aim.dir k)) := by
    simp only [smul_sub]
    evrw [hem'.mono fun hj => dir_mul hj]
    bdrew [he] only [hk.dir_bd]
    simp only [mul_smul]
    evrw [hk.smul_dir]
    exact h
  dominance only [hem, step]

theorem shift {j : ℋ (X 3)} (hk : Wide p k) (h : K.Bd (c.x - c.h) (j - k)) :
    Wide p j := by
  obtain ⟨he, ha⟩ := hk.delta (d := c.h) (by price only [height c]) (r := 1)
    (by dominance only) (j := j) (by simpa only [one_smul])
  simp only [one_mul] at he
  have hd : K.Bd (-c.h) (p.lam j - p.lam k) := by
    simp only [Canvas.lam, ← sub_div]
    dominance only [he, hk.mag]
  refine ⟨hk.toReady, ?_, ?_⟩
  · obtain ⟨b, hb, hk⟩ := hk.within
    obtain ⟨b', h₁, h₂⟩ := exists_between hb
    refine ⟨b', h₂, ?_⟩
    vdom [hd, hk, Ev.all (sub_pos.mpr h₁), height c]
  · vdom [ha, hk.angle]

theorem shift_fine {j : ℋ (X 3)} (hk : Wide p k)
    (h : K.Fine (c.h - c.x) (j - k)) : Wide p j :=
  hk.shift (h.bd.mono (by price only))

end Wide

/-! ### Spatial domains -/

section
variable {x y : ℋ (X 3)}

theorem Plateau.fine (hx : Plateau p x) : K.Fine c.h (x - p.aim.z) := hx

theorem Plateau.near (hx : Plateau p x) : Near p x := hx.fine.bd

theorem Near.bd (hx : Near p x) : K.Bd (-c.h) (x - p.aim.z) := hx

theorem Plateau.shift (hx : Plateau p x) (h : K.Fine c.h (y - x)) : Plateau p y := by
  unfold Plateau
  vdom [hx.fine, h]

theorem plateau (p : ℋ (Canvas c)) : Plateau p p.aim.z := by
  unfold Plateau
  simp only [sub_self]
  exact .zero

variable [Ladder] [Ep.PrismWindow]

theorem Near.here (hx : Near p x) (hp : Ready p) : Here x := by
  vdom [hx.bd, hp.z_here, height c]

theorem Near.pos (hx : Near p x) (hp : Ready p) : Ep.PrismPos x := by
  intro i
  have h := hx.bd.coord i
  simp only [Pi.sub_apply] at h
  vdom [h, hp.where_ i, height c, (Ep.PrismWindow.x i).2]

end

/-! ### Symbol region -/

section
variable {z z' : ℋ Z3}

theorem box_fst (h : K.FineBox c.cap z) : K.Fine c.h z.1 :=
  Scale.FineBox.fine (fun i => h (.inl i))

theorem box_snd (h : K.FineBox c.cap z) : K.Fine (c.h - c.x) z.2 :=
  Scale.FineBox.fine (fun i => h (.inr i))

theorem box_mk (hx : K.Fine c.h z.1) (hk : K.Fine (c.h - c.x) z.2) : K.FineBox c.cap z := by
  rintro (i | i)
  · exact hx.box i
  · exact hk.box i

theorem Region.here (hz : Region p z) : Here z.1 := hz.1

theorem Ready.zone (hp : Ready p) (hz : Aim.Zone p.aim c z) : Region p z :=
  ⟨hz.1, hp.wide hz.2⟩

variable [Ladder]

theorem Ready.core (hp : Ready p) (hz : Aim.Core p.aim c z) : Plateau p z.1 ∧ Wide p z.2 :=
  ⟨hz.1.fine (by price only [height c]), hp.wide hz.2⟩

variable [Ep.PrismWindow]

theorem Region.shift (hz : Region p z) (h : K.FineBox c.cap (z' - z)) : Region p z' := by
  refine ⟨?_, hz.2.shift_fine (box_snd h :)⟩
  change Here z'.1
  have hd : K.Fine c.h (z'.1 - z.1) := (box_fst h :)
  vdom [hz.here, hd, height c]

theorem Wide.region (hk : Wide p z.2) (hz : Near p z.1) : Region p z :=
  ⟨hz.here hk.toReady, hk⟩

end

end

/-! ## Tuning calculus -/

/-! ### Plot composition at fine inputs -/

section
open scoped Est
variable {m : PlotKind}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℋ (ℝ → E)} {d b : ℝ}

theorem plot_eval (fs : ℋ (ℝ → E → F)) (x : ℋ E)
    (hz : K.Plot m z)
    (hd : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine d (z t - x))
    (hs : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ y : ℋ E, K.Fine d (y - x) → K.Sym d b (fs t) y)
    (hp : ∀ y : ℋ E, K.Fine d (y - x) → K.Plot m (fun t => fs t y)) :
    K.Plot m (fun t => fs t (z t)) :=
  Scale.plot_eval hs hp (hz.sub (.const (by vdom [hz.modt .one, hd 1 .one]))) hd

theorem fixed_eval (f : ℋ (E → F)) (x : ℋ E)
    (hz : K.Plot m z)
    (hd : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine d (z t - x))
    (hs : ∀ y : ℋ E, K.Fine d (y - x) → K.Sym d b f y) :
    K.Plot m (fun t => f (z t)) :=
  plot_eval (fun _ => f) x hz hd (fun _ _ => hs) (fun _ hy => .const_bd (hs _ hy).kval)

end

private theorem fixed_rpow {z : ℋ (ℝ → ℝ)} {d : ℝ} {x : ℋ ℝ}
    (hz : K.Plot m z) (hd : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine (-d) (z t - x))
    (hm : K.Mag d x) (hp : Ev (0 < x)) (r : ℝ) :
    K.Plot m (fun t => z t ^ r) := by
  refine fixed_eval (b := d * r) (fun y : ℝ => y ^ r) x hz hd ?_
  intro y hy
  have hyp : Ev (0 < y) := by vdom [hm, hy, hp]
  have hym : K.Mag d y := by vdom [hm, hy]
  est

private theorem plot_inv_of_rsqrt {f : ℋ (ℝ → ℝ)} (hf : K.Plot m (fun t => (√(f t))⁻¹))
    (hp : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (0 < f t)) :
    K.Plot m (fun t => (f t)⁻¹) := by
  refine (hf.mul hf).congr fun t ht => ?_
  evt [hp t ht] with h
  rw [← mul_inv, Real.mul_self_sqrt h.le]

/-! ### Radial factors -/

theorem radial_mag {t : ℋ ℝ} (ht : K.PlotDom m t) : K.Mag 0 (radial m t) := by
  cases m
  · change K.Mag 0 (1 : ℋ ℝ)
    dominance only
  · exact ht.mag

theorem radial_pos {t : ℋ ℝ} (ht : K.PlotDom m t) : Ev (0 < radial m t) := by
  cases m
  · exact Ev.all one_pos
  · exact ht.pos

private theorem radial_rsqrt (m : PlotKind) : K.Plot m (fun t => (√(radial m t))⁻¹) := by
  cases m
  · exact K.plot_const _ (√1)⁻¹
  · simpa only [PlotKind.mono, radial, id_eq, zpow_neg, zpow_one] using
      K.plot_mono (m := .laur) (j := -1) (.inl rfl)

theorem radial_inv (m : PlotKind) : K.Plot m (fun t => (radial m t)⁻¹) :=
  plot_inv_of_rsqrt (radial_rsqrt m) (fun _ => radial_pos)

/-! ### Frequency paths -/

variable [Epoch] {c : Tint} {p : ℋ (Canvas c)} {k : ℋ (X 3)}

namespace Tune

variable {κ : ℋ (ℝ → X 3)}

theorem base (hk : Tune p m κ) : Wide p (κ 1) := hk.wide _ .one

theorem fine (hk : Tune p m κ) (t : ℋ ℝ) (ht : K.PlotDom m t) :
    K.Fine (c.h - c.x) (κ t - radial m t • κ 1) := by
  obtain ⟨_, hd, h⟩ := hk.close
  exact (h t ht).fine (by price only [hd])

/-- Pulling back to an undilated frequency. -/
theorem norm_fine (hk : Tune p m κ) (t : ℋ ℝ) (ht : K.PlotDom m t) :
    K.Fine (c.h - c.x) ((radial m t)⁻¹ • κ t - κ 1) := by
  have he : K.Bd 0 (radial m t)⁻¹ := by dominance only [radial_mag ht]
  refine ((hk.fine t ht).smul he).congr ?_
  evt [radial_pos ht] with h
  rw [smul_sub, inv_smul_smul₀ h.ne']

theorem ell_plot (hk : Tune p m κ) : K.Plot m (fun t => ell (κ t)) :=
  (hk.plot.eval 0).neg

variable [Ladder]

/-- The half-power of the frequency costs just Laurent powers:
extract an exact radial factor and use smooth powers on the rest. -/
theorem rsqrt_plot (hk : Tune p m κ) : K.Plot m (fun t => (√(ell (κ t)))⁻¹) := by
  have hd (t : ℋ ℝ) (ht : K.PlotDom m t) :
      K.Fine (-c.x) ((radial m t)⁻¹ * ell (κ t) - ell (κ 1)) := by
    simp only [← ell_smul]
    exact (ell_delta (hk.norm_fine t ht).bd).fine (by price only [height c])
  have hh := fixed_rpow ((radial_inv m).mul hk.ell_plot) hd hk.base.ell_mag
    hk.base.ell_pos (-(1/2))
  refine ((radial_rsqrt m).mul hh).congr fun t ht => ?_
  evt [radial_pos ht, (hk.wide t ht).ell_pos] with a b
  rw [Real.rpow_neg (mul_nonneg (inv_nonneg.mpr a.le) b.le), ← Real.sqrt_eq_rpow,
    ← mul_inv, ← Real.sqrt_mul a.le, mul_inv_cancel_left₀ a.ne']

theorem inv_plot (hk : Tune p m κ) : K.Plot m (fun t => (ell (κ t))⁻¹) :=
  plot_inv_of_rsqrt hk.rsqrt_plot fun t ht => (hk.wide t ht).ell_pos

theorem dir_plot (hk : Tune p m κ) : K.Plot m (fun t => Aim.dir (κ t)) :=
  hk.inv_plot.smul hk.plot

variable [Ep.PrismWindow]

theorem angle (hk : Tune p m κ) :
    ∃ d > c.h, ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd (-d) (Aim.dir (κ t) - Aim.dir (κ 1)) := by
  obtain ⟨d, hd, h⟩ := hk.close
  have hp : 0 < d := by price only [hd, height c]
  exact ⟨d, hd, fun t ht => (hk.base.delta hp (radial_mag ht) (h t ht)).2⟩

theorem fine_angle (hk : Tune p m κ) (t : ℋ ℝ) (ht : K.PlotDom m t) :
    K.Fine c.h (Aim.dir (κ t) - Aim.dir (κ 1)) := by
  obtain ⟨_, hd, h⟩ := hk.angle
  exact (h t ht).fine (by price only [hd])

theorem shift (hk : Tune p m κ) {v : ℋ (X 3)} (hv : K.Fine (c.h - c.x) v) :
    Tune p m (fun t => κ t + v) where
  wide t ht := (hk.wide t ht).shift_fine (by simpa only [add_sub_cancel_left])
  plot := hk.plot.add (.const_bd hv.bd)
  close := by
    obtain ⟨d, hd, h⟩ := hk.close
    obtain ⟨e, he, hb⟩ := hv.exists_bd
    refine ⟨min d (c.x + e), by price only [hd, he], fun t ht => ?_⟩
    simp only [smul_add]
    vdom [h t ht, hb, (radial_mag ht).1.smul hb]

end Tune

variable [Ladder] [Ep.PrismWindow]

theorem Wide.tune (hk : Wide p k) : Tune p .arc (fun _ => k) where
  wide _ _ := hk
  plot := .const_bd hk.bd
  close := by
    refine ⟨_, lt_add_one c.h, fun _ _ => ?_⟩
    simp only [radial, one_smul, sub_self]
    exact .zero

theorem Wide.tune_shift (hk : Wide p k) {v : ℋ (X 3)} (hv : K.Fine (c.h - c.x) v) :
    Tune p .arc (fun t => k + t • v) where
  wide t ht := hk.shift_fine (by simpa only [add_sub_cancel_left] using hv.smul ht.bd)
  plot := hk.tune.plot.add ((K.plot_id _).smul (.const_bd hv.bd))
  close := by
    obtain ⟨e, he, hb⟩ := hv.exists_bd
    refine ⟨c.x + e, by price only [he], fun t ht => ?_⟩
    simp only [radial, one_smul, add_sub_add_left_eq_sub]
    dominance only [hb, ht.bd]

theorem tune_radial (hk : ∀ t : ℋ ℝ, K.PlotDom .laur t → Wide p (t • k)) :
    Tune p .laur (fun t => t • k) where
  wide := hk
  plot := by
    have hw : Wide p k := by simpa only [one_smul] using hk 1 .one
    exact (K.plot_id _).smul (.const_bd hw.bd)
  close := by
    refine ⟨_, lt_add_one c.h, fun _ _ => ?_⟩
    simp only [radial, id_eq, one_smul, sub_self]
    exact .zero

end

/-! ## Local geometry calculus

A ball `Around a` uses the print patch radius. We use `Sends f a b` for
regular maps of this ball into another at the same radius. This packages
the domains made available by composing labels, ray flows, local inverses.
The regularity is a free first derivative with cap exponent `Ep.z`.
-/

section

open scoped Topology

variable [Epoch]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {a x y : ℋ E} {b : ℋ F} {d : ℝ}

omit [Epoch] in
theorem germ_of_bd (d : ℝ) {p : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, K.Bd d (y - x) → Ev (p y)) : Ev (∀ᶠ y in 𝓝 x, p y) := by
  have he : Ev (∀ y ∈ Metric.ball x (K.val ^ d), p y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      h _ (.of_le (hy.mono fun hy => by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le))
  evt [he]
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ (Real.rpow_pos_of_pos K.pos d)) he

theorem here_zero : Here (0 : ℋ E) := Scale.Bd.zero

theorem Here.shift_fine [Ladder] {c : Tint}
    (hx : Here x) (hy : K.Fine c.h (y - x)) : Here y :=
  ((hy.bd.mono (by price only [height c])).add hx).congr (.all (sub_add_cancel ..))

theorem Around.refl : Around a a := by
  unfold Around
  simp only [sub_self]
  exact Scale.Bd.zero

theorem Here.around (hx : Here x) : Around 0 x := by
  simpa only [Around, sub_zero]

theorem Around.here (hx : Around 0 x) : Here x := by
  simpa only [Around, sub_zero] using hx

theorem Around.trans (hx : Around a x) (hy : Around x y) : Around a y :=
  (hy.add hx).congr (Ev.all (sub_add_sub_cancel ..))

theorem Around.symm (hx : Around a x) : Around x a :=
  hx.neg.congr (Ev.all (neg_sub ..))

theorem Around.congr (hx : Around a x) (h : Ev (x = y)) : Around a y := by
  unfold Around Here
  evrw [← h]
  exact hx

theorem Around.pair {v : ℋ F} (hx : Around a x) (hv : Around b v) :
    Around (a, b) (x, v) :=
  (hx.prodMk hv :)

theorem Around.fst {p z : ℋ (E × F)} (hz : Around p z) : Around p.1 z.1 :=
  (Scale.Bd.fst hz :)

theorem Around.snd {p z : ℋ (E × F)} (hz : Around p z) : Around p.2 z.2 :=
  (Scale.Bd.snd hz :)

theorem Around.germ (hx : Around a x) {p : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, Around a y → Ev (p y)) : Ev (∀ᶠ y in 𝓝 x, p y) :=
  germ_of_bd _ (fun y hy => h y (hx.trans hy))

variable {ι κ : Type} [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [Axes E ι] {f : ℋ (E → F)}

/-- Map regularity: free first derivative. -/
abbrev Glide (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.Wander Ep.z (-Ep.z) f x

/-- Regular ball map. -/
structure Sends (f : ℋ (E → F)) (a : ℋ E) (b : ℋ F) : Prop where
  go {x : ℋ E} : Around a x → Around b (f x)
  glide {x : ℋ E} : Around a x → Glide f x

theorem Glide.diff (hf : Glide f x) : Ev (DifferentiableAt ℝ f x) :=
  hf.uc.diff le_top

theorem Glide.pd (hf : Glide f x) (i : ι) : K.Sym Ep.z 0 (StableAttractors.pd i f) x :=
  (hf.kpd i).kmono (by price only)

theorem Glide.cap (hf : Glide f x) (hb : K.Bd 0 (f x)) : K.Sym Ep.z 0 f x :=
  (hf.kmono (neg_nonpos.mpr (Epoch.tiny_pos _).le)).ksym hb

theorem Glide.pay (hf : Glide f x) (h : Ep.z ≤ d) : K.Wander d (-d) f x :=
  hf.kpay h (by price only)

theorem Glide.dot [Fintype κ] {f : ℋ (E → κ → ℝ)} {v : ℋ (κ → ℝ)}
    (hf : Glide f x) (hv : K.Bd 0 v) : Glide (fun y => v ⬝ᵥ f y) x :=
  Gauge.Drift.sum _ fun j _ =>
    ((hf.apply j).ksmul (hv.coord j)).kmono (by price only)

theorem Glide.gentle [Ladder] (hf : Glide f x) (hb : K.Bd 0 (f x)) : Ret.Gentle f x :=
  ⟨(hf.cap hb).kcost (by price only), fun i => (hf.pd i).kcost (by price only)⟩

theorem Sends.gentle [Ladder] (hf : Sends f a 0) (hx : Around a x) : Ret.Gentle f x :=
  (hf.glide hx).gentle ((hf.go hx).here.mono (by price only))

theorem Around.segment {w : ℋ E} (hx : Around a x) (hy : Around a y)
    (hw : Ev (w ∈ segment ℝ x y)) : Around a w :=
  Scale.Bd.of_dom (hx.dom.on_segment hy.dom hw)

section
variable [Fintype ι]

theorem cap_lip {b r t : ℝ} (hx : Around a x) (hy : Around a y)
    (hf : ∀ w : ℋ E, Around a w → K.Sym d b f w)
    (h : K.Bd r (x - y)) (ht : b + d + r ≤ t) :
    K.Bd t (f x - f y) := by
  have s := Gauge.dom_segment (fun w hw =>
    let g := hf w (hy.segment hx hw)
    ⟨g.uc.diff le_top, fun i => (g.kpd i).kval.dom⟩)
  dominance only [s, h, ht]

theorem cap_close [Ladder] (hx : Around a x) (hy : Around a y)
    (hf : ∀ w : ℋ E, Around a w → K.Sym Ep.z 0 f w) :
    K.Bd (-0.7 * l) (f x - f y) :=
  cap_lip hx hy hf (hy.symm.trans hx) (by price only)

theorem glide_lip (hf : ∀ w : ℋ E, Around a w → Glide f w)
    (hx : Around a x) (hy : Around a y) : K.g.Dom (f x - f y) ‖x - y‖ := by
  simpa only [one_mul] using Gauge.dom_segment (fun w hw =>
    let h := hf w (hy.segment hx hw)
    ⟨h.diff, fun i => Scale.Bd.zero_iff.mp (h.pd i).kval⟩)

theorem Sends.lip (hf : Sends f a b) (hx : Around a x) (hy : Around a y)
    (hd : K.Bd d (x - y)) : K.Bd d (f x - f y) :=
  Scale.Bd.of_dom ((glide_lip (fun _ => hf.glide) hx hy).trans hd.dom.norm)

theorem Sends.of_glide (hf : ∀ x : ℋ E, Around a x → Glide f x)
    (ha : Around b (f a)) : Sends f a b where
  glide := hf _
  go hx := ha.trans (Scale.Bd.of_dom ((glide_lip hf hx .refl).trans hx.dom.norm))

end

namespace Sends

variable {c : ℋ G}

theorem congr {g : ℋ (E → F)}
    (hf : Sends f a b) (h : ∀ x : ℋ E, Around a x → Ev (g x = f x)) : Sends g a b where
  go hx := (hf.go hx).congr ((h _ hx).mono fun e => e.symm)
  glide hx := (hf.glide hx).congr (hx.germ h)

theorem comp [Axes F κ] [Fintype κ] {g : ℋ (F → G)} (hg : Sends g b c)
    (hf : Sends f a b) : Sends (fun x => g (f x)) a c where
  go hx := hg.go (hf.go hx)
  glide hx := (hf.glide hx).kthenD (hg.glide (hf.go hx))

theorem id (a : ℋ E) : Sends (fun x => x) a a where
  go hx := hx
  glide _ := Gauge.Drift.kid _

theorem pair {g : ℋ (E → G)} (hf : Sends f a b) (hg : Sends g a c) :
    Sends (fun x => (f x, g x)) a (b, c) where
  go hx := (hf.go hx).pair (hg.go hx)
  glide hx := (hf.glide hx).prodMk (hg.glide hx)

theorem const {v : ℋ F} (h : Around b v) : Sends (fun _ => v) a b where
  go _ := h
  glide _ := Gauge.Drift.const _

theorem move {a' : ℋ E} {b' : ℋ F} (hf : Sends f a b) (ha : Around a a')
    (hb : Around b b') : Sends f a' b' where
  go hx := hb.symm.trans (hf.go (ha.trans hx))
  glide hx := hf.glide (ha.trans hx)

theorem fst {f : ℋ (E → F × G)} {b : ℋ (F × G)} (hf : Sends f a b) :
    Sends (fun x => (f x).1) a b.1 where
  go hx := (hf.go hx).fst
  glide hx := (hf.glide hx).fst

theorem snd {f : ℋ (E → F × G)} {b : ℋ (F × G)} (hf : Sends f a b) :
    Sends (fun x => (f x).2) a b.2 where
  go hx := (hf.go hx).snd
  glide hx := (hf.glide hx).snd

theorem tail {n : ℕ} {f : ℋ (E → X (n+1))} (hf : Sends f a 0) :
    Sends (fun x => X.tail (f x)) a 0 where
  go hx := Here.around (hf.go hx).here.tail
  glide hx := SymbolEst.Linear.tail (hf.glide hx)

theorem coord {n : ℕ} {f : ℋ (E → X n)} (hf : Sends f a 0) (i : Fin n) :
    Sends (fun x => f x i) a 0 where
  go hx := Here.around ((hf.go hx).here.coord i)
  glide hx := (hf.glide hx).apply i

theorem cons {n : ℕ} {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}
    (hf : Sends f a 0) (hg : Sends g a 0) :
    Sends (fun x => X.cons (f x) (g x)) a 0 where
  go hx := Here.around ((hf.go hx).here.cons (hg.go hx).here)
  glide hx := (SymbolEst.Linear.cons (hf.glide hx) (hg.glide hx)).mono (by dominance only)

end Sends

/-! ### Chart inversion -/

omit [Epoch] in
private theorem make_inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : ℋ (E →L[ℝ] F))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ v : ℋ F, K.Bd 0 v → ∃ w : ℋ E, K.Bd 0 w ∧ Ev (T w = v)) :
    ∃ L : ℋ (F →L[ℝ] E), K.g.Dom L 1 ∧ Ev (Function.LeftInverse L T ∧ Function.Injective L) := by
  have hs : Ev (Function.Surjective T) := by
    refine Ev.forall_iff.mpr fun v => ?_
    obtain ⟨w, _, he⟩ := h ((1 + ‖v‖)⁻¹ • v) (by dominance only)
    evt [he]
    exact ⟨(1 + ‖v‖) • w, by rw [map_smul, he, smul_inv_smul₀ (by price only)]⟩
  have hi : Ev (∃ L : F →L[ℝ] E, Function.LeftInverse L T ∧ Function.Injective L) := by
    evt [hs]
    let e := LinearEquiv.ofBijective T.toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩
    exact ⟨e.symm.toContinuousLinearEquiv, e.symm_apply_apply, e.symm.injective⟩
  obtain ⟨L, hL⟩ := Ev.exists_iff.mp hi
  refine ⟨L, Scale.Bd.zero_iff.mp (.of_clm fun v hv => ?_), hL⟩
  obtain ⟨w, hw, he⟩ := h v hv
  refine hw.congr ?_
  evt [hL, he]
  rw [← he, hL.1]

variable [Axes F κ]

/-- Inverse regularity and identities on the same balls. -/
structure Reverses (f : ℋ (E → F)) (g : ℋ (F → E)) (a : ℋ E) (b : ℋ F) : Prop
    extends Sends g b a where
  left {x : ℋ E} : Around a x → Ev (g (f x) = x)
  right {y : ℋ F} : Around b y → Ev (f (g y) = y)

variable [Fintype ι] [Fintype κ]

/-- Ball inverse from a tame preimage condition on the differential at one point. -/
theorem Sends.reverse [Ladder] (hf : Sends f a b) (hx : Around a x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ v : ℋ F, K.Bd 0 v → ∃ w : ℋ E, K.Bd 0 w ∧ Ev (fderiv ℝ f x w = v)) :
    Reverses f (localInv f x) a b := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have : FiniteDimensional ℝ F := Axes.finiteDimensional
  have hc : K.g.IsChart ⊤ f x (K.val ^ Ep.z) (K.val ^ (-0.8*l)) := {
    order := le_top
    cost := by dominance only
    radius := by dominance only
    strict := by dominance only
    drift := fun _ hw => (hf.glide (hx.trans (.of_dom hw))).mono (by dominance only)
    regular := make_inverse _ hdim h
  }
  have ha := hf.go hx
  exact {
    go := fun hy => hx.trans (.of_dom (hc.right_near (ha.symm.trans hy).dom).1)
    glide := fun hy => (hc.inv (ha.symm.trans hy).dom).mono (by dominance only)
    left := fun hy => hc.left (hx.symm.trans hy).dom
    right := fun hy => (hc.right_near (ha.symm.trans hy).dom).2
  }

theorem Glide.derivative (hf : Glide f x) {v : ℋ E} (hv : K.Bd d v) :
    K.Bd d (fderiv ℝ f x v) := by
  simp only [fderiv_eq_sum]
  refine Scale.Bd.sum _ fun i _ => ?_
  exact ((Scale.Bd.of_dom (hv.dom.clm (Axes.coord i))).smul (hf.pd i).kval).mono (by price only)

/-- Inverse in the last variables. -/
structure ShearInv (f g : ℋ (E × F → F)) (a : ℋ (E × F)) (b : ℋ F) : Prop
    extends Sends g (a.1, b) a.2 where
  left {x : ℋ (E × F)} : Around a x → Ev (g (x.1, f x) = x.2)
  right {y : ℋ (E × F)} : Around (a.1, b) y → Ev (f (y.1, g y) = y.2)

omit [Epoch] in
private theorem shear_derivative (f : E × F → F) (x : E × F)
    (hf : DifferentiableAt ℝ f x) (v : E × F) :
    fderiv ℝ (shear f) x v = (v.1, fderiv ℝ f x v) :=
  DFunLike.congr_fun (hasFDerivAt_fst.prodMk hf.hasFDerivAt).fderiv v

/-- Shear inversion when the last partial differential is a scalar unit. -/
theorem Sends.unshear [Ladder] {f : ℋ (E × F → F)} {a x : ℋ (E × F)}
    (hf : Sends f a b) (hx : Around a x) {r : ℋ ℝ} (hr : K.Mag 0 r)
    (h : Ev (∀ v : F, fderiv ℝ f x (0, v) = r • v)) :
    ShearInv f (unshear f x) a b := by
  have hs : Sends (shear f) a (a.1, b) := (Sends.id a).fst.pair hf
  have hi : Reverses (shear f) (localInv (shear f) x) a (a.1, b) := by
    refine hs.reverse hx rfl ?_
    intro v hv
    let u : ℋ (E × F) := (v.1, 0)
    refine ⟨u + (0, r⁻¹ • (v.2 - fderiv ℝ f x u)), ?_, ?_⟩
    · have hu : K.Bd 0 u := hv.fst.prodMk .zero
      refine hu.add (.prodMk .zero ?_)
      dominance +defeq only [hr, hv.snd, (hf.glide hx).derivative hu]
    · have hr' : Ev (r ≠ 0) := by dominance only [hr]
      evt [hr', h, (hf.glide hx).diff] with hn he hd
      rw [shear_derivative _ _ hd, map_add, he, smul_inv_smul₀ hn, add_sub_cancel]
      simp only [u, Prod.fst_add, add_zero, Prod.mk.eta]
  refine ⟨hi.toSends.snd, fun hy => (hi.left hy).mono fun h => congrArg Prod.snd h,
    fun {y} hy => ?_⟩
  evt [hi.right hy] with he
  have he₁ : (localInv (shear f) x y).1 = y.1 := (congrArg Prod.fst he :)
  rw [← he₁]
  exact congrArg Prod.snd he

end

/-! ## Short rays -/

/-- Part of `Ep.PhotoExtra.route` used for optics. -/
class ShortRoutes [Epoch] : Prop where
  route (c : Tint) (t : ℋ ℝ) (Z : ℋ (Ray.Phase 3))
      (hx : Here (Ray.event 0 Z)) (hm : K.Mag 0 Z.2) (ht : Here t) :
    Ev (Ray.Flows (Ep.print0 c.sender) 0 0 t Z) ∧
    Glide (fun p : ℝ × ℝ × Ray.Phase 3 =>
        Ray.flow (Ep.print0 c.sender) 0 p.1 p.2.1 p.2.2)
      (0, t, Z)

/-! ## Masks -/

open scoped Topology

theorem mask_cap (d : ℝ) (a x : ℋ (X 3)) : K.Sym d 0 (mask d a) x :=
  Scale.Bump.sym K Ep.spotMask d a x

variable {d : ℝ} {a x : ℋ (X 3)}

theorem mask_one (h : K.Fine d (x - a)) : Ev (mask d a x = 1) :=
  Scale.Bump.one Ep.spotMask h

theorem mask_germ (h : ¬ K.Bd (-d) (x - a)) : Ev (∀ᶠ y in 𝓝 x, mask d a y = 0) :=
  Scale.Bump.zero Ep.spotMask h

theorem mask_zero (h : ¬ K.Bd (-d) (x - a)) : Ev (mask d a x = 0) :=
  (mask_germ h).mono fun hh => hh.self_of_nhds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
