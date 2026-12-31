module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Short ride estimates

Here we use the analytic germ of a chord ride, with control of the
displacements, as in the diameter-scale Taylor expansions underlying
ADS dann. We derive Cauchy estimates needed for mobility (before
discussing actual weights or operators).

In particular, consider transporting a perturbation of observation
when riding **the same gap**. The induced perturbation in child depth
has width controlled by observation depth width and the product
of gap size and angular width. This uses costs at the scale of the
whole chord, not of any smaller taper.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

section Rows

/-! A useful detail: no constraint on T,Z in the row Cauchy estimate.
Arbitrarily long lines in those directions are available. -/

variable {p : Stool} {a a' : K4} {q : ℝ}

private theorem high_scale {r : ℝ} {z t : K}
    (hz : Price (r + q) z) (ht : t ∈ delta) :
    High r (t • mon (-q) • z) :=
  ((show High 0 t from ht).smul_price ((Price.mon _).smul hz)).mono (by linarith)

theorem Stool.row_line
    (hx : Price (p.r + q) (a' 2 - a 2))
    (hy : Price (p.s + q) (a' 3 - a 3)) (ha : a ∈ p.rows) {t} (ht : t ∈ delta) :
    a + t • mon (-q) • (a' - a) ∈ p.rows := by
  apply keep ha <;> rw [Pi.add_apply, add_sub_cancel_left]
  · exact high_scale hx ht
  · exact high_scale hy ht

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] {r : ℝ} {f : K4 → A}

theorem price_sub_rows (hol : Hol f p.rows) (hp : ∀ v ∈ p.rows, Price r (f v))
    (ha : a ∈ p.rows) (ha' : a' ∈ p.rows)
    (hx : Price (p.r + q) (a' 2 - a 2)) (hy : Price (p.s + q) (a' 3 - a 3)) :
    Price (r + q) (f a' - f a) :=
  hol.price_sub_scaled hp ha' ha (fun _ ht => Stool.row_line hx hy ha ht)

theorem high_sub_rows (hol : Hol f p.rows) (hp : ∀ v ∈ p.rows, Price r (f v))
    (ha : a ∈ p.rows) (ha' : a' ∈ p.rows)
    (hx : High (p.r + q) (a' 2 - a 2)) (hy : High (p.s + q) (a' 3 - a 3)) :
    High (r + q) (f a' - f a) := by
  obtain ⟨x,hx,h1⟩ := hx
  obtain ⟨y,hy,h2⟩ := hy
  let c := min (x - p.r) (y - p.s)
  have hc : q < c := lt_min (by linarith) (by linarith)
  have cr : c ≤ x - p.r := min_le_left ..
  have cs : c ≤ y - p.s := min_le_right ..
  exact ⟨r+c, by gcongr, price_sub_rows hol hp ha ha' (h1.mono (by linarith)) (h2.mono (by linarith))⟩

end Rows

/-- A short ride germ with the usual rates. -/
structure Flight (F : K4 → K → K4) (p : Stool) (ζ ℓ : ℝ) : Prop extends Rates p ζ ℓ where
  hol : Hol (Function.uncurry F) ((p.dress ζ ζ).rows ×ˢ disc ζ 0)
  drift {a h} : a ∈ (p.dress ζ ζ).rows →
    ∀ {q}, ℓ ≤ q → Price q h → Price q (F a h - a)
  x {a h} : a ∈ (p.dress (2*ℓ) ℓ).rows →
    ∀ {q}, ℓ ≤ q → Price q h → Price (q + ℓ) (F a h 2 - a 2)

variable {F : K4 → K → K4} {p : Stool} {ζ ℓ q : ℝ} {a a' : K4} {h k : K}

theorem Ping.Ride.flight {m : Ping} {check} (r : m.Ride p ζ ℓ check)
    (rates : Rates p ζ ℓ) : Flight m.child p ζ ℓ where
  toRates := rates
  hol := r.hol
  drift := r.drift
  x := r.x

omit [Zoom] in
theorem price_of_mem {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {y z : A}
    (hy : Price q y) (hz : z ∈ disc q y) : Price q z := by
  simpa using (mem_disc.mp hz).price.add hy

theorem Rates.mem (h : Rates p ζ ℓ) {x : K} (hx : Price ℓ x) :
    x ∈ disc ζ 0 := by simpa [mem_disc] using hx.high h.lt

theorem Rates.expand (h : Rates p ζ ℓ) : (p.dress (2*ℓ) ℓ).rows ⊆ (p.dress ζ ζ).rows :=
  Stool.subset_dress (p := p.dress (2*ℓ) ℓ) (show ζ ≤ 2*ℓ by linarith [h.pos, h.lt]) h.lt.le

namespace Flight

variable (f : Flight F p ζ ℓ)
include f

theorem hol_fix (ha : a ∈ (p.dress ζ ζ).rows) (hh : Price ℓ h) :
    Hol (F a) (disc ℓ h) :=
  f.hol.comp ((Hol.const a).pair .id)
    (fun _ hk => ⟨ha, f.mem (price_of_mem hh hk)⟩)

theorem hol_rows (hh : Price ℓ h) :
    Hol (fun a => F a h) (p.dress ζ ζ).rows :=
  f.hol.comp (Hol.id.pair (.const h)) (fun _ ha => ⟨ha, f.mem hh⟩)

variable [ArcTheory]

theorem hol_velocity : Hol (Function.uncurry fun a h => difZ (F a) h 1)
    ((p.dress ζ ζ).rows ×ˢ disc ζ 0) := by
  refine (f.hol.hol_difZ_const (Stool.wide_rows.prod (.disc ..)) (0,1)).congr ?_
  rintro ⟨a,h⟩ -
  apply difZ_congr_line
  filter_upwards with t
  simp

omit f in
private theorem price_vel {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : K → A} {r : ℝ} {c : A} (hol : Hol g (disc ℓ h))
    (hp : ∀ k ∈ disc ℓ h, Price r (g k - c)) :
    Price (r - ℓ) (difZ g h 1) := by
  have u := (hol.sub (.const c)).price_difZ_disc hp mem_disc_self .one
  rwa [(hol.at_disc mem_disc_self).difZ_sub (.const c), difZ_const, sub_zero, add_zero] at u

theorem velocity (ha : a ∈ (p.dress ζ ζ).rows) (hh : Price ℓ h) :
    Price 0 (difZ (F a) h 1) := by
  simpa using price_vel (f.hol_fix ha hh)
    (fun _ hk => f.drift ha le_rfl (price_of_mem hh hk))

theorem velocity_x (ha : a ∈ (p.dress (2*ℓ) ℓ).rows) (hh : Price ℓ h) :
    Price ℓ (difZ (F a) h 1 2) := by
  have hol := f.hol_fix (f.expand ha) hh
  rw [← (((hol.at_disc mem_disc_self).hasDifZ 1).apply 2).difZ]
  simpa using price_vel (hol.apply 2) (fun _ hk => f.x ha le_rfl (price_of_mem hh hk))

theorem step (ha : a ∈ (p.dress ζ ζ).rows) (hh : Price ℓ h)
    (hq : ℓ ≤ q) (hk : High q (k - h)) : High q (F a k - F a h) := by
  have u := ((f.hol_fix ha hh).sub (.const a)).high_sub_disc
    (fun _ hz => f.drift ha le_rfl (price_of_mem hh hz))
    (mem_disc.mpr (hk.mono hq)) mem_disc_self hk
  simpa using u

theorem step_x_price (ha : a ∈ (p.dress (2*ℓ) ℓ).rows) (hh : Price ℓ h)
    (hk : k ∈ disc ℓ h) (hd : Price q (k - h)) : Price (q+ℓ) (F a k 2 - F a h 2) := by
  have u := (((f.hol_fix (f.expand ha) hh).apply 2).sub (.const (a 2))).price_sub_disc
    (fun _ hz => f.x ha le_rfl (price_of_mem hh hz))
    hk mem_disc_self hd
  simpa using u.mono (show q + ℓ ≤ _ by linarith)

theorem step_x (ha : a ∈ (p.dress (2*ℓ) ℓ).rows) (hh : Price ℓ h)
    (hq : ℓ ≤ q) (hk : High q (k - h)) : High (q+ℓ) (F a k 2 - F a h 2) := by
  have hmem := mem_disc.mpr (hk.mono hq)
  obtain ⟨s,hs,hprice⟩ := hk
  exact ⟨s + ℓ, by gcongr, f.step_x_price ha hh hmem hprice⟩

theorem velocity_x_high (ha : a ∈ (p.dress (2*ℓ) ℓ).rows) (hh : Price ℓ h)
    (hq : ℓ ≤ q) (hk : High q (k - h)) :
    High q (difZ (F a) k 1 2 - difZ (F a) h 1 2) := by
  have hol : Hol (fun t => difZ (F a) t 1) (disc ℓ h) :=
    (f.hol_fix (f.expand ha) hh).hol_difZ_const (.disc ..) 1
  simpa using (hol.apply 2).high_sub_disc
    (fun _ hz => f.velocity_x ha (price_of_mem hh hz))
    (mem_disc.mpr (hk.mono hq)) mem_disc_self hk

theorem velocity_x_exact (ha : a ∈ (p.dress (2*ℓ) ℓ).rows) (hh : Price ℓ h)
    (hv : ExactPrice ℓ (difZ (F a) h 1 2)) (hk : k ∈ disc ℓ h) :
    ExactPrice ℓ (difZ (F a) k 1 2) := by
  simpa using hv.add (f.velocity_x_high ha hh le_rfl (mem_disc.mp hk))

/-! ## Moving the observation -/

variable {r s : ℝ}

theorem variation (ha : a ∈ (p.dress ζ ζ).rows) (ha' : a' ∈ (p.dress ζ ζ).rows)
    (hx : High r (a' 2 - a 2)) (hy : High s (a' 3 - a 3))
    (hq : ℓ ≤ q) (hh : Price q h) :
    High (min r s + q - ζ) ((F a' h - a') - (F a h - a)) := by
  have xr : ζ + (min r s - ζ) ≤ r := by simp
  have ys : ζ + (min r s - ζ) ≤ s := by simp
  have u := high_sub_rows ((f.hol_rows (hh.mono hq)).sub .id)
    (fun _ hz => f.drift hz hq hh) ha ha' (hx.mono xr) (hy.mono ys)
  exact u.mono (by linarith)

/-- In estimating depth displacement variation we exploit its smallness
on a widened pose. -/
theorem variation_depth (ha : a ∈ (p.dress (2*ℓ) ℓ).rows)
    (ha' : a' ∈ (p.dress (2*ℓ) ℓ).rows)
    (hx : High (2*ℓ + r) (a' 2 - a 2)) (hy : High (ℓ + r) (a' 3 - a 3))
    (hq : ℓ ≤ q) (hh : Price q h) :
    High (q+ℓ+r) ((F a' h 2 - a' 2) - (F a h 2 - a 2)) :=
  high_sub_rows
    ((((f.hol_rows (hh.mono hq)).apply 2).sub (Hol.id.apply 2)).mono f.expand)
    (fun _ hz => f.x hz hq hh) ha ha' hx hy

theorem variation_x (ha : a ∈ (p.dress (2*ℓ) ℓ).rows)
    (ha' : a' ∈ (p.dress (2*ℓ) ℓ).rows)
    (hx : High r (a' 2 - a 2)) (hy : High s (a' 3 - a 3))
    (hq : ℓ ≤ q) (hh : Price q h) :
    High (min r (s+q)) (F a' h 2 - F a h 2) := by
  let b := min r (s+q)
  have br : b ≤ r := min_le_left ..
  have bs : b ≤ s+q := min_le_right ..
  have xr : 2 * ℓ + (b - (q+ℓ)) ≤ r := by linarith
  have ys : ℓ + (b - (q+ℓ)) ≤ s := by linarith
  have u := f.variation_depth ha ha' (hx.mono xr) (hy.mono ys) hq hh
  rw [add_sub_cancel ..] at u
  rw [sub_sub_sub_comm] at u
  simpa using u.add (hx.mono br)

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
