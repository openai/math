module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.FieldCosts

/-!
# Comparing tiers and scales

Also norms and integer costs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

variable [M : World]

structure Step (l l' : Tier) : Prop where
  wide {x : ★ ℝ} : l.wide x → 0 ≤ x → l'.wide x
  high {x : ★ ℝ} : l.high x → 0 ≤ x → l'.high x

variable {l l' l'' : Tier} {x : ★ ℂ}

theorem Step.trans (h : Step l l') (h' : Step l' l'') : Step l l'' :=
  ⟨fun h1 h0 => h'.wide (h.wide h1 h0) h0, fun h1 h0 => h'.high (h.high h1 h0) h0⟩

variable [Arith M] {u v : ★ ℝ}

theorem Sound.stepSmall (g : Sound l) : Step Tier.small l :=
  ⟨g.wide.limited, g.high.limited⟩

theorem tiny_low (hu : Huge u) : Step (.tiny u) (.low u) :=
  ⟨fun hx _ => hx.subpower hu,
    fun hx _ => hx.subpower hu.subpower_log hu⟩

theorem low_poly : Step (.low u) (.poly u) :=
  ⟨fun hx _ => hx.poly, fun hx _ => hx.poly⟩

theorem poly_low (hu : Huge u) (hv : Subpower u v) (hv0 : 0 ≤ v) :
    Step (.poly v) (.low u) :=
  ⟨fun hx _ => hx.trans_subpower hv hv0 hu, fun hx _ => hx.trans_subpower hv hv0 hu⟩

theorem low_low (hu : Huge u) (hv : Poly u v) (hv0 : 0 ≤ v) :
    Step (.low v) (.low u) :=
  ⟨fun hx _ => hx.trans hv hv0 hu, fun hx _ => hx.trans hv hv0 hu⟩

theorem poly_poly (hu : Huge u) (hv : Poly u v) (hv0 : 0 ≤ v) :
    Step (.poly v) (.poly u) :=
  ⟨fun hx _ => hx.trans hv hv0 hu, fun hx _ => hx.trans hv hv0 hu⟩

variable [Book M]

theorem Paid.step (hx : Paid l x) (h : Step l l') : Paid l' x :=
  ⟨hx.alg, h.wide hx.deg (deg_nonneg _), h.high hx.height (height_nonneg _)⟩

theorem SmallCost.tiny (hx : SmallCost x) (hu : Huge u) : TinyCost u x :=
  hx.step (soundTiny hu).stepSmall

theorem SmallCost.low (hx : SmallCost x) (hu : Huge u) : LowCost u x :=
  hx.step (soundLow hu).stepSmall

theorem SmallCost.poly (hx : SmallCost x) (hu : Huge u) : PolyCost u x :=
  hx.step (soundPoly hu).stepSmall

theorem TinyCost.low (hx : TinyCost u x) (hu : Huge u) : LowCost u x :=
  hx.step (tiny_low hu)

theorem LowCost.poly (hx : LowCost u x) : PolyCost u x := hx.step low_poly

theorem smallCost_of_fits {d h : ★ ℝ} (hx : FitsCost d h x) (hd : Limited d)
    (hh : Limited h) : SmallCost x :=
  Paid.of_fits hx hd hh soundSmall

open RealAPI

omit [Book M] in
theorem band_log {y : ★ ℝ} (hy : Poly u y) (hu : Huge u) :
    Band (sLog u) (sLog (max 1 y)) := by
  obtain ⟨n, hn⟩ := (Poly.one hu).max hy
  exact ⟨n, exp_le_exp.mp (by
    rw [exp_log (by positivity), exp_nat_mul, exp_log hu.pos]
    exact hn)⟩

omit [Book M] in
theorem poly_exp {y : ★ ℝ} (hy : Band (sLog u) y) (hu : Huge u) :
    Poly u (sExp y) := by
  obtain ⟨n,hn⟩ := hy
  have := exp_le_exp.mpr hn
  rw [exp_nat_mul, exp_log hu.pos] at this
  exact ⟨n,this⟩

theorem tinyCost_int {z : ★ ℤ} (hz : Poly u |(z : ★ ℝ)|) (hu : Huge u) :
    TinyCost u (z : ★ ℂ) :=
  Paid.of_fits (fits_int z) Limited.one (band_log hz hu) (soundTiny hu)

theorem Paid.bounds (hx : Paid l x) (g : Strong l) :
    ∃ t, l.high t ∧ 0 ≤ t ∧ cnorm x ≤ sExp t ∧ (x ≠ 0 → sExp (-t) ≤ cnorm x) :=
  ⟨_,g.mix hx.deg hx.height (deg_nonneg _),mul_nonneg (deg_nonneg _) (height_nonneg _),
    fits_upper hx.fits, fits_lower hx.fits⟩

theorem TinyCost.norm (hx : TinyCost u x) (hu : Huge u) : Poly u (cnorm x) := by
  obtain ⟨_,ht,_,h,_⟩ := hx.bounds (strongTiny hu)
  exact (poly_exp ht hu).of_le h

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
