module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Light

/-!
# Momenta for the annual waves

Evaluate the Penrose carrier momentum in a patch, for single-leg
(secular) and virtual waves. For virtual waves, separate the square
from zero, and retain longitude precision away from poles. For
single-leg waves, compute with the **leg receipt**, transferring
longitude clearance from the rectified momentum. In particular the
leading longitude is nonzero, and we can normalize by it to obtain
a momentum agreeing very well with the leg. Use higher eikonal
accuracy on that leg receipt for its square.

We then obtain uniformity through tag shifts, and provide tools for
clipping on a wider domain.

The estimates on secular and virtual momenta assume only a short
list of tests on
the code (`Flash`); this covers a wider domain than we need
for admission or through tag shifts.

We conclude with sharper patch estimates for frequency detection,
including through tilts, this time at nonzero entries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open Showtime
open scoped Matrix Classical

def gram (a : Atlas b) (c : a.Cell) := (a.lensAt c).metric b.ann a.lamp

/-! ## Momentum estimates -/

/-- Working hypotheses from atlas credentials. -/
structure LampRig (a : Atlas b) : Prop extends Rig a, a.Bells where
  receipt {c job} : a.works c job → a.Receipt c job
  blades {c job} : a.works c job → a.Blades c job
  remnant {c job y} : a.works c job → Slate.Owned y job → Price (-b.i 4) y →
    Price (0.5*Rung.freq*b.d) (a.blade c y - a.blade c (rect y))
  det (c) {q} : q ∈ Glass.patch → ExactPrice 0 (gram a c q).det

abbrev Fq (b : Book) := Rung.freq * b.d

abbrev padq (b : Book) := 2*b.i 21

section
variable (a : Atlas b) (c : a.Cell)

structure Flash (e : Code b.page K) : Prop where
  works : a.works c e.job
  owned : Slate.Owned e.1 e.job
  cheap : Price (-b.i 4) e.1
  long : ¬e.Pole → Low (padq b) (a.blade c e.1 0)
  squareTest : ¬e.Single → Low (padq b) (Bazaar.square (a.blade c e.1))

def paper {m : Menu} (e : Code m K) : Slate m K :=
  if e.Single then e.point.put e.phrase else e.1

/-- Raw, still in atlas-base normalization. -/
def sound (y : Slate b.page K) (q : KV 4) := a.base⁻¹ • a.bell c y q

/-- Frequency for patch inversion. -/
def hz (e : Code b.page K) : K :=
  if e.Single then a.bell c (paper e) 0 0 else a.base

/-- Momentum in this normalization. -/
def wave (e : Code b.page K) (q : KV 4) := (hz a c e)⁻¹ • a.bell c (paper e) q

end

def square (M : KMat 4 4) (v : KV 4) := v ⬝ᵥ (M *ᵥ v)

/-! ### Perturbations, plane and metric -/

section
omit [Request] [Design] [Forecast] [Zoom]

variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {p q : ℝ} {x y : A}

theorem pay (px : Price p x) (d : Price q (y-x)) (le : p ≤ q) : Price p y := by
  simpa using (d.mono le).add px

theorem keepLow (lo : Low p x) (d : High p (y-x)) : Low p y := by
  simpa using lo.sub d.sub_symm

theorem keep (lo : Low p x) (d : High p (y-x)) (ex : ExactPrice q x) : ExactPrice q y := by
  simpa using ex.sub (d.sub_symm.mono (ex.low_iff.mp lo))

end
section
omit [Request] [Design] [Forecast]

theorem plane_vec (v : KV 4) :
    Glass.plane *ᵥ v = ![-v 3, v 1, v 2, -v 0] := by
  funext i
  fin_cases i <;> simp [Glass.plane, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem plane_sq (v : KV 4) : square Glass.plane v = Bazaar.square v := by
  rw [square, plane_vec]
  simp [dotProduct, Fin.sum_univ_four, Bazaar.square]
  ring

theorem plane_plane : (Glass.plane : KMat 4 4) * Glass.plane = 1 :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [← Matrix.mulVec_mulVec, plane_vec, plane_vec, Matrix.one_mulVec]
    generalize (Pi.single i 1 : KV 4) = v
    funext j
    fin_cases j <;> simp

theorem price_plane : Price 0 (Glass.plane : KMat 4 4) := by
  have z : Price 0 (0 : K) := Price.zero
  have p : Price 0 (1 : K) := Price.one
  exact quad (quad z z z p.neg) (quad z p z z) (quad z z p z) (quad p.neg z z z)

theorem pay_dot {p q : ℝ} {x y : KV 4} (hx : Price p x) (hy : Price q y) :
    Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (hx i).mul (hy i)

theorem square_smul (M : KMat 4 4) (k : K) (x : KV 4) :
    square M (k • x) = k^2 * square M x := by
  rw [square, square, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, sq]
  rfl

end

variable {c : a.Cell} {q : KV 4}

theorem gaps (b : Book) : 0 < b.i 21 ∧ 1e6 * b.i 21 < b.d ∧ 1e6*b.d < Fq b := by
  eprice [b.yr.pos]

namespace LampRig
variable (h : LampRig a)
include h

theorem flat (m : q ∈ Glass.patch) : Price (0.79*b.d) (gram a c q - Glass.plane) :=
  (h.lit c).flat m

theorem price_gram (m : q ∈ Glass.patch) : Price 0 (gram a c q) :=
  pay price_plane (h.flat m) (by karith [h.d])

theorem price_inv (m : q ∈ Glass.patch) : Price 0 (gram a c q)⁻¹ := by
  simpa using (h.price_gram m).matrix_invZ (h.det c m).low

theorem flat_inv (m : q ∈ Glass.patch) : Price (0.79*b.d) ((gram a c q)⁻¹ - Glass.plane) := by
  have e := ((h.price_inv (c := c) m).mul (h.flat (c := c) m).sub_symm).mul price_plane
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.det c m).ne_zero),
    one_mul, mul_assoc, plane_plane, mul_one, zero_add, add_zero] at e
  exact e

/-- Compare a square with its blade model. -/
theorem test (m : q ∈ Glass.patch) {x y : KV 4} (cheap : Price (-b.i 21) y)
    (d : Price (0.1*b.d) (x-y)) :
    Price (0.09*b.d) (square (gram a c q)⁻¹ x - Bazaar.square y) := by
  rw [← plane_sq, square, square]
  have px := pay cheap d (by karith [gaps b])
  let M := (gram a c q)⁻¹
  have l : Price 0 M := h.price_inv m
  apply Price.sub_trans (b := y ⬝ᵥ (M *ᵥ x))
  · rw [← sub_dotProduct]
    exact (pay_dot d (l.mulVec px)).mono (by karith [gaps b])
  apply Price.sub_trans (b := y ⬝ᵥ (M *ᵥ y))
  · rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    exact (pay_dot cheap (l.mulVec d)).mono (by karith [gaps b])
  · rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    exact (pay_dot cheap ((h.flat_inv m).mulVec cheap)).mono (by karith [gaps b])

end LampRig

/-! ### Bell notes -/

omit [Request] [Design] [Forecast] in
private theorem head (a : K) (v w : KV 4) (x y x' y' : K) :
    (a • (v + ![0, 0, x, y]) + w) 0 = (a • (v + ![0, 0, x', y']) + w) 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero]

theorem bell_long (a : Atlas b) (c : a.Cell) (y : Slate b.page K) (q : KV 4) :
    a.bell c y q 0 = a.bell c y 0 0 := by
  rewrite [Atlas.bell, Atlas.bell, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [Atlas.graver]
  exact head ..

omit [Request] [Design] [Forecast] in
private theorem graverAux {ι : Type} [Fintype ι] (t w : K) (v : KV 4)
    (l p s d : ι → K) :
    IsLinearMap K (fun x =>
      (t*(x ⬝ᵥ l)) • v + w • ![x ⬝ᵥ p, 0, x ⬝ᵥ s, x ⬝ᵥ d]) := by
  let D (q : ι → K) : (ι → K) →ₗ[K] K := ⟨⟨(· ⬝ᵥ q), fun _ _ => add_dotProduct ..⟩,
    fun _ _ => smul_dotProduct ..⟩
  let U : (ι → K) →ₗ[K] KV 4 := LinearMap.pi ![D p, 0, D s, D d]
  have eq (x : ι → K) : ![x ⬝ᵥ p, 0, x ⬝ᵥ s, x ⬝ᵥ d] = U x := by
    funext i; fin_cases i <;> rfl
  simp only [eq]
  exact ((t • D l).smulRight v + w • U).isLinear

theorem linear_graver (a : Atlas b) (c : a.Cell) (r : Ray b.page) (q : KV 4) :
    IsLinearMap K (fun x => a.graver c r x q) := graverAux ..

theorem linear_bell (a : Atlas b) (c : a.Cell) (q : KV 4) :
    IsLinearMap K (fun y => a.bell c y q) := by
  unfold Atlas.bell
  constructor
  · intro x y
    rewrite [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (linear_graver a c r q).map_add _ _
  · intro t x
    rewrite [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => (linear_graver a c r q).map_smul _ _

theorem graver_zero (a : Atlas b) (c : a.Cell) (r : Ray b.page) (q : KV 4) :
    a.graver c r 0 q = 0 := by
  exact (linear_graver a c r q).map_zero

theorem bell_put {r : Ray b.page} {x : Chit b.page K} (v : r.Visible x) :
    a.bell c (r.put x) q = a.graver c r x q := by
  rw [Atlas.bell, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [Ray.put_apply, ite_eq_left rfl, v.eq]
  · intro s _ n
    rw [Ray.put_apply, ite_eq_right n, graver_zero]

theorem blade_put (a : Atlas b) (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) :
    a.blade c (r.put x) = a.blade c (r.put x) 0 • (a.line c r).momentum := by
  rw [Atlas.blade, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [Pi.smul_apply, show (a.line c r).momentum 0 = 1 from rfl, smul_eq_mul, mul_one]
  · intro s _ n
    rw [Ray.put_apply, ite_eq_right n, Atlas.weight, zero_dotProduct, mul_zero, zero_smul]

variable {y : Slate b.page K}

/-- In base units, longitude precision is much stronger than the
general patch comparison. -/
theorem long (clear : a.ClearTone c y) (m : q ∈ Glass.patch) :
    Price (0.9*Fq b) (sound a c y q 0 - a.blade c y 0) := by
  rw [Fq, ← mul_assoc, sound, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact clear.longitude m

theorem sound_price (clear : a.ClearTone c y) (m : q ∈ Glass.patch) :
    Price (-b.i 21) (sound a c y q) :=
  pay clear.blade (clear.bell m) (by karith [gaps b])

omit [Request] [Design] [Forecast] in
theorem patch_zero : (0 : KV 4) ∈ Glass.patch := ⟨Price.zero, Price.zero⟩

def bank (m : Menu) (p : ℝ) : Fund m := fun _ => {
  carrier := {x | Price p x}
  zero_mem' := (Price.zero : Price p (0 : K))
  add_mem' := fun {x z} (hx : Price p x) (hz : Price p z) => hx.add hz
  neg_mem' := fun {x} (hx : Price p x) => hx.neg
}

section
variable [Wire] {m : Menu} {p : ℝ}

theorem price_rect {y : Slate m K} (hy : Price p y) : Price p (rect y) :=
  Wire.law.funded_rect (F := bank m p) (y := y) hy

theorem price_phrase {e : Code m K} (he : Price p e.1) : Price p e.phrase :=
  Wire.law.funded_phrase (F := bank m p) (e := e) he

theorem price_paper {e : Code m K} (he : Price p e.1) : Price p (paper e) := by
  rw [paper]; split
  · exact Fund.Has.put (F := bank m p) (x := e.phrase) (price_phrase (e := e) he) e.point
  exact he

end

/-! ### Through a flash -/

variable {e : Code b.page K}

namespace Flash
variable (g : Flash a c e) (h : LampRig a)
include g h

theorem tone : a.ClearTone c e.1 := (h.receipt g.works).clear g.owned g.cheap

section
variable [Wire]

omit h in
theorem unit (s : e.Single) : a.works c e.point.node.job :=
  (Wire.law.single_job s) ▸ g.works

theorem leg (s : e.Single) : Price 0 (a.line c e.point).momentum :=
  quad Price.one (h.vZ (g.unit s)).neg (h.line (g.unit s)).x.neg (h.cost (g.unit s))

omit h in
theorem title : Slate.Owned (paper e) e.job := by
  rw [paper]; split
  · rename_i s
    rw [Wire.law.single_job s]
    intro r
    rw [Ray.put_apply]; split
    · subst r; exact fun _ => rfl
    exact fun ne => (ne rfl).elim
  exact g.owned

theorem clear : a.ClearTone c (paper e) :=
  (h.receipt g.works).clear g.title (price_paper g.cheap)

theorem imprint :
    Price (0.5*Fq b) (a.blade c (paper e) - a.blade c e.1) := by
  by_cases s : e.Single
  · have t : rect (paper e) = e.1 := by
      rw [paper, ite_eq_left s]
      exact (Wire.law.single s).2.2.symm
    rw [Fq, ← mul_assoc]
    simpa only [t] using h.remnant g.works g.title (price_paper g.cheap)
  · rw [paper, ite_eq_right s, sub_self]; exact Price.zero

/-- Longitude comparison for either kind. -/
theorem forward (m : q ∈ Glass.patch) :
    High (padq b) (sound a c (paper e) q 0 - a.blade c e.1 0) :=
  ((Physics.long (g.clear h) m).high (by unfold padq; karith [gaps b])).sub_trans
    (((g.imprint h).high (by unfold padq; karith [gaps b])).apply 0)

/-- Same, with clearance. -/
theorem facing (np : ¬e.Pole) (m : q ∈ Glass.patch) :
    Low (padq b) (sound a c (paper e) q 0) :=
  keepLow (g.long np) (g.forward h m)

omit g [Wire] in
theorem sr (s : e.Single) : hz a c e = a.base * sound a c (paper e) 0 0 := by
  rw [hz, ite_eq_left s, sound, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h.tariff.base.ne_zero]

theorem hz_low : Low (-Fq b + padq b) (hz a c e) := by
  by_cases s : e.Single
  · rw [sr h s]
    exact h.tariff.base.low.mul (g.facing h (Wire.law.exclusive s) patch_zero)
  · rw [hz, ite_eq_right s]
    have l : 0 ≤ padq b := by unfold padq; karith [gaps b]
    exact h.tariff.base.low.mono (le_add_of_nonneg_right l)

theorem hz_price : Price (-Fq b + -b.i 21) (hz a c e) := by
  by_cases s : e.Single
  · rw [sr h s]
    exact h.tariff.base.price.mul ((sound_price (g.clear h) patch_zero).apply 0)
  · rw [hz, ite_eq_right s]
    exact h.tariff.base.price.mono (add_le_of_nonpos_right (by karith [gaps b]))

theorem nonzero : hz a c e ≠ 0 := (g.hz_low h).ne_zero

/-! ### Secular -/

variable (s : e.Single)
include s

theorem leading : wave a c e q 0 = 1 := by
  rw [wave, Pi.smul_apply, smul_eq_mul, bell_long]
  have : a.bell c (paper e) 0 0 = hz a c e := by rw [hz, ite_eq_left s]
  rw [this, inv_mul_cancel₀ (g.nonzero h)]

theorem aligned (m : q ∈ Glass.patch) :
    Price (0.09*b.d) (wave a c e q - (a.line c e.point).momentum) := by
  let v := (a.line c e.point).momentum
  let y := paper e
  let p := a.blade c y
  let k := sound a c y q
  let n := sound a c y 0 0
  have model : p = p 0 • v := by
    unfold p y
    rw [paper, ite_eq_left s]; exact blade_put ..
  have diff : Price (0.1*b.d) (p 0 - n) :=
    (Physics.long (g.clear h) patch_zero).sub_symm.mono (by karith [gaps b])
  have approx : Price (0.1*b.d) (k - n • v) := by
    apply Price.sub_trans (b := p)
    · exact (g.clear h).bell m
    · rw [model, ← sub_smul]
      simpa only [add_zero] using diff.smul (g.leg h s)
  have lo : Low (padq b) n := g.facing h (Wire.law.exclusive s) patch_zero
  have factor : wave a c e q = n⁻¹ • k := by
    rw [wave, sr h s, mul_inv_rev, mul_smul]
    rfl
  rw [factor]
  have r := lo.inv.smul approx
  rw [smul_sub, inv_smul_smul₀ lo.ne_zero] at r
  exact r.mono (by unfold padq; karith [gaps b])

theorem secular (m : q ∈ Glass.patch) : Price 0 (wave a c e q) :=
  pay (g.leg h s) (g.aligned h s m) (by karith [gaps b])

theorem secular_square (m : q ∈ Glass.patch) :
    Price (Fq b + 0.09*b.d) (square (gram a c q)⁻¹ (wave a c e q)) := by
  have l : Price (0.1*b.d) (square (gram a c q)⁻¹ (a.bell c (paper e) q) / a.base) := by
    rw [paper, ite_eq_left s, bell_put (Wire.law.single s).1]
    exact (h.receipt (g.unit s)).eik rfl (price_phrase g.cheap) q m
  have r : Price (0.1*b.d + -Fq b) (square (gram a c q)⁻¹ (a.bell c (paper e) q)) := by
    simpa only [div_mul_cancel₀ _ h.tariff.base.ne_zero] using l.mul h.tariff.base.price
  rw [wave, square_smul, sq]
  have i := (g.hz_low h).inv
  exact ((i.mul i).mul r).mono (by unfold padq; karith [gaps b])

end

/-! ### Virtual -/

section
variable (v : ¬e.Single)
include v

omit g h in
theorem vir : wave a c e q = sound a c e.1 q := by
  rw [wave, hz, paper, ite_eq_right v, ite_eq_right v]
  rfl

theorem virtual (m : q ∈ Glass.patch) : Price (-b.i 21) (wave a c e q) := by
  rw [vir v]
  exact sound_price (g.tone h) m

theorem virtual_long_err (m : q ∈ Glass.patch) :
    High (padq b) (wave a c e q 0 - a.blade c e.1 0) := by
  rw [vir v]
  exact (Physics.long (g.tone h) m).high (by unfold padq; karith [gaps b])

theorem virtual_square_err (m : q ∈ Glass.patch) :
    High (padq b) (square (gram a c q)⁻¹ (wave a c e q) - Bazaar.square (a.blade c e.1)) := by
  rw [vir v]
  exact (h.test m (g.tone h).blade ((g.tone h).bell m)).high (by unfold padq; karith [gaps b])

theorem virtual_long (np : ¬e.Pole) (m : q ∈ Glass.patch) :
    Low (padq b) (wave a c e q 0) :=
  keepLow (g.long np) (g.virtual_long_err h v m)

theorem virtual_square (m : q ∈ Glass.patch) :
    Low (padq b) (square (gram a c q)⁻¹ (wave a c e q)) :=
  keepLow (g.squareTest v) (g.virtual_square_err h v m)

end
end Flash

/-! ### Stable reciprocals

For analytic probes we preserve exact prices. -/

structure Tune (a : Atlas b) (c : a.Cell) (e : Code b.page K) (x z : ℝ) : Prop where
  long : ¬e.Pole → ExactPrice x (a.blade c e.1 0)
  squareTest : ¬e.Single → ExactPrice z (Bazaar.square (a.blade c e.1))

theorem Flash.tune (g : Flash a c e) : ∃ x z, Tune a c e x z := by
  have pick (P : Prop) (v : K) (l : P → Low (padq b) v) : ∃ x, P → ExactPrice x v := by
    by_cases p : P
    · obtain ⟨x, h⟩ := exists_exact (l p).ne_zero
      exact ⟨x, fun _ => h⟩
    · exact ⟨0, fun u => (p u).elim⟩
  obtain ⟨x, l⟩ := pick _ _ g.long
  obtain ⟨z, k⟩ := pick _ _ g.squareTest
  exact ⟨x, z, l, k⟩

namespace Tune
variable {x z : ℝ} (t : Tune a c e x z) (h : LampRig a) (g : Flash a c e)
include t h g

theorem secular [Wire] (s : e.Single) : ExactPrice (-Fq b + x) (hz a c e) := by
  rw [Flash.sr h s]
  have np := Wire.law.exclusive s
  exact h.tariff.base.mul (keep (g.long np) (g.forward h patch_zero) (t.long np))

theorem virtual_long (v : ¬e.Single) (np : ¬e.Pole) (m : q ∈ Glass.patch) :
    ExactPrice x (wave a c e q 0) :=
  keep (g.long np) (g.virtual_long_err h v m) (t.long np)

theorem virtual_square (v : ¬e.Single) (m : q ∈ Glass.patch) :
    ExactPrice z (square (gram a c q)⁻¹ (wave a c e q)) :=
  keep (g.squareTest v) (g.virtual_square_err h v m) (t.squareTest v)

end Tune

end

/-!
## Tag shears

Obtain flash geometry and pole tests from the atlas credentials
whenever we have a label entry supported in a ray cluster. At
eligible dates, we can do this uniformly through active tag shifts.
In particular a shear parameter can vary on arcs.
-/

section

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}
open Showtime

/-! ### Strong flash -/

abbrev small (b : Book) := 2*b.i 3

theorem gaps3 (b : Book) : 0 < b.i 3 ∧ small b < b.i 4 := by
  eprice [b.yr.pos]

/-- Same tests as a flash, with slack. -/
structure Focus (a : Atlas b) (c : a.Cell) (e : Code b.page K) : Prop where
  works : a.works c e.job
  owned : Slate.Owned e.1 e.job
  cheap : Price (-small b) e.1
  long : ¬e.Pole → Low (b.i 21) (a.blade c e.1 0)
  squareTest : ¬e.Single → Low (b.i 21) (Bazaar.square (a.blade c e.1))

theorem Focus.flash {c : a.Cell} {e : Code b.page K} (g : Focus a c e) :
    Flash a c e :=
  have l : b.i 21 ≤ padq b := by unfold padq; karith [gaps b]
  ⟨g.works, g.owned, g.cheap.mono (by karith [gaps3 b]),
   fun n => (g.long n).mono l, fun n => (g.squareTest n).mono l⟩

/-- An entry in a cluster. -/
structure Root (s : Show j) (d : SeatPoint) (c : j.a.Cell) (job : Job b.page)
    (e : Code b.page K) (y : Slate b.page K) : Prop extends s.Entry d c job e y where
  sound : s.Sound
  ne : e ≠ 0
  cluster : Atlas.Cluster y job Set.univ

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
    {e : Code b.page K} {y : Slate b.page K}

namespace Root
variable (r : Root s d c job e y)
include r

theorem fst : e.1 = rect y := congrArg Prod.fst r.wire.symm

theorem nz : e.1 ≠ 0 := by
  intro z
  rw [r.fst] at z
  apply r.ne
  rw [← r.wire]
  exact Prod.ext z (show j.a.lane c job • rect y = 0 by rw [z, smul_zero])

theorem own : Slate.Owned y job := fun _ n => (r.witness.hit n).job

theorem backs : Fund.Backs (pot j.a j.g s.program.level job) y := r.witness.budget

theorem price : Price (-b.i 3) y := by
  have l : cost b s.program.level ≤ b.i 3 :=
    ((cost_strict (by eprice [b.yr.pos])).monotone r.sound.program.level.2).trans
      (by eprice [b.yr.pos])
  exact fun ray => (r.witness.budget ray).price.mono (neg_le_neg l)

variable [Wire]

theorem owned : Slate.Owned e.1 job := by
  rw [r.fst]
  exact Wire.law.owned_rect r.own

theorem post : e.job = job := Wire.law.job_eq r.owned r.nz

theorem star (p : e.Pole) : job.kind = .star := by
  have m := (Wire.law.pole p).1
  rw [← r.post, Wire.law.pole_job p]
  generalize e.flag.node = n at *
  cases n using Node.cases with
  | root => exact m
  | kid => cases m

variable (h : LampRig j.a)
include h

omit [Wire] in
theorem sharp : j.a.Sharp c job y e :=
  (h.blades r.slot.works).sharp y e r.cluster r.witness.visible
    (fun ray i => ⟨(r.witness.budget ray).int i, r.price ray i⟩) r.fst r.nz

theorem focus : Focus j.a c e where
  works := by rw [r.post]; exact r.slot.works
  owned := by rw [r.post]; exact r.owned
  cheap := by
    rw [r.fst]; exact (price_rect r.price).mono (by unfold small; karith [(gaps3 b).1])
  long := (r.sharp h).long
  squareTest := (r.sharp h).square

omit [Wire] in
theorem pale : knob j.a.hush s.program.level ≺ₖ K.sqrt j.a.hush := by
  have hh := (khuge_iff h.hush_pos.le).mpr h.hush_long
  intro rev
  apply knob_square hh r.sound.program.level
  simpa only [K.sq_sqrt h.hush_pos.le] using rev.pow 2

/-- Normalized pole bounds including axial gain. -/
theorem pole (p : e.Pole) :
    let u := j.a.blade c e.1
    Low (b.i 21) (u 0 / j.a.scale) ∧
    Price 0 ((j.a.scale / u 0) • u) ∧ Price 0 (j.a.scale / u 0 * u 1 / Bazaar.thin b) := by
  have bank : Fund.Backs (pot j.a j.g s.program.level job) e.1 := by
    rw [r.fst]; exact Wire.law.funded_rect r.backs
  have color : Budget j.a j.g s.program.level job e.color :=
    Wire.law.funded_color bank
  exact (r.sharp h).pole p (trans ((color _).head (r.star p) rfl) (r.pale h))
    (fun _ => trans ((color _).foil (r.star p) rfl) (r.pale h))

end Root

/-! ### Tag shear -/

def Source (i : Dot) := i = .head ∨ i = .knot

abbrev Knobs (m : Menu) := Job m → Tag → K

/-- If a tag shift has an effect on this job, ask that the witness is
supported through the date, and apply knot shifts only to cut jobs at
the initial date. -/
structure Play (job : Job b.page) (y : Slate b.page K)
    (τ : Date b.page) (i : Dot) (v : Knobs b.page) : Prop where
  src : Source i
  price (u) : Price (-b.i 3) (v job u)
  cluster : v job ≠ 0 → Atlas.Cluster y job (Set.Iic τ)
  kind : v job ≠ 0 → i = .head ∨ (i = .knot ∧ job.kind = .cut ∧ τ = 0)

variable {τ : Date b.page} {i : Dot} {v : Knobs b.page}

namespace Play
variable (l : Play job y τ i v)
include l

theorem law [Wire] : Wiring.Shift τ i := Wire.law.shift τ l.src

theorem ray (g : Ray b.page) {x} (hx : Price (-b.i 3) x) :
    Price (-small b) (g.shift τ i (v job) x) := by
  intro k
  apply Price.add (hx.mono (by unfold small; karith [(gaps3 b).1]) k)
  rw [Ray.cap_at]; split
  · change Price _ ((tagAt τ k).elim (0 : K) _)
    cases tagAt τ k with
    | none => exact Price.zero
    | some t =>
      exact ((l.price t).mul (hx.apply (τ, i))).mono (by unfold small; karith)
  · exact Price.zero

end Play

namespace Root
variable [Wire] (r : Root s d c job e y) (h : LampRig j.a)
    (l : Play job y τ i v)
include r l

theorem shear :
    Code.shift τ i v e = Place.wire (j.a.lane c job) (Slate.shift τ i v y) := by
  rw [← r.wire, l.law.through]

theorem off (z : v job = 0) : Code.shift τ i v e = e := by
  have ey : Slate.shift τ i v y = y := by
    funext g
    rw [Slate.shift_apply]
    by_cases eq : y g = 0
    · rw [eq, map_zero]
    · rw [r.own g eq, z, l.law.ray_zero]
  rw [r.shear l, ey, r.wire]

theorem through_cheap : Price (-small b) (Code.shift τ i v e).1 := by
  rw [r.shear l]
  apply price_rect
  intro g
  rw [Slate.shift_apply]
  by_cases eq : y g = 0
  · rw [eq, map_zero]
    exact Price.zero
  rw [r.own g eq]
  exact l.ray g (r.price.apply g)

theorem through_owned : Slate.Owned (Code.shift τ i v e).1 job := by
  rw [r.shear l]
  apply Wire.law.owned_rect
  intro g
  rw [Slate.shift_apply]
  exact fun n => r.own g (fun z => n (by rw [z, map_zero]))

end Root

/-- Price on change, relative to the value before the change. -/
def Steady (b : Book) (x y : K) := ∃ z, Price (b.i 11) z ∧ y-x = z*x

namespace Steady
variable {x y : K} {p : ℝ}

theorem refl : Steady b x x := ⟨0, Price.zero, by rw [sub_self, zero_mul]⟩

theorem of_price (nx : x ≠ 0) (h : Price (b.i 11) (y/x - 1)) : Steady b x y :=
  ⟨_, h, by rw [sub_mul, one_mul, div_mul_cancel₀ _ nx]⟩

theorem price (h : Steady b x y) (px : Price p x) : Price (b.i 11+p) (y-x) := by
  obtain ⟨_, pz, eq⟩ := h
  rw [eq]
  exact pz.mul px

theorem same (h : Steady b x y) (px : ExactPrice p x) : ExactPrice p y :=
  have l : 0 < b.i 11 := by eprice [b.yr.pos]
  keep px.low ((h.price px.price).high (lt_add_of_pos_left _ l)) px

theorem low (h : Steady b x y) (px : Low p x) : Low p y := by
  obtain ⟨_, e⟩ := exists_exact px.ne_zero
  exact (h.same e).low.mono (e.low_iff.mp px)

end Steady

namespace Root
variable [Wire] (r : Root s d c job e y) (h : LampRig j.a)
    (l : Play job y τ i v)
include r h l

theorem long (np : ¬e.Pole) :
    Steady b (j.a.blade c e.1 0) (j.a.blade c (Code.shift τ i v e).1 0) := by
  by_cases z : v job = 0
  · rw [r.off l z]; exact .refl
  exact .of_price ((r.focus h).long np).ne_zero
    (((r.sharp h).shift _ _ _ (l.cluster z) (l.kind z) l.price).2.1 np)

theorem square (ns : ¬e.Single) :
    Steady b (Bazaar.square (j.a.blade c e.1))
      (Bazaar.square (j.a.blade c (Code.shift τ i v e).1)) := by
  by_cases z : v job = 0
  · rw [r.off l z]; exact .refl
  exact .of_price ((r.focus h).squareTest ns).ne_zero
    (((r.sharp h).shift _ _ _ (l.cluster z) (l.kind z) l.price).1 ns)

theorem shift : Focus j.a c (Code.shift τ i v e) where
  works := by rw [l.law.job]; exact (r.focus h).works
  owned := by rw [l.law.job, r.post]; exact r.through_owned l
  cheap := r.through_cheap l
  long := by
    rw [l.law.pole]
    exact fun np => (r.long h l np).low ((r.focus h).long np)
  squareTest := by
    rw [l.law.single]
    exact fun ns => (r.square h l ns).low ((r.focus h).squareTest ns)

theorem tune {x z : ℝ} (t : Tune j.a c e x z) : Tune j.a c (Code.shift τ i v e) x z where
  long := by rw [l.law.pole]; exact fun np => (r.long h l np).same (t.long np)
  squareTest := by rw [l.law.single]; exact fun ns => (r.square h l ns).same (t.squareTest ns)

end Root

/-! ### Affine regularity -/

section
variable {m : Menu}

/-- The variation is linear in the tag increment. -/
def flutter (τ : Date m) (i : Dot) (y : Slate m K) : Knobs m →ₗ[K] Slate m K where
  toFun v g := g.cap (Chit.bump τ i (v g.node.job) (y g))
  map_add' u v := by
    funext g
    rw [Pi.add_apply, Pi.add_apply, ← map_add]
    congr 1
    funext k
    change ((tagAt τ k).elim (0 : K) _) = ((tagAt τ k).elim (0 : K) _) + ((tagAt τ k).elim (0 : K) _)
    cases tagAt τ k with
    | none => exact (add_zero _).symm
    | some t => exact add_mul ..
  map_smul' x v := by
    funext g
    rw [Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, ← Ray.cap_smul]
    congr 1
    funext k
    change ((tagAt τ k).elim (0 : K) _) = x * ((tagAt τ k).elim (0 : K) _)
    cases tagAt τ k with
    | none => exact (mul_zero _).symm
    | some t => exact mul_assoc ..

theorem shear_fst (τ : Date m) (i : Dot) (v : Knobs m) (e : Code m K) :
    (Code.shift τ i v e).1 = e.1 + rect (flutter τ i e.1 v) := by
  change e.1 + rect ((e.1 + flutter τ i e.1 v)-e.1) = _
  rw [add_sub_cancel_left]

theorem arc_paper [Wire] [ArcTheory] (τ : Date m) {i : Dot} (si : Source i)
    (e : Code m K) {v : K → Knobs m} (hv : Arc v) :
    Arc (fun t => paper (Code.shift τ i (v t) e)) := by
  have s := Wire.law.shift τ si
  by_cases h : e.Single
  · let y := e.point.put e.phrase
    refine ((Arc.const y).add (hv.linear (flutter τ i y))).congr fun t _ => ?_
    rw [paper, ite_eq_left ((s.single _ _).mpr h), s.phrase, s.point, ← s.put]; rfl
  · refine ((Arc.const e.1).add ((hv.linear (flutter τ i e.1)).linear rect)).congr fun t _ => ?_
    rw [paper, ite_eq_right (mt (s.single _ _).mp h), shear_fst]

end

/-- Through a one-parameter shift, affine dependence of the rough pitch. -/
theorem bell_shear (a : Atlas b) (c : a.Cell) (e : Code b.page K) (q : KV 4)
    (τ : Date b.page) (i : Dot) (v : Knobs b.page) (t : K) :
    a.bell c (Code.shift τ i (t • v) e).1 q =
      a.bell c e.1 q + t • (a.bell c (Code.shift τ i v e).1 q - a.bell c e.1 q) := by
  let L := (linear_bell a c q).mk' _
  change L (Code.shift τ i (t • v) e).1 = L _ + t • (L (Code.shift τ i v e).1 - L _)
  rw [shear_fst, shear_fst, map_smul, map_smul, map_add, map_smul, map_add, add_sub_cancel_left]

end

/-!
## Clipping

To extend carrier operations liftably past the recognized labels,
we use a scalar mask, still one through the tag probes handled by
the focus criterion. Unlike admission (which can depend on local
staging), the flash criterion is entirely independent of the
evaluation point within the patch, and the same is true of the mask.
-/

section

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}
open scoped Classical

/-! ### Cutoff calculus -/

section
omit [Request] [Design] [Forecast]
variable {A R : Type} [Reps A R]

/-- Separation by a lifted cushion. The lift is only requested on
the given domain; cutoff properties are global. -/
def Cushion (U : Set A) (p q : A → Prop) : Prop :=
  ∃ f : A → K, LiftsOn f U ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
    (∀ x, p x → f x = 1) ∧ (∀ x, 0 < f x → q x)

namespace Cushion
variable {U : Set A} {p q p' q' : A → Prop}

theorem mono (c : Cushion U p q) (l : ∀ x, p' x → p x) (r : ∀ x, q x → q' x) :
    Cushion U p' q' :=
  let ⟨f, h, b, t, u⟩ := c
  ⟨f, h, b, fun x h => t x (l x h), fun x h => r x (u x h)⟩

theorem and (c : Cushion U p q) (c' : Cushion U p' q') :
    Cushion U (fun x => p x ∧ p' x) (fun x => q x ∧ q' x) := by
  obtain ⟨f, h, b, t, u⟩ := c
  obtain ⟨g, k, d, v, w⟩ := c'

  refine ⟨_, h.min k, fun x =>
    ⟨le_min (b x).1 (d x).1, min_le_of_left_le (b x).2⟩, ?_, ?_⟩
  · rintro x ⟨s, r⟩
    rw [t x s, v x r, min_self]
  · intro x z
    exact ⟨u x (lt_min_iff.mp z).1, w x (lt_min_iff.mp z).2⟩

theorem crisp (l : LiftsOn p U) : Cushion U p p := by
  refine ⟨_, l.if_then_else (.const 1) (.const 0),
    fun x => ?_, fun _ h => ite_eq_left h, fun x h => ?_⟩
  · split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · split at h
    · assumption
    exact (lt_irrefl _ h).elim

theorem guard {r : A → Prop} (c : Cushion U p q) (l : LiftsOn r U) :
    Cushion U (fun x => r x → p x) (fun x => r x → q x) := by
  obtain ⟨f, h, b, t, u⟩ := c
  refine ⟨_, l.if_then_else h (.const 1), fun x => ?_, fun x i => ?_, fun x i k => ?_⟩
  · split
    · exact b x
    exact ⟨zero_le_one, le_rfl⟩
  · split
    · exact t x (i ‹_›)
    rfl
  · rw [ite_eq_left k] at i
    exact u x i

theorem dual (c : Cushion U p q) :
    Cushion U (fun x => ¬q x) (fun x => ¬p x) := by
  obtain ⟨f, h, b, t, u⟩ := c
  refine ⟨_, (LiftsOn.const 1).sub h,
    fun x => ⟨sub_nonneg.mpr (b x).2, sub_le_self _ (b x).1⟩, ?_, ?_⟩
  · intro x nz
    have le : f x ≤ 0 := le_of_not_gt (mt (u x) nz)
    rw [le.antisymm (b x).1, sub_zero]
  · intro x pos k
    exact (sub_pos.mp pos).ne (t x k)

variable {f : A → K}

theorem ramp (lf : LiftsOn f U) {s t : K} (lt : s < t) :
    Cushion U (fun x => f x ≤ s) (fun x => f x ≤ t) := by
  have gap := sub_pos.mpr lt
  refine ⟨_, LiftsOn.min (.const 1) (.max (.const 0)
    (.div ((LiftsOn.const t).sub lf) (.const (t-s)) (fun _ _ => gap.ne'))),
    fun _ => ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩, ?_, ?_⟩
  · intro x k
    exact min_eq_left (le_max_of_le_right ((one_le_div gap).mpr (by gcongr)))
  · intro x pos
    have r := (lt_max_iff.mp (lt_min_iff.mp pos).2).resolve_left (lt_irrefl _)
    exact (sub_pos.mp ((div_pos_iff_of_pos_right gap).mp r)).le

theorem price (lf : LiftsOn f U) {x y : ℝ} (gap : y < x) :
    Cushion U (fun a => Price x (f a)) (fun a => Price y (f a)) := by
  obtain ⟨z, l, r⟩ := exists_between gap
  exact (ramp lf.abs (mon_strictAnti l)).mono (fun _ p => (price_mon_all_iff.mp p _ r).le)
    (fun _ le => Price.of_mon le)

theorem low (lf : LiftsOn f U) {x y : ℝ} (gap : x < y) :
    Cushion U (fun a => Low x (f a)) (fun a => Low y (f a)) := by
  obtain ⟨z, l, r⟩ := exists_between gap
  exact (price lf r).dual.mono (fun _ lo pk => not_low_iff.mpr (pk.high l) lo)
    (fun _ => Low.of_not)

end Cushion
end

/-! ### Code decisions -/

section
omit [Request] [Design] [Forecast] [Zoom]
variable {A R : Type} [Reps A R] {U : Set A}

theorem route {B S : Type} [Reps B S]
    {ι ι' : Type} [Countable ι] [Nonempty ι] [Reps ι ι'] [DiscreteZ ι]
    {r : A → ι} {p : ι → A → B}
    (l : LiftsOn r U) (h : ∀ i, LiftsOn (p i) U) : LiftsOn (fun a => p (r a) a) U := by
  refine LiftsOn.glue (fun i a => r a = i) (fun i => (l.eq (.const i)).detect)
    (fun _ _ => ⟨_, rfl⟩) (fun i => ?_)
  exact ((h i).mono (fun _ ha => ha.1)).congr (fun _ ha => by rw [ha.2])

theorem all_lift {ι : Type} [Finite ι] {p : ι → A → Prop}
    (h : ∀ i, LiftsOn (p i) U) : LiftsOn (fun a => ∀ i, p i a) U :=
  liftsOn_iff_detect_both.mpr ⟨.forall_finite (fun i => (h i).detect),
    (DetectOn.exists_countable (fun i => (h i).not.detect)).congr
      (fun _ _ => not_forall.symm)⟩

end

omit [Request] [Design] [Forecast] in
theorem zero_test {A R : Type} [Reps A R] {U : Set A} {v : A → K} (l : LiftsOn v U) (h : ∀ a ∈ U, IntK (v a)) :
    LiftsOn (fun a => v a = 0) U := by
  refine liftsOn_iff_detect_both.mpr ⟨(DetectOn.lt l.abs (.const 1)).congr (fun a m => ?_),
    DetectOn.neK l (.const _)⟩
  constructor
  · intro small
    obtain neg | z | pos := lt_trichotomy (v a) 0
    · exact False.elim (by karith [(abs_lt.mp small).1, (h a m).add_one_le .zero neg])
    · exact z
    · exact False.elim (by karith [(abs_lt.mp small).2, IntK.zero.add_one_le (h a m) pos])
  · intro z
    rw [z, abs_zero]; exact zero_lt_one

section
variable [Wire] {m : Menu}

theorem own_lift :
    LiftsOn (fun e => Slate.Owned e.1 e.job) {e : Code m K | CartInt e} := by
  refine all_lift (fun r => LiftsOn.imp ?_ ((LiftsOn.const _).eq Wire.law.lifts_job))
  apply LiftsOn.not
  refine (all_lift (p := fun i e => e.1 r i = 0) ?_).congr (fun _ _ => propext funext_iff.symm)
  intro i
  have y : LiftsOn Prod.fst {e : Code m K | CartInt e} := .fst .id
  exact zero_test ((y.apply r).apply i)
    (fun _ he => (Wire.law.int_slate _).mp (cartInt_prod.mp he).1 r i)

theorem paper_lift :
    LiftsOn paper {e : Code m K | CartInt e} := by
  refine Wire.law.lifts_single.if_then_else ?_ (.fst .id)
  refine route (p := fun g e => g.put e.phrase) Wire.law.lifts_point (fun g => ?_)
  let L : Chit m K →ₗ[K] Slate m K := ⟨⟨_, map_add g.put⟩, fun k x => g.put_smul k x⟩
  exact Wire.law.lifts_phrase.linear L

end

abbrev Card (a : Atlas b) := a.Cell × Code b.page K
def ledger (a : Atlas b) := {z : Card a | CartInt z.2}

section
variable [Wire]

theorem cutoff (h : LampRig a) : Cushion (ledger a)
    (fun z => Focus a z.1 z.2) (fun z => Flash a z.1 z.2) := by
  have e : LiftsOn Prod.snd (ledger a) := .snd .id
  have map : Set.MapsTo Prod.snd (ledger a) {e | CartInt e} := fun _ m => m
  have w : LiftsOn (fun z => a.works z.1 z.2.job) (ledger a) :=
    route (p := fun j z => a.works z.1 j) (Wire.law.lifts_job.comp e map)
      (fun j => (LiftsOn.id.fst.post h.read.works).apply j)
  have p : LiftsOn (fun z => a.blade z.1 z.2.1) (ledger a) :=
    (LiftsOn.id.fst.pair e.fst).post h.view.blade
  have sq : LiftsOn (fun z => Bazaar.square (a.blade z.1 z.2.1)) (ledger a) :=
    ((((LiftsOn.const (-2)).mul (p.apply 0)).mul (p.apply 3)).add ((p.apply 1).pow 2)).add
      ((p.apply 2).pow 2)
  have l : b.i 21 < padq b := by unfold padq; karith [gaps b]
  have k : -b.i 4 + -b.i 4 < -small b + -small b := by karith [gaps3 b]
  have C₁ := Cushion.crisp (w.and (own_lift.comp e map))
  have C₂ := Cushion.price (e.fst.pairZ e.fst) k
  have C₃ := (Cushion.low (p.apply 0) l).guard (Wire.law.lifts_pole.comp e map).not
  have C₄ := (Cushion.low sq l).guard (Wire.law.lifts_single.comp e map).not
  exact (C₁.and (C₂.and (C₃.and C₄))).mono
    (fun _ f => ⟨⟨f.works, f.owned⟩, f.cheap.pairZ f.cheap, f.long, f.squareTest⟩)
    (fun _ ⟨⟨x, y⟩, z, p, q⟩ => ⟨x, y, price_pairZ_self.mp z, p, q⟩)

end

/-- A lifted preliminary dimmer level. -/
structure Dimmer (a : Atlas b) where
  level : Card a → K
  env : LiftsOn level (ledger a)
  bounds (z) : level z ∈ Set.Icc 0 1
  full {c e} : Focus a c e → level (c, e) = 1
  bare {z} : 0 < level z → Flash a z.1 z.2

theorem exists_dimmer [Wire] (h : LampRig a) : Nonempty (Dimmer a) :=
  let ⟨f, l, b, t, u⟩ := cutoff h
  ⟨⟨f, l, b, (fun {c e} => t (c, e)), u _⟩⟩

namespace Dimmer
variable (d : Dimmer a)

def χ (c : a.Cell) (e : Code b.page K) :=
  max 0 (2*d.level (c, e)-1)

theorem price (c e) : Price 0 (d.χ c e) :=
  have p : Price 0 (1 : K) := Price.one
  p.of_abs_le (by
    rw [χ, abs_of_nonneg (le_max_left ..), abs_one]
    exact max_le zero_le_one (by karith [(d.bounds (c, e)).2]))

theorem flash {c e} (ne : d.χ c e ≠ 0) : Flash a c e :=
  d.bare (z := (c, e)) (lt_of_not_ge (fun l => ne (max_eq_left (by karith [l]))))

theorem one {c e} (g : Focus a c e) : d.χ c e = 1 := by
  rw [χ, d.full g, mul_one, show (2:K) - 1 = 1 from by karith, max_eq_right zero_le_one]

/-- Extension principle for clipped entries. -/
theorem clip {A R B S : Type} [Reps A R] [Reps B S]
    [Zero B] [SMulWithZero K B] [SMul ℝ S] [RepsSMul K ℝ B S]
    {U : Set A} {c : A → a.Cell} {e : A → Code b.page K}
    (lc : LiftsOn c U) (le : LiftsOn e U) (lat : ∀ x ∈ U, CartInt (e x))
    {f : A → B} (lf : LiftsOn f {x | x ∈ U ∧ Flash a (c x) (e x)}) :
    LiftsOn (fun x => d.χ (c x) (e x) • f x) U := by
  have l := d.env.comp (lc.pair le) lat
  have k := ((LiftsOn.const (2:K)).mul l).sub (.const 1)
  refine LiftsOn.glue₂ (DetectOn.lt (.const 0) l) (DetectOn.lt k (.const 0)) ?_ ?_ ?_
  · intro x _
    exact or_iff_not_imp_left.mpr fun h => by karith [le_of_not_gt h]
  · exact (((LiftsOn.const 0).max k).mono (fun _ m => m.1)).smul
      (lf.mono (fun x m => ⟨m.1, d.bare (z := (c x, e x)) m.2⟩))
  · refine (LiftsOn.const 0).congr fun x m => ?_
    rw [χ, max_eq_left m.2.le, zero_smul]

end Dimmer

end

/-!
## Sharpness of hard tones

Frequency detection in the Penrose patch. We estimate the patch
momentum with extra gains axially; at a pole we rely on the
half-color optical charge estimate instead of direct longitude
clearance. These estimates include a version for tilting the frequency,
using the stability under shifts.
-/

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}
open Showtime Weather

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
    {e : Code b.page K} {y : Slate b.page K}
    {τ : Date b.page} {i : Dot} {v : Knobs b.page}
    {X q : KV 4}

abbrev beam (b : Book) := b.d - Weather.tilt b

theorem beam_gap (b : Book) :
    0 < b.i 11 ∧ b.i 11 < b.i 21 ∧
    Weather.tint b < Bazaar.narrow b ∧ Weather.tint b < b.i 21 ∧
    0.2*b.d < beam b ∧ beam b ≤ b.d := by
  have h : 0 < Depth.pitch b.yr.x ∧ Depth.pitch b.yr.x < b.d/2 := by eprice [b.yr.pos]
  have t : 0.2*b.d < b.d - Depth.pitch b.yr.x ∧ b.d - Depth.pitch b.yr.x ≤ b.d := by
    constructor <;> karith [h]
  refine ⟨?_, ?_, ?_, ?_, t⟩ <;> eprice [b.yr.pos]

/-- Expected body and axial prices for heading price x. -/
structure Shape (b : Book) (pole : Prop) (x : ℝ) (k : KV 4) : Prop where
  head : Price x (k 0)
  body : Price (x-beam b) k
  axial : Price (x-beam b + Weather.tint b) (k 1)
  plain : ¬pole → Price (x-0.1*b.d) (k 1)

namespace Shape
variable {p : Prop} {x u : ℝ} {k k' : KV 4}

theorem smul (s : Shape b p x k) {c : K} (pc : Price u c) :
    Shape b p (u+x) (c • k) where
  head := pc.mul s.head
  body := (pc.smul s.body).mono (by karith)
  axial := (pc.mul s.axial).mono (by karith)
  plain np := (pc.mul (s.plain np)).mono (by karith)

theorem easy (hx : x ≤ 2*b.i 21)
    (head : Price x (k 0)) (cheap : Price (-b.i 21) k) :
    Shape b p x k where
  head := head
  body := cheap.mono (by karith [hx, beam_gap b, gaps b])
  axial := (cheap.apply 1).mono (by karith [hx, beam_gap b, gaps b])
  plain _ := (cheap.apply 1).mono (by karith [hx, gaps b])

theorem zero : Shape b p x 0 :=
  ⟨Price.zero, Price.zero, Price.zero, fun _ => Price.zero⟩

/-- Pass from blade to normalized bell precision. -/
theorem move (s : Shape b p x k)
    (hx : x ≤ 2*b.i 21 + beam b) (hx' : ¬p → x ≤ 2*b.i 21)
    (long : Price (0.9*Fq b) (k' 0 - k 0))
    (diff : Price (0.1*b.d) (k'-k)) :
    Shape b p x k' where
  head := pay s.head long (by karith [hx, beam_gap b, gaps b])
  body := pay s.body diff (by karith [hx, gaps b])
  axial := pay s.axial (diff.apply 1) (by karith [hx, beam_gap b, gaps b])
  plain np := pay (s.plain np) (diff.apply 1) (by karith [hx' np, gaps b])

theorem sharp (s : Shape b p x k)
    (door : b.ann.level X ≤ 3*b.dial.Ldiam → ¬p)
    (eqn : x = -u) :
    Weather.Sharp b X k u where
  head := s.head.mono (by rw [eqn])
  body := s.body.mono (by rw [eqn, beam]; karith)
  axial := s.axial.mono (by rw [eqn, beam]; karith)
  door h := (s.plain (door h)).mono (by rw [eqn])

end Shape

structure Heading (a : Atlas b) (c : a.Cell) (e : Code b.page K) (x : ℝ) : Prop where
  precision : ExactPrice x (a.blade c e.1 0)
  lower : -b.i 21 ≤ x
  upper : x ≤ b.i 21 + beam b
  mild : ¬e.Pole → x ≤ b.i 21
  shape : Shape b e.Pole x (a.blade c e.1)

variable [Wire]

namespace Root
variable (r : Root s d c job e y) (h : LampRig j.a)
include r h

theorem heading : ∃ x, Heading j.a c e x := by
  let k := j.a.blade c e.1
  have cheap := ((r.focus h).flash.tone h).blade
  by_cases p : e.Pole
  case neg =>
    have l := (r.focus h).long p
    obtain ⟨x, m⟩ := exists_exact l.ne_zero
    have bnd := m.low_iff.mp l
    exact ⟨x, m, m.price_iff.mp (cheap.apply 0),
      by karith [beam_gap b, gaps b, bnd], fun _ => bnd,
      .easy (by karith [bnd, gaps b]) m.price cheap⟩
  obtain ⟨l, body, axial⟩ := r.pole h p
  obtain ⟨z, m⟩ := exists_exact l.ne_zero
  have zle := m.low_iff.mp l
  have σ : ExactPrice (beam b) j.a.scale := h.tariff.scale
  have ex : ExactPrice (z+beam b) (k 0) := by
    simpa only [div_mul_cancel₀ _ σ.ne_zero] using m.mul σ
  refine ⟨_, ex, ex.price_iff.mp (cheap.apply 0), add_le_add_left zle _, fun n => (n p).elim,
    ex.price, ?_, ?_, fun n => (n p).elim⟩
  · rw [← inv_div] at body
    simpa only [add_sub_cancel_right, add_zero, smul_inv_smul₀ m.ne_zero] using m.price.smul body
  · have n : ExactPrice (Bazaar.narrow b) (Bazaar.thin b) := .mon _
    have ax := axial.mul n.price
    rw [div_mul_cancel₀ _ n.ne_zero, ← inv_div] at ax
    have k := m.price.mul ax
    rw [mul_inv_cancel_left₀ m.ne_zero] at k
    exact k.mono (by karith [beam_gap b])

end Root

abbrev speed (b : Book) (x : ℝ) := Fq b - x

omit [Wire] in
theorem Heading.speed {c : a.Cell} {x : ℝ} (w : Heading a c e x) :
    Physics.speed b x ∈ Set.Icc (0.98*flash b) (1.02*flash b) := by
  show _ ∈ Set.Icc (0.98*Fq b) (1.02*Fq b)
  unfold Physics.speed
  constructor <;> karith [w.upper, w.lower, beam_gap b, gaps b]

namespace Root
variable {x : ℝ} {u : K}
variable (r : Root s d c job e y) (h : LampRig j.a) (w : Heading j.a c e x)
include r h w

theorem carrier (m : q ∈ Glass.patch) (pu : ExactPrice 0 u)
    (door : b.ann.level X ≤ 3*b.dial.Ldiam → ¬e.Pole) :
    let k := u • j.a.bell c e.1 q
    Weather.Sharp b X k (speed b x) ∧ Low (-(speed b x)) (k 0) := by
  have clr := (r.focus h).flash.tone h
  have base : ExactPrice (-Fq b) j.a.base := h.tariff.base
  have g := Physics.long clr m
  have prec := keep w.precision.low (g.high (by karith [w.upper, gaps b, beam_gap b])) w.precision
  have n := w.shape.move (by karith [w.upper, gaps b])
    (fun np => by karith [w.mild np, gaps b]) g (clr.bell m)
  dsimp only
  rw [← smul_inv_smul₀ base.ne_zero (j.a.bell c e.1 q)]
  exact ⟨((n.smul base.price).smul pu.price).sharp door (by unfold speed; karith),
    (pu.mul (base.mul prec)).low.mono (by unfold speed; karith)⟩

variable (l : Play job y τ i v)
    (early : e.Pole → v job ≠ 0 → job.date < τ)
include l early

theorem slopeBlade :
    Shape b e.Pole (b.i 11 + x)
      (j.a.blade c (Code.shift τ i v e).1 - j.a.blade c e.1) := by
  by_cases p : e.Pole
  · by_cases z : v job = 0
    · rw [r.off l z, sub_self]
      exact .zero
    rw [((r.sharp h).shift _ _ _ (l.cluster z) (l.kind z) l.price).2.2 p (early p z), sub_self]
    exact .zero
  exact .easy (by karith [w.mild p, beam_gap b]) ((r.long h l p).price w.precision.price)
    (((r.shift h l).flash.tone h).blade.sub ((r.focus h).flash.tone h).blade)

theorem slope (m : q ∈ Glass.patch) (pu : Price 0 u)
    (door : b.ann.level X ≤ 3*b.dial.Ldiam → ¬e.Pole) :
    Weather.Sharp b X (u • (j.a.bell c (Code.shift τ i v e).1 q - j.a.bell c e.1 q))
      (speed b x - b.i 11) := by
  have f := (r.focus h).flash.tone h
  have g := (r.shift h l).flash.tone h
  have long := (Physics.long g m).sub (Physics.long f m)
  have diff := (g.bell m).sub (f.bell m)
  rw [sub_sub_sub_comm] at long diff
  have t := (r.slopeBlade h w l early).move
    (by karith [w.upper, beam_gap b])
    (fun p => by karith [w.mild p, beam_gap b]) (k' := _ - _) long diff
  rw [Physics.sound, Physics.sound, ← smul_sub] at t
  have base : ExactPrice (-Fq b) j.a.base := h.tariff.base
  have z := t.smul base.price
  rw [smul_inv_smul₀ base.ne_zero] at z
  exact (z.smul pu).sharp door (by unfold speed; karith)

end Root

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics
