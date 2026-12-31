module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Cutting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Cutter and exit catalog

In addition to the blade separation and shear laws proved in `Blades`,
make a catalog for splitting along any of the packet rays at either
exit crossing. This gives all the guarantees in `Place.Maker` that
are derived from preliminary credentials.

Catalog:
* engrave the phase label of a ray;
* catalog letters and depth intersections;
* exit clearance;
* assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Cutting
open scoped KArith

open ZoomCalc

/-!
## Ray phase in the exit catalog

Write out the active Penrose polynomial with a passive clock twist.
To verify the carrier lattice, prescribe the twist via a unit pocket
time translation. The phase then agrees with the packet note on
clock-coordinate lifts, throughout the window; every other fiber
translation now gives the carrier law for free by phase payments.

Reduce plane estimates to receipt estimates for the graver, using
blade tests to lower bound energy on a single visible packet; this
also keeps axial frequency away from zero.
-/

section

open MvPolynomial T.Glide
open F.Fan (Phase old)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Engrave

def π₂ : K := 2 * K.pi

section
omit [Request] [Design] [Forecast]

lemma pi_price : ExactPrice 0 π₂ := by
  have p : ExactPrice 0 K.pi := ExactPrice.real Real.pi_ne_zero
  unfold π₂; ezprice [p]

lemma pne : π₂ ≠ 0 := pi_price.low.ne_zero

lemma unpack (z : K) : π₂ * (π₂⁻¹ * z) = z := mul_inv_cancel_left₀ pne z

lemma ev (x : Fin 2 → K) (s : K) (p : Glass.XS K) :
    eval x (s • p) = s * eval x p := by rw [smul_eq_C_mul, map_mul, eval_C]

/-- Penrose fiber step giving pocket unit time. -/
def dz (g : Glass) (l : Lamp) := -(g.B / g.A) / (g.C * l.τ^10)

def du (g : Glass) (l : Lamp) := (1 / g.A + l.τ^12 * dz g l) / l.τ^15

lemma jump (g : Glass) (l : Lamp) (a : g.A ≠ 0) (c : g.C ≠ 0) (t : l.τ ≠ 0) (s : K) :
    g.stepT l (du g l * s) (dz g l * s) = s ∧ g.stepZ l (du g l * s) (dz g l * s) = 0 := by
  have f : l.τ ^ 15 * (du g l * s) - l.τ ^ 12 * (dz g l * s) = s / g.A := by
    rw [← mul_assoc, du, mul_div_cancel₀ _ (pow_ne_zero _ t)]; karith
  rw [Glass.stepT, Glass.stepZ, f, mul_div_cancel₀ _ a]
  refine ⟨rfl, ?_⟩
  rw [← mul_assoc (_*_), dz, mul_div_cancel₀ _ (mul_ne_zero c (pow_ne_zero _ t))]
  karith

lemma patch_slide {q} (hq : q ∈ Glass.patch) (u z : K) : slide u z q ∈ Glass.patch := by
  change Price 0 (q 2 + 0) ∧ Price 0 (q 3 + 0)
  rw [add_zero, add_zero]; exact hq

lemma back_slide {g : Glass} {ann : Ann K} {w d : ℝ} {l : Lamp}
    (lit : g.Lit ann w d l) {p} (hp : p ∈ Glass.window d g.y) (u z : K) :
    let p' := slide (g.stepT l u z) (g.stepZ l u z) p
    p' ∈ Glass.window d g.y ∧ g.back p' = slide u z (g.back p) := by
  have e := lit.slide_eq (g.back p) u z
  rw [lit.right hp] at e
  dsimp only; rw [← e]
  have h := patch_slide (lit.into_back hp) u z
  exact ⟨lit.into h, lit.left h⟩

lemma base_slide (P : Phase) (q : KV 4) (u z : K) :
    P.base (slide u z q) = P.base q + P.energy * u + P.z * z := by
  have xs : Glass.xs (slide u z q) = Glass.xs q :=
    congrArg₂ (fun x s : K => ![x, s]) (add_zero _) (add_zero _)
  rw [Phase.base, xs, Phase.base, show slide u z q 0 = q 0 + u from rfl,
    show slide u z q 1 = q 1 + z from rfl]
  karith

end

/-! ## Phase polynomial -/

section
variable (a : Atlas b) (o : a.Cell) (r : Ray b.page) (x : Chit b.page K)

def amp := a.freq r.node * a.weight o r x

def shear : KV 4 :=
  ![x ⬝ᵥ (a.line o r).shearA, 0, x ⬝ᵥ (a.line o r).shearX, x ⬝ᵥ (a.line o r).shearS]

def slope (i : Fin 4) :=
  amp a o r x * (a.line o r).momentum i + a.lamp.τ^13 * shear a o r x i

def tick := x ⬝ᵥ (a.line o r).tick

def extra := x ⬝ᵥ (a.line o r).extra

def twist :=
  (slope a o r x 0 * du (a.lensAt o) a.lamp + slope a o r x 1 * dz (a.lensAt o) a.lamp -
   tick a o r x) / a.lamp.M

def anchor := a.lamp.χ (Glass.center (a.y o)) - a.pulse o r.node.job

def const := extra a o r x + twist a o r x * anchor a o r

def phase : Phase where
  energy := π₂⁻¹ * slope a o r x 0
  z := π₂⁻¹ * slope a o r x 1
  k := π₂⁻¹ * twist a o r x
  trans := π₂⁻¹ • (C (const a o r x) +
    (slope a o r x 2 • X 0 + slope a o r x 3 • X 1) +
    amp a o r x • (a.line o r).chirp a.lamp.τ)

/-! ### Additivity -/

lemma shear_add (y) (i) : shear a o r (x+y) i = shear a o r x i + shear a o r y i := by
  have four (u v w u' v' w' : K) (j : Fin 4) :
      ![u+u', 0, v+v', w+w'] j = ![u, 0, v, w] j + ![u', 0, v', w'] j := by
    fin_cases j
    · rfl
    · exact (add_zero (0 : K)).symm
    · rfl
    · rfl
  simp only [shear, add_dotProduct]
  exact four ..

omit [Request] [Design] [Forecast] in
lemma same {p q : Phase} (h : p.energy = q.energy) (g : p.z = q.z) (k : p.k = q.k)
    (t : p.trans = q.trans) : p = q := by
  cases p; cases q; dsimp only at *; subst_vars; rfl

lemma phase_add (y) :
    phase a o r (x+y) = phase a o r x + phase a o r y := by
  have A : amp a o r (x+y) = amp a o r x + amp a o r y := by
    simp only [amp, Atlas.weight, add_dotProduct, mul_add]
  have S (i) : slope a o r (x+y) i = slope a o r x i + slope a o r y i := by
    unfold slope; rw [A, shear_add, add_mul, mul_add, add_add_add_comm]
  have T : twist a o r (x+y) = twist a o r x + twist a o r y := by
    unfold twist tick; rw [S, S, add_dotProduct]; karith
  have H : const a o r (x+y) = const a o r x + const a o r y := by
    unfold const extra; rw [T, add_dotProduct, add_mul, add_add_add_comm]
  apply same
  · unfold phase; dsimp only; rw [S, mul_add]; rfl
  · unfold phase; dsimp only; rw [S, mul_add]; rfl
  · unfold phase; dsimp only; rw [T, mul_add]; rfl
  · change _ = (phase a o r x).trans + (phase a o r y).trans
    unfold phase; dsimp only
    rw [H, S, S, A, map_add, add_smul, add_smul, add_smul, ← smul_add]
    rw [add_add_add_comm (_ • X 0), add_add_add_comm (C _), add_add_add_comm (_ + (_ + _))]

lemma phase_zero : phase a o r 0 = 0 := by
  have h := phase_add a o r 0 0
  rw [zero_add] at h
  exact same (left_eq_add.mp (congrArg Phase.energy h))
    (left_eq_add.mp (congrArg Phase.z h))
    (left_eq_add.mp (congrArg Phase.k h)) (left_eq_add.mp (congrArg Phase.trans h))

lemma phase_neg : phase a o r (-x) = -phase a o r x := by
  have h := (phase_add a o r (-x) x).symm
  rw [neg_add_cancel, phase_zero] at h
  exact same (eq_neg_of_add_eq_zero_left (congrArg Phase.energy h))
    (eq_neg_of_add_eq_zero_left (congrArg Phase.z h))
    (eq_neg_of_add_eq_zero_left (congrArg Phase.k h))
    (eq_neg_of_add_eq_zero_left (congrArg Phase.trans h))

/-! ### Evaluations -/

def voice (u : K) (q : KV 4) :=
  x ⬝ᵥ (a.line o r).notes a.lamp.τ (a.freq r.node) u q

lemma voice_eq (u : K) (q : KV 4) :
    voice a o r x u q = extra a o r x + tick a o r x * u +
      amp a o r x * (a.line o r).pattern a.lamp.τ q +
      a.lamp.τ^13 * (shear a o r x 0 * q 0 + shear a o r x 2 * q 2 + shear a o r x 3 * q 3) := by
  rw [show shear a o r x 0 = x ⬝ᵥ (a.line o r).shearA from rfl,
    show shear a o r x 2 = x ⬝ᵥ (a.line o r).shearX from rfl,
    show shear a o r x 3 = x ⬝ᵥ (a.line o r).shearS from rfl]
  unfold voice extra tick amp Atlas.weight dotProduct
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Line.notes]
  karith

lemma eval_phase (q : KV 4) (u : K) :
    π₂ * (phase a o r x).base q =
      voice a o r x u q - tick a o r x * u + twist a o r x * anchor a o r := by
  rw [voice_eq, Line.pattern, dotProduct, Fin.sum_univ_four]
  simp only [Phase.base, phase, map_add, ev, eval_X, eval_C]
  rw [show Glass.xs q 0 = q 2 from rfl, show Glass.xs q 1 = q 3 from rfl]
  rw [mul_assoc, mul_assoc π₂⁻¹ (slope a o r x 1), ← mul_add, ← mul_add, unpack]
  unfold slope const
  rw [show shear a o r x 1 = 0 from rfl]
  karith

def dp (q : KV 4) : KV 4 :=
  let p := (a.line o r).chirp a.lamp.τ
  ![0, 0, eval (Glass.xs q) (pderiv 0 p), eval (Glass.xs q) (pderiv 1 p)]

lemma grave (q : KV 4) (i) :
    a.graver o r x q i = slope a o r x i + amp a o r x * dp a o r q i := by
  change amp a o r x * ((a.line o r).momentum i + dp a o r q i) +
    a.lamp.τ^13 * shear a o r x i = _
  unfold slope; karith

lemma covector (q : KV 4) :
    (phase a o r x).cov q = π₂⁻¹ • a.graver o r x q := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, grave]
  fin_cases i
  · change (phase a o r x).energy = π₂⁻¹ * (slope a o r x 0 + _ * 0)
    rw [mul_zero, add_zero]; rfl
  · change (phase a o r x).z = π₂⁻¹ * (slope a o r x 1 + _ * 0)
    rw [mul_zero, add_zero]; rfl
  · change eval _ (pderiv 0 (phase a o r x).trans) = _
    simp only [phase, Derivation.map_smul, map_add, pderiv_C, pderiv_X_self, ev,
      pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide), map_zero, map_one,
      zero_add, mul_one, mul_zero, add_zero]
    rfl
  · change eval _ (pderiv 1 (phase a o r x).trans) = _
    simp only [phase, Derivation.map_smul, map_add, pderiv_C, pderiv_X_self, ev,
      pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide), map_zero, map_one,
      zero_add, mul_one, mul_zero]
    rfl

lemma energy_eq : π₂ * (phase a o r x).energy = slope a o r x 0 := unpack _
lemma z_eq : π₂ * (phase a o r x).z = slope a o r x 1 := unpack _
lemma k_eq : π₂ * (phase a o r x).k = twist a o r x := unpack _

end

variable [FrameTheory] {roll : G.Head.Roll b.page K} {pose : Sprite b roll} {assay : Assay}
variable {tests : List Touch.Test} {a : Atlas b} {o : a.Cell} {r : Ray b.page} {x : Chit b.page K}
variable (rec : a.Record pose assay tests)

section
include rec

lemma translate {p} (hp : p ∈ a.window o) (u z : K) :
    let g := a.lensAt o
    let p' := slide (g.stepT a.lamp u z) (g.stepZ a.lamp u z) p
    p' ∈ a.window o ∧ g.back p' = slide u z (g.back p) := by
  have h := back_slide (rec.lit o) (p := p) (by rw [rec.y_eq]; exact hp) u z
  rwa [rec.y_eq] at h

lemma unroll_eq {p} (hp : p ∈ a.window o) (ξ) (j : Job b.page) :
    a.unroll o j ξ p =
      slide (du (a.lensAt o) a.lamp * -a.time o j ξ p)
        (dz (a.lensAt o) a.lamp * -a.time o j ξ p)
        ((a.lensAt o).back p) := by
  obtain ⟨t, z⟩ := jump _ _ (rec.tariff.A o).low.ne_zero (rec.tariff.C o).low.ne_zero
    rec.clear.pos.ne' (-a.time o j ξ p)
  rw [Atlas.unroll, ← show _ = slide _ _ p from congrArg₂ (fun t z => slide t z p) t z]
  exact (translate rec hp _ _).2

lemma value (r : Ray b.page) (x : Chit b.page K) (ξ) {p} (hp : p ∈ a.window o) :
    (2*K.pi) * (phase a o r x).value a.lamp (a.lensAt o) ξ p = a.note o r x ξ p := by
  let t := a.time o r.node.job ξ p
  have eq : ξ - a.lamp.χ p = -(t*a.lamp.M) - anchor a o r := by
    unfold t Atlas.time anchor Atlas.reference
    rw [div_mul_cancel₀ _ rec.clear.freq.ne']
    karith
  change π₂ * _ = voice a o r x t (a.unroll o r.node.job ξ p)
  rw [Phase.value, mul_add, ← mul_assoc π₂ (phase a o r x).k, k_eq, eq]
  generalize hq : a.unroll o r.node.job ξ p = q
  have h := eval_phase a o r x q t
  rw [unroll_eq rec hp] at hq
  conv_lhs at h =>
    rw [← hq, base_slide, mul_add, mul_add,
      ← mul_assoc π₂ (phase a o r x).energy, ← mul_assoc π₂ (phase a o r x).z, energy_eq, z_eq]
  have tw : twist a o r x * a.lamp.M =
      slope a o r x 0 * du (a.lensAt o) a.lamp +
      slope a o r x 1 * dz (a.lensAt o) a.lamp - tick a o r x :=
    div_mul_cancel₀ _ rec.clear.freq.ne'
  karith [h, congrArg (· * t) tw]

end

/-! ## Single-ray receipts -/

section
omit [FrameTheory]

abbrev sheet (r : Ray b.page) (x : Chit b.page K) : Slate b.page K := Pi.single r x

lemma here : sheet r x r = x := by rw [sheet, Pi.single_eq_same]

lemma only : (sheet r x).In {r} :=
  fun _ nz => not_ne_iff.mp (fun ne => nz (by rw [sheet, Pi.single_eq_of_ne ne]))

lemma owns : (sheet r x).Owned r.node.job :=
  fun _ nz => congrArg (fun u => u.node.job) (only _ nz)

lemma back (small : Bazaar.Small b x) : (Fund.fixed b.page (-b.i 4)).Backs (sheet r x) := by
  intro s
  by_cases h : s = r
  · rw [h, here]; exact small
  · rw [sheet, Pi.single_eq_of_ne h]; exact Fund.zero _

lemma blade : a.blade o (sheet r x) = impulse a o r x := by rw [blade_only only, here]

lemma bell (q) : a.bell o (sheet r x) q = a.graver o r x q := by
  rw [Atlas.bell, Finset.sum_eq_single_of_mem r (Finset.mem_univ _), here]
  intro s _ h
  rw [sheet, Pi.single_eq_of_ne h]
  unfold Atlas.graver; dsimp only
  rw [weight_zero, mul_zero, zero_smul, zero_add, zero_dotProduct, zero_dotProduct, zero_dotProduct,
    show (![0, 0, 0, 0] : KV 4) = 0 by funext i; fin_cases i <;> rfl, smul_zero]

lemma timer : a.timer o (sheet r x) = tick a o r x := by
  rw [Atlas.timer, Finset.sum_eq_single_of_mem r (Finset.mem_univ _), here]; rfl
  intro s _ h; rw [sheet, Pi.single_eq_of_ne h, zero_dotProduct]

lemma toll : a.toll o (sheet r x) = a.coin o r x := by
  rw [Atlas.toll, Finset.sum_eq_single_of_mem r (Finset.mem_univ _), here]
  intro s _ h; rw [sheet, Pi.single_eq_of_ne h, Atlas.coin, zero_dotProduct]

lemma theme (ξ p) : a.theme o (sheet r x) ξ p = a.note o r x ξ p := by
  rw [Atlas.theme, Finset.sum_eq_single_of_mem r (Finset.mem_univ _), here]
  intro s _ h; rw [sheet, Pi.single_eq_of_ne h, Atlas.note, zero_dotProduct]

end

variable (works : a.works o r.node.job) (small : Bazaar.Small b x)
include rec works small

lemma int_ticket :
    IntK (a.coin o r x / b.mz) ∧ IntK (tick a o r x / b.timeUnit) := by
  have tk := (rec.receipt works).ticket (y := sheet r x) owns
  have hi (s i) : IntK (sheet r x s i) := (back small s i).1
  rw [← toll, ← timer]
  exact ⟨tk.toll hi, tk.time hi⟩

lemma lattice :
    (phase a o r x).Lattice b.ann a.lamp (a.lensAt o) b.yr.time.inherited
      (a.coin o r x) := by
  refine ⟨_, (int_ticket rec works small).2, ?_⟩
  intro u z
  apply mul_left_cancel₀ pne
  let dt := (a.lensAt o).stepT a.lamp u z
  let dz := (a.lensAt o).stepZ a.lamp u z
  have ht :
      b.yr.time.inherited * (tick a o r x / b.timeUnit) *
        (dt * b.ann.pocketUnit * b.ann.red) = dt * tick a o r x := by
    rw [← div_mul_cancel₀ (tick a o r x) rec.tariff.time_pos.ne'] -- rewrites both
    rw [mul_div_cancel_right₀ _ rec.tariff.time_pos.ne']
    unfold Book.timeUnit; karith
  rw [← π₂, ht, mul_add π₂ (_*dt), mul_div_cancel₀ _ pne]
  let p := (a.lensAt o).port 0
  have hp : p ∈ a.window o := by
    unfold Atlas.window; rw [← rec.y_eq]
    exact (rec.lit o).into ⟨.zero, .zero⟩
  obtain ⟨hp', eq⟩ := translate rec hp u z
  have tk := (rec.receipt works).ticket (y := sheet r x) owns
  have pay := tk.slide 0 hp dt dz
  rw [theme, theme, toll, timer, ← value rec _ _ _ hp', ← value rec _ _ _ hp,
    ← π₂, Phase.value, Phase.value, eq, base_slide, Lamp.χ, Lamp.χ,
    rec.clear.slide_eq, Atlas.unit] at pay
  karith [pay]

/-! ## Size and propagation -/

omit works small in
lemma rates : Gaps b := gaps b rec.tariff.f

omit rec works small [FrameTheory] in
lemma old_eq : old b.yr = Rung.freq * b.d := mul_comm _ _

lemma clear : a.ClearTone o (sheet r x) :=
  (rec.receipt works).clear owns (fun s i => (back small s i).2)

lemma coeff_price : Price (-b.i 21) (Cutting.coeff a o r x) := by
  rw [← impulse_long, ← blade]
  exact (clear rec works small).blade 0

lemma amp_price : Price (-1.01 * old b.yr) (amp a o r x) := by
  rw [old_eq, amp, Atlas.freq, mul_assoc]
  exact (rec.tariff.base.price.mul (coeff_price rec works small)).mono
    (by karith [(rates rec).tiny])

lemma dev {q} (hq : q ∈ Glass.patch) (i) :
    Price (0.1*b.d)
      (a.graver o r x q i / a.base - Cutting.coeff a o r x * (a.line o r).momentum i) := by
  rw [div_eq_inv_mul]
  have h := (clear rec works small).bell hq
  rw [bell, blade] at h
  exact h i

lemma graver_price (i) :
    Price (-1.01 * old b.yr) (a.graver o r x 0 i) := by
  have p : Price (-b.i 21) (a.graver o r x 0 i / a.base) := by
    have h := clear rec works small
    rw [div_eq_inv_mul, ← bell,
      ← sub_add_cancel (_*_) (a.blade o (sheet r x) i)]
    exact ((h.bell (q := 0) ⟨.zero, .zero⟩ i).mono (by karith [(rates rec).tiny])).add (h.blade i)
  rw [old_eq, ← div_mul_cancel₀ (a.graver _ _ _ _ i) rec.tariff.base.low.ne_zero]
  exact (p.mul rec.tariff.base.price).mono (by karith [(rates rec).tiny])

omit small in
lemma chirp (v) : Price 0 (((a.line o r).chirp a.lamp.τ).coeff v) := by
  rw [Line.chirp, coeff_sum]
  refine Price.sum (fun k hk => ?_)
  rw [coeff_smul, smul_eq_mul]
  have p := ((rec.line r works).curve (Nat.succ_pos k) (Finset.mem_range.mp hk)).2 v
  apply ((rec.clear.price.price.pow (k+1)).mul p).mono
  push_cast; karith [(rates rec).main, Nat.cast_nonneg (α := ℝ) k * (rates rec).d]

omit small in
lemma dp_price (i) : Price 0 (dp a o r 0 i) := by
  have h (j : Fin 2) :
      Price 0 (eval (Glass.xs 0) (pderiv j ((a.line o r).chirp a.lamp.τ))) := by
    rw [show Glass.xs 0 = 0 by funext k; fin_cases k <;> rfl,
      eval_zero, constantCoeff_eq, coeff_pderiv,
      Finsupp.zero_apply, Nat.cast_zero, zero_add (1 : K), mul_one]
    exact chirp rec works _
  fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact h 0
  · exact h 1

lemma slope_price (i) : Price (-1.01 * old b.yr) (slope a o r x i) := by
  have h := graver_price rec works small i
  rw [grave] at h
  have g := (amp_price rec works small).mul (dp_price rec works i)
  rw [add_zero] at g
  simpa only [add_sub_cancel_right] using h.sub g

lemma twist_price : Price (-10 * old b.yr) (twist a o r x) := by
  have g := rates rec
  have pm : Low 0 a.lamp.M := by
    rw [← mul_div_cancel_right₀ a.lamp.M (pow_ne_zero 12 rec.clear.pos.ne')]
    exact (rec.clear.low.div (rec.clear.price.price.pow 12)
      (pow_ne_zero _ rec.clear.pos.ne')).mono (by push_cast; karith [g.d])
  have pt := (clear rec works small).timer
  rw [timer] at pt
  have s := slope_price rec works small
  simp only [old_eq] at s ⊢
  have τ := rec.clear.price
  have al := (rec.tariff.A o).low
  have z : Price (-4*b.d) (dz (a.lensAt o) a.lamp) :=
    (((rec.tariff.B o).div al).neg.div ((rec.tariff.C o).low.mul (τ.pow 10).low)).mono
      (by push_cast; karith [g.d])
  have u : Price (-10*b.d) (du (a.lensAt o) a.lamp) :=
    ((((Price.one.div al).mono (q := -4*b.d) (by karith [g.d])).add
        (((τ.pow 12).price.mul z).mono (by push_cast; karith [g.d])))
      |>.div (τ.pow 15).low).mono (by push_cast; karith [g.d])
  unfold twist
  nth_rw 1 [← sub_zero (-10 * _)]
  apply Price.div _ pm
  exact (((s 0 |>.mul u).mono (by karith [g.tiny])).add
    ((s 1 |>.mul z).mono (by karith [g.tiny]))).sub (pt.mono (by karith [g.tiny]))

omit rec works small [Request] [Design] [Forecast] [FrameTheory] in
lemma pscale {d : ℝ} {z : K} (h : Price d z) : Price d (π₂⁻¹ * z) :=
  (pi_price.inv.price.mul h).mono (by karith)

lemma trans_price {v} (ne : v ≠ 0) :
    Price (-2 * old b.yr) ((phase a o r x).trans.coeff v) := by
  simp only [phase, coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_C, ite_eq_right (Ne.symm ne), zero_add]
  apply pscale
  have le : -2 * old b.yr ≤ -1.01 * old b.yr + 0 := by
    rw [old_eq]; karith [(rates rec).zero]
  have Xp (i : Fin 2) : Price 0 ((X i : Glass.XS K).coeff v) := by
    rw [coeff_X]; split
    · exact Price.one
    · exact Price.zero
  exact ((((slope_price rec works small 2).mul (Xp 0)).add
      ((slope_price rec works small 3).mul (Xp 1))).add
        ((amp_price rec works small).mul (chirp rec works v))).mono le

omit rec works small [FrameTheory] [Zoom] [Forecast] in
lemma cap : Song.cap height ≤ c 17 := by
  unfold Song.cap height Rung.freq
  eprice []

omit small works in
lemma degree (r : Ray b.page) (x : Chit b.page K) (o : a.Cell) :
    (phase a o r x).trans.totalDegree ≤ c 17 := by
  have ch : ((a.line o r).chirp a.lamp.τ).totalDegree ≤ Song.cap height := by
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le _)
    intro k hk
    have lt := Finset.mem_range.mp hk
    exact (totalDegree_smul_le _ _).trans
      ((rec.cap o r (Nat.succ_pos k) lt).trans (by unfold Song.cap; omega))
  have dg (i : Fin 2) (z : K) : (z • (X i : Glass.XS K)).totalDegree ≤ Song.cap height := by
    apply (totalDegree_smul_le _ _).trans
    rw [totalDegree_X]
    exact Nat.succ_pos _
  apply le_trans _ cap
  apply (totalDegree_smul_le _ _).trans
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_smul_le _ _).trans ch))
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans
    (max_le (dg _ _) (dg _ _))))
  rw [totalDegree_C]; exact Nat.zero_le _

omit small in
lemma mom_price (i : Fin 4) : Price 0 ((a.line o r).momentum i) := by
  have h := (rec.turf works).line (r := r) rfl
  have z := h.z.mono (rates rec).narrow.1.le
  fin_cases i
  · exact Price.one
  · exact z.neg
  · exact h.x.neg
  · change Price 0 (Line.cost _)
    unfold Line.cost
    have e : Low 0 (2 : K) := by ezprice []
    exact (((z.pow 2).add (h.x.pow 2)).div e).mono (by push_cast; karith)

omit rec small works [FrameTheory] in
lemma grave_zero (q : KV 4) :
    a.graver o r x q 0 = slope a o r x 0 := by
  rw [grave, show dp a o r q 0 = 0 from rfl, mul_zero, add_zero]

lemma dev0 :
    Price (0.1*b.d) (slope a o r x 0 / a.base - Cutting.coeff a o r x) := by
  have h := dev rec works small (q := 0) ⟨.zero, .zero⟩ 0
  rwa [grave_zero, show (a.line o r).momentum 0 = 1 from rfl, mul_one] at h

section
variable (lo : Low (b.i 15) (slope a o r x 0 / a.base))
include lo

omit rec works small [FrameTheory] in
lemma strong : slope a o r x 0 ≠ 0 := (div_ne_zero_iff.mp lo.ne_zero).1

omit rec works small [FrameTheory] lo in
lemma norm (q) :
    (phase a o r x).normalized q = (slope a o r x 0)⁻¹ • a.graver o r x q := by
  rw [Phase.normalized, covector, smul_smul, ← mul_inv_rev, energy_eq]

lemma direction {q} (hq : q ∈ Glass.patch) (i) :
    Price (0.001*b.d)
      ((phase a o r x).normalized q i - (a.line o r).momentum i) := by
  have u := (dev0 rec works small).mul (mom_price rec works i)
  rw [add_zero, sub_mul] at u
  have v := ((dev rec works small hq i).sub u).div lo
  rw [sub_sub_sub_cancel_right, sub_div,
    div_div_div_cancel_right₀ rec.tariff.base.low.ne_zero,
    mul_div_cancel_left₀ _ lo.ne_zero] at v
  rw [norm, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact v.mono (by karith [(rates rec).main])

lemma plane :
    (phase a o r x).Plane b.ann a.lamp (a.lensAt o) (0.001*b.d)
      (a.line o r).vZ (a.line o r).vX where
  close _ hq i := direction rec works small lo hq i
  defect q hq := by
    have eik := (rec.receipt works).eik (r := r) rfl (x := x) (fun i => (small i).2) q hq
    have h := eik.div lo
    rw [div_div_div_cancel_right₀ rec.tariff.base.low.ne_zero] at h
    rw [norm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold phase; dsimp only
    rw [mul_assoc, mul_inv_cancel_left₀ (strong lo), ← div_eq_inv_mul _ (slope _ _ _ _ _)]
    exact pscale (h.mono (by karith [(rates rec).main]))

omit works small in
lemma energy_low : Low (-0.99 * old b.yr) (phase a o r x).energy := by
  have h := pi_price.inv.low.mul (lo.mul rec.tariff.base.low)
  rw [div_mul_cancel₀ _ rec.tariff.base.low.ne_zero] at h
  rw [old_eq]
  exact h.mono (by karith [(rates rec).main])

lemma coin_ne : a.coin o r x ≠ 0 := by
  intro h
  obtain ⟨_, _, carrier⟩ := lattice rec works small
  have ax := carrier 1 (a.lamp.τ^3)
  have zero : (a.lensAt o).stepT a.lamp 1 (a.lamp.τ^3) = 0 := by
    unfold Glass.stepT; karith
  rw [h, zero] at ax
  simp only [mul_one, mul_zero, zero_mul, zero_add, zero_div] at ax
  have z : Price 0 ((phase a o r x).energy⁻¹ * (phase a o r x).z) := by
    change Price 0 ((phase a o r x).normalized 0 1)
    rw [← sub_add_cancel ((phase a o r x).normalized 0 1) ((a.line o r).momentum 1)]
    exact ((direction rec works small lo ⟨.zero, .zero⟩ 1).mono
      (by karith [(rates rec).d])).add (mom_price rec works _)
  have zh := (z.mul (rec.clear.price.pow 3).price).high (q := 0)
    (by push_cast; karith [(rates rec).d])
  apply (ExactPrice.one.low.add zh).ne_zero
  rw [mul_assoc, ← inv_mul_cancel₀ (energy_low rec lo).ne_zero, ← mul_add, ax, mul_zero]

end

/-! ## Report -/

structure Report (a : Atlas b) (o : a.Cell) (r : Ray b.page) (x : Chit b.page K) :
    Prop where
  ax : IntK (a.coin o r x / b.mz)
  energy : Price (-1.01 * old b.yr) (phase a o r x).energy
  energy_low : a.coin o r x ≠ 0 → Low (-0.99 * old b.yr) (phase a o r x).energy
  degree : (phase a o r x).trans.totalDegree ≤ c 17
  coeff {v} : v ≠ 0 → Price (-2 * old b.yr) ((phase a o r x).trans.coeff v)
  offset : Price (-10 * old b.yr) (phase a o r x).k
  lattice :
    (phase a o r x).Lattice b.ann a.lamp (a.lensAt o) b.yr.time.inherited (a.coin o r x)
  plane : a.coin o r x ≠ 0 →
    (phase a o r x).Plane b.ann a.lamp (a.lensAt o)
      (0.001 * b.d) (a.line o r).vZ (a.line o r).vX
  coin_ne : x ≠ 0 → a.coin o r x ≠ 0

lemma report [Wire] [Test] (vis : r.Visible x) : Report a o r x := by
  have energy (ne : x ≠ 0) : Low (b.i 15) (slope a o r x 0 / a.base) := by
    have w := (blades rec works).weight r x rfl vis small ne
    have c := (rec.tariff.boost_low r.node.date).mul w
    rw [zero_add, ← Cutting.coeff] at c
    rw [← sub_sub_cancel (Cutting.coeff a o r x) (_/_)]
    exact c.sub ((dev0 rec works small).sub_symm.high (by karith [(rates rec).main]))
  have nz : a.coin o r x ≠ 0 → x ≠ 0 := fun h z => h (by rw [z, Atlas.coin, zero_dotProduct])
  exact {
    ax := (int_ticket rec works small).1
    energy := pscale (slope_price rec works small 0)
    energy_low h := energy_low rec (energy (nz h))
    degree := degree rec r x o
    coeff := trans_price rec works small
    offset := pscale (twist_price rec works small)
    lattice := lattice rec works small
    plane h := plane rec works small (energy (nz h))
    coin_ne ne := coin_ne rec works small (energy ne)
  }

omit works small

/-! ## Joint lifts -/

variable {A R : Type} [Reps A R]

omit rec [FrameTheory] [Request] [Design] [Forecast] [Zoom] in
@[elab_without_expected_type]
lemma read {D B S : Type} [Reps D D] [StandardZ D] [Reps B S]
    {f : A → D → B} {u : A → D} (hf : Lifts f) (hu : Lifts u) :
    Lifts (fun i => f i (u i)) := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun x => g x (v x), ?_⟩
  intro i hi x h
  exact (hg hi h (u i)).congr ((hv hi h).ev_standard.mono (fun e => congrArg (g x) e.symm))

variable {cell : A → a.Cell} {ray : A → Ray b.page} {digit : A → Chit b.page K}
variable (c : Lifts cell) (hr : Lifts ray) (hx : Lifts digit)

omit rec [FrameTheory] [Request] [Design] [Forecast] in
lemma dot {ι : Type} [Fintype ι] {x y : A → ι → K} (hx : Lifts x) (hy : Lifts y) :
    Lifts (fun v => x v ⬝ᵥ y v) :=
  .sum (fun i _ => (hx.apply i).mul (hy.apply i))

include c hr hx

lemma lift_amp : Lifts (fun v => amp a (cell v) (ray v) (digit v)) :=
  .mul (hr.standard (fun u => a.freq u.node))
    (dot hx (read (c.post rec.read.level) hr))

lemma lift_slope (i) : Lifts (fun v => slope a (cell v) (ray v) (digit v) i) := by
  let l v := a.line (cell v) (ray v)
  have hX := read (c.post rec.read.vX) hr
  have hZ := read (c.post rec.read.vZ) hr
  have cost : Lifts (fun v => (l v).cost) :=
    ((hZ.pow 2).add (hX.pow 2)).div (.const _) (fun _ _ => by karith)
  have sa := read (c.post rec.read.shearA) hr
  have sx := read (c.post rec.read.shearX) hr
  have ss : Lifts (fun v => (l v).shearS) :=
    .pi (fun j => (cost.neg.mul (sa.apply j)).sub (hX.mul (sx.apply j)))
  refine .add (.mul (lift_amp rec c hr hx) ?_) (.mul (.const _) ?_)
  · fin_cases i
    · exact LiftsOn.const 1
    · exact hZ.neg
    · exact hX.neg
    · exact cost
  · fin_cases i
    · exact dot hx sa
    · exact LiftsOn.const 0
    · exact dot hx sx
    · exact dot hx ss

lemma lift_twist : Lifts (fun v => twist a (cell v) (ray v) (digit v)) := by
  have ha := c.post rec.view.A
  have na (v) := (rec.tariff.A (cell v)).low.ne_zero
  have hz : Lifts (fun v => dz (a.lensAt (cell v)) a.lamp) :=
    ((c.post rec.view.B).div ha (fun v _ => na v)).neg.div
      ((c.post rec.view.C).mul (.const _))
      (fun _ _ => mul_ne_zero (rec.tariff.C _).low.ne_zero (pow_ne_zero _ rec.clear.pos.ne'))
  have hu : Lifts (fun v => du (a.lensAt (cell v)) a.lamp) :=
    (((LiftsOn.const 1).div ha (fun v _ => na v)).add (.mul (.const _) hz)).div
      (.const _) (fun _ _ => pow_ne_zero _ rec.clear.pos.ne')
  have s := lift_slope rec c hr hx
  exact ((((s 0).mul hu).add ((s 1).mul hz)).sub
    (dot hx (read (c.post rec.read.tick) hr))).div (.const _) (fun _ _ => rec.clear.freq.ne')

lemma lift_const : Lifts (fun v => const a (cell v) (ray v) (digit v)) := by
  have ce : Lifts (fun v => Glass.center (a.y (cell v))) := by
    refine .pi (fun i => ?_)
    fin_cases i
    · exact LiftsOn.const 0
    · exact LiftsOn.const 0
    · exact LiftsOn.const 0
    · exact c.post rec.read.y
  have chi := (LiftsOn.const a.lamp.M).mul (ce.post rec.clear.lifts)
  have pulse := read (c.post rec.read.pulse) (hr.standard (fun r => r.node.job))
  exact (dot hx (read (c.post rec.read.extra) hr)).add
    ((lift_twist rec c hr hx).mul (chi.sub pulse))

lemma published :
    Phase.Public (fun v => phase a (cell v) (ray v) (digit v)) where
  energy := .mul (.const _) (lift_slope rec c hr hx 0)
  z := .mul (.const _) (lift_slope rec c hr hx 1)
  k := .mul (.const _) (lift_twist rec c hr hx)
  trans m := by
    have s := lift_slope rec c hr hx
    simp only [phase, coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Line.chirp, coeff_sum, coeff_C]
    refine .mul (.const _) (.add (.add ?_ (.add ((s 2).mul (.const _)) ((s 3).mul (.const _))))
      ((lift_amp rec c hr hx).mul (.sum (fun k _ => ?_))))
    · by_cases h : 0 = m
      · simp only [ite_eq_left h]; exact lift_const rec c hr hx
      · simp only [ite_eq_right h]; exact .const _
    · exact .mul (.const _) (read (c.post (rec.read.curve _ _)) hr)

end Engrave

end

variable [Zoom]

/-! ## Exit letters -/

open J
open scoped ZoomCalc.Tablet

namespace Letters
variable [Request] [Design] [Forecast]

/-- Integral digit cube for specifying labels. -/
abbrev Cube (b : Book) :=
  Index b.page → (Zed.floor (mon (-(3 * b.i 3)))).set

def chit {b : Book} (x : Cube b) : Chit b.page K := fun i => (x i).1.val

def Fits {b : Book} (z : Chit b.page K) : Prop :=
  ∀ i, IntK (z i) ∧ |z i| ≤ mon (-(3 * b.i 3))

variable {b : Book}

lemma fits_chit (x : Cube b) : Fits (chit x) := by
  intro i
  refine ⟨(x i).1.int, ?_⟩
  have := Zed.le_floor.mp (Zed.mem_set.mp (x i).2)
  rwa [Zed.val_abs] at this

lemma surj {z : Chit b.page K} (hz : Fits z) : ∃ x : Cube b, chit x = z := by
  refine ⟨fun i => ⟨⟨z i, (hz i).1⟩, ?_⟩, rfl⟩
  rw [Zed.mem_set, Zed.le_floor, Zed.val_abs]
  exact (hz i).2

lemma inj : Function.Injective (chit (b := b)) :=
  fun _ _ h => funext fun i => Subtype.ext (Zed.ext (congrFun h i))

lemma lifts_chit : Lifts (chit (b := b)) := by
  refine .pi fun i => Zed.lifts_val_iff.mpr ?_
  exact (LiftsOn.id.apply i).val

variable {z w : Chit b.page K}

lemma Fits.zero : Fits (b := b) 0 :=
  fun _ => ⟨.zero, by rw [Pi.zero_apply, abs_zero]; exact (mon_pos _).le⟩

lemma Fits.neg (hz : Fits z) : Fits (-z) := by
  intro i
  rw [Pi.neg_apply, abs_neg]
  exact ⟨(hz i).1.neg, (hz i).2⟩

lemma Fits.price (g : Gaps b) (hz : Fits z) : Price (-b.i 4) z :=
  fun i => (Price.of_mon (hz i).2).mono (by karith [g.box])

/-- Receipt length: total digit count multiplied by a small unit. -/
def length (z : Chit b.page K) := mon (2 * b.i 3) * ∑ i, |z i|

lemma lifts_length : Lifts (length (b := b)) := by
  unfold length
  exact .mul (.const _) (.sum fun i _ => (LiftsOn.id.apply i).abs)

lemma len_nonneg (z : Chit b.page K) : 0 ≤ length z :=
  mul_nonneg (mon_pos _).le (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma len_neg (z : Chit b.page K) : length (-z) = length z := by
  simp only [length, Pi.neg_apply, abs_neg]

lemma len_zero : length z = 0 ↔ z = 0 := by
  rw [length, mul_eq_zero_iff_left (mon_pos _).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  constructor
  · exact fun h => funext fun i => abs_eq_zero.mp (h i (Finset.mem_univ _))
  · rintro rfl i _; exact abs_zero

lemma len_add (z w : Chit b.page K) : length (z+w) ≤ length z + length w := by
  rw [length, length, length, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => abs_add_le (z i) (w i)))
    (mon_pos _).le

lemma fits_of_len (g : Gaps b) {n : ℕ} (iz : ∀ i, IntK (z i))
    (hz : length z ≤ n) : Fits z := by
  have h := (Price.natCast n).of_le (len_nonneg z) hz
  have h' := h.div (ExactPrice.mon (2 * b.i 3)).low
  rw [length, mul_div_cancel_left₀ _ (mon_pos _).ne'] at h'
  intro i
  refine ⟨iz i, ?_⟩
  apply le_trans (Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))
  exact (le_abs_self _).trans (h'.high (by karith [g.box])).abs_lt_mon.le

lemma Fits.add (g : Gaps b) {n : ℕ} (hz : Fits z) (hw : Fits w)
    (h : length z + length w ≤ n) :
    Fits (z + w) :=
  fits_of_len g (fun i => (hz i).1.add (hw i).1) ((len_add z w).trans h)

lemma cover (g : Gaps b) (hz : ∀ i, IntK (z i) ∧ Price (-b.i 3) (z i)) :
    Fits z ∧ length z ≤ 1 := by
  have h : High 0 (length z) :=
    ((Price.mon _).mul (Price.sum fun i _ => (hz i).2.abs)).high (by karith [g.box])
  have h' := h.abs_lt_mon
  rw [mon_zero, abs_of_nonneg (len_nonneg z)] at h'
  exact ⟨fits_of_len g (n := 1) (fun i => (hz i).1) (by rw [Nat.cast_one]; exact h'.le), h'.le⟩

lemma lifts_visible : Lifts (fun u : Ray b.page × Cube b => u.1.Visible (chit u.2)) := by
  let p (u : Ray b.page × Cube b) (i) := ¬ u.1.Sees i → (u.2 i).1 = 0
  have lp : Lifts p := .pi fun i =>
    .imp (LiftsOn.id.fst.standard (fun r : Ray b.page => ¬r.Sees i))
      ((LiftsOn.id.snd.apply i).val.eq (.const _))
  refine (lp.eq (.const (fun _ => True))).congr ?_
  intro u _
  show (p u = fun _ => True) = _
  simp only [funext_iff, eq_iff_iff, iff_true, p, chit, Ray.Visible]
  simp only [show ∀ v : Zed, v.val = 0 ↔ v = 0 from fun _ => Zed.val_eq (y := 0)]

/-- Radix for the catalog. -/
def base (b : Book) := Zed.floor (mon (-b.i 4))

def power (i : Index b.page) := (Fintype.equivFin _ i).val

def key (x : Cube b) : Zed := ∑ i, base b ^ power i * (x i).1

lemma lifts_key : Lifts (key (b := b)) :=
  .sum fun i _ => .mul (.const _) (LiftsOn.id.apply i).val

lemma key_eq (x : Cube b) :
    (key x).val = ∑ i, (base b).val ^ power i * chit x i := by
  rw [key, ← show Zed.cast = Zed.val from rfl, map_sum]
  rfl

omit [Request] [Design] [Forecast] in
private lemma floor_large {p : ℝ} (hp : p < 0) :
    1 ≤ (Zed.floor (mon p)).val ∧ ExactPrice p (Zed.floor (mon p)).val := by
  rw [Zed.val_floor]
  refine ⟨IntK.one.le_floor_iff.mpr ?_, ?_⟩
  · rw [← mon_zero]; exact (mon_strictAnti hp).le
  rw [← sub_sub_cancel (mon p) (K.floor _)]
  refine (ExactPrice.mon _).sub ((Price.one.of_le
    (sub_nonneg.mpr (K.floor_le _)) ?_).high hp)
  karith [K.lt_floor_add_one (mon p)]

lemma base_large (g : Gaps b) :
    1 ≤ (base b).val ∧ ExactPrice (-b.i 4) (base b).val :=
  floor_large (by karith [g.box])

lemma key_inj (g : Gaps b) : Function.Injective (key (b := b)) := by
  intro x y h
  apply inj
  by_contra ne
  have hn : Function.Injective (power (b := b)) :=
    Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨lg, big⟩ := base_large g
  have low := radix hn lg (chit x - chit y)
    (fun i => (fits_chit x i).1.sub (fits_chit y i).1) ?_ (sub_ne_zero.mpr ne)
  · apply low.ne_zero
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← key_eq, h, sub_self]
  intro i
  have p : Price (-(3 * b.i 3)) ((chit x - chit y) i) :=
    .sub (Price.of_mon (fits_chit x i).2) (Price.of_mon (fits_chit y i).2)
  have s := high_iff_kstrict.mp (p.high (q := -b.i 4) (by karith [g.box]))
  exact (s.trans_bound (low_iff_kbound.mp big.low)).down

lemma key_price (g : Gaps b) (x : Cube b) :
    Price (-0.00001 * b.d) (key x).val := by
  rw [key_eq]
  apply Price.sum
  intro i _
  have hi : (power i : ℝ) + 1 ≤ Fintype.card (Index b.page) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.equivFin _ i).isLt
  apply (((base_large g).2.price.pow (power i)).mul ((fits_chit x).price g i)).mono
  have : 0 ≤ b.i 4 := by karith [g.box]
  karith [hi * this, g.count, g.d]

lemma count (g : Gaps b) : Price (-b.d) (tabCard (Cube b)) := by
  let top := Zed.floor (mon (-b.d))
  have bound (x : Cube b) : key x ∈ top.set := by
    rw [Zed.mem_set, Zed.le_floor, Zed.val_abs]
    exact ((key_price g x).high (by karith [g.d])).abs_lt_mon.le
  have price : Price (-b.d) (tabCard top.set) := by
    obtain ⟨h, p⟩ := floor_large (neg_neg_of_pos g.d)
    rw [Zed.card_set, max_eq_left (by karith [show 1 ≤ top.val from h])]
    exact (p.price.add p.price).add (Price.one.mono (by karith [g.d]))
  exact price.of_le tabCard_nonneg (tabCard_le_of_inj (lifts_key.subtype_mk bound)
    (fun _ _ h => key_inj g (congrArg Subtype.val h)))

end Letters

/-! ## Intersection estimates at exit

Solve for the two arms at exit depth; if two exit angles are too close,
one of the rays has a small intercept at the intersection of the other.
-/

namespace Exit

variable {α β κ δ D Λ x v b σ : K}

def rad (Λ : K) := 0.01 / Λ^2

lemma rad_pos (h : 1 ≤ Λ) : 0 < rad Λ := by
  unfold rad
  have := zero_lt_one.trans_le h
  positivity

lemma rad_small (h : 1 ≤ Λ) : rad Λ ≤ 0.01 :=
  div_le_self (by karith) (one_le_pow₀ h)

lemma rad_price (p : ExactPrice 0 Λ) : ExactPrice 0 (rad Λ) := by
  have e : ExactPrice 0 (0.01 : K) := by ezprice []
  simpa [rad] using e.div (p.pow 2)

/-- Data for depth x near exit. -/
structure Window (α β κ δ D Λ x : K) : Prop where
  αbox : 0.9 ≤ α ∧ α ≤ 1.1
  βbox : 0.9 ≤ β ∧ β ≤ 1.1
  κbox : 0.4 ≤ κ ∧ κ ≤ 0.6
  width : 0 < δ
  small : δ ≤ D
  large : D ≤ 1.0001 * δ
  stretch : 1 ≤ Λ
  depth : |x| ≤ 0.0001 * δ^2

def discr (α κ D x v b : K) :=
  (α*v)^2 + 4*κ*(α*b-x/D^2)

def branch (α κ D x v b σ : K) :=
  (α*v-σ*K.sqrt (discr α κ D x v b))/(2*κ)

namespace Window
variable (w : Window α β κ δ D Λ x)
include w

lemma pos : 0 < D := w.width.trans_le w.small
lemma κpos : 0 < κ := by karith [w.κbox]

lemma flat_abs : |x / D ^ 2| ≤ 0.0001 := by
  have pd := pow_pos w.pos 2
  rw [abs_div, abs_of_pos pd, div_le_iff₀ pd]
  exact w.depth.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ w.width.le w.small 2) (by karith))

lemma disc_high (s₀ : K)
    (tall : 0.12 * δ ^ 2 ≤ D^2 * (α * (b + v * s₀) - κ * s₀^2)) :
    0.1 ≤ discr α κ D x v b := by
  have p : 0.11 ≤ α * (b + v * s₀) - κ * s₀^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos w.pos 2)
    karith [pow_le_pow_left₀ w.pos.le w.large 2, tall, sq_nonneg δ]
  unfold discr
  karith [sq_nonneg (α*v - 2*κ*s₀), p * w.κpos,
    (abs_le.mp w.flat_abs).2 * w.κpos, w.κbox]

variable {s : K}

lemma formula (hs : s = branch α κ D x v b σ) :
    α*v - 2*κ*s = σ*K.sqrt (discr α κ D x v b) := by
  rw [hs, branch, mul_div_cancel₀ _ (mul_ne_zero (by karith) w.κpos.ne')]
  karith

lemma solves (hs : s = branch α κ D x v b σ)
    (high : 0.1 ≤ discr α κ D x v b) (sign : |σ| = 1) :
    α * (b + v * s) - κ * s^2 = x/D^2 := by
  have h : (α*v-2*κ*s)^2 = discr α κ D x v b := by
    rw [w.formula hs, mul_pow, ← sq_abs σ, sign, one_pow, one_mul,
      K.sq_sqrt ((show 0 ≤ (0.1 : K) by karith).trans high)]
  unfold discr at h
  apply mul_left_cancel₀ w.κpos.ne'
  karith [h]

lemma price (hs : s = branch α κ D x v b σ) (sign : |σ| = 1)
    (pv : Price 0 v) (pb : Price 0 b) : Price 0 s := by
  have pa : Price 0 α := by ezprice +sign [w.αbox]
  have pκ : ExactPrice 0 κ := by ezprice +sign [w.κbox]
  have ps : Price 0 σ := price_abs_iff.mp (sign.symm ▸ Price.one)
  have px : Price 0 (x / D ^ 2) :=
    Price.one.of_abs_le (by rw [abs_one]; exact w.flat_abs.trans (by karith))
  have pd : Price 0 (discr α κ D x v b) := by
    unfold discr; ezprice [pa, pκ, pv, pb, px]
  rw [hs, branch]
  ezprice [ps, pd, pa, pv, pκ]

lemma near {t : K} (angle : |D*β*s - D*β*t| ≤ rad Λ * D) :
    |s - t| ≤ 0.02 / Λ^2 := by
  have e : β * |s-t| ≤ rad Λ := by
    have pb : 0 < β := by karith [w.βbox]
    rw [← mul_sub, abs_mul, abs_of_pos (mul_pos w.pos pb), mul_assoc,
      mul_comm (rad Λ) D] at angle
    exact le_of_mul_le_mul_left angle w.pos
  have g : |s-t| ≤ 2 * rad Λ := by
    karith [e, w.βbox.1 * abs_nonneg (s-t), abs_nonneg (s-t)]
  unfold rad at g; karith [g]

lemma oriented {t σ' : K} (hs : s = branch α κ D x v b σ)
    (ht : t = branch α κ D x v b σ')
    (sign : |σ| = 1) (sign' : |σ'| = 1)
    (high : 0.1 ≤ discr α κ D x v b)
    (near : |s - t| ≤ 0.02 / Λ^2) : σ = σ' := by
  let y := K.sqrt (discr α κ D x v b)
  have py : 0.3 ≤ y := by
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    rw [show y ^ 2 = discr α κ D x v b from K.sq_sqrt (by karith [high])]
    karith [high]
  have p : |2*κ*(s-t)| ≤ 2*0.6*0.02 := by
    rw [abs_mul, abs_of_pos (by karith [w.κbox])]
    exact mul_le_mul (by karith [w.κbox]) (near.trans
      (div_le_self (by karith) (one_le_pow₀ w.stretch))) (abs_nonneg _) (by karith)
  rcases (abs_eq zero_le_one).mp sign with rfl|rfl <;>
    rcases (abs_eq zero_le_one).mp sign' with rfl|rfl
  · rfl
  · karith [py, w.formula hs, w.formula ht, abs_le.mp p]
  · karith [py, w.formula hs, w.formula ht, abs_le.mp p]
  · rfl

lemma meets {t v' b' : K}
    (hs : α * (b + v * s) - κ * s^2 = x / D^2)
    (ht : α * (b' + v' * t) - κ * t^2 = x / D^2)
    (bs : |s| ≤ Λ) (bt : |t| ≤ Λ) (bv : |v'| ≤ Λ)
    (near : |s - t| ≤ 0.02 / Λ^2) :
    |b + v * s - v' * s - b'| ≤ Λ⁻¹ := by
  have pa : 0 < α := by karith [w.αbox]
  have pl := zero_lt_one.trans_le w.stretch
  have h : |κ*(s+t) - α*v'| ≤ 3*Λ := by
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ 0.6 * (Λ+Λ) + 1.1 * Λ := by
        rw [abs_mul, abs_mul, abs_of_pos w.κpos, abs_of_pos pa]
        exact add_le_add (mul_le_mul w.κbox.2
          ((abs_add_le _ _).trans (add_le_add bs bt)) (abs_nonneg _) (by karith))
          (mul_le_mul w.αbox.2 bv (abs_nonneg _) (by karith))
      _ ≤ _ := by karith [pl]
  apply le_of_mul_le_mul_left _ pa
  rw [← abs_of_pos pa, ← abs_mul]
  rw [show α * (b + v * s - v' * s - b') = (κ*(s+t) - α*v')*(s-t) by karith [hs, ht],
    abs_mul, abs_of_pos pa]
  refine (mul_le_mul h near (abs_nonneg _) (by karith [pl])).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos pl 2), mul_assoc α, sq, inv_mul_cancel_left₀ pl.ne']
  karith [w.αbox.1 * pl, pl]

end Window
end Exit

/-! ## Catalog -/

open Letters
open F.Fan (Cast)

variable [Request] [Design] [Forecast] {b : Book}

abbrev End (a : Atlas b) :=
  {u : a.Cell × Ray b.page × Bool // a.works u.1 u.2.1.node.job}

variable {a : Atlas b}

abbrev cell (u : End a) := u.1.1
abbrev ray (u : End a) := u.1.2.1
abbrev sign (u : End a) := if u.1.2.2 then (1 : K) else -1
abbrev line (u : End a) := a.line (cell u) (ray u)
abbrev bias (u : End a) := a.bias (cell u) (ray u)
abbrev job (u : End a) := (ray u).node.job

abbrev Label (a : Atlas b) :=
  {p : End a × Cube b // (ray p.1).Visible (chit p.2)}

abbrev leg (p : Label a) := p.1.1
abbrev letters (p : Label a) := p.1.2
abbrev digit (p : Label a) := chit (letters p)

lemma cell_lifts : Lifts (cell (a := a)) := LiftsOn.id.val.fst
lemma ray_lifts : Lifts (ray (a := a)) := LiftsOn.id.val.snd.fst
lemma leg_lifts : Lifts (leg (a := a)) := LiftsOn.id.val.fst
lemma letters_lifts : Lifts (letters (a := a)) := LiftsOn.id.val.snd
lemma digit_lifts : Lifts (digit (a := a)) := letters_lifts.post lifts_chit

lemma sign_abs (u : End a) : |sign u| = 1 := by
  unfold sign; split
  · exact abs_one
  · rw [abs_neg, abs_one]

lemma tab (v : a.Venue) : Tabular (End a) := by
  let hp : Lifts (fun u : a.Cell × Ray b.page × Bool => u) := .id
  exact Tabular.subtype (Engrave.read (hp.fst.post v.read.works)
    (hp.snd.fst.standard (fun r => r.node.job)))

local instance [Tabular (End a)] : Tabular (Label a) :=
  Tabular.subtype ((LiftsOn.id.fst.post ray_lifts).pair LiftsOn.id.snd |>.post lifts_visible)

def catalog (a : Atlas b) [Tabular (End a)] : Cast where
  lamp := a.lamp
  glass := a.lens
  Ray := .of (End a)
  eye u := a.y (cell u)
  sign := sign
  vz u := (line u).vZ
  vx u := (line u).vX
  bias := bias
  slot u := a.pulse (cell u) (job u)
  Label := .of (Label a)
  ray := leg
  code p := (key (letters p)).val
  len p := length (digit p)
  ax p := a.coin (cell (leg p)) (ray (leg p)) (digit p)
  phase p := Engrave.phase a (cell (leg p)) (ray (leg p)) (digit p)

variable [FrameTheory] {roll : G.Head.Roll b.page K} {pose : Sprite b roll} {assay : Assay}
variable {tests : List Touch.Test} (rec : a.Record pose assay tests)
include rec

lemma rates : Gaps b := gaps b rec.tariff.f

lemma published [Tabular (End a)] : (catalog a).Public where
  eye := cell_lifts.post rec.read.y
  sign := by
    have h : Lifts (fun u : End a => u.1.2.2) := LiftsOn.id.val.snd.snd
    exact h.standard (fun e => if e then (1 : K) else -1)
  vz := Engrave.read (cell_lifts.post rec.read.vZ) ray_lifts
  vx := Engrave.read (cell_lifts.post rec.read.vX) ray_lifts
  bias := by
    have n := (ray_lifts (a := a)).standard Ray.node
    exact (Engrave.read (cell_lifts.post rec.read.x) n).sub
      ((Engrave.read (cell_lifts.post rec.read.vX) ray_lifts).mul
        (Engrave.read (cell_lifts.post rec.read.s) n))
  slot := Engrave.read (cell_lifts.post rec.read.pulse)
    (ray_lifts.standard (fun r => r.node.job))
  ray := leg_lifts
  code := Zed.lifts_val_iff.mpr (letters_lifts.post lifts_key)
  len := digit_lifts.post lifts_length
  ax := ((leg_lifts.post cell_lifts).pair
    ((leg_lifts.post ray_lifts).pair digit_lifts)).post rec.view.coin
  phase := Engrave.published rec (leg_lifts.post cell_lifts)
    (leg_lifts.post ray_lifts) digit_lifts

lemma count_end [Tabular (End a)] : Price (-4*b.d) (tabCard (End a)) := by
  have hc : tabCard (End a) ≤ tabCard (a.Cell × Ray b.page × Bool) :=
    tabCard_le_of_inj LiftsOn.id.val Subtype.val_injective
  apply Price.of_le _ tabCard_nonneg hc
  rw [tabCard_prod, tabCard_fintype (A := Ray b.page × Bool)]
  exact (rec.size.mul (Price.natCast _)).mono (by karith [(rates rec).d])

lemma count_label [Tabular (End a)] : Price (-100*b.d) (tabCard (Label a)) := by
  have hc : tabCard (Label a) ≤ tabCard (End a × Cube b) :=
    tabCard_le_of_inj LiftsOn.id.val Subtype.val_injective
  apply Price.of_le _ tabCard_nonneg hc
  rw [tabCard_prod]
  exact ((count_end rec).mul (count (rates rec))).mono (by karith [(rates rec).d])

/-! ## Phase labels -/

lemma bounded (p : Label a) : Bazaar.Small b (digit p) :=
  fun i => ⟨(fits_chit (letters p) i).1, (fits_chit (letters p)).price (rates rec) i⟩

section
omit rec [FrameTheory]

lemma list (u : End a) (x : Chit b.page K) (v : (ray u).Visible x) (f : Fits x) :
    ∃ p : Label a, leg p = u ∧ digit p = x := by
  obtain ⟨l, rfl⟩ := surj f
  exact ⟨⟨(u, l), v⟩, rfl, rfl⟩

lemma unique {p q : Label a} (h : leg p = leg q) (d : digit p = digit q) :
    p = q :=
  Subtype.ext (Prod.ext h (inj d))

end

lemma ax_unique [Wire] [Test] {p q : Label a} (h : leg q = leg p)
    (e : a.coin (cell (leg p)) (ray (leg p)) (digit p) =
      a.coin (cell (leg q)) (ray (leg q)) (digit q)) : p = q := by
  have vp : (ray (leg p)).Visible (digit p) := p.2
  have vq : (ray (leg q)).Visible (digit q) := q.2
  rw [h] at e vq
  have v : (ray (leg p)).Visible (digit p - digit q) := by
    intro i hi; rw [Pi.sub_apply, vp i hi, vq i hi, sub_self]
  have sm : Bazaar.Small b (digit p - digit q) := by
    intro i
    obtain ⟨ip, pp⟩ := bounded rec p i
    obtain ⟨iq, pq⟩ := bounded rec q i
    exact ⟨ip.sub iq, pp.sub pq⟩
  apply unique h.symm
  by_contra ne
  apply (Engrave.report rec (leg p).2 sm v).coin_ne (sub_ne_zero.mpr ne)
  unfold Atlas.coin at e ⊢; rw [sub_dotProduct, e, sub_self]

section
variable [Tabular (End a)]

omit rec [FrameTheory] in
lemma unfold_label {u : End a} {p : Label a} {x : Chit b.page K}
    (h : leg p = u) (d : digit p = x) :
    (catalog a).ax p = a.coin (cell u) (ray u) x ∧ (catalog a).len p = length x ∧
    (catalog a).phase p = Engrave.phase a (cell u) (ray u) x := by
  rw [← h, ← d]; exact ⟨rfl, rfl, rfl⟩

lemma closed [Wire] [Test] : (catalog a).Closed b.yr where
  len_nonneg _ := len_nonneg _
  len_zero {p} h := by
    have z : digit p = 0 := len_zero.mp h
    rw [(unfold_label rfl z).1, Atlas.coin, zero_dotProduct]
  unique e := ax_unique rec e.symm
  zero u := by
    obtain ⟨p, e, d⟩ := list u 0 (fun _ _ => rfl) Fits.zero
    refine ⟨p, e, ?_⟩
    obtain ⟨ax, l, ph⟩ := unfold_label e d
    rw [ax, l, ph, Engrave.phase_zero, Atlas.coin, zero_dotProduct]
    exact ⟨rfl, len_zero.mpr rfl, rfl⟩
  neg p := by
    change Label a at p
    have v : (ray (leg p)).Visible (digit p) := p.2
    have vn : (ray (leg p)).Visible (-digit p) := by
      intro i hi; rw [Pi.neg_apply, v i hi, neg_zero]
    obtain ⟨q, e, d⟩ := list (leg p) _ vn (fits_chit _).neg
    refine ⟨q, e, ?_⟩
    obtain ⟨ax, l, ph⟩ := unfold_label e d
    rw [ax, l, ph, Atlas.coin, neg_dotProduct, len_neg, Engrave.phase_neg]
    exact ⟨rfl, rfl, rfl⟩
  add {p q} h le := by
    change Label a at p q
    change leg p = leg q at h
    have vp : (ray (leg p)).Visible (digit p) := p.2
    have vq : (ray (leg p)).Visible (digit q) := by rw [h]; exact q.2
    have v : (ray (leg p)).Visible (digit p + digit q) := by
      intro i hi; rw [Pi.add_apply, vp i hi, vq i hi, add_zero]
    obtain ⟨s, e, d⟩ := list (leg p) _ v
      (Fits.add (rates rec) (fits_chit _) (fits_chit _) le)
    refine ⟨s, e, ?_⟩
    obtain ⟨ax, l, ph⟩ := unfold_label e d
    obtain ⟨ax', _, ph'⟩ := unfold_label h.symm rfl
    rw [ax, l, ph, Atlas.coin, add_dotProduct, Engrave.phase_add, ax', ph']
    exact ⟨rfl, len_add _ _, rfl⟩

end

/-! ## Exit clearance -/

open Exit T.Glide
open F.Fan (pulse)

lemma stretch : 1 ≤ a.stretch := by
  have h := rec.long.lt
  rw [abs_one, abs_of_pos rec.pos] at h
  exact h.le

lemma stretch_bound {x : K} (hx : x ≺ₖ a.stretch) : |x| ≤ a.stretch :=
  hx.lt.le.trans (abs_of_pos rec.pos).le

lemma window (c : a.Cell) {x : K} (hx : |x| ≤ 3*b.dial.Ldiam) :
    Window (a.lensAt c).α (a.lensAt c).β (a.lensAt c).κ b.δ a.lamp.D a.stretch x where
  αbox := by
    have h : |(a.lensAt c).α - 1| ≤ 1/100 := (rec.lit c).fair.frame 2 2
    constructor <;> karith [abs_le.mp h]
  βbox := by constructor <;> karith [abs_le.mp (rec.lit c).β_bound]
  κbox := by constructor <;> karith [abs_le.mp (rec.lit c).κ_bound]
  width := rec.tariff.δ_pos
  small := rec.δ_le
  large := rec.D_le
  stretch := stretch rec
  depth := by
    change _ ≤ 3 * (1e-14 * b.δ^2) at hx
    karith [hx, sq_nonneg b.δ]

lemma line_ok (u : End a) : a.LineOK (cell u) (ray u) :=
  (rec.turf u.2).line rfl

lemma bias_price (u : End a) : Price 0 (bias u) := by
  have pc := (rec.turf u.2).center (n := (ray u).node) rfl
  exact (pc 2).sub (((line_ok rec u).x.mul (pc 3)).mono (by karith))

abbrev pane (u : End a) := a.lensAt (cell u)
abbrev vx (u : End a) := (line u).vX

def disc (u : End a) (x : K) :=
  discr (pane u).α (pane u).κ a.lamp.D x (vx u) (bias u)

def tip (u : End a) (x : K) :=
  branch (pane u).α (pane u).κ a.lamp.D x (vx u) (bias u) (sign u)

def loc (u : End a) (s : K) : KV 4 := ![0, 0, bias u + vx u * s, s]

structure Land (u : End a) (x s : K) : Prop where
  high : 0.1 ≤ disc u x
  branch : s = tip u x
  eq : (pane u).α * (bias u + vx u * s) - (pane u).κ * s^2 = x / a.lamp.D^2
  price : Price 0 s
  size : |s| ≤ a.stretch
  patch : loc u s ∈ Glass.patch
  hit : a.intercept (cell u) (ray u) (loc u s) = 0
  deep : a.deep (cell u) (loc u s) = x

section
variable {x : K} (hx : |x| ≤ 3*b.dial.Ldiam)
include hx

lemma tall (u : End a) : 0.1 ≤ disc u x := by
  let c := cell u
  let n := (ray u).node
  apply (window rec c hx).disc_high (a.s c n)
  rw [show bias u = a.x c n - vx u * a.s c n from rfl, sub_add_cancel]
  change _ ≤ a.deep c (a.center c n)
  have hw : a.works c n.job := u.2
  rw [(rec.turf hw).depth rfl]
  exact (rec.gap hw).tall rfl

lemma land (u : End a) : Land u x (tip u x) := by
  let s := tip u x
  have w := window rec (cell u) hx
  have e : s = tip u x := rfl
  have high := tall rec hx u
  have eq := w.solves e high (sign_abs u)
  have l := line_ok rec u
  have price := w.price e (sign_abs u) l.x (bias_price rec u)
  have patch : loc u s ∈ Glass.patch :=
    ⟨(bias_price rec u).add ((l.x.mul price).mono (by karith)), price⟩
  have hit : a.intercept (cell u) (ray u) (loc u s) = 0 := by
    change bias u + vx u * s - vx u * s - bias u = 0
    karith
  have deep : a.deep (cell u) (loc u s) = x :=
    (congrArg (a.lamp.D ^ 2 * ·) eq).trans (mul_div_cancel₀ _ (pow_ne_zero _ w.pos.ne'))
  have lower : -b.δ^2 ≤ a.deep (cell u) (loc u s) := by
    rw [deep]; karith [abs_le.mp w.depth]
  exact ⟨high, e, eq, price, stretch_bound rec (l.bounds patch (by rw [hit]; exact .zero) lower).1,
    patch, hit, deep⟩

lemma together {u v : End a} {s t : K} (hs : Land u x s) (ht : Land v x t)
    (c : cell u = cell v) (j : job u = job v)
    (near : |s - t| ≤ 0.02 / a.stretch^2) : u = v := by
  have w := window rec (cell u) hx
  obtain ⟨⟨i, r, σ⟩, wu⟩ := u
  obtain ⟨⟨i', r', σ'⟩, wv⟩ := v
  change i = i' at c; subst i'
  change r.node.job = r'.node.job at j
  have gap := rec.gap (show a.works i r.node.job from wu)
  have e : r = r' :=
    gap.exit rfl j.symm hs.patch (by rw [hs.deep]; exact w.depth)
      (by rw [hs.hit, abs_zero]; exact (inv_pos.mpr rec.pos).le)
      (w.meets hs.eq ht.eq hs.size ht.size (stretch_bound rec (gap.slope j.symm)) near)
  subst r'
  let u : End a := ⟨(i, r, σ), wu⟩
  let v : End a := ⟨(i, r, σ'), wv⟩
  have h : (if σ then (1 : K) else -1) = (if σ' then (1 : K) else -1) :=
    w.oriented hs.branch ht.branch (sign_abs u) (sign_abs v) hs.high near
  have he : σ = σ' := by
    cases σ <;> cases σ'
    · rfl
    · exfalso; karith [show (-1 : K) = 1 from h]
    · exfalso; karith [show (1 : K) = -1 from h]
    · rfl
  subst σ'; rfl

end

lemma same_pulse {u v : End a} {k : K} (ik : IntK k)
    (near : |a.pulse (cell u) (job u) - a.pulse (cell v) (job v) + k| ≤ 1.9 * pulse b.yr)
    (adj : a.Neighbors (cell u) (cell v)) : cell u = cell v ∧ job u = job v := by
  let p := b.yr.f / b.page.v 242.4
  have rate : 0 < b.postage ∧ b.postage < p := by
    unfold p; eprice [rec.tariff.f]
  have fee : Price p (1.9 * pulse b.yr) := by
    have e : Price 0 (1.9 : K) := by ezprice []
    exact (e.mul (Price.mon p)).mono (by karith)
  have h : High b.postage (a.pulse (cell u) (job u) - a.pulse (cell v) (job v) + k) :=
    (fee.of_abs_le (near.trans (le_abs_self _))).high rate.2
  have z : k = 0 := by
    by_contra ne
    have cancel := (h.price.add h.price).high rate.1
    have c := cancel.abs_lt_mon
    rw [mon_zero] at c
    have u1 := rec.pulse (cell u) (job u)
    have v1 := rec.pulse (cell v) (job v)
    exact (not_lt_of_ge (unit_le ik ne)) (abs_lt.mpr
      ⟨by karith [u1.2, v1.1, (abs_lt.mp c).1], by karith [u1.1, v1.2, (abs_lt.mp c).2]⟩)
  rw [z, add_zero] at h
  exact rec.unique_pulse adj h

lemma turn_zero {t : K} (turn : Turn t) (p : Price b.d (b.ann.a * t)) : t = 0 := by
  have h := p.div rec.tariff.a_low
  rw [mul_div_cancel_left₀ _ rec.tariff.a_low.ne_zero] at h
  have z : t / Engrave.π₂ = 0 := by
    by_contra ne
    have c := ((h.div Engrave.pi_price.low).high (q := 0)
      (by karith [rec.clear.small, rec.clear.nonneg])).abs_lt_mon
    rw [mon_zero] at c
    exact (not_lt_of_ge (unit_le turn ne)) c
  exact (div_eq_zero_iff.mp z).resolve_right Engrave.pne

def shift (u : End a) (x : K) := a.lamp.D * (pane u).β * tip u x

lemma shift_price (u : End a) {x} (hx : |x| ≤ 3*b.dial.Ldiam) :
    Price b.d (shift u x) :=
  ((rec.tariff.dilation.price.mul (rec.tariff.β _).price).mul
    (land rec hx u).price).mono (by karith)

lemma close {u v : End a} {x} (hx : |x| ≤ 3*b.dial.Ldiam) {k t} (ik : IntK k) (turn : Turn t)
    (near : |a.pulse (cell u) (job u) - a.pulse (cell v) (job v) + k| ≤ 1.9 * pulse b.yr)
    (angle : |a.y (cell u) + shift u x - (a.y (cell v) + shift v x) + b.ann.a * t| ≤
      Exit.rad a.stretch * a.lamp.D) :
    u = v := by
  have p : Price b.d (Exit.rad a.stretch * a.lamp.D) :=
    ((rad_price rec.tariff.stretch).price.mul rec.tariff.dilation.price).mono (by karith)
  have q : Price b.d (a.y (cell u) - (a.y (cell v) + b.ann.a * -t)) := by
    have z := p.of_abs_le (angle.trans (le_abs_self _))
    convert z.sub ((shift_price rec u hx).sub (shift_price rec v hx)) using 1
    karith
  have neg : Turn (-t) := by unfold Turn; rw [neg_div]; exact IntK.neg turn
  obtain ⟨c, j⟩ := same_pulse rec ik near ⟨-t, neg, q⟩
  rw [c, mul_neg, ← sub_eq_add_neg, sub_sub_cancel] at q
  rw [turn_zero rec turn q, mul_zero, add_zero, c, add_sub_add_left_eq_sub] at angle
  refine together rec hx (land rec hx u) (land rec hx v) c j
    ((window rec (cell v) hx).near ?_)
  unfold shift pane at angle
  rwa [c] at angle

lemma separated [Tabular (End a)] :
    (catalog a).Separated b.yr b.ann (Exit.rad a.stretch) where
  discr u {_} hx :=
    le_trans (pow_le_pow_left₀ (rad_pos (stretch rec)).le (rad_small (stretch rec)) 2)
      (le_trans (by karith) (tall rec hx u))
  disjoint ne hx := by
    by_contra h
    obtain ⟨ha, hk⟩ := not_or.mp h
    obtain ⟨t, ht⟩ := not_forall.mp ha
    obtain ⟨turn, angle⟩ := Classical.not_imp.mp ht
    obtain ⟨k, hk⟩ := not_forall.mp hk
    obtain ⟨ik, near⟩ := Classical.not_imp.mp hk
    exact ne (close rec hx ik turn (not_le.mp near).le (not_le.mp angle).le)

/-! ## Assembly -/

lemma eye_ap (u : End a) : b.dial.Ap b.ann 550 (a.y (cell u)) := by
  rcases rec.angle (cell u) with orient | ⟨i, v, turn, h⟩
  · exact .inl orient
  have pos : 0 < b.dial.Δ := mon_pos _
  have le : b.dial.edge b.ann 600 ≤ b.dial.edge b.ann 550 := by
    unfold Dial.edge; karith [pos]
  exact .inr ⟨i, v, turn, fun r hr => (h r hr).trans (by karith [le])⟩

omit rec [Request] [Design] [Forecast] [FrameTheory] in
lemma center_lifts : Lifts Glass.center := by
  refine .pi (fun i => ?_)
  fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact LiftsOn.id

lemma vz (u : End a) : Price (0.5*b.f / b.page.v 241) (line u).vZ := by
  apply (line_ok rec u).z.mono
  have h : 0 < b.f * (1 / (b.page.v 241 : ℝ)) := (rates rec).narrow.1
  change _ ≤ b.f * (1 / (b.page.v 241 : ℝ))
  karith [h]

variable [Wire] [Test]

lemma report (p : Label a) :
    Engrave.Report a (cell (leg p)) (ray (leg p)) (digit p) :=
  Engrave.report rec (leg p).2 (bounded rec p) p.2

lemma clear [Tabular (End a)] : (catalog a).Clear b.yr b.ann b.mz b.lam b.w where
  lamp := rec.clear
  clock := by
    have e : b.ann.red * b.ann.pocketUnit * b.yr.time.inherited = b.timeUnit := by
      unfold Book.timeUnit; karith
    rw [e]; exact rec.time
  lamp_freq := by
    rw [show -b.yr.f / b.yr.page.v 241.05 = -b.clock by
      unfold Book.clock Rung.clock; karith]
    exact rec.clock
  array := by
    obtain ⟨tc, family, read, array⟩ := rec.furnishes
    exact ⟨tc, _, _, read, family.ratio.comp (center_lifts.restrict _)
      (fun _ hy => ⟨rfl, rfl, .zero, hy⟩), array⟩
  published := published rec
  count := (count_end rec).mono (show -100*b.d ≤ _ by karith [(rates rec).d])
  count_label := count_label rec
  eye u := rec.eye (cell u)
  aperture := eye_ap rec
  sign := sign_abs
  vz := vz rec
  vx u := (line_ok rec u).x
  bias := bias_price rec
  separated := ⟨_, rad_pos (stretch rec), rad_price rec.tariff.stretch, separated rec⟩
  closed := closed rec
  code p := (key (letters p)).int
  code_price p := (key_price (rates rec) (letters p)).mono
    (show -0.0001 * b.d ≤ _ by karith [(rates rec).d])
  code_inj h e := unique h (congrArg chit (key_inj (rates rec) (Zed.ext e)))
  ax p := (report rec p).ax
  energy p := (report rec p).energy
  energy_low := (report rec _).energy_low
  degree p := (report rec p).degree
  coeff p := (report rec p).coeff
  offset p := (report rec p).offset
  lattice p := (report rec p).lattice
  plane := (report rec _).plane

lemma license [Tabular (End a)] : a.License (catalog a) where
  lamp := rfl
  lens := rfl
  clear := clear rec
  coin r works x visible ne small :=
    (Engrave.report rec works small visible).coin_ne ne
  claim {c} r σ works pm := by
    obtain ⟨s, e⟩ : ∃ s : Bool, (if s then (1 : K) else -1) = σ := by
      rcases (abs_eq zero_le_one).mp pm with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    let u : End a := ⟨(c, r, s), works⟩
    refine ⟨u, e, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro x visible small
    obtain ⟨fits, size⟩ := cover (rates rec) small
    obtain ⟨p, h, d⟩ := list u x visible fits
    obtain ⟨ax, l, ph⟩ := unfold_label h d
    exact ⟨p, h, l.le.trans size, ax, fun ξ _ hp => by
      rw [ph]
      exact Engrave.value rec _ _ ξ hp⟩

lemma full : a.Credential pose assay tests where
  toRecord := rec
  blades h := blades rec h
  license := by
    let := tab rec.toVenue
    exact ⟨catalog a, license rec⟩

end Cutting
end

public theorem makeCutter [Request] [Design] [Forecast] [FrameTheory] [Wire] [Test] : Cutter where
  cut h := Cutting.full h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.makeCutter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
