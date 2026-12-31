module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The angular Hessian and leading inverse

Finite-dimensional block arising from the mass moments and radial
translation test; compare ADS. At frequency one
we add a translation-obstruction column tied to the curve displacement.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

section

theorem Pass.kmul {a b} (h : Pass coin σ.fixed 0 a) (j : Pass coin σ p b) :
    Pass coin σ p (fun i => a i * b i) :=
  (h.mul j).lower (by simp)

theorem Pass.applyLeft {c u} (h : Pass coin σ.fixed 0 c) (j : Pass cloth σ p u) :
    Pass cloth σ p (fun i => C (c i) * u i) :=
  (h.wrap.paint j).lower (by simp)

theorem Pass.applyTo {c u} (h : Pass coin σ p c) (j : Pass cloth σ.fixed 0 u) :
    Pass cloth σ p (fun i => C (c i) * u i) :=
  (h.wrap.stain j).lower (by simp)

theorem halfPass : Pass coin σ.fixed 0 (fun _ => 2⁻¹) := .scalar half_price
theorem twoPass : Pass coin σ.fixed 0 (fun _ => 2) := .scalar two_price.price
theorem αPass (i) : Pass coin σ.fixed 0 (fun _ => α i) := .scalar (α_price i).price

namespace Orbit

/-! ## A three-row system -/

abbrev Trio := K × K × K

def trio : Screen Trio := coin.prod (coin.prod coin)

def dot (u x : Trio) := u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2

def cross (u v : Trio) : Trio :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Solve with **columns** a, b, c. -/
def divide (a b c y : Trio) : Trio :=
  let d := (dot (cross b c) a)⁻¹
  (d * dot (cross b c) y, d * dot (cross c a) y, d * dot (cross a b) y)

theorem divide_spec (a b c y : Trio) (h : dot (cross b c) a ≠ 0) :
    let x := divide a b c y
    a.1*x.1 + b.1*x.2.1 + c.1*x.2.2 = y.1 ∧
    a.2.1*x.1 + b.2.1*x.2.1 + c.2.1*x.2.2 = y.2.1 ∧
    a.2.2*x.1 + b.2.2*x.2.1 + c.2.2*x.2.2 = y.2.2 := by
  simp only [divide]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> simp only [dot, cross] <;> karith

section
variable {a b c y : K → Trio}

theorem dot_pass (h : Pass trio σ.fixed 0 a) (j : Pass trio σ p y) :
    Pass coin σ p (fun i => dot (a i) (y i)) :=
  ((h.fst.kmul j.fst).add (h.snd.fst.kmul j.snd.fst)).add (h.snd.snd.kmul j.snd.snd)

theorem cross_pass (h : Pass trio σ.fixed 0 a) (j : Pass trio σ p y) :
    Pass trio σ p (fun i => cross (a i) (y i)) :=
  .pair ((h.snd.fst.kmul j.snd.snd).sub (h.snd.snd.kmul j.snd.fst))
    (.pair ((h.snd.snd.kmul j.fst).sub (h.fst.kmul j.snd.snd))
      ((h.fst.kmul j.snd.fst).sub (h.snd.fst.kmul j.fst)))

theorem divide_pass (ha : Pass trio σ.fixed 0 a) (hb : Pass trio σ.fixed 0 b)
    (hc : Pass trio σ.fixed 0 c)
    (h : ∀ i ∈ σ.onPts, Low 0 (dot (cross (b i) (c i)) (a i)))
    (j : Pass trio σ p y) :
    Pass trio σ p (fun i => divide (a i) (b i) (c i) (y i)) :=
  let k := cross_pass hb.twice hc
  let g := ((dot_pass k.twice ha).inv h).lower (show 0 ≤ -0 by simp)
  .pair (g.kmul (dot_pass k j)) (.pair
    (g.kmul (dot_pass (cross_pass hc.twice ha) j))
    (g.kmul (dot_pass (cross_pass ha.twice hb) j)))
end

/-! ## Nondegeneracy -/

def range (first : Bool) (m : K) := cond first (m = 1) (2 ≤ m)

theorem one_le {r m} (h : range r m) : 1 ≤ m := by
  cases r
  · exact le_trans (by norm_num : (1:K) ≤ 2) h
  · exact (show m = 1 from h).ge

theorem at_least_one {x : K} (h : 1 ≤ x) : Low 0 x :=
  (Shadows.one.low one_ne_zero).of_abs_le (by rw [abs_one]; exact h.trans (le_abs_self x))

theorem lower {r m} (h : range r m) : Low 0 m := at_least_one (one_le h)

def flag (r : Bool) (i : Hand) : K := if r ∧ i = 0 then 1 else 0

def weight (i : Hand) := α i + 2⁻¹

def link (m : K) := 2⁻¹ * m⁻¹

def curve (r : Bool) (m : K) : Trio :=
  (m*m - m + 2 - flag r 0, weight 0 + flag r 0, weight 1)

def density0 (m : K) : Trio := (-weight 0, -α 0, -link m)
def density1 (m : K) : Trio := (-weight 1, -link m, -α 1)

def det (r : Bool) (m : K) := dot (cross (density0 m) (density1 m)) (curve r m)

theorem balance : α 0 + α 1 = 1 := by
  rw [α, α, ← map_add, Radii.Spec.sum, map_one]

theorem det_first : det true 1 = 2⁻¹ * (α 0 - α 1)^2 := by
  simp [det, dot, cross, density0, density1, curve, flag, link, weight]
  rw [show α 0 = 1 - α 1 by karith [balance]]
  karith

theorem det_high {m} (h : m ≠ 0) :
    det false m = (m-1)^2 * (2*α 0*α 1*m*(m+1)-1) / (2*m^2) := by
  simp [det, dot, cross, density0, density1, curve, flag, link, weight]
  rw [show α 0 = 1 - α 1 by karith [balance]]
  field_simp
  karith

theorem factor_low {m : K} (hm : 2 ≤ m) : Low 0 (2*α 0*α 1*m*(m+1)-1) := by
  let a := Radii.Spec.a 0
  let b := Radii.Spec.a 1
  have sh i : Shadows (α i) (Radii.Spec.a i) := Shadows.real _
  have two : Shadows (2:K) 2 := by simpa only [map_ofNat] using Shadows.real 2
  have g := ((((two.mul (sh 0)).mul (sh 1)).mul two).mul (two.add Shadows.one)).sub Shadows.one
  have hp : 0 < 2*a*b*2*(2+1)-1 := by unfold a b; karith [Radii.Spec.prod]
  have ha := (sh 0).pos (Radii.Spec.a_pos _)
  have hb := (sh 1).pos (Radii.Spec.a_pos _)
  have hm' : 0 < m := by karith [hm]
  apply (g.low hp.ne').of_abs_le
  rw [abs_of_pos (g.pos hp)]
  apply le_trans _ (le_abs_self _)
  gcongr

theorem det_low {r m} (hm : (belt (range r)).ok m) : Low 0 (det r m) := by
  cases r
  · have h : 2 ≤ m := hm.2
    rw [det_high (lower hm.2).ne_zero]
    have x := at_least_one (show 1 ≤ m-1 by karith [h])
    simpa [(lower hm.2).ne_zero] using ((x.pow 2).mul (factor_low h)).div
      (two_price.price.mul (hm.1.pow 2))
  · rw [show m = 1 from hm.2, det_first]
    have sh i : Shadows (α i) (Radii.Spec.a i) := Shadows.real _
    have x := ((sh 0).sub (sh 1)).low (sub_ne_zero.mpr Radii.Spec.ne)
    simpa using two_price.inv.low.mul (x.pow 2)

variable {r : Bool} {freq : K → K}

def trim (r : Bool) (m : K) :=
  divide (curve r m) (density0 m) (density1 m)

theorem flag_price (r i) : Price 0 (flag r i) := by
  unfold flag; split; exact .one; exact .zero

theorem flag_pass (r i) : Pass coin σ.fixed 0 (fun _ => flag r i) :=
  .scalar (flag_price ..)

theorem reciprocal_pass (hm : (belt (range r)).test σ.fixed freq) :
    Pass coin σ.fixed 0 (fun a => (freq a)⁻¹) :=
  (hm.1.inv (fun _ ha => lower (hm.2 _ ha))).lower (by simp)

theorem link_pass (hm : (belt (range r)).test σ.fixed freq) :
    Pass coin σ.fixed 0 (fun a => link (freq a)) :=
  halfPass.kmul (reciprocal_pass hm)

theorem trim_pass (hm : (belt (range r)).test σ.fixed freq)
    {y} (hy : Pass trio σ p y) :
    Pass trio σ p (fun a => trim r (freq a) (y a)) :=
  let g i := (αPass (σ := σ) i).add halfPass
  let f := flag_pass (σ := σ) r 0
  let l := link_pass hm
  divide_pass
    (.pair ((((hm.1.twice.kmul hm.1).sub hm.1).add twoPass).sub f)
      (.pair ((g 0).add f) (g 1)))
    (.pair (g 0).neg (.pair (αPass 0).neg l.neg))
    (.pair (g 1).neg (.pair l.neg (αPass 1).neg))
    (fun _ ha => det_low ((belt (range r)).allows hm _ ha)) hy

/-! ## Compatibility moments

r: first-mode switch. Additional column on first hand is
`flag r i * Y`. The phase unknown H is scaled so the imaginary
equation contributes H to the doubled moment. -/

abbrev Handles := K × Palette -- Y, H

abbrev Moments := Palette × Handles -- mass, Y, H

abbrev Two := PairProfile × PairProfile
abbrev Rows := Two × Palette -- R, S, C

abbrev Columns := Rows × Handles -- U, V, χ, Y, H

def handles : Screen Handles := coin.prod paints
def moments : Screen Moments := paints.prod handles
def comb : Screen Two := canv.prod canv
def rows : Screen Rows := comb.prod paints
def columns : Screen Columns := rows.prod handles

def kick (r : Bool) (m : K) (h : Moments) (i : Hand) :=
  (2⁻¹*m)*h.2.1 - 2⁻¹*h.1 i.rev - (α i*m*m)*h.2.1 -
    (2*α i)*h.2.2 i + flag r i * h.2.1

def note (b r : Bool) (m : K) (h : Moments) (i : Hand) :=
  -(link m * h.1 i.rev) + (2⁻¹-β b*α i)*h.2.1 +
    (β b*α i)*h.2.2 i + flag r i * h.2.1

def pitch (h : Handles) (i : Hand) := 2⁻¹*h.2 i - h.1

def touch (v : K) (s c : Palette) : Trio :=
  (v - 2*(α 0*s 0 + α 1*s 1), c 0 - α 0*s 0, c 1 - α 1*s 1)

def sizes (x : Trio) (i : Hand) := if i = 0 then x.2.1 else x.2.2

def restore (x : Trio) (s : Palette) : Moments :=
  (sizes x, x.1, fun i => s i - sizes x i + 2*x.1)

theorem rev1 : Fin.rev (1 : Hand) = 0 := rfl
theorem flag1 (r) : flag r 1 = 0 := by simp [flag]

theorem compatible {m} (hm : (belt (range r)).ok m) (v s c) :
    let h := restore (trim r m (touch v s c)) s
    v = (∑ i, ((α i - 1)*h.1 i - kick r m h i)) - 2*h.2.1 ∧
    (∀ i, s i = h.1 i + 2*pitch h.2 i) ∧
    (∀ i, note false r m h i = c i) := by
  have u := divide_spec _ _ _ (touch v s c) (det_low hm).ne_zero
  unfold trim
  generalize divide _ _ _ _ = x at u ⊢
  simp only [density0, density1, curve, weight, touch] at u
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [Fin.sum_univ_two]
    simp [kick, restore, sizes, rev1, flag1]
    rw [show α 0 = 1 - α 1 by karith [balance]] at u ⊢
    karith [u.1]
  · simp [pitch, restore]; karith
  · fin_cases i
    · simp [note, restore, sizes]; karith [u.2.1]
    · simp [note, restore, sizes, rev1, flag1]; karith [u.2.2]

/-! ## Leading linear system -/

def tone (b : Bool) (S : PairProfile) (i : Hand) := 2 * tot (F b i * S i)

def momentsOf (b : Bool) (z : Columns) : Moments := (tone b z.1.1.1, z.2)

def couple (z : Columns) : Source := (z.1.1.1, z.1.2, -(2*z.2.1))

def extra (r : Bool) (m : K) (h : Moments) (i : Hand) :=
  C (kick r m h i) * (X * φ i)

def lead (r : Bool) (m : K) (z : Columns) : Rows :=
  let h := momentsOf false z
  (((bridge (couple z)).1 + extra r m h,
    fun i => bend i 1 (z.1.1.2 i) + z.1.1.1 i + C (pitch z.2 i) * φ i),
   note false r m h)

def guess (r : Bool) (m : K) (y : Rows) : Moments :=
  let s := tone false y.1.2
  restore (trim r m (touch (tilt y.1.1) s y.2)) s

def reduced (r : Bool) (m : K) (y : Rows) (h : Moments) : Target :=
  (y.1.1 - extra r m h, h.1)

def feed (y : Rows) (h : Moments) (u : Source) (i : Hand) :=
  y.1.2 i - C (pitch h.2 i) * φ i - u.1 i

def build (y : Rows) (h : Moments) (u : Source) : Columns :=
  (((u.1, fun i => groundSolve i 1 le_rfl (feed y h u i)), u.2.1), h.2)

def inverse (r : Bool) (m : K) (y : Rows) : Columns :=
  let h := guess r m y
  build y h (liftPair (reduced r m y h))

theorem tilt_shift (R : PairProfile) (r m h) :
    tilt (R - extra r m h) = tilt R + ∑ i, kick r m h i := by
  unfold tilt extra
  simp only [Pi.sub_apply, mul_sub, tot_sub, Finset.sum_sub_distrib]
  have g i : tot (D (φ i) * (C (kick r m h i) * (X * φ i))) = kick r m h i * -(1/2) := by
    rw [Cmul, mul_smul_comm, tot_scale, φ_moment]
  simp only [g, ← Finset.sum_mul]
  karith

theorem feed_note (y h u i)
    (hy : tone false y.1.2 i = h.1 i + 2*pitch h.2 i)
    (hu : tone false u.1 i = h.1 i) :
    tot (φ i * feed y h u i) = 0 := by
  simp only [tone, F_f] at hy hu
  rw [feed, mul_sub, mul_sub, Cmul, mul_smul_comm, tot_sub, tot_sub, tot_scale, φ_mass]
  karith [hy, hu]

theorem build_eq (r m y h u)
    (ha : pairGoal (reduced r m y h) u)
    (hne : ∀ i, Fleet (feed y h u i))
    (hc :
      tilt y.1.1 = (∑ i, ((α i - 1)*h.1 i - kick r m h i)) - 2*h.2.1 ∧
      (∀ i, tone false y.1.2 i = h.1 i + 2*pitch h.2 i) ∧
      (∀ i, note false r m h i = y.2 i)) :
    lead r m (build y h u) = y := by
  have eq := ha.2
  simp only [reduced, tilt_shift, hc.1, Finset.sum_sub_distrib] at eq
  have cu : couple (build y h u) = u := by
    have v : -(2*h.2.1) = u.2.2 := by karith [eq]
    exact Prod.ext rfl (Prod.ext rfl v)
  have vol : tone false u.1 = h.1 := congrArg Prod.snd ha.1
  have mu : momentsOf false (build y h u) = h := Prod.ext vol rfl
  simp only [lead, mu, cu, ha.1, reduced, sub_add_cancel]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext hc.2.2)
  have g := ground_solves i 1 le_rfl (hne i)
  rw [scalarGoal, ite_eq_left rfl, feed_note y h u i (hc.2.1 i) (congrFun vol i),
    Cmul, zero_smul, sub_zero] at g
  simp only [build, g]
  rw [feed, sub_add_cancel, sub_add_cancel]

theorem tone_pass (b) {u} (h : Pass canv σ p u) :
    Pass paints σ p (fun a => tone b (u a)) :=
  .pi (fun i => twoPass.kmul
    (((((F_duet i).play b).peel.paint (h.slot i)).lower (by simp)).total))

theorem tilt_pass {u} (h : Pass canv σ p u) :
    Pass coin σ p (fun a => tilt (u a)) := by
  have g i := ((((φ_pass i).deriv.peel.paint (h.slot i))).total).lower (show p ≤ 0+p by simp)
  simp only [tilt, Fin.sum_univ_two]
  exact twoPass.kmul ((g 0).add (g 1))

variable {y : K → Rows} {h : K → Moments}

theorem guess_pass (hm : (belt (range r)).test σ.fixed freq) (hy : Pass rows σ p y) :
    Pass moments σ p (fun a => guess r (freq a) (y a)) := by
  have s := tone_pass false hy.fst.snd
  have A i := (αPass i).kmul (s.slot i)
  have C i := (hy.snd.slot i).sub (A i)
  have v := trim_pass hm
    (.pair ((tilt_pass hy.fst.fst).sub (twoPass.kmul ((A 0).add (A 1))))
      (.pair (C 0) (C 1)))
  have sz : ∀ {x}, Pass trio σ p x → ∀ i, Pass coin σ p (fun a => sizes (x a) i) := by
    intro x hx i
    by_cases e : i = 0
    · simpa [sizes, e] using hx.snd.fst
    · simpa [sizes, e] using hx.snd.snd
  exact .pair (.pi (sz v)) (.pair v.fst
    (.pi fun i => ((s.slot i).sub (sz v i)).add (twoPass.kmul v.fst)))

theorem kick_pass (hm : (belt (range r)).test σ.fixed freq)
    (hh : Pass moments σ p h) (i) :
    Pass coin σ p (fun a => kick r (freq a) (h a) i) :=
  let m := hm.1
  let y := hh.snd.fst
  (((((halfPass.kmul m).kmul y).sub (halfPass.kmul (hh.fst.slot i.rev))).sub
    ((((αPass i).kmul m.twice).kmul m).kmul y)).sub
      ((twoPass.kmul (αPass i)).kmul (hh.snd.snd.slot i))).add ((flag_pass r i).kmul y)

theorem reduced_pass (hm : (belt (range r)).test σ.fixed freq)
    (hy : Pass rows σ p y) (hh : Pass moments σ p h) :
    Pass target σ p (fun a => reduced r (freq a) (y a) (h a)) :=
  .pair (hy.fst.fst.sub (.pi fun i => (kick_pass hm hh i).applyTo (φ_pass i).weight)) hh.fst

theorem feed_pass {u} (hy : Pass rows σ p y) (hh : Pass moments σ p h)
    (hu : Pass source σ p u) (i) :
    Pass cloth σ p (fun a => feed (y a) (h a) (u a) i) :=
  let g := (halfPass.kmul (hh.snd.snd.slot i)).sub hh.snd.fst
  ((hy.fst.snd.slot i).sub (g.applyTo (φ_pass i))).sub (hu.fst.slot i)

theorem lead_steady (r) :
    Steady columns rows (belt (range r)) (lead r) (inverse r) where
  solves hm y hy := by
    obtain ⟨_, p⟩ := rows.finite hy
    have f := Pass.hold (s := tip) hy p
    have b := (belt (range r)).holds tip.fixed hm
    have g := guess_pass b f
    have a := reduced_pass b f g
    exact build_eq _ _ _ _ _ (liftPair_solves (a.nice tip_zero))
      (fun i => (feed_pass f g a.liftPairPass i).rapid tip_zero)
      (compatible hm _ _ _)
  pass hm f :=
    let g := guess_pass hm f
    let u := (reduced_pass hm f g).liftPairPass
    .pair (.pair (.pair u.fst (.pi fun i => (feed_pass f g u i).ground i 1 le_rfl))
      u.snd.fst) g.snd

end Orbit
end

/-!
# The positive-mode Green kernel

We use two regularized coefficients of the exponential kernel: one
for shape variations and one for the curve/displacement column.
-/

section

namespace Orbit

def left (m : K) (f : Profile) := fan true (-m) * past (fan true m * f)
def right (m : K) (f : Profile) := fan true m * future (fan true (-m) * f)

/-- The kernel -exp(-mt|x-y|)/(2m), for x, y in the rapid zone. -/
def J (m : K) (f : Profile) := -(C (link m) * (left m f + right m f))

theorem J_add (m u v) : J m (u+v) = J m u + J m v := by
  simp only [J, left, right, mul_add, past_add, future_add]; abel

theorem J_sub (m u v) : J m (u-v) = J m u - J m v := by
  rw [eq_sub_iff_add_eq, ← J_add, sub_add_cancel]

theorem J_C (m a u) : J m (C a*u) = C a * J m u := by
  unfold J left right
  rw [Cmul a, mul_smul_comm, mul_smul_comm, past_scale, future_scale,
    mul_smul_comm, mul_smul_comm, ← smul_add, mul_smul_comm, Cmul a, smul_neg]

def left1 (b : Bool) (m : K) (f : Profile) :=
  drop1 b (-m) * past f + fan b (-m) * past (drop1 b m * f)

def right1 (b : Bool) (m : K) (f : Profile) :=
  drop1 b m * future f + fan b m * future (drop1 b (-m) * f)

def moment (f : Profile) := 2⁻¹ * tot (X*f)

/-- First correction with the scalar first moment removed. -/
def tap (b : Bool) (m : K) (f : Profile) :=
  -(C (link m) * (left1 b m f + right1 b m f)) + C (moment f)

/-- Analog for the curve displacement term. -/
def shear (b : Bool) (m : K) (f : Profile) :=
  C 2⁻¹ * (right1 b m f - left1 b m f) + C (m * moment f)

theorem past_C (a u) : past (C a * u) = C a * past u := past_scale a u
theorem future_C (a u) : future (C a * u) = C a * future u := future_scale a u

theorem fan_f (m) : fan false m = 1 := by funext; simp [fan, ht]
theorem one_C : C 1 = 1 := rfl

theorem tap_f {m} (hm : m ≠ 0) (u) :
    tap false m u = wall u - C (2⁻¹ * tot u) * X := by
  simp only [tap, link, left1, right1, fan_f, drop1, Bool.cond_false, one_mul, mul_assoc, past_C, future_C]
  rw [wall_eq]
  funext x
  simp [future, moment]
  field_simp
  karith

theorem shear_f (m u) :
    shear false m u = C ((2⁻¹*m) * tot u) * X := by
  simp only [shear, left1, right1, fan_f, drop1, Bool.cond_false, one_mul, mul_assoc, past_C, future_C]
  funext x
  simp [future, moment]
  karith

theorem left_eq (m u) : left m u = past u + C t * left1 true m u := by
  simp only [left, left1, fan, ht_t, one_C, add_mul, one_mul, mul_assoc, past_add, past_C]
  ring

theorem right_eq (m u) : right m u = future u + C t * right1 true m u := by
  simp only [right, right1, fan, ht_t, one_C, add_mul, one_mul, mul_assoc, future_add, future_C]
  ring

theorem J_eq (m u x) :
    J m u x = -(link m * tot u) + t * (tap true m u x - moment u) := by
  rw [J, left_eq, right_eq]
  simp only [tap, future, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, C_apply]
  karith

theorem fan_fleet {r u} (hr : Price 0 r) (hu : Fleet u) :
    Fleet (fan true r * u) := by
  obtain ⟨_, p⟩ := hu.finite
  exact (((Pass.scalar hr).exponent.play true).paint
    (Pass.hold (s := tip) (R := cloth) hu p)).rapid tip_zero

theorem tilt_D {r u} (hr : Price 0 r) (hu : Fleet u) :
    fan true r * D u =
      D (fan true r * u) - C (t*r) * (fan true r * u) := by
  funext x
  by_cases hx : Price 0 x
  · have h := ((fan_slope (tiny hr hx).expOK).mul (hu.slope x)).eq
    simp only [Pi.sub_apply, Pi.mul_apply, C_apply, h]
    karith
  · simp [hu.far hx, hu.deriv.far hx, (fan_fleet hr hu).deriv.far hx]

theorem J_D_raw {m u} (hm : ExactPrice 0 m) (hu : Fleet u) (x) :
    J m (D u) x = -t * 2⁻¹ * (right m u x - left m u x) := by
  unfold J right left
  rw [tilt_D hm.price hu, tilt_D hm.price.neg hu, past_sub, future_sub,
    (fan_fleet hm.price hu).past_D, (fan_fleet hm.price.neg hu).future_D, past_C, future_C]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, C_apply, link]
  field_simp [hm.low.ne_zero]
  karith

theorem J_D {m u} (hm : ExactPrice 0 m) (hu : Fleet u) (x) :
    J m (D u) x =
      -t * ((2⁻¹ * tot u - past u x) + t * (shear true m u x - m * moment u)) := by
  rw [J_D_raw hm hu, left_eq, right_eq]
  simp only [shear, future, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply]
  karith

variable {freq : K → K} {u : Bool → K → Profile}

theorem left_tint (hm : Pass coin σ.fixed 0 freq) (hu : Duet cloth σ w p u) :
    Tint σ w p (fun b a => left1 b (freq a) (u b a)) :=
  (hm.neg.subtractExp.mul hu.before).add (hm.neg.exponent.mul (hm.subtractExp.paint hu).before)

theorem right_tint (hm : Pass coin σ.fixed 0 freq) (hu : Duet cloth σ w p u) :
    Tint σ w p (fun b a => right1 b (freq a) (u b a)) :=
  (hm.subtractExp.mul hu.after).add (hm.exponent.mul (hm.neg.subtractExp.paint hu).after)

theorem moment_duet (hu : Duet cloth σ w p u) :
    Duet coin σ w p (fun b a => moment (u b a)) :=
  (halfPass.duet w).mul hu.weight.total

theorem tap_tint {r} (hm : (belt (range r)).test σ.fixed freq) (hu : Duet cloth σ w p u) :
    Tint σ w p (fun b a => tap b (freq a) (u b a)) :=
  (((link_pass hm).duet w).wrap.mul ((left_tint hm.1 hu).add (right_tint hm.1 hu))).neg.add
    (moment_duet hu).wrap

theorem shear_tint (hm : Pass coin σ.fixed 0 freq) (hu : Duet cloth σ w p u) :
    Tint σ w p (fun b a => shear b (freq a) (u b a)) :=
  ((halfPass.duet w).wrap.mul ((right_tint hm hu).sub (left_tint hm hu))).add
    ((hm.duet w).mul (moment_duet hu)).wrap

end Orbit
end

/-!
# Positive angular modes

The columns are built in curve-adapted coordinates; the moving phase
contains a tilt proportional to the radial variable. We also extract
an extra ledger row (the superficially divergent part of the real
equation). With these choices the only difficult finite block is the
angular Hessian. Compare ADS `ttorus`, especially `hessian`.

Everything here is real; independently use the solver on real and
imaginary parts of the split mode.
-/

section

namespace Orbit

def U (z : Columns) := z.1.1.1
def V (z : Columns) := z.1.1.2
def χ (z : Columns) := z.1.2
def Y (z : Columns) := z.2.1
def H (z : Columns) := z.2.2

def crossDensity (b : Bool) (z : Columns) (i : Hand) := C 2 * (F b i * U z i)

def αβ (b : Bool) (i : Hand) := β b * α i

/-- Terms multiplying the state in row R. -/
def spill (r b : Bool) (m : K) (z : Columns) (i : Hand) :=
  tap b m (crossDensity b z i.rev) + shear b m (density b i.rev) * C (Y z) -
    C (χ z i) +
    drop1 b (-2) * C (αβ b i * H z i) -
    P b * (X * C ((αβ b i*m*m) * Y z)) +
    drop1 b 1 * C (flag r i * Y z)

/-- Small centrifugal coefficients. -/
def even2 (b : Bool) (i : Hand) (m : K) := cond b
  (t⁻¹ * (t⁻¹ * evenPart i 1 m)) 0
def beat (b : Bool) (i : Hand) (m : K) := cond b
  (t⁻¹ * (t⁻¹ * (oddPart i 1 m * oddPart i 1 m))) 0

def mild (b : Bool) (m : K) (z : Columns) (i : Hand) :=
  M b * (C (even2 b i m) * (C (ht b) * U z i - C (Y z) * D (F b i)) +
    C (beat b i m) * V z i)

def R (r b : Bool) (m : K) (z : Columns) (i : Hand) :=
  L b i 1 (U z i) - C ((2*β b) * Y z) * B b i 1 (F b i) +
    spill r b m z i * F b i + mild b m z i

def S (b : Bool) (m : K) (z : Columns) (i : Hand) :=
  L b i 1 (V z i) +
    M b * (C (ht b * even2 b i m) * V z i + U z i +
      (C (pitch z.2 i) - X * C ((2⁻¹*m*m*ht b) * Y z)) * F b i)

def ledger (r b : Bool) (m : K) (z : Columns) (i : Hand) :=
  note b r m (momentsOf b z) i + ht b * (χ z i - moment (crossDensity b z i.rev) -
    (m * moment (density b i.rev)) * Y z)

def op (r b : Bool) (m : K) (z : Columns) : Rows :=
  ((R r b m z, S b m z), ledger r b m z)

theorem tone_eq (b z i) :
    (momentsOf b z).1 i = tot (crossDensity b z i) :=
  (tot_scale 2 _).symm

theorem spill_f (r) {m} (hm : m ≠ 0) (z i) :
    spill r false m z i =
      (C 2 * wall (φ i.rev * U z i.rev) - C (χ z i)) +
        C (kick r m (momentsOf false z) i) * X := by
  have e : wall (crossDensity false z i.rev) = C 2 * wall (φ i.rev * U z i.rev) :=
    wall_scale 2 _
  rw [spill, tap_f hm, shear_f, mass, kick, tone_eq, P, fan_f, e]
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply, X_apply, Pi.one_apply, αβ,
    β_f, drop1, Bool.cond_false, H, Y, momentsOf]
  karith

theorem mild_f (m z i) : mild false m z i = 0 := by
  simp [mild, even2, beat, Cmul]

theorem op_f (r) {m} (hm : m ≠ 0) (z) :
    op r false m z = lead r m z := by
  simp only [op, lead]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)
  · simp only [R, L_f, B_f, F_f, mild_f, β_f, spill_f r hm, bridge, couple, extra, U, Y, χ, Pi.add_apply]
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply, Pi.zero_apply]
    karith
  · simp [S, L_f, M_f, F_f, U, V, ht, Cmul, add_assoc, show C 0 = 0 from rfl]
  · simp [ledger, ht]

variable {r : Bool} {freq : K → K} {z : Bool → K → Columns}

theorem cross_duet (h : Duet columns σ w p z) (i) :
    Duet cloth σ w p (fun b a => crossDensity b (z b a) i) :=
  (twoPass.duet w).wrap.paint ((F_duet i).peel.paint (h.fst.fst.fst.slot i))

theorem αβ_duet (i) : Duet coin σ.fixed w 0 (fun b _ => αβ b i) :=
  β_duet.mul ((αPass i).duet w)

theorem spill_tint (hm : (belt (range r)).test σ.fixed freq)
    (h : Duet columns σ w p z) (i) :
    Tint σ w p (fun b a => spill r b (freq a) (z b a) i) :=
  let rose := h.snd.fst
  let m := hm.1.duet w
  let p₁ := tap_tint hm (cross_duet h i.rev)
  let p₂ := (shear_tint hm.1.twice (density_duet i.rev)).mul rose.wrap
  let p₃ := (Pass.scalar two_price.price.neg).subtractExp.mul
    ((αβ_duet i).mul (h.snd.snd.slot i)).wrap
  let p₄ := P_tint.mul ((xcoat.tint w).mul ((((αβ_duet i).mul m.twice).mul m).mul rose).wrap)
  let p₅ := (Pass.scalar Price.one).subtractExp.mul (((flag_pass r i).duet w).mul rose).wrap
  ((((p₁.add p₂).sub (h.fst.snd.slot i).wrap).add p₃).sub p₄).add p₅

private theorem small_duet {f} (h : Pass coin σ (v+v) f) :
    Duet coin σ w 0 (fun b a => cond b (t⁻¹ * (t⁻¹ * f a)) 0) :=
  Pass.begin wpos.le (((Pass.scalar tprice.low.inv).mul
    ((Pass.scalar tprice.low.inv).mul h)).lower (by unfold v w; karith))

theorem even_duet (hm : Pass coin σ.fixed 0 freq) (i) :
    Duet coin σ.fixed w 0 (fun b a => even2 b i (freq a)) :=
  small_duet (hm.evenPitch i le_rfl)

theorem beat_duet (hm : Pass coin σ.fixed 0 freq) (i) :
    Duet coin σ.fixed w 0 (fun b a => beat b i (freq a)) :=
  small_duet ((hm.twice.pitch i le_rfl).mul (hm.pitch i le_rfl))

theorem mild_duet (hm : Pass coin σ.fixed 0 freq)
    (h : Duet columns σ w p z) (i) :
    Duet cloth σ w p (fun b a => mild b (freq a) (z b a) i) :=
  let f := (ht_duet.wrap.paint (h.fst.fst.fst.slot i)).sub
    (h.snd.fst.wrap.stain (F_duet i).deriv)
  M_tint.paint (((even_duet hm i).wrap.paint f).add
    ((beat_duet hm i).wrap.paint (h.fst.fst.snd.slot i)))

theorem R_duet (hm : (belt (range r)).test σ.fixed freq)
    (h : Duet columns σ w p z) (i) :
    Duet cloth σ w p (fun b a => R r b (freq a) (z b a) i) :=
  let n := ((twoPass.duet w).mul β_duet).mul h.snd.fst
  let j := n.wrap.stain ((F_duet i).bareOp i le_rfl)
  ((((h.fst.fst.fst.slot i).act i le_rfl).sub j).add
    ((spill_tint hm h i).stain (F_duet i))).add (mild_duet hm.1 h i)

theorem S_duet (hm : Pass coin σ.fixed 0 freq)
    (h : Duet columns σ w p z) (i) :
    Duet cloth σ w p (fun b a => S b (freq a) (z b a) i) :=
  let m := hm.duet w
  let rope := (((halfPass.duet w).mul m.twice.twice).mul m.twice).mul ht_duet
  let heel := ((halfPass.duet w).mul (h.snd.snd.slot i)).sub h.snd.fst
  let f := heel.wrap.sub ((xcoat.tint w).mul (rope.mul h.snd.fst).wrap)
  let y := h.fst.fst.snd.slot i
  let v₁ := (ht_duet.mul (even_duet hm i)).wrap.paint y
  (y.act i le_rfl).add (M_tint.paint
    ((v₁.add (h.fst.fst.fst.slot i)).add (f.stain (F_duet i))))

theorem ledger_duet (hm : (belt (range r)).test σ.fixed freq)
    (h : Duet columns σ w p z) (i) :
    Duet coin σ w p (fun b a => ledger r b (freq a) (z b a) i) := by
  have x := cross_duet h i.rev
  have y := h.snd.fst
  have h₁ := (((link_pass hm).duet w).mul x.total).neg
  have h₂ := ((halfPass.duet w).sub (αβ_duet i)).mul y
  have h₃ := (αβ_duet i).mul (h.snd.snd.slot i)
  have h₄ := ((flag_pass r i).duet w).mul y
  have h₅ := ((hm.1.twice.duet w).mul (moment_duet (density_duet i.rev))).mul y
  simp only [ledger, note, tone_eq]
  exact (((h₁.add h₂).add h₃).add h₄).add
    (ht_duet.mul (((h.fst.snd.slot i).sub (moment_duet x)).sub h₅))

theorem op_duet (hm : (belt (range r)).test σ.fixed freq)
    (h : Duet columns σ w p z) :
    Duet rows σ w p (fun b a => op r b (freq a) (z b a)) :=
  .pair (.pair (.pi (R_duet hm h)) (.pi (S_duet hm.1 h))) (.pi (ledger_duet hm h))

@[no_expose] def solver (r) := adjust (op r true) (inverse r)

theorem steady (r) :
    Steady columns rows (belt (range r)) (op r true) (solver r) := by
  have g := lead_steady r
  have h : Steady columns rows (belt (range r)) (op r false) (inverse r) :=
    ⟨fun hm y hy => (op_f r (lower hm.2).ne_zero _).trans (g.solves hm y hy), g.pass⟩
  exact h.adjusted wpos (fun hm hf => op_duet hm (hf.duet _))

/-! ## Change back to physical columns -/

def shaft (i : Hand) (m : K) := m⁻¹ * Round.wind i

theorem odd_shaft (i) {m} (hm : m ≠ 0) : oddPart i 1 m * shaft i m = α i := by
  simp [oddPart, step, shaft]
  field_simp [(Round.wind_pos i).ne']

theorem even_shaft (i) {m} (hm : m ≠ 0) :
    evenPart i 1 m * shaft i m = 2⁻¹ * oddPart i 1 m := by
  simp [evenPart, step, shaft]
  field_simp [(Round.wind_pos i).ne']

theorem sweep (i) {m} (hm : m ≠ 0) :
    2*coef true i 1 * shaft i m * t^3 * m^2 = oddPart i 1 m := by
  simp only [coef, Q, Bool.cond_true, oddPart, step, shaft, α, Nat.cast_one, one_mul]
  rw [← Round.radius_square, ℓZ_eq, t]
  field_simp [(Round.kap_pos i).ne', (Round.wind_pos i).ne',
    show τZ ≠ 0 from (mon_pos _).ne']

def plusCol (z : Columns) (i : Hand) :=
  U z i - C (t⁻¹ * Y z) * D (F true i)

def minusCol (m : K) (z : Columns) (i : Hand) :=
  C (t⁻¹ * oddPart i 1 m) * V z i +
    C (shaft i m) * (C (H z i) * F true i -
      C ((t*m*m)*Y z) * (X * F true i))

def applyMix (m : K) (u v : PairProfile) (i : Hand) :=
  C t * L true i 1 (u i) + M true *
    (C (evenPart i 1 m) * u i + C (oddPart i 1 m) * v i)

def plusRow (m : K) (u v : PairProfile) (i : Hand) :=
  applyMix m u v i + J m (C 2 * (F true i.rev * u i.rev)) * F true i

section
variable {c : Columns}

theorem minus_eq {m} (hm : m ≠ 0) (h : columns.nice c) (i) :
    applyMix m (minusCol m c) (plusCol c) i =
      C (oddPart i 1 m) * S true m c i := by
  have v : Fleet (V c i) := h.1.1.2 i
  have f := F_fleet true i
  rw [applyMix, minusCol, plusCol, S,
    L_add _ _ le_rfl (v.scaled _) (((f.scaled _).sub (f.weight.scaled _)).scaled _),
    L_scale _ _ le_rfl v,
    L_scale _ _ le_rfl ((f.scaled _).sub (f.weight.scaled _)),
    L_sub _ _ le_rfl (f.scaled _) (f.weight.scaled _),
    L_scale _ _ le_rfl f,
    L_scale _ _ le_rfl f.weight,
    L_weight _ _ _ f, state_eq]
  funext x
  have e := even_shaft i hm
  have g := sweep i hm
  have a := inv_mul_cancel₀ tn
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, C_apply, X_apply,
    ht_t, pitch, Y, H, even2, Bool.cond_true]
  grobner

theorem J_plus {m} (hm : ExactPrice 0 m) (c i x) :
    J m (C 2 * (F true i * plusCol c i)) x =
      -(link m * tot (crossDensity true c i)) +
      t * (tap true m (crossDensity true c i) x - moment (crossDensity true c i)) +
      Y c * ((2⁻¹ - past (density true i) x) +
        t * (shear true m (density true i) x - m * moment (density true i))) := by
  have e : C 2 * (F true i * plusCol c i) =
      crossDensity true c i - C (t⁻¹ * Y c) * D (density true i) := by
    rw [density_D, crossDensity, plusCol]
    ring
  rw [e, J_sub, J_C, Pi.sub_apply, Pi.mul_apply, C_apply,
    J_D hm (density_fleet _ _), mass, J_eq]
  have a := inv_mul_cancel₀ tn
  grobner

theorem plus_eq {m} (hm : ExactPrice 0 m) (r) (h : columns.nice c) (i) :
    plusRow m (plusCol c) (minusCol m c) i +
        C (flag r i * Y c) * fan true 1 * F true i =
      C t * R r true m c i + C (ledger r true m c i) * F true i := by
  have u : Fleet (U c i) := h.1.1.1 i
  have f := (F_fleet true i).deriv
  funext x
  rw [plusRow, applyMix, Pi.add_apply, Pi.add_apply,
    show (J _ _ * F true i) x = _ from congrArg (· * F true i x) (J_plus hm c i.rev x)]
  rw [minusCol, plusCol, L_sub _ _ le_rfl u (f.scaled _),
      L_scale _ _ le_rfl f, L_DF, R, ledger, note, tone_eq, spill, mild]
  simp only [M, P, fan, ht_t, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply, X_apply,
    αβ, momentsOf, Y, H, beat, even2, Bool.cond_true]
  have e := odd_shaft i hm.low.ne_zero
  have a := inv_mul_cancel₀ tn
  grobner

end

def prepare (m : K) (y : Two) : Rows :=
  ((fun i => C t⁻¹ * y.1 i, fun i => C (oddPart i 1 m)⁻¹ * y.2 i), 0)

def release (m : K) (c : Columns) : Two := (plusCol c, minusCol m c)

def invert (r : Bool) (m : K) (y : Two) :=
  release m (solver r m (prepare m y))

theorem prepare_pass (hm : (belt (range r)).test σ.fixed freq)
    {y} (h : Pass comb σ p y) :
    Pass rows σ (p-v) (fun a => prepare (freq a) (y a)) := by
  refine .pair (.pair (.pi (fun i => ?_)) (.pi (fun i => ?_))) .zero
  · exact ((Pass.scalar tprice.low.inv).wrap.paint (h.fst.slot i)).lower (by karith [vw, tau_pos])
  · exact (((hm.1.pitch i le_rfl).inv
      (fun _ ha => odd_low i le_rfl (lower (hm.2 _ ha)))).wrap.paint
        (h.snd.slot i)).lower (by karith)

theorem release_pass (hm : (belt (range r)).test σ.fixed freq)
    {c} (h : Pass columns σ p c) :
    Pass comb σ (p-v) (fun a => release (freq a) (c a)) := by
  refine .pair (.pi (fun i => ?_)) (.pi (fun i => ?_))
  · have g := (Pass.scalar tprice.low.inv).mul h.snd.fst
    exact ((h.fst.fst.fst.slot i).lower (by karith [vpos])).sub
      ((g.applyTo ((F_duet i).play true).deriv).lower (by karith [vw, tau_pos]))
  · have m := hm.1
    have time := (ht_duet (σ := σ.fixed.fixed)).play true
    have y := ((time.kmul m.twice).kmul m).kmul h.snd.fst
    have f := (F_duet (σ := σ) i).play true
    have d := ((h.snd.snd.slot i).applyTo f).sub (y.applyTo f.weight)
    have a := (reciprocal_pass hm).twice.mul (Pass.scalar (wind_price i).price)
    have b := (Pass.scalar tprice.low.inv).mul (m.pitch i le_rfl)
    exact ((b.wrap.paint (h.fst.fst.snd.slot i)).lower (by karith [vw, tau_pos, vpos])).add
      ((a.wrap.paint d).lower (by karith))

theorem invert_gain (r) : Gain comb comb (belt (range r)) (-(v+v)) (invert r) := by
  intro σ m p y hm h
  exact (release_pass hm ((steady r).pass hm (prepare_pass hm h))).lower (by karith)

theorem invert_solves {m y} (hm : (belt (range r)).ok m) (hy : comb.nice y) :
    ∃ p : K, ∀ i,
      let u := (invert r m y).1
      let z := (invert r m y).2
      plusRow m u z i =
        y.1 i + C (flag r i * p) * fan true 1 * F true i ∧
      applyMix m z u i = y.2 i := by
  let c := solver r m (prepare m y)
  obtain ⟨_, py⟩ := comb.finite hy
  have g := (prepare_pass ((belt (range r)).holds tip.fixed hm) (.hold hy py)).nice tip_zero
  have h : columns.nice c := (steady r).nice hm g
  have e : op r true m c = prepare m y := (steady r).solves hm _ g
  have low := lower hm.2
  refine ⟨-Y c, fun i => ⟨?_, ?_⟩⟩
  · change plusRow m (plusCol c) (minusCol m c) i = _
    have a : R r true m c i = C t⁻¹ * y.1 i :=
      congrFun (congrArg Prod.fst (congrArg Prod.fst e)) i
    have b : ledger r true m c i = 0 := congrFun (congrArg Prod.snd e) i
    rw [eq_sub_of_add_eq (plus_eq ⟨hm.1, low⟩ r h i), a, b]
    funext x
    simp [mul_inv_cancel_left₀ tn, sub_eq_add_neg]
  · change applyMix m (minusCol m c) (plusCol c) i = _
    have a : S true m c i = C (oddPart i 1 m)⁻¹ * y.2 i :=
      congrFun (congrArg Prod.snd (congrArg Prod.fst e)) i
    rw [minus_eq low.ne_zero h, a]
    funext x
    simp [mul_inv_cancel_left₀ (odd_low i le_rfl low).ne_zero]

end Orbit
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
