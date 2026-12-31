module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pocket frames, bending and rendering

## Constructing the pocket frames

Proof of the Lorentz frame and heading facts (`MeridianTheory` and `OrthoTheory`).
Quantitative Gram-Schmidt and some further matrix algebra.

* Project out the successive normalized vectors. Track both the
  residual columns and their Gram matrix; the Gram estimates are
  particularly clean since each stage uses an orthogonal projection.
* Pass from timelike to null directions by a two-plane calculation at zero
  pitch, then allow a tilt into the axial direction. The normalization of
  the pitch and leading component here is why the coordinate order
  in the orthogonalization matters.
* The safety margins for normalizing also give arc properties: the
  arguments of square roots stay in a very safe disc range and all
  denominators remain invertible there.

## Reading pocket coordinates and meridian geometry

Proof of `Locate`:
* The trial reader recovers chart coordinates up to deck. The clipping
  in each trial ensures valid (moderate) results even when the inverse chart
  renderer has no guarantee. We compare trials on the real side; it doesn't
  matter if nearly tied errors lead to ambiguous choices of deck translate.
* Render the pocket metric and bending via small-scale derivatives.
* Verify the bend properties, using annulus convexity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Shore ZoomCalc.ZMove ZoomCalc.ZRead KArith

section
open Ultra ZoomCalc Matrix Meridian

namespace Plumb

attribute [local irreducible] pair ez projZ stripZ normT et stripTZ Meridian.unit ey ex
  ortho time yaw forward counter frame heading mink stdFrame stdHeading stdRay nullGram

variable [Zoom] {g : Mat K}

local notation "I" => Fin 4

/-! ## Elementary tools -/

lemma pair_sym (h : Close g) (u v) : pair g u v = pair g v u := by
  unfold pair
  rw [dotProduct_mulVec, ← mulVec_transpose, h.symm, dotProduct_comm]

lemma pa {u v w} : pair g (u + v) w = pair g u w + pair g v w := by
  unfold pair; exact add_dotProduct ..

lemma ps {u v w} : pair g (u - v) w = pair g u w - pair g v w := by
  unfold pair; exact sub_dotProduct ..

lemma pm {u v} {a : K} : pair g (a • u) v = a * pair g u v := by
  unfold pair; exact smul_dotProduct ..

lemma pa' {u v w} : pair g u (v + w) = pair g u v + pair g u w := by
  unfold pair; rw [mulVec_add, dotProduct_add]

lemma ps' {u v w} : pair g u (v - w) = pair g u v - pair g u w := by
  unfold pair; rw [mulVec_sub, dotProduct_sub]

lemma pm' {u v} {a : K} : pair g u (a • v) = a * pair g u v := by
  unfold pair; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma entry (M : Mat K) (i j) :
    (Mᵀ * g * M) i j = pair g (M.col i) (M.col j) := by
  unfold pair; rw [mul_assoc]; rfl

def E (i : I) : Vec K := Pi.single i 1

lemma e_id (i j) : E i j = (1 : Mat K) j i := by
  rw [E, Pi.single_apply, Matrix.one_apply]

lemma e_bd (i j) : |E i j| ≤ 1 := by
  rw [E, Pi.single_apply]
  split
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

lemma pair_E {i v} : pair g (E i) v = (g *ᵥ v) i := by
  rw [pair, E, single_dotProduct, one_mul]

lemma pair_EE {i j} : pair g (E i) (E j) = g i j := by
  rw [pair_E]
  change g i ⬝ᵥ E j = _
  rw [E, dotProduct_single, mul_one]

def s (i : I) : K := if i = 0 then -1 else 1

lemma ss (i) : s i * s i = 1 := by
  unfold s
  split
  · rw [neg_mul_neg, mul_one]
  · rw [mul_one]

lemma abs_s (i) : |s i| = 1 := by
  unfold s
  split
  · rw [abs_neg, abs_one]
  · rw [abs_one]

lemma s_bd (i) : |s i| ≤ 1 := (abs_s i).le

lemma mink_diag (i j) : mink i j = if i = j then s i else 0 := by
  unfold mink
  fin_cases i <;> fin_cases j <;> rfl

lemma mink_off {i j} (ne : i ≠ j) : (mink : Mat K) i j = 0 := by
  rw [mink_diag, ite_eq_right ne]

lemma mink_bd (i j) : |(mink : Mat K) i j| ≤ 1 := by
  rw [mink_diag]; split
  · exact s_bd i
  · rw [abs_zero]; exact zero_le_one

/-! Absolute errors -/

lemma ba {x y a b : K} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le ..).trans (add_le_add hx hy)

lemma bn {x a : K} (hx : |x| ≤ a) : |-x| ≤ a := by
  rwa [abs_neg]

lemma bm {x y a b : K} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma plus {x y a b : K} (hx : |x - y| ≤ a) (hy : |y| ≤ b) :
    |x| ≤ a + b := by
  simpa only [sub_add_cancel] using ba hx hy

lemma one_bd : |(1:K)| ≤ 1 := (abs_one).le

lemma by_two {x : K} (hx : |x| ≤ 2) : Price 0 x :=
  (Price.ofNat 2).of_abs_le (hx.trans (le_abs_self _))

/-- Good for prices, roots and division. -/
def Safe (x : K) := |x - 1| ≤ 0.01

lemma Safe.pos {x} (h : Safe x) : 0 < x := by
  karith [abs_le.mp h]

lemma Safe.exactPrice {x} (h : Safe x) : ExactPrice 0 x := by
  refine ⟨by_two ((plus h one_bd).trans (by karith)), ?_⟩
  refine (ExactPrice.real (c := 0.5) (by karith)).low.of_abs_le ?_
  unfold Safe at h
  kshore [h]

lemma sqroot {x} (h : Safe x) : (root x)^2 = x :=
  K.sq_sqrt h.pos.le

lemma root_bd {x l u} (h : Safe x) (h₁ : 0 ≤ l) (h₂ : 0 ≤ u)
    (hl : l^2 ≤ x) (hu : x ≤ u^2) : l ≤ root x ∧ root x ≤ u := by
  have hn : 0 ≤ root x := K.sqrt_nonneg x
  rw [← sq_le_sq₀ h₁ hn, ← sq_le_sq₀ hn h₂, sqroot h]
  exact ⟨hl,hu⟩

/-- Stronger numerical bound at Gram-Schmidt pivots. -/
def Pivot (x : K) := |x - 1| ≤ 0.00021

lemma Pivot.safe {x} (h : Pivot x) : Safe x := le_trans h (by karith)

lemma Pivot.small {x} (h : Pivot x) : |root x - 1| ≤ 0.00011 := by
  have e := abs_le.mp h
  have r := root_bd (l := 0.99989) (u := 1.00011) h.safe
    (by karith) (by karith) (by karith [e]) (by karith [e])
  exact abs_le.mpr ⟨by karith [r], by karith [r]⟩

lemma Pivot.root_safe {x} (h : Pivot x) : Safe (root x) :=
  h.small.trans (by karith)

lemma Pivot.inv {x} (h : Pivot x) : |(root x)⁻¹ - 1| ≤ 0.00012 := by
  have p := h.root_safe.pos
  have e := abs_le.mp h.small
  have l : 0.99988 ≤ (root x)⁻¹ := (le_inv_comm₀ (by karith) p).mpr (by karith [e])
  have u : (root x)⁻¹ ≤ 1.00012 := (inv_le_comm₀ p (by karith)).mpr (by karith [e])
  exact abs_le.mpr ⟨by karith [l], by karith [u]⟩

/-! ## Gram-Schmidt -/

def slot : I → ℕ := ![1,0,3,2]

omit [Zoom] in
lemma slot_lt (i) : slot i < 4 := by decide +revert

omit [Zoom] in
lemma slot_inj {i j} : slot i = slot j → i = j := by decide +revert

omit [Zoom] in
lemma slot_split {k i n} (hk : slot k = n) (hi : slot i < n + 1) :
    slot i < n ∨ i = k := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
  · exact .inl h
  · exact .inr (slot_inj (h.trans hk.symm))

def F (g : Mat K) : I → Vec K := (ortho g).col

lemma f₁ : F g 1 = ez g := by unfold F ortho; rfl
lemma f₀ : F g 0 = et g := by unfold F ortho; rfl
lemma f₃ : F g 3 = ey g := by unfold F ortho; rfl
lemma f₂ : F g 2 = ex g := by unfold F ortho; rfl

structure Stage (g : Mat K) (n : ℕ) (L : I → Vec K) : Prop where
  close : Close g
  -- Unprocessed columns (residual after previous projections)
  proj {i j} : n ≤ slot i → n ≤ slot j →
    pair g (L i) (L j) = pair g (E i) (L j)
  gram {i j} : n ≤ slot i → n ≤ slot j →
    |pair g (L i) (L j) - mink i j| ≤ 0.0002 + (n : K) * 1e-6
  diff {i} : n ≤ slot i → ∀ a, |L i a - E i a| ≤ (n : K) * 0.00022
  -- Final columns so far
  orth {i j} : slot i < n → n ≤ slot j →
    pair g (F g i) (L j) = 0
  basis {i j} : slot i < n → slot j < n →
    pair g (F g i) (F g j) = mink i j
  bound {i} : slot i < n → ∀ a, |F g i a - E i a| ≤ 0.0008

lemma stage0 (h : Close g) : Stage g 0 E where
  close := h
  proj _ _ := rfl
  gram {i j} _ _ := by
    rw [pair_EE]
    exact (h.bound i j).trans (by karith)
  diff _ _ := by rw [sub_self, abs_zero]; karith
  orth hi := (Nat.not_lt_zero _ hi).elim
  basis hi := (Nat.not_lt_zero _ hi).elim
  bound hi := (Nat.not_lt_zero _ hi).elim

namespace Stage

variable {n : ℕ} {L : I → Vec K} {k : I}

lemma cast_le (hk : n ≤ slot k) : (n : K) ≤ 3 := by
  have le : n ≤ 3 := hk.trans (Nat.le_of_lt_succ (slot_lt k))
  exact (Nat.cast_le (α := K) |>.mpr le).trans (by karith)

lemma pivot (h : Stage g n L) (hk : n ≤ slot k) :
    Pivot (s k * pair g (L k) (L k)) := by
  have e := h.gram hk hk
  rw [mink_diag, ite_eq_left rfl] at e
  have b := bm (s_bd k) e
  rw [mul_sub, ss] at b
  exact b.trans (by karith [cast_le hk])

/-- The residual column after removing the component along k. -/
def strip (g : Mat K) (k : I) (L : I → Vec K) (j : I) : Vec K :=
  L j - (s k * (g *ᵥ F g k) j) • F g k

structure Ready (g : Mat K) (n) (L : I → Vec K) (k : I) : Prop where
  self : pair g (F g k) (F g k) = s k
  cross {i} : slot i < n → pair g (F g i) (F g k) = 0
  bound (a) : |F g k a - E k a| ≤ 0.0008
  proj {j} : n < slot j → pair g (L j) (F g k) = (g *ᵥ F g k) j
  small {j} : n < slot j → |(g *ᵥ F g k) j| ≤ 0.000211

lemma ready (h : Stage g n L) (hk : slot k = n) {x : K}
    (hx : x = s k * pair g (L k) (L k))
    (f : F g k = (root x)⁻¹ • L k) :
    Ready g n L k := by
  have sk := hk.ge
  have p : Pivot x := hx.symm ▸ h.pivot sk
  have b : |(root x)⁻¹| ≤ 0.00012 + 1 := plus p.inv one_bd
  have proj {j} (hj : n < slot j) : pair g (L j) (F g k) = (g *ᵥ F g k) j := by
    rw [← pair_E, f, pm', pm', h.proj hj.le sk]
  refine ⟨?_, ?_, ?_, proj, ?_⟩
  · rw [f, pm, pm']
    have e : pair g (L k) (L k) = (root x)^2 * s k := by
      rw [sqroot p.safe, hx]
      karith [ss k * pair g (L k) (L k)]
    have r := inv_mul_cancel₀ p.root_safe.pos.ne'
    rw [e, sq, mul_assoc, ← mul_assoc (root x)⁻¹ (root x), r, one_mul,
      ← mul_assoc, r, one_mul]
  · intro i hi
    rw [f, pm', h.orth hi sk, mul_zero]
  · intro a
    rw [f, Pi.smul_apply, smul_eq_mul,
      show (root x)⁻¹ * L k a - E k a =
        (root x)⁻¹ * (L k a - E k a) + ((root x)⁻¹ - 1) * E k a by karith]
    exact (ba (bm b (h.diff sk a)) (bm p.inv (e_bd k a))).trans (by karith [cast_le sk])
  · intro j hj
    rw [← proj hj, f, pm']
    have e := h.gram hj.le sk
    rw [mink_off ((hk.trans_lt hj).ne' ∘ congrArg slot), sub_zero] at e
    exact (bm b e).trans (by karith [cast_le sk])

lemma step (h : Stage g n L) (hk : slot k = n) (f : Ready g n L k) :
    Stage g (n+1) (strip g k L) := by
  have orth {j} (hj : n < slot j) : pair g (F g k) (strip g k L j) = 0 := by
    rw [strip, ps', pm', f.self, pair_sym h.close, f.proj hj]
    karith [ss k * (g *ᵥ F g k) j]
  have update {i j} (hi : n < slot i) (hj : n < slot j) :
      pair g (strip g k L i) (strip g k L j) =
        pair g (L i) (L j) - s k * (g *ᵥ F g k) j * (g *ᵥ F g k) i := by
    rw [strip, ps, pm, orth hj, mul_zero, sub_zero, strip, ps', pm', f.proj hi]
  refine ⟨h.close, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [update hi hj, strip, ps', pm', ← h.proj (Nat.le_of_lt hi) (Nat.le_of_lt hj), pair_E]
  · intro i j hi hj
    rw [update hi hj, sub_right_comm, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]
    exact (ba (h.gram (Nat.le_of_lt hi) (Nat.le_of_lt hj))
      (bn (bm (bm (s_bd k) (f.small hj)) (f.small hi)))).trans (by karith)
  · intro i hi a
    rw [strip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_right_comm, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]
    exact (ba (h.diff (Nat.le_of_lt hi) a)
      (bn (bm (bm (s_bd k) (f.small hi)) (plus (f.bound a) (e_bd k a))))).trans (by karith)
  · intro i j hi hj
    rcases slot_split hk hi with hi|rfl
    · rw [strip, ps', pm', h.orth hi (Nat.le_of_lt hj), f.cross hi, mul_zero, sub_zero]
    · exact orth hj
  · intro i j hi hj
    have ne {i} (hi : slot i < n) : i ≠ k := fun e => hi.ne ((congrArg slot e).trans hk)
    rcases slot_split hk hi with hi|ei <;> rcases slot_split hk hj with hj|ej
    · exact h.basis hi hj
    · rw [ej, mink_off (ne hi)]
      exact f.cross hi
    · rw [ei, mink_off (ne hj).symm, pair_sym h.close]
      exact f.cross hj
    · rw [ei, ej, mink_diag, ite_eq_left rfl]
      exact f.self
  · intro i hi
    rcases slot_split hk hi with hi|rfl
    · exact h.bound hi
    · exact f.bound

end Stage

/-! ### The four pivots -/

lemma enZ : g 1 1 = s 1 * pair g (E 1) (E 1) := by
  rw [pair_EE, show s 1 = 1 from rfl, one_mul]

lemma pivZ (h : Close g) : Pivot (g 1 1) := by
  rw [enZ (g := g)]
  exact (stage0 h).pivot le_rfl

lemma readyZ (h : Close g) : Stage.Ready g 0 E 1 :=
  (stage0 h).ready rfl enZ (by rw [f₁, ez, E])

lemma stage1 (h : Close g) : Stage g 1 (stripZ g) := by
  have e : stripZ g = Stage.strip g 1 E := by
    funext j
    rw [stripZ, Stage.strip, projZ, E, f₁, show s 1 = 1 from rfl, one_mul]
  rw [e]
  exact (stage0 h).step rfl (readyZ h)

lemma proj_bd (h : Close g) : |projZ g 0| ≤ 0.000211 := by
  rw [projZ, ← f₁]
  exact (readyZ h).small (by decide)

lemma enT :
    -pair g (stripZ g 0) (stripZ g 0) = s 0 * pair g (stripZ g 0) (stripZ g 0) :=
  (neg_one_mul _).symm

lemma pivT (h : Close g) : Pivot (-pair g (stripZ g 0) (stripZ g 0)) := by
  rw [enT]
  exact (stage1 h).pivot le_rfl

lemma nSafe (h : Close g) : Safe (normT g) := by
  rw [normT]; exact (pivT h).root_safe

lemma stage2 (h : Close g) : Stage g 2 (stripTZ g) := by
  have e : stripTZ g = Stage.strip g 0 (stripZ g) := by
    funext j
    rw [stripTZ, Stage.strip, f₀, show s 0 = -1 from rfl, neg_one_mul, neg_smul, sub_neg_eq_add]
  rw [e]
  have r := stage1 h
  exact r.step rfl (r.ready rfl enT (by rw [f₀, et, normT]))

def tailY {R : Type} [Field R] [Roots R] (g : Mat R) (j : Fin 4) : Vec R :=
  stripTZ g j - (g *ᵥ ey g) j • ey g

omit [Zoom] in
lemma ex_tail {R : Type} [Field R] [Roots R] (g : Mat R) :
    ex g = Meridian.unit g (tailY g 2) := by
  rw [ex, tailY]

lemma pivY (h : Close g) : Pivot (pair g (stripTZ g 3) (stripTZ g 3)) := by
  have p := (stage2 h).pivot (k := 3) le_rfl
  rwa [show s 3 = 1 from rfl, one_mul] at p

lemma stage3 (h : Close g) : Stage g 3 (tailY g) := by
  have e : tailY g = Stage.strip g 3 (stripTZ g) := by
    funext j
    rw [tailY, Stage.strip, f₃, show s 3 = 1 from rfl, one_mul]
  rw [e]
  have r := stage2 h
  exact r.step rfl (r.ready rfl (one_mul _).symm (by rw [f₃, ey, Meridian.unit]))

lemma pivX (h : Close g) : Pivot (pair g (tailY g 2) (tailY g 2)) := by
  have p := (stage3 h).pivot (k := 2) le_rfl
  rwa [show s 2 = 1 from rfl, one_mul] at p

lemma stage4 (h : Close g) : Stage g 4 (Stage.strip g 2 (tailY g)) := by
  have r := stage3 h
  exact r.step rfl (r.ready rfl (one_mul _).symm (by rw [f₂, ex_tail, Meridian.unit]))

lemma gram (h : Close g) (i j) : pair g (F g i) (F g j) = mink i j :=
  (stage4 h).basis (slot_lt _) (slot_lt _)

lemma f_bound (h : Close g) (i a) : |F g i a - E i a| ≤ 0.0008 :=
  (stage4 h).bound (slot_lt _) _

lemma ez_zero {a} (ha : a ≠ 1) : ez g a = 0 := by
  rw [ez, Pi.smul_apply, Pi.single_apply, ite_eq_right ha, smul_zero]

lemma strip_zero {a j} (ha : a ≠ 1) (hj : a ≠ j) : stripZ g j a = 0 := by
  rw [stripZ, Pi.sub_apply, Pi.single_apply, ite_eq_right hj, Pi.smul_apply, ez_zero ha, smul_zero,
      sub_zero]

lemma et_zero {a} (ha : a ≠ 1) (hb : a ≠ 0) : et g a = 0 := by
  rw [et, Pi.smul_apply, strip_zero ha hb, smul_zero]

lemma ey_zero : ey g 2 = 0 := by
  rw [ey, Meridian.unit, Pi.smul_apply, stripTZ, Pi.add_apply, Pi.smul_apply,
      et_zero, strip_zero, smul_zero, add_zero, smul_zero]
  all_goals decide

lemma ortho_ok (h : Close g) : IsOrtho g where
  basis := Matrix.ext fun i j => (entry _ i j).trans (gram h i j)
  bound i j := by
    rw [← e_id]
    exact (f_bound h j i).trans (by karith)
  et_x := by
    change F g 0 2 = 0
    rw [f₀]; exact et_zero (by decide) (by decide)
  et_y := by
    change F g 0 3 = 0
    rw [f₀]; exact et_zero (by decide) (by decide)
  ez i hi := by
    change F g 1 i = 0
    rw [f₁]; exact ez_zero hi
  ey := by
    change F g 3 2 = 0
    rw [f₃]; exact ey_zero

/-! ## Tilting the meridian -/

variable {n : Bool} {q : K}

lemma zeroPitch : |(0:K)| ≤ 1e-4 := by rw [abs_zero]; karith

lemma sign_bd (n) : |(sign n : K)| ≤ 1 := by
  unfold sign; split
  · exact bn one_bd
  · exact one_bd

lemma sign_sq (n) : (sign n : K)^2 = 1 := by
  unfold sign; split <;> karith

lemma sign_not (n) : (sign (!n) : K) = -sign n := by
  cases n
  · rfl
  · exact (neg_neg 1).symm

/-- Compare products from separate error bounds. -/
lemma compare_mul {x x' y y' a b c d : K}
    (hx : |x - x'| ≤ a) (hx' : |x'| ≤ c)
    (hy : |y - y'| ≤ b) (hy' : |y'| ≤ d) :
    |x * y - x' * y'| ≤ a * d + (a+c) * b := by
  rw [show x * y - x' * y' = (x - x') * y' + x * (y - y') by karith]
  exact ba (bm hx hy') (bm (plus hx hx') hy)

lemma time_bd (h : Close g) (hq : |q| ≤ 1e-4) : |time g q - 1| ≤ 0.00013 := by
  have b : |1 - q * projZ g 0 - 1| ≤ 1e-4 * 0.000211 := by
    rw [sub_right_comm, sub_self, zero_sub]
    exact bn (bm hq (proj_bd h))
  have e := compare_mul b one_bd (pivT h).inv one_bd
  rw [one_mul] at e
  rw [time, normT, div_eq_mul_inv]
  exact e.trans (by karith)

lemma yaw_arg (h : Close g) (hq : |q| ≤ 1e-4) :
    |time g q^2 - q^2 - 1| ≤ 0.00027 := by
  have t := time_bd h hq
  have e := compare_mul t one_bd t one_bd
  rw [one_mul] at e
  rw [sq, sq, sub_right_comm, sub_eq_add_neg]
  exact (ba e (bn (bm hq hq))).trans (by karith)

lemma yaw_safe (h : Close g) (hq : |q| ≤ 1e-4) : Safe (time g q^2 - q^2) :=
  (yaw_arg h hq).trans (by karith)

lemma yaw_bd (h : Close g) (n) (hq : |q| ≤ 1e-4) :
    |yaw g n q - sign n| ≤ 0.00015 := by
  have b := abs_le.mp (yaw_arg h hq)
  have r := root_bd (l := 0.99985) (u := 1.00015) (yaw_safe h hq)
    (by karith) (by karith) (by karith [b]) (by karith [b])
  have e : |root (time g q^2 - q^2) - 1| ≤ 0.00015 :=
    abs_le.mpr ⟨by karith [r], by karith [r]⟩
  have y := bm (sign_bd n) e
  rw [mul_sub, mul_one, one_mul] at y
  rw [yaw]
  exact y

lemma forward_F : forward g n q =
    time g q • F g 0 - q • F g 1 + yaw g n q • F g 3 := by
  rw [f₀, f₁, f₃, forward]

lemma ray_bd (n) (i) : |(stdRay n i : K)| ≤ 1 := by
  unfold stdRay
  have z : |(0:K)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  fin_cases i
  · exact one_bd
  · exact z
  · exact z
  · exact sign_bd n

lemma ray_eq (n) (i) : stdRay n i = E 0 i + sign n * E 3 i := by
  unfold stdRay E
  have z (x : K) : x = x + sign n * 0 := by rw [mul_zero, add_zero]
  fin_cases i
  · exact z 1
  · exact z 0
  · exact z 0
  · change (sign n : K) = 0 + sign n * 1
    rw [zero_add, mul_one]

lemma forward_bd (h : Close g) (n) (hq : |q| ≤ 1e-4) (i) :
    |forward g n q i - stdRay n i| ≤ 0.0021 := by
  have t := compare_mul (time_bd h hq) one_bd (f_bound h 0 i) (e_bd 0 i)
  have z := bm hq (plus (f_bound h 1 i) (e_bd 1 i))
  have y := compare_mul (yaw_bd h n hq) (sign_bd n) (f_bound h 3 i) (e_bd 3 i)
  rw [one_mul] at t
  have k := ba (ba t (bn z)) y
  rw [forward_F, ray_eq, Pi.add_apply, Pi.sub_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [add_sub_add_comm, sub_right_comm, sub_eq_add_neg]
  exact k.trans (by karith)

lemma standard (n i) :
    (stdHeading n i : K) = -(mink *ᵥ stdRay n) i := by
  unfold mulVec dotProduct
  simp only [mink_diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold stdHeading stdRay
  fin_cases i
  · change (1:K) = -(-1 * 1)
    rw [mul_one, neg_neg]
  · change (0:K) = -(1 * 0)
    rw [mul_zero, neg_zero]
  · change (0:K) = -(1 * 0)
    rw [mul_zero, neg_zero]
  · change (-sign n : K) = -(1 * sign n)
    rw [one_mul]

lemma heading_bd (h : Close g) (n) (hq : |q| ≤ 1e-4) (i) :
    |heading g n q i - stdHeading n i| ≤ 0.01 := by
  have e (j) := compare_mul (h.bound i j) (mink_bd i j) (forward_bd h n hq j) (ray_bd n j)
  rw [heading, Pi.neg_apply, standard, ← neg_sub', abs_neg]
  unfold mulVec dotProduct
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_four]
  exact (ba (ba (ba (e 0) (e 1)) (e 2)) (e 3)).trans (by karith)

lemma time_eq (h : Close g) (q) : time g q * normT g = 1 - q * projZ g 0 := by
  rw [time, div_mul_cancel₀ _ (nSafe h).pos.ne']

lemma yaw_sq (h : Close g) (n) (hq : |q| ≤ 1e-4) :
    yaw g n q^2 = time g q^2 - q^2 := by
  rw [yaw, mul_pow, sign_sq, one_mul, sqroot (yaw_safe h hq)]

lemma yaw_not (g : Mat K) (n q) : yaw g (!n) q = -yaw g n q := by
  rw [yaw, yaw, sign_not, neg_mul]

lemma tangent : forward g n q 2 = 0 := by
  rw [forward, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    et_zero, ez_zero, ey_zero, smul_zero, smul_zero, smul_zero, sub_zero, add_zero]
  all_goals decide

lemma test (h : Close g) (n q i) : pair g (F g i) (forward g n q) =
    ![-time g q, -q, 0, yaw g n q] i := by
  rw [forward_F, pa', ps', pm', pm', pm', gram h, gram h, gram h]
  let t := time g q
  let y := yaw g n q
  unfold mink
  fin_cases i
  · change t * -1 - q * 0 + y * 0 = -t
    karith
  · change t * 0 - q * 1 + y * 0 = -q
    karith
  · change t * 0 - q * 0 + y * 0 = 0
    karith
  · change t * 0 - q * 0 + y * 1 = y
    karith

lemma test₀ (h : Close g) (n q) : pair g (F g 0) (forward g n q) = -time g q :=
  test h n q 0

lemma test₁ (h : Close g) (n q) : pair g (F g 1) (forward g n q) = -q :=
  test h n q 1

lemma test₂ (h : Close g) (n q) : pair g (F g 2) (forward g n q) = 0 :=
  test h n q 2

lemma test₃ (h : Close g) (n q) : pair g (F g 3) (forward g n q) = yaw g n q :=
  test h n q 3

lemma pair_forward (h : Close g) (n m q) :
    pair g (forward g n q) (forward g m q) =
      time g q * -time g q - q * -q + yaw g n q * yaw g m q := by
  rw [forward_F, pa, ps, pm, pm, pm, test₀ h, test₁ h, test₃ h]

lemma null (h : Close g) (n) (hq : |q| ≤ 1e-4) :
    pair g (forward g n q) (forward g n q) = 0 := by
  rw [pair_forward h]
  karith [yaw_sq h n hq]

lemma hv (v) : heading g n q ⬝ᵥ v = -pair g v (forward g n q) := by
  rw [heading, neg_dotProduct, dotProduct_comm, pair]

lemma hvE (i) : heading g n q i = -pair g (E i) (forward g n q) := by
  rw [heading, Pi.neg_apply, pair_E]

lemma leading (h : Close g) (n q) : heading g n q 0 = 1 := by
  have e : E 0 = normT g • F g 0 + projZ g 0 • F g 1 := by
    rw [f₀, f₁, et, smul_smul, mul_inv_cancel₀ (nSafe h).pos.ne', one_smul,
      stripZ, sub_add_cancel, E]
  rw [hvE, e, pa, pm, pm, test₀ h, test₁ h]
  karith [time_eq h q]

lemma axial (h : Close g) (n q) : heading g n q 1 = q * root (g 1 1) := by
  have e : E 1 = root (g 1 1) • F g 1 := by
    rw [f₁, ez, smul_smul, mul_inv_cancel₀ (pivZ h).root_safe.pos.ne', one_smul, E]
  rw [hvE, e, pm, test₁ h]
  karith

/-! ## The null frame and inverse matrices -/

omit [Zoom] in
lemma four (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +revert

lemma mixed (h : Close g) (n) : pair g (forward g n 0) (counter g n) = -1 := by
  have k := congrArg (fun x : K => x^2) (time_eq h 0)
  rw [counter, pm', pair_forward h, yaw_not]
  karith [yaw_sq h n zeroPitch * (normT g^2), k]

lemma c₁ : (frame g n).col 1 = counter g n := by unfold frame; rfl
lemma c₂ : (frame g n).col 2 = F g 1 := by rw [f₁]; unfold frame; rfl
lemma c₃ : (frame g n).col 3 = F g 2 := by rw [f₂]; unfold frame; rfl

lemma basis (h : Close g) (n) :
    (frame g n)ᵀ * g * frame g n = nullGram := by
  have zz (m) : pair g (F g 1) (forward g m 0) = 0 :=
    (test₁ h m 0).trans neg_zero
  have cz : pair g (F g 1) (counter g n) = 0 := by
    rw [counter, pm', zz, mul_zero]
  have cx : pair g (F g 2) (counter g n) = 0 := by
    rw [counter, pm', test₂ h, mul_zero]
  apply Matrix.ext
  intro i j
  rw [entry]
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    simp only [frame_plus, c₁, c₂, c₃]
  all_goals unfold nullGram
  · exact null h n zeroPitch
  · exact mixed h n
  · exact (pair_sym h _ _).trans (zz n)
  · exact (pair_sym h _ _).trans (test₂ h n 0)
  · exact (pair_sym h _ _).trans (mixed h n)
  · rw [counter, pm, pm', null h _ zeroPitch, mul_zero, mul_zero]; rfl
  · exact (pair_sym h _ _).trans cz
  · exact (pair_sym h _ _).trans cx
  · exact zz n
  · exact cz
  · rw [gram h]; unfold mink; rfl
  · rw [gram h]; unfold mink; rfl
  · exact test₂ h n 0
  · exact cx
  · rw [gram h]; unfold mink; rfl
  · rw [gram h]; unfold mink; rfl

def swap : I → I := ![1,0,2,3]
def weight : I → K := ![-1,-1,1,1]

lemma ng (i j) : nullGram i j = if swap i = j then weight i else 0 := by
  unfold nullGram; fin_cases i <;> fin_cases j <;> rfl

lemma ng_sq : (nullGram : Mat K) * nullGram = 1 := by
  apply Matrix.ext
  intro i j
  have f : swap (swap i) = i := by fin_cases i <;> rfl
  have w : weight i * weight (swap i) = 1 := by
    have e : (-1:K) * -1 = 1 := by karith
    fin_cases i
    · exact e
    · exact e
    · exact one_mul 1
    · exact one_mul 1
  simp only [Matrix.mul_apply, ng, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [f, mul_ite, w, mul_zero, Matrix.one_apply]

lemma ng_price : Price 0 (nullGram : Mat K) := by
  apply price_matrix_iff.mpr
  intro i j
  rw [ng]
  split
  · fin_cases i
    · exact (Price.one (A := K)).neg
    · exact (Price.one (A := K)).neg
    · exact Price.one
    · exact Price.one
  · exact Price.zero

lemma left (h : Close g) (n) :
    nullGram * (frame g n)ᵀ * g * frame g n = 1 := by
  rw [mul_assoc nullGram, mul_assoc nullGram, basis h n, ng_sq]

lemma left_g (h : Close g) (n) :
    frame g n * nullGram * (frame g n)ᵀ * g = 1 := by
  rw [mul_assoc (frame g n), mul_assoc (frame g n)]
  exact mul_eq_one_comm.mp (left h n)

lemma std₀ (n i) : (stdFrame n i 0 : K) = stdRay n i := by
  unfold stdFrame stdRay; fin_cases i <;> rfl
lemma std₂ (n i) : stdFrame n i 2 = E 1 i := by
  unfold stdFrame; fin_cases i <;> rfl
lemma std₃ (n i) : stdFrame n i 3 = E 2 i := by
  unfold stdFrame; fin_cases i <;> rfl
lemma std₁ (n i) : (stdFrame n i 1 : K) = 1/2 * stdRay (!n) i := by
  unfold stdFrame stdRay
  fin_cases i
  · exact (mul_one _).symm
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · change (-sign n : K) / 2 = 1 / 2 * sign (!n)
    rw [sign_not]
    karith

lemma half_bd : |(1:K)/2| ≤ 1 := by
  exact abs_le.mpr ⟨by karith, by karith⟩

lemma std_bd (n i j) : |(stdFrame n i j : K)| ≤ 1 := by
  rcases four j with rfl | rfl | rfl | rfl
  · rw [std₀]; exact ray_bd n i
  · rw [std₁]
    exact (bm half_bd (ray_bd _ _)).trans (one_mul _).le
  · rw [std₂]; exact e_bd _ _
  · rw [std₃]; exact e_bd _ _

lemma frame_bd (h : Close g) (n i j) : |frame g n i j - stdFrame n i j| ≤ 0.01 := by
  change |(frame g n).col j i - _| ≤ _
  rcases four j with rfl | rfl | rfl | rfl
  · rw [std₀, frame_plus]
    exact (forward_bd h _ zeroPitch i).trans (by karith)
  · rw [std₁, c₁, counter, Pi.smul_apply, smul_eq_mul]
    have b : |normT g^2 / 2 - 1/2| ≤ 0.00021 := by
      rw [← sub_div, div_eq_mul_one_div, normT, sqroot (pivT h).safe]
      exact (bm (pivT h) half_bd).trans (mul_one _).le
    exact (compare_mul b half_bd (forward_bd h _ zeroPitch i) (ray_bd _ _)).trans (by karith)
  · rw [std₂, c₂]; exact (f_bound h _ _).trans (by karith)
  · rw [std₃, c₃]; exact (f_bound h _ _).trans (by karith)

lemma frame_p (h : Close g) (n i j) : Price 0 (frame g n i j) :=
  by_two ((plus (frame_bd h n i j) (std_bd _ _ _)).trans (by karith))

lemma price_g (h : Close g) : Price 0 g :=
  price_matrix_iff.mpr fun i j =>
    by_two ((plus (h.bound i j) (mink_bd i j)).trans (by karith))

lemma frame_ok (h : Close g) (n) : IsFrame g n where
  basis := basis h n
  g_inv := inv_eq_left_inv (left_g h n)
  g_det := det_ne_zero_of_left_inverse (left_g h n)
  inv := inv_eq_left_inv (left h n)
  det := det_ne_zero_of_left_inverse (left h n)
  tangent j hj := by
    change (frame g n).col j 2 = 0
    rcases four j with rfl | rfl | rfl | rfl
    · rw [frame_plus, tangent]
    · rw [c₁, counter, Pi.smul_apply, tangent, smul_zero]
    · rw [c₂, f₁]; exact ez_zero (by decide)
    · exact (hj rfl).elim
  bound := frame_bd h n
  price := price_matrix_iff.mpr (frame_p h n)
  price_inv := by
    have ft : Price 0 (frame g n)ᵀ :=
      price_matrix_iff.mpr fun i j => frame_p h n j i
    rw [inv_eq_left_inv (left h n)]
    simpa only [add_zero] using (ng_price.matMul ft).matMul (price_g h)

lemma direction_ok (h : Close g) (n) (hq : |q| ≤ 1e-4) : IsDirection g n q where
  dual := by
    rw [heading, mulVec_neg, mulVec_mulVec, nonsing_inv_mul, one_mulVec]
    exact isUnit_iff_ne_zero.mpr (frame_ok h n).g_det
  null := by rw [hv, null h n hq, neg_zero]
  tangent := tangent
  leading := leading h n q
  pitch := by rw [hv, c₂, test₁ h, neg_neg]
  axial := axial h n q
  radial := by rw [hv, c₃, test₂ h, neg_zero]
  forward_bound i := (forward_bd h n hq i).trans (by karith)
  bound := heading_bd h n hq

/-! ## Moving along arcs

Use the quantitative pivot checks again: bounded price and no
scale loss when taking roots or inverting pivots.
-/

lemma arc_root [ElemTheory] {f : K → K} (a : Arc f)
    (s : ∀ t ∈ delta, Safe (f t)) :
    Arc (fun t => root (f t)) :=
  a.sqrt (s 0 zero_mem_delta).exactPrice.low fun t ht =>
    (s t ht).exactPrice.price.sub (s 0 zero_mem_delta).exactPrice.price

lemma arc_inv [ArcTheory] {f : K → K} (a : Arc f)
    (s : ∀ t ∈ delta, Safe (f t)) :
    Arc (fun t => (f t)⁻¹) :=
  a.inv (fun t ht => (s t ht).exactPrice.price) (s 0 zero_mem_delta).exactPrice.low

lemma arc_mv {G : K → Mat K} {v : K → Vec K} (a : Arc G) (b : Arc v) :
    Arc (fun t => G t *ᵥ v t) :=
  fun i => ZMove.arcDot (a i) b

lemma arc_pair {G : K → Mat K} {v w : K → Vec K}
    (a : Arc G) (b : Arc v) (c : Arc w) :
    Arc (fun t => pair (G t) (v t) (w t)) := by
  unfold pair; exact ZMove.arcDot b (arc_mv a c)

section Arcs
variable [ElemTheory] [ArcTheory]
variable {G : K → Mat K} (a : Arc G) (h : ∀ t ∈ delta, Close (G t))

attribute [local zmove] arc_mv arc_pair

lemma arc_scale {f : K → K} (b : Arc f)
    (p : ∀ t ∈ delta, Pivot (f t)) :
    Arc (fun t => (root (f t))⁻¹) :=
  arc_inv (arc_root b fun t ht => (p t ht).safe) fun t ht => (p t ht).root_safe

include a in
lemma arc_unit {v : K → Vec K} (b : Arc v)
    (p : ∀ t ∈ delta, Pivot (pair (G t) (v t) (v t))) :
    Arc (fun t => Meridian.unit (G t) (v t)) := by
  unfold Meridian.unit
  exact (arc_scale (arc_pair a b b) p).smul b

include a h

lemma arc_z : Arc (fun t => ez (G t)) := by
  unfold ez
  zmove [a, @arc_scale]
  exact fun t ht => pivZ (h t ht)

lemma arc_proj (i) : Arc (fun t => projZ (G t) i) := by
  unfold projZ
  zmove [a, arc_z a h]

lemma arc_strip (i) : Arc (fun t => stripZ (G t) i) := by
  unfold stripZ
  zmove [arc_proj a h, arc_z a h]

lemma arc_norm : Arc (fun t => normT (G t)) := by
  unfold normT
  refine arc_root ?_ (fun t ht => (pivT (h t ht)).safe)
  zmove [a, arc_strip a h]

lemma arc_invnorm : Arc (fun t => (normT (G t))⁻¹) :=
  arc_inv (arc_norm a h) fun t ht => nSafe (h t ht)

lemma arc_t : Arc (fun t => et (G t)) := by
  unfold et
  zmove [arc_invnorm a h, arc_strip a h]

lemma arc_second (i) : Arc (fun t => stripTZ (G t) i) := by
  unfold stripTZ
  zmove [a, arc_strip a h, arc_t a h]

lemma arc_y : Arc (fun t => ey (G t)) := by
  unfold ey
  exact arc_unit a (arc_second a h 3) fun t ht => pivY (h t ht)

lemma arc_x : Arc (fun t => ex (G t)) := by
  have b : Arc (fun t => tailY (G t) 2) := by
    unfold tailY
    zmove [a, arc_second a h, arc_y a h]
  simp only [ex_tail]
  exact arc_unit a b fun t ht => pivX (h t ht)

lemma arc_ortho : Arc (fun t => ortho (G t)) := by
  unfold ortho
  zmove [arc_t a h, arc_z a h, arc_x a h, arc_y a h]

lemma arc_forward (n) {x : K → K} (b : Arc x)
    (hx : ∀ t ∈ delta, |x t| ≤ 1e-4) :
    Arc (fun t => forward (G t) n (x t)) := by
  have atime : Arc (fun t => time (G t) (x t)) := by
    unfold time
    zmove [b, arc_proj a h, arc_invnorm a h]
  have ay : Arc (fun t => yaw (G t) n (x t)) := by
    unfold yaw
    zmove [b, atime, @arc_root]
    exact fun t ht => yaw_safe (h t ht) (hx t ht)
  unfold forward
  zmove [b, atime, ay, arc_t a h, arc_z a h, arc_y a h]

lemma arc_frame (n) : Arc (fun t => frame (G t) n) := by
  have az (m) : Arc (fun t => forward (G t) m 0) :=
    arc_forward a h m (Arc.const _) fun _ _ => zeroPitch
  unfold frame counter
  zmove [az, arc_norm a h, arc_z a h, arc_x a h]

end Arcs

/-! ## Rendering

The same sequence of operations works on representatives too.
Inversions use literal nonvanishing here; the final yaw radical
is renderable even beyond the small-pitch range.
-/

lemma read_root {x : K} {u : Hy ℝ} (r : Reads x u) :
    Reads (root x) (root u) :=
  r.sqrt

lemma read_pair {H : Hy (Mat ℝ)} {v w : Vec K} {u t : Hy (Vec ℝ)}
    (a : Reads g H) (b : Reads v u) (c : Reads w t) :
    Reads (pair g v w) (pair H u t) := by
  unfold pair
  zread [a, b, c]

lemma read_basis (i : I) :
    Reads (Pi.single i (1:K) : Vec K) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  zread

lemma read_sign (n) : Reads (sign n : K) (sign n) := by
  unfold sign
  zread

section Reading

attribute [local zread] read_root read_pair read_basis read_sign

variable {H : Hy (Mat ℝ)} (a : Reads g H) (h : Close g)
include a

lemma read_unit {v : Vec K} {u : Hy (Vec ℝ)} (b : Reads v u)
    (p : Pivot (pair g v v)) :
    Reads (Meridian.unit g v) (Meridian.unit H u) := by
  unfold Meridian.unit
  zread [a, b]
  exact p.root_safe.pos.ne'

include h

lemma read_z : Reads (ez g) (ez H) := by
  unfold ez
  zread [a]
  exact (pivZ h).root_safe.pos.ne'

lemma read_proj (i) : Reads (projZ g i) (projZ H i) := by
  unfold projZ
  zread [a, read_z a h]

lemma read_strip (i) : Reads (stripZ g i) (stripZ H i) := by
  unfold stripZ
  zread [read_proj a h, read_z a h]

lemma read_norm : Reads (normT g) (normT H) := by
  unfold normT
  zread [a, read_strip a h]

lemma read_t : Reads (et g) (et H) := by
  unfold et
  zread [read_norm a h, read_strip a h]
  exact (nSafe h).pos.ne'

lemma read_second (i) : Reads (stripTZ g i) (stripTZ H i) := by
  unfold stripTZ
  zread [a, read_strip a h, read_t a h]

lemma read_y : Reads (ey g) (ey H) := by
  unfold ey
  exact read_unit a (read_second a h 3) (pivY h)

lemma read_x : Reads (ex g) (ex H) := by
  have b : Reads (tailY g 2) (tailY H 2) := by
    unfold tailY
    zread [a, read_second a h, read_y a h]
  simp only [ex_tail]
  exact read_unit a b (pivX h)

lemma read_ortho : Reads (ortho g) (ortho H) := by
  unfold ortho
  zread [read_t a h, read_z a h, read_x a h, read_y a h]

lemma read_forward (n) {x : Hy ℝ} (b : Reads q x) :
    Reads (forward g n q) (forward H n x) := by
  have r : Reads (time g q) (time H x) := by
    unfold time
    zread [b, read_proj a h, read_norm a h]
    exact (nSafe h).pos.ne'
  unfold forward yaw
  zread [b, r, read_t a h, read_z a h, read_y a h]

lemma read_frame (n) : Reads (frame g n) (frame H n) := by
  have az (m) : Reads (forward g m 0) (forward H m 0) :=
    read_forward a h m Reads.zero
  unfold frame counter
  zread [az, read_norm a h, read_z a h, read_x a h]
  exact fun _ _ => two_ne_zero

end Reading

end Plumb

open Plumb

public theorem makeOrthoTheory [ElemTheory] [ArcTheory] : OrthoTheory where
  isOrtho h := ortho_ok h
  arc a h := arc_ortho a h
  reads a h := read_ortho a h

public theorem makeMeridianTheory [ElemTheory] [ArcTheory] : MeridianTheory where
  isFrame h n := frame_ok h n
  isDirection h n _ hq := direction_ok h n hq
  arc_frame a h n := arc_frame a h n
  arc_forward a h n b hx := arc_forward a h n b hx
  reads_frame a h n := read_frame a h n
  reads_forward a h n b := read_forward a h n b

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Geo.makeOrthoTheory
  SmoothBranching.ADS.Ext.D.Geo.makeMeridianTheory

/-! ## Reading pocket coordinates and meridian geometry -/

open Ultra ZoomCalc T.Glide
open scoped Matrix

namespace Porch

@[expose] public section

open Matrix

def rawDiag (r : Ann ℝ) : Vec ℝ :=
  ![r.pocketUnit * r.red, r.pocketUnit / 3, r.a⁻¹, r.a⁻¹]

def chartJac (r : Ann ℝ) (s : ℝ) (q : Vec ℝ) : Mat ℝ :=
  Matrix.of fun i j => Render.difZ s (fun x => r.chart x i) q (Pi.single j 1)

def pocketJac (r : Ann ℝ) (s : ℝ) (u : Vec ℝ) : Mat ℝ :=
  chartJac r s (r.pocket u) * diagonal (rawDiag r)

end
end Porch

open Porch

namespace Threshold

/-! ## Trial reader -/

namespace Trial

local notation "V" => Vec ℝ
open T.Glide.Spine.Guess
open Function (uncurry)

variable [Zoom]

def c (i : Bool) : K := if i then K.pi else 0

lemma pi_lt : K.pi < 4 := by
  rw [K.pi]
  kshore [Real.pi_lt_four]

lemma find_center (x : K) :
    ∃ v i, Turn v ∧ |x - v - c i| < 2 := by
  have pi := K.pi_pos
  have p : 0 < 2*K.pi := by karith [pi]
  obtain ⟨z,hz,h₁,h₂⟩ := IntK.exists_floor ((x + K.pi / 2) / (2*K.pi))
  rw [le_div_iff₀ p] at h₁
  rw [div_lt_iff₀ p] at h₂
  refine ⟨z*(2*K.pi), ?_⟩
  have hv : Turn (z*(2*K.pi)) := by
    rw [Turn, mul_div_cancel_right₀ _ p.ne']; exact hz
  rcases le_total (x - z * (2*K.pi)) (K.pi/2) with h|h
  · exact ⟨false, hv, show |x - z * (2*K.pi) - 0| < 2 by kshore [h₁, h, pi_lt]⟩
  · exact ⟨true, hv, show |x - z * (2*K.pi) - K.pi| < 2 by kshore [h₂, h, pi_lt]⟩

variable {b : Spine K} {w : ℝ} {x : Vec K} {xr : Hy V}

lemma image (hb : b.Charted w) (hx : x ∈ b.tube) :
    ∃ q ∈ b.band, b.chart q = x ∧ ∃ i j, |q 1 - c i| < 2 ∧ |q 3 - c j| < 2 := by
  obtain ⟨q,hq,rfl⟩ := hb.onto hx
  obtain ⟨v,i,hv,hi⟩ := find_center (q 1)
  obtain ⟨u,j,hu,hj⟩ := find_center (q 3)
  let d := ![0,v,0,u]
  have hd : Deck d := ⟨rfl,hv,rfl,hu⟩
  have h : q-d ∈ b.band := by
    change b.Wide (q 2 - 0)
    rw [sub_zero]; exact hq
  refine ⟨q-d, h, Eq.symm ((hb.chart_eq hq h).mpr ?_), i, j, hi, hj⟩
  rwa [sub_sub_cancel]

lemma center_reads (i) : Reads (c i) (center i) := by
  unfold c center
  zread

lemma clamp_exists (r : Hy ℝ) : ∃ t : K, Reads t (clamp r) := by
  have h : Moderate (clamp r) := by
    apply (Moderate.const 8).of_bound
    refine .of_abs_le (.of_forall ?_)
    intro
    unfold clamp
    kshore
  exact h.exists_value

lemma clamp_reads {t : K} {r : Hy ℝ} (h : Reads t r) {i}
    (hc : |t - c i| < 2) : Reads t (clamp r) := by
  have e : Reads (min 8 (max (-8) t)) (clamp r) := by
    unfold clamp; zread [h]
  have b : -8 ≤ t ∧ t ≤ 8 := by
    unfold c at hc; split at hc <;> kshore [hc, K.pi_pos, pi_lt]
  rwa [max_eq_right b.1, min_eq_right b.2] at e

variable {p : Hy (V → ℝ)} {f : Hy (V → V)} {u : Hy ((ℝ × ℝ) → V → V)}

lemma exact_trial (hb : b.Charted w)
    (hu : ModelsOn (uncurry b.unchart) (uncurry u) b.branches)
    (hx : x ∈ b.tube) (hr : Reads x xr) (hp : Reads (b.pitch x) (p xr)) :
    ∃ q ∈ b.band, b.chart q = x ∧ ∃ a, Reads q (trial p u xr a) := by
  obtain ⟨q,hq,rfl,i,j,hi,hj⟩ := image hb hx
  have br : ((c i, c j), b.chart q) ∈ b.branches := ⟨q,hq,hi,hj,rfl⟩
  have readq : Reads q (u (center i, center j) xr) := by
    have read : Reads (b.unchart (c i, c j) (b.chart q)) _ :=
      hu br (((center_reads i).pair (center_reads j)).pair hr)
    rw [hb.unchart_chart hq hi hj] at read
    exact read
  rw [hb.pitch_chart hq] at hp
  have ht := hr.apply 0
  rw [hb.time hq] at ht
  refine ⟨q,hq,rfl,(i,j),?_⟩
  intro k
  fin_cases k
  · exact ht
  · exact clamp_reads (readq.apply 1) hi
  · exact hp
  · exact clamp_reads (readq.apply 3) hj

lemma any_trial (hx : x ∈ b.tube) (hr : Reads x xr) (hp : Reads (b.pitch x) (p xr))
    (u : Hy ((ℝ × ℝ) → V → V)) (a : Hy (Bool × Bool)) :
    ∃ q ∈ b.band, Reads q (trial p u xr a) := by
  let v : Hy V := u (center a.1, center a.2) xr
  obtain ⟨s,hs⟩ := clamp_exists (v 1)
  obtain ⟨t,ht⟩ := clamp_exists (v 3)
  refine ⟨![x 0, s, b.pitch x, t], hx, ?_⟩
  intro k
  fin_cases k
  · exact hr.apply 0
  · exact hs
  · exact hp
  · exact ht

lemma cost_zero (hr : Reads x xr) {yr : Hy V} (hy : Reads x yr) :
    Reads (0 : K) (cost xr yr) := by
  have e : Reads (∑ i, |x i - x i|) (cost xr yr) :=
    .sum fun i _ => ((hr.apply i).sub (hy.apply i)).abs
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using e

omit [Zoom] in
lemma cheapest (p : V → ℝ) (f : V → V) (u : (ℝ × ℝ) → V → V) (x : V)
    (a : Bool × Bool) (i) :
    |x i - f (read p f u x) i| ≤ cost x (f (trial p u x a)) := by
  let c b := cost x (f (trial p u x b))
  have e : c (best c) ≤ c a :=
    (Finset.exists_min_image Finset.univ c Finset.univ_nonempty).choose_spec.2 a
      (Finset.mem_univ _)
  have l : |x i - f (read p f u x) i| ≤ cost x (f (read p f u x)) :=
    Finset.single_le_sum (f := fun j => |x j - f (read p f u x) j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact l.trans e

lemma success (hb : b.Charted w)
    (hp : ModelsOn b.pitch p Set.univ)
    (hf : ModelsOn b.chart f b.band)
    (hu : ModelsOn (uncurry b.unchart) (uncurry u) b.branches)
    (hx : x ∈ b.tube) (hr : Reads x xr) :
    ∃ q ∈ b.band, b.chart q = x ∧ Reads q (read p f u xr) := by
  have hz := hp (Set.mem_univ x) hr
  have e : ∃ q ∈ b.band, Reads q (read p f u xr) :=
    any_trial hx hr hz u (best fun a => cost xr (f (trial p u xr a)))
  obtain ⟨q,hq,r⟩ := e
  refine ⟨q,hq,?_,r⟩
  obtain ⟨q',hq',he,a,r'⟩ := exact_trial hb hu hx hr hz
  have t := hf hq' r'
  rw [he] at t
  have z := cost_zero hr t
  funext i
  have l := ((hr.apply i).sub ((hf hq r).apply i)).abs.le z
    (.of_forall (cheapest p f u xr a i))
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp l)).symm

lemma from_link (hb : b.Regular w) {r : Hy (Spine ℝ)} (h : b.Link r)
    (hx : x ∈ b.tube) (hr : Reads x xr) :
    ∃ q ∈ b.band, b.chart q = x ∧ Reads q (r.anyRaw xr) :=
  success hb.toCharted h.pitch h.chart h.unchart hx hr

lemma from_lifts (hb : b.Regular w) :
    ∃ f : Hy (V → V), ∀ x ∈ b.tube, ∀ {xr : Hy V}, Reads x xr →
      ∃ q ∈ b.band, b.chart q = x ∧ Reads q (f xr) := by
  obtain ⟨p,hp⟩ := hb.pitch_lifts
  obtain ⟨f,hf⟩ := hb.chart_reg.lifts
  obtain ⟨u,hu⟩ := hb.unchart_reg.lifts
  refine ⟨read p f (Function.curry u), ?_⟩
  intro x hx xr hr
  exact success (u := Function.curry u) hb.toCharted hp hf hu hx hr

end Trial

/-! ## Two basic connection rules -/

open Matrix Filter

variable [Zoom]
attribute [local irreducible] pair connection bend frame forward heading Ann.gPocket

def grad (g : Vec K → Mat K) (x v : Vec K) : Vec K :=
  fun i => pair (difZ g x (Pi.single i 1)) v v / 2

lemma conn (g : Vec K → Mat K) (x v : Vec K) :
    connection g x v = (g x)⁻¹ *ᵥ (difZ g x v *ᵥ v - grad g x v) := by
  unfold connection; rfl

lemma pair_scale (M : Mat K) (v : Vec K) (a : K) :
    pair M (a • v) (a • v) = a^2 * pair M v v := by
  unfold pair
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

namespace Motion

variable {g : Vec K → Mat K} {x : Vec K}

/-- Homogeneity in velocity. -/
lemma scale [ArcTheory] (h : HolAt g x) (v : Vec K) (a : K) :
    connection g x (a • v) = a^2 • connection g x v := by
  have e : grad g x (a • v) = a^2 • grad g x v := by
    funext i
    rw [grad, Pi.smul_apply, grad, pair_scale, mul_div_assoc, smul_eq_mul]
  rw [conn, conn, e, h.difZ_dir_smul, smul_mulVec, mulVec_smul, smul_smul,
    ← sq, ← smul_sub, mulVec_smul]

structure Mirror (g : Vec K → Mat K) (x : Vec K) (F : Vec K → Vec K)
    (S : Mat K) (s : Vec K) : Prop where
  diag : S = diagonal s
  sq : S * S = 1
  start : HolAt g x
  finish : HolAt g (F x)
  affine (v) : HasDifZ F x v (S *ᵥ v)
  near : ∀ᶠ y in nhdsZ x, g (F y) = S * g y * S

namespace Mirror

variable {F : Vec K → Vec K} {S : Mat K} {s : Vec K} (h : Mirror g x F S s)
include h

lemma undo (v) : S *ᵥ S *ᵥ v = v := by
  rw [mulVec_mulVec, h.sq, one_mulVec]

lemma test (M : Mat K) (v) : (S * M * S) *ᵥ S *ᵥ v = S *ᵥ M *ᵥ v := by
  rw [← mulVec_mulVec, h.undo, mulVec_mulVec]

lemma form (M : Mat K) (v) :
    pair (S * M * S) (S *ᵥ v) (S *ᵥ v) = pair M v v := by
  have t : Sᵀ = S := by rw [h.diag, diagonal_transpose]
  unfold pair
  rw [h.test, dotProduct_mulVec, ← mulVec_transpose, t, h.undo]

lemma col (i) :
    S *ᵥ Pi.single i 1 = s i • Pi.single i 1 := by
  funext j
  rw [h.diag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split
  · subst j; rfl
  · rw [mul_zero, mul_zero]

variable [ArcTheory]

lemma dg (v) :
    difZ g (F x) (S *ᵥ v) = S * difZ g x v * S := by
  have r := (((HasDifZ.const S).matMulZ (h.start.hasDifZ v)).matMulZ
    (HasDifZ.const S)).difZ
  rw [← ((h.affine v).comp h.finish).difZ]
  have eq : (fun y => g (F y)) =ᶠ[nhdsZ x] (fun y => S * g y * S) := h.near
  rw [difZ_congr eq]
  simpa only [zero_mul, zero_add, mul_zero, add_zero] using r

lemma grad_eq (v) :
    grad g (F x) (S *ᵥ v) = S *ᵥ grad g x v := by
  suffices S *ᵥ grad g (F x) (S *ᵥ v) = grad g x v by
    rw [← this, h.undo]
  have row (u) (i) : (S *ᵥ u) i = s i * u i := by rw [h.diag, mulVec_diagonal]
  have lin (a : K) (M : Mat K) (w) : pair (a • M) w w = a * pair M w w := by
    rw [pair, smul_mulVec, dotProduct_smul, smul_eq_mul, pair]
  funext i
  rw [row, grad, grad, ← mul_div_assoc, ← lin, ← h.finish.difZ_dir_smul, ← h.col, h.dg, h.form]

/-- Covariance for our local isometries with diagonal differential. -/
lemma move (v) :
    connection g (F x) (S *ᵥ v) = S *ᵥ connection g x v := by
  have e : g (F x) = S * g x * S := of_eventually_nhdsZ
    (P := fun y => g (F y) = S * g y * S) h.near
  have inv : (g (F x))⁻¹ = S * (g x)⁻¹ * S := by
    rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv h.sq, ← mul_assoc]
  rw [conn, conn, h.dg, h.test, h.grad_eq, ← mulVec_sub, inv, h.test]

end Mirror
end Motion

/-! ## Bending geometry -/

variable {w : ℝ} {b : Ann K} {u : Vec K}

/-- Safe region for pocket computations. -/
def floorSet (w : ℝ) : Set (Vec K) := {q | High (100*w) (q 2)}

lemma floor_disc {q} (hq : q ∈ floorSet w) :
    disc (100*w) q ⊆ floorSet w := fun u hu => by
  have d : High (100*w) (u 2 - q 2) := (mem_disc.mp hu).apply 2
  change High _ (u 2)
  simpa only [sub_add_cancel] using d.add hq

def foot (y : K) : Vec K := ![0,0,0,y]

lemma foot_in (y) : foot y ∈ floorSet w := (High.zero (A := K))

def speed (b : Ann K) (u : Vec K) : Vec K := forward (b.gPocket u) false 0

lemma bending (y) : bend b y =
    connection b.gPocket (foot y) (speed b (foot y)) 2 / (2 * speed b (foot y) 3 ^ 2) := by
  unfold bend; rfl

section

variable (h : b.Regular w)
include h

lemma band (hu : u ∈ floorSet w) : u ∈ b.pocketBand :=
  Cove.band h (High.mono hu (by karith [h.width]))

lemma close (hu : u ∈ floorSet w) : Meridian.Close (b.gPocket u) :=
  Cove.close h (band h hu)

lemma hol (hu : u ∈ floorSet w) : HolAt b.gPocket u :=
  h.pocket_reg.atZ (band h hu)

lemma near (y) : b.Near (b.atDepth (foot y 2)) := by
  change |b.atDepth 0 - b.p₀| < b.near
  unfold Ann.atDepth; kshore [h.pdag, h.quiet_small, h.quiet.pos]

variable [MeridianTheory]

lemma launch (hu : u ∈ floorSet w) :
    Meridian.IsDirection (b.gPocket u) false 0 :=
  MeridianTheory.isDirection (close h hu) _ (by kshore)

lemma speed_bound (hu : u ∈ floorSet w) : |speed b u 3 - 1| ≤ 0.01 :=
  (launch h hu).forward_bound 3

lemma speed_pos (hu : u ∈ floorSet w) : 0 < speed b u 3 := by
  kshore [speed_bound h hu]

lemma speed_null (hu : u ∈ floorSet w) :
    pair (b.gPocket u) (speed b u) (speed b u) = 0 := by
  have e := (launch h hu).null
  rw [heading, neg_dotProduct, neg_eq_zero] at e
  rw [pair, dotProduct_comm]
  exact e

lemma speed_meridian (hu : u ∈ floorSet w) :
    (b.gPocket u *ᵥ speed b u) 1 = 0 := by
  have e := (launch h hu).axial
  rw [heading, Pi.neg_apply, zero_mul, neg_eq_zero] at e
  exact e

lemma speed_depth (hu : u ∈ floorSet w) : speed b u 2 = 0 :=
  (launch h hu).tangent

lemma range [ArcTheory] {y} (hy : b.Pocket (y / b.a)) :
    bend b y ∈ Set.Icc 0.499 0.501 := by
  have hu := foot_in (w := w) y
  let a := (speed b (foot y) 3)⁻¹
  have e := h.convex (near h y) hy (a • speed b (foot y))
    (by rw [pair_scale, speed_null h hu, mul_zero])
    (by rw [mulVec_smul, Pi.smul_apply, speed_meridian h hu, smul_zero])
    (by rw [Pi.smul_apply, speed_depth h hu, smul_zero])
    (inv_mul_cancel₀ (speed_pos h hu).ne')
  rw [Motion.scale (hol h hu), Pi.smul_apply, smul_eq_mul] at e
  rw [bending, div_eq_mul_inv, mul_inv, ← inv_pow]
  unfold a at e
  kshore [e]

end

lemma foot_turn (y t) : foot (y+t) = foot y + Pi.single 3 t := by
  funext i
  have z : (0:K) = 0 + 0 := (add_zero _).symm
  fin_cases i
  · exact z
  · exact z
  · exact z
  · rfl

lemma turn [ArcTheory] [PocketTheory] (h : b.Regular w) (y) {v} (hv : Turn v) :
    bend b (y + b.a * v) = bend b y := by
  let d : Vec K := Pi.single 3 (b.a * v)
  have u := foot_in (w := w) y
  have m : Motion.Mirror b.gPocket (foot y) (· + d) 1 (fun _ => 1) := by
    refine ⟨?_, one_mul _, hol h u, ?_, ?_, ?_⟩
    · rw [diagonal_one]
    · unfold d
      rw [← foot_turn]
      exact hol h (foot_in _)
    · intro t
      rw [one_mulVec]
      exact (HasDifZ.id.add (HasDifZ.const _)).congr_value (add_zero _)
    · filter_upwards [disc_mem_nhdsZ (100*w)] with q hq
      rw [one_mul, mul_one]
      exact h.pocket_deck (band h (floor_disc u hq)) hv
  have k := m.move (speed b (foot y))
  rw [one_mulVec, one_mulVec] at k
  have e : speed b (foot y + d) = speed b (foot y) := by
    unfold speed d
    rw [h.pocket_deck (band h u) hv]
  rw [bending, bending, foot_turn, e, k]

lemma foot_flip (y) : foot (-y) = T.Glide.flip (foot y) := by
  funext i
  fin_cases i
  · exact (neg_zero (G := K)).symm
  · exact (neg_zero (G := K)).symm
  · rfl
  · rfl

lemma flip_eq (u : Vec K) : reversal *ᵥ u = T.Glide.flip u := by
  funext i
  rw [reversal, mulVec_diagonal]
  fin_cases i
  · exact neg_one_mul (u 0)
  · exact neg_one_mul (u 1)
  · exact one_mul (u 2)
  · exact neg_one_mul (u 3)

lemma rev_sq : reversal * reversal = 1 := by
  rw [reversal, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (by
    funext i
    have k : (-1:K) * -1 = 1 := by karith
    fin_cases i
    · exact k
    · exact k
    · exact one_mul 1
    · exact k)

def Respects (b : Ann K) : Prop :=
  ∀ u ∈ b.pocketBand, speed b (T.Glide.flip u) = (-1:K) • (reversal *ᵥ speed b u)

lemma rev [ArcTheory] [PocketTheory] (h : b.Regular w) (rs : Respects b) (y) :
    bend b (-y) = bend b y := by
  have u := foot_in (w := w) y
  have m : Motion.Mirror b.gPocket (foot y) T.Glide.flip reversal ![-1,-1,1,-1] := by
    have v := foot_in (w := w) (-y)
    rw [foot_flip] at v
    refine ⟨rfl, rev_sq, hol h u, hol h v, ?_, ?_⟩
    · intro t
      rw [← funext flip_eq]
      exact ((HasDifZ.const _).mulVecZ HasDifZ.id).congr_value (by rw [zero_mulVec, zero_add])
    · filter_upwards [disc_mem_nhdsZ (100*w)] with q hq
      exact h.pocket_flip_metric (band h (floor_disc u hq))
  rw [bending, bending, foot_flip, rs _ (band h u),
    Motion.scale m.finish, m.move, neg_one_sq, one_smul, neg_one_smul, Pi.neg_apply,
    flip_eq, flip_eq]
  have e (v) : -T.Glide.flip v 3 = v 3 := neg_neg _
  rw [e]
  rfl

/-! ## Rendering the pocket Jacobian and metric -/

lemma chartDisc (h : b.Regular w) (hu : u ∈ floorSet w) :
    disc w (b.pocket u) ⊆ b.band := by
  intro q hq
  have a : High 0 (u 2 / b.a) :=
    (High.div hu (Cove.pos_low h.a)).mono (by karith [h.width])
  have d : High 0 (q 2 - (b.pdag + u 2 / b.a)) :=
    ((mem_disc.mp hq).apply 2).mono h.width
  change |q 2 - b.p₀| < b.wide
  kshore [lap_zero a (Cove.pos_low h.wide), lap_zero d (Cove.pos_low h.wide),
    h.pdag, h.quiet_small, h.near_small, h.wide.pos]

def metric (r : Ann ℝ) (s : ℝ) (u : Vec ℝ) : Mat ℝ :=
  let J := pocketJac r s u
  (r.pocketUnit ^ 2)⁻¹ • (Jᵀ * r.gCart (r.chart (r.pocket u)) * J)

lemma coordinate (i : Fin 4) :
    Reads (Pi.single i (1:K) : Vec K) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  zread

section RenderMetric

variable {r : Hy (Ann ℝ)} (h : b.Regular w) (l : b.Link r)
include h l

lemma readsUnit : Reads b.pocketUnit r.pocketUnit := by
  unfold Spine.pocketUnit
  exact l.len.div l.a h.a.pos.ne'

lemma readsDiag : Reads b.pocketDiag (rawDiag r) := by
  unfold Ann.pocketDiag rawDiag
  zread [l.red, readsUnit h l, l.a]
  · karith
  · exact h.a.pos.ne'

lemma readsPocket {v : Hy (Vec ℝ)} (hv : Reads u v) :
    Reads (b.pocket u) (r.pocket v) := by
  unfold Ann.pocket Ann.atDepth
  zread [hv, readsUnit h l, l.red, l.a, l.pdag]
  · karith
  · exact h.a.pos.ne'
  · exact h.a.pos.ne'

variable [PocketTheory] [TransferTheory] [FilterTheory]
variable {d : ℝ} {σ : K} {s : Hy ℝ} (hs : Reads σ s) (hp : ExactPrice d σ)
  (hd : 0 < d) (le : 1e6*w ≤ d)
include hs hp hd le

lemma modelsJac :
    ModelsOn (T.Glide.jac b.pocketChart) (pocketJac r s) (floorSet w) := by
  intro q hq v hv
  have jq := h.chart_reg.hol (b.pocket q) (band h hq)
  have chart : Reads (T.Glide.jac b.chart (b.pocket q)) (chartJac r s (r.pocket v)) := by
    intro i j
    have mi : ModelsOn (fun x => b.chart x i) (fun x => r.chart x i)
        (disc w (b.pocket q)) :=
      fun _ hu _ hv => (l.chart (chartDisc h hq hu) hv).apply i
    exact mi.render_difZ (jq.apply i) hs hp hd (by karith [le, h.width])
      (readsPocket h l hv) (coordinate j)
  rw [h.jac_pocketChart (band h hq)]
  unfold pocketJac
  zread [chart, readsDiag h l]

lemma modelsMetric :
    ModelsOn b.gPocket (metric r s) (floorSet w) := by
  intro q hq v hv
  have p := band h hq
  have p' : b.pocket q ∈ b.band := p
  have g : Reads (b.gCart (b.pocketChart q)) (r.gCart (r.chart (r.pocket v))) :=
    l.gCart (h.toCharted.into p') (l.chart p' (readsPocket h l hv))
  rw [h.pocket_pull p, T.Glide.pull]
  simp only [metric]
  zread [g, modelsJac h l hs hp hd le hq hv, readsUnit h l]
  exact pow_ne_zero _ h.pocketUnit_pos.ne'

end RenderMetric

/-! ## Rendering the bending

Given any renderer for the metric in the safe region, read also its
derivative there (using the same tiny scale again). We can then read
the bending directly, since the denominators are nonzero. This does
double duty: just the regularity of the annulus (in particular,
liftability of the metric) will suffice for liftability of the bend;
while with raw annulus data under the link condition we can read it
using the specific metric renderer.
-/

def rawConn (r : Vec ℝ → Mat ℝ) (s : ℝ) (q v : Vec ℝ) : Vec ℝ :=
  (r q)⁻¹ *ᵥ (Render.difZ s r q v *ᵥ v - fun i =>
    (v ⬝ᵥ (Render.difZ s r q (Pi.single i 1) *ᵥ v)) / 2)

def rawSpeed (r : Vec ℝ → Mat ℝ) (q : Vec ℝ) :=
  forward (r q) false 0

def curve (r : Vec ℝ → Mat ℝ) (s y : ℝ) : ℝ :=
  let q := ![0,0,0,y]
  rawConn r s q (rawSpeed r q) 2 / (2 * rawSpeed r q 3 ^ 2)

lemma hol_metric (h : b.Regular w) (hu : u ∈ floorSet w) :
    Hol b.gPocket (disc (100*w) u) :=
  (h.pocket_reg.hol u (band h hu)).mono (disc_anti (by karith [h.width]))

section RenderBend

variable [TransferTheory] [FilterTheory] [MeridianTheory]
variable (h : b.Regular w)
variable {r : Hy (Vec ℝ → Mat ℝ)} (m : ModelsOn b.gPocket r (floorSet w))
variable {d : ℝ} {σ : K} {s : Hy ℝ} (hs : Reads σ s) (hp : ExactPrice d σ)
  (hd : 0 < d) (le : 1e6*w ≤ d)

include h m hs hp hd le

lemma readsConn (hu : u ∈ floorSet w) {t : Hy (Vec ℝ)} (ht : Reads u t)
    {v : Vec K} {z : Hy (Vec ℝ)} (hz : Reads v z) :
    Reads (connection b.gPocket u v) (rawConn r s t z) := by
  have dg (a : Vec K) {q : Hy (Vec ℝ)} (hq : Reads a q) :
      Reads (difZ b.gPocket u a) (Render.difZ s r t q) :=
    (m.mono (floor_disc hu)).render_difZ (hol_metric h hu)
      hs hp hd (by karith [le, h.width]) ht hq
  have inv := (m hu ht).inv_mat (MeridianTheory.isFrame (close h hu) false).g_det
  unfold connection pair rawConn
  zread [dg, inv, hz, coordinate]
  exact fun _ => two_ne_zero

lemma modelsBend : ModelsOn (bend b) (curve r s) Set.univ := by
  intro y _ t ht
  have hu := foot_in (w := w) y
  have q : Reads (foot y) ![0,0,0,t] := by
    unfold foot; zread [ht]
  have v : Reads (speed b (foot y)) (rawSpeed r ![0,0,0,t]) :=
    MeridianTheory.reads_forward (m hu q) (close h hu) false Reads.zero
  have c := readsConn h m hs hp hd le hu q v
  rw [bending]
  simp only [curve]
  zread [c, v]
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (speed_pos h hu).ne')

omit m hs hp hd le in
lemma lifts : LiftsOn (bend b) Set.univ := by
  obtain ⟨r,m⟩ := h.pocket_reg.lifts.mono (fun _ hu => band h hu)
  let d := 1e6*w + 1
  exact ⟨_, modelsBend h m (Reads.rep (mon d)) (ExactPrice.mon d)
    (by unfold d; karith [h.width]) (by unfold d; karith)⟩

end RenderBend

omit [Zoom] in
lemma porch [TransferTheory] [FilterTheory] [PocketTheory] [MeridianTheory] :
    ∃ p : Porch, p.Valid := by
  refine ⟨⟨metric, fun r s => curve (metric r s) s⟩, ⟨?_⟩⟩
  intro _ b w r h l σ s d hs hp hd le
  have m := modelsMetric h l hs hp hd le
  exact ⟨m, modelsBend h m hs hp hd le⟩

/-! ## Regularity of bending -/

lemma coord_price (i : Fin 4) : Price 0 (Pi.single i 1 : Vec K) :=
  price_pi_iff.mpr fun j => by
    rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero

lemma two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 2) two_ne_zero

lemma conn_price [ArcTheory] (h : b.Regular w) (hu : u ∈ floorSet w)
    {v : Vec K} (hv : Price 0 v) :
    Price (-(3*w)) (connection b.gPocket u v) := by
  have mem := band h hu
  have left := (h.pocket_reg.price_difZ mem hv).mulVec hv
  have right : Price (0-2*w+0) (grad b.gPocket u v) := by
    apply price_pi_iff.mpr
    intro i
    have row := h.pocket_reg.price_difZ mem (coord_price i)
    rw [grad, pair]
    exact ((hv.dotZ (row.mulVec hv)).div two.low).mono (by karith)
  rw [conn]
  exact ((h.pocket_inv_reg.price mem).mulVec (left.sub right)).mono (by karith)

section Regularity

variable [MeridianTheory] (h : b.Regular w)
include h

lemma speed_price (hu : u ∈ floorSet w) : Price 0 (speed b u) := by
  have f := MeridianTheory.isFrame (close h hu) false
  rw [speed, ← frame_plus]
  exact price_pi_iff.mpr fun i => price_matrix_iff.mp f.price i 0

lemma denominator (hu : u ∈ floorSet w) : ExactPrice 0 (2 * speed b u 3 ^ 2) := by
  have p : ExactPrice 0 (speed b u 3) := by
    refine ⟨(speed_price h hu).apply 3, ?_⟩
    exact (ExactPrice.real (c := 0.5) (by karith)).low.of_abs_le
      (by kshore [speed_bound h hu])
  simpa only [mul_zero, add_zero] using two.mul (p.pow 2)

lemma bend_price [ArcTheory] (y) : Price (-(1e5*w)) (bend b y) := by
  have hu := foot_in (w := w) y
  rw [bending]
  have p := conn_price h hu (speed_price h hu)
  exact ((p.apply 2).div (denominator h hu).low).mono (by karith [h.width])

variable [ArcTheory]

omit h [MeridianTheory] [ArcTheory] in
lemma foot_map {x : K} {p : ℝ} :
    Set.MapsTo foot (disc p x) (disc p (foot x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff]
  intro i
  have z : High p ((0:K)-0) := by rw [sub_zero]; exact High.zero
  fin_cases i
  · exact z
  · exact z
  · exact z
  · exact mem_disc.mp hy

attribute [local zmove] Arc.mulVecZ

omit [MeridianTheory] in
lemma arc_conn (hu : u ∈ floorSet w)
    {q v : K → Vec K} (a : Arc q) (m : Set.MapsTo q delta (disc w u)) (k : Arc v) :
    Arc (fun t => connection b.gPocket (q t) (v t)) := by
  have mem := band h hu
  have inv := (h.pocket_inv_reg.hol _ mem).arc a m
  have dg (r : K → Vec K) (hr : Arc r) : Arc (fun t => difZ b.gPocket (q t) (r t)) :=
    (h.pocket_reg.hol _ mem).arc_difZ (.disc ..) a hr m
  unfold connection pair
  zmove [k, inv, dg]

lemma bend_hol (x) : Hol (bend b) (disc w x) := by
  intro y a m
  have hu := foot_in (w := w) x
  have path : Arc (fun t => foot (y t)) := by
    unfold foot; zmove [a]
  have map : Set.MapsTo (fun t => foot (y t)) delta (disc w (foot x)) :=
    foot_map.comp m
  have g := (h.pocket_reg.hol _ (band h hu)).arc path map
  have v : Arc (fun t => speed b (foot (y t))) :=
    MeridianTheory.arc_forward g (fun _ _ => close h (foot_in _)) false (.const 0)
      (fun _ _ => by kshore)
  have c := arc_conn h hu path map v
  have k := (Arc.const (2 : K)).mul ((v.apply 3).pow 2)
  have d := k.inv (fun _ _ => (denominator h (foot_in _)).price)
    (denominator h (foot_in _)).low
  simp only [bending, div_eq_mul_inv]
  exact (c.apply 2).mul d

lemma rate [TransferTheory] [FilterTheory] : Rate (1e5*w) Set.univ (bend b) where
  hol x _ := (bend_hol h x).mono (disc_anti (by karith [h.width]))
  lifts := lifts h
  val _ _ y _ := bend_price h y

end Regularity

/-- Reverse the launch. We read the transformation of the first
column off the reversed Cartesian frame. -/
lemma respects [StaffTheory] (h : b.Regular w) : Respects b := by
  intro u hu
  let v := T.Glide.flip u
  have hv : v ∈ b.pocketBand := hu
  let f q := frame (b.gPocket q) false
  have L := StaffTheory.line h
  have unit : IsUnit (Mer.N b v) := by
    have d : (Mer.N b v * f v).det ≠ 0 := (L.staff hv false).det
    rw [det_mul] at d
    exact (isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp d).1)
  have transition : Mer.N b v * reversal = AxK.revM * Mer.N b u := by
    have e : Mer.N b v = AxK.revM * Mer.N b u * reversal := (L.bars hu).flip
    rw [e, mul_assoc, rev_sq, mul_one]
  have frame_eq : f v = reversal * f u * Mer.signs := by
    apply unit.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, transition, mul_assoc AxK.revM]
    exact (L.staff hu false).flip
  have plus (q) : speed b q = (f q).col 0 := (frame_plus ..).symm
  rw [plus, plus, show T.Glide.flip u = v from rfl, frame_eq]
  funext i
  rw [Mer.signs, col_apply, mul_diagonal, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ (-1)

end Threshold

open Threshold

public section

namespace Porch

/-- Also output the pocket-to-Cartesian Jacobian. -/
theorem jac [PocketTheory] [TransferTheory] [FilterTheory]
    [Zoom] {w : ℝ} {b : Ann K} {r : Hy (Ann ℝ)} {d : ℝ} {σ : K} {s : Hy ℝ}
    (h : b.Regular w) (l : b.Link r) (hs : Reads σ s) (hp : ExactPrice d σ)
    (hd : 0 < d) (le : 1e6*w ≤ d) :
    ModelsOn (T.Glide.jac b.pocketChart) (pocketJac r s) {u | High (100*w) (u 2)} :=
  modelsJac h l hs hp hd le

end Porch

theorem makeLocate [ArcTheory] [TransferTheory] [FilterTheory] [MeridianTheory]
    [PocketTheory] [StaffTheory] : Locate where
  read h _ l _ hx _ hr := Trial.from_link h l hx hr
  reader h := Trial.from_lifts h
  porch := porch
  bend_ok h :=
    { range := range h
      rev := rev h (respects h)
      turn := turn h
      rate := rate h }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeLocate

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
