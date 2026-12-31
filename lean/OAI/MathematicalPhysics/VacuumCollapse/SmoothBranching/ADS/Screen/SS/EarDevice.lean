module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllSSGraded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory

/-!
# Stationary operators on AF profiles

On a screen pilot, coefficients and operators preserve the Laurent-log
expansions. Comparing with the flat background improves the growth degree
by one; we can read this just from the power estimate. Use the differential
grading of the operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.EarDevice

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc AxK Grades
open scoped FastAdd

variable [Zoom] {w a : ℝ} {T : K} {p : Pilot}

/-! ## The end expansion of the metric -/

section Ray

def point (T : K) (n : KS2) (y : K) : KV 4 :=
  ktx 0 ((T/y) • n.1)

lemma point_rad {T y : K} (t : 1 ≤ T) (hy : 0 < y) (n : KS2) :
    srad (point T n y) = T/y := by
  simp only [point, srad, ksp_ktx, smul_dotProduct, dotProduct_smul, n.property,
    smul_eq_mul, mul_one, ← sq, K.sqrt_sq (div_nonneg (by linarith : 0 ≤ T) hy.le)]

lemma point_dir {T y : K} (t : 1 ≤ T) (hy : 0 < y) (n : KS2) :
    sdir (point T n y) = n.1 := by
  rw [sdir, point_rad t hy, point, ksp_ktx, inv_smul_smul₀ (by positivity)]

lemma large {r : K} (t : 1 ≤ T) (hr : 0 < r) (h : High 0 (T/r))
    {C : K} (c : Price 0 C) : C < r := by
  have cr : High 0 (C * (T/r)) := by simpa only [zero_add] using c.mul_high h
  have u := cr.abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one] at u
  have v := (abs_lt.mp u).2
  rw [← mul_div_assoc, div_lt_one hr] at v
  by_cases g : 0 ≤ C
  · exact (le_mul_of_one_le_right g t).trans_lt v
  · exact lt_trans (not_le.mp g) hr

lemma point_large {T y : K} (t : 1 ≤ T) (hy : y ∈ Neck.belt 0)
    (n : KS2) {C : K} (c : Price 0 C) : C < srad (point T n y) := by
  have h := hy.1
  rw [point_rad t h]
  exact large t (by positivity) (by rw [div_div_cancel₀ (by positivity : T ≠ 0)]; exact hy.2.1) c

lemma point_mem {T y : K} (t : 1 ≤ T) (hy : y ∈ Neck.belt 0)
    (n : KS2) : point T n y ∈ extAF w :=
  Or.inl (point_large t hy n (Price.ofNat 3)).le

lemma high_radius (t : 1 ≤ T) {y : K} (h : High 0 y) : High 0 (y * T⁻¹) := by
  have q : Price 0 T⁻¹ := Price.one.of_le (by positivity) (inv_le_one_of_one_le₀ t)
  simpa only [zero_add] using h.mul_price q

end Ray

private structure Fine {E : Type} [Prices E] [Arcs E] (f : K → E) : Prop where
  arc : Arc f
  price : ∀ y ∈ delta, Price 0 (f y)

namespace Fine

variable {E : Type} [Prices E] [Arcs E]

private lemma const {x : E} (h : Price 0 x) : Fine (fun _ => x) :=
  ⟨.const _, fun _ _ => h⟩

variable [AddCommGroup E] [Module K E] [Cart E]

private lemma add {f g : K → E} (h : Fine f) (k : Fine g) :
    Fine (fun y => f y + g y) :=
  ⟨h.arc.add k.arc, fun _ hy => (h.price _ hy).add (k.price _ hy)⟩

private lemma sub {f g : K → E} (h : Fine f) (k : Fine g) :
    Fine (fun y => f y - g y) :=
  ⟨h.arc.sub k.arc, fun _ hy => (h.price _ hy).sub (k.price _ hy)⟩

private lemma smul {f : K → K} {g : K → E} (h : Fine f) (k : Fine g) :
    Fine (fun y => f y • g y) :=
  ⟨h.arc.smul k.arc, fun _ hy => by
    simpa only [zero_add] using (h.price _ hy).smul (k.price _ hy)⟩

variable {f g : K → K}

private lemma mul (h : Fine f) (k : Fine g) : Fine (fun y => f y * g y) :=
  h.smul k

private lemma pow (h : Fine f) (n : ℕ) : Fine (fun y => f y ^ n) :=
  ⟨h.arc.pow _, fun _ hy => by simpa using (h.price _ hy).pow n⟩

variable [ArcTheory]

private lemma unit (h : Fine f) (u : Low 0 (f 0)) (y) (hy : y ∈ delta) :
    ExactPrice 0 (f y) :=
  ⟨h.price y hy, by simpa using u.add (h.arc.high_sub h.price hy zero_mem_delta)⟩

private lemma div (h : Fine f) (k : Fine g) (u : Low 0 (g 0)) :
    Fine (fun y => f y / g y) := by
  simp only [div_eq_mul_inv]
  exact h.mul ⟨k.arc.inv k.price u, fun y hy => by simpa using (k.unit u y hy).low.inv⟩

private lemma inv {f : K → KMat 4 4} (h : Fine f) (u : Low 0 (f 0).det) :
    Fine (fun y => (f y)⁻¹) := by
  have d : Fine (fun y => (f y).det) :=
    ⟨h.arc.detZ, fun _ hy => by simpa only [mul_zero] using (h.price _ hy).detZ⟩
  exact ⟨h.arc.matrix_invZ d.price u, fun _ hy => by
    simpa using (h.price _ hy).matrix_invZ (d.unit u _ hy).low⟩

omit [ArcTheory] in
private lemma ending [Neck.NeckTheory] {f : K → E} (h : Fine f) : Neck.End f :=
  .of_arc h.arc ⟨_, h.price⟩

end Fine

private lemma outer {v u : KV 4} (h : Price 0 v) (k : Price 0 u) :
    Price 0 (Matrix.vecMulVec v u) := by
  intro i j
  change Price _ (v i * u j)
  simpa only [zero_add] using (h.apply i).mul (k.apply j)

lemma axis_price {v : KV 4} (h : Price 0 v) : Price 0 (axis v) := by
  intro i
  fin_cases i
  · exact Price.zero
  · exact (h.apply 2).neg
  · exact h.apply 1
  · exact Price.zero

section
variable [AxK.Theory]

lemma spin_price {n : KV 3} (h : Price 0 n) : Price 0 (spinTerm n) := by
  have a := axis_price (Price.ktx .zero h)
  unfold spinTerm
  simpa only [zero_add] using (Price.ofNat (A := K) 2).neg.smul
    ((outer price_dt a).add (outer a price_dt))

variable [ArcTheory]

private lemma curve (hp : p.Shape) (t : 1 ≤ T) (n : KS2) :
    ∃ f : K → KMat 4 4, Fine f ∧ f 0 = keta 4 ∧
      ∀ y ∈ Neck.belt 0, p.g (point T n y) = f y := by
  obtain ⟨e, _, he, tail⟩ := hp.tail
  have np : Price 0 n.val := n.price_zero
  let z (y : K) := y * T⁻¹
  have hz : Fine z := ⟨Arc.id.mul (.const _), fun _ hy => (high_radius t (mem_delta.mp hy)).price⟩
  have mem (r) (h : High 0 r) : (r, n.val) ∈ tailDom :=
    ⟨h, by rw [n.property, sub_self]; exact High.zero⟩
  have ee : Fine (fun y => e (z y, n.val)) :=
    ⟨(he _ (mem 0 .zero)).1 (hz.arc.pair (.const _)) (by
        intro y hy
        rw [mem_disc, Prod.mk_sub_mk, sub_zero, sub_self]
        exact (high_radius t (mem_delta.mp hy)).pair .zero),
      fun _ hy => (he _ (mem _ (high_radius t (mem_delta.mp hy)))).2⟩
  refine ⟨fun y => schwarzFar p.mass (z y) n.val +
    (z y ^ 2 * p.spin) • spinTerm n.val + (z y ^ 3) • e (z y, n.val), ?_, ?_, ?_⟩
  · have m : Price 0 p.mass := by simpa using hp.mass.price.add Price.one
    have a := ((Fine.const (Price.ofNat (A := K) 2)).mul (Fine.const m)).mul hz
    have b := Price.ktx .zero np
    have s : Fine (fun y => schwarzFar p.mass (z y) n.val) :=
      ((Fine.const price_eta).add (a.smul (.const (outer price_dt price_dt)))).add
        ((a.div ((Fine.const Price.one).sub a) (by
            simp only [z, zero_mul, mul_zero, sub_zero]; exact ExactPrice.one.low)).smul
          (.const (outer b b)))
    exact (s.add (((hz.pow 2).mul (.const hp.spin.price)).smul
      (.const (spin_price np)))).add ((hz.pow 3).smul ee)
  · simp [schwarzFar, z]
  · intro y hy
    have r : (srad (point T n y))⁻¹ = z y := by
      rw [point_rad t hy.1, inv_div]
      exact div_eq_mul_inv ..
    have g : High 0 (srad (point T n y))⁻¹ := r.symm ▸ high_radius t hy.2.1
    simp only [tail _ (point_mem t hy n) g, schwarz, point_dir t hy.1, r]

lemma neck [Neck.NeckTheory] (hp : p.Shape) (t : 1 ≤ T) (n : KS2) :
    Neck.End (Ear.ray T 0 p.g n) ∧ Neck.End (Ear.ray T 0 (invG p) n) := by
  obtain ⟨f, h, e, j⟩ := curve hp t n
  have u : Low 0 (f 0).det := by rw [e, det_eta]; exact ExactPrice.one.neg.low
  unfold Ear.ray
  simp only [ neg_zero, zpow_zero, one_smul]
  exact ⟨h.ending.congr (fun y hy => (j y hy).symm),
    (h.inv u).ending.congr fun y hy => (congrArg Inv.inv (j y hy)).symm⟩

end

section
variable [AFTheory]

/-- Entire enlarged discs in the expansion zone stay in the zone. -/
lemma far_disc (t : Tuned w a T) {x y : KV 4}
    (hx : x ∈ extAF w) (z : High 0 (T / srad x)) (hy : y ∈ discAF a x) :
    y ∈ extAF w ∧ High 0 (T / srad y) := by
  obtain ⟨s, _, xs⟩ := exists_cost t.nonneg' hx
  have ys := cost_discAF xs t.nonneg hy
  have ratio : Price 0 (srad x / srad y) := by simpa using (xs.div ys).price
  have e := z.mul_price ratio
  rw [zero_add, div_mul_div_cancel₀ xs.ne_zero] at e
  have pos : 0 < srad y := lt_of_le_of_ne (K.sqrt_nonneg _) ys.ne_zero.symm
  exact ⟨Or.inl (large t.one_le pos e (Price.ofNat 3)).le, e⟩

end

structure Pair (w a : ℝ) (T : K) (p : Pilot) : Prop where
  metric : Ear w a T 0 p.g
  inv : Ear w a T 0 (invG p)

section
variable [AFTheory] [ArcTheory] [AxK.Theory] [ToolsTheory] [Neck.NeckTheory]

lemma pair (ok : Okay p w) (t : Tuned w a T) : Pair w a T p := by
  let F := ok.facts
  have g : Ear w a T 0 p.g := {
    reg := F.reg
    sta := fun x hx => (ok.good.toric x (extAF_mono ok.width hx)).time
    bounded := ⟨0, by simpa using F.g.order (Nat.zero_le _)⟩
    neck := fun n => (neck ok.good.toShape t.one_le n).1
    wide := fun x hx z =>
      (ok.good.far x (large t.one_le (srad_pos F.width hx) z (Price.ofNat 6)).le).mono
        (discAF_mono t.nonneg _)
  }
  exact ⟨g, {
    reg := F.inv_reg
    sta := fun x hx r => congrArg Inv.inv (g.sta x hx r)
    bounded := ⟨0, by
      rw [Int.cast_zero, neg_zero]
      exact F.inv.order (Nat.zero_le _)⟩
    neck := fun n => (neck ok.good.toShape t.one_le n).2
    wide := fun x hx z => (g.wide x hx z).matrix_invZ
      (fun _ hy => (F.det (far_disc t hx z hy).1).2)
  }⟩

end

variable [Tip.EarTheory]

lemma pair_zero : Pair w a T Grades.flat :=
  ⟨Ear.const _, Ear.const ((keta 4)⁻¹)⟩

/-! ## The grading test -/

def test (t : Tuned w a T) (k : ℤ) : OpGrade Unit where
  ok d m f := Ear w a T (m*k-d) (f ())
  zero := .zero
  one := by simpa using Ear.const (w := w) (p := a) (T := T) (1:K)
  half := by
    rw [Nat.cast_zero, zero_mul, sub_self]
    exact .const _
  add h g := h.add g
  neg h := h.neg
  mul := by
    intro d m e n _ _ h g
    rw [show ((m+n : ℕ) : ℤ)*k-(d+e : ℕ) = (m*k-d)+(n*k-e) by push_cast; ring]
    exact h.mul g
  D := by
    intro d m _ h i
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
    exact h.D t i

variable {E R F S : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F S] [AddCommGroup S] [Module ℝ S] [RepsCart F S]

variable {h : KV 4 → E} {k : ℤ}

lemma coord_iff :
    Ear w a T k h ↔ ∀ i, Ear w a T k (fun x => Cart.coord (h x) i) := by
  let : Fintype (Cart.Index E) := Fintype.ofFinite _
  constructor
  · intro g i
    exact (g.linear Cart.coord.toLinearMap).apply i
  · intro g
    have f : Ear w a T k (fun x => Cart.coord (h x)) := .pi g
    simpa using f.linear Cart.coord.symm.toLinearMap

variable {P : Pilot → (KV 4 → E) → KV 4 → F} {d : ℕ}

lemma Pair.run (bg : Pair w a T p) (t : Tuned w a T) (g : Graded d P)
    (e : Ear w a T k h) : Ear w a T (k-d) (P p h) := by
  let r := test t k
  have iff (d m : ℕ) (f : KV 4 → K) :
      r.ok d m (fun _ => f) ↔ Ear w a T (m*k-d) f := Iff.rfl
  have a : r.Holds (fun _ => p) :=
    ⟨fun i j => (iff ..).mpr (by simpa using bg.metric.entry i j),
      fun i j => (iff ..).mpr (by
        rw [Nat.cast_zero, zero_mul, sub_self]
        exact bg.inv.entry i j)⟩
  have b : r.cart 0 1 (fun _ => h) :=
    fun i => (iff ..).mpr (by simpa using coord_iff.mp e i)
  exact coord_iff.mpr fun i => by simpa using (iff ..).mp (g r a b i)

lemma sharpen {d : ℕ} {q : ℝ} {l : ℤ}
    (e : Ear w a T k h) (t : Tuned w a T)
    (b : BoundAF w 0 (-l+d+1) q h) :
    Ear w a T (l-d-1) h :=
  e.improve t (b := -(-(l:ℝ)+d+1)) (by simpa using b) (by push_cast; linarith)

variable [ToolsTheory]

omit [Tip.EarTheory] in
lemma pairing (ok : Okay p w) : Pairing p Grades.flat w 1 0 :=
  let f := ok.facts
  ⟨⟨⟨f.width, f.reg, f.inv_reg⟩, f.det, f.g⟩, flat_background f.width, f.g_flat⟩

variable [ArcTheory] [AFTheory] [AxK.Theory] [Neck.NeckTheory]

/-- Mapping property, with flat comparison. -/
lemma flat_result (ok : Okay p w) (t : Tuned w a T) (g : Graded d P)
    (hd : d ≤ 2) (e : Ear w a T k h) :
    Ear w a T (k-d) (P p h) ∧ Ear w a T (k-d-1) (P p h - P Grades.flat h) := by
  have r := (pair ok t).run t g e
  have f := pair_zero.run t g e
  obtain ⟨q, b⟩ := e.bounded
  exact ⟨r, sharpen (r.sub f) t (g.diff (pairing ok) e.reg
    (b.more e.reg t.nonneg' d) (by simpa))⟩

lemma metric (ok : Okay p w) (t : Tuned w a T) :
    Ear w a T (-1) (p.g - fun _ => keta 4) :=
  ((pair ok t).metric.sub (Ear.const _)).improve t (b := -1) (q := 0)
    (by rw [neg_neg]; exact ok.facts.g_flat.order (Nat.zero_le _)) (by norm_num)

lemma inv (ok : Okay p w) (t : Tuned w a T) :
    Ear w a T (-1) (fun x => (p.g x)⁻¹ - keta 4) :=
  ((pair ok t).inv.sub (Ear.const _)).improve t (b := -1) (q := 0)
    (by rw [neg_neg]; exact ok.facts.inv_flat.order (Nat.zero_le _)) (by norm_num)

lemma ops (ok : Okay p w) (t : Tuned w a T)
    (y : ∀ v, Ear w a T (-2) (L p (Y v))) :
    EarOps p w a T where
  metric := metric ok t
  inv_metric := inv ok t
  A_ear e := by
    have z := flat_result ok t graded_A le_rfl e
    rw [sub_sub] at z
    exact z
  D_ear e := by
    have z := flat_result ok t graded_D (by decide) e
    rw [sub_sub] at z
    exact z
  L_ear e := by
    have z := flat_result ok t graded_L (by decide) e
    rw [sub_sub] at z
    exact z
  LY_ear := y

end

/-! ## Relative motions

The cut-off time translations and rotations preserve both the flat
and the spherical terms of the pilot outside a fixed radius. Hence the
two-degree saving for Lie variation.
-/

section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

def gen (v : KV 4) : KMat 4 4 :=
  !![0, 0, 0, 0;
     0, 0, -v 3, v 2;
     0, v 3, 0, -v 1;
     0, -v 2, v 1, 0]

namespace Lie

variable (v : KV 4)

@[simp] lemma row (i) : gen v 0 i = 0 := by fin_cases i <;> rfl
@[simp] lemma col (i) : gen v i 0 = 0 := by fin_cases i <;> rfl

lemma tr : (gen v)ᵀ = -gen v := by
  ext i j
  change gen v j i = -gen v i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (neg_zero (G := K)).symm | exact (neg_neg _).symm

lemma mul_dt : gen v *ᵥ dt = 0 := by
  ext
  simp [Matrix.mulVec, dt, dotProduct, Fin.sum_univ_four]

lemma eta : gen v * keta 4 = keta 4 * gen v := by
  ext i j
  simp only [keta, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def space (x : KV 4) : KV 4 := ktx 0 (ksp x)

lemma mul_space (x) : gen v *ᵥ space x = gen v *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, col, zero_mul]
  rfl

lemma kill_eq (x) : kill v x = gen v *ᵥ x + v 0 • dt := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    smul_eq_mul, col, zero_mul]
  fin_cases i
  · change v 0 = _ + _ * 1
    simp
  · change v 2*x 3-v 3*x 2 = 0+0*x 1+ -v 3*x 2+v 2*x 3+_ * 0
    ring
  · change v 3*x 1-v 1*x 3 = 0+v 3*x 1+0*x 2+ -v 1*x 3+_ * 0
    ring
  · change v 1*x 2-v 2*x 1 = 0+ -v 2*x 1+v 1*x 2+0*x 3+_ * 0
    ring

lemma space_kill (x) : space (kill v x) = gen v *ᵥ x := by
  rw [kill_eq]
  funext i
  cases i using Fin.cases
  · change 0 = _
    simp [Matrix.mulVec, dotProduct]
  · rename_i i
    change (gen v *ᵥ x) i.succ + v 0 * dt i.succ = _
    rw [show dt i.succ = 0 by fin_cases i <;> rfl, mul_zero, add_zero]

lemma space_dt (x) : space x ⬝ᵥ dt = 0 := by
  simp [space, dt, dotProduct, Fin.sum_univ_four]

lemma right_mul (x) : x ᵥ* gen v = -(gen v *ᵥ x) := by
  rw [← Matrix.mulVec_transpose, tr, Matrix.neg_mulVec]

lemma skew (x) : x ⬝ᵥ gen v *ᵥ x = 0 := by
  have e := Matrix.dotProduct_mulVec x (gen v) x
  rw [right_mul, neg_dotProduct, dotProduct_comm _ x] at e
  exact eq_zero_of_neg_eq e.symm

lemma dr_eq (x) : dr x = (srad x)⁻¹ • space x := by
  funext i
  cases i using Fin.cases
  · change 0 = (srad x)⁻¹ * 0
    rw [mul_zero]
  · rfl

lemma dr_kill (x) : dr x ⬝ᵥ kill v x = 0 := by
  rw [kill_eq, ← mul_space, dr_eq, smul_dotProduct, dotProduct_add, skew,
    dotProduct_smul, space_dt, smul_zero, add_zero, smul_zero]

/-! The directional symmetry identity is checked using one-dimensional
derivatives. -/

def bracket (g : KMat 4 4) := gen v * g - g * gen v

def Symmetry (g : Ten) (x : KV 4) := HasDifZ g x (kill v x) (bracket v (g x))

variable {v} {g h : Ten} {x : KV 4}

lemma Symmetry.add (a : Symmetry v g x) (b : Symmetry v h x) :
    Symmetry v (fun x => g x + h x) x := by
  unfold Symmetry bracket
  rw [add_mul, mul_add, add_sub_add_comm]
  exact HasDifZ.add a b

lemma Symmetry.smul {f : KV 4 → K} (a : Symmetry v g x) (b : HasDifZ f x (kill v x) 0) :
    Symmetry v (fun x => f x • g x) x := by
  unfold Symmetry bracket
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have e := b.smul a
  rw [zero_smul, zero_add] at e
  exact e

lemma Symmetry.square {f : Vec}
    (a : HasDifZ f x (kill v x) (gen v *ᵥ f x)) :
    Symmetry v (fun x => KerrK.square (f x)) x := by
  unfold Symmetry bracket KerrK.square
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, right_mul]
  refine hasDifZ_matrix_iffZ.mpr fun i j => ?_
  rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.neg_apply,
    mul_neg, sub_neg_eq_add]
  exact (a.apply i).mul (a.apply j)

lemma sym_eta : Symmetry v (fun _ => keta 4) x := by
  unfold Symmetry bracket
  rw [eta, sub_self]
  exact .const _

lemma space_dif (x w) : HasDifZ space x w (space w) := by
  refine hasDifZ_pi_iff.mpr (fun i => ?_)
  cases i using Fin.cases
  · exact HasDifZ.const 0
  · rename_i i
    exact (HasDifZ.id (x := x) (v := w)).apply i.succ

lemma schwarz_def (m : K) :
    schwarz m = fun y => keta 4 + (2*m*(srad y)⁻¹) • KerrK.square dt +
      (2*m*(srad y)⁻¹ / (1-2*m*(srad y)⁻¹)) • KerrK.square (dr y) := rfl

lemma sym_schwarz [ArcTheory] [AxK.Theory] {m : K}
    (hx : 0 < srad x) (hu : 1-2*m*(srad x)⁻¹ ≠ 0) :
    Symmetry v (schwarz m) x := by
  have r : HolAt srad x :=
    let ⟨_, d⟩ := exists_low hx.ne'
    ⟨_, hol_srad d⟩
  have hs := r.hasDifZ (kill v x)
  rw [difZ_srad hx, dr_kill] at hs
  have z := hs.inv hx.ne'
  rw [neg_zero, zero_div] at z
  have d := z.smul (space_dif x (kill v x))
  rw [zero_smul, zero_add, space_kill, ← mul_space, ← Matrix.mulVec_smul] at d
  simp only [← dr_eq] at d
  have a := (HasDifZ.const (2*m)).mul z
  rw [zero_mul, mul_zero, add_zero] at a
  have b := a.div ((HasDifZ.const 1).sub a) hu
  rw [zero_mul, sub_zero, mul_zero, sub_zero, zero_div] at b
  have t : HasDifZ (fun _ => dt) x (kill v x) (gen v *ᵥ dt) := by
    rw [mul_dt]; exact .const _
  rw [schwarz_def]
  exact (sym_eta.add ((Symmetry.square t).smul a)).add ((Symmetry.square d).smul b)

open Ext Ext.EE.Spot

lemma kill_dif (v x w) : HasDifZ (kill v) x w (gen v *ᵥ w) := by
  have a := ((HasDifZ.const (gen v)).mulVecZ (HasDifZ.id (x := x) (v := w))).add
    (HasDifZ.const (v 0 • dt))
  rw [Matrix.zero_mulVec, zero_add, add_zero] at a
  rw [show kill v = _ from funext (kill_eq v)]
  exact a

lemma dv_kill (v x i j) : dv (kill v) x i j = gen v j i := by
  have a := kill_dif v x (Pi.single i 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at a
  exact (a.apply j).difZ

variable [ArcTheory]

lemma dm_eq (r : HolAt g x) (i) : dm g x i = difZ g x (Pi.single i 1) := by
  ext j k
  exact ((r.hasDifZ (Pi.single i 1)).entryZ j k).difZ

lemma dir (r : HolAt g x) (v : KV 4) : difZ g x v = ∑ i, v i • dm g x i := by
  have d : v = ∑ i, v i • (Pi.single i 1 : KV 4) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = difZ g x (∑ i, v i • (Pi.single i 1 : KV 4)) := congrArg _ d
    _ = _ := by simp only [r.difZ_dir_sum, r.difZ_dir_smul, dm_eq r]

lemma L_eq {p : Pilot} (r : HolAt p.g x) (v) :
    L p (kill v) x = difZ p.g x (kill v x) - bracket v (p.g x) := by
  have B : L p (kill v) x =
      difZ p.g x (kill v x) + (gen v)ᵀ * p.g x + p.g x * gen v := by
    ext i j
    rw [dir r]
    simp only [L, EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, dv_kill, Finset.sum_add_distrib]
    simp only [mul_comm]
  rw [B, tr, neg_mul, bracket]
  abel

end Lie

section

variable [ToolsTheory] [ArcTheory] [AFTheory] [AxK.Theory]

lemma schwarz_kill {w : ℝ} (hw : 0 ≤ w) (v : KV 4) :
    Set.EqOn (L schwarzPilot (kill v)) 0 (extAF w) := by
  intro x hx
  have xp := srad_pos hw hx
  have xr : 2 < srad x := by
    rcases hx with h|h
    · linarith
    · have a := (h.mono hw).abs_lt (ExactPrice.one (A := K)).low
      rw [abs_one] at a
      linarith [(abs_lt.mp a).1]
  have u : 1-2*1*(srad x)⁻¹ ≠ 0 := by
    rw [mul_one, ← div_eq_mul_inv]
    exact (sub_pos.mpr ((div_lt_one xp).mpr xr)).ne'
  have d := Lie.sym_schwarz (v := v) xp u
  rw [Lie.L_eq ((schwarz_okay hw).facts.reg.holAt hx)]
  exact sub_eq_zero.mpr (HasDifZ.difZ d)

end

/-! ### Profile of the generator -/

open Lie

lemma price_gen {v : KV 4} {q} (h : Price q v) : Price q (gen v) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact Price.zero | exact h.apply _ | exact (h.apply _).neg

variable {w a q s : ℝ} {T : K} {p : Pilot} {x v : KV 4}

lemma kill_ear [Tip.EarTheory] (t : Tuned w a T) (v : KV 4) :
    Ear w a T 1 (kill v) := by
  have e : Ear w a T 1 Lie.space := by
    refine .pi fun i => ?_
    cases i using Fin.cases
    · exact .zero
    · rename_i j
      exact (Note.coord j).ear t
  rw [show kill v = fun x => gen v *ᵥ Lie.space x + v 0 • dt from
    funext (fun x => by rw [kill_eq, mul_space])]
  exact (e.linear (Matrix.mulVecLin (gen v))).add ((Ear.const _).up t (by decide))

variable [AxK.Theory] [ArcTheory] [AFTheory]

omit [ArcTheory] [AFTheory] in
lemma price_kill (h : Price q v) (hs : 0 ≤ s) (r : Price (-s) (srad x)) :
    Price (q + -s) (kill v x) := by
  rw [kill_eq, ← mul_space]
  exact ((price_gen h).mulVec (Price.ktx .zero (price_srad_iff.mp r))).add
    ((h.apply 0).smul (price_dt.mono (by linarith)))

omit [AxK.Theory] in
private lemma wide {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {d : ℝ} {f : KV 4 → E} (hw : 0 ≤ w)
    (hol : ∀ x ∈ extAF 0, Hol f (discAF 0 x))
    (b : ∀ x ∈ extAF 0, ∀ s, ExactPrice (-s) (srad x) → Price (q+d*s) (f x))
    (k) : BoundAF w k d q f := by
  intro x hx s r n hn v hv
  have m := extAF_mono hw hx
  have p : ∀ y ∈ discAF 0 x, Price (q+d*s) (f y) :=
    fun y z => b y (discAF_subset le_rfl m z) s (cost_discAF r le_rfl z)
  have h := hol x m
  rw [discAF_eq r, zero_sub] at p h
  rw [add_mul, ← add_assoc]
  simpa only [neg_neg] using (SafeJet.of_disc h p).bound n hn v hv

omit [AxK.Theory] [ArcTheory] in
lemma nonneg (hw : 0 ≤ w) (hx : x ∈ extAF w) (r : ExactPrice (-s) (srad x)) :
    0 ≤ s := by
  have := r.price.le (srad_low hw hx)
  linarith

lemma kill_bound (hw : 0 ≤ w) (h : Price q v) (k : ℕ) :
    BoundAF w k (-1) q (kill v) := by
  apply wide hw
  · rw [funext (kill_eq v)]
    exact fun _ _ => (Hol.id.linear (Matrix.mulVecLin _)).add (.const _)
  · intro x hx s r
    rw [neg_one_mul]
    exact price_kill h (nonneg le_rfl hx r) r.price

/-! ### Deep end -/

omit [AxK.Theory] [ArcTheory] [AFTheory] in
lemma deep (r : ExactPrice (-s) (srad x)) (hs : 0 < s)
    {C : K} (c : Price 0 C) : C < srad x := by
  have z := (c.high (by linarith : -s < 0)).abs_lt r.low
  rw [abs_of_nonneg (show 0 ≤ srad x from K.sqrt_nonneg _)] at z
  exact (abs_lt.mp z).2

omit [AxK.Theory] [ArcTheory] [AFTheory] in
lemma deep_mem (r : ExactPrice (-s) (srad x)) (hs : 0 < s) : x ∈ extAF w :=
  Or.inl (deep r hs (Price.ofNat 3)).le

omit [AxK.Theory] [ArcTheory] [AFTheory] in
lemma deep_unit {m : K} (b : Price 0 m)
    (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    ExactPrice 0 (1-2*m*(srad x)⁻¹) :=
  ExactPrice.one.sub (((Price.ofNat 2).mul b).mul r.low.inv |>.high (by linarith))

omit [AxK.Theory] [ArcTheory] in
lemma cost (r : ExactPrice (-s) (srad x)) {y} (hy : y ∈ disc (-s) x) :
    ExactPrice (-s) (srad y) :=
  cost_discAF r (le_refl 0) (by rwa [discAF_eq r, zero_sub])

lemma deep_schwarz {m : K} (b : Price 0 m)
    (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    Hol (schwarz m) (disc (-s) x) := by
  rw [schwarz_def]
  simp only [div_eq_mul_inv]
  have a := (Hol.const (2*m)).mul ((hol_srad r.low).inv fun _ hy => cost r hy)
  have d := ((Hol.const 1).sub a).inv fun _ hy => deep_unit b (cost r hy) hs
  exact ((Hol.const _).add (a.smul (.const _))).add ((a.mul d).smul
    (fun _ u z i j => ((hol_dr r.low u z).apply i).mul ((hol_dr r.low u z).apply j)))

omit [ArcTheory] [AFTheory] in
lemma deep_price (hp : p.Shape) (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    Price (2*s) (p.g x - schwarz p.mass x) := by
  have hx : 0 < srad x := deep r hs .zero
  have z : Price s (srad x)⁻¹ := by simpa using r.low.inv
  have n : sdir x ⬝ᵥ sdir x = 1 := by
    have a := dr_dot_self hx
    simp only [dotProduct, Fin.sum_univ_succ] at a ⊢
    change 0*0+_ = _ at a
    rw [zero_mul, zero_add] at a
    exact a
  have np : Price 0 (sdir x) := KSph.price_zero (⟨_, n⟩ : KS2)
  obtain ⟨e, _, b, t⟩ := hp.tail
  have m : ((srad x)⁻¹, sdir x) ∈ tailDom := ⟨z.high hs, by rw [n, sub_self]; exact High.zero⟩
  have a := ((z.pow 2).mul hp.spin.price).smul (spin_price np)
  simp only [t x (deep_mem r hs) (z.high hs)]
  rw [add_assoc, add_sub_cancel_left]
  exact (a.mono (by norm_num)).add (((z.pow 3).smul (b _ m).2).mono
    (by push_cast; linarith))

lemma L_price (hp : p.Shape) (h : Price q v)
    (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    Price (q+2*s) (L p (kill v) x) := by
  have b : Price 0 p.mass := by simpa using hp.mass.price.add Price.one
  have g := hp.far x (deep r hs (Price.ofNat 6)).le
  rw [discAF_eq r, zero_sub] at g
  have f := deep_schwarz b r hs
  have pg : HolAt p.g x := ⟨_, g⟩
  have pf : HolAt (schwarz p.mass) x := ⟨_, f⟩
  have d := (g.sub f).price_difZ_disc
    (fun _ hy => deep_price hp (cost r hy) hs) mem_disc_self (price_kill h hs.le r.price)
  have e := HasDifZ.difZ
    (sym_schwarz (v := v) (deep r hs .zero) (deep_unit b r hs).ne_zero)
  rw [pg.difZ_sub pf, e] at d
  rw [L_eq pg, ← sub_sub_sub_cancel_right _ _ (bracket v (schwarz p.mass x))]
  refine (d.mono (by linarith)).sub ?_
  unfold bracket
  rw [sub_sub_sub_comm, ← mul_sub, ← sub_mul]
  have p := deep_price hp r hs
  have a := price_gen h
  exact (a.mul p).sub ((p.mul a).mono (by linarith))

/-! ### Cutoff -/

omit [AxK.Theory] [ArcTheory] [AFTheory] in
lemma cut_one (hx : 8 ≤ srad x) : yCut x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

section
variable [ElemTheory]

omit [ArcTheory] in
lemma cut_hol (x : KV 4) (hx : x ∈ extAF 0) : Hol yCut (discAF 0 x) := by
  obtain ⟨s, h, r⟩ := exists_cost le_rfl hx
  rw [discAF_eq r, zero_sub]
  rcases h.eq_or_lt with e|e
  · subst s
    rw [neg_zero] at r ⊢
    refine (hol_smoothTransition (srad x-7)).comp
      ((hol_srad r.low).sub (.const _)) (fun y hy => ?_)
    rw [mem_disc, sub_sub_sub_cancel_right]
    obtain ⟨q, u, b⟩ := mem_disc.mp hy
    exact ⟨q, u, price_srad_sub b⟩
  exact (Hol.const 1).congr
    (fun y hy => (cut_one (deep (cost r hy) e (.ofNat 8)).le).symm)

lemma cut_bound (hw : 0 ≤ w) (k : ℕ) : BoundAF w k 0 0 yCut :=
  wide hw cut_hol (fun _ _ _ _ => by rw [zero_mul, zero_add]; exact Price.smoothTransition _) k

lemma cut_ear [Tip.EarTheory] (t : Tuned w a T) : Ear w a T 0 yCut := by
  have h0 : RegAF 0 yCut :=
    ⟨((model_srad.lifts.restrict _).sub (.const _)).smoothTransition, cut_hol⟩
  have e : Ear w a T 0 (fun _ => (1:K)) := Ear.const _
  refine ⟨h0.mono t.nonneg', ?_, ⟨0, ?_⟩, ?_, ?_⟩
  · intro x _ s
    rw [yCut, yCut, srad_shiftT]
  · rw [Int.cast_zero, neg_zero]
    exact cut_bound t.nonneg' 0
  · intro n
    refine (e.neck n).congr (fun y hy => ?_)
    simp only [Ear.ray]
    rw [show ktx _ _ = point T n y from rfl,
      cut_one (point_large t.one_le hy n (.ofNat 8)).le]
  · intro x hx _
    exact (cut_hol x (extAF_mono t.nonneg' hx)).mono (discAF_mono t.nonneg _)

end

/-! ### Improvement at the end -/

variable [ToolsTheory] [Tip.EarTheory] [Neck.NeckTheory]

lemma lie_kill_aux (ok : Okay p w) (t : Tuned w a T) {f : Vec}
    (ear : Ear w a T 1 f) (v : KV 4)
    (eq : ∀ x, 8 ≤ srad x → f x = kill v x) :
    Ear w a T (-2) (L p f) := by
  obtain ⟨q, hv⟩ := exists_price v
  have i : Ear w a T 0 (L p f) := (pair ok t).run t Grades.graded_L ear
  obtain ⟨u, b⟩ := i.bounded
  refine i.improve t (b := -2) (q := min u q) ?_ (by norm_num)
  rw [neg_neg]
  refine BoundAF.of_val fun x hx s r => ?_
  rcases (nonneg t.nonneg' hx r).eq_or_lt with e|e
  · subst s
    exact (b.val hx r).mono (by simpa only [mul_zero, add_zero] using min_le_left u q)
  · have g : L p f x = L p (kill v) x :=
      Grades.graded_L.congr .rfl (Filter.eventually_of_mem (discAF_mem x 0)
        (fun y hy => eq y (deep (cost_discAF r le_rfl hy) e (.ofNat 8)).le))
    rw [g]
    exact (L_price ok.good.toShape hv r e).mono
      (add_le_add (min_le_right _ _) le_rfl)

lemma lie_kill_ear (ok : Okay p w) (t : Tuned w a T) (v) :
    Ear w a T (-2) (L p (kill v)) :=
  lie_kill_aux ok t (kill_ear t v) v (fun _ _ => rfl)

lemma lie_y_ear [ElemTheory] (ok : Okay p w) (t : Tuned w a T) (v) :
    Ear w a T (-2) (L p (Y v)) :=
  lie_kill_aux ok t ((cut_ear t).smul (kill_ear t v)) v
    (fun x h => by rw [Y, cut_one h, one_smul])

end

section

open ZoomCalc

theorem provider [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
    [Neck.NeckTheory] [Tip.EarTheory] [ToolsTheory] :
    EarOpsTheory where
  ops ok h i j :=
    let t : Tuned _ _ _ := ⟨h, i, j⟩
    ops ok t (lie_y_ear ok t)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.EarDevice.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.EarDevice
