module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch.Rulings

/-!
# Resolving tensors by tilted null squares

AdS stage geometry. Dictionary construction and `PorchTheory` assembly.

Given a place in the time-window, we transform covectors to a frame
in its nearly-round ruling chart that resolves the angular tilt
separation. We show actual null squares are in good position, and
use a Gram system to compute smooth coefficients there, with
quantitative control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KGrow KArith KArith.Vector RealArith

/-!
# Recovering a bilinear form from measurements on a grid

Idealized covectors in the near-coincidence regime of the family of
optical functions. We give a quantitative proof of the interpolation
rank we need, testing against the 27 tilts. It won't require choosing
charts on the sphere.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open scoped FastAdd FastOrder

/-! ## Projection to the screen -/

namespace Radial
variable {n : KV 4}

lemma across_neg (n v : KV 4) : across n (-v) = -across n v := by
  simp only [across, Pi.neg_apply, dotProduct_neg]
  kmodule K

lemma across_add (n v u : KV 4) : across n (v+u) = across n v + across n u := by
  simp only [across, Pi.add_apply, dotProduct_add]
  kmodule K

lemma across_sub (n v u : KV 4) : across n (v-u) = across n v - across n u := by
  simp only [sub_eq_add_neg, across_add, across_neg]

variable [AxK.Theory]

lemma across_time (h : Radial n) (v) : across n v 0 = 0 := by
  simp [across, dt_zero, h.time]

lemma across_orth (h : Radial n) (v) : n ⬝ᵥ across n v = 0 := by
  simp [across, dotProduct_sub, dotProduct_smul, h.orth', h.dot]

lemma across_inner {v : KV 4} (t : v 0 = 0) (o : n ⬝ᵥ v = 0) (u) :
    across n u ⬝ᵥ v = u ⬝ᵥ v := by
  simp [across, sub_dotProduct, smul_dotProduct, dt_dotProduct, t, o]

lemma across_cap (h : Radial n) {b : K} {v} (c : Cap b v) :
    Cap (6*b) (across n v) :=
  ((c.sub ((c 0).smul dt_small)).sub ((h.small.dot c).smul h.small)).mono (by karith)

lemma e0 : E 0 = dt := by
  funext i
  have h := dt_dotProduct (E i)
  rw [E, dotProduct_single, mul_one] at h
  rw [h, E, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm (a:=i)]

end Radial

/-! ## The grid -/

namespace Grid

def reach (t : Tilt) : KV 4 := ktx 0 t.ell

lemma reach_cap (t : Tilt) : Cap 1 (reach t) := by
  refine Fin.cases (Cap.zero.mono (by karith)) (fun i => ?_)
  change Cap 1 (Tilt.ell t i)
  unfold Tilt.ell
  cases t i
  · exact Cap.zero.mono (by karith)
  · exact sign_cap _

def spoke (n : KV 4) (t : Tilt) := across n (reach t)

def model (n v : KV 4) := dt + v - ((v ⬝ᵥ v)/2) • n

variable {n : KV 4}

def Test (n v : KV 4) :=
  (∃ t, spoke n t = v) ∧ ∃ t, spoke n t = -v

lemma covered {v : KV 4} (w : v 0 = 0) (h : ∀ i, v i = 1 ∨ v i = -1 ∨ v i = 0) :
    ∃ t, spoke n t = across n v := by
  have e : Tilt.ell (Tilt.snap (ksp v)) = ksp v := by
    funext i
    have a : ksp v i = 1 ∨ ksp v i = -1 ∨ ksp v i = 0 := h i.succ
    simp only [Tilt.ell, Tilt.snap]
    split_ifs <;> first | exact Eq.symm ‹_› | grind
  refine ⟨Tilt.snap (ksp v), ?_⟩
  rw [spoke, reach, e, ←w, ktx_ksp]

lemma of_letters {v : KV 4} (w : v 0 = 0) (h : ∀ i, v i = 1 ∨ v i = -1 ∨ v i = 0) :
    Test n (across n v) := by
  refine ⟨covered w h, ?_⟩
  rw [←Radial.across_neg]
  apply covered (by simp [w])
  intro i; rcases h i with e|e|e <;> simp [e]

def axis (n : KV 4) (i : Fin 3) := across n (E i.succ)

lemma center : Test n 0 := by
  simpa [across] using (of_letters (n:=n) (v:=0) rfl (by simp))

lemma single (i) : Test n (axis n i) :=
  of_letters (by simp [E]) (by intro k; simp only [E, Pi.single_apply]; split <;> simp)

lemma both {i j} (h : i ≠ j) : Test n (axis n i + axis n j) := by
  rw [axis, axis, ←Radial.across_add]
  apply of_letters (by simp [E])
  intro k; simp only [E, Pi.single_apply, Pi.add_apply]
  split_ifs with a b
  · exact (h (Fin.succ_inj.mp (a.symm.trans b))).elim
  all_goals simp

lemma difference (i j) : Test n (axis n i - axis n j) := by
  rw [axis, axis, ←Radial.across_sub]
  apply of_letters (by simp [E])
  intro k; simp only [E, Pi.single_apply, Pi.sub_apply]
  split_ifs <;> simp

lemma axis_sub (n : KV 4) (i) : axis n i = E i.succ - n i.succ • n := by
  simp [axis, across, E]

lemma unit (h : Radial n) : ∑ i : Fin 3, (n i.succ)^2 = 1 := by
  simpa only [dotProduct, Fin.sum_univ_succ, h.time, zero_mul, zero_add, sq] using h.dot

lemma relation (h : Radial n) : ∑ i, n i.succ • axis n i = 0 := by
  have v := rebuild n
  rw [Fin.sum_univ_succ, h.time, zero_smul, zero_add] at v
  simp only [axis_sub, smul_sub, smul_smul, ←sq, Finset.sum_sub_distrib]
  rw [←v, ←Finset.sum_smul, unit h, one_smul, sub_self]

variable [AxK.Theory]

lemma gram (h : Radial n) (i j) :
    axis n i ⬝ᵥ axis n j = (if i=j then 1 else 0) - n i.succ * n j.succ := by
  rw [axis, Radial.across_inner (v:=axis n j) (h.across_time _) (h.across_orth _), axis_sub]
  simp [E, Pi.single_apply, mul_comm, eq_comm]

lemma two (h : Radial n) :
    ∃ i j, i ≠ j ∧ 0.5 ≤ axis n i ⬝ᵥ axis n i ∧ 0.5 ≤ axis n j ⬝ᵥ axis n j := by
  let q (i) := axis n i ⬝ᵥ axis n i
  have g i : q i = 1 - (n i.succ)^2 := by rw [sq]; simpa using gram h i i
  have a i : q i ≤ 1 := by karith [g i, sq_nonneg (n i.succ)]

  have w : q 0 + q 1 + q 2 = 2 := by
    have t := unit h
    rw [Fin.sum_univ_three] at t
    karith [t, g 0, g 1, g 2]
  change ∃ i j, _ ∧ 0.5 ≤ q i ∧ 0.5 ≤ q j
  rcases le_total (q 0) 0.5 with b | b
  · exact ⟨1, 2, by decide, by karith [b, w, a 2], by karith [b, w, a 1]⟩
  rcases le_total (q 1) 0.5 with c | c
  · exact ⟨0, 2, by decide, b, by karith [c, w, a 0]⟩
  · exact ⟨0, 1, by decide, b, c⟩

lemma spoke_cap (h : Radial n) (t) : Cap 6 (spoke n t) :=
  (h.across_cap (reach_cap t)).mono (by karith)

lemma Test.norm {v} (p : Test n v) (h : Radial n) : Cap 200 (v ⬝ᵥ v) := by
  obtain ⟨t, rfl⟩ := p.1
  exact ((spoke_cap h t).dot (spoke_cap h t)).mono (by karith)

lemma model_cap (h : Radial n) (t) : Cap 200 (model n (spoke n t)) := by
  have v := spoke_cap h t
  have d := v.dot v
  have k : Cap 100 ((spoke n t ⬝ᵥ spoke n t)/2) :=
    .both (by karith [d.lo]) (by karith [d.hi])
  exact ((Radial.dt_small.add v).sub (k.smul h.small)).mono (by karith)

end Grid

/-! ## Interpolating -/

open Grid

def form (B : KMat 4 4) (v w : KV 4) := v ⬝ᵥ (B *ᵥ w)

section
variable (B : KMat 4 4)

lemma left_add (v u w) : form B (v+u) w = form B v w + form B u w := add_dotProduct ..

lemma right_add (v u w) : form B v (u+w) = form B v u + form B v w := by
  rw [form, Matrix.mulVec_add, dotProduct_add]; rfl

lemma left_sub (v u w) : form B (v-u) w = form B v w - form B u w := sub_dotProduct ..

lemma right_sub (v u w) : form B v (u-w) = form B v u - form B v w := by
  rw [form, Matrix.mulVec_sub, dotProduct_sub]; rfl

lemma left_mul (a : K) (v u) : form B (a • v) u = a * form B v u := smul_dotProduct ..

lemma right_mul (v) (a : K) (u) : form B v (a • u) = a * form B v u := by
  rw [form, Matrix.mulVec_smul, dotProduct_smul]; rfl

lemma entry (i j) : form B (E i) (E j) = B i j := by simp [form, E]

end

/-- If all the measurements nearly vanish. -/
structure Obscure (n : KV 4) (B : KMat 4 4) : Prop where
  radial : Radial n
  sym : B.IsSymm
  screen (t) : Cap (1/10^30) (form B (model n (spoke n t)) (model n (spoke n t)))
  mark : Cap (1/10^30) (form B dt n)

namespace Obscure

variable {n : KV 4} {B : KMat 4 4} (h : Obscure n B) {v w : KV 4}
include h

lemma flip (v u) : form B v u = form B u v := sym_pair h.sym v u

def even (n : KV 4) (B : KMat 4 4) (v) :=
  form B v v - (v ⬝ᵥ v)*form B dt n + (v ⬝ᵥ v)^2 / 4 * form B n n

def odd (n : KV 4) (B : KMat 4 4) (v) :=
  2 * form B dt v - (v ⬝ᵥ v)*form B v n

lemma split (v) :
    form B (model n v) (model n v) =
    form B dt dt + even n B v + odd n B v := by
  simp only [model, left_sub, left_add, right_sub, right_add, left_mul, right_mul, even, odd]
  rw [h.flip n v, h.flip n dt, h.flip v dt]; karith

lemma tt : Cap (1/10^30) (form B dt dt) := by
  obtain ⟨t, e⟩ := (center (n:=n)).1
  simpa [e, model] using h.screen t

lemma isolate (p : Test n v) :
    Cap (1/10^29) (even n B v) ∧ Cap (1/10^29) (odd n B v) := by
  have a : even n B (-v) = even n B v := by simp [even, form, Matrix.mulVec_neg]
  have b : odd n B (-v) = -odd n B v := by
    simp only [odd, form, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
    karith
  obtain ⟨t, e⟩ := p.1
  obtain ⟨r, d⟩ := p.2
  have x := h.screen t; have y := h.screen r
  rw [e, h.split] at x
  rw [d, h.split, a, b] at y

  exact ⟨.both (by karith [x.lo, y.lo, h.tt.hi]) (by karith [x.hi, y.hi, h.tt.lo]),
    .both (by karith [x.lo, y.hi]) (by karith [x.hi, y.lo])⟩

lemma even_mixed (pv : Test n v) (pw : Test n w)
    (a : Test n (v+w)) (b : Test n (v-w)) :
    Cap (1/10^28) (((v ⬝ᵥ v)*(w ⬝ᵥ w) + 2*(v ⬝ᵥ w)^2) * form B n n) := by
  have p := (h.isolate pv).1.add (h.isolate pw).1
  have d := ((h.isolate a).1.add (h.isolate b).1).sub (p.add p)
  refine ((congrArg (Cap _) ?_).mp d).mono (by karith)
  simp only [even, left_add, right_add, left_sub, right_sub, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm w v]
  karith

lemma odd_mixed (pw : Test n w) (a : Test n (v+w)) (b : Test n (v-w)) :
    Cap (1/10^28) ((v ⬝ᵥ v)*form B w n + 2*(v ⬝ᵥ w)*form B v n) := by
  have c := (h.isolate a).2
  have d := (h.isolate b).2
  have half : Cap 1 ((1:K)/2) := .both (by karith) (by karith)
  have p := (h.isolate pw).2.sub (half.mul (c.sub d))
  refine ((congrArg (Cap _) ?_).mp p).mono (by karith)
  simp only [odd, left_add, right_add, left_sub, right_sub, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm w v]
  karith

omit h in
lemma extract {p z x : K} (d : Cap p (z*x)) (u : 0.2 ≤ z) :
    Cap (5*p) x := by
  have w := d.abs
  rw [abs_mul, abs_of_pos (by karith [u] : 0 < z)] at w
  change |x| ≤ _
  karith [w, u * abs_nonneg x]

variable [AxK.Theory]

lemma nn : Cap (1/10^27) (form B n n) := by
  obtain ⟨i, j, g, a, b⟩ := two h.radial
  have p := h.even_mixed (single i) (single j) (both g) (difference i j)
  refine (extract p ?_).mono (by karith)
  karith [a, b, a*b, sq_nonneg (axis n i ⬝ᵥ axis n j)]

lemma mixed_axes (i j) :
    Cap (1/10^28)
      ((1 - n i.succ ^ 2)*form B (axis n j) n -
       (2*n j.succ)*(n i.succ*form B (axis n i) n) -
       if i=j then (1-3*n j.succ ^ 2)*form B (axis n j) n else 0) := by
  split
  · next d =>
      subst i
      apply Cap.both <;> karith
  · next d =>
      have x := h.odd_mixed (single j) (both d) (difference i j)
      rw [gram h.radial, gram h.radial, ite_eq_left rfl, ite_eq_right d] at x
      apply (congrArg (Cap _) _).mp x
      karith

lemma axial (j) : Cap (1/10^26) (form B (axis n j) n) := by
  -- Sum over i the mixed odd constraints, using the linear relation
  -- among the three axes.
  have rel : ∑ i, n i.succ * form B (axis n i) n = 0 := by
    simp only [form, ←smul_eq_mul (α:=K), ←smul_dotProduct, ←sum_dotProduct]
    rw [relation h.radial, zero_dotProduct]
  have p := Cap.sum Finset.univ (fun i => h.mixed_axes i j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul,
    ←Finset.mul_sum, rel, Finset.sum_sub_distrib, unit h.radial,
    Fintype.sum_ite_eq'] at p
  have q : Cap ((3:ℕ) * (1/10^28)) ((1 + 3*n j.succ ^ 2)*form B (axis n j) n) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at p
    exact (congrArg (Cap _) (by karith)).mp p
  exact (extract q (by karith [sq_nonneg (n j.succ)])).mono (by karith)

lemma dt_axis (i) : Cap (1/10^22) (form B dt (axis n i)) := by
  have p := (h.isolate (single i)).2
  unfold odd at p
  exact (extract (p.plus (((single i).norm h.radial).mul (h.axial i))) (by karith)).mono
    (by karith)

lemma diag (pv : Test n v) : Cap (1/10^20) (form B v v) := by
  have a := pv.norm h.radial
  have b : Cap (10^5) ((v ⬝ᵥ v)^2/4) := by
    have c := a.mul a
    exact .both (by karith [c.lo]) (by karith [c.hi])
  have p := (h.isolate pv).1.sub (b.mul h.nn)
  rw [even, add_sub_cancel_right] at p
  exact (p.plus (a.mul h.mark)).mono (by karith)

lemma axes (i j) : Cap (1/10^18) (form B (axis n i) (axis n j)) := by
  have p := h.diag (difference i j)
  rw [left_sub, right_sub, right_sub, h.flip (axis n j) (axis n i)] at p
  have a := h.diag (single i); have b := h.diag (single j)
  exact .both (by karith [p.hi, a.lo, b.lo]) (by karith [p.lo, a.hi, b.hi])

lemma mixed (i) : Cap (1/10^16) (form B dt (E i)) := by
  cases i using Fin.cases
  · rw [Radial.e0]
    exact h.tt.mono (by karith)
  · rename_i i
    have p := h.dt_axis i
    rw [axis_sub, right_sub, right_mul] at p
    exact (p.plus ((h.radial.small i.succ).mul h.mark)).mono (by karith)

lemma cap : Cap (1/10^14) B := by
  intro i j
  rw [←entry B i j]
  cases i using Fin.cases
  · rw [Radial.e0]; exact (h.mixed j).mono (by karith)
  rename_i i
  cases j using Fin.cases
  · rw [Radial.e0, h.flip]; exact (h.mixed i.succ).mono (by karith)

  rename_i j
  have q (k) : E (Fin.succ k) = axis n k + n k.succ • n := by
    rw [axis_sub, sub_add_cancel]
  rw [q i, q j, left_add, left_mul, right_add, right_add,
    right_mul, right_mul, h.flip n (axis n j)]
  have a := h.radial.small i.succ
  have b := h.radial.small j.succ
  exact (((h.axes i j).add (b.mul (h.axial i))).add
    (a.mul ((h.axial j).add (b.mul h.nn)))).mono (by karith)

end Obscure

end

/-!
# Constructing a right inverse for the spanning problem

We use null squares in the good frame, augment the dictionary with
an extra column and skew tests, forming a matrix A. We solve with
the inverse Gram matrix, analytically.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open scoped FastAdd FastOrder

/-! ## A quantitative right inverse -/

abbrev Entry := Fin 4 × Fin 4

variable {ι : Type}

/-- Quantitative full row rank, by a gap test. -/
def Spans (A : Matrix Entry ι K) : Prop :=
  ∀ v, Cap 1 v → Cap (1/10^45) (Aᵀ *ᵥ v) → Cap 0.5 v

variable [Fintype ι]

def gram (A : Matrix Entry ι K) := A * Aᵀ

def right (A : Matrix Entry ι K) := Aᵀ * (gram A)⁻¹

namespace Spans

variable {A : Matrix Entry ι K} (h : Spans A)
include h

lemma gap {v} (p : Cap 1 v) (q : Cap (1/10^100) (gram A *ᵥ v)) : Cap 0.5 v := by
  apply h _ p
  have d : Cap (16/10^100) (v ⬝ᵥ (gram A *ᵥ v)) := by
    refine (Cap.sum _ (fun i => (p i).mul (q i))).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    karith
  rw [gram, ←Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ←Matrix.mulVec_transpose] at d
  intro i
  have a := Finset.single_le_sum (f := fun j => (Aᵀ *ᵥ v) j * (Aᵀ *ᵥ v) j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ ?_)
  · rw [sq]
    exact a.trans (d.hi.trans (by karith))
  · karith

lemma bound (v) {b} (q : Cap b (gram A *ᵥ v)) : Cap (10^100*b) v := by
  obtain ⟨i, p⟩ := Cap.attained v
  apply p.mono
  by_contra! n
  have d : 0 < |v i| := by karith [n, (q i).nonneg]
  have y : Cap (|v i|⁻¹) (|v i|⁻¹) := (abs_of_pos (inv_pos.mpr d)).le
  have w : Cap 1 (|v i|⁻¹ • v) := by
    exact (y.smul p).mono (inv_mul_cancel₀ d.ne').le
  have c := h.gap w (by
    rw [Matrix.mulVec_smul]
    apply (y.smul q).mono
    apply (inv_mul_le_iff₀ d).mpr
    karith [n])
  have l := (c i).abs
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr d),
    inv_mul_cancel₀ d.ne'] at l
  karith [l]

lemma unit : IsUnit (gram A).det := by
  apply isUnit_iff_ne_zero.mpr
  intro z
  obtain ⟨v, t, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  apply t
  funext i
  have d := h.bound v (e.symm ▸ Cap.zero) i
  rw [mul_zero] at d
  exact abs_nonpos_iff.mp d

lemma id : A * right A = 1 := by
  rw [right, ←Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (gram A) h.unit

lemma inv : Price 0 (gram A)⁻¹ := by
  intro i j
  have q : Cap 1 (gram A *ᵥ ((gram A)⁻¹.col j)) := by
    intro k
    change Cap _ ((gram A * (gram A)⁻¹) k j)
    rw [Matrix.mul_nonsing_inv _ h.unit, Matrix.one_apply]
    split <;> apply Cap.both <;> karith
  exact (h.bound _ q i).scalar (by kgrow [])

lemma sharp (p : Price 0 (gram A)) : ExactPrice 0 (gram A).det := by
  have a := price_det p
  have b := price_det h.inv
  have d := congrArg Matrix.det (Matrix.mul_nonsing_inv _ h.unit)
  rw [mul_zero] at a b
  rw [Matrix.det_mul, Matrix.det_one] at d
  kgrow [a, b, d]

end Spans

/-! ## Dictionary -/

open Matrix KerrK

abbrev Color := Option Tilt ⊕ Entry

def crossbar (n : KV 4) : KMat 4 4 :=
  vecMulVec dt n + vecMulVec n dt

def skew (a : Entry) :=
  vecMulVec (E a.1) (E a.2) - vecMulVec (E a.2) (E a.1)

def sample (n : KV 4) (w : Tilt → KV 4) : Color → KMat 4 4
  | .inl (.some t) => square (w t)
  | .inl .none => crossbar n
  | .inr a => skew a

def dictionary (n : KV 4) (w : Tilt → KV 4) : Matrix Entry Color K :=
  of fun a c => sample n w c a.1 a.2

section
variable (v : Entry → K)

def mat : KMat 4 4 := of fun i j => v (i, j)

lemma outer_dot (x y : KV 4) :
    (fun a : Entry => vecMulVec x y a.1 a.2) ⬝ᵥ v = form (mat v) x y := by
  simp only [form, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [vecMulVec_apply, mat, of_apply]
  karith

def symPart := mat v + (mat v)ᵀ

lemma form_sym (x y) :
    form (symPart v) x y = form (mat v) x y + form (mat v) y x := by
  simp only [form, symPart, add_mulVec, dotProduct_add]
  rw [transpose_pair (mat v) y x, dotProduct_comm (_ *ᵥ _) x]

end

structure Focus (n : KV 4) (w : Tilt → KV 4) : Prop where
  radial : Radial n
  sharp (t) : Cap (1/10^50) (Grid.model n (Grid.spoke n t) - w t)

namespace Focus

variable [AxK.Theory] {n : KV 4} {w : Tilt → KV 4} (h : Focus n w)
include h

lemma cap (t) : Cap 300 (w t) :=
  ((h.sharp t).rev.plus (Grid.model_cap h.radial _)).mono (by karith)

lemma price (t) : Price 0 (w t) :=
  fun i => (h.cap t i).scalar (by kgrow [])

lemma spans : Spans (dictionary n w) := by
  intro v p q
  have screen t : Cap (1/10^30)
      (form (symPart v) (Grid.model n (Grid.spoke n t)) (Grid.model n (Grid.spoke n t))) := by
    have a : Cap (1/10^45) (form (mat v) (w t) (w t)) := by
      rw [←outer_dot]
      exact q (.inl (some t))
    have m : Cap 1 (mat v) := fun i j => p (i, j)
    have b := (h.cap t).dot (m.mv (h.sharp t))
    rw [mulVec_sub, dotProduct_sub] at b
    have c := (h.sharp t).dot (m.mv (Grid.model_cap h.radial t))
    rw [sub_dotProduct] at c
    have d := c.plus (b.plus a)
    rw [form_sym]
    exact (d.add d).mono (by karith)

  have mark : Cap (1/10^30) (form (symPart v) dt n) := by
    rw [form_sym, ←outer_dot, ←outer_dot, ←add_dotProduct]
    exact (q (.inl none)).mono (by karith)
  have sym : (symPart v).IsSymm := by
    rw [symPart, Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]
  have s := Obscure.cap ⟨h.radial, sym, screen, mark⟩
  rintro ⟨i, j⟩
  have x : Cap (1/10^14) (v (i, j)+v (j, i)) := s i j
  have y : Cap (1/10^45) (v (i, j)-v (j, i)) := by
    change Cap _ (mat v i j - mat v j i)
    rw [←entry (mat v) i j, ←entry (mat v) j i, ←outer_dot, ←outer_dot, ←sub_dotProduct]
    exact q (.inr (i, j))
  exact .both (by karith [x.lo, y.lo]) (by karith [x.hi, y.hi])

end Focus

/-! ## Reconstruction in a frame -/

def congruence (C : KMat 4 4) : Matrix Entry Entry K :=
  of fun a b => C a.1 b.1 * C a.2 b.2

def recipe (n : KV 4) (w : Tilt → KV 4) (C : KMat 4 4) :=
  right (dictionary n w) * congruence C

def flat (X : KMat 4 4) (a : Entry) := X a.1 a.2

lemma congruence_mv (C X) : congruence C *ᵥ flat X = flat (C * X * Cᵀ) := by
  rw [Matrix.mul_assoc]
  funext a
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, congruence, of_apply,
    flat, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by karith

lemma raw {n w} (h : Spans (dictionary n w)) (C X : KMat 4 4) :
    C * X * Cᵀ = ∑ c, (recipe n w C *ᵥ flat X) c • sample n w c := by
  have d : flat (C * X * Cᵀ) = dictionary n w *ᵥ (recipe n w C *ᵥ flat X) := by
    rw [recipe, mulVec_mulVec, ←Matrix.mul_assoc, h.id, Matrix.one_mul, congruence_mv]
  ext i j
  rw [Matrix.sum_apply]
  refine (congrFun d (i, j)).trans ?_
  rw [mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm (sample n w c i j) _

lemma clean {X M W : KMat 4 4} (hx : X.IsSymm) (hm : M.IsSymm) (hw : Wᵀ = -W)
    (e : X = M + W) : X = M := by

  have f := congrArg transpose e
  rw [hx.eq, transpose_add, hm.eq, hw] at f
  ext i j
  have a : X i j = M i j + W i j := congrFun (congrFun e i) j
  have b : X i j = M i j + -W i j := congrFun (congrFun f i) j
  karith [a, b]

lemma symmetric_expansion {n w} (h : Spans (dictionary n w)) (C) {X : KMat 4 4}
    (hx : X.IsSymm) :
    let v := recipe n w C *ᵥ flat X
    C * X * Cᵀ =
      v (.inl none) • crossbar n + ∑ t, v (.inl (some t)) • square (w t) := by
  intro v
  have d := raw h C X
  rw [Fintype.sum_sum_type, Fintype.sum_option] at d
  refine clean ?_ ?_ ?_ d
  · rw [Matrix.IsSymm, transpose_mul, transpose_mul, hx.eq, transpose_transpose, Matrix.mul_assoc]
  · have b : (crossbar n)ᵀ = crossbar n := by
      rw [crossbar, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
    have s (a : KV 4) : (square a)ᵀ = square a := transpose_vecMulVec a a
    simp only [Matrix.IsSymm, transpose_add, transpose_sum, transpose_smul, b, s]
  · have k a : (sample n w (.inr a))ᵀ = -sample n w (.inr a) := by
      simp only [sample, skew, transpose_sub, transpose_vecMulVec, neg_sub]
    simp only [transpose_sum, transpose_smul, k, smul_neg, Finset.sum_neg_distrib]
lemma trace_cross (B M : KMat 4 4) (m : M.IsSymm) (n : KV 4) :
    (M * (B * crossbar n * Bᵀ)).trace =
    2 * ((B *ᵥ n) ⬝ᵥ (M *ᵥ (B *ᵥ dt))) := by
  simp only [crossbar, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose, trace_add, trace_vecMulVec]
  rw [dotProduct_comm _ (B *ᵥ n), dotProduct_comm _ (B *ᵥ dt),
    sym_pair m (B *ᵥ dt) _, two_mul]

lemma pull_square (B : KMat 4 4) (u : KV 4) :
    B * square u * Bᵀ = square (B *ᵥ u) := by
  change B * vecMulVec u u * _ = _
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rfl

/-- Linear reconstruction of a tracefree tensor by null squares.
Here C transforms the covectors to better coordinates, B inverts C,
and M is the contravariant metric. -/
lemma reconstruct {n w} (h : Spans (dictionary n w))
    {C B M : KMat 4 4} (inv : B*C = 1)
    (sym : M.IsSymm) {dq : Tilt → KV 4} (move : ∀ t, B *ᵥ w t = dq t)
    (crosses : (B *ᵥ n) ⬝ᵥ (M *ᵥ (B *ᵥ dt)) ≠ 0)

    (null : ∀ t, dq t ⬝ᵥ (M *ᵥ dq t) = 0)
    {X : KMat 4 4} (hx : X.IsSymm) (tf : (M * X).trace = 0) :
    X = ∑ t, (recipe n w C *ᵥ flat X) (.inl (some t)) • square (dq t) := by
  let v := recipe n w C *ᵥ flat X
  let R := ∑ t, v (.inl (some t)) • square (dq t)
  have d : X = v (.inl none) • (B * crossbar n * Bᵀ) + R := by
    calc X = B * (C * X * Cᵀ) * Bᵀ := by
            rw [←Matrix.mul_assoc B, ←Matrix.mul_assoc B, Matrix.mul_assoc _ Cᵀ,
              ←transpose_mul, inv, transpose_one, Matrix.one_mul, Matrix.mul_one]
         _ = _ := by
            rw [symmetric_expansion h C hx]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_smul, Matrix.smul_mul, pull_square, move]
            rfl
  have rt : (M * R).trace = 0 := by
    have z (t) : (M * square (dq t)).trace = 0 := by
      change (M * vecMulVec _ _).trace = 0
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, null]
    simp only [R, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, z, smul_zero,
      Finset.sum_const_zero]
  rw [d, Matrix.mul_add, trace_add, rt, add_zero, Matrix.mul_smul,
    trace_smul, smul_eq_mul, trace_cross B M sym] at tf
  have z := (mul_eq_zero.mp tf).resolve_right (mul_ne_zero (by karith) crosses)
  rw [z, zero_smul, zero_add] at d
  exact d
end

/-!
# Contravariant metric in ruling labels

We identify the null flags for the contravariant metric in the label
chart, and estimate its screen block. This will be used to compute
the leading-order radial component of the tilted covectors after
anisotropic rescaling.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open scoped FastAdd FastOrder
open Matrix

namespace Leg

variable (l : Leg)

def n (x) := dr (l.Q x)

def lower (x : KV 4) : KMat 4 4 := (l.J (l.Q x))ᵀ * (l.g x * l.J (l.Q x))

def upper (x : KV 4) : KMat 4 4 := l.N x * ((l.g x)⁻¹ * (l.N x)ᵀ)

lemma sym (x) : (l.upper x).IsSymm := by
  rw [Matrix.IsSymm, upper, transpose_mul, transpose_mul, transpose_transpose,
    (l.ok.symm x).inv.eq, Matrix.mul_assoc]

lemma up (x u v) : form (l.upper x) u v =
    form (l.g x)⁻¹ ((l.N x)ᵀ *ᵥ u) ((l.N x)ᵀ *ᵥ v) := by
  rw [form, upper, ←mulVec_mulVec, transpose_pair, ←mulVec_mulVec]; rfl

lemma low_pair (x u v) : form (l.lower x) u v =
    form (l.g x) (l.J (l.Q x) *ᵥ u) (l.J (l.Q x) *ᵥ v) := by
  rw [form, lower, ←mulVec_mulVec, transpose_pair, transpose_transpose, ←mulVec_mulVec]; rfl

variable [AxK.Theory] {x : KV 4}

lemma radial_n (hx : x ∈ l.Dom) : Radial (l.n x) :=
  (l.bank (l.mapsQ hx)).radial

lemma row (x) : (l.N x)ᵀ *ᵥ dt = l.dq x := by
  funext i
  change _ ⬝ᵥ dt = _
  rw [dotProduct_comm, dt_dotProduct]; rfl

variable [ArcTheory] (hx : x ∈ l.Dom)
include hx

lemma upper_price : Price 0 (l.upper x) :=
  ((l.rev.price_jac x).matMul ((l.metric hx).inv.matMul
    (show Price 0 (l.N x)ᵀ from fun i j => l.rev.price_jac x j i))).mono (by rarith)

variable (hc : l.Close (l.q x))

lemma flag (hc : l.Close (l.q x)) :
    l.upper x *ᵥ dt = l.speed x • l.n x := by
  rw [upper, ←mulVec_mulVec, ←mulVec_mulVec, l.row]
  exact (l.dQ _ _).trans (l.stroke hx hc)

variable [SpoolTheory]

lemma cancel : l.lower x * l.upper x = 1 := by
  have r := l.right (l.mapsQ hx)
  rw [l.PQ hx] at r
  rw [lower, upper, mul_assoc, mul_assoc, ←mul_assoc (l.J _), l.left hx, one_mul,
    ←mul_assoc (l.g x), mul_nonsing_inv _ ((l.metric hx).det.ne_zero.isUnit),
    one_mul, ←transpose_mul, r, transpose_one]

include hc
variable {v w : KV 4}

lemma ortho (t : w 0 = 0) : form (l.lower x) w (l.n x) = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (l.ray hx hc).speed.ne_zero
  rw [←right_mul, ←l.flag hx hc, form, mulVec_mulVec, l.cancel hx,
    one_mulVec, dotProduct_comm, dt_dotProduct, t]

lemma screen_inverse (o : l.n x ⬝ᵥ v = 0) (t : w 0 = 0) :
    form (l.lower x) w (across (l.n x) (l.upper x *ᵥ v)) = w ⬝ᵥ v := by
  have a : (l.upper x *ᵥ v) 0 = 0 := by
    rw [←dt_dotProduct (l.upper x *ᵥ v), sym_pair (l.sym x), l.flag hx hc,
      dotProduct_comm, smul_dotProduct, o, smul_zero]
  rw [across, a, zero_smul, sub_zero, right_sub, right_mul, l.ortho hx hc t, mul_zero, sub_zero,
    form, mulVec_mulVec, l.cancel hx, one_mulVec]

lemma coercive (t : w 0 = 0) (o : l.n x ⬝ᵥ w = 0) :
    0.1*(w ⬝ᵥ w) ≤ form (l.lower x) w w := by
  have p := (l.frame_all ⟨l.mapsQ hx, hc⟩ t o).1
  rw [coat, l.PQ hx] at p
  rw [l.low_pair]
  exact p

lemma screen_bound (o : l.n x ⬝ᵥ v = 0) (p : Cap 6 v) :
    Cap 300 (across (l.n x) (l.upper x *ᵥ v)) := by
  let w := across (l.n x) (l.upper x *ᵥ v)
  have d := l.radial_n hx
  have t : w 0 = 0 := d.across_time _
  have c := l.coercive hx hc t (d.across_orth _)
  rw [l.screen_inverse hx hc o t] at c
  obtain ⟨i, g⟩ := Cap.attained w
  have a : |w i|^2 ≤ w ⬝ᵥ w := by rw [sq_abs]; exact pair_up ..
  apply g.mono
  karith [a, c, (g.dot p).hi, sq_nonneg (|w i| - 200)]

omit hx hc [AxK.Theory] [SpoolTheory] [ArcTheory] in
lemma shrink {n} (t : v 0 = 0) (o : n ⬝ᵥ v = 0) (p : Cap 300 v) :
    Sail n ((0.001:K) • v) :=
  ⟨by rw [Pi.smul_apply, t, smul_zero],
    by rw [dotProduct_smul, o, smul_zero],
    ((show Cap 0.001 (0.001:K) from .both (by karith) le_rfl).smul p).mono (by karith)⟩

lemma sheet (t : v 0 = 0) (o : l.n x ⬝ᵥ v = 0) (p : Cap 6 v) :
    Cap (1/10^100) (belt x * form (l.upper x) v v - v ⬝ᵥ v) := by
  let w := across (l.n x) (l.upper x *ᵥ v)
  have r := l.radial_n hx
  have sv := shrink t o (p.mono (by karith))
  have sw := shrink (r.across_time _) (r.across_orth _) (l.screen_bound hx hc o p)
  have b : Cap (300 * fleck l.b.toTicks)
      (form (l.lower x) ((0.001:K) • v) ((0.001:K) • w) -
        belt x * (((0.001:K) • v) ⬝ᵥ ((0.001:K) • w))) := by
    have a := l.frame ⟨l.mapsQ hx, hc⟩ sv sw
    rw [coat, l.PQ hx] at a
    rw [l.low_pair]; exact a

  have e : v ⬝ᵥ w = form (l.upper x) v v := by
    rw [dotProduct_comm, Radial.across_inner t o, dotProduct_comm]; rfl
  rw [left_mul, right_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    l.screen_inverse hx hc o t, e] at b
  exact .both (by karith [b.hi, l.breeze.fine]) (by karith [b.lo, l.breeze.fine])

end Leg
end

/-!
# The frame and the rescaled tilted covectors

We compute them to leading order using the null property; the radial
component at the necessary precision wouldn't follow just from our
tilt variation estimate.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open scoped FastAdd FastOrder
open Matrix Grid

def stretch (x : KV 4) : K := srad x / mon 2

lemma across_comm [AxK.Theory] (n v w : KV 4) :
    across n v ⬝ᵥ w = v ⬝ᵥ across n w := by
  simp only [across, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dt_dotProduct, dotProduct_comm v dt, dotProduct_comm v n, smul_eq_mul]
  karith

namespace Scene

variable (s : Scene)

abbrev baseLeg := s.leg .flat true
abbrev edge (t) := s.leg t true

def Place := s.Dom ∩ zone s.b s.f

def u (x) (t) := (s.baseLeg.J (s.baseLeg.Q x))ᵀ *ᵥ (s.edge t).dq x

def residualTilt (t) (ξ) :=
  (s.edge t).q (s.baseLeg.P ξ) - ξ 0 - mon 2 * (reach t ⬝ᵥ dr ξ)

variable {ξ x : KV 4}

lemma variation (h : ξ ∈ s.Window) (t) : Price 3.5 (s.residualTilt t ξ) := by
  have a := s.ok.fleet.variation t true _ (s.baseLeg.mapsP h.1) (s.baseLeg.label h)
  change Price _ (_ - s.baseLeg.q _ -
    mon 2 * (_ ⬝ᵥ sdir (s.baseLeg.Q _))) at a
  rw [s.baseLeg.qP h.1, s.baseLeg.QP h.1] at a
  rw [residualTilt, reach, show dr ξ = ktx 0 (sdir ξ) from rfl, ktx_dotProduct,
    zero_mul, zero_add]
  exact a

lemma stretch_price (hx : x ∈ s.Dom) : ExactPrice (-2) (stretch x) := by
  unfold stretch
  kgrow [s.radius hx]

variable [AxK.Theory] [ArcTheory]

lemma tilt_hol (h : ξ ∈ s.Dom) (t) : Hol (s.residualTilt t) (disc dial ξ) :=
  let a := ((s.edge t).rev.hol (s.baseLeg.P ξ)).apply 0
  let d := hol_dr ((s.radius h).low.mono dial_pos.le)
  ((a.comp (s.baseLeg.fwd.hol ξ) (s.baseLeg.fwd.disc_map ξ le_rfl)).sub
    (Hol.id.apply 0)).sub ((Hol.const _).mul ((Hol.const _).dotZ d))

lemma vary (hx : x ∈ s.Dom) (t v) :
    difZ (s.residualTilt t) (s.baseLeg.Q x) v =
      (s.u x t - dt - (stretch x)⁻¹ • spoke (s.baseLeg.n x) t) ⬝ᵥ v := by
  let ξ := s.baseLeg.Q x
  have p := ((s.baseLeg.fwd.germ ξ).hasDifZ v).comp
    (show HolAt (s.edge t).q (s.baseLeg.P ξ) from ((s.edge t).rev.germ _).apply 0)
  rw [(s.edge t).df, ←s.baseLeg.dP, show s.baseLeg.P ξ = x from s.baseLeg.PQ hx,
    transpose_pair] at p

  have d : HasDifZ dr ξ v ((srad x)⁻¹ • across (s.baseLeg.n x) v) := by
    rw [←s.baseLeg.Q_rad hx]
    exact d_dr (s.bank (s.baseLeg.mapsQ hx)).rad v

  have z := (HasDifZ.const (mon 2)).mul ((HasDifZ.const (reach t)).dotZ d)
  rw [zero_dotProduct, dotProduct_smul, zero_add, ←across_comm, zero_mul, zero_add] at z

  refine ((p.sub (HasDifZ.id.apply 0)).sub z).difZ.trans ?_
  rw [sub_dotProduct, sub_dotProduct, dt_dotProduct, smul_dotProduct, stretch, inv_div]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_assoc]
  rfl

variable [SpoolTheory] (hx : x ∈ s.Place)
include hx

lemma shift_est (t) :
    Price 3 (s.u x t - dt - (stretch x)⁻¹ • spoke (s.baseLeg.n x) t) := by
  have hw : s.baseLeg.Q x ∈ s.Window :=
    ⟨s.baseLeg.mapsQ hx.1, s.in_zone hx.2 .flat⟩
  have a := s.tilt_hol hw.1 t
  intro i
  have p := a.price_difZ_disc
    ((s.window_fan hw).price dial_pos.le a fun _ h => s.variation h t)
    mem_disc_self (price_E i)
  rw [s.vary hx.1, E, dotProduct_single, mul_one] at p
  exact p.mono (by unfold dial; norm_num)

def shift (x) (t) := stretch x • (s.u x t - dt)

lemma small_tail (t) : Price 1 (s.shift x t - spoke (s.baseLeg.n x) t) := by
  have a := (s.stretch_price hx.1)
  have p := a.price.smul (s.shift_est hx t)
  rw [smul_sub, smul_inv_smul₀ a.ne_zero] at p
  exact p.mono (by rarith)

lemma restore (t) : (s.baseLeg.N x)ᵀ *ᵥ s.u x t = (s.edge t).dq x := by
  rw [u, mulVec_mulVec, ←transpose_mul, s.baseLeg.left hx.1, transpose_one, one_mulVec]

lemma null (t) : form (s.baseLeg.upper x) (s.u x t) (s.u x t) = 0 := by
  rw [s.baseLeg.up, s.restore hx]
  exact (s.edge t).null hx.1 (s.in_zone hx.2 t)

def boom (x) := s.baseLeg.speed x * belt x * stretch x ^ 2

def inflate (x) := plate (s.baseLeg.n x) 1 (s.boom x) (stretch x)

def flare (x) (t) := s.inflate x *ᵥ s.u x t

lemma track (t) :
    s.boom x * (s.baseLeg.n x ⬝ᵥ s.u x t) =
      - (belt x * form (s.baseLeg.upper x) (s.shift x t) (s.shift x t))/2 := by
  have r := s.baseLeg.radial_n hx.1
  have endcap v : form (s.baseLeg.upper x) v dt =
      s.baseLeg.speed x * (s.baseLeg.n x ⬝ᵥ v) := by
    rw [form, s.baseLeg.flag hx.1 (s.in_zone hx.2 .flat), dotProduct_smul,
      dotProduct_comm v]; rfl
  have eq : form (s.baseLeg.upper x) dt (s.u x t) =
      form (s.baseLeg.upper x) (s.u x t) dt := sym_pair (s.baseLeg.sym x) _ _
  rw [boom, shift, left_mul, right_mul, left_sub, right_sub, right_sub, s.null hx,
    eq, endcap, endcap, r.orth']
  karith

lemma formula (t) :
    s.flare x t = dt + across (s.baseLeg.n x) (s.shift x t) +
      (s.u x t 0 - 1) • dt -
      (belt x * form (s.baseLeg.upper x) (s.shift x t) (s.shift x t)/2) • s.baseLeg.n x := by
  rw [flare, inflate, Radial.mv, across, ←neg_neg (_/2), ←neg_div, ←s.track hx]

  rw [shift, dotProduct_smul, dotProduct_sub, (s.baseLeg.radial_n hx.1).orth',
    Pi.smul_apply, Pi.sub_apply, dt_zero, smul_eq_mul, smul_eq_mul]
  kmodule K

lemma time_error (t) : Cap (1/10^90) (s.u x t 0 - 1) := by
  have p := s.shift_est hx t 0
  rw [Pi.sub_apply, Pi.sub_apply, dt_zero, Pi.smul_apply, spoke,
    (s.baseLeg.radial_n hx.1).across_time, smul_zero, sub_zero] at p
  change |(_ : K)| ≤ _
  kgrow [p]

lemma screen_error (t) : Cap (1/10^90)
    (across (s.baseLeg.n x) (s.shift x t) - spoke (s.baseLeg.n x) t) := by
  have r := s.baseLeg.radial_n hx.1
  have e : across (s.baseLeg.n x) (spoke (s.baseLeg.n x) t) =
      spoke (s.baseLeg.n x) t := by
    unfold spoke
    rw [across, r.across_time, r.across_orth, zero_smul, zero_smul, sub_zero, sub_zero]
  have d : Cap (1/10^95) (s.shift x t - spoke (s.baseLeg.n x) t) := by
    intro i; change |(_ : K)| ≤ _
    kgrow [s.small_tail hx t i]
  rw [←e, ←Radial.across_sub]
  exact (r.across_cap d).mono (by karith)

lemma length_change (t) :
    let G := s.baseLeg.upper x
    let v := spoke (s.baseLeg.n x) t
    Cap (1/10^100) (form G (s.shift x t) (s.shift x t) - form G v v) := by
  intro G v
  have d := s.small_tail hx t
  have p : Price 0 v := fun i =>
    (spoke_cap (s.baseLeg.radial_n hx.1) t i).scalar (by kgrow [])
  have q : Price 0 (s.shift x t) := by
    simpa [v] using (d.mono (by rarith : (0:ℝ) ≤ 1)).add p

  have g := s.baseLeg.upper_price hx.1
  have a : Price 1 (form G (s.shift x t) (s.shift x t) - form G v v) := by
    rw [← sub_add_sub_cancel _ (form G v (s.shift x t)), ←left_sub, ←right_sub]
    exact ((d.dotZ (g.mulVec q)).mono (by rarith)).add
      ((p.dotZ (g.mulVec d)).mono (by rarith))
  change |(_ : K)| ≤ _
  kgrow [a]

lemma radial_error (t) :
    let G := s.baseLeg.upper x
    let v := spoke (s.baseLeg.n x) t
    Cap (1/10^90) (belt x * form G (s.shift x t) (s.shift x t)/2 - (v ⬝ᵥ v)/2) := by
  intro G v
  have r := s.baseLeg.radial_n hx.1
  have e : Cap (1/10^100) (belt x * form G v v - v ⬝ᵥ v) :=
    s.baseLeg.sheet hx.1 (s.in_zone hx.2 .flat)
      (r.across_time _) (r.across_orth _) (spoke_cap r t)
  have m := s.bank hx.1
  have b : Cap 1 (belt x) := .both (by karith [m.pos]) m.ratio.2
  have d : Cap _ (belt x * (form G (s.shift x t) (s.shift x t) - form G v v)) :=
    b.mul (s.length_change hx t)
  rw [mul_sub] at d
  exact .both (by karith [(d.chain e).lo]) (by karith [(d.chain e).hi])

lemma focus : Focus (s.baseLeg.n x) (s.flare x) := by
  have r := s.baseLeg.radial_n hx.1
  refine ⟨r, fun t => ?_⟩
  apply Cap.rev
  have d := ((s.screen_error hx t).add ((s.time_error hx t).smul Radial.dt_small)).sub
    ((s.radial_error hx t).smul r.small)
  refine ((congrArg (Cap _) ?_).mp d).mono (by karith)
  rw [s.formula hx, model]
  kmodule K

/-! ## Using the reconstruction -/

def channel (x) := s.inflate x * (s.baseLeg.J (s.baseLeg.Q x))ᵀ

def deflate (x) := plate (s.baseLeg.n x) 1 (s.boom x)⁻¹ (stretch x)⁻¹

def decoder (x) := (s.baseLeg.N x)ᵀ * s.deflate x

def table (x) := recipe (s.baseLeg.n x) (s.flare x) (s.channel x)

def color (t : Tilt) (x : KV 4) : KMat 4 4 :=
  Matrix.of fun i j => s.table x (.inl (some t)) (i, j)

omit [SpoolTheory] in
lemma base_speed : ExactPrice 0 (s.baseLeg.speed x) :=
  (s.baseLeg.ray hx.1 (s.in_zone hx.2 .flat)).speed

omit [SpoolTheory] in
lemma boom_ne : s.boom x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (s.base_speed hx).ne_zero (s.bank hx.1).pos.ne')
    (pow_ne_zero _ (s.stretch_price hx.1).ne_zero)

lemma inverse : s.decoder x * s.channel x = 1 := by
  have d : s.deflate x * s.inflate x = 1 := by
    rw [deflate, inflate, (s.baseLeg.radial_n hx.1).mul_plate, one_mul,
      inv_mul_cancel₀ (s.boom_ne hx), inv_mul_cancel₀ (s.stretch_price hx.1).ne_zero]
    simp [plate]
  rw [decoder, channel, mul_assoc, ←mul_assoc (s.deflate x), d, one_mul,
    ←transpose_mul, s.baseLeg.left hx.1, transpose_one]

lemma decode (t) : s.decoder x *ᵥ s.flare x t = (s.edge t).dq x := by
  rw [flare, u, mulVec_mulVec _ (s.inflate x), ←channel, mulVec_mulVec, s.inverse hx, one_mulVec]

omit [SpoolTheory] in
lemma gap_pair : (s.decoder x *ᵥ s.baseLeg.n x) ⬝ᵥ ((s.g x)⁻¹ *ᵥ (s.decoder x *ᵥ dt)) ≠ 0 := by
  have r := s.baseLeg.radial_n hx.1
  rw [decoder, ←mulVec_mulVec, ←mulVec_mulVec dt]
  change form (s.baseLeg.g x)⁻¹ _ _ ≠ 0
  rw [←s.baseLeg.up, deflate, r.mv_n, r.mv_dt, one_smul,
    left_mul, form, s.baseLeg.flag hx.1 (s.in_zone hx.2 .flat), dotProduct_smul, r.dot,
    smul_eq_mul, mul_one]
  exact mul_ne_zero (inv_ne_zero (s.boom_ne hx)) (s.base_speed hx).ne_zero

omit hx [ArcTheory] [AxK.Theory] [SpoolTheory] in
lemma paint_eq (x t X) :
    paint s.color x t X = (s.table x *ᵥ Porch.flat X) (.inl (some t)) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

lemma decomposition (X : KMat 4 4) (sym : X.IsSymm) (tf : ((s.g x)⁻¹ * X).trace = 0) :
    X = ∑ t, paint s.color x t X • KerrK.square ((s.edge t).dq x) := by
  simp only [s.paint_eq]
  exact reconstruct (s.focus hx).spans (s.inverse hx) (s.ok.symm x).inv (s.decode hx)
    (s.gap_pair hx) (fun t => (s.edge t).null hx.1 (s.in_zone hx.2 t)) sym tf

end Scene
end

/-!
# Periodicity and price for the reconstruction recipe
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open scoped FastAdd FastOrder

/-! ## Periodicity -/

lemma Link.shift [ArcTheory] {p} {P} (h : Link p P) {w} (e : ∀ x, P (x+w) = P x + w) (x) :
    Cal.Jac P (x+w) = Cal.Jac P x := by
  ext i j
  have a := (HasDifZ.id (x:=x) (v:=E j)).add (.const w)
  rw [add_zero] at a
  have b := a.comp (h.germ (x+w))
  simp only [e] at b
  have d := ((h.germ x).hasDifZ (E j)).add (.const w)
  rw [add_zero] at d
  rw [jac_entry (h.germ _), jac_entry (h.germ _), ←b.difZ, d.difZ]

namespace Scene

variable (s : Scene) [AxK.Theory] [ArcTheory]

omit [ArcTheory] in
lemma dr_shift (x j) : dr (x+s.drift j) = dr x := by
  rw [drift, ← shiftT_eq_add_smul, dr_shiftT]

lemma periodic (t x j) (a : IntK j) :
    s.color t (x+s.drift j) = s.color t x := by
  have Q : s.baseLeg.Q (x+s.drift j) = s.baseLeg.Q x + s.drift j := s.Q_shift a _ _ x
  have J : s.baseLeg.J (s.baseLeg.Q (x+s.drift j)) =
      s.baseLeg.J (s.baseLeg.Q x) := by
    rw [Q]
    exact s.baseLeg.fwd.shift (s.P_shift a _ _) _
  have d r : (s.edge r).dq (x+s.drift j) = (s.edge r).dq x :=
    congrArg (· 0) ((s.edge r).rev.shift (s.Q_shift a _ _) x)

  have speed : s.baseLeg.speed (x+s.drift j) = s.baseLeg.speed x := by
    change _ ⬝ᵥ ((s.g _)⁻¹ *ᵥ (s.edge .flat).dq _) = _
    have g := s.ok.stored.tile (s.slide a) x
    rw [s.dr_shift, d, g]; rfl
  have n : s.baseLeg.n (x+s.drift j) = s.baseLeg.n x := by
    rw [Leg.n, Q, s.dr_shift]; rfl
  have inflate_eq : s.inflate (x+s.drift j) = s.inflate x := by
    simp only [inflate, boom, belt, stretch, n, speed, s.drift_rad]
  have fl : s.flare (x+s.drift j) = s.flare x := by
    funext r; simp only [flare, u, inflate_eq, J, d]
  simp only [color, table, channel, fl, n, inflate_eq, J]

end Scene

/-! ## Price and fringe -/

section
variable {P : Pad (KV 4)} {u v : KV 4 → KV 4}

lemma fringe_outer (h : Fringe P 0 u) (k : Fringe P 0 v) :
    Fringe P 0 (fun x => Matrix.vecMulVec (u x) (v x)) :=
  .matrix fun i j => ((h.apply i).mul (k.apply j)).mono (by rarith)

variable [AxK.Theory]

lemma fringe_plate {a b c : KV 4 → K} {p} (ha : Fringe P p a) (hb : Fringe P p b)
    (hc : Fringe P p c) (h : Fringe P 0 u) :
    Fringe P p (fun x => plate (u x) (a x) (b x) (c x)) :=
  let t : Fringe P 0 (fun _ => dt) := .const price_dt
  let i : Fringe P 0 (fun _ => (1 : KMat 4 4)) := .const Price.one
  (((hc.smul i).add ((ha.sub hc).smul (fringe_outer t t))).add
    ((hb.sub hc).smul (fringe_outer h h))).mono (by rarith)

variable {w : KV 4 → Tilt → KV 4}

lemma fringe_dictionary (h : Fringe P 0 u) (k : ∀ t, Fringe P 0 (fun x => w x t)) :
    Fringe P 0 (fun x => dictionary (u x) (w x)) := by
  have dtf : Fringe P 0 (fun _ => dt) := .const price_dt
  have e i : Fringe P 0 (fun _ => E i) := .const (price_E i)
  have sampleF c : Fringe P 0 (fun x => sample (u x) (w x) c) := by
    match c with
    | .inl (some t) => exact fringe_outer (k t) (k t)
    | .inl none => exact (fringe_outer dtf h).add (fringe_outer h dtf)

    | .inr a => exact (fringe_outer (e _) (e _)).sub (fringe_outer (e _) (e _))
  exact .matrix fun a c => (sampleF c).entry a.1 a.2

lemma fringe_recipe [ArcTheory] {C : KV 4 → KMat 4 4} (h : Fringe P 0 u)
    (k : ∀ t, Fringe P 0 (fun x => w x t)) (g : Fringe P (-4) C)
    (focus : ∀ x ∈ P.s, Focus (u x) (w x)) :
    Fringe P (-8) (fun x => recipe (u x) (w x) (C x)) := by
  have d := fringe_dictionary h k
  have b : Fringe P 0 (fun x => gram (dictionary (u x) (w x))) :=
    (d.matMul d.transpose).mono (by rarith)
  have r := d.transpose.matMul
    (b.invMatrix fun x hx => ((focus x hx).spans.sharp (b.price hx)).low)
  have o : Fringe P (-8) (fun x => congruence (C x)) :=
    .matrix fun i j =>
      ((g.entry i.1 j.1).mul (g.entry i.2 j.2)).mono (by rarith)
  exact (r.matMul o).mono (by rarith)

end

namespace Scene

variable (s : Scene) [ArcTheory] [ElemTheory] [SpoolTheory]

omit [ElemTheory] [ArcTheory] in
lemma fringe_stretch : Fringe s.pad (-2) stretch := by
  unfold stretch
  simp only [div_eq_mul_inv]
  exact (s.radius_pad.mul (.const (ExactPrice.mon 2).inv.price)).mono (by rarith)

lemma fringe_belt : Fringe s.pad 0 belt := by
  unfold belt
  simp only [div_eq_mul_inv]
  exact ((s.radius_pad.sin.mul s.inv_pad).pow 2).mono (by rarith)

variable [AxK.Theory]

lemma main_table : Fringe (Mesh.disc dial s.Place).pad (-8) s.table := by
  have skin := s.skin_disc s.cheap le_rfl s.round (Set.Subset.refl _)
  have grid := skin.texture .flat true
  have n : Fringe s.pad 0 s.baseLeg.n := s.dr_pad.comp grid.Q
  have b : Fringe s.pad (-4) s.boom :=
    ((grid.speed.mul s.fringe_belt).mul (s.fringe_stretch.pow 2)).mono (by norm_num)
  have f : Fringe s.pad (-4) s.inflate :=
    fringe_plate (.const (Price.one.mono (by rarith))) b (s.fringe_stretch.mono (by rarith)) n
  have c : Fringe s.pad (-4) s.channel :=
    (f.matMul (grid.dP.comp grid.Q).transpose).mono (by rarith)

  have sub : (Mesh.disc dial s.Place).pad ≤ s.pad :=
    Mesh.pad_mono (Mesh.disc_mono le_rfl inter_subset_left)
  refine fringe_recipe (n.restrict sub) ?_ (c.restrict sub) (fun _ => s.focus)
  intro t
  have p := f.mulVec ((grid.dP.comp grid.Q).transpose.mulVec (skin.texture t true).dq)
  exact (p.restrict sub).reprice (fun _ hx => (s.focus hx).price t)

lemma dual : Dual s.b s.g s.f s.e s.color where
  regular t := .matrix fun i j =>
    (s.main_table.entry (.inl (some t)) (i, j)).mono (by rarith)
  periodic t x _ j := s.periodic t x j
  decomposition _ hx := s.decomposition hx

end Scene
end

/-!
# The low-order controls theorem
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [ArcTheory] [ElemTheory] [AxK.Theory] [SpoolTheory]
  [GenericTheory] [IntegrationTheory]

def altitude : ℕ := 10^100

lemma Scene.report [Zoom] (s : Scene) : Daylight s.b s.g s.f s.e altitude where
  breeze := s.breeze
  near := s.near
  metric := s.metric
  christ hx i j k := (s.christ hx i j k).abs.trans (by
    rw [altitude, Nat.cast_pow, Nat.cast_ofNat]
    karith)
  chart t i := (s.leg t i).chart
  ray {_ t i} := (s.leg t i).ray
  cross := s.cross
  chords := s.chords
  jacobi t i _ hx hc :=
    (s.leg t i).jacobi ⟨hx, hc⟩ (by rw [altitude, Nat.cast_pow, Nat.cast_ofNat])
  speaks := s.speaks
  dual := ⟨_, s.dual⟩
  disc := s.skin_disc s.cheap
  cord _ := s.skin_cord s.cheap
  ice := s.skin_ice s.cheap
  sea := s.brine s.cheap
  reel p d _ h := s.reel p d h

@[instance_reducible]
def theory : PorchTheory where
  constant := altitude
  report h := Scene.report ⟨_, _, _, _, h⟩
  firm h he hx hm := Solid.firm ⟨h.bank he.1 hx, hm⟩
  safe h he p hz hm := (Airborne.from_band h he.1 p hz).safe hm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Porch.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch
