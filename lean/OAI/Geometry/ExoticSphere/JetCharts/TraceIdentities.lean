import OAI.RepresentationTheory.Graded.MatrixJets

/-!
The traces of two projective matrices, their product, and their commutator satisfy the Fricke
relation.
-/

/-! Two-projective-matrix invariant identities. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

variable {R : Type} [CommRing R]

namespace TraceIdentities

def tr (x : (MatrixTwo R)ˣ) := x.val.trace

def dt (x : (MatrixTwo R)ˣ) := x.val.det

variable (x y : (MatrixTwo R)ˣ)

lemma cyclic : tr (x*y) = tr (y*x) :=
  Matrix.trace_mul_comm x.val y.val

lemma dt_mul : dt (x*y) = dt x * dt y := Matrix.det_mul ..

lemma dt_inv : dt (x⁻¹)*dt x = 1 := by
  rw [←dt_mul, inv_mul_cancel]
  exact Matrix.det_one

lemma conjugate : tr (y*x*y⁻¹) = tr x := by
  rw [cyclic, inv_mul_cancel_left]

lemma tr_one : tr (1 : (MatrixTwo R)ˣ) = 2 := by simp [tr]

lemma adj (a : MatrixTwo R) : a.adjugate = a.trace • 1 - a := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma det_inv : dt x • x.inv = tr x • 1 - x.val := by
  simpa only [adj, mul_assoc, Units.val_inv, mul_one, smul_mul_assoc, one_mul] using!
    congrArg (· * x.inv) (Matrix.adjugate_mul x.val).symm

lemma skein : tr (x*y) = tr x * tr y - dt y * tr (x*y⁻¹) := by
  have h : dt y * tr (x*y⁻¹) = tr y * tr x - tr (x*y) := by
    simpa only [mul_smul_comm, mul_sub, mul_one, Matrix.trace_sub, Matrix.trace_smul] using!
      congrArg (fun z => (x.val*z).trace) (det_inv y)
  rw [h, mul_comm (tr x), sub_sub_cancel]

lemma tr_inv : tr x⁻¹ = dt x⁻¹ * tr x := by
  have h := skein 1 (x⁻¹)
  rw [one_mul, tr_one, inv_inv, one_mul] at h
  linear_combination -h

lemma both_sq : tr (y*x*(x*y)) =
    (tr (y*x)*tr x - dt x*tr y)*tr y - dt y*(tr x*tr x - dt x*2) := by
  rw [←mul_assoc, skein, skein (y*x) x, mul_inv_cancel_right, cyclic (y*x*x) (y⁻¹),
      ←mul_assoc, inv_mul_cancel_left, skein x x, mul_inv_cancel, tr_one]

end TraceIdentities
open TraceIdentities

def traceProduct (x : (MatrixTwo R)ˣ) := tr x * tr x⁻¹

def mixedTrace (x y : (MatrixTwo R)ˣ) := tr x * tr y * tr (y*x)⁻¹

def commutatorTrace (x y : (MatrixTwo R)ˣ) := tr (y⁻¹*x⁻¹*y*x)

variable (x y g : (MatrixTwo R)ˣ)

lemma traceProduct_conj : traceProduct (g*x*g⁻¹) = traceProduct x := by
  rw [traceProduct, traceProduct, mul_inv_rev, mul_inv_rev, inv_inv, ←mul_assoc, conjugate,
      conjugate]

lemma traceProduct_inv : traceProduct x⁻¹ = traceProduct x := by
  rw [traceProduct, traceProduct, inv_inv, mul_comm]

lemma mixedTrace_conj : mixedTrace (g*x*g⁻¹) (g*y*g⁻¹) = mixedTrace x y := by
  have h : (g*y*g⁻¹ * (g*x*g⁻¹))⁻¹ = g * (y*x)⁻¹ * g⁻¹ := by
    simp [mul_assoc]
  rw [mixedTrace, mixedTrace, h, conjugate, conjugate, conjugate]

lemma mixedTrace_sq :
    mixedTrace x y ^ 2 = traceProduct x * traceProduct y * traceProduct (y*x) := by
  rw [mixedTrace, traceProduct, traceProduct, traceProduct, tr_inv, tr_inv, tr_inv, mul_inv_rev,
      dt_mul]
  ring

/-- Commutator trace formula. -/
lemma fricke :
    commutatorTrace x y = traceProduct x + traceProduct y + traceProduct (y*x) - mixedTrace x y -
      2 := by
  rw [commutatorTrace, mul_assoc, cyclic, skein, mul_inv_rev, inv_inv, inv_inv, both_sq x y, dt_mul,
      cyclic y⁻¹, ←mul_inv_rev,
      mixedTrace, traceProduct, traceProduct, traceProduct, tr_inv, tr_inv, tr_inv, mul_inv_rev, dt_mul]

  linear_combination (dt y⁻¹ * (tr y ^ 2 - 2*dt y)) * dt_inv x +
    (dt x⁻¹ * tr x ^ 2 - 2) * dt_inv y

lemma commutatorTrace_sq : commutatorTrace x y ^ 2 = traceProduct (y⁻¹*x⁻¹*y*x) := by
  rw [commutatorTrace, traceProduct, tr_inv]
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, dt_mul, dt_mul, dt_mul]

  rw [mul_left_comm (dt y⁻¹) (dt x), dt_inv, mul_one, dt_inv, one_mul, pow_two]

lemma handle_eq :
    mixedTrace x y ^ 2 - traceProduct x * traceProduct y * mixedTrace x y +
      traceProduct x * traceProduct y * (traceProduct x + traceProduct y - 2 -
          commutatorTrace x y) = 0 := by
  rw [mixedTrace_sq, fricke]
  ring

variable {S : Type} [CommRing S]

def mapMatrix (f : R →+* S) : (MatrixTwo R)ˣ →* (MatrixTwo S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

lemma map_tr (f : R →+* S) : f (tr x) = tr (mapMatrix f x) := by
  rw [tr, tr, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

lemma map_traceProduct (f : R →+* S) : f (traceProduct x) = traceProduct (mapMatrix f x) := by
  rw [traceProduct, traceProduct, map_mul, map_tr, map_tr, map_inv]

lemma map_mixedTrace (f : R →+* S) :
    f (mixedTrace x y) = mixedTrace (mapMatrix f x) (mapMatrix f y) := by
  rw [mixedTrace, mixedTrace, map_mul, map_mul, map_tr, map_tr, map_tr, map_inv, map_mul]

lemma map_commutatorTrace (f : R →+* S) :
    f (commutatorTrace x y) = commutatorTrace (mapMatrix f x) (mapMatrix f y) := by
  rw [commutatorTrace, commutatorTrace, map_tr, map_mul, map_mul, map_mul, map_inv, map_inv]

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Trace invariants as regular conjugation-invariant series. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries TraceIdentities

lemma ser_crown : RegularMatrixSeries proj (fun x => tr x • x.inv) := by
  refine RegularMatrixSeries.mk (fun i j => (((regular_Ad 0 i).entry 0 j).add
      ((regular_Ad 1 i).entry 1 j)).congr ?_)
  intro x
  rw [Ad_e, Ad_e, ←add_mul, tr, Matrix.trace_fin_two]
  rfl

lemma ser_traceProduct : RegularSeries proj traceProduct :=
  ser_crown.trace.congr (fun _ => Matrix.trace_smul ..)

lemma ser_mixedTrace : RegularSeries (proj.prod proj) (fun p => mixedTrace p.1 p.2) := by
  refine ((ser_crown.comp IsRegular.fst).mul (ser_crown.comp IsRegular.snd)).trace.congr ?_
  intro p
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul]
  rfl

lemma ser_commutatorTrace : RegularSeries (proj.prod proj) (fun p => commutatorTrace p.1 p.2) := by
  simp only [fricke]
  exact ((((ser_traceProduct.comp IsRegular.fst).add (ser_traceProduct.comp IsRegular.snd)).add
    (ser_traceProduct.comp (proj_regular.reg_mul.comp (IsRegular.snd.pair IsRegular.fst)))).sub
      ser_mixedTrace).sub (.const _)

variable (x y : InvertibleSeries)

lemma const_traceProduct : constantCoeff (traceProduct x) = traceProduct (base x) :=
  map_traceProduct ..

lemma const_mixedTrace : constantCoeff (mixedTrace x y) = mixedTrace (base x) (base y) :=
  map_mixedTrace ..

lemma const_commutatorTrace :
    constantCoeff (commutatorTrace x y) = commutatorTrace (base x) (base y) :=
  map_commutatorTrace ..

lemma zoom_traceProduct (c : ℂ) : traceProduct (dilate c x) = rescale c (traceProduct x) :=
  (map_traceProduct ..).symm

lemma zoom_mixedTrace (c : ℂ) : mixedTrace (dilate c x) (dilate c y) = rescale c (mixedTrace x y) :=
  (map_mixedTrace ..).symm

lemma zoom_commutatorTrace (c : ℂ) :
    commutatorTrace (dilate c x) (dilate c y) = rescale c (commutatorTrace x y) :=
  (map_commutatorTrace ..).symm

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Two by two matrix algebra for a frame. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2 TraceIdentities

variable {A : Type} [CommRing A]
variable (x y g : (MatrixTwo A)ˣ)

def normal (x : (MatrixTwo A)ˣ) : MatrixTwo A := tr x⁻¹ • x.val

lemma normal_trace : (normal x).trace = traceProduct x := by
  rw [normal, Matrix.trace_smul, traceProduct, mul_comm]
  rfl

lemma normal_det : (normal x).det = traceProduct x := by
  rw [normal, Matrix.det_smul, traceProduct, tr_inv, Fintype.card_fin]
  change _ * dt x = _
  linear_combination dt x⁻¹ * (tr x)^2 * dt_inv x

lemma normals_trace : (normal y * normal x).trace = mixedTrace x y := by
  rw [normal, normal, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul,
    smul_eq_mul, mixedTrace, tr_inv, tr_inv, tr_inv, mul_inv_rev, dt_mul]
  change _ * tr (y*x) = _
  ring

lemma normal_inv : normal x⁻¹ = traceProduct x • 1 - normal x := by
  rw [normal, inv_inv, normal, traceProduct]
  have k : tr x = tr x⁻¹ * dt x := by
    rw [tr_inv]
    linear_combination -tr x * dt_inv x
  change tr x • x.inv = _
  conv => lhs; rw [k, mul_smul, det_inv, smul_sub, smul_smul, mul_comm]

lemma normal_conj : normal (g*x*g⁻¹) = Ad g (normal x) := by
  rw [normal, normal, map_smul, mul_inv_rev, mul_inv_rev, inv_inv, ←mul_assoc, conjugate]
  rfl

lemma normal_self (h : dt x = tr x) : normal x = x.val := by
  rw [normal, tr_inv, ←h, dt_inv, one_smul]

lemma normal_Ad (u : IsUnit (traceProduct x)) (h : normal x = normal y) : Ad x = Ad y := by
  apply DFunLike.ext; intro z
  have hu : IsUnit (normal x) := by
    rw [Matrix.isUnit_iff_isUnit_det, normal_det]
    exact u
  apply hu.mul_left_inj.mp
  have c (a : (MatrixTwo A)ˣ) : Ad a z * normal a = normal a * z := by
    rw [normal, Ad_apply, mul_smul_comm, mul_assoc, _root_.Units.inv_val, mul_one, smul_mul_assoc]
  rw [c, h, c]

lemma Ad_smul_coordinateEq {g h : (MatrixTwo A)ˣ} (r : A) (e : g.val = r • h.val) :
    Ad g = Ad h := by
  apply DFunLike.ext; intro z
  apply g.isUnit.mul_left_inj.mp
  rw [Ad_apply, mul_assoc, g.inv_val, mul_one, Ad_apply, e, mul_smul_comm,
    mul_assoc, h.inv_val, mul_one, smul_mul_assoc]

lemma Ad_inv (z : MatrixTwo A) : Ad g (Ad g⁻¹ z) = z := by
  rw [←Ad_mul, mul_inv_cancel, Ad_one]

lemma Ad_trace (z : MatrixTwo A) : (Ad g z).trace = z.trace := by
  rw [Ad_apply, Matrix.trace_mul_comm, ←mul_assoc, g.inv_val, one_mul]

lemma Ad_det (z : MatrixTwo A) : (Ad g z).det = z.det := by
  rw [Ad_apply, Matrix.det_mul, mul_comm, ←Matrix.det_mul, ←mul_assoc, g.inv_val, one_mul]

def swapMatrix : (MatrixTwo A)ˣ where
  val := !![0, 1;1, 0]
  inv := !![0, 1;1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma mapMatrix_swapMatrix {B : Type} [CommRing B] (f : A →+* B) :
    mapMatrix f swapMatrix = swapMatrix := by
  ext i j
  change f (swapMatrix.val _ _) = swapMatrix.val _ _
  fin_cases i <;> fin_cases j <;> simp [swapMatrix]

lemma swapMatrix_diag (a b : A) : Ad swapMatrix !![a, 0;0, b] = !![b, 0;0, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ad_apply, swapMatrix, Matrix.mul_apply]

lemma pinch_box (t : Aˣ) : (diagFirst t).val = !![t.val, 0;0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma swapMatrix_pinch (t : Aˣ) :
    Ad (swapMatrix * diagFirst t * swapMatrix⁻¹) = Ad (diagFirst t⁻¹) := by
  apply Ad_smul_coordinateEq t.val
  change Ad swapMatrix (diagFirst t).val = _
  rw [pinch_box, swapMatrix_diag, pinch_box]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma pinch_diag (t : Aˣ) (a b : A) :
    Ad (diagFirst t) !![a, 0;0, b] = !![a, 0;0, b] := by
  ext i j
  rw [Ad_diagFirst]
  fin_cases i <;> fin_cases j <;> simp
  rw [mul_comm t.val, mul_assoc]
  simp

/-- Pivot-free diagonalization on the open where (0,0)-entry minus b is a unit. -/
private lemma diag_first {a b : A} {X : MatrixTwo A} (hu : IsUnit (a - b))
    (ht : X.trace = a+b) (hd : X.det = a*b)
    (hp : IsUnit (X 0 0 - b)) :
    ∃ g : (MatrixTwo A)ˣ, Ad g !![a, 0;0, b] = X := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  let D := X 0 0 - b
  let G := !![D, -X 0 1; X 1 0, D]
  have de : D*D + X 0 1 * X 1 0 = D * (a-b) := by
    unfold D
    linear_combination X 0 0 * ht - hd
  have hg : IsUnit G := by
    simp only [G, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of,
      neg_mul, sub_neg_eq_add, de]
    exact hp.mul hu

  refine ⟨hg.unit, ?_⟩
  apply hg.unit.isUnit.mul_left_inj.mp
  rw [Ad_apply, mul_assoc, hg.unit.inv_val, mul_one, hg.unit_spec]
  ext i j
  unfold D at de
  fin_cases i <;> fin_cases j <;> simp [G, D, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -de
  · ring
  · linear_combination -X 1 0 * ht
  · linear_combination de - (X 0 0 - b) * ht

lemma diag_over_local [IsLocalRing A] {a b : A} {X : MatrixTwo A} (hu : IsUnit (a-b))
    (ht : X.trace = a+b) (hd : X.det = a*b) :
    ∃ g : (MatrixTwo A)ˣ, Ad g !![a, 0;0, b] = X := by
  have hv : IsUnit ((X 0 0 - b) + (a - X 0 0)) := by
    convert hu using 1; ring
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hv with h|h
  · exact diag_first hu ht hd h
  · obtain ⟨g, hg⟩ := diag_first (a := b) (b := a) (by rw [←neg_sub]; exact hu.neg)
      (ht.trans (add_comm ..)) (hd.trans (mul_comm ..)) (by rw [←neg_sub]; exact h.neg)
    exact ⟨g*swapMatrix, by rw [Ad_mul, swapMatrix_diag, hg]⟩

private lemma diag_second {a b c d h : A} {Y : MatrixTwo A} (hu : IsUnit (a-b))
    (hv : IsUnit h) (ht : Y.trace = c+d) (hd : Y.det = c*d-h)
    (hk : (Y * !![a, 0;0, b]).trace = c*a+d*b) :
    ∃ t : Aˣ, Ad (diagFirst t) !![c, 1;h, d] = Y := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hk
  have v : Y 0 0 = c := hu.mul_right_inj.mp (by linear_combination hk - b * ht)
  subst c
  obtain rfl : Y 1 1 = d := add_left_cancel ht
  obtain rfl : Y 0 1 * Y 1 0 = h := sub_right_inj.mp hd
  obtain ⟨t, e⟩ : IsUnit (Y 0 1) := isUnit_of_mul_isUnit_left hv
  refine ⟨t, ?_⟩
  ext i j
  rw [Ad_diagFirst]
  fin_cases i <;> fin_cases j <;> simp [←e]
  · rw [mul_comm t.val, mul_assoc]; simp
  · rw [mul_comm t.val, mul_assoc]; simp

lemma diag_pair [IsLocalRing A] {a b c d h : A} {X Y : MatrixTwo A} (hu : IsUnit (a-b))
    (tx : X.trace = a+b) (dx : X.det = a*b)
    {P : Prop} (hv : P → IsUnit h)
    (ty : P → Y.trace = c+d) (dy : P → Y.det = c*d-h)
    (k : P → (Y*X).trace = c*a+d*b) :
    ∃ g : (MatrixTwo A)ˣ, Ad g !![a, 0;0, b] = X ∧ (P → Ad g !![c, 1;h, d] = Y) := by
  obtain ⟨g, rfl⟩ := diag_over_local hu tx dx
  by_cases hp : P
  · obtain ⟨t, ht⟩ := diag_second hu (hv hp)
      ((Ad_trace g⁻¹ Y).trans (ty hp)) ((Ad_det _ _).trans (dy hp))
      (by rw [←Ad_trace g, map_mul, Ad_inv, k hp])
    exact ⟨g*diagFirst t, by rw [Ad_mul, pinch_diag], fun _ => by rw [Ad_mul, ht, Ad_inv]⟩
  exact ⟨g, rfl, fun h => False.elim (hp h)⟩

private lemma tri_inv (hx : x.val 1 0 = 0) : x.inv 1 0 = 0 := by
  apply (show IsUnit (dt x) from (Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).mul_right_inj.mp
  rw [mul_zero]
  change (dt x • x.inv) 1 0 = 0
  rw [det_inv]; simp [hx]

lemma commutatorTrace_tri (hx : x.val 1 0 = 0) (hy : y.val 1 0 = 0) :
    commutatorTrace x y = 2 := by
  have k : (x*y).inv 1 0 = 0 :=
    tri_inv _ (by simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy])
  have l (z : MatrixTwo A) (hz : z 1 0 = 0) :
      (z*(y.val*x.val)).trace = (z*(x.val*y.val)).trace := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hz]
    ring
  rw [commutatorTrace, mul_assoc, ←mul_inv_rev]
  change ((x*y).inv*(y.val*x.val)).trace = 2
  rw [l _ k, ←Units.val_mul, (x*y).inv_val]
  exact tr_one

lemma box_map {B : Type} [CommRing B] (f : A →+* B)
    {a b c d : A} (h : x.val = !![a, b;c, d]) :
    (mapMatrix f x).val = !![f a, f b;f c, f d] := by
  ext i j
  change f (x.val _ _) = _
  rw [h]
  fin_cases i <;> fin_cases j <;> rfl

lemma flag_box (a b : A) : !![a, 0;0, b] - b • 1 = (a-b) • matrixUnit 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixUnit]

lemma strip_boxes (Y : MatrixTwo A) (i j : Fin 2) :
    matrixUnit i i * Y * matrixUnit j j = Y i j • matrixUnit i j := by
  simp [matrixUnit, Matrix.single_mul_mul_single, Matrix.smul_single]

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2 TraceIdentities

variable {A : Type} [CommRing A]

def lowerShear (r : A) : (MatrixTwo A)ˣ where
  val := !![1, 0;r, 1]
  inv := !![1, 0;-r, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma lowerShear_box (r : A) : (lowerShear r).val = !![1, 0;r, 1] := rfl

lemma lowerShear_zero : lowerShear (0 : A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear_box]

lemma lowerShear_add (r s : A) : lowerShear (r+s) = lowerShear r * lowerShear s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear_box, Matrix.mul_apply, Fin.sum_univ_two]

lemma lowerShear_val (r : A) : (lowerShear r).val = 1 + r • matrixUnit 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear_box, matrixUnit]

lemma lowerShear_shift (t : Aˣ) (r : A) :
    lowerShear (t.val*r) = diagFirst t⁻¹ * lowerShear r * (diagFirst t⁻¹)⁻¹ := by
  apply Units.ext
  change _ = Ad (diagFirst _) (lowerShear r).val

  rw [lowerShear_val, lowerShear_val, map_add, map_one, map_smul, Ad_diagFirst₂, inv_inv, smul_smul,
      mul_comm]

lemma dt_lowerShear (r : A) : dt (lowerShear r) = 1 := by
  simp [dt, lowerShear_box, Matrix.det_fin_two_of]

lemma dt_unit (x : (MatrixTwo A)ˣ) : IsUnit (dt x) :=
  (Matrix.isUnit_iff_isUnit_det _).mp x.isUnit

lemma inv_off_unit (x : (MatrixTwo A)ˣ) {i j : Fin 2} (h : i ≠ j)
    (u : IsUnit (x.val i j)) : IsUnit (x.inv i j) := by
  apply isUnit_of_mul_isUnit_right (x := dt x)
  change IsUnit ((dt x • x.inv) i j)
  rw [det_inv]; simpa [h] using u.neg

lemma inv_zero_unit (x : (MatrixTwo A)ˣ)
    (u : IsUnit (x.val 1 1)) : IsUnit (x.inv 0 0) := by
  apply isUnit_of_mul_isUnit_right (x := dt x)
  change IsUnit ((dt x • x.inv) 0 0)
  rw [det_inv]; simpa [tr, Matrix.trace_fin_two] using u

/-- Find an element whose flag has unit lower entry. -/
lemma pole_unit [IsLocalRing A] (H : Subgroup (MatrixTwo A)ˣ)
    {y} (hy : y ∈ H) (u : IsUnit (y.val 1 0)) (t : IsUnit (tr y)) :
    ∃ z ∈ H, IsUnit (Ad z (matrixUnit 0 0) 1 0) := by
  rw [tr, Matrix.trace_fin_two] at t
  simp only [Ad_e]
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add t with a|b
  · exact ⟨y⁻¹, H.inv_mem hy, (inv_off_unit _ (by decide) u).mul a⟩
  · exact ⟨y, hy, u.mul (inv_zero_unit y b)⟩

namespace Projection

def scalar (r : Aˣ) : (MatrixTwo A)ˣ where
  val := r.val • 1
  inv := r.inv • 1
  val_inv := by rw [smul_mul_assoc,one_mul,smul_smul,r.val_inv,one_smul]
  inv_val := by rw [smul_mul_assoc,one_mul,smul_smul,r.inv_val,one_smul]

lemma scalar_val (r : Aˣ) : (scalar r).val = r.val • 1 := rfl

lemma dt_scalar (r : Aˣ) : dt (scalar r) = r.val ^ 2 := by
  simp [dt, scalar_val]

variable (H : Subgroup (MatrixTwo A)ˣ)
  (sqrt : ∀ z : A, IsUnit z → ∃ r : Aˣ, r.val ^ 2 = z)
  (scalar_in : ∀ r, scalar r ∈ H)
  (fall : ∀ t : A, lowerShear t ∈ H)
  {y : (MatrixTwo A)ˣ} (hy : y ∈ H) (uy : IsUnit (y.val 0 1))

include sqrt scalar_in fall hy uy

lemma vary (d : A) (hd : IsUnit d) (b : A) :
    ∃ z ∈ H, dt z = d ∧ z.val 0 1 = b := by
  obtain ⟨r, rfl⟩ := sqrt d hd
  obtain ⟨t, rfl⟩ := show r.val * (y.val 0 1 * y.inv 0 1) ∣ b from
    (r.isUnit.mul (uy.mul (inv_off_unit _ (by decide) uy))).dvd

  refine ⟨scalar r * (y * lowerShear t * y⁻¹),
    H.mul_mem (scalar_in _) (H.mul_mem (H.mul_mem hy (fall t)) (H.inv_mem hy)), ?_, ?_⟩
  · rw [dt_mul, dt_scalar, dt_mul, dt_mul, dt_lowerShear, mul_one, mul_comm (dt y), dt_inv, mul_one]
  · rw [Units.val_mul, scalar_val, smul_mul_assoc, one_mul]
    change (r.val • Ad y (lowerShear t).val) 0 1 = _
    rw [lowerShear_val, map_add, map_one, map_smul]
    simp only [Matrix.smul_apply, Matrix.add_apply, Ad_e, smul_eq_mul]
    rw [Matrix.one_apply_ne (by decide)]
    ring

lemma column (d : A) (hd : IsUnit d) (b : A) (u : IsUnit b) (e : A) :
    ∃ z ∈ H, dt z = d ∧ z.val 0 1 = b ∧ z.val 1 1 = e := by
  obtain ⟨z, hz, rfl, rfl⟩ := vary H sqrt scalar_in fall hy uy d hd b
  obtain ⟨t, k⟩ := show z.val 0 1 ∣ e - z.val 1 1 from u.dvd
  refine ⟨lowerShear t*z, H.mul_mem (fall _) hz, by rw [dt_mul, dt_lowerShear, one_mul], ?_, ?_⟩
  · simp [lowerShear_box, Matrix.mul_apply]
  · rw [sub_eq_iff_eq_add] at k
    rw [k, mul_comm]
    simp [lowerShear_box, Matrix.mul_apply, Fin.sum_univ_two]

lemma big (x : (MatrixTwo A)ˣ) (u : IsUnit (x.val 0 1)) : x ∈ H := by
  obtain ⟨z, hz, g, b, d⟩ := column H sqrt scalar_in fall hy uy _ (dt_unit x) _ u (x.val 1 1)
  apply (H.mul_mem_cancel_left (H.inv_mem hz)).mp
  let w := z⁻¹*x
  have det : dt w = 1 := by unfold w; rw [dt_mul,←g,dt_inv]
  have col (i) : w.val i 1 = (1 : MatrixTwo A) i 1 := by
    change (z.inv*x.val) i 1 = _
    rw [←z.inv_val, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, b, d]
  have a : w.val 0 0 = 1 := by
    simpa [dt, Matrix.det_fin_two, col] using det
  have w_eq : w = lowerShear (w.val 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerShear_box, a, col]
  change w ∈ H
  rw [w_eq]
  exact fall _

lemma generate [IsLocalRing A] (x : (MatrixTwo A)ˣ) : x ∈ H := by
  have q : IsUnit (((y*x) * x⁻¹).val 0 1) := by rw [mul_inv_cancel_right]; exact uy
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at q
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add q with a|b
  · exact (H.inv_mem_iff).mp (big H sqrt scalar_in fall hy uy x⁻¹
      (isUnit_of_mul_isUnit_right a))
  · exact (H.mul_mem_cancel_left hy).mp (big H sqrt scalar_in fall hy uy (y*x)
      (isUnit_of_mul_isUnit_left b))

end Projection
end JetCharts

end

end OAI.Geometry.ExoticSphere
