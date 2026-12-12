import OAI.Geometry.ExoticSphere.JetCharts.TraceIdentities

/-!
Normalize a pair of projective matrices by simultaneous conjugation on the open set specified by the
trace conditions.
-/

/-! The explicit matrix pair over a parameter ring. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2 TraceIdentities
variable {A : Type} [CommRing A]

structure NormalizedPair (u v k δ : A) where
  a : A
  b : A
  c : A
  d : A
  discriminant_root : a - b = δ
  trace_first : a + b = u
  trace_second : c + d = v
  det_first : a * b = u
  mixed_trace : c*a+d*b = k
  x : (MatrixTwo A)ˣ
  y : (MatrixTwo A)ˣ
  first_normalForm : x.val = !![a, 0;0, b]
  second_normalForm : y.val = !![c, 1;c*d-v, d]

namespace NormalizedPair
variable {u v k δ : A}
variable (l : NormalizedPair u v k δ)

def h (l : NormalizedPair u v k δ) := l.c*l.d-v

private lemma diag_exists (two : IsUnit (2 : A)) (sq : δ^2 = u*(u-4)) :
    ∃ a b, a - b = δ ∧ a + b = u ∧ a*b = u := by
  obtain ⟨t, e⟩ := isUnit_iff_exists_inv.mp two
  let a := t*(u+δ)
  let b := u-a
  have ed : a-b = δ := by
    unfold b a
    linear_combination (u+δ) * e
  have ep : a+b = u := by unfold b; ring
  refine ⟨a, b, ed, ep, (two.mul two).mul_right_inj.mp ?_⟩
  rw [←ed, ←ep] at sq
  rw [←ep]
  linear_combination -sq

lemma exists_normalizedPair (two : IsUnit (2 : A)) (hu : IsUnit u) (hv : IsUnit v)
    (hd : IsUnit δ) (sq : δ^2 = u*(u-4)) (k : A) :
    Nonempty (NormalizedPair u v k δ) := by
  obtain ⟨a, b, rfl, ep, em⟩ := diag_exists two sq
  obtain ⟨t, e⟩ := isUnit_iff_exists_inv.mp hd
  let c := t*(k-v*b)
  let d := v-c
  have y : IsUnit !![c, 1;c*d-v, d] := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, one_mul, sub_sub_cancel]
  have x : IsUnit !![a, 0;0, b] := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, mul_zero, sub_zero, em]
  refine ⟨a, b, c, d, rfl, ep, by unfold d; ring, em, ?_, x.unit, y.unit, x.unit_spec, y.unit_spec⟩
  unfold d c
  linear_combination (k-v*b) * e

lemma dy : l.c * l.d - l.h = v := sub_sub_cancel ..

lemma trx : tr l.x = u := by
  rw [tr, l.first_normalForm, Matrix.trace_fin_two]; exact l.trace_first

lemma try' : tr l.y = v := by
  rw [tr, l.second_normalForm, Matrix.trace_fin_two]; exact l.trace_second

lemma dtx : dt l.x = u := by
  rw [dt, l.first_normalForm, Matrix.det_fin_two_of, mul_zero, sub_zero, l.det_first]

lemma dty : dt l.y = v := by
  rw [dt, l.second_normalForm, Matrix.det_fin_two_of, one_mul, sub_sub_cancel]

lemma nx : normal l.x = l.x.val := normal_self _ (l.dtx.trans l.trx.symm)

lemma ny : normal l.y = l.y.val := normal_self _ (l.dty.trans l.try'.symm)

lemma tx : traceProduct l.x = u := by rw [←normal_trace, l.nx]; exact l.trx

lemma ty : traceProduct l.y = v := by rw [←normal_trace, l.ny]; exact l.try'

lemma xy : mixedTrace l.x l.y = k := by
  rw [←normals_trace, l.nx, l.ny, l.first_normalForm, l.second_normalForm]
  simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using l.mixed_trace

variable {B : Type} [CommRing B]

def map (l : NormalizedPair u v k δ) (f : A →+* B) :
    NormalizedPair (f u) (f v) (f k) (f δ) where
  a := f l.a
  b := f l.b
  c := f l.c
  d := f l.d
  discriminant_root := by rw [←map_sub,l.discriminant_root]
  trace_first := by rw [←map_add,l.trace_first]
  trace_second := by rw [←map_add,l.trace_second]
  det_first := by rw [←map_mul,l.det_first]
  mixed_trace := by rw [←map_mul,←map_mul,←map_add,l.mixed_trace]
  x := mapMatrix f l.x
  y := mapMatrix f l.y
  first_normalForm := by rw [box_map _ _ l.first_normalForm,map_zero]
  second_normalForm := by rw [box_map _ _ l.second_normalForm,map_one,map_sub,map_mul]

lemma map_h (f : A →+* B) : (l.map f).h = f l.h := by
  rw [h, h, map_sub, map_mul]; rfl

lemma similar [IsLocalRing A] (hd : IsUnit δ) {P : Prop} (hh : P → IsUnit l.h)
    {x y : (MatrixTwo A)ˣ} (tx : traceProduct x = u) (ty : traceProduct y = v)
      (xy : P → mixedTrace x y = k) :
    ∃ g : (MatrixTwo A)ˣ,
      Ad (g*l.x*g⁻¹) = Ad x ∧ (P → Ad (g*l.y*g⁻¹) = Ad y) := by
  have unit (z : (MatrixTwo A)ˣ) : IsUnit (dt z) := (Matrix.isUnit_iff_isUnit_det _).mp z.isUnit
  obtain ⟨g, e, f⟩ := diag_pair (X := normal x) (Y := normal y)
    (show IsUnit (l.a-l.b) by rwa [l.discriminant_root])
    (by rw [normal_trace, tx, l.trace_first]) (by rw [normal_det, tx, l.det_first])
    (c := l.c) (d := l.d) hh
    (fun _ => by rw [normal_trace, ty, l.trace_second])
    (fun _ => by rw [normal_det, ty, l.dy])
    (fun h => by rw [normals_trace, xy h, l.mixed_trace])
  refine ⟨g, normal_Ad _ _ ?_ ?_, fun h => normal_Ad _ _ ?_ ?_⟩
  · rw [traceProduct_conj, l.tx, ←l.dtx]
    exact unit _
  · rw [normal_conj, l.nx, l.first_normalForm, e]
  · rw [traceProduct_conj, l.ty, ←l.dty]
    exact unit _
  · rw [normal_conj, l.ny, l.second_normalForm]
    exact f h

lemma invariantHomogeneous (t : Aˣ) : diagFirst t * l.x * (diagFirst t)⁻¹ = l.x := by
  apply Units.ext
  change Ad (diagFirst t) l.x.val = l.x.val
  rw [l.first_normalForm, pinch_diag]

lemma swapMatrix_x : Ad (swapMatrix*l.x*swapMatrix⁻¹) = Ad l.x⁻¹ := by
  refine normal_Ad _ _ ?_ ?_
  · rw [traceProduct_conj, l.tx, ←l.dtx]
    exact (Matrix.isUnit_iff_isUnit_det _).mp l.x.isUnit
  rw [normal_conj, normal_inv, l.tx, l.nx, l.first_normalForm, swapMatrix_diag]

  have box (a b : A) : (a+b) • 1 - !![a, 0;0, b] = !![b, 0;0, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [←box, l.trace_first]

lemma swap_x {u' v' k' δ' : A} (l' : NormalizedPair u' v' k' δ')
    (two : IsUnit (2 : A)) (hu : u' = u) (hd : δ' = -δ) :
    swapMatrix*l'.x*swapMatrix⁻¹ = l.x := by
  have h : l'.a = l.b := by
    apply two.mul_right_inj.mp
    linear_combination l'.trace_first - l.trace_first + l'.discriminant_root + l.discriminant_root + hu + hd
  have j : l'.b = l.a := by linear_combination l'.trace_first + hu - l.trace_first - h
  apply Units.ext
  change Ad swapMatrix l'.x.val = l.x.val
  rw [l'.first_normalForm, l.first_normalForm, swapMatrix_diag, h, j]

lemma pole (g : (MatrixTwo A)ˣ) :
    normal (g*l.x*g⁻¹) - l.b • 1 = δ • Ad g (matrixUnit 0 0) := by
  rw [normal_conj, l.nx, l.first_normalForm]
  have m : l.b • (1 : MatrixTwo A) = Ad g (l.b • 1) := by rw [map_smul,map_one]
  rw [m, ←map_sub, flag_box, map_smul, l.discriminant_root]

lemma strip (g : (MatrixTwo A)ˣ) (i j : Fin 2) :
    Ad g (matrixUnit i i) * normal (g*l.y*g⁻¹) * Ad g (matrixUnit j j) =
      l.y.val i j • Ad g (matrixUnit i j) := by
  rw [normal_conj, l.ny, ←map_mul, ←map_mul, strip_boxes, map_smul]

lemma y01 : l.y.val 0 1 = 1 := by rw [l.second_normalForm]; rfl

lemma y10 : l.y.val 1 0 = l.h := by rw [l.second_normalForm]; rfl

end NormalizedPair
end JetCharts

end

end OAI.Geometry.ExoticSphere
