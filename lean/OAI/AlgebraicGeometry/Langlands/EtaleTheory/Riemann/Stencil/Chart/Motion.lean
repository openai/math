module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Stencil.Chart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Flow.Series

/-! # Moving a grid point -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
namespace Stencil.Chart
open Flow PowerSeries Grid

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {x : Ω} {S : Stencil K x}
  {J : Type} {first : J} (G : S.Chart first)
  [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω]
  (hx : Transcendental K x)
  {A : Type} [CommRing A] [Algebra K A] (v : Ω →ₐ[K] A)
  (a : J × Fin S.d)

omit [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω] in
lemma ready (d : PowerSeries A) :
    constantCoeff (C (v (G.c a.1)) + X*d) = (v.comp (G.roots a)) x := by
  simp [G.roots_x]

def move (d : PowerSeries A) : Ω →ₐ[K] PowerSeries A :=
  (motion hx _ _ (G.ready v a d)).choose

lemma move_x (d : PowerSeries A) :
    G.move hx v a d x = C (v (G.c a.1)) + X*d :=
  (motion hx _ _ (G.ready v a d)).choose_spec.1

lemma start (d : PowerSeries A) (y) :
    constantCoeff (G.move hx v a d y) = v (G.roots a y) :=
  (motion hx _ _ (G.ready v a d)).choose_spec.2 y

lemma shift {n : ℕ} {d e} (h : cut A n d = cut A n e) (y) :
    cut A (n+1) (G.move hx v a d y) = cut A (n+1) (G.move hx v a e y) :=
  sound (x := x) _ _ (by simp [start])
    (by rw [move_x,move_x,map_add,map_add,cut_X h]) y

lemma zero (y) : G.move hx v a 0 y = C (v (G.roots a y)) := by
  let f : A →ₐ[K] PowerSeries A := { C with commutes' := fun _ => algebraMap_apply.symm }
  let g := f.comp (v.comp (G.roots a))
  refine cut_ext fun n => sound (x := x) _ g (fun t => ?_) ?_ y
  · change _ = constantCoeff (C _)
    rw [start,constantCoeff_C]
    rfl
  · change _ = cut _ _ (C (v (G.roots a x)))
    rw [move_x,G.roots_x,mul_zero,add_zero]

variable {B : Type} [CommRing B] [Algebra K B]

lemma map_move (p : A →ₐ[K] B) (w : Ω →ₐ[K] B) (hw : ∀ y, p (v y) = w y) (d) (y) :
    map p.toRingHom (G.move hx v a d y) = G.move hx w a (map p.toRingHom d) y := by
  let f : PowerSeries A →ₐ[K] PowerSeries B :=
    { map p.toRingHom with commutes' := by simp [algebraMap_apply] }
  refine cut_ext fun n => sound (x := x) (f.comp (G.move hx v a d)) _ (fun t => ?_) ?_ y
  · change constantCoeff (map _ _) = _
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map]
    simp [start,hw]
  · change cut _ _ (map _ _) = _
    simp [move_x,hw]

variable [Fintype J] [DecidableEq J] {n : ℕ}

def slope : Ω :=
  ∏ j ∈ Finset.univ.erase a.1, (G.roots a x - G.c j)

omit [Algebra.FormallyEtale (Algebra.adjoin K {x}) Ω] in
lemma slope_ne : G.slope a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ m => sub_ne_zero.mpr
    (fun h => (Finset.mem_erase.mp m).1 (G.uniq (h.symm.trans (G.roots_x a))))

def speed (d : PowerSeries A) :=
  ∏ j ∈ Finset.univ.erase a.1, (G.move hx v a d x - C (v (G.c j)))

def model (d : A) (q : Fin n × Fin S.d → A) : A :=
  d * v (G.slope a) + ∑ i, q i * v (G.roots a (mon x S.b i))

def error (d : PowerSeries A) (q : Fin n × Fin S.d → PowerSeries A) :=
  d * G.speed hx v a d + ∑ i, q i * G.move hx v a d (mon x S.b i)

variable {d : PowerSeries A} {q : Fin n × Fin S.d → PowerSeries A}

lemma transport (p : A →ₐ[K] B) (w : Ω →ₐ[K] B) (hw : ∀ y, p (v y) = w y)
    (e : G.error hx v a d q = 0) :
    G.error hx w a (map p.toRingHom d) (fun i => map p.toRingHom (q i)) = 0 := by
  have h := congrArg (map p.toRingHom) e
  simp only [error,speed,map_add,map_mul,map_prod,map_sub,map_C,map_sum,
    G.map_move hx v a p w hw] at h
  simpa [error,speed,hw] using h

lemma curve (e : G.error hx v a d q = 0) :
    sectionEqn (G.move hx v a d x) (fun j => G.move hx v a d (S.b j))
      (fun j => C (v (G.c j))) (fun i => X * q i) = 0 := by
  have t : G.move hx v a d x - C (v (G.c a.1)) = X*d := by simp [move_x]
  have h : X * G.error hx v a d q = 0 := by rw [e,mul_zero]
  rw [sectionEqn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), t]
  simpa [error,speed,dot,mon,mul_add,Finset.mul_sum,mul_assoc] using h

def rest (m : ℕ) (d : PowerSeries A) (q : Fin n × Fin S.d → PowerSeries A) :=
  coeff m (G.error hx v a d q) - G.model v a (coeff m d) (fun i => coeff m (q i))

omit [Algebra K A] in
private lemma rest_mul {m : ℕ} {u z b c : PowerSeries A} (lo : cut A m u = cut A m z)
    (hi : cut A (m+1) b = cut A (m+1) c) {a : A} (e : constantCoeff b = a) :
    coeff m (u*b) - coeff m u * a = coeff m (z*c) - coeff m z * a := by
  rw [← coeff_mul_C, ← coeff_mul_C, ← map_sub, ← map_sub, ← mul_sub, ← mul_sub]
  refine (cut_iff (n := m+1)).mp ?_ m (by omega)
  suffices cut A (m+1) (u*(b-C a)) = cut A (m+1) (z*(b-C a)) by
    rw [this,map_mul,map_mul,map_sub,map_sub,hi]
  rw [Ideal.Quotient.eq, ← sub_mul, pow_succ]
  exact Ideal.mul_mem_mul (Ideal.Quotient.eq.mp lo)
    (show constantCoeff (b-C a) = 0 by simp [e])

lemma triangular {m : ℕ} {d' q'} (h : cut A m d = cut A m d')
    (e : ∀ i, cut A m (q i) = cut A m (q' i)) :
    G.rest hx v a m d q = G.rest hx v a m d' q' := by
  simp only [rest,error,map_add,map_sum,model,add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine congrArg₂ _ (rest_mul h ?_ ?_) (Finset.sum_congr rfl fun i _ =>
    rest_mul (e i) (G.shift hx v a h _) (G.start hx v a d _))
  · simp [speed,G.shift hx v a h]
  · simp [speed,start,slope]

lemma unique {d'} (e : G.error hx v a d q = 0) (e' : G.error hx v a d' q = 0) :
    d = d' := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have r := G.triangular hx v a (cut_iff.mpr ih) (q := q) (fun _ => rfl)
    rw [rest,rest,e,e',model,model] at r
    have s := (G.slope_ne a).isUnit.map v
    exact s.mul_right_cancel (add_right_cancel (sub_right_injective r))

end Stencil.Chart
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

