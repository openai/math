import Mathlib.Tactic

/-!
Vieta involutions lower the degree of polynomial solutions of the Fricke cubic. Algebraic
independence of two constant terms forces all three polynomials to be constant.
-/

namespace OAI.Geometry.ExoticSphere

open Polynomial
open scoped Polynomial
noncomputable section

namespace TraceRigidity

def Fricke {R : Type*} [CommRing R] (a b c d : R) (x y z : R) :=
  x^2 + y^2 + z^2 - x*y*z = a*x + b*y + c*z + d

namespace Fricke
variable {R S : Type*} [CommRing R] [CommRing S] {a b c d x y z : R}

lemma map (e : Fricke a b c d x y z) (f : R →+* S) :
    Fricke (f a) (f b) (f c) (f d) (f x) (f y) (f z) := by
  simpa [Fricke, map_add, map_sub, map_mul, map_pow] using congrArg f e

lemma swap (e : Fricke a b c d x y z) : Fricke b a c d y x z := by
  unfold Fricke at *; rw [mul_comm y x, add_comm (y^2) (x^2), add_comm (b*y) (a*x)]; exact e

lemma cycle (e : Fricke a b c d x y z) : Fricke b c a d y z x := by
  unfold Fricke at *
  apply sub_eq_zero.mp
  linear_combination e

lemma vieta (e : Fricke a b c d x y z) : Fricke a b c d x y (c+x*y-z) := by
  unfold Fricke at *; apply sub_eq_zero.mp
  linear_combination e

lemma mul_vieta (e : Fricke a b c d x y z) : z*(c+x*y-z) = x^2+y^2-a*x-b*y-d := by
  unfold Fricke at *; apply sub_eq_zero.mp; linear_combination -e

end Fricke
variable (k : Type*) {K : Type*} [CommRing k] [Field K] [Algebra k K]

local notation "kk" => algebraMap k K

/-- Independence over the indicated constants. -/
def IndependentPair (x y : K) := AlgebraicIndependent k ![x, y]

namespace IndependentPair
variable {k} {x y z : K}

lemma symm (h : IndependentPair k x y) : IndependentPair k y x := by
  let f : Fin 2 → Fin 2 := ![1, 0]
  have g := AlgebraicIndependent.comp h f (by decide : Function.Injective f)
  change AlgebraicIndependent k ![y, x]
  rw [show ![y, x] = ![x, y] ∘ f by ext i; fin_cases i <;> rfl]; exact g

lemma transcendental_right (h : IndependentPair k x y) : Transcendental k y :=
  AlgebraicIndependent.transcendental h 1

lemma transcendental_left (h : IndependentPair k x y) : Transcendental k x :=
  h.symm.transcendental_right

lemma iff : IndependentPair k x y ↔
    Transcendental k x ∧ Transcendental (Algebra.adjoin k ({x} : Set K)) y := by
  let f : Option Unit → Fin 2 := fun u => u.elim 1 (fun _ => 0)
  let e := Equiv.ofBijective f (by decide : Function.Bijective f)
  have hs :
      IndependentPair k x y ↔ AlgebraicIndependent k (fun o : Option Unit ↦ o.elim y
          (fun _ => x)) := by
    exact (algebraicIndependent_equiv' e (by ext i; cases i <;> rfl)).symm
  rw [hs, AlgebraicIndependent.option_iff,
    Set.range_const (ι := Unit), algebraicIndependent_unique_type_iff]

lemma transport {a b c d : k} (f : Fricke (kk a) (kk b) (kk c) (kk d) x y z)
    (h : IndependentPair k x y) : IndependentPair k x z := by
  rw [iff] at h ⊢
  refine ⟨h.1, fun hz => ?_⟩
  apply h.2
  apply IsAlgebraic.adjoin_of_forall_isAlgebraic (s := ({x, z} : Set K)) ?_
  · let E := Algebra.adjoin k ({x, z} : Set K)
    let x' : E := ⟨x, Algebra.subset_adjoin (by simp)⟩
    let z' : E := ⟨z, Algebra.subset_adjoin (by simp)⟩
    let g := algebraMap k E
    let t : E := x'*z'+g b
    let r : E := x'^2 + z'^2-g a*x'-g c*z'-g d
    refine ⟨X^2-C t*X+C r, fun hv => ?_, ?_⟩
    · have : (1:E)=0 := by simpa [coeff_X_pow] using congrArg (fun p : Polynomial E => p.coeff 2) hv
      exact one_ne_zero this
    · change Polynomial.eval₂ (algebraMap E K) y _ = _
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_sub, eval₂_pow, map_add, map_mul, t,
          r, map_sub, map_pow]
      change y^2 - (x*z + kk b)*y + (x^2 + z^2 - kk a*x-kk c*z-kk d) = 0
      unfold Fricke at f; linear_combination f
  · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, and_imp]
    rintro _ (rfl|rfl) hn
    · exact (hn rfl).elim
    exact hz

end IndependentPair

section conic
variable {k}

variable [Nontrivial k]

private lemma discriminant_ne_zero {t : K} (u : Transcendental k t) : (t^2 : K) ≠ 4 := by
  intro h
  apply u
  refine ⟨(X^2 - C 4),
      fun hv => ?_, by simp only [map_sub, map_pow, aeval_X, map_ofNat, h, sub_self]⟩
  have := congrArg (fun p : Polynomial k => p.coeff 2) hv; simp [coeff_X_pow] at this

private lemma conic_norm_ne_zero {t : K} (u : Transcendental k t) (a b c d : k) :
    (kk a*t + kk d - t^2)*(4-t^2) + (kk b)^2 + (kk c)^2 + t*kk b*kk c ≠ 0 := by
  intro e
  apply u
  refine ⟨X^4 - C a*X^3 + C (-4 - d)*X^2 + C (4*a+b*c)*X + C (4*d+b^2+c^2),
    fun h => ?_, ?_⟩
  · have := congrArg (fun p : Polynomial k => p.coeff 4) h
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        OfNat.ofNat_ne_zero, ite_eq_left] at this
    norm_num at this
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_ofNat, map_neg]
    linear_combination e

private lemma natDegree_zero_iff (p : Polynomial K) : p.natDegree = 0 ↔ p = C (p.coeff 0) := by
  constructor
  · exact Polynomial.eq_C_of_natDegree_eq_zero
  · intro h; rw [h, natDegree_C]

private lemma coeff_sq_top {P : Polynomial K} {n : ℕ} (h : P.natDegree ≤ n) :
    (P^2).coeff (2*n) = (P.coeff n)^2 := by
  rw [pow_two, two_mul, coeff_mul_add_eq_of_natDegree_le h h, pow_two]

private theorem constant_on_transcendental_fiber {t : K} (u : Transcendental k t)
    {P Q : Polynomial K}
    {a b c d : k}
    (h : Fricke (C (kk a)) (C (kk b)) (C (kk c)) (C (kk d)) (C t) P Q) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  let m := 4-t^2
  have hm : m ≠ 0 := sub_ne_zero.mpr (discriminant_ne_zero u).symm
  let n := (kk a*t + kk d - t^2)*m + (kk b)^2 + (kk c)^2 + t*kk b*kk c
  have hn : n ≠ 0 := conic_norm_ne_zero u _ _ _ _
  let b1 := 2*kk b + t*kk c
  let c1 := 2*kk c + t*kk b
  let Y := C m * P - C b1
  let Z := C m * Q - C c1
  unfold Fricke at h
  have e : Y^2 + Z^2 - C t * Y*Z = C (m*n) := by
    dsimp [Y, Z, b1, c1, n, m]
    simp only [map_mul, map_add, map_ofNat, map_pow, map_sub]
    linear_combination (4-(C t)^2)^2*h
  suffices Y.natDegree = 0 ∧ Z.natDegree = 0 by
    constructor
    · have E : C m * P = Y + C b1 := eq_add_of_sub_eq rfl
      apply Nat.eq_zero_of_le_zero
      rw [← natDegree_C_mul (p := P) hm, E]
      apply le_trans (natDegree_add_le ..); simp [this.1]
    · have E : C m * Q = Z + C c1 := eq_add_of_sub_eq rfl
      apply Nat.eq_zero_of_le_zero
      rw [← natDegree_C_mul (p := Q) hm, E]
      apply le_trans (natDegree_add_le ..); simp [this.2]
  by_contra w
  let r := max Y.natDegree Z.natDegree
  let y := Y.coeff r
  let z := Z.coeff r
  have hy : Y.natDegree ≤ r := Nat.le_max_left _ _
  have hz : Z.natDegree ≤ r := Nat.le_max_right _ _
  have hr : 0 < r := by omega
  have nt : (Y^2 + Z^2 - C t * (Y*Z)).coeff (2*r) = 0 := by
    rw [← mul_assoc, e, coeff_C]
    exact ite_eq_right (by omega)
  rw [coeff_sub, coeff_add, coeff_sq_top hy, coeff_sq_top hz, coeff_C_mul, two_mul,
    coeff_mul_add_eq_of_natDegree_le hy hz] at nt
  change y^2 + z^2 - t*(y*z) = 0 at nt
  have zy : z ≠ 0 := by
    intro ez
    have ey : y = 0 := by simpa [ez] using nt
    rcases Nat.le_total Y.natDegree Z.natDegree with g|g
    · have : Z = 0 := by simpa [z,r,Nat.max_eq_right g,coeff_natDegree] using ez
      change 0 < max _ _ at hr; rw [Nat.max_eq_right g, this, natDegree_zero] at hr; omega
    have : Y = 0 := by simpa [y,r,Nat.max_eq_left g,coeff_natDegree] using ey
    change 0 < max _ _ at hr; rw [Nat.max_eq_left g, this, natDegree_zero] at hr; omega
  let l := y/z
  have hl : l^2 - t*l + 1 = 0 := by
    unfold l
    field_simp
    linear_combination nt
  let l' := t-l
  have he : l * l' = 1 := by dsimp [l']; linear_combination -hl
  have had : l+l'=t := by dsimp [l']; ring
  have hd : l ≠ l' := by
    intro h
    apply discriminant_ne_zero u
    rw [h] at he had
    rw [←had]
    linear_combination 4*he
  let yy := Y-C l*Z
  let zz := Y-C l'*Z
  have mul_yz : yy*zz = C (m*n) := by
    dsimp [yy, zz]
    calc _ = Y^2+ C (l*l')*Z^2 - C (l+l')*Y*Z := by rw [map_mul,map_add]; ring
         _ = C (m*n) := by rwa [he,had,map_one,one_mul]
  have hprod : yy * zz ≠ 0 := by rw [mul_yz]; exact fun h => (mul_ne_zero hm hn) (C_eq_zero.mp h)
  have hdeg := congrArg natDegree mul_yz
  rw [natDegree_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod), natDegree_C] at hdeg
  apply w
  have g1 : yy.natDegree=0 := by omega
  have g2 : zz.natDegree=0 := by omega
  have EZ : C (l'-l)*Z = yy-zz := by unfold yy zz; rw [map_sub]; ring
  have hZ : Z.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← natDegree_C_mul (a := l'-l) (p := Z) (sub_ne_zero.mpr hd.symm), EZ]
    exact le_trans (natDegree_sub_le ..) (by simp [g1, g2])
  have EY : Y = yy + C l*Z := eq_add_of_sub_eq rfl
  refine ⟨Nat.eq_zero_of_le_zero ?_, hZ⟩
  rw [EY]

  apply le_trans (natDegree_add_le ..)
  have p := natDegree_C_mul_le l Z
  omega

end conic

variable {k} [Nontrivial k]
variable {A B X' : K[X]} {a b c d : K}

private theorem natDegree_vieta_lt (h : Fricke (C a) (C b) (C c) (C d) A B X')
    (nA : 0 < A.natDegree) (nB : 0 < B.natDegree) (nX : 0 < X'.natDegree)
    (mA : A.natDegree ≤ X'.natDegree) (mB : B.natDegree ≤ X'.natDegree) :
    (C c + A * B - X').natDegree < X'.natDegree := by
  have ha : A ≠ 0 := fun e => by simp [e] at nA
  have hb : B ≠ 0 := fun e => by simp [e] at nB
  have hx : X' ≠ 0 := fun e => by simp [e] at nX
  let z := X'.natDegree
  let y := B.natDegree
  let x := A.natDegree
  have eq1 : z+x+y ≤ z+z := by
    calc z+x+y = (A*B*X').natDegree := by rw [natDegree_mul (mul_ne_zero ha hb) hx, natDegree_mul ha hb]; omega
         _ ≤ z+z := by
           rw [show A*B*X' = A^2+B^2+X'^2 - (C a*A + C b*B + C c*X' + C d) from by unfold Fricke at h; linear_combination -h]
           apply le_trans (natDegree_sub_le ..)
           have hs := natDegree_add_le (A^2+B^2) (X'^2)
           have ht := natDegree_add_le (A^2) (B^2)
           have a₂ := natDegree_pow_le (p := A) (n := 2)
           have b₂ := natDegree_pow_le (p := B) (n := 2)
           have z₂ := natDegree_pow_le (p := X') (n := 2)
           have du := natDegree_add_le (C a*A + C b*B + C c*X') (C d)
           have dv := natDegree_add_le (C a*A + C b*B) (C c*X')
           have dw := natDegree_add_le (C a*A) (C b*B)
           rw [natDegree_C] at du
           have g1 := natDegree_C_mul_le a A
           have g2 := natDegree_C_mul_le b B
           have g3 := natDegree_C_mul_le c X'
           change _ ≤ X'.natDegree+X'.natDegree

           omega
  have nt1 : x < z := by omega
  have nt2 : y < z := by omega
  by_cases m : C c + A*B-X' = 0
  · simpa [m] using nX
  have hn : z+(C c + A*B-X').natDegree < z+z := by
    calc z+(C c + A*B-X').natDegree = (X'*(C c + A*B-X')).natDegree := (natDegree_mul hx m).symm
         _ < z+z := by
           rw [h.mul_vieta]
           apply lt_of_le_of_lt (natDegree_sub_le ..)
           have hu := natDegree_sub_le (A^2+B^2-C a*A) (C b*B)
           have hv := natDegree_sub_le (A^2+B^2) (C a*A)
           have hs := natDegree_add_le (A^2) (B^2)
           have a₂ := natDegree_pow_le (p := A) (n := 2)
           have b₂ := natDegree_pow_le (p := B) (n := 2)
           have a₁ := natDegree_C_mul_le a A
           have b₁ := natDegree_C_mul_le b B
           rw [natDegree_C]
           omega
  omega

variable (k)

theorem fricke_constant_of_independent_pair (a b c d : k) (A B Z : Polynomial K)
    (h : Fricke (C (kk a)) (C (kk b)) (C (kk c)) (C (kk d)) A B Z)
    (ind : IndependentPair k (A.coeff 0) (B.coeff 0)) :
    A.natDegree + B.natDegree + Z.natDegree = 0 := by
  let m := A.natDegree+B.natDegree+Z.natDegree
  suffices ∀ r : ℕ, ∀ (a b c d : k) (A B Z : Polynomial K),
      Fricke (C (kk a)) (C (kk b)) (C (kk c)) (C (kk d)) A B Z →
      IndependentPair k (A.coeff 0) (B.coeff 0) → A.natDegree+B.natDegree+Z.natDegree = r → r = 0 from this m a b c d A B Z h ind rfl
  intro r
  induction r using Nat.strong_induction_on with | h r ih => ?_
  intro a b c d A B Z e v g
  have E : Fricke (kk a) (kk b) (kk c) (kk d) (A.coeff 0) (B.coeff 0) (Z.coeff 0) := by
    have er := e.map (constantCoeff : Polynomial K →+* K)
    simpa only [constantCoeff_apply, coeff_C_zero] using er
  have w := v.transport E
  have u := v.symm.transport E.swap
  by_cases ia : A.natDegree = 0
  · have hq := (natDegree_zero_iff A).1 ia
    rw [hq] at e; obtain ⟨j, l⟩ := constant_on_transcendental_fiber v.transcendental_left e; omega
  by_cases ib : B.natDegree = 0
  · have er := e.cycle
    rw [(natDegree_zero_iff B).1 ib] at er; obtain ⟨j, l⟩ := constant_on_transcendental_fiber v.transcendental_right er; omega
  by_cases iz : Z.natDegree = 0
  · have er := e.cycle.cycle
    rw [(natDegree_zero_iff Z).1 iz] at er; obtain ⟨j, l⟩ := constant_on_transcendental_fiber w.transcendental_right er; omega

  exfalso
  have descend (X Y W : Polynomial K) (a b c : k)
      (e : Fricke (C (kk a)) (C (kk b)) (C (kk c)) (C (kk d)) X Y W)
      (v : IndependentPair k (X.coeff 0) (Y.coeff 0))
      (ix : X.natDegree ≠ 0) (iy : Y.natDegree ≠ 0) (iw : W.natDegree ≠ 0)
      (g : X.natDegree+Y.natDegree+W.natDegree = r)
      (hx : X.natDegree ≤ W.natDegree) (hy : Y.natDegree ≤ W.natDegree) : False := by
    let W' := C (kk c)+X*Y-W
    have et := e.vieta
    have lt : W'.natDegree < W.natDegree :=
      natDegree_vieta_lt e (Nat.pos_of_ne_zero ix) (Nat.pos_of_ne_zero iy)
        (Nat.pos_of_ne_zero iw) hx hy
    have j := ih (X.natDegree+Y.natDegree+W'.natDegree) (by omega) _ _ _ _ _ _ _ et v rfl
    omega
  by_cases m1 : A.natDegree ≤ Z.natDegree ∧ B.natDegree ≤ Z.natDegree
  · exact descend A B Z a b c e v ia ib iz g m1.1 m1.2
  by_cases m2 : B.natDegree ≤ A.natDegree
  · exact descend B Z A b c a e.cycle u ib iz ia (by omega) m2 (by omega)
  exact descend Z A B c a b e.cycle.cycle w.symm iz ia ib (by omega) (by omega) (by omega)

end TraceRigidity

end

end OAI.Geometry.ExoticSphere
