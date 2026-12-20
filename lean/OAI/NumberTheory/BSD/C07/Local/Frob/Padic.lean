module
public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.AG.Air.Weight
public import OAI.NumberTheory.BSD.C03.Lit.Power
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import OAI.NumberTheory.BSD.C04.Cells.Minor
import OAI.NumberTheory.RankCircuits.EC.Good

/-!
# A controlled Frobenius lift

On the affine patch over ℤ there is a Frobenius lift multiplicative mod
p^L, for any requested L. Its weight loss mod p^i relative to weight
scaling by p is bounded linearly in i, uniformly in L and the input
weight. Constructed for any good prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Air
open RankCircuits.EC (Geo)

variable {A B : Type*} [CommRing A] [CommRing B] {E : Geo}
local notation "S" => Air E A false
variable {s t u v : Air E A false}

/-- Equality modulo a principal scalar. -/
def Same (d : A) (s t : S) := algebraMap A S d ∣ s - t

variable {d : A}

@[refl] lemma Same.refl (s : S) : Same d s s := by simp [Same]

@[symm] lemma Same.symm (h : Same d s t) : Same d t s :=
  (dvd_neg.mpr h).trans (dvd_of_eq (neg_sub s t))

lemma Same.trans (h : Same d s t) (g : Same d t u) : Same d s u := by
  unfold Same
  rw [← sub_add_sub_cancel s t u]
  exact dvd_add h g

instance : Trans (Same (E := E) d) (Same d) (Same d) where trans := Same.trans

lemma Same.weaken {d' : A} (h : Same d s t) (hd : d' ∣ d) : Same d' s t :=
  (map_dvd (algebraMap A S) hd).trans h

lemma Same.weakenPow {i j : ℕ} (h : Same (d^j) s t) (hij : i ≤ j) : Same (d^i) s t :=
  h.weaken (pow_dvd_pow _ hij)

lemma Same.add (h : Same d s t) (g : Same d u v) : Same d (s+u) (t+v) := by
  unfold Same; rw [add_sub_add_comm]; exact dvd_add h g

lemma Same.mul (h : Same d s t) (g : Same d u v) : Same d (s*u) (t*v) := by
  unfold Same; rw [show s*u-t*v = (s-t)*u+t*(u-v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

lemma Same.map (h : Same d s t) (f : A →+* B) : Same (f d) (map f s) (map f t) := by
  unfold Same; rw [← map_algebraMap, ← map_sub]
  exact map_dvd _ h

lemma Same.trunc (h : Same d s t) (n : ℕ) : Same d (trunc n s) (trunc n t) := by
  obtain ⟨e,he⟩ := h
  use Air.trunc n e
  rw [← map_sub, he, ← Algebra.smul_def, map_smul, Algebra.smul_def]

lemma Same.coeff (h : Same d s t) (i : ℕ) : d ∣ wtCoeff i s - wtCoeff i t := by
  obtain ⟨e,he⟩ := h
  use wtCoeff i e
  rw [← map_sub, he, ← Algebra.smul_def, map_smul, smul_eq_mul]

@[simp] lemma same_zero : Same d s 0 ↔ algebraMap A S d ∣ s := by simp [Same]

/-- Weight ≤ n with an allowance C per power of d. -/
inductive Tame (d : A) (C : ℕ) (n : ℤ) : S → Prop where
  | zero : Tame d C n 0
  | add {s t : S} : Tame d C n s → Tame d C n t → Tame d C n (s+t)
  | term {s : S} {m : ℕ} (i : ℕ) : Wt s m → (m : ℤ) ≤ n + C*i → Tame d C n (d^i • s)

variable {C : ℕ} {n m : ℤ}

lemma Tame.mono (hs : Tame d C m s) (h : m ≤ n) : Tame d C n s := by
  induction hs with
  | zero => exact .zero
  | add _ _ hs ht => exact hs.add ht
  | term i hs hi => exact .term i hs (by omega)

lemma Tame.map (hs : Tame d C n s) (f : A →+* B) : Tame (f d) C n (map f s) := by
  induction hs with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hs ht => rw [map_add]; exact hs.add ht
  | term i hs hi =>
    rw [map_smul_base, map_pow]
    exact .term i (hs.map f) hi

lemma Wt.tame {m : ℕ} (hs : Wt s m) : Tame d C m s := by
  simpa using Tame.term (d := d) (C := C) (n := m) 0 hs (by simp)

lemma tame_one : Tame d C 0 (1 : S) := wt_one.tame

lemma Tame.mul (hs : Tame d C m s) (ht : Tame d C n t) : Tame d C (m+n) (s*t) := by
  induction hs with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h k => rw [add_mul]; exact h.add k
  | term i hs hi =>
    induction ht with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h k => rw [mul_add]; exact h.add k
    | term j ht hj =>
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]
      exact .term _ (hs.mul ht) (by push_cast; rw [mul_add]; omega)

lemma Tame.smul (hs : Tame d C m s) (a : A) : Tame d C m (a • s) := by
  simpa [Algebra.smul_def] using (wt_algebraMap a).tame.mul hs

lemma Tame.neg (hs : Tame d C m s) : Tame d C m (-s) := by simpa using hs.smul (-1)

lemma Tame.pow (hs : Tame d C m s) (r : ℕ) : Tame d C (m*r) (s^r) := by
  induction r with
  | zero => simpa using tame_one (E := E) (d := d) (C := C)
  | succ r h => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact h.mul hs

lemma tame_const : Tame d C (-(C:ℤ)) (algebraMap A S d) := by
  simpa [Algebra.smul_def] using Tame.term (d := d) (C := C) (n := -(C:ℤ)) 1
    (wt_one (E := E)) (by simp)

/-- Ignoring truncation errors to lower precision. -/
lemma Tame.trunc (hs : Tame d C m s) {n : ℕ}
    (i : ℕ) (hi : m + C*((i:ℤ)-1) ≤ (n : ℤ)) : Same (d^i) (trunc n s) s := by
  induction hs with
  | zero => rw [map_zero]
  | add _ _ h k => rw [map_add]; exact h.add k
  | term j hs hj =>
    rw [map_smul]
    rcases le_or_gt i j with h | h
    · refine Same.weakenPow ?_ h
      unfold Same
      rw [← smul_sub, Algebra.smul_def]
      exact dvd_mul_right _ _
    · have h' : (C:ℤ)*j ≤ (C:ℤ)*((i:ℤ)-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      rw [(hs.mono (by omega : _ ≤ n)).trunc]

/-! ### One-dimensional Hensel iteration -/

private lemma hensel (g h i j : S) {B : ℕ}
    (hg : Wt g B) (hh : Wt h B) (hi : Wt i B) (hj : Wt j B)
    (L : ℕ) :
    let D := algebraMap A S d
    ∃ t : S, Tame d (2*B) (-(B:ℤ)) t ∧ D ∣ t ∧
      D^L ∣ D*g + (1+D*h)*t + i*t^2 + j*t^3 := by
  intro D
  induction L with
  | zero => exact ⟨0, .zero, dvd_zero _, by simp⟩
  | succ L ih =>
    obtain ⟨t,ht,dt,et⟩ := ih
    let k := D*h + i*t + j*t^2
    have hD : Tame d (2*B) (-((2*B:ℕ):ℤ)) D := tame_const
    have hk : Tame d (2*B) 0 k :=
      ((hD.mul hh.tame).mono (by omega) |>.add
        ((hi.tame.mul ht).mono (by omega))).add
        ((hj.tame.mul (ht.pow 2)).mono (by push_cast; omega))
    let u := -(D*g + k*t)
    have du : D ∣ u :=
      dvd_neg.mpr (dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right dt _))
    refine ⟨u, (((hD.mul hg.tame).mono (by omega)).add
        ((hk.mul ht).mono (by omega))).neg, du, ?_⟩
    have dk : D ∣ D*h + i*(u+t) + j*(u^2+u*t+t^2) :=
      dvd_add (dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (dvd_add du dt) _))
        (dvd_mul_of_dvd_right (dvd_add (dvd_add (by rw [sq]; exact dvd_mul_of_dvd_left du _)
          (dvd_mul_of_dvd_left du _)) (by rw [sq]; exact dvd_mul_of_dvd_left dt _)) _)
    have hu : D*g + u + D*h*t + i*t^2 + j*t^3 = 0 := by dsimp [u,k]; ring
    have eu : D^L ∣ u - t := by
      convert dvd_neg.mpr et using 1
      linear_combination hu
    rw [pow_succ]
    convert mul_dvd_mul eu dk using 1
    linear_combination hu

lemma same_iff_coeff : Same d s t ↔ ∀ i, d ∣ wtCoeff i s - wtCoeff i t := by
  refine ⟨Same.coeff, fun h => ?_⟩
  obtain ⟨n,hn⟩ := wt_exists (s - t)
  unfold Same
  rw [← hn.trunc, trunc_apply]
  apply Finset.dvd_sum
  intro i _
  rw [map_sub, Algebra.smul_def]
  exact dvd_mul_of_dvd_left (map_dvd _ (h i)) _

lemma same_of_map (f : A →+* B) (hf : ∀ a, f a = 0 → d ∣ a)
    (h : map f s = map f t) : Same d s t :=
  same_iff_coeff.mpr fun i => hf _ (by rw [map_sub, ← wtCoeff_map, ← wtCoeff_map, h, sub_self])

section CharP
variable (p : Nat.Primes) [CharP A p.val]

instance air_charP {q : ℕ} [CharP A q] : CharP S q where
  cast_eq_zero_iff n := by
    rw [← map_natCast (algebraMap A S),
      (map_eq_zero_iff _ algebraMap_injective), CharP.cast_eq_zero_iff A q]

lemma curve_pow : curve E false ((x:S)^p.val) = ((y:S)^p.val)^2 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let f := frobenius S p.val
  change curve E false (f x) = (f y)^2
  rw [← map_curve, ← map_pow, equation]
end CharP

section Direction
open RankCircuits.EC (discriminant)

private lemma bezout {x y : A} (e : y^2 = curve E false x)
    (h : IsUnit (discriminant E.a E.b : A)) :
    ∃ u v : A, (3*x^2+E.a)*u - 2*y*v = 1 := by
  let d := 3*x^2+(E.a:A)
  let r := 16*((3*x)^2-4*d)
  let s := 4*(-4*(3*x)^3-27*y^2+18*(3*x)*d)
  -- Cf. RankCircuits.EC.On.discriminant_expansion
  have hd : d^2*r + (2*y)^2*s = (discriminant E.a E.b : A) := by
    dsimp [r,s,d,discriminant]; push_cast
    rw [mul_pow 2 y, e]
    unfold curve
    ring
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨d*r*z, -(2*y*s*z), ?_⟩
  change d*(d*r*z) - 2*y*(-(2*y*s*z)) = _
  linear_combination hz + z*hd

local notation "I" => Air E ℤ false

private lemma direction {p : Nat.Primes} (hp : E.Good p) :
    let X := (x:I)^p.val
    let Y := (y:I)^p.val
    ∃ g h u v : I, curve E false X - Y^2 = p.val*g ∧
      (3*X^2+E.a)*u - 2*Y*v = 1 + p.val*h := by
  intro X Y
  have : Fact p.val.Prime := ⟨p.property⟩
  let f := Int.castRingHom (ZMod p.val)
  let r : I →+* _ := map f
  have hr : Function.Surjective r :=
    map_surjective f (ZMod.ringHom_surjective f)
  have kr {s t : I} (h : r s = r t) : (p.val : I) ∣ s - t := by
    rw [← map_natCast (algebraMap ℤ I)]
    exact same_of_map f (fun a => (CharP.intCast_eq_zero_iff _ p.val _).mp) h
  have e : curve E false (r X) = (r Y)^2 := by
    simp only [X,Y,r,map_pow,map_x,map_y]
    exact curve_pow p
  obtain ⟨g, hg⟩ := kr (show r (curve E false X) = r (Y^2) by
    rw [map_curve,map_pow r Y,e])
  have hd := (hp.smooth (ZMod p.val))
  obtain ⟨U,V,hUV⟩ := bezout e.symm (by
    rw [← map_intCast (algebraMap (ZMod p.val) (Air E _ false))]
    exact (isUnit_iff_ne_zero.mpr hd).map _)
  obtain ⟨u,rfl⟩ := hr U
  obtain ⟨v,rfl⟩ := hr V
  obtain ⟨h,hh⟩ := kr (show r ((3*X^2+E.a)*u - 2*Y*v) = r 1 by simpa [map_ofNat] using hUV)
  exact ⟨g,h,u,v,hg,by rw [← hh]; abel⟩
end Direction

/-! ### Lift data -/

structure Lift (E : Geo) (p : Nat.Primes) where
  slope : ℕ
  xval : ℕ → Air E ℤ false
  yval : ℕ → Air E ℤ false
  xtame : ∀ L, Tame (p.val : ℤ) slope (2*p.val) (xval L)
  ytame : ∀ L, Tame (p.val : ℤ) slope (3*p.val) (yval L)
  xred : ∀ L, Same (p.val : ℤ) (xval L) (x^p.val)
  yred : ∀ L, Same (p.val : ℤ) (yval L) (y^p.val)
  equation : ∀ L, Same ((p.val : ℤ)^L) (curve E false (xval L)) ((yval L)^2)

lemma wt_finset (T : Finset S) : ∃ n, ∀ t ∈ T, Wt t n := by
  choose w hw using wt_exists (E := E) (A := A)
  exact ⟨T.sup w, fun t ht => (hw t).mono (Finset.le_sup ht)⟩

variable {p : Nat.Primes}

local notation "I" => Air E ℤ false

lemma exists_lift (hp : E.Good p) : Nonempty (Lift E p) := by
  classical
  let X := (x:I)^p.val
  let Y := (y:I)^p.val
  obtain ⟨g,h,u,v,hg,hh⟩ := direction hp
  change curve E false X - Y^2 = _ at hg
  change (3*X^2+E.a)*u - 2*Y*v = _ at hh
  let i := 3*X*u^2 - v^2
  let j := u^3
  obtain ⟨W,hw⟩ := wt_finset {g,h,i,j,u,v}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨wg,wh,wi,wj,wu,wv⟩ := hw
  choose t wt dt et using hensel (d := (p.val : ℤ)) g h i j wg wh wi wj
  refine ⟨⟨2*W, fun L => X + u*t L, fun L => Y + v*t L, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L
    exact ((wt_x.pow _).tame.mono (by push_cast; exact le_rfl)).add
      ((wu.tame.mul (wt L)).mono (by omega))
  · intro L
    exact ((wt_y.pow _).tame.mono (by push_cast; exact le_rfl)).add
      ((wv.tame.mul (wt L)).mono (by omega))
  · intro L; rw [Same, add_sub_cancel_left]; exact dvd_mul_of_dvd_right (dt L) _
  · intro L; rw [Same, add_sub_cancel_left]; exact dvd_mul_of_dvd_right (dt L) _
  · intro L
    rw [Same, map_pow]
    convert et L using 1
    rw [map_natCast, ← hg, ← hh]
    dsimp only [i,j,curve]
    ring

/-! ### Substitution -/

namespace Lift
variable (F : Lift E p) (L : ℕ)

def X : S := Air.map (Int.castRingHom _) (F.xval L)
def Y : S := Air.map (Int.castRingHom _) (F.yval L)

lemma tame_X : Tame (p.val : A) F.slope (2*p.val) (F.X L) := by
  simpa only [X, map_natCast] using (F.xtame L).map (Int.castRingHom A)

lemma tame_Y : Tame (p.val : A) F.slope (3*p.val) (F.Y L) := by
  simpa only [Y, map_natCast] using (F.ytame L).map (Int.castRingHom A)

lemma same_X : Same (p.val : A) (F.X L) (x^p.val) := by
  simpa [X] using (F.xred L).map (Int.castRingHom A)

lemma same_Y : Same (p.val : A) (F.Y L) (y^p.val) := by
  simpa [Y] using (F.yred L).map (Int.castRingHom A)

def act : S →ₗ[A] S where
  toFun := subst (algebraMap A _) (F.X L) (F.Y L)
  map_add' _ _ := subst_add ..
  map_smul' a s := by rw [subst_smul]; exact (Algebra.smul_def a _).symm

lemma act_basis (i : ℕ × Bool) :
    F.act L (basis i : S) = F.X L^i.1 * F.Y L^i.2.toNat := by rw [basis_apply]; exact subst_basis ..

lemma act_tame {k : ℕ} (hs : Wt s k) :
    Tame (p.val : A) F.slope (p.val*k) (F.act L s) := by
  refine wt_induction hs ?_ ?_ ?_ ?_
  · rw [map_zero]; exact .zero
  · intro i hi h
    rw [mon, ite_eq_right h, act_basis]
    refine (((F.tame_X L).pow _).mul ((F.tame_Y L).pow _)).mono ?_
    have hk : ((wt (idx i) : ℕ) : ℤ) ≤ (k:ℤ) := by rw [wt_idx h]; exact_mod_cast hi
    convert Int.mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg p.val) using 1
    unfold wt; push_cast; ring
  · intro a b ha hb
    rw [map_add]
    exact ha.add hb
  · intro a b hb
    rw [map_smul]
    exact hb.smul a

lemma act_mul (s t : S) :
    Same ((p.val : A)^L) (F.act L (s*t)) (F.act L s * F.act L t) := by
  have h : Same ((p.val : A)^L) (curve E false (F.X L)) ((F.Y L)^2) := by
    simpa [X,Y,map_curve] using (F.equation L).map (Int.castRingHom A)
  simp only [act, Same, LinearMap.coe_mk, AddHom.coe_mk, subst_mul, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

lemma act_one : F.act L (1:S) = 1 := by
  simpa [basis_apply] using F.act_basis (A := A) L (0,false)

lemma act_pow (s : S) (n : ℕ) :
    Same ((p.val : A)^L) (F.act L (s^n)) (F.act L s ^ n) := by
  induction n with
  | zero => rw [pow_zero, act_one, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (F.act_mul ..).trans (ih.mul (.refl _))

lemma map_act (f : A →+* B) (s : S) :
    map f (F.act L s) = F.act L (map f s) := by
  induction s using mon_induction with
  | mon n j =>
    rw [← basis_apply (n,j), act_basis, map_basis, act_basis]
    rw [map_mul, map_pow, map_pow, X, map_map, Y, map_map]
    rw [Subsingleton.elim (f.comp (Int.castRingHom A)) (Int.castRingHom B)]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x hx => rw [map_smul, map_smul_base, map_smul_base, map_smul, hx]

lemma act_same (K : ℕ) (s : S) :
    Same (p.val : A) (F.act L s) (F.act K s) := by
  have pow {x y : S} (h : Same (p.val : A) x y) (n : ℕ) :
      Same (p.val : A) (x^n) (y^n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
  induction s using mon_induction with
  | mon n j =>
    rw [← basis_apply (n,j), act_basis, act_basis]
    exact (pow ((F.same_X L).trans (F.same_X K).symm) _).mul
      (pow ((F.same_Y L).trans (F.same_Y K).symm) _)
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
  | smul a b hb =>
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
    exact (Same.refl _).mul hb
end Lift

/-! ### Reduction to characteristic p -/

variable (p) [CharP A p.val]

/-- Relative Frobenius (coefficients fixed). -/
def phi : S →+* S :=
  eval (algebraMap A S) (x^p.val) (y^p.val) (curve_pow p).symm

lemma phi_algebraMap (a : A) :
    phi p (algebraMap A S a) = algebraMap A S a := eval_algebraMap ..

lemma phi_x : phi p (x:S) = x^p.val := eval_x ..
lemma phi_y : phi p (y:S) = y^p.val := eval_y ..

lemma phi_smul (a : A) (s : S) :
    phi p (a • s) = a • phi p s := by rw [Algebra.smul_def, map_mul, phi_algebraMap, Algebra.smul_def]

lemma phi_mon (n : ℕ) : phi p (mon n : S) = mon n ^ p.val := by
  by_cases h : n = 1
  · rw [h, mon_one, map_zero, zero_pow p.property.ne_zero]
  rw [mon_eq h, map_mul, map_pow, phi_x, map_pow, phi_y,
      pow_right_comm x p.val, pow_right_comm y p.val, mul_pow]

lemma Wt.phi {n : ℕ} (hs : Wt s n) : Wt (phi p s) (p.val*n) := by
  rw [Nat.mul_comm]
  refine wt_induction hs ?_ ?_ ?_ ?_
  · rw [map_zero]; exact wt_zero
  · intro i hi _
    rw [phi_mon]
    exact ((wt_mon _).mono hi).pow _
  · intro a b ha hb; rw [map_add]; exact ha.add hb
  · intro a b hb; rw [phi_smul]; exact hb.smul _

variable {p}

lemma Lift.act_red (F : Lift E p) (L : ℕ) (s : S) :
    F.act L s = phi p s := by
  have h {t u : S} (e : Same (p.val : A) t u) : t = u := by
    simpa [Same, CharP.cast_eq_zero A p.val, sub_eq_zero] using e
  change subst _ (F.X L) (F.Y L) s = subst _ _ _ s
  rw [h (F.same_X L), h (F.same_Y L)]

end OAI.NumberTheory.BSD.AG.Air

/-!
# Arithmetic control

In the matrices and multipliers below we require coefficients to lie in
some fixed number field along the scaling limit. Here are tools for this
condition. Coefficient ring is a valuation ring of Kalg.
-/

namespace OAI.NumberTheory.BSD.C07.Frob
open ShaFiniteness

/-- Inclusion of the valuation ring into ℂ. -/
def toC (A : ValuationSubring Kalg) : A →+* ℂ :=
  alg.val.toRingHom.comp A.toSubring.subtype

lemma toC_inj (A : ValuationSubring Kalg) : Function.Injective (toC A) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The elements lying in F. -/
def overRing (A : ValuationSubring Kalg) (F : Amb) : Subring A :=
  F.toSubring.comap (toC A)

variable {A : ValuationSubring Kalg} {F G : Amb}

lemma overRing_mono (h : F ≤ G) : overRing A F ≤ overRing A G :=
  fun _ hx => h hx

lemma overRing_inv {x y : A} (hx : x ∈ overRing A F) (hy : x*y=1) : y ∈ overRing A F := by
  change toC A y ∈ F
  rw [show toC A y = (toC A x)⁻¹ from (inv_eq_of_mul_eq_one_right (by rw [← map_mul,hy,map_one])).symm]
  exact F.inv_mem hx

lemma overRing_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι A} (h : ∀ i j, M i j ∈ overRing A F) :
    M.det ∈ overRing A F := by
  rw [Matrix.det_apply']
  exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (intCast_mem _ _)
    (Subring.prod_mem _ fun _ _ => h _ _)

lemma overRing_nonsing_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι A} (h : ∀ i j, M i j ∈ overRing A F)
    (hu : IsUnit M.det) (i j : ι) : M⁻¹ i j ∈ overRing A F := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine Subring.mul_mem _ (overRing_inv (overRing_det h) (Ring.mul_inverse_cancel _ hu)) ?_
  refine overRing_det fun k l => ?_
  rw [Matrix.updateRow_apply]
  split
  · by_cases he : l = i
    · rw [he, Pi.single_eq_same]; exact Subring.one_mem _
    · rw [Pi.single_eq_of_ne he]; exact Subring.zero_mem _
  · exact h _ _

open Filter

/-- Sufficiently large number fields. -/
def nfs : Filter Amb where
  sets := {s | ∃ F : Amb, NumberField F ∧ ∀ G : Amb, NumberField G → F ≤ G → G ∈ s}
  univ_sets := ⟨⊥, inferInstance, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨F,h,u⟩ i
    exact ⟨F,h,fun G k v => i (u G k v)⟩
  inter_sets := by
    rintro _ _ ⟨F,h,u⟩ ⟨G,k,v⟩
    exact ⟨F ⊔ G, inferInstance, fun H n l =>
      ⟨u H n (le_sup_left.trans l), v H n (le_sup_right.trans l)⟩⟩

instance : nfs.NeBot := by
  constructor; intro e
  have : ∅ ∈ nfs := e ▸ trivial
  revert this
  rintro ⟨F,h,u⟩
  exact u F h le_rfl

lemma nfs_nf : ∀ᶠ (F : Amb) in nfs, NumberField F :=
  ⟨⊥, inferInstance, fun _ h _ => h⟩

lemma nfs_ge (F : Amb) (_ : NumberField F) : ∀ᶠ G in nfs, F ≤ G :=
  ⟨F, ‹_›, fun _ _ h => h⟩

lemma nfs_mem (x : A) : ∀ᶠ F in nfs, x ∈ overRing A F := by
  obtain ⟨G,n,h⟩ := exists_numberField x.val.property
  exact ⟨G,n,fun _ _ i => i h⟩

end OAI.NumberTheory.BSD.C07.Frob

namespace OAI.NumberTheory.BSD.AG.Air
open C07.Frob
open RankCircuits.EC (Geo)

variable {E : Geo} {A : Type*} [CommRing A]
local notation "S" => Air E A false
variable {R : Subring A} {s t : Air E A false}

def Defined (R : Subring A) (s : S) : Prop :=
  s ∈ (map R.subtype).range

lemma defined_iff_range :
    Defined R s ↔ ∃ r, map R.subtype r = s := Iff.rfl

lemma Defined.add (hs : Defined R s) (ht : Defined R t) : Defined R (s+t) :=
  Subring.add_mem _ hs ht

lemma Defined.mul (hs : Defined R s) (ht : Defined R t) : Defined R (s*t) :=
  Subring.mul_mem _ hs ht

lemma Defined.sub (hs : Defined R s) (ht : Defined R t) : Defined R (s-t) :=
  Subring.sub_mem _ hs ht

lemma Defined.pow (hs : Defined R s) (i : ℕ) : Defined R (s^i) :=
  Subring.pow_mem _ hs i

lemma defined_zero : Defined R (0 : S) := Subring.zero_mem _
lemma defined_one : Defined R (1 : S) := Subring.one_mem _
lemma defined_x : Defined R (x : S) := ⟨_,map_x _⟩
lemma defined_y : Defined R (y : S) := ⟨_,map_y _⟩

lemma defined_mon (i : ℕ) : Defined R (mon i : S) := ⟨_,map_mon _ _⟩

lemma defined_const {a : A} (h : a ∈ R) :
    Defined R (algebraMap A S a) :=
  ⟨_, map_algebraMap R.subtype ⟨a,h⟩⟩

lemma Defined.smul {a : A} (hs : Defined R s) (h : a ∈ R) : Defined R (a • s) := by
  rw [Algebra.smul_def]
  exact (defined_const h).mul hs

lemma defined_sum {ι : Type*} (I : Finset ι) (s : ι → S)
    (h : ∀ i ∈ I, Defined R (s i)) : Defined R (∑ i ∈ I, s i) :=
  Subring.sum_mem _ h

lemma Defined.coeff (hs : Defined R s) (i : ℕ) : wtCoeff i s ∈ R := by
  obtain ⟨s,rfl⟩ := hs
  rw [wtCoeff_map]
  exact Subtype.property _

lemma defined_iff : Defined R s ↔ ∀ i, wtCoeff i s ∈ R := by
  refine ⟨Defined.coeff, fun h => ?_⟩
  obtain ⟨n,hn⟩ := wt_exists s
  rw [← hn.trunc,trunc_apply]
  exact defined_sum _ _ fun i _ => (defined_mon _).smul (h i)

lemma Defined.trunc (hs : Defined R s) (n : ℕ) : Defined R (trunc n s) := by
  obtain ⟨s,rfl⟩ := hs
  exact ⟨_,map_trunc _ _ _⟩

lemma Defined.act {p : Nat.Primes} (hs : Defined R s) (F : Lift E p) (L : ℕ) :
    Defined R (F.act L s) := by
  obtain ⟨s,rfl⟩ := hs
  exact ⟨_, F.map_act ..⟩

lemma defined_nfs {A' : ValuationSubring Kalg} (s : Air E A' false) :
    ∀ᶠ F in nfs, Defined (overRing A' F) s := by
  induction s using mon_induction with
  | mon => exact Filter.Eventually.of_forall fun _ => (defined_x.pow _).mul (defined_y.pow _)
  | add s t hs ht =>
    filter_upwards [hs,ht] with _ hs ht
    exact hs.add ht
  | smul a s hs =>
    filter_upwards [hs,nfs_mem a] with _ hs ha
    exact hs.smul ha

end OAI.NumberTheory.BSD.AG.Air

namespace OAI.NumberTheory.BSD.C07.Frob
open ShaFiniteness IsLocalRing

variable {A : ValuationSubring Kalg} {F : Amb} {ι κ τ : Type*}

def MatOver (F : Amb) (M : Matrix ι κ A) : Prop := ∀ i j, M i j ∈ overRing A F

variable {M N : Matrix ι κ A}

lemma MatOver.add (h : MatOver F M) (g : MatOver F N) : MatOver F (M+N) :=
  fun i j => Subring.add_mem _ (h i j) (g i j)

lemma matOver_zero : MatOver F (0 : Matrix ι κ A) :=
  fun _ _ => Subring.zero_mem _

lemma matOver_one [DecidableEq ι] : MatOver F (1 : Matrix ι ι A) := by
  intro i j
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq]; exact Subring.one_mem _
  · rw [Matrix.one_apply_ne h]; exact Subring.zero_mem _

lemma MatOver.mul [Fintype κ] {N : Matrix κ τ A} (h : MatOver F M) (g : MatOver F N) :
    MatOver F (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h i k) (g k j)

/-- Rank of the reduction. -/
def redRank [Fintype κ] (M : Matrix ι κ A) := (M.map (residue A)).rank

lemma rank_witness [Fintype ι] [Fintype κ] (M : Matrix ι κ A) :
    let n := redRank M
    ∃ (P : Matrix (Fin n) ι A) (Q : Matrix κ (Fin n) A),
      P * M * Q = 1 ∧ ∀ F, MatOver F M → MatOver F P ∧ MatOver F Q := by
  classical
  intro n
  obtain ⟨r, c, h⟩ := C04.Minor.exists_minor (M.map (residue A))
  change Fin n → ι at r
  change Fin n → κ at c
  let N := M.submatrix r c
  have hu : IsUnit N.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    exact h
  let P := (1 : Matrix ι ι A).submatrix r id
  let Q := (1 : Matrix κ κ A).submatrix id c
  have hn : P*M*Q = N := by
    have hP : P*M = M.submatrix r id := by
      ext i j
      simp [P, Matrix.mul_apply, Matrix.one_apply]
    rw [hP]
    ext i j
    simp [Q, Matrix.mul_apply, Matrix.one_apply,N]
  refine ⟨P, Q*N⁻¹, ?_, fun F hf => ?_⟩
  · rw [← Matrix.mul_assoc, hn, Matrix.mul_nonsing_inv _ hu]
  · refine ⟨?_, MatOver.mul ?_ ?_⟩
    · exact fun i j => matOver_one (r i) j
    · exact fun i j => matOver_one i (c j)
    · exact overRing_nonsing_inv (fun i j => hf (r i) (c j)) hu

end OAI.NumberTheory.BSD.C07.Frob

/-!
# Graded multipliers

Sections on the horizontal scale have two controls: arithmeticity,
and weight ≤ width*K. Frobenius lifting gives a wider class of
multipliers satisfying a *tame* weight condition. We establish a divisibility
property for the lifted powers of fixed sections, for later use on packet
kernels.
-/

namespace OAI.NumberTheory.BSD.AG.Air
open RankCircuits.EC (Geo)

variable {E : Geo} {A : Type*} [CommRing A] {d : A}
local notation "S" => Air E A false
variable {s t : Air E A false}

lemma tame_sum {C : ℕ} {n : ℤ} {ι : Type*}
    (I : Finset ι) (f : ι → S) (h : ∀ i ∈ I, Tame d C n (f i)) :
    Tame d C n (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Tame.add) .zero h

/--
Write s^n approximately as t^m*q (m≤n) when s≈t. Error order
n−m; preserves the weight budget in q even with tame losses.
-/
lemma factor_power {C : ℕ} {w : ℤ} {a : A}
    (hs : Tame d C w s) (ht : Tame d C w t)
    (h : Same a s t) {m n : ℕ} (hm : m ≤ n) :
    ∃ q : S, Same (a^(n-m)) (s^n) (t^m*q) ∧
      Tame d C (w*((n:ℤ)-m)) q ∧
      ∀ R, Defined R s → Defined R t → Defined R q := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact ⟨1, by simp [Same], by simpa using (tame_one (d := d) (C := C) (E := E)),
      fun _ _ _ => defined_one⟩
  | succ n ih =>
    rcases hm.eq_or_lt with he | hlt
    · subst m
      exact ⟨0, by simp [Same], .zero, fun _ _ _ => defined_zero⟩
    cases m with
    | zero =>
      exact ⟨s^(n+1), by rw [pow_zero, one_mul],
        by simpa using hs.pow (n+1), fun _ hs _ => hs.pow _⟩
    | succ m =>
      obtain ⟨q,hq,wq,dq⟩ := ih (show m ≤ n by omega)
      obtain ⟨r,hr,wr,dr⟩ := ih (show m+1 ≤ n by omega)
      refine ⟨q+(s-t)*r, ?_, ?_, fun R hs ht =>
        (dq R hs ht).add ((hs.sub ht).mul (dr R hs ht))⟩
      · rw [Same, Nat.succ_sub_succ_eq_sub,
          show s^(n+1)-t^(m+1)*(q+(s-t)*r) =
            (s^n-t^m*q)*t + (s^n-t^(m+1)*r)*(s-t) by ring]
        refine dvd_add (dvd_mul_of_dvd_left hq _) ?_
        rw [show n-m=n-(m+1)+1 by omega, pow_succ, map_mul]
        exact mul_dvd_mul hr h
      · simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] at wr ⊢
        refine wq.add ?_
        rw [sub_eq_add_neg (a := s), show w*((n:ℤ)-m)=w+w*((n:ℤ)-(m+1)) by ring]
        exact (hs.add ht.neg).mul wr

section
open RankCircuits.EC (weights)
open IsLocalRing

lemma same_of_red {B : ValuationSubring Kalg} (b : B) (hb : ¬ IsUnit b)
    {s t : Air E B false} (e : map (residue B) s = map (residue B) t) :
    ∃ a : B, ¬ IsUnit a ∧ a ∣ b ∧ Same a s t := by
  have coeff (i : ℕ) : ¬ IsUnit (wtCoeff i (s-t)) := by
    rw [← residue_ne_zero_iff_isUnit, ← wtCoeff_map, map_sub, e, sub_self, map_zero]
    exact not_not_intro rfl
  have all (n : ℕ) : ∃ a, ¬ IsUnit a ∧ a ∣ b ∧ ∀ i < n, a ∣ wtCoeff i (s-t) := by
    induction n with
    | zero => exact ⟨b,hb,dvd_refl _,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,h,h'⟩ := ih
      rcases ValuationRing.dvd_total a (wtCoeff n (s-t)) with h₀|h₀
      · exact ⟨a,ha,h,fun i hi => if he : i=n then he.symm ▸ h₀ else h' i (by omega)⟩
      · refine ⟨_, coeff n, h₀.trans h, fun i hi => ?_⟩
        by_cases he : i=n
        · rw [he]
        · exact h₀.trans (h' i (by omega))
  obtain ⟨n,hn⟩ := wt_exists (s-t)
  obtain ⟨a,ha,h,h'⟩ := all (n+1)
  refine ⟨a,ha,h,same_iff_coeff.mpr fun i => ?_⟩
  rw [← map_sub]
  by_cases hi : i < n+1
  · exact h' i hi
  · rw [hn.coeff _ (by omega)]
    exact dvd_zero _
end

end OAI.NumberTheory.BSD.AG.Air

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Air Lit Filter IsLocalRing
open RankCircuits.EC (Geo)

abbrev SeqA (E : Geo) (A : ValuationSubring Kalg) :=
  ℕ+ → Air E A false

variable {E : Geo} {A : ValuationSubring Kalg} {p : Nat.Primes}
  {s t : SeqA E A} {w v : ℚ}

/-- Exact-weight multipliers. -/
structure Fit (s : SeqA E A) (w : ℚ) : Prop where
  nonneg : 0 ≤ w
  arith : ∀ᶠ F in nfs, ∀ᶠ D in dlarge, Defined (overRing A F) (s D)
  wt : ∀ᶠ D in dlarge, Wt (s D) (powerNat w D)

/-- Multipliers with tame growth control. -/
structure Soft (l : Lift E p) (s : SeqA E A) (w : ℚ) : Prop where
  nonneg : 0 ≤ w
  arith : ∀ᶠ F in nfs, ∀ᶠ D in dlarge, Defined (overRing A F) (s D)
  tame : ∀ᶠ D in dlarge, Tame (p.val:A) l.slope (powerNat w D) (s D)

lemma Fit.soft (h : Fit s w) (l : Lift E p) : Soft l s w :=
  ⟨h.nonneg, h.arith, h.wt.mono fun _ hx => hx.tame⟩

variable {l : Lift E p}

lemma Soft.add (h : Soft l s w) (g : Soft l t w) : Soft l (s+t) w :=
  ⟨h.nonneg, h.arith.mp (g.arith.mono fun _ g h => h.mp (g.mono fun _ g h => h.add g)),
   h.tame.mp (g.tame.mono fun _ g h => h.add g)⟩

lemma Soft.mul (h : Soft l s w) (g : Soft l t v) : Soft l (s*t) (w+v) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,
    h.arith.mp (g.arith.mono fun _ g h => h.mp (g.mono fun _ g h => h.mul g)), ?_⟩
  filter_upwards [h.tame,g.tame,eventually_powerNat_add h.nonneg g.nonneg] with D h g e
  rw [e, Nat.cast_add]
  exact h.mul g

lemma fit_zero (hw : 0 ≤ w) : Fit (0 : SeqA E A) w :=
  ⟨hw, .of_forall fun _ => .of_forall fun _ => defined_zero, .of_forall fun _ => wt_zero⟩

lemma fit_one (hw : 0 ≤ w) : Fit (1 : SeqA E A) w :=
  ⟨hw, .of_forall fun _ => .of_forall fun _ => defined_one,
    .of_forall fun _ => wt_one.mono (Nat.zero_le _)⟩

/-- Scale-wise Frobenius lift. -/
def raise (l : Lift E p) (s : SeqA E A) : SeqA E A :=
  fun D => l.act (K D) (s D)

lemma Fit.raise (h : Fit s w) (l : Lift E p) : Soft l (raise l s) (p.val*w) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.nonneg,
    h.arith.mono (fun _ h => h.mono fun _ h => h.act ..), ?_⟩
  filter_upwards [h.wt, eventually_powerNat_natCast_mul h.nonneg p.val] with D h e
  rw [e, Nat.cast_mul]
  exact l.act_tame _ h

lemma fit_power {s : Air E A false} {d : ℕ} (h : Wt s d)
    {r : ℚ} (hr : 0 ≤ r) : Fit (power s r) (d*r) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hr,
    (defined_nfs s).mono (fun _ h => .of_forall fun _ => h.pow _), ?_⟩
  filter_upwards [eventually_powerNat_natCast_mul hr d] with D e
  rw [e]
  exact h.pow _

/-- Error to linear precision. -/
def Close (s t : SeqA E A) : Prop :=
  ∃ (a : A), ¬ IsUnit a ∧ ∃ ε : ℚ, 0 < ε ∧
    ∀ᶠ D in dlarge, Same (a^powerNat ε D) (s D) (t D)

/--
Divisibility for matching packet multipliers. The fixed sections s,t
correspond if their reductions satisfy φ(s) = c∙t^p. Raising the first
packet power then leaves a factor of the second packet power at any
smaller-than-p-scaled depth modulo linear precision.
-/
lemma power_relation (l : Lift E p) [CharP (ResidueField A) p.val]
    {s t : Air E A false} {d : ℕ} (hs : Wt s d) (ht : Wt t d)
    {c : ResidueField A}
    (he : phi p (map (residue A) s) = c • (map (residue A) t)^p.val)
    {r r' : ℚ} (hr' : 0 ≤ r') (hr : r' < r) :
    ∃ q, Soft l q (p.val*d*(r-r')) ∧
      Close (raise l (power s r)) (power t ↑((p.val:ℚ)*r') * q) := by
  obtain ⟨C,rfl⟩ := residue_surjective c
  let u := C • t^p.val
  have ep : map (residue A) (l.act 0 s) = map (residue A) u := by
    rw [l.map_act, l.act_red, he]
    unfold u
    rw [map_smul_base, map_pow]
  have hp : ¬ IsUnit (p.val:A) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, CharP.cast_eq_zero _ p.val]
    exact not_not_intro rfl
  obtain ⟨a,ha,hpa,e⟩ := same_of_red _ hp ep
  have hu (L : ℕ) : Same a (l.act L s) u :=
    ((l.act_same L 0 s).weaken hpa).trans e
  have tu : Tame (p.val:A) l.slope (p.val*d) u := by
    rw [mul_comm, ← Nat.cast_mul]
    exact ((ht.pow _).smul C).tame
  choose q eq tq dq using fun D => factor_power (l.act_tame (K D) hs) tu (hu (K D))
    (powerNat_mono (show (r':ℝ) ≤ r by exact_mod_cast hr.le) D)
  let m := powerNat (r':ℝ)
  have hd := sub_nonneg.mpr hr.le
  refine ⟨fun D => C^(m D) • q D, ⟨mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd, ?_, ?_⟩,
    a,ha,min (r-r') 1, lt_min (sub_pos.mpr hr) one_pos, ?_⟩
  · filter_upwards [defined_nfs s, defined_nfs u, nfs_mem C] with F hs hu hc
    exact .of_forall fun D => (dq D _ (hs.act ..) hu).smul (Subring.pow_mem _ hc _)
  · filter_upwards [eventually_powerNat_natCast_mul hd (p.val*d),
      eventually_powerNat_add hd hr'] with D en em
    rw [Nat.cast_mul] at en
    rw [sub_add_cancel] at em
    specialize tq D
    rw [em, Nat.cast_add, add_sub_cancel_right] at tq
    rw [en, Nat.cast_mul, Nat.cast_mul]
    exact tq.smul _
  · filter_upwards [eventually_powerNat_natCast_mul hr' p.val,
      eventually_powerNat_add hd hr'] with D en em
    rw [sub_add_cancel] at em
    have bi : powerNat ↑(min (r-r') 1) D ≤ K D := by
      rw [← powerNat_one]
      exact powerNat_mono (by exact_mod_cast min_le_right _ _) D
    have bj : powerNat ↑(min (r-r') 1) D ≤ powerNat r D - powerNat r' D := by
      rw [em, Nat.add_sub_cancel]
      exact powerNat_mono (by exact_mod_cast min_le_left _ _) D
    rw [raise,power,Pi.mul_apply,power,en,pow_mul,
      mul_smul_comm, ← smul_mul_assoc, show m D = powerNat r' D from rfl,
      ← smul_pow]
    exact ((l.act_pow ..).weaken
      ((pow_dvd_pow a bi).trans (pow_dvd_pow_of_dvd hpa _))).trans ((eq D).weakenPow bj)

end OAI.NumberTheory.BSD.C07.Frob
