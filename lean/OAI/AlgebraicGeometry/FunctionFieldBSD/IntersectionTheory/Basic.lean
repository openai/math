module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Difference
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Additivity of degree on curves and intersection on surfaces

We only need properness and dimension ≤ 1 (resp. ≤ 2).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L L' K K' : X.Line} (f : X ⟶ Sp k)

lemma Isomorphic.euler_eq (h : L.Isomorphic L') : L.euler f = L'.euler f :=
  (isomorphic_iff_equiv.mp h).some.euler_eq f

lemma Isomorphic.degree_eq (h : L.Isomorphic L') : L.degree f = L'.degree f := by
  rw [degree, degree, h.euler_eq f]

lemma Isomorphic.inter_eq (h : L.Isomorphic L') (h' : K.Isomorphic K') :
    L.inter f K = L'.inter f K' := by
  rw [inter, inter, h.degree_eq f, h'.degree_eq f, (h.mul h').degree_eq f]

lemma inter_comm (L K : X.Line) : L.inter f K = K.inter f L := by
  rw [inter, inter, mul_comm]
  abel

@[simp] lemma degree_one : (1 : X.Line).degree f = 0 := sub_self _

@[simp] lemma inter_one (L : X.Line) : L.inter f 1 = 0 := by simp [inter]

@[simp] lemma one_inter (L : X.Line) : (1 : X.Line).inter f L = 0 := by simp [inter]

open ModSh

lemma twist_self (L : X.Line) : X.𝒪.self.twist L = L.toMod := by
  rw [← toMod_one, ← toMod_mul, mul_one]

lemma degree_eq_diff (L : X.Line) :
    L.degree f = diff (fun M : X.Mod => M.euler f) L X.𝒪.self := by
  rw [degree, diff, twist_self, LineBundle.euler, LineBundle.euler, toMod_one]

lemma inter_eq_diff (L K : X.Line) :
    L.inter f K = diff (diff (fun M : X.Mod => M.euler f) L) K X.𝒪.self := by
  rw [inter, degree_eq_diff, degree_eq_diff, degree_eq_diff, diff_mul]
  abel

variable [IsProper f]

section
variable (hd : Order.krullDim X ≤ 1)
include hd

theorem degree_mul (L K : X.Line) :
    (L * K).degree f = L.degree f + K.degree f := by
  have := f.noetherian_dom
  rw [degree_eq_diff, degree_eq_diff, degree_eq_diff]
  exact diff_mul_of_dimLT (dimInvariant_euler f) L K X.𝒪.vb_self.fp
    (dimLT_of_krullDim (n := 1) (by simpa) _)

def degreeHom (hd : Order.krullDim X ≤ 1) : Additive X.Line →+ ℤ where
  toFun L := L.toMul.degree f
  map_add' _ _ := degree_mul f hd ..
  map_zero' := degree_one f

lemma degree_inv (L : X.Line) : L⁻¹.degree f = -L.degree f :=
  map_neg (degreeHom f hd) (Additive.ofMul L)

lemma degree_div (L K : X.Line) : (L / K).degree f = L.degree f - K.degree f :=
  map_sub (degreeHom f hd) (Additive.ofMul L) (Additive.ofMul K)

lemma degree_pow (L : X.Line) (n : ℕ) : (L ^ n).degree f = n * L.degree f := by
  simpa only [nsmul_eq_mul] using! map_nsmul (degreeHom f hd) n (Additive.ofMul L)

lemma degree_zpow (L : X.Line) (n : ℤ) : (L ^ n).degree f = n * L.degree f := by
  simpa only [smul_eq_mul] using! map_zsmul (degreeHom f hd) n (Additive.ofMul L)

end

variable (hd : Order.krullDim X ≤ 2)
include hd

theorem inter_mul (L K J : X.Line) :
    L.inter f (K * J) = L.inter f K + L.inter f J := by
  have := f.noetherian_dom
  rw [inter_eq_diff, inter_eq_diff, inter_eq_diff]
  exact diff_mul_of_dimLT ((dimInvariant_euler f).diff L) K J X.𝒪.vb_self.fp
    (dimLT_of_krullDim (n := 2) (by simpa) _)

theorem mul_inter (L K J : X.Line) :
    (L * K).inter f J = L.inter f J + K.inter f J := by
  rw [inter_comm, inter_mul f hd, inter_comm, inter_comm f J]

def interHom (hd : Order.krullDim X ≤ 2) : Additive X.Line →+ Additive X.Line →+ ℤ where
  toFun L :=
    { toFun := fun K => L.toMul.inter f K.toMul
      map_add' := fun _ _ => inter_mul f hd ..
      map_zero' := inter_one .. }
  map_zero' := AddMonoidHom.ext fun _ => one_inter ..
  map_add' _ _ := AddMonoidHom.ext fun _ => mul_inter f hd ..

lemma inter_inv (L K : X.Line) : L.inter f K⁻¹ = -L.inter f K :=
  map_neg (interHom f hd (Additive.ofMul L)) (Additive.ofMul K)

lemma inter_div (L K J : X.Line) : L.inter f (K / J) = L.inter f K - L.inter f J :=
  map_sub (interHom f hd (Additive.ofMul L)) (Additive.ofMul K) (Additive.ofMul J)

lemma inter_pow (L K : X.Line) (n : ℕ) : L.inter f (K ^ n) = n * L.inter f K := by
  simpa only [nsmul_eq_mul] using!
    map_nsmul (interHom f hd (Additive.ofMul L)) n (Additive.ofMul K)

lemma inter_zpow (L K : X.Line) (n : ℤ) : L.inter f (K ^ n) = n * L.inter f K := by
  simpa only [smul_eq_mul] using!
    map_zsmul (interHom f hd (Additive.ofMul L)) n (Additive.ofMul K)

lemma inv_inter (L K : X.Line) : L⁻¹.inter f K = -L.inter f K := by
  rw [inter_comm, inter_inv f hd, inter_comm]

lemma div_inter (L K J : X.Line) : (L / K).inter f J = L.inter f J - K.inter f J := by
  rw [inter_comm, inter_div f hd, inter_comm, inter_comm f J]

lemma pow_inter (L K : X.Line) (n : ℕ) : (L ^ n).inter f K = n * L.inter f K := by
  rw [inter_comm, inter_pow f hd, inter_comm]

lemma zpow_inter (L K : X.Line) (n : ℤ) : (L ^ n).inter f K = n * L.inter f K := by
  rw [inter_comm, inter_zpow f hd, inter_comm]

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.Pic

variable (f : X ⟶ Sp k)

lemma euler_pic (L : X.Line) : (X.pic L).euler f = L.euler f :=
  LineBundle.Isomorphic.euler_eq f (X.pic_eq.mp (X.pic_rep _))

lemma degree_pic (L : X.Line) : (X.pic L).degree f = L.degree f :=
  LineBundle.Isomorphic.degree_eq f (X.pic_eq.mp (X.pic_rep _))

lemma inter_pic (L K : X.Line) : (X.pic L).inter f (X.pic K) = L.inter f K :=
  LineBundle.Isomorphic.inter_eq f (X.pic_eq.mp (X.pic_rep _))
    (X.pic_eq.mp (X.pic_rep _))

lemma inter_comm (L K : X.Pic) : L.inter f K = K.inter f L :=
  LineBundle.inter_comm ..

variable [IsProper f]

def degreeHom (hd : Order.krullDim X ≤ 1) : X.Pic →+ ℤ :=
  lift (fun L => L.degree f) (LineBundle.degree_mul f hd) (fun _ _ h => h.degree_eq f)

lemma degree_add (hd : Order.krullDim X ≤ 1) (L K : X.Pic) :
    (L + K).degree f = L.degree f + K.degree f :=
  map_add (degreeHom f hd) L K

lemma degreeHom_apply (hd : Order.krullDim X ≤ 1) (L : X.Pic) :
    degreeHom f hd L = L.degree f := rfl

def interHom (hd : Order.krullDim X ≤ 2) : X.Pic →+ X.Pic →+ ℤ :=
  lift (fun L => lift (L.inter f) (LineBundle.inter_mul f hd L)
      (fun _ _ h => LineBundle.Isomorphic.inter_eq f (.refl _) h))
    (fun L K => AddMonoidHom.ext fun J =>
      LineBundle.mul_inter f hd L K J.rep)
    (fun _ _ h => AddMonoidHom.ext fun J =>
      h.inter_eq f (.refl J.rep))

lemma interHom_apply (hd : Order.krullDim X ≤ 2) (L K : X.Pic) :
    interHom f hd L K = L.inter f K := rfl

lemma inter_add (hd : Order.krullDim X ≤ 2) (L K J : X.Pic) :
    L.inter f (K + J) = L.inter f K + L.inter f J :=
  map_add (interHom f hd L) K J

lemma add_inter (hd : Order.krullDim X ≤ 2) (L K J : X.Pic) :
    (L + K).inter f J = L.inter f J + K.inter f J := by
  rw [inter_comm, inter_add f hd, inter_comm, inter_comm f J]

end AlgebraicGeometry.Scheme.Pic
