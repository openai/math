module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Products

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Algebraic ambient tensor and regularity

We do not complete the ambient tensor. Regularity results used:
* p itself is regular (flatness over W);
* X is regular modulo p;
* any sample product is regular modulo (p,X), since factors there
  are y-axis nonzerodivisors plus nilpotents.

Here X denotes the x-image of z.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge

section Tensor
open TensorProduct Algebra.TensorProduct

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]


private abbrev fst : A →ₐ[K] A ⊗[K] B := includeLeft
private abbrev snd : B →ₐ[K] A ⊗[K] B := includeRight

private lemma fst_reg [Module.Flat K B] {x : A} (hx : IsRegular x) :
    IsRegular (fst x : A ⊗[K] B) := by
  have e (z : A ⊗[K] B) : (LinearMap.mulLeft K x).rTensor B z = fst x * z := by
    induction z with
    | add _ _ h k => rw [map_add,h,k,mul_add]
    | tmul => simp [fst]
  refine isLeftRegular_iff_isRegular.mp fun y z h =>
    Module.Flat.rTensor_preserves_injective_linearMap (LinearMap.mulLeft K x) hx.left ?_
  rw [e,e]
  exact h

private lemma snd_reg [Module.Flat K A] {x : B} (hx : IsRegular x) :
    IsRegular (snd x : A ⊗[K] B) := by
  have e (z : A ⊗[K] B) : (LinearMap.mulLeft K x).lTensor A z = snd x * z := by
    induction z with
    | add _ _ h k => rw [map_add,h,k,mul_add]
    | tmul => simp [snd]
  refine isLeftRegular_iff_isRegular.mp fun y z h =>
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft K x) hx.left ?_
  rw [e,e]
  exact h

private lemma tensor_lift {R : Type*} [CommRing R] (f : A →+* R) (g : B →+* R)
    (h : ∀ x : K, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    ∃ φ : A ⊗[K] B →+* R, (∀ a, φ (fst a) = f a) ∧ (∀ b, φ (snd b) = g b) := by
  let := (g.comp (algebraMap K B)).toAlgebra
  let f' : A →ₐ[K] R := { f with commutes' := h }
  let g' : B →ₐ[K] R := { g with commutes' := fun _ => rfl }
  refine ⟨(Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all ..)).toRingHom, ?_, ?_⟩
  · intro a
    simp [fst,f']
  · intro b
    simp [snd,g']

end Tensor

variable {p : Nat.Primes}
open scoped TensorProduct

public def Bi (p : Nat.Primes) := AInf p ⊗[Wk0 p] AInf p

@[no_expose] public instance : CommRing (Bi p) := inferInstanceAs (CommRing (AInf p ⊗[Wk0 p] AInf p))

public def amb (p) : Axes p (Bi p) where
  x := fst.toRingHom
  y := snd.toRingHom
  agree a := (fst.commutes a).trans (snd.commutes _).symm

variable {R : Type*} [CommRing R]

private lemma ex_eval (D : Axes p R) :
    ∃ φ : Bi p →+* R, (∀ a, φ ((amb p).x a) = D.x a) ∧ (∀ b, φ ((amb p).y b) = D.y b) :=
  tensor_lift D.x D.y D.agree

public section

lemma Bi.induction (motive : Bi p → Prop) (h0 : motive 0)
    (hp : ∀ a b, motive ((amb p).x a * (amb p).y b))
    (ha : ∀ a b, motive a → motive b → motive (a+b))
    (z : Bi p) : motive z := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  refine Finset.sum_induction _ motive ha h0 ?_
  rintro ⟨a, b⟩ _
  have e : (amb p).x a * (amb p).y b = a ⊗ₜ[Wk0 p] b := by
    change (fst a : AInf p ⊗[Wk0 p] AInf p) * snd b = a ⊗ₜ[Wk0 p] b
    simp [fst,snd]
  exact e ▸ hp _ _

lemma Bi.ext {S : Type*} [Semiring S] (f g : Bi p →+* S)
    (hx : ∀ a, f ((amb p).x a) = g ((amb p).x a))
    (hy : ∀ b, f ((amb p).y b) = g ((amb p).y b)) : f = g := by
  ext
  exact Bi.induction (fun z => f z = g z) (by simp)
    (by intros; rw [map_mul,map_mul,hx,hy])
    (fun _ _ i j => by rw [map_add,map_add,i,j]) _

namespace Axes
variable (D : Axes p R)

def eval := (ex_eval D).choose

@[simp] lemma eval_x (a) : D.eval ((amb p).x a) = D.x a :=
  (ex_eval D).choose_spec.1 _

@[simp] lemma eval_y (a) : D.eval ((amb p).y a) = D.y a :=
  (ex_eval D).choose_spec.2 _

lemma map_eval : (amb p).map D.eval = D := by ext <;> simp [map]

lemma eval_product (A : Chart p) (sh s) :
    D.eval (A.product (amb p) sh s) = A.product D sh s := by
  rw [A.map_product, map_eval]

@[expose] def X := D.x (AInf.z p)

@[simp] lemma map_X {S : Type*} [CommRing S] (f : R →+* S) : (D.map f).X = f D.X := rfl
@[simp] lemma eval_X : D.eval (amb p).X = D.X := D.eval_x _

end Axes

lemma Bi.regular_p : IsRegular (p:Bi p) := by
  rw [← map_natCast (amb p).x]
  exact fst_reg (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero))

end

section ModP
variable {A : Type*} [CommRing A] [Algebra (k0 p) A] (f : TiltInt p →ₐ[k0 p] A)

private def axes : Axes p (A ⊗[k0 p] TiltInt p) where
  x := fst.toRingHom.comp (f.toRingHom.comp AInf.red)
  y := snd.toRingHom.comp AInf.red
  agree a := by simp [AInf.red_wk0]

private lemma tensor_x (a) : (axes f).x a = fst (f (AInf.red a)) := rfl
private lemma tensor_y (a) : (axes f).y a = snd (AInf.red a) := rfl

private lemma tensor_X : (axes f).X = fst (f (pFlat p)) := by
  rw [Axes.X,tensor_x,AInf.red_z]

private lemma tensor_p : (p : A ⊗[k0 p] TiltInt p) = 0 := by
  rw [← map_natCast (snd (A := A) (B := TiltInt p)), CharP.cast_eq_zero, map_zero]

private lemma tensor_reflect (q : Bi p →+* R) (hp : (p:R) = 0) (g : A →+* R)
    (hg : ∀ x, g (f x) = modp ((amb p).map q).x hp x) {z}
    (hz : (axes f).eval z = 0) : q z = 0 := by
  let D := (amb p).map q
  obtain ⟨φ,fx,fy⟩ := tensor_lift g (modp D.y hp) (K := k0 p) (fun a => by
    rw [← f.commutes,hg,← D.agree_modp hp])
  have e : φ.comp (axes f).eval = q := by
    apply Bi.ext
    · intro a
      rw [RingHom.comp_apply, Axes.eval_x,tensor_x,fx,hg,modp_red]; rfl
    · intro a
      rw [RingHom.comp_apply, Axes.eval_y,tensor_y,fy,modp_red]; rfl
  rw [← e,RingHom.comp_apply,hz,map_zero]

private lemma regular_sub {x y : R} (hx : IsRegular x) (hy : IsNilpotent y) :
    IsRegular (x-y) := by
  obtain ⟨n,hn⟩ := hy
  obtain ⟨z,hz⟩ := sub_dvd_pow_sub_pow x y n
  exact IsRegular.of_mul_left (b := z) (by rw [← hz,hn,sub_zero]; exact hx.pow n)

private lemma regular_product (hn : IsNilpotent (f (pFlat p)))
    (C : Chart p) (sh : Bool) (s : Sample p) :
    IsRegular (C.product (axes f) sh s) := by
  have hX : IsNilpotent (axes f).X := by
    rw [tensor_X]
    exact hn.map _
  have hk := (modp_kills (axes f).x tensor_p).mpr hX
  rw [Chart.product]
  induction s.labels using Multiset.induction_on with
  | empty => rw [mp_zero]; exact isRegular_one
  | cons x _ ih =>
    rw [mp_cons,C.factor_eq _ _ tensor_p]
    refine (regular_sub ?_ (hk.nil ?_)).mul ih
    · rw [modp_apply,tensor_y,AInf.red_teich]
      exact snd_reg (.of_ne_zero (ne_zero_of_v (C.v_root _)))
    rw [C.v_hat_root,WithTop.coe_pos]
    exact mul_pos (C.beta_pos _) (scale_pos _)

end ModP

private lemma regular_zero {a b : R} (h : IsRegular a) (e : a*b = 0) : b = 0 :=
  h.left (show a*b = a*0 by rwa [mul_zero])

public lemma Bi.cancel_left {u : AInf p} (hne : AInf.red u ≠ 0)
    (z : Bi p) (hz : (p:Bi p) ∣ (amb p).x u * z) :
    (p:Bi p) ∣ z := by
  let I := Ideal.span {(p:Bi p)}
  let q := Ideal.Quotient.mk I
  have hp : (p:Bi p ⧸ I) = 0 := by
    rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  let f := AlgHom.id (k0 p) (TiltInt p)
  apply tensor_reflect f q hp _ (fun _ => rfl)
  have h := map_dvd (axes f).eval hz
  rw [map_natCast,tensor_p,zero_dvd_iff,map_mul,Axes.eval_x,tensor_x,AlgHom.id_apply] at h
  exact regular_zero (fst_reg (.of_ne_zero hne)) h

public lemma Bi.cancel_X (z : Bi p) (hz : (p:Bi p) ∣ (amb p).X*z) :
    (p:Bi p) ∣ z := by
  exact Bi.cancel_left (u := AInf.z p)
    (by rw [AInf.red_z]; exact ne_zero_of_v (r := 1) v_pFlat) z hz

private lemma cancel_second {u : AInf p} {w z : Bi p}
    (hz : w * z ∈ Ideal.span {(p:Bi p),(amb p).x u})
    (reg : ∀ {A : Type} [CommRing A] [Algebra (k0 p) A] (f : TiltInt p →ₐ[k0 p] A),
      f (AInf.red u) = 0 → IsRegular ((axes f).eval w)) :
    z ∈ Ideal.span {(p:Bi p),(amb p).x u} := by
  let I := Ideal.span {(p:Bi p),(amb p).x u}
  let q := Ideal.Quotient.mk I
  have hp : (p:Bi p ⧸ I) = 0 := by
    rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  let D := (amb p).map q
  let J := Ideal.span {AInf.red u}
  let f := Ideal.Quotient.mkₐ (k0 p) J
  have hJ : J ≤ RingHom.ker (modp D.x hp) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,modp_red]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply tensor_reflect f q hp (Ideal.Quotient.lift J _ hJ) (fun _ => Ideal.Quotient.lift_mk ..)
  have hn : f (AInf.red u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  apply regular_zero (reg f hn)
  obtain ⟨x,y,e⟩ := Ideal.mem_span_pair.mp hz
  rw [← map_mul,← e,map_add,map_mul,map_mul,map_natCast,tensor_p,
    Axes.eval_x,tensor_x,hn,map_zero,mul_zero,mul_zero,add_zero]

public lemma Bi.cancel_right {u v : AInf p} (hne : AInf.red v ≠ 0)
    (z : Bi p)
    (hz : (amb p).y v * z ∈ Ideal.span {(p:Bi p),(amb p).x u}) :
    z ∈ Ideal.span {(p:Bi p),(amb p).x u} := by
  apply cancel_second hz
  intros
  rw [Axes.eval_y,tensor_y]
  exact snd_reg (.of_ne_zero hne)

public lemma Bi.cancel_product (C : Chart p) (sh : Bool) (s : Sample p)
    (b : ℕ) (z : Bi p)
    (hz : C.product (amb p) sh s * z ∈ Ideal.span {(p:Bi p),(amb p).X^b}) :
    z ∈ Ideal.span {(p:Bi p),(amb p).X^b} := by
  rw [Axes.X,← map_pow] at hz ⊢
  apply cancel_second hz
  intro _ _ _ f hf
  rw [Axes.eval_product]
  rw [map_pow,AInf.red_z,map_pow] at hf
  exact regular_product f ⟨_,hf⟩ ..

@[expose] public section
variable {T : Type*} [CommRing T] {I : Ideal T} {x y : T}

def Safe (I : Ideal T) (x : T) : Prop := ∀ z, x*z ∈ I → z ∈ I

abbrev plus (I : Ideal T) (x : T) := I ⊔ Ideal.span {x}

lemma mem_plus {z} : z ∈ plus I x ↔ ∃ c, z - x*c ∈ I := by
  rw [plus,Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨c,by rwa [add_sub_cancel_right]⟩
  · rintro ⟨c,hc⟩
    exact ⟨_,hc,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ c),sub_add_cancel ..⟩

lemma Safe.pow (hx : Safe I x) (n : ℕ) : Safe I (x^n) := by
  induction n with
  | zero => intro z; simp
  | succ n ih =>
    intro z h
    rw [pow_succ',mul_assoc] at h
    exact ih z (hx _ h)

lemma Safe.cross (hx : Safe I x) (hy : Safe (plus I x) y) : Safe (plus I y) x := by
  intro z h
  obtain ⟨c,hc⟩ := mem_plus.mp h
  obtain ⟨d,hd⟩ := mem_plus.mp (hy c (mem_plus.mpr ⟨z, by simpa using I.neg_mem hc⟩))
  refine mem_plus.mpr ⟨d,hx _ ?_⟩
  rw [show x * (z-y*d) = x*z-y*c + y*(c-x*d) by ring]
  exact I.add_mem hc (I.mul_mem_left _ hd)

lemma Safe.cancel (hx : Safe I x) {a : ℕ} {z} (h : x*z ∈ plus I (x^(a+1))) :
    z ∈ plus I (x^a) := by
  obtain ⟨c,hc⟩ := mem_plus.mp h
  exact mem_plus.mpr ⟨c,hx _ (by rwa [mul_sub,← mul_assoc,← pow_succ'])⟩

lemma Safe.lift (hx : Safe I x) (hy : Safe (plus I x) y) (a : ℕ) :
    Safe (plus I (x^a)) y := by
  induction a with
  | zero => intro z _; exact mem_plus.mpr ⟨z,by simp⟩
  | succ a ih =>
    intro z h
    obtain ⟨c,hc⟩ := mem_plus.mp h
    obtain ⟨u,hu⟩ := mem_plus.mp (hy z (mem_plus.mpr ⟨x^a*c,
      by rwa [← mul_assoc,← pow_succ']⟩))
    have hh : x * (y*u) - x^(a+1)*c ∈ I := by
      rw [mul_left_comm, ← sub_sub_sub_cancel_left _ _ (y*z), ← mul_sub]
      exact I.sub_mem hc (I.mul_mem_left _ hu)
    obtain ⟨d,hd⟩ := mem_plus.mp (ih u (hx.cancel (mem_plus.mpr ⟨c,hh⟩)))
    refine mem_plus.mpr ⟨d, ?_⟩
    rw [pow_succ',mul_assoc, ← sub_add_sub_cancel z (x*u), ← mul_sub]
    exact I.add_mem hu (I.mul_mem_left _ hd)

end

public lemma safe_p : Safe (⊥ : Ideal (Bi p)) (p:Bi p) := by
  intro z hz
  exact Ideal.mem_bot.mpr (Bi.regular_p.left ((Ideal.mem_bot.mp hz).trans (mul_zero _).symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
