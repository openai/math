module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Kun
import OAI.NumberTheory.Transcendence.Geo.QC.Affine


@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {k : Type} [Field k] {X : Scheme.{0}} {f : X ⟶ Sp k}

/-- Product, axes and unit laws; hypotheses on coherent cohomology
(all satisfied by an abelian variety). -/
structure Table (f : X ⟶ Sp k) where
  Z : Scheme.{0}
  p : Z ⟶ X
  q : Z ⟶ X
  m : Z ⟶ X
  L : X ⟶ Z
  R : X ⟶ Z
  z : Sp k ⟶ X
  w : p ≫ f = q ≫ f
  Lp : L ≫ p = 𝟙 X
  Lq : L ≫ q = f ≫ z
  Rp : R ≫ p = f ≫ z
  Rq : R ≫ q = 𝟙 X
  Lm : L ≫ m = 𝟙 X
  Rm : R ≫ m = 𝟙 X
  connected : Function.Bijective f.spSections
  kun : Scheme.OKunneth f f (q ≫ f) p q

namespace Table

variable (T : Table f) {i j n : ℤ}

def cross (h : i+j=n) (x : X.OH i) (y : X.OH j) : T.Z.OH n :=
  T.Z.𝒪.self.cup h (T.p.pullO i x) (T.q.pullO j y)

include T in
lemma scalar (x : X.OH 0) :
    letI := f.osc
    ∃ r : k, x = r • X.ohOne := by
  let := f.osc
  obtain ⟨x,rfl⟩ := X.𝒪.self.hZero.surjective x
  obtain ⟨r,rfl⟩ := T.connected.2 x
  refine ⟨r,?_⟩
  unfold Scheme.ohOne
  rw [← X.𝒪.self.hZero_smul f.spSections]
  congr 1
  exact (mul_one (f.spSections r)).symm

include T in
lemma ohOne_ne_zero : X.ohOne ≠ 0 := by
  intro h
  have e : (1 : X.𝒪.Sections) = 0 :=
    X.𝒪.self.hZero.injective (h.trans (map_zero _).symm)
  apply (one_ne_zero : (1:k) ≠ 0)
  apply T.connected.1
  rw [map_one,map_zero,e]

lemma left_zero (x : X.OH 0) (y : X.OH n) :
    ∃ y', T.cross (zero_add n) x y = T.q.pullO n y' := by
  let := f.osc
  let := (T.q ≫ f).osc
  obtain ⟨r,rfl⟩ := T.scalar x
  refine ⟨r • y, ?_⟩
  rw [cross,Scheme.Hom.pullO_smul T.w,Scheme.Hom.pullO_smul (g := f) rfl,
    Scheme.Hom.pullO_ohOne,ModSh.cup_smul_left]
  rw [Scheme.ohOne,ModSh.one_cup]

lemma right_zero (x : X.OH n) (y : X.OH 0) :
    ∃ x', T.cross (add_zero n) x y = T.p.pullO n x' := by
  let := f.osc
  let := (T.q ≫ f).osc
  obtain ⟨r,rfl⟩ := T.scalar y
  refine ⟨r • x, ?_⟩
  rw [cross,Scheme.Hom.pullO_smul T.w,Scheme.Hom.pullO_smul (g := f) rfl,
    Scheme.Hom.pullO_ohOne,ModSh.cup_smul_right]
  rw [Scheme.ohOne,ModSh.cup_one]

@[elab_as_elim]
lemma induction {P : T.Z.OH n → Prop} (z : T.Z.OH n)
    (right : ∀ y, P (T.q.pullO n y))
    (cross : ∀ i j (h : i+j=n), 0 < i → 0 ≤ j → ∀ x y, P (T.cross h x y))
    (add : ∀ x y, P x → P y → P (x+y)) : P z := by
  have zero : P 0 := by simpa using right 0
  let := f.osc
  let := (T.q ≫ f).osc
  refine T.kun.induction_on z zero ?_ add
  intro i j h x y
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · have := X.𝒪.self.H_neg hi
    simpa [Subsingleton.elim x 0] using zero
  · obtain rfl : j = n := by simpa using h
    rw [Scheme.ocross_H, ← Table.cross]
    obtain ⟨y',e⟩ := T.left_zero x y
    rw [e]
    exact right y'
  rcases lt_or_ge j 0 with hj|hj
  · have := X.𝒪.self.H_neg hj
    simpa [Subsingleton.elim y 0] using zero
  · rw [Scheme.ocross_H]
    exact cross _ _ h hi hj x y

lemma axis_identity {a : X ⟶ T.Z} {b : T.Z ⟶ X} (e : a ≫ b = 𝟙 X)
    (x : X.OH n) : a.pullO n (b.pullO n x) = x := by
  rw [← AddMonoidHom.comp_apply, ← Scheme.Hom.pullO_comp,e,Scheme.Hom.pullO_id]
  rfl

lemma axis_zero {a : X ⟶ T.Z} {b : T.Z ⟶ X} (e : a ≫ b = f ≫ T.z)
    (x : X.OH n) (h : n ≠ 0) : a.pullO n (b.pullO n x) = 0 := by
  have : Subsingleton ((Sp k).OH n) :=
    (Sp k).𝒪.vb_self.fp.qc.acyclic.subsingleton h
  rw [← AddMonoidHom.comp_apply, ← Scheme.Hom.pullO_comp,e,Scheme.Hom.pullO_comp,
    AddMonoidHom.comp_apply, Subsingleton.elim (T.z.pullO n x) 0, map_zero]

lemma axes (z : T.Z.OH 1) :
    z = T.p.pullO 1 (T.L.pullO 1 z) + T.q.pullO 1 (T.R.pullO 1 z) := by
  induction z using T.induction with
  | right y =>
    rw [T.axis_zero T.Lq _ (by decide),map_zero,T.axis_identity T.Rq,zero_add]
  | cross i j h hi hj x y =>
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    obtain ⟨x',e⟩ := T.right_zero x y
    rw [e,T.axis_zero T.Rp _ (by decide),map_zero,T.axis_identity T.Lp,add_zero]
  | add a b ha hb =>
    simp only [map_add]
    rw [add_add_add_comm]
    exact congrArg₂ (· + ·) ha hb

def Primitive (x : X.OH n) : Prop :=
  T.m.pullO n x = T.p.pullO n x + T.q.pullO n x

lemma primitive (x : X.OH 1) : T.Primitive x := by
  rw [Primitive,T.axes (T.m.pullO 1 x),T.axis_identity T.Lm,T.axis_identity T.Rm]

abbrev Dual (f : X ⟶ Sp k) :=
  letI := f.osc
  X.OH 1 →ₗ[k] k

variable (d : Dual f)

private def slice (e : 1+i=n) : T.Z.OH n →+ X.OH i :=
  letI := f.osc
  letI := (T.q ≫ f).osc
  let a := Cx.GrTensor.π k e ∘ₗ (T.kun.equiv n).symm.toLinearMap
  ((TensorProduct.lid k (X.OH i)).toLinearMap ∘ₗ
    TensorProduct.map d LinearMap.id ∘ₗ a).toAddMonoidHom

private lemma slice_cross (e : 1+i=n) (x : X.OH 1) (y : X.OH i) :
    letI := f.osc
    T.slice d e (T.cross e x y) = d x • y := by
  let := f.osc
  let := (T.q ≫ f).osc
  unfold cross slice
  rw [← Scheme.ocross_H]
  simp

private lemma slice_cross_ne {l : ℤ} (e : 1+l=n) (h : i+j=n) (hi : 1 ≠ i)
    (x : X.OH i) (y : X.OH j) :
    T.slice d e (T.cross h x y) = 0 := by
  let := f.osc
  let := (T.q ≫ f).osc
  unfold cross slice
  rw [← Scheme.ocross_H]
  simp [Cx.GrTensor.mk_eq,Cx.GrTensor.π_ι_ne _ _ _ hi]

private lemma slice_right (e : 1+i=n) (y : X.OH n) :
    T.slice d e (T.q.pullO n y) = 0 := by
  simpa [cross,Scheme.Hom.pullO_hZero,Scheme.ohOne] using
    T.slice_cross_ne d e (zero_add n) (by decide) X.ohOne y

private lemma slice_left_ne (e : 1+i=n) (hn : 1 ≠ n) (x : X.OH n) :
    T.slice d e (T.p.pullO n x) = 0 := by
  simpa [cross,Scheme.Hom.pullO_hZero,Scheme.ohOne] using
    T.slice_cross_ne d e (add_zero n) hn x X.ohOne

private lemma slice_cup_left (e : 1+i=n) (x : X.OH 1) (z : T.Z.OH i) :
    letI := f.osc
    T.slice d e (T.Z.𝒪.self.cup e (T.p.pullO 1 x) z)
      = d x • T.R.pullO i z := by
  let := f.osc
  induction z using T.induction with
  | right y =>
    rw [T.axis_identity T.Rq]
    exact T.slice_cross d e x y
  | cross a b h ha hb v w =>
    rw [cross,Scheme.Hom.pullO_cup,T.axis_zero T.Rp _ ha.ne',map_zero,
      AddMonoidHom.zero_apply,smul_zero]
    have l : (1+a)+b=n := by omega
    rw [← ModSh.cup_assoc _ rfl h l, ← Scheme.Hom.pullO_cup]
    exact T.slice_cross_ne d e l (by omega) _ _
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb,smul_add]

private lemma slice_cup_right (e : 1+i=n) (h : 1+j=i)
    (z : T.Z.OH i) (x : X.OH 1) :
    T.slice d e (T.Z.𝒪.self.cup (show i+1=n by omega) z (T.q.pullO 1 x))
      = X.𝒪.self.cup (show j+1=i by omega) (T.slice d h z) x := by
  let := f.osc
  induction z using T.induction with
  | right y =>
    rw [← Scheme.Hom.pullO_cup,T.slice_right,T.slice_right,map_zero]
    rfl
  | cross a b g _ _ v w =>
    by_cases ha : 1 = a
    · subst a
      obtain rfl : b = j := by omega
      rw [T.slice_cross,cross,ModSh.cup_assoc _ _ (show b+1=i by omega),
        ← Scheme.Hom.pullO_cup, ← cross, T.slice_cross, ModSh.cup_smul_left]
    · rw [T.slice_cross_ne d h g ha,map_zero,AddMonoidHom.zero_apply,cross,
        ModSh.cup_assoc _ _ rfl, ← Scheme.Hom.pullO_cup, ← cross]
      exact T.slice_cross_ne d e _ ha _ _
  | add _ _ ha hb => simp [ha,hb]

private lemma slice_cup_right' (e : 1+i=n) (h : 1+j=i)
    (x : X.OH 1) (z : T.Z.OH i) :
    T.slice d e (T.Z.𝒪.self.cup e (T.q.pullO 1 x) z)
      = -X.𝒪.self.cup h x (T.slice d h z) := by
  subst i
  rw [ModSh.cup_comm,map_zsmul,T.slice_cup_right d e rfl,
    ModSh.cup_comm (x := T.slice d rfl z),one_mul,mul_one,Cx.sign_add,Cx.sign_one,
    mul_smul,Cx.sign_smul_sign_smul,neg_one_smul]

private def lower (e : 1+i=n) : X.OH n →+ X.OH i :=
  (T.slice d e).comp (T.m.pullO n)

private lemma anticommutation (e : 1+i=n) (h : 1+j=i)
    (x : X.OH 1) (y : X.OH i) :
    letI := f.osc
    T.lower d e (X.𝒪.self.cup e x y)
      = d x • y - X.𝒪.self.cup h x (T.lower d h y) := by
  let := f.osc
  rw [lower,AddMonoidHom.comp_apply,Scheme.Hom.pullO_cup,T.primitive x,map_add,
    AddMonoidHom.add_apply,map_add,T.slice_cup_left,T.axis_identity T.Rm,
    T.slice_cup_right' d e h,sub_eq_add_neg]
  rfl

private lemma lower_primitive (e : 1+i=n) (hn : 1 ≠ n)
    {x : X.OH n} (p : T.Primitive x) : T.lower d e x = 0 := by
  rw [lower,AddMonoidHom.comp_apply,p,map_add,T.slice_right,T.slice_left_ne d e hn,zero_add]

variable {g : ℕ} (van : ∀ n, (g : ℤ) < n → Subsingleton (X.OH n))

include van T

section

variable {ι : Type} [DecidableEq ι] (x : ι → X.OH 1) (D : ι → Dual f)
  (duality : letI := f.osc; ∀ a b, D a (x b) = if a=b then 1 else 0)

include duality

/-- Iterated contraction argument. -/
private lemma primal (s : Finset ι)
    (big : (g : ℤ) < s.card + i) (h : 1+j=i)
    (y : X.OH i)
    (ker : ∀ a ∈ s, T.lower (D a) h y = 0) : y = 0 := by
  let := f.osc
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    have := van i (by simpa using big)
    exact Subsingleton.elim _ _
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at big
    have step (b) (hb : b ∈ insert a s) :
        T.lower (D b) rfl (X.𝒪.self.cup rfl (x a) y)
          = if b=a then y else 0 := by
      rw [T.anticommutation _ _ h,ker b hb,map_zero,sub_zero,duality]
      split <;> simp
    have e := step a (by simp)
    rw [ite_eq_left rfl, ih (by omega) rfl _ (fun b hb =>
      (step b (by simp [hb])).trans (ite_eq_right (ne_of_mem_of_not_mem hb ha))),map_zero] at e
    exact e.symm

private lemma dual (s : Finset ι)
    (big : (g : ℤ) < s.card + i) (h : 1+j=i)
    (S : AddSubgroup (X.OH i)) (kill : ∀ a ∈ s, ∀ y, X.𝒪.self.cup h (x a) y ∈ S)
    (y : X.OH i) : y ∈ S := by
  let := f.osc
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    have := van i (by simpa using big)
    rw [Subsingleton.elim y 0]
    exact S.zero_mem
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at big
    let S' := S.comap (T.lower (D a) (show 1+i=1+i from rfl))
    have step b (hb : b ∈ s) (z) :
        X.𝒪.self.cup rfl (x b) z ∈ S' := by
      rw [AddSubgroup.mem_comap,T.anticommutation _ _ h,
        duality,ite_eq_right (ne_of_mem_of_not_mem hb ha).symm,zero_smul,zero_sub]
      exact S.neg_mem (kill b (by simp [hb]) _)
    have e := ih (by omega) rfl S' step (X.𝒪.self.cup rfl (x a) y)
    rw [AddSubgroup.mem_comap,T.anticommutation _ _ h,duality,
      ite_eq_left rfl,one_smul] at e
    simpa using S.add_mem e (kill a (by simp) (T.lower (D a) h y))

end

variable (finite : letI := f.osc; Module.Finite k (X.OH 1))

include finite

lemma bound :
    letI := f.osc
    Module.finrank k (X.OH 1) ≤ g := by
  let := f.osc
  have : Module.Finite k (X.OH 1) := finite
  let b := Module.finBasis k (X.OH 1)
  by_contra! big
  apply T.ohOne_ne_zero
  apply T.primal van b b.coord (fun a c => by
    rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    simp only [eq_comm]) Finset.univ (by simpa) (show 1 + -1 = 0 by decide)
  have := X.𝒪.self.H_neg (show (-1:ℤ)<0 by decide)
  exact fun _ _ => Subsingleton.elim _ _

variable (lower : letI := f.osc; g ≤ Module.finrank k (X.OH 1))

include lower

lemma primitive_zero (hn : 1 < n) {y : X.OH n} (p : T.Primitive y) : y = 0 := by
  let := f.osc
  have : Module.Finite k (X.OH 1) := finite
  let b := Module.finBasis k (X.OH 1)
  exact T.primal van b b.coord (fun a c => by
    rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    simp only [eq_comm]) Finset.univ (by simp; omega)
    (show 1+(n-1)=n by omega) y
    (fun _ _ => T.lower_primitive _ _ hn.ne p)

lemma generate (hn : 0 < n) (e : 1+i=n) (S : AddSubgroup (X.OH n))
    (cup : ∀ x y, X.𝒪.self.cup e x y ∈ S) (z : X.OH n) : z ∈ S := by
  let := f.osc
  have : Module.Finite k (X.OH 1) := finite
  let b := Module.finBasis k (X.OH 1)
  exact T.dual van b b.coord (fun a c => by
    rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    simp only [eq_comm]) Finset.univ (by simp; omega)
    e S (fun _ _ => cup _) z

end Table

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
