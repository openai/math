module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SingleCover

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false

/-! ## Normalizing near-trivial cocycles

Here is a tool for the theorem of the cube. Consider the additive
differential d : A → B, the difference of the two restriction maps
(evaluating at an affine probe and an overlap). Choose a linear
splitting σ. A multiplicative cocycle in the formal neighborhood of 1
can be uniquely normalized in its gauge orbit, again in that formal
neighborhood, such that

`P(cocycle - 1) = 0` where `P = d σ`.

For uniqueness assume ker d consists of scalars.
The cocycle condition on triple overlaps isn't needed.
-/

structure GaugeFix (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] where
  i : A →ₐ[R] B
  j : A →ₐ[R] B
  s : B →ₗ[R] A
  split (a : A) : j (s (j a - i a)) - i (s (j a - i a)) = j a - i a

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

namespace GaugeFix

abbrev near (I : Ideal R) (a : A) := a ∈ I.map (algebraMap R A)

variable {I : Ideal R}

lemma map_near (f : A →ₗ[R] B) {a} (h : near I a) : near I (f a) := by
  have le := Submodule.smul_top_le_comap_smul_top I f
  rw [Ideal.smul_top_eq_map,Ideal.smul_top_eq_map] at le
  exact le h

lemma nil_near (hI : IsNilpotent I) {a : A} (h : near I a) : IsNilpotent a := by
  obtain ⟨n,e⟩ := hI
  have k := Ideal.pow_mem_pow h n
  rw [← Ideal.map_pow,e,Ideal.zero_eq_bot,Ideal.map_bot] at k
  exact ⟨n,k⟩

lemma mul_near {a b : A} {n : ℕ} (h : near (I^n) a) (k : near I b) :
    near (I^(n+1)) (a*b) := by
  rw [near,pow_succ,Ideal.map_mul]
  exact Ideal.mul_mem_mul h k

variable (g : GaugeFix R A B)

def d := g.j.toLinearMap - g.i.toLinearMap
def p := g.d.comp g.s

@[simp] lemma pd (u : A) : g.p (g.d u) = g.d u := g.split u

@[simp] lemma pp (D : B) : g.p (g.p D) = g.p D := g.pd _

def Adj (u : A) (D E : B) : Prop :=
  g.i u * (1+E) = g.j u * (1+D)

lemma Adj.trans {g : GaugeFix R A B} {u v : A} {D E H : B}
    (h : g.Adj u D E) (k : g.Adj v E H) : g.Adj (u*v) D H := by
  rw [Adj,map_mul,map_mul,mul_assoc,k,mul_left_comm,h,mul_left_comm,mul_assoc]

/-- Given error D near zero with P D even nearer zero, adjust by
`u = 1-w`, where `w = s (P D)`. The new error E then satisfies
`E = D - P D + (i w) E - (j w) D`. -/
private lemma step (hI : IsNilpotent I) {D : B} (hD : near I D)
    (n : ℕ) (hp : near (I^n) (g.p D)) :
    ∃ u E, IsUnit u ∧ g.Adj u D E ∧ near I E ∧ near (I^(n+1)) (g.p E) := by
  let w := g.s (g.p D)
  have hw : near I w := map_near _ (map_near _ hD)
  have hn : near (I^n) w := map_near _ hp
  let u := 1-w
  have hu : IsUnit u := (nil_near hI hw).isUnit_one_sub
  obtain ⟨E,e⟩ : ∃ E, g.Adj u D E := by
    obtain ⟨z,hz⟩ : g.i u ∣ g.j u * (1+D) := (hu.map g.i).dvd
    exact ⟨z-1,by rw [Adj,add_sub_cancel,hz]⟩
  have eq : E = D - g.p D + (g.i w * E - g.j w * D) := by
    have p : g.j w - g.i w = g.p D := g.pp D
    simp only [Adj,u,map_sub,map_one] at e
    rw [← p]
    linear_combination e
  have hE : near I E := by
    rw [eq]
    exact add_mem (sub_mem hD (map_near _ hD))
      (sub_mem (Ideal.mul_mem_right _ _ (map_near g.i.toLinearMap hw)) (Ideal.mul_mem_left _ _ hD))
  refine ⟨u,E,hu,e,hE,?_⟩
  rw [eq,map_add,map_sub,g.pp,sub_self,zero_add]
  exact map_near _ (sub_mem
    (mul_near (map_near g.i.toLinearMap hn) hE)
    (mul_near (map_near g.j.toLinearMap hn) hD))

lemma normalize (hI : IsNilpotent I) {D : B} (hD : near I D) :
    ∃ u E, IsUnit u ∧ g.Adj u D E ∧ near I E ∧ g.p E = 0 := by
  have hw (n : ℕ) : ∃ u E, IsUnit u ∧ g.Adj u D E ∧ near I E ∧ near (I^n) (g.p E) := by
    induction n with
    | zero => exact ⟨1,D,isUnit_one,by simp [Adj],hD,by simp [near,Ideal.map_top]⟩
    | succ n ih =>
      obtain ⟨u,E,hu,ha,hE,p⟩ := ih
      obtain ⟨v,F,hv,hb,k⟩ := g.step hI hE n p
      exact ⟨_,_,hu.mul hv,ha.trans hb,k⟩
  obtain ⟨n,e⟩ := hI
  simpa [near,e] using hw n

lemma unique
    (scalars : ∀ u, g.i u = g.j u → ∃ c, algebraMap R A c = u)
    (hI : IsNilpotent I) {D E : B} (hD : near I D) (hE : near I E)
    (pD : g.p D = 0) (pE : g.p E = 0)
    {u : A} (hu : IsUnit u) (h : g.Adj u D E) :
    D = E := by
  let w := g.s (g.d u)
  have : g.d (u-w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (g.pd u).symm
  obtain ⟨c,hc⟩ := scalars _ (sub_eq_zero.mp this).symm
  have eu : u = w + algebraMap R A c := by rw [hc]; abel
  have eq : g.d u = g.p (g.i w * E - g.j w * D) := by
    have a : g.d u = g.i u * E - g.j u * D := by
      change g.j u - g.i u = _
      rw [Adj] at h
      linear_combination -h
    rw [← g.pd u,a,eu,map_add,map_add,g.i.commutes,g.j.commutes,
      add_mul,add_mul,← Algebra.smul_def,← Algebra.smul_def,
      map_sub,map_add,map_add,map_sub,map_smul,map_smul,pD,pE,smul_zero,add_zero,add_zero]
  have nearer (n : ℕ) : near (I^n) (g.d u) := by
    induction n with
    | zero => simp [near,Ideal.map_top]
    | succ n ih =>
      have hw := map_near g.s ih
      rw [eq]
      exact map_near _ (sub_mem
        (mul_near (map_near g.i.toLinearMap hw) hE)
        (mul_near (map_near g.j.toLinearMap hw) hD))

  obtain ⟨n,e⟩ := hI
  have dz : g.d u = 0 := by simpa [near,e] using nearer n
  rw [Adj,show g.j u = g.i u from sub_eq_zero.mp dz] at h
  exact add_left_cancel ((hu.map g.i).mul_right_inj.mp h.symm)

lemma exists_split {K : Type} [Field K] [Algebra K A] [Algebra K B]
    (i j : A →ₐ[K] B) :
    ∃ s : B →ₗ[K] A, ∀ a : A, j (s (j a-i a)) - i (s (j a-i a)) = j a-i a := by
  let d := j.toLinearMap - i.toLinearMap
  obtain ⟨l,h⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨s,rfl⟩ := l.exists_extend
  exact ⟨s,fun a => congrArg Subtype.val (DFunLike.congr_fun h (d.rangeRestrict a))⟩

open TensorProduct

def bc (S : Type) [CommRing S] [Algebra R S] :
    GaugeFix S (S ⊗[R] A) (S ⊗[R] B) where
  i := Algebra.TensorProduct.map (AlgHom.id _ _) g.i
  j := Algebra.TensorProduct.map (AlgHom.id _ _) g.j
  s := LinearMap.baseChange S g.s
  split a := by
    induction a using _root_.TensorProduct.inductionOn with
    | tmul x a =>
      simp only [Algebra.TensorProduct.map_tmul, ← tmul_sub, LinearMap.baseChange_tmul,g.split]
      rfl
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm,map_add,map_add,map_add,add_sub_add_comm,ha,hb]

lemma bc_i {S : Type} [CommRing S] [Algebra R S] (x : S) (a : A) :
    (g.bc S).i (x ⊗ₜ[R] a) = x ⊗ₜ[R] g.i a := Algebra.TensorProduct.map_tmul ..

lemma bc_j {S : Type} [CommRing S] [Algebra R S] (x : S) (a : A) :
    (g.bc S).j (x ⊗ₜ[R] a) = x ⊗ₜ[R] g.j a := Algebra.TensorProduct.map_tmul ..

lemma bc_p {S : Type} [CommRing S] [Algebra R S] (x : S) (b : B) :
    (g.bc S).p (x ⊗ₜ[R] b) = x ⊗ₜ[R] g.p b := by
  change (g.bc S).j (g.s.baseChange S (x ⊗ₜ[R] b)) -
    (g.bc S).i (g.s.baseChange S (x ⊗ₜ[R] b)) = _
  rw [LinearMap.baseChange_tmul, bc_i, bc_j, ← tmul_sub]
  rfl

end GaugeFix

attribute [local instance] Test.algebra
open TensorProduct CategoryTheory

variable {S T : Test R}

namespace Test

variable (A)

def tensorMap (i : S ⟶ T) : (S ⊗[R] A) →+* (T ⊗[R] A) :=
  (Algebra.TensorProduct.map i.alg (AlgHom.id _ _)).toRingHom

lemma tensorMap_tmul (i : S ⟶ T) (x : S) (a : A) :
    tensorMap A i (x ⊗ₜ[R] a) = i.φ x ⊗ₜ[R] a :=
  Algebra.TensorProduct.map_tmul ..

lemma tensorMap_over (i : S ⟶ T) :
    (tensorMap A i).comp (algebraMap S _) = (algebraMap T _).comp i.φ :=
  RingHom.ext fun x => tensorMap_tmul A i x 1

lemma tensorMap_surjective {i : S ⟶ T} (h : Function.Surjective i.φ) :
    Function.Surjective (tensorMap A i) :=
  LinearMap.rTensor_surjective A (g := i.alg.toLinearMap) h

lemma tensorMap_ker {i : S ⟶ T} (h : Function.Surjective i.φ) :
    RingHom.ker (tensorMap A i) = (RingHom.ker i.φ).map (algebraMap S _) :=
  Algebra.TensorProduct.rTensor_ker i.alg h

lemma tensorMap_near {I : Ideal S} {J : Ideal T}
    (i : S ⟶ T) (he : I.map i.φ ≤ J)
    {x} (hx : GaugeFix.near I x) :
    GaugeFix.near J (tensorMap A i x) := by
  have h := Ideal.mem_map_of_mem (tensorMap A i) hx
  rw [Ideal.map_map,tensorMap_over,← Ideal.map_map] at h
  exact Ideal.map_mono he h

end Test

lemma GaugeFix.bc_p_map (g : GaugeFix R A B) (i : S ⟶ T) (x : S ⊗[R] B) :
    (g.bc T).p (Test.tensorMap B i x) = Test.tensorMap B i ((g.bc S).p x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => rw [Test.tensorMap_tmul,bc_p,bc_p,Test.tensorMap_tmul]
  | add => simp_all

lemma Test.tensorMap_repr {ι : Type*} (b : Module.Basis ι R A)
    (i : S ⟶ T) (x : S ⊗[R] A) (k : ι) :
    (b.baseChange T).repr (Test.tensorMap A i x) k = i.φ ((b.baseChange S).repr x k) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul =>
    rw [Test.tensorMap_tmul, Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul]
    exact (map_smul i.alg _ _).symm
  | add => simp_all

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
