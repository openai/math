module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Melodic
public import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Two finite borders

Here is a purely algebraic lemma isolating the elimination step in the
proof that finiteness and Euler characteristic survive compact perturbations.
It is used internally in the proof of CY-Free.

Suppose given a trio `X → Y → Z` (both differentials written `d` in
this description), finite free `A`, `B`, and an isomorphism
`e : Y × A ≅ (X × B) × Z`. Consider the two pivots
* `X → X`, differential then projection via `e`;
* `Z → Z`, inclusion via `e` then differential.

Assume each pivot becomes invertible after adding a map through a
finite free module. Then the trio is melodic of charge
`rk B - rk A`: there exists a finite free model of this charge.
This is `melodic_border`.

Such a pivot `P`, with `P + u v` invertible (factoring the correction
through `N`), is itself the corner of an invertible operator:
`(z,n) ↦ (Pz + un, n − vz)`. We call this adjoining a finite border.
Use this trick twice, enlarging `A` and `B` without changing their rank
difference:

1. Border the second pivot. Thus, WLOG the isomorphism `e` can be chosen
   so its last row (to `Z`) on `Y` is literally the differential.
2. Then the differential from `X` lands in the kernel of the last row,
   which is `X × B`. Border the first pivot; this extends the differential
   to an isomorphism
   `X × (B × M) → (X × B) × M`
   up to the extra `M` output, for `M` finite free.
   Hence an exact complex of shape
   `M → X × (B × M) → Y × A → Z`
   extending our trio. By the cone criterion this is precisely a finite
   free model with the desired charge.

All arguments are ordinary linear algebra over an arbitrary
commutative ring; no topological hypotheses.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP

open Trio Function Module

variable {R : Type} [CommRing R] (C : Trio R)
variable {A B M N : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]
  [Module R A] [Module R B] [Module R M] [Module R N]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

private lemma melodic_of_exact
    (bA : Basis ι R A) (bB : Basis κ R B) (bM : Basis μ R M)
    (f : M →ₗ[R] C.X0 × B)
    (g : C.X0 × B →ₗ[R] C.X1 × A)
    (h : C.X1 × A →ₗ[R] C.X2)
    (hg : ∀ x, g (x,0) = (C.d0 x,0))
    (hh : ∀ y, h (y,0) = C.d1 y)
    (ex : ExactFour f g h) :
    C.Melodic ((Fintype.card κ : ℤ) - Fintype.card μ - Fintype.card ι) := by
  have hg' (x) (b) : g (x,b) = (C.d0 x,0) + g (0,b) := by
    rw [← hg, ← map_add]; simp
  have hh' (y) (a) : h (y,a) = C.d1 y + h (0,a) := by
    rw [← hh, ← map_add]; simp
  have gf (m) : (C.d0 (f m).1,0) + g (0,(f m).2) = 0 :=
    (hg' ..).symm.trans (ex.head.apply_apply_eq_zero m)
  let I : Tracks := { I0 := μ, I1 := κ, I2 := ι }
  let F : Music R I := {
    C := {
      X0 := M, X1 := B, X2 := A
      d0 := -((LinearMap.snd ..).comp f)
      d1 := -((LinearMap.snd ..).comp (g.comp (LinearMap.inr ..)))
      sq := by
        intro m
        rw [LinearMap.neg_apply _ m,map_neg,LinearMap.neg_apply,neg_neg]
        change (g (0,(f m).2)).2 = 0
        simpa using congrArg Prod.snd (gf m)
    }
    b0 := bM, b1 := bB, b2 := bA
  }
  let q : Hom F.C C := {
    f0 := (LinearMap.fst ..).comp f
    f1 := (LinearMap.fst ..).comp (g.comp (LinearMap.inr ..))
    f2 := h.comp (LinearMap.inr ..)
    comm0 := by
      intro m
      rw [show F.C.d0 m = - (f m).2 from rfl, map_neg, eq_neg_iff_add_eq_zero]
      exact congrArg Prod.fst (gf m)
    comm1 := by
      intro b
      rw [show F.C.d1 b = - (g (0,b)).2 from rfl, map_neg, eq_neg_iff_add_eq_zero]
      exact (hh' ..).symm.trans (ex.tail.apply_apply_eq_zero (0,b))
  }
  have p0 : q.cone0 = f := LinearMap.ext fun x =>
    Prod.ext rfl (neg_neg _)
  have p2 : q.cone2 = h := LinearMap.ext fun x => (hh' ..).symm
  have p1 : q.cone1 = g := by
    refine LinearMap.ext (fun x => Eq.trans ?_ (hg' ..).symm)
    exact Prod.ext rfl ((neg_neg _).trans (zero_add _).symm)
  refine ⟨I,F,q,rfl,?_⟩
  rw [q.quasi_iff_exact,p0,p1,p2]
  exact ex

variable (R) in
/-- Can add a map through a finite free to make invertible. -/
@[expose] def Repairable (P : A → A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
    (_ : Basis ι R M) (u : M →ₗ[R] A) (v : A →ₗ[R] M), Bijective fun x => P x + u (v x)

/-- Elementary linear algebra behind adjoining the border.
Given the two desired outputs, can solve for the inputs. -/
private lemma solves {P : A → A} (u : M →ₗ[R] A) (v : A →ₗ[R] M)
    (h : Bijective fun x => P x + u (v x)) (a : A) (m : M) :
    ∃ x n, P x + u n = a ∧ n - v x = m := by
  obtain ⟨x,hx⟩ := h.2 (a - u m)
  change P x + u (v x) = _ at hx
  exact ⟨x, v x + m, by rw [map_add,← add_assoc,hx,sub_add_cancel], add_sub_cancel_left ..⟩

private lemma unique {P : A → A} (u : M →ₗ[R] A) (v : A →ₗ[R] M)
    (h : Bijective fun x => P x + u (v x)) (P0 : P 0 = 0)
    {x : A} {n : M} (h₁ : P x + u n = 0) (h₂ : n - v x = 0) :
    x = 0 ∧ n = 0 := by
  obtain rfl := sub_eq_zero.mp h₂
  have : x = 0 := h.1 (h₁.trans (by simp [P0]))
  simp [this]

/-- Last step: we have the two isomorphisms `e` and `t` giving
the desired rows/columns. -/
private lemma finish {K : Type} [AddCommGroup K] [Module R K]
    (bA : Basis ι R A) (bB : Basis κ R B) (bM : Basis μ R M)
    (e : (C.X1 × A) ≃ₗ[R] (K × C.X2)) (he : ∀ y, (e (y,0)).2 = C.d1 y)
    (t : (C.X0 × B) ≃ₗ[R] (K × M)) (ht : ∀ x, (t (x,0)).1 = (e (C.d0 x,0)).1) :
    C.Melodic ((Fintype.card κ : ℤ) - Fintype.card μ - Fintype.card ι) := by
  let f : M →ₗ[R] C.X0 × B := t.symm.toLinearMap.comp (LinearMap.inr ..)
  let g : C.X0 × B →ₗ[R] C.X1 × A :=
    e.symm.toLinearMap ∘ₗ LinearMap.inl .. ∘ₗ LinearMap.fst .. ∘ₗ t.toLinearMap
  let h : C.X1 × A →ₗ[R] C.X2 := (LinearMap.snd ..).comp e.toLinearMap
  refine melodic_of_exact C bA bB bM f g h ?_ he ⟨?_,?_,?_,?_⟩
  · intro x
    apply e.injective
    change e (e.symm ((t (x,0)).1,0)) = _
    rw [e.apply_symm_apply]
    exact Prod.ext (ht _) (((he _).trans (C.sq _)).symm)
  · exact fun _ _ eq => congrArg Prod.snd (t.symm.injective eq)
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨k,m⟩,rfl⟩ := t.symm.surjective x
      simp [g] at hx
      subst k
      exact ⟨m, rfl⟩
    · rintro ⟨m,rfl⟩
      simp [g,f]
  · intro y
    constructor
    · obtain ⟨⟨k,z⟩,rfl⟩ := e.symm.surjective y
      intro hy
      simp [h] at hy
      subst z
      exact ⟨t.symm (k,0), by simp [g]⟩
    · rintro ⟨x,rfl⟩
      simp [h,g]
  · exact fun z => ⟨e.symm (0,z), by simp [h]⟩

/-- Border first pivot, after we've taken care of second. -/
private lemma first (bA : Basis ι R A) (bB : Basis κ R B)
    (e : (C.X1 × A) ≃ₗ[R] ((C.X0 × B) × C.X2)) (he : ∀ y, (e (y,0)).2 = C.d1 y)
    (h : Repairable R fun x => (e (C.d0 x,0)).1.1) :
    C.Melodic ((Fintype.card κ : ℤ) - Fintype.card ι) := by
  let d : C.X0 →ₗ[R] C.X0 × B :=
    LinearMap.fst .. ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl .. ∘ₗ C.d0
  change Repairable R (fun x => (d x).1) at h
  obtain ⟨μ,_,M,_,_,bM,u,v,h⟩ := h
  let t : C.X0 × (B × M) →ₗ[R] (C.X0 × B) × M := {
    toFun x := (d x.1 + (u x.2.2, x.2.1), x.2.2 - v x.1)
    map_add' x y := by ext <;> simp <;> first | exact add_add_add_comm .. | rw [add_sub_add_comm]
    map_smul' r x := by ext <;> simp [smul_sub]
  }
  have ht (x b m) : t (x,b,m) = (d x + (u m,b), m - v x) := rfl
  have bij : Bijective t := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x,b,m⟩ hx
      rw [ht] at hx
      obtain ⟨rfl,rfl⟩ := unique u v h (by simp)
        (congrArg (fun y => y.1.1) hx) (congrArg Prod.snd hx)
      simp at hx
      simp [hx]
    · rintro ⟨⟨a,b⟩,m⟩
      obtain ⟨x,n,h₁,h₂⟩ := solves u v h a m
      refine ⟨(x,b - (d x).2,n), ?_⟩
      rw [ht]
      exact Prod.ext (Prod.ext h₁ (by simp)) h₂
  have ht0 (x) : (t (x,0)).1 = d x := by
    change (t (x,0,0)).1 = _
    simp [ht]
  simpa using finish C bA (bB.prod bM) bM e he (LinearEquiv.ofBijective t bij) ht0

lemma melodic_border (bA : Basis ι R A) (bB : Basis κ R B)
    (e : (C.X1 × A) ≃ₗ[R] ((C.X0 × B) × C.X2))
    (hx : Repairable R fun x => (e (C.d0 x,0)).1.1)
    (hz : Repairable R fun z => C.d1 (e.symm (0,z)).1) :
    C.Melodic ((Fintype.card κ : ℤ) - Fintype.card ι) := by
  obtain ⟨ν,_,N,_,_,bN,u,v,h⟩ := hz
  let t : C.X1 × (A × N) →ₗ[R] (C.X0 × (B × N)) × C.X2 := by
    let n := LinearMap.snd .. ∘ₗ LinearMap.snd R C.X1 (A × N)
    let y := LinearMap.fst R C.X1 (A × N)
    let q := e.toLinearMap ∘ₗ (y.prod (LinearMap.fst .. ∘ₗ LinearMap.snd ..))
    let xb := LinearMap.fst .. ∘ₗ q
    let xb' := (LinearMap.fst .. ∘ₗ xb).prod
      ((LinearMap.snd .. ∘ₗ xb).prod (n - v ∘ₗ LinearMap.snd .. ∘ₗ q))
    exact xb'.prod (C.d1 ∘ₗ y + u ∘ₗ n)
  have ht (y a n) : t (y,a,n) =
      (((e (y,a)).1.1,(e (y,a)).1.2,n - v (e (y,a)).2), C.d1 y + u n) := rfl
  have hts (x : C.X0 × B) (z n) :
      t ((e.symm (x,z)).1,(e.symm (x,z)).2,n) =
      ((x.1,x.2,n-v z), C.d1 (e.symm (x,z)).1 + u n) := by simp [ht]
  have bij : Bijective t := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨y,a,n⟩
      obtain ⟨⟨x,z⟩,eq⟩ := e.symm.surjective (y,a)
      obtain ⟨rfl,rfl⟩ : (e.symm (x,z)).1 = y ∧ (e.symm (x,z)).2 = a := Prod.ext_iff.mp eq
      rw [hts]
      intro hz
      obtain rfl : x = 0 :=
        congrArg (fun y => (y.1.1,y.1.2.1)) hz
      have e0 : e.symm (0,0) = 0 := map_zero _
      obtain ⟨rfl,rfl⟩ := unique u v h (by simp [e0])
        (congrArg Prod.snd hz) (congrArg (fun y => y.1.2.2) hz)
      simp [e0]
    · rintro ⟨⟨x,b,m⟩,w⟩
      obtain ⟨z,n,h₁,h₂⟩ := solves u v h (w - C.d1 (e.symm ((x,b),0)).1) m
      change C.d1 _ + _ = _ at h₁
      refine ⟨_,(hts (x,b) z n).trans (Prod.ext (by simp [h₂]) ?_)⟩
      change C.d1 _ + _ = w
      rw [show ((x,b),z) = ((x,b),0) + (0,z) by simp, map_add, Prod.fst_add,
        map_add, add_assoc,h₁,add_sub_cancel]
  have row (y) : (t (y,0)).2 = C.d1 y := by
    change (t (y,0,0)).2 = _
    simp [ht]
  simpa using first C (bA.prod bN) (bB.prod bN) (LinearEquiv.ofBijective t bij) row hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
