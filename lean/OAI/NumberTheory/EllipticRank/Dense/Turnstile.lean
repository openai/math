module
public import OAI.NumberTheory.EllipticRank.Dense.Polar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Obj Runner
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

/-- A legal unital integer action. -/
structure Turnstile (X : C.Obj) where
  act : ℤˢ → (X ⟶ₕ X)
  legal : Legal act
  one : act 1 = Hom.id _
  add (a b) : act (a+b) = act a + act b
  mul (a b) : act (a*b) = (act a).comp (act b)

attribute [legal] Turnstile.legal

/-- Scalar actions on moderate integers are forced. -/
lemma scalar_rigid (f : G.Integer → (X ⟶ₕ X)) (zero : f 0 = 0)
    (step : ∀ a, f (a+1) = f a + Hom.id X) (a : G.Integer)
    (lf : Legal f := by legal) :
    f a = Hom.scalar X a := by
  apply sub_eq_zero.mp
  rw [Hom.integer_constant (fun z => f z - Hom.scalar X z)
      (fun z => by rw [step,Hom.scalar_step,add_sub_add_right_eq_sub]),
    zero, Hom.scalar_zero, sub_self]

namespace Turnstile
variable (r : Turnstile X)

lemma zero : r.act 0 = 0 := by simpa using (r.add 0 0).symm

lemma small (a : G.Integer) : r.act a = Hom.scalar X a :=
  scalar_rigid (fun a => r.act a) r.zero
    (fun _ => by rw [Subring.coe_add,Subring.coe_one,r.add,r.one]) a

lemma scale (a : G.Integer) (x : ℤˢ) : r.act (a * x) = a • r.act x := by
  rw [r.mul,r.small]; rfl

lemma small_image (a : G.Integer) (U : X.Sub) : (r.act a).image U ≤ U := by
  rw [r.small]
  exact Hom.image_le_iff.mpr fun _ => smul_mem _

open Polar

@[internal] def tower (j : ℕˢ) : ℕˢ := 2 ^ (2^j : ℕˢ)

private lemma split_bound {x e m i : ℕ} (h : x < 4*m*e^2) (hi : i < m) (he : 0 < e) :
    x % (2*m*e) + i*(x / (2*m*e)) < 4*m*e := by
  have : 0 < m := by omega
  have b : 0 < 2*m*e := by positivity
  have d : x / (2*m*e) < 2*e := by
    rw [Nat.div_lt_iff_lt_mul b]
    exact h.trans_le (by apply le_of_eq; ring)
  exact lt_of_lt_of_eq
    (add_lt_add_of_lt_of_le (Nat.mod_lt _ b) (Nat.mul_le_mul hi.le d.le)) (by ring)

variable [Flat X] {k : ℕˢ}

/-- Polar descent: tower guards give stability up to `tower k`. -/
lemma nat_stable (ready : Ready G k) (U : X.Sub)
    (gate : ∀ j, j < k → (r.act (tower j)).image U ≤ U)
    (x : ℕˢ) (bound : x < tower k) :
    (r.act x).image U ≤ U := by
  let m := samples k
  let next : Arr ℕˢ (Arr ℕˢ (Arr (HFin (samples k)) ℕˢ)) :=
    ★(fun j x i =>
      let b := 2*m*2^((2:ℕ)^j)
      x%b + (i:ℕ)*(x/b))
  have mm : G.Mod m := ready.samples_mod
  refine Polar.stable (S:=ℕˢ) ready U (fun j x => x < 4*m*tower j)
    (fun x => r.act x) next ?_ ?_ x ?_
  · intro a ha
    have : (a : ℝˢ) < 8*m := by
      standardize with ha; push_cast at *
      exact_mod_cast (show a < 8*_ from lt_of_lt_of_eq ha (by ring))
    exact r.small_image (num a (by trop)) U
  · intro j a hj ha
    let b := 2*m*tower j
    constructor
    · intro i
      standardize with ha
      push_cast at *
      exact split_bound (ha.trans_le (by rw [pow_succ,pow_mul])) i.isLt (by positivity)
    refine ⟨r.act (↑(a%b : ℕˢ)), r.act (↑(a/b : ℕˢ)), r.act b, ?_, ?_, fun i => ⟨?_,?_⟩⟩
    · unfold b
      rw [hnatCast_mul,r.mul,Hom.image_comp]
      exact ((r.act _).image_mono (gate _ hj)).trans
        (r.small_image (num (2*m) (by push_cast; trop)) U)
    · rw [← r.mul,← r.add]
      congr 1
      standardize
      rw [← Nat.cast_mul, ← Nat.cast_add,Nat.mod_add_div]
    · rw [← r.scale,← r.add]
      apply congrArg r.act
      change _ = _ + (hval i : ℤˢ) * _
      standardize; push_cast; rfl
    · rw [← r.mul,← r.mul,mul_comm]
  · standardize with bound
    push_cast at *
    exact bound.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

/-- Extend scalar stability to all integers, given also a bound on characteristic. -/
lemma stable (ready : Ready G k) (U : X.Sub)
    (gate : ∀ j, j < k → (r.act (tower j)).image U ≤ U)
    {N : ℕˢ} (pos : 0 < N) (bound : N ≤ tower k) (kills : r.act N = 0)
    (x : ℤˢ) :
    (r.act x).image U ≤ U := by
  obtain ⟨a,b,h,rfl⟩ : ∃ (a : ℕˢ) (b : ℤˢ), a < N ∧ x = a + N*b := by
    standardize with pos
    have p : (0:ℤ) < N := by exact_mod_cast pos
    have nn := Int.emod_nonneg x p.ne'
    refine ⟨(x%N).toNat,x/N,?_,?_⟩
    · exact_mod_cast (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ p)
    · rw [Int.toNat_of_nonneg nn, Int.emod_add_mul_ediv]
  rw [r.add,r.mul,kills,show (0 : X ⟶ₕ X).comp (r.act b) = 0 by ext; simp,add_zero]
  exact r.nat_stable ready U gate a (h.trans_le bound)

end Turnstile
end OAI.NumberTheory.RankCircuits.HX.Dense
