module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Budgeting.Budget
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Balance
import Mathlib.Tactic.Positivity

/-!
# Maximal height extension

Supremum demand is superadditive on the orbit monoid; convert admissible
bounds to a budget, and extend to prices as in the abstract budget theorem.
Conversely, any system with height has the witness property there. Use
centered tests in witness amplification to get a square-root stability
estimate for tensor powers. The √n factor in `HSystem.amplify`
comes from the norm of the repeated test. Centering makes its squared
norm additive under tensor powers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.H2
open CAT Budgeting Raw

variable {P : Places} {G : Rig} {A B : G}

namespace System

variable (S : System P G)

def cost (x : S.gen.pt A) : WithTop ℝ :=
  ⨆ a : Finset P × Test A, (↑(S.Q a.1 x (a.2.eval S.gen)) : WithTop ℝ)

theorem le_cost (T : Finset P) (x : S.gen.pt A) (m : Test A) :
    ↑(S.Q T x (m.eval S.gen)) ≤ S.cost x := by
  unfold cost
  refine le_ciSup (f:=fun a : Finset P × Test A => (↑(S.Q a.1 x (a.2.eval S.gen)) : WithTop ℝ)) (OrderTop.bddAbove _) (T,m)

theorem cost_le {x : S.gen.pt A} {a : WithTop ℝ}
    (h : ∀ T (m : Test A), ↑(S.Q T x (m.eval S.gen)) ≤ a) :
    S.cost x ≤ a := by
  have : Nonempty (Test A) := ⟨.zero _⟩
  exact ciSup_le fun _ => h ..

theorem cost_nonneg (x : S.gen.pt A) : 0 ≤ S.cost x := by
  simpa using S.le_cost ∅ x (.zero A)

theorem of_lt_cost {x : S.gen.pt A} {a : ℝ} (ha : ↑a < S.cost x) :
    ∃ (T : Finset P) (m : Test A), a < S.Q T x (m.eval S.gen) := by
  by_contra! h
  exact ha.not_ge (S.cost_le fun T m => WithTop.coe_le_coe.mpr (h T m))

/-- Joint approximate witnesses for pricing two pieces, on one common
finite place set that can be required to include any prescribed T. -/
theorem cost_pair {x : S.gen.pt A} {y : S.gen.pt B} {a b : ℝ}
    (ha : ↑a < S.cost x) (hb : ↑b < S.cost y) (T : Finset P) :
    ∃ U, T ⊆ U ∧ ∃ (m : Test A) (n : Test B),
      a ≤ S.Q U x (m.eval S.gen) ∧ b ≤ S.Q U y (n.eval S.gen) := by
  classical
  obtain ⟨T₁,m,hm⟩ := S.of_lt_cost ha
  obtain ⟨T₂,n,hn⟩ := S.of_lt_cost hb
  refine ⟨T ∪ (T₁ ∪ T₂), Finset.subset_union_left, m,n,
    hm.le.trans (S.Q_mono ?_ _ _), hn.le.trans (S.Q_mono ?_ _ _)⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_right.trans Finset.subset_union_right

private theorem cost_le_act (e : A ≅ B) (x : S.gen.pt A) :
    S.cost x ≤ S.cost (e ◃ x) :=
  S.cost_le fun T m => by simpa using S.le_cost T (e ◃ x) (.act e m)

theorem cost_act (e : A ≅ B) (x : S.gen.pt A) :
    S.cost (e ◃ x) = S.cost x :=
  le_antisymm (by simpa using S.cost_le_act e.symm (e ◃ x)) (S.cost_le_act ..)

@[expose] def floorCost : S.gen.Orbit → WithTop ℝ :=
  Orbit.lift _ S.cost_act

@[simp] theorem floorCost_orb (x : S.gen.pt A) :
    S.floorCost (S.gen.orb x) = S.cost x := rfl

theorem demand : Demand S.floorCost where
  nonneg := Orbit.induction fun _ x => S.cost_nonneg x
  mul := by
    refine Orbit.induction fun A x => Orbit.induction fun B y => ?_
    rw [← orb_ten, floorCost_orb, floorCost_orb, floorCost_orb]
    refine Cost.lower_add fun a b ha hb => ?_
    obtain ⟨T,_,m,n,hm,hn⟩ := S.cost_pair ha hb ∅
    apply le_trans _ (S.le_cost T (x ⊗ₛ y) (m.ten n))
    rw [Test.eval_ten,Q_ten]
    exact WithTop.coe_le_coe.mpr (add_le_add hm hn)

variable {S}

/-- Extend any admissible bounds to a maximal height below them. -/
theorem Admissible.exists_maximal {L : ∀ {A}, S.gen.pt A → ℝ → Prop}
    (H : S.Admissible L) :
    ∃ h, S.Maximal h ∧ ∀ {A} {x : S.gen.pt A} {a}, L x a → h x ≤ ↑a := by
  let D (z : S.gen.Orbit) (a : ℝ) := ∃ (A : G) (x : S.gen.pt A), S.gen.orb x = z ∧ L x a
  have b : Budget S.floorCost D := by
    refine ⟨⟨_,_,orb_unit S.gen,H.test (.zero _)⟩, ?_, ?_⟩
    · rintro _ _ _ _ ⟨_,x,rfl,hx⟩ ⟨_,y,rfl,hy⟩
      exact ⟨_,_,orb_ten x y,H.ten hx hy⟩
    · rintro _ _ ⟨_,x,rfl,hx⟩
      exact S.cost_le fun T m => WithTop.coe_le_coe.mpr (H.bound hx T m)
  obtain ⟨g,p,k⟩ := price_exists S.demand b
  refine ⟨fun x => g (S.gen.orb x), ⟨?_,?_,?_,?_,?_⟩, fun hx => k ⟨_,_,rfl,hx⟩⟩
  · intro A m
    exact le_antisymm (k (a:=0) ⟨_,_,rfl,H.test m⟩)
      ((S.cost_nonneg _).trans (p.covers (S.gen.orb _)))
  · intros; rw [orb_act]
  · intros; rw [orb_ten,p.tensor]
  · intro T A x m
    exact (S.le_cost T x m).trans (p.covers (S.gen.orb _))
  · intro A x a ha
    obtain ⟨n,z,c,hn,hc,h⟩ := p.witness ha
    induction z using Orbit.induction with
    | _ B y =>
      rw [← orb_tenPow,← orb_ten,floorCost_orb] at h
      exact ⟨n,hn,B,y,c,hc,S.of_lt_cost h⟩

end System

namespace HSystem

variable (S : HSystem P G)

@[expose] def orbHeight : S.gen.Orbit → WithTop ℝ :=
  Orbit.lift _ S.h_act

@[simp] theorem orbHeight_orb (x : S.gen.pt A) : S.orbHeight (S.gen.orb x) = S.h x := rfl

theorem cost_le_h (x : S.gen.pt A) : S.cost x ≤ S.h x :=
  S.cost_le fun T m => S.maximal.bound T x m

theorem price : Price S.floorCost S.orbHeight where
  neutral := S.h_zero _
  tensor := Orbit.induction fun _ x => Orbit.induction fun _ y => S.h_ten x y
  covers := Orbit.induction fun _ x => S.cost_le_h x
  witness {z} := by
    induction z using Orbit.induction with
    | _ A x =>
      intro a ha
      obtain ⟨k,hk,B,y,b,hy,T,m,h⟩ := S.maximal.witness (x:=x) ha
      refine ⟨k,S.gen.orb y,b,hk,hy,?_⟩
      rw [← orb_tenPow,← orb_ten,System.floorCost_orb]
      exact (WithTop.coe_lt_coe.mpr h).trans_le (S.le_cost T _ m)

/-- Amplify one strict lower witness. Center the test before repeating;
its norm is then O(√n). Demand allows a Lipschitz loss linear in this norm.
Any replacement point having finite price must thus pay the amplified bound,
up to a loss controlled by its distance to the tensor power in question.

Allowing arbitrary orbit representatives simplifies applications with
balanced tensor trees instead of the literal linear powers. -/
theorem amplify {x : S.gen.pt A} {a : ℝ} (ha : ↑a < S.h x) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) {D} (z w : S.gen.pt D),
      S.gen.orb z = S.gen.orb x ^ n →
      ∀ b : ℝ, S.h w ≤ ↑b →
      n*a ≤ b + C * Real.sqrt n * dist z w := by
  obtain ⟨k,hk,B,y,c,hy,T,m,h⟩ := S.maximal.witness ha
  let m₀ := m.shift (-vol (m.eval S.gen))
  let M := m₀.eval S.gen
  have hv : vol M = 0 := by simp [M,m₀]
  have h₀ : k*a+c ≤ S.Q T (tenPow x k ⊗ₛ y) M := by
    simpa [M,m₀] using h.le
  let W := ∑ v ∈ T, P.weight v
  have hW : 0 ≤ W := Finset.sum_nonneg fun v _ => (P.pos v).le
  refine ⟨W * (2 * dist 0 M), by positivity, ?_⟩
  intro n D z w hz b hw
  have oi : S.gen.orb (tenPow z k ⊗ₛ tenPow y n) =
      S.gen.orb (tenPow (tenPow x k ⊗ₛ y) n) := by
    simp only [orb_ten,orb_tenPow,hz,mul_pow,← pow_mul]
    rw [mul_comm n k]
  obtain ⟨e,he⟩ := orb_eq.mp oi
  let X := tenPow (tenPow x k ⊗ₛ y) n
  let Y := e ◃ (tenPow w k ⊗ₛ tenPow y n)
  have hd : dist X Y ≤ k * dist z w := by
    rw [show X = _ from he.symm]
    unfold Y
    rw [Device.dist_act, Device.dist_ten_right]
    exact dist_tenPow_le ..
  have hM : dist 0 (tenPow M n) = Real.sqrt n * dist 0 M := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [norm_sq_tenPow_factor hv,mul_pow,Real.sq_sqrt (by positivity)]
  have ht := S.Q_diff T X Y (tenPow M n)
  rw [hM] at ht
  have lo : n*(k*a+c) ≤ S.Q T X (tenPow M n) := by
    unfold X
    rw [System.Q_tenPow]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have hi : S.Q T Y (tenPow M n) ≤ k*b+n*c := by
    unfold M
    rw [← Test.eval_pow, ← WithTop.coe_le_coe]
    refine (S.maximal.bound ..).trans ?_
    unfold Y
    rw [h_act,h_ten,h_tenPow,h_tenPow]
    simpa only [Cost.smul_coe,NNReal.coe_natCast,WithTop.coe_add] using
      add_le_add (Cost.smul_le hw (k:ℝ≥0)) (Cost.smul_le hy (n:ℝ≥0))
  have err := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ W * 2 * Real.sqrt n * dist 0 M by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < (k:ℝ) by positivity)).mp
  linarith only [err,lo,hi,ht]

open _root_.Filter Filter Topology

theorem lsc_h (A : G) : LowerSemicontinuous (fun x : S.gen.pt A => S.h x) := by
  intro x b hb
  change b < S.h x at hb
  obtain ⟨r,rfl,_⟩ := WithTop.lt_iff_exists_coe.mp hb
  obtain ⟨a,ra,ha⟩ := Cost.between hb
  rw [WithTop.coe_lt_coe] at ra
  obtain ⟨C,_,h⟩ := S.amplify ha
  have lim : Tendsto (fun w => r + C * dist x w) (𝓝 x) (𝓝 r) := by
    have hc : Continuous (fun w => r + C * dist x w) := by fun_prop
    simpa using hc.tendsto x
  filter_upwards [(tendsto_order.mp lim).2 a ra] with w hw
  by_contra! bad
  exact hw.not_ge (by simpa using h 1 x w (pow_one _).symm r bad)

/-- Balance plus amplification: direct sum upper bound in the equal-array
case, without any grade inequalities. -/
theorem h_double_le (s : SumFrame A A B) (x y : S.gen.pt A) :
    S.h s⟬x,y⟭ ≤ shareN A A • S.h x + shareN A A • S.h y := by
  refine Cost.upper_lin (shareN_ne A A) (shareN_ne A A) fun a b ha hb =>
    Cost.lower fun c hc => ?_
  obtain ⟨L,_,gap⟩ := S.amplify hc
  rw [coe_shareN,share_self,WithTop.coe_le_coe, ← sub_nonpos]
  refine balance_gap (C:=dist x y ^ 2) (L:=L) fun n => ?_
  obtain ⟨E,_,m,e,d⟩ := balance s (sq_nonneg _) (thin_factor x y) n
  refine ⟨_,d,?_⟩
  have h := gap (2*n) (tenPow s⟬x,y⟭ _)
    (e ◃ ((tenPow x n ⊗ₛ tenPow y n) ⊗ₛ m.eval S.gen))
    (orb_tenPow ..) (n*a+n*b) (by
      rw [h_act,h_ten,h_ten,h_tenPow,h_tenPow,h_test,ha,hb,Cost.smul_coe,Cost.smul_coe,
        NNReal.coe_natCast, ← WithTop.coe_add, add_zero])
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]

end HSystem
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
