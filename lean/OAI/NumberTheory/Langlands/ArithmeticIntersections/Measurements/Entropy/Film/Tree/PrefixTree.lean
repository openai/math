module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Code
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Resolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Power
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix encoding

A p-ary tree: each group of p inputs is combined by summing powered signals times powers
of a uniformizer (`../Power.lean`). Each height j shrinks the tag band slightly, and has
a larger precision parameter g+j. A linear potential in g+j pays the width excess.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

namespace Tree

open Real (exp)
open Power

variable {O : Type} [CommRing O]

private lemma one_exp : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]

private lemma ten_exp : 24 ≤ exp 10 := by
  rw [show (10:ℝ) = 5+5 by norm_num, Real.exp_add]
  nlinarith [Real.add_one_le_exp (5:ℝ)]

private lemma margin {g : ℝ} (hg : 100 ≤ g) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 3) :
    let small := exp (-(g+10))
    let lo := exp (-g)
    let hi := exp (-(g+1))
    small < 1/p ∧ p*small ≤ lo/2 ∧
    ∀ f : ℝ, |f-1/p| ≤ small →
      exp (hi-lo) ≤ p*f ∧ p*f ≤ exp (lo-hi) := by
  intro small lo hi
  have scale (u : ℝ) : exp (-(g+u)) * exp u = lo := by
    rw [← Real.exp_add, show -(g+u)+u = -g by ring]
  have hs : 0 < small := Real.exp_pos _
  have h1 : 24*small ≤ lo := by
    rw [mul_comm, ← scale 10]
    exact mul_le_mul_of_nonneg_left ten_exp hs.le
  have h2 : hi*2 ≤ lo := by
    rw [← scale 1]
    exact mul_le_mul_of_nonneg_left one_exp (Real.exp_pos _).le
  have h3 : lo ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : p*small ≤ lo/8 := by
    linarith [mul_le_mul_of_nonneg_right hp' hs.le]
  refine ⟨(lt_div_iff₀ hp).mpr (by linarith), by linarith, ?_⟩
  intro f hf
  have dev : |p*f-1| ≤ lo/8 := by
    rw [show p*f-1=p*(f-1/p) by rw [mul_sub, mul_one_div_cancel hp.ne'], abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hf hp.le).trans h4

  obtain ⟨l,u⟩ := abs_le.mp dev
  have hr := Real.add_one_le_exp (lo-hi)
  refine ⟨?_, by linarith⟩
  rw [← neg_sub, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have hprod : (1-lo/8)*(1+lo/2) ≤ _ :=
    mul_le_mul (show 1-lo/8 ≤ p*f by linarith)
      (show 1+lo/2 ≤ exp (lo-hi) by linarith)
      (by linarith) (by linarith)
  refine le_trans ?_ hprod
  nlinarith

private lemma ppos (P : Params O) : (2:ℝ) ≤ P.p := by
  rcases P.two_three with h|h <;> rw [h] <;> norm_num

private lemma pmax (P : Params O) : (P.p:ℝ) ≤ 3 := by
  rcases P.two_three with h|h <;> rw [h] <;> norm_num

variable {P : Params O} {Ω : Type}

private lemma next_tag {r : ℕ} {a b g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 100 ≤ g)
    {t : Test P Ω} {x y}
    (hx : t.Low r a b g x)
    (act : Action t (exp (-(g+10))) x y) (good : t.Good y) :
    t.Low (P.p*r) a b (g+1) y := by
  have hp : 0 < (P.p:ℝ) := by linarith [ppos P]
  obtain ⟨hs,_,h⟩ := margin hg hp (pmax P)
  refine ⟨good, act.tagged hx.2 hs ?_⟩
  intro f v hf hl hr
  obtain ⟨l,u⟩ := h f hf
  have fp : 0 < f := pos_of_mul_pos_right ((Real.exp_pos _).trans_le l) hp.le
  rw [Nat.cast_mul] at hl hr
  let lo := exp (-g)
  let hi := exp (-(g+1))
  constructor
  · calc
      _ = (r*a*exp (-hi)) * exp (hi-lo) := by
        rw [mul_assoc (r*a) _ (exp (hi-lo)), ← Real.exp_add,
          show -hi+(hi-lo) = -lo by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
      _ = f * ((P.p:ℝ)*r*a*exp (-hi)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hl fp
  · calc
      _ < f * ((P.p:ℝ)*r*b*exp hi) := mul_lt_mul_of_pos_left hr fp
      _ = (r*b*exp hi) * (P.p*f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u (by positivity)
      _ = _ := by
        change r*b*exp hi * exp (lo-hi) = _
        rw [mul_assoc (r*b), ← Real.exp_add, show hi+(lo-hi) = lo by ring]

private lemma coefficients (P : Params O) : ∃ F : ℝ, 1 ≤ F ∧ P.box.factor ≤ exp F ∧
    ∀ i : Fin P.p, P.box.Small (P.uu ^ i.val) (exp F) := by
  let s (i : Fin P.p) := P.box.size (P.uu^i.val)
  let F := P.box.factor + ∑ i, s i
  have le : F ≤ exp F := by linarith [Real.add_one_le_exp F]
  have hs (i) : 0 ≤ s i := (P.box.small_size _).nonneg
  have hf := P.box.one_le_factor
  have hf' : P.box.factor ≤ F := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hs _)
  refine ⟨F, hf.trans hf', hf'.trans le, fun i => (P.box.small_size _).mono ?_⟩
  exact (Finset.single_le_sum (f := s) (fun _ _ => hs _) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_left (by linarith : 0 ≤ P.box.factor)).trans le)

private lemma single {R : Rig P Ω} {C G F} (hF : 1 ≤ F) (hf : P.box.factor ≤ exp F)
    {K : Lens} (hc : IsCenter P K (exp (-G))) (hi : Implements R C G K)
    {w x} (hx : P.box.Bound x (exp w)) :
    Build R.machine (exp (-G))
      (fun y => P.box.Bound y (exp (P.p*w+C*G+F)))
      (fun y t Q =>
        t.Good x →
        t.Good y ∧ Action t (exp (-G)) x y ∧ (t.Quiet x → t.Quiet y ∧ Q)) := by

  have : ∃ c, P.box.Bound (last P x) (exp c) ∧ w+w+c ≤ P.p*w+F := by
    rcases P.two_three with hp|hp
    · rw [last, ite_eq_left hp, hp]
      refine ⟨F, .const (P.box.small_one.mono hf), ?_⟩
      push_cast; linarith
    · rw [last, ite_eq_right (by omega), hp]
      refine ⟨w, hx, ?_⟩
      push_cast; linarith
  obtain ⟨c,hc',le⟩ := this
  refine Build.map (hi le_rfl hx hx hc') le_rfl ?_
  intro y hy
  refine ⟨y, hy.exp_mono (by linarith), ?_⟩
  intro t Q post h
  have hl : t.Good (last P x) := by
    unfold last; split
    · exact .const 1
    · exact h
  obtain ⟨good,disp,q⟩ := post h h hl
  refine ⟨good, action hc h disp, fun hq => q hq hq ?_⟩
  unfold last; split
  · exact .const 1
  · exact hq

private def Step (P : Params O) (C : ℝ) : Prop :=
  ∀ {r : ℕ} {a b g : ℝ}, 0 < a → 0 < b → 100 ≤ g →
  ∀ {Ω : Type} (R : Rig P Ω)
    {w} {x : Fin P.p → Ω → O}, (∀ i, P.box.Bound (x i) (exp w)) →
    Build R.machine (exp (-g)/2)
      (fun y => P.box.Bound y (exp (P.p*w+C*g)))
      (fun y t Q =>
        (∀ i, t.Low r a b g (x i)) →
        t.Low (P.p*r) a b (g+1) y ∧
        (∀ n, t.level.At (P.p*n) (t.ev y) → ∀ i, t.level.At n (t.ev (x i))) ∧
        ((∀ i, t.Quiet (x i)) → t.Quiet y ∧ Q))

private lemma step (res : Resolution) (P : Params O) : ∃ C : ℝ, 1 ≤ C ∧ Step P C := by
  obtain ⟨C,hC,res'⟩ := res P
  obtain ⟨F,hF,hf,hu⟩ := coefficients P
  refine ⟨2*C+F, by linarith, ?_⟩
  intro r a b g ha hb hg Ω R w x hx
  obtain ⟨K,hc,hi⟩ := (res' (g := g+10) (by linarith) R).1
  obtain ⟨hs,hcost,_⟩ := margin hg (by linarith [ppos P]) (pmax P)
  refine (Build.parallel (fun i => single hF hf hc hi (hx i))).map ?_ ?_
  · simpa using hcost
  intro y hy
  refine ⟨join P y, ?_, ?_⟩

  · have term (i : Fin P.p) : P.box.Bound (digit P i.val (y i))
          (exp (F + (P.p*w+C*(g+10)+F) + F)) :=
      Frame.Bound.mul_exp hf (.const (hu i)) (hy i)
    refine (Frame.Bound.sum_same (s := Finset.univ) (fun i _ => term i)).mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have hn : (P.p:ℝ) ≤ exp 2 := by linarith [pmax P, Real.add_one_le_exp 2]
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  · rintro t Q ⟨q,hq,fin⟩ low
    have h (i) := hq i (low i).1
    have act (i) := (h i).2.1
    refine ⟨⟨?_,?_⟩, fun _ => unpack act hs, ?_⟩
    · exact Test.Good.sum fun i _ => Test.Good.mul (.const _) (h i).1
    · exact join_tag (fun i => (next_tag ha hb hg (low i) (act i) (h i).1).2)
    · intro quiet
      have q' (i) := (h i).2.2 (quiet i)
      refine ⟨?_, fin (fun i => (q' i).2)⟩
      exact Test.Quiet.sum fun i _ => Test.Quiet.mul (.const _) (q' i).1

private lemma tree {C : ℝ} (hC : 1 ≤ C) (node : Step P C)
    {r : ℕ} {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 100 ≤ g)
    (R : Rig P Ω) (w : ℝ) (j : ℕ) :
    let L := P.p^j
    ∀ x : Fin L → Ω → O, (∀ i, P.box.Bound (x i) (exp w)) →
    Build R.machine ((L-1:ℝ)*exp (-g)/2)
      (fun y => P.box.Bound y (exp (L*(w+2*C*g) - 2*C*(g+j))))
      (fun y t Q =>
        (∀ i, t.Low r a b g (x i)) →
        t.Low (L*r) a b (g+j) y ∧
        (∀ n, t.level.At (L*n) (t.ev y) → ∀ i, t.level.At n (t.ev (x i))) ∧
        ((∀ i, t.Quiet (x i)) → t.Quiet y ∧ Q)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_mul, add_sub_cancel_right]
    intro x hx
    refine Build.ret (by simp) (x 0) (hx _) ?_
    intro t low
    refine ⟨low _, ?_, fun h => ⟨h _, trivial⟩⟩
    intro n h i
    simpa only [Subsingleton.elim i 0]
  | succ j ih =>
    rw [Nat.pow_succ']
    let L := P.p^j
    dsimp only
    intro x hx
    let f (i : Fin P.p) (k : Fin L) := finProdFinEquiv (i,k)
    refine (Build.parallel (fun i => ih (fun k => x (f i k)) (fun _ => hx _))).cut ?_

    intro y hy
    refine (node (r := L*r) ha hb (g := g+j) (by linarith) R hy).map ?_ ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      have le : exp (-(g+j)) ≤ exp (-g) := Real.exp_le_exp.mpr (by linarith)
      linarith [mul_le_mul_of_nonneg_right (ppos P) (Real.exp_pos (-g)).le]
    intro z hz
    refine ⟨z,hz.exp_mono ?_,?_⟩
    · rw [Nat.cast_succ, Nat.cast_mul]
      have h₁ : 100 ≤ g+j := by linarith
      have h₂ : 0 ≤ C*(g+j) := mul_nonneg (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_right (ppos P) h₂,
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C by linarith)]
    · rintro t Q post A ⟨q,hq,fin⟩ low
      have sub (i) := hq i (fun _ => low _)
      obtain ⟨l,deep,quiet⟩ := post fun i => (sub i).1
      rw [Nat.cast_succ, ← add_assoc, Nat.mul_assoc P.p _ r]
      refine ⟨l,?_,?_⟩
      · intro n h j
        rw [Nat.mul_assoc] at h
        obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
        exact (sub i).2.1 n (deep _ h i) k
      · intro h
        have s (i) := (sub i).2.2 (fun _ => h _)
        obtain ⟨qz,tq⟩ := quiet fun i => (s i).1
        exact ⟨qz,fin fun i => (s i).2,tq⟩

theorem encode (res : Resolution) : Prefix := by
  intro O _ P
  obtain ⟨C,hC,node⟩ := step res P
  refine ⟨2*C, by linarith, ?_⟩
  intro g hg j L r hr a b ha hb n Ω R x hx
  let w := Real.log ((P.p:ℝ)^n)
  have ww : exp w = (P.p:ℝ)^n := Real.exp_log (pow_pos (by linarith [ppos P]) n)
  have bound (i) : P.box.Bound (x i) (exp w) := by
    intro v k
    rw [ww]
    obtain ⟨hn,hu⟩ := hx i v k
    rw [abs_of_nonneg (by exact_mod_cast hn)]
    exact_mod_cast hu.le
  refine (tree (r := r) hC node ha hb hg R w j x bound).map ?_ ?_
  · change (L-1:ℝ)*_/_ ≤ _
    linarith [Real.exp_pos (-g)]
  intro y hy
  refine ⟨y,hy.mono ?_,?_⟩
  · change exp (L * _ - _) ≤ _
    rw [mul_comm L n, pow_mul, ← ww, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [show 0 ≤ 2*C*(g+j) from mul_nonneg (by linarith) (by linarith)]

  · intro t Q post low
    obtain ⟨⟨good,tag⟩,deep,quiet⟩ := post low
    refine ⟨good,tag.shrink ?_ ?_, ?_, quiet⟩
    · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Real.exp_pos _).le))
    · exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (Real.exp_pos _).le)
    · intro h i
      rw [Test.Deep, Nat.mul_left_comm] at h
      exact t.digits n (hx i) (deep (P.e*n) h i)

end Tree

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
