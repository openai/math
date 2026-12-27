module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


set_option autoImplicit false
noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Ramp
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Lv P3.Paired Filter
open scoped Topology

abbrev idx (n : ℤ) : ℝ := n

-- Defeq LinearSchedule in disk specification
def Script (m : ℕ) (s : ℤ → ℝ) : Prop :=
  (∀ i, 0 < s i ∧ s i ≤ 1 / (2 + |idx i|)^m) ∧
    (∀ i, s i / 2 ≤ s (i+1) ∧ s i / 2 ≤ s (i+1+1))

-- The following lemma is from the module `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Linear`.
lemma schedules (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, Script m (fun i => 1 / (N + |(i : ℝ)|)^m) := by
  have hf : Tendsto (fun t : ℝ => (1 + 2/t)^m) atTop (𝓝 ((1 + 0)^m)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow _
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    (hf.eventually (ge_mem_nhds (show (1+(0:ℝ))^m < 2 by norm_num)))
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop 2] with N hN hN₂
  constructor
  · intro i
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) _)⟩
  intro i
  have aux (j : ℤ) (hj : |(j:ℝ)| ≤ |(i:ℝ)| + 2) :
      1 / (N + |(i:ℝ)|)^m / 2 ≤ 1 / (N + |(j:ℝ)|)^m := by
    have hn : 0 < N + |(i:ℝ)| := by positivity
    have h : (1 + 2 / (N + |(i:ℝ)|))^m ≤ 2 := hr _ (hN.trans (le_add_of_nonneg_right (abs_nonneg (i:ℝ))))
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (show N + |(j:ℝ)| ≤ N + |(i:ℝ)| + 2 by linarith) m) ?_
    rw [← div_le_iff₀' (by positivity), ← div_pow, add_div (N + _) 2,
      div_self hn.ne']
    exact h
  constructor
  · apply aux
    push_cast
    linarith [abs_add_le (i:ℝ) 1, abs_one (α := ℝ)]
  · apply aux
    push_cast
    rw [add_assoc]
    exact (abs_add_le _ _).trans (by norm_num)

inductive Tier
  | low | base | high
deriving DecidableEq

open Tier

instance : Finite Tier := by
  exact (Finset.finite_toSet {low,base,high}).subset
    (show Set.univ ⊆ _ from fun x _ => by cases x <;> simp) |>.to_subtype |>.of_surjective
      Subtype.val (fun x => ⟨⟨x,trivial⟩,rfl⟩)

inductive Plan
  | unit
  | lin (s : ℤ → Speed)

namespace Plan

def exponent : Plan → Power
  | unit => half
  | lin _ => linear

def slope : Plan → ℤ → Speed
  | unit => fun _ => ⟨1,zero_lt_one⟩
  | lin s => s

variable (p : Plan)

def rate : Tier → ℤ → Speed
  | low => fun n => ⟨(p.slope n).1 / 2, half_pos (p.slope n).pos⟩
  | base => p.slope
  | high => fun n => ⟨(p.slope n).1 * 2, mul_pos (p.slope n).pos (by norm_num)⟩

abbrev rad (k : Tier) (n : ℤ) (X : Shape) (x : X.ι) :=
  geo p.exponent (p.rate k n) (X.d x)

lemma lt₁ (n) : p.rate low n < p.rate base n :=
  half_lt_self (p.slope n).pos

lemma lt₂ (n) : p.rate base n < p.rate high n :=
  lt_mul_of_one_lt_right (p.slope n).pos (show (1:ℝ)<2 by norm_num)

lemma bounds (k : Tier) (n) :
    p.rate low n ≤ p.rate k n ∧ p.rate k n ≤ p.rate high n := by
  have := p.lt₁ n
  have := p.lt₂ n
  cases k <;> constructor <;> order

end Plan

def Written (m : ℕ) (s : ℤ → Speed) : Prop :=
  Script m (fun i => s i) ∧ Poly idx (fun i => (s i : ℝ)⁻¹)

def choices : Filter Plan where
  sets := {S | .unit ∈ S ∧ ∀ᶠ m in atTop, ∀ s, Written m s → .lin s ∈ S}
  univ_sets := ⟨trivial, .of_forall (fun _ _ _ => trivial)⟩
  sets_of_superset := fun h k => ⟨k h.1, h.2.mono fun _ a _ w => k (a _ w)⟩
  inter_sets := fun h k => ⟨⟨h.1,k.1⟩, (h.2.and k.2).mono fun _ a _ w => ⟨a.1 _ w,a.2 _ w⟩⟩

lemma eventually_iff {P : Plan → Prop} :
    (∀ᶠ p in choices, P p) ↔ P .unit ∧ ∀ᶠ m in atTop, ∀ s, Written m s → P (.lin s) :=
  Iff.rfl

lemma choose_scripts {P : Plan → Prop} (h : ∀ᶠ p in choices, P p) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      ∃ s : ℤ → Speed, (∀ i, (s i).1 = 1 / (N + |idx i|)^m) ∧
        Written m s ∧ P (.lin s) := by
  filter_upwards [(eventually_iff.mp h).2] with m hm
  filter_upwards [schedules m] with N hN
  let s i : Speed := ⟨_,(hN.1 i).1⟩
  have w : Written m s := by
    refine ⟨hN,?_⟩
    simp [s]
    growth_bound
  exact ⟨s,fun _ => rfl,w,hm _ w⟩

lemma budget {f : ℤ → ℝ} (hf : Poly idx f) :
    ∀ᶠ m : ℕ in atTop, ∀ s, Written m s → ∀ n, (s n : ℝ) * f n ≤ 1 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨k,hk⟩ := p.power
  filter_upwards [eventually_ge_atTop k] with m hm s hs n
  have h : f n ≤ (2 + |idx n|)^m :=
    (le_abs_self _).trans <| (hp n).trans <| (hk _ (abs_nonneg _)).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg (idx n)]) hm)
  exact (mul_le_mul_of_nonneg_left h (s n).pos.le).trans
    ((le_div_iff₀ (by positivity)).mp (hs.1.1 n).2)

def Plan.loss (p : Plan) (n : ℤ) : ℝ := (p.slope n).1 / 16
lemma Plan.loss_pos (p : Plan) (n : ℤ) : 0 < p.loss n :=
  div_pos (p.slope n).pos (by norm_num)

lemma loss_poly : ∀ᶠ p in choices, Poly idx (fun n => (p.loss n)⁻¹) := by
  refine eventually_iff.mpr ⟨.const _ (1/16)⁻¹, .of_forall fun m s hs => ?_⟩
  simpa [Plan.loss, Plan.slope, div_eq_mul_inv] using (Poly.const _ 16).mul hs.2

/-- Delay five can target all tiers, even high → low;
delay zero (for a projector) gets a straight doubling of rate. -/
def Path (a : ℝ) (t : Tag) (i j : Tier) : Prop :=
  a = 5 ∨ (a = 0 ∧ t = .p ∧ (i = low ∧ j = base ∨ i = base ∧ j = high))

structure Room (p : Plan) (i j : Tier) (n m : ℤ) (l : Label) : Prop where
  fits : Fits p.exponent (p.rate i n) (p.rate j m) l
  gap (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    l.phi x y ≤ 2*l.K - p.loss n * (√|(x:ℝ)| + √|(y:ℝ)|)
      - geo p.exponent (p.rate i n) x + geo p.exponent (p.rate j m) y

variable {a : ℝ} {t : Tag} {i j : Tier}

private lemma exp₀ : Real.exp (-5/2) ≤ 1 / 8 := by
  rw [neg_div, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (5:ℝ)/2 = ((10:ℕ):ℝ) * (1/4) by norm_num, Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/4)) _)

open Plan

private lemma unit_room (path : Path a t i j) (n : ℤ) (l : Label) (ha : a ≤ l.a) :
    Room .unit i j n (t.dst n) l := by
  let u := unit.rate i n
  let v := unit.rate j (t.dst n)
  have hu : (u : ℝ) ≤ 2 := by
    rw [← one_mul (2:ℝ)]
    exact (unit.bounds i n).2
  have hv : 1/2 ≤ (v : ℝ) := (unit.bounds j _).1
  let c := unit.loss n
  have hc : c = 1/16 := rfl
  have hu' := u.pos
  have h : ((u : ℝ)+c)*Real.exp (-l.a/2) ≤ (v : ℝ) - c := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -l.a/2 ≤ -a/2 by linarith)) (by linarith))
    rcases path with rfl|⟨rfl,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact (mul_le_mul_of_nonneg_left exp₀ (by linarith)).trans (by linarith)
    · norm_num [u,v,rate,slope,hc]
    · norm_num [u,v,rate,slope,hc]
  constructor
  · apply fits_half.mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (u : ℝ) ≤ u + c by linarith) (Real.exp_pos _).le)
      (h.trans_lt (sub_lt_self _ (by linarith)))
  intro x y hx hy
  simp only [exponent, geo_half]
  refine (Label.level_nonneg (by positivity) (by positivity)
    (unit.loss_pos n).le h).trans ?_
  gcongr
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ l.pos.le
  nlinarith

private lemma root_bound {x : ℤ} (h : 0 ≤ x) : √|(x:ℝ)| ≤ (x : ℝ) := by
  have : 0 ≤ (x:ℝ) := by positivity
  rw [abs_of_nonneg this, Real.sqrt_le_iff]
  rcases h.eq_or_lt with h|h
  · rw [← h]
    norm_num
  · exact ⟨this, le_self_pow₀ (by exact_mod_cast show (1:ℤ) ≤ x by omega) (by omega)⟩

private lemma lin_gap (u v c : ℝ) (l : Label)
    (hu : 0 < u) (hc : 0 < c)
    (hk : (u+c)*l.K ≤ 1)
    (hh : (u+c)*Real.exp (-l.a) ≤ v-c)
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    l.phi x y ≤ 2*l.K - c*(√|(x:ℝ)| + √|(y:ℝ)|) - u*x + v*y := by
  have hy' : 0 ≤ (y:ℝ) := by positivity
  have h : (u+c)*((x:ℝ) - Real.exp (-l.a)*y) ≤ -l.phi x y := by
    rw [Label.phi, Label.s_of_nonneg l hy', neg_neg, le_div_iff₀ l.pos, mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0)
      (mul_nonneg (by positivity) l.pos.le)).trans
      (mul_le_of_le_one_left (le_max_right ..) hk)
  linarith only [h, mul_le_mul_of_nonneg_right hh hy',
    mul_le_mul_of_nonneg_left (root_bound hx) hc.le,
    mul_le_mul_of_nonneg_left (root_bound hy) hc.le,l.pos]

private lemma near {m} {s} (w : Written m s) (t : Tag) (n : ℤ) :
    (s n).1 / 2 ≤ (s (t.dst n)).1 := by
  cases t
  · exact (w.1.2 n).1
  · exact (w.1.2 n).2
  · exact (w.1.2 n).1
  · exact (half_lt_self (s n).pos).le

lemma room (path : Path a t i j) {l : ℤ → Label}
    (ha : ∀ n, a ≤ (l n).a) (hk : Poly idx (fun n => (l n).K)) :
    ∀ᶠ p in choices, ∀ n, Room p i j n (t.dst n) (l n) := by
  refine eventually_iff.mpr ⟨fun n => unit_room path n _ (ha n), ?_⟩
  filter_upwards [budget ((Poly.const _ 4).mul hk)] with m hm s w n
  let u := ((lin s).rate i n).1
  let v := ((lin s).rate j (t.dst n)).1
  let c := (s n).1 / 16
  have hu : 0 < u := Speed.pos _
  have hn := (s n).pos
  have hc : 0 < c := div_pos hn (by norm_num)
  have huc : u ≤ (s n).1 * 2 := ((lin s).bounds i n).2
  have hv : (s (t.dst n)).1 / 2 ≤ v := ((lin s).bounds j _).1
  have hK : (u+c)*(l n).K ≤ 1 := by
    have : u+c ≤ (s n).1 * 4 := by dsimp [c]; linarith
    apply (mul_le_mul_of_nonneg_right this (l n).pos.le).trans
    rw [mul_assoc]
    exact hm _ w n
  have hh : (u+c)*Real.exp (-(l n).a) ≤ v-c := by
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (ha n))) (by positivity)).trans
    rcases path with rfl|⟨rfl,rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · have e : Real.exp (-5) ≤ (1/8)*(1/8) := by
        rw [show (-5:ℝ) = -5/2 + -5/2 by norm_num, Real.exp_add]
        exact mul_self_le_mul_self (Real.exp_pos _).le exp₀
      apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
      dsimp [c]
      linarith [near w t n]
    · simp [u,v,c,rate,slope]
      linarith
    · simp [u,v,c,rate,slope]
      linarith
  have h : u < u+c := lt_add_of_pos_right _ hc
  constructor
  · exact fits_linear.mpr
      ⟨(mul_lt_mul_of_pos_right h (Real.exp_pos _)).trans_le
        (hh.trans (sub_le_self _ hc.le)),
       (mul_lt_mul_of_pos_right h (l n).pos).trans_le hK⟩
  intro x y hx hy
  rw [exponent, geo_linear _ (by positivity), geo_linear _ (by positivity)]
  exact lin_gap _ _ _ _ hu hc hK hh x y hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Ramp
