module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Wire.Wire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry

/-! # Energy templates

Assume the squared-cost inequality on allowed metrics.
Think of whitening the demand costs (wire lengths) by multiplying them by
the square roots of the weights p; correspondingly measure demand widths
divided by those square roots. The inequality then says the demand cost
vector in ℓ² never exceeds the ℓ² norm of the supply costs times √J.

We make *one menu*: all integral supply widths of Euclidean norm ≤ B
minus a constant allowance for rounding and selectors. By Cauchy-Schwarz,
choosing menu widths in the direction of the supply costs, we get a
linear price comparison to each demand in an appropriate ball.
Use the templates theorem (there are only finitely many integral demands
in this ball). To get arbitrary demand w we choose a multiplicity n
and integral demand ceil(w/n) in the ball. The supply energy, except for
correction terms, is now ≤ (nB)^2 including selector overhead; we choose B,
then n, so that this is small enough. No constraint is needed on the
relative sizes of demand components. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace MomentImpl

open Filter Wire

section

variable {D : Type} [Fintype D]

def N (x : D → ℝ) := √(∑ i, x i ^ 2)

theorem nonneg (x : D → ℝ) : 0 ≤ N x := Real.sqrt_nonneg _

theorem sq (x : D → ℝ) : N x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cs (x y : D → ℝ) : ∑ i, x i*y i ≤ N x * N y :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable {x : D → ℝ} {B : ℝ}

theorem coord (x : D → ℝ) (i : D) : x i ≤ N x := by
  have h : x i ^ 2 ≤ N x ^ 2 := by
    rw [sq]
    exact Finset.single_le_sum (f:=fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,nonneg x]

theorem dual (hx : ∀ i, 0 ≤ x i) (hB : 0 ≤ B) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ N y ≤ B ∧ ∑ i, y i * x i = B * N x := by
  let r := B / N x
  have hr : 0 ≤ r := div_nonneg hB (nonneg x)
  refine ⟨fun i => r * x i, fun i => mul_nonneg hr (hx i), ?_, ?_⟩
  · rw [← sq_le_sq₀ (nonneg _) hB,sq]
    simp_rw [mul_pow, ← Finset.mul_sum, ← sq, ← mul_pow]
    by_cases h : N x = 0
    · simpa [h] using sq_nonneg B
    · rw [show r * N x = B from div_mul_cancel₀ B h]
  · simp_rw [mul_assoc, ← pow_two, ← Finset.mul_sum, ← sq]
    by_cases h : N x = 0
    · simp [h]
    · rw [pow_two, ← mul_assoc, show r * N x = B from div_mul_cancel₀ B h]

theorem bound (hx : ∀ i, 0 ≤ x i)
    (h : ∀ y, (∀ i, 0 ≤ y i) → N y ≤ 1 → ∑ i, x i * y i ≤ B) : N x ≤ B := by
  obtain ⟨y,hy,le,e⟩ := dual hx zero_le_one
  rw [← one_mul (N x), ← e]
  simpa [mul_comm] using h y hy le

theorem test (x : D → ℝ) {y} (hy : N y ≤ 1) : ∑ i, x i * y i ≤ N x :=
  (cs x y).trans (mul_le_of_le_one_right (nonneg x) hy)

theorem add_bd (hx : ∀ i, 0 ≤ x i) {a b : D → ℝ} (h : ∀ i, x i ≤ a i + b i) :
    N x ≤ N a + N b := by
  apply bound hx
  intro y hy ny
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hy i)) ?_
  simp_rw [add_mul,Finset.sum_add_distrib]
  exact add_le_add (test a ny) (test b ny)

theorem scale (x : D → ℝ) {r : ℝ} (hr : 0 ≤ r) : N (fun i => r*x i) = r*N x := by
  rw [← sq_eq_sq₀ (nonneg _) (mul_nonneg hr (nonneg x)),sq,mul_pow,sq]
  simp_rw [mul_pow,← Finset.mul_sum]

theorem finite_of_bound (q : (D → ℕ) → Prop)
    (h : ∀ i, ∃ C : ℝ, ∀ v, q v → (v i:ℝ) ≤ C) :
    Finite {v // q v} := by
  choose C hC using h
  let f (v : {v // q v}) i : Fin (⌈C i⌉₊+1) := ⟨v.val i, Nat.lt_succ_of_le (by
    exact_mod_cast (hC i _ v.property).trans (Nat.le_ceil _))⟩
  exact Finite.of_injective f fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

def A (p : D → ℝ) (w : D → ℕ) : ℝ := N (fun i => w i / √(p i))
def unit (p : D → ℝ) := A p (fun _ => 1)

theorem unit_pos (p : D → ℝ) : 0 ≤ unit p := nonneg _

variable {p : D → ℝ} (hp : ∀ i, 0 < p i)
include hp

theorem sq_A (w) : A p w ^ 2 = ∑ i, (w i : ℝ)^2 / p i := by
  rw [A,sq]
  exact Finset.sum_congr rfl fun i _ => by rw [div_pow,Real.sq_sqrt (hp i).le]

theorem finite (L : ℝ) : Finite {w // A p w ≤ L} := by
  apply finite_of_bound
  intro i
  refine ⟨L * √(p i), fun v hv => ?_⟩
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr (hp i))]
  exact (coord _ i).trans hv

omit hp

theorem A_le (w) : A p w ≤ (∑ i, (w i : ℝ)) * unit p := by
  unfold unit A
  simp only [Nat.cast_one]
  apply bound (fun i => div_nonneg (by positivity) (Real.sqrt_nonneg _))
  intro y hy ny
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans (mul_le_of_le_one_right (by positivity) ((coord y i).trans ny))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (coord (fun i => 1 / √(p i)) i) (by positivity)

/-- Choose multiplicity n and coarse demand widths v. -/
theorem round (p : D → ℝ) {L : ℝ} (hL : 0 < L) (hu : unit p ≤ L)
    {m : ℕ} (hm : L ≤ m) (w : D → ℕ) :
    ∃ n, m ≤ n ∧ n ≤ m + ∑ i, w i ∧
      (n = m ∨ n * L ≤ A p w) ∧
      ∃ v : D → ℕ, (∀ i, w i ≤ n * v i) ∧ A p v ≤ L + 1 + unit p := by
  let k := ⌊A p w / L⌋₊
  let n := max m k
  have mn : m ≤ n := le_max_left ..
  have ln : L ≤ n := hm.trans (by exact_mod_cast mn)
  have np : 0 < (n:ℝ) := hL.trans_le ln
  have h : k * L ≤ A p w := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (nonneg _) hL.le))
  have k_le : k ≤ ∑ i, w i := by
    have t : (k:ℝ) ≤ ∑ i, (w i : ℝ) :=
      le_of_mul_le_mul_right (h.trans ((A_le w).trans
        (mul_le_mul_of_nonneg_left hu (by positivity)))) hL
    exact_mod_cast t
  let v i := ⌈(w i:ℝ) / n⌉₊
  refine ⟨n,mn,by omega,?_,v,?_,?_⟩
  · rcases max_choice m k with e | e
    · exact .inl e
    · exact .inr (by simpa [n,e])
  · intro i
    exact_mod_cast (div_le_iff₀' np).mp (Nat.le_ceil ((w i:ℝ)/n))
  · have small : (n:ℝ)⁻¹ * A p w ≤ L+1 := by
      rw [inv_mul_le_iff₀ np]
      have t := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (A p w/L))
      have kn : (k:ℝ) ≤ n := by exact_mod_cast le_max_right m k
      change A p w < (k + 1:ℝ)*L at t
      linarith only [t, ln, mul_le_mul_of_nonneg_right kn hL.le]
    apply le_trans _ (add_le_add small (le_refl (unit p)))
    unfold unit A
    rw [← scale _ (inv_nonneg.mpr np.le)]
    apply add_bd (fun _ => by positivity)
    intro i
    rw [← mul_div_assoc,← add_div,inv_mul_eq_div,Nat.cast_one]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (Real.sqrt_nonneg _)

include hp

/-- Price of a demand v using its whitened width norm. -/
theorem pay (x : D → ℝ) (v : D → ℕ) :
    ∑ i, v i*x i ≤ A p v * N (fun i => √(p i)*x i) := by
  apply le_trans _ (cs (fun i => v i / √(p i)) (fun i => √(p i)*x i))
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne']

end

section

variable {S : Type} [Fintype S]

def trunk (_ : S) := true

abbrev Menu (S : Type) [Fintype S] (B : ℝ) :=
  {u : S → ℕ // N (fun i => (plus u trunk i : ℝ)) ≤ B}

theorem finite_menu (B : ℝ) : Finite (Menu S B) := by
  apply finite_of_bound
  intro i
  refine ⟨B, fun v hv => le_trans ?_ ((coord _ i).trans hv)⟩
  simp [plus,trunk]

/-- Menu alt paying budget r in direction x, by rounding a vector attaining
the continuous dual maximum. -/
theorem redeem {r B : ℝ} (hr : 0 ≤ r)
    (hB : r + N (fun _ : S => 2) ≤ B)
    (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ u : Menu S B, r*N x ≤ ∑ i, u.val i * x i := by
  obtain ⟨y,hy,ny,eq⟩ := dual hx hr
  refine ⟨⟨fun i => ⌈y i⌉₊,?_⟩,?_⟩
  · refine le_trans ?_ ((add_le_add ny le_rfl).trans hB)
    apply add_bd (fun _ => by positivity)
    intro i
    simp [plus,trunk]
    linarith only [Nat.ceil_lt_add_one (hy i)]
  · rw [← eq]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hx i)

/-- An ordinary supply width vector made using n menu choices has norm ≤ nB. -/
theorem width {n : ℕ} {B : ℝ} (f : Fin n → Menu S B) {w : S → ℕ}
    (h : ∀ i, w i ≤ ∑ j, plus (f j).val trunk i) :
    N (fun i => (w i : ℝ)) ≤ n*B := by
  apply bound (fun _ => by positivity)
  intro y hy ny
  have h' i : (w i:ℝ) ≤ ∑ j, (plus (f j).val trunk i : ℝ) := by exact_mod_cast h i
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h' i) (hy i)) ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => (test _ ny).trans (f j).property)

end

variable {P D S : Type} [Fintype D] [Fintype S]
  (dem : D → Bool → P) (sup : S → Bool → P)
  {p : D → ℝ} {J J' : ℝ}

/-- Picking fixed radii.
A margin at the demand radius handles rounding arbitrary demand vectors;
a margin at the menu radius pays for rounding supply up and adding selector widths. -/
structure Radii (p : D → ℝ) (S : Type) [Fintype S] (J J' : ℝ) where
  L : ℝ
  B : ℝ
  lpos : 0 < L
  lunit : unit p ≤ L
  ok : √J * (L+1+unit p) + N (fun _ : S => 2) ≤ B
  eq : B = L * √J'

theorem radii (p : D → ℝ) (hn : 0 ≤ J) (hlt : J < J') : Nonempty (Radii p S J J') := by
  let c := √J * (1+unit p) + N (fun _ : S => 2)
  have gap : 0 < √J' - √J := sub_pos.mpr (Real.sqrt_lt_sqrt hn hlt)
  obtain ⟨L,hL⟩ := exists_gt (max (unit p) (c/(√J'-√J)))
  obtain ⟨u,h⟩ := max_lt_iff.mp hL
  refine ⟨⟨L,L*√J',(unit_pos p).trans_lt u,u.le,?_,rfl⟩⟩
  unfold c at h
  linarith only [(div_lt_iff₀ gap).mp h]

namespace Radii

variable (r : Radii p S J J')

def V := r.L + 1 + unit p

theorem vpos : 0 < r.V := add_pos_of_pos_of_nonneg (by linarith [r.lpos]) (unit_pos _)

theorem menu_nonempty : Nonempty (Menu S r.B) := by
  obtain ⟨u,_⟩ := redeem (mul_nonneg (Real.sqrt_nonneg J) r.vpos.le) r.ok _ (fun _ => le_rfl)
  exact ⟨u⟩

theorem dominates (hp : ∀ i, 0 < p i) (hn : 0 ≤ J)
    {v} (hv : A p v ≤ r.V) (d : P → P → ℝ) (hd : Allowed d)
    (hineq : (∑ i, p i * d (dem i false) (dem i true)^2) ≤
      J * ∑ e, d (sup e false) (sup e true)^2) :
    ∃ u : Menu S r.B, price d dem v ≤ price d sup u.val := by
  let x i := d (dem i false) (dem i true)
  let y i := d (sup i false) (sup i true)
  have hy : ∀ i, 0 ≤ y i := by
    obtain ⟨F,_,rfl⟩ := (allowed_iff _).mp hd
    exact fun i => F.dist_nonneg ..
  have nx : N (fun i => √(p i)*x i) ≤ √J * N y := by
    rw [← sq_le_sq₀ (nonneg _) (mul_nonneg (Real.sqrt_nonneg J) (nonneg y)), sq, mul_pow,
        Real.sq_sqrt hn,sq]
    apply le_trans _ hineq
    exact Finset.sum_le_sum fun i _ => by rw [mul_pow,Real.sq_sqrt (hp i).le]
  obtain ⟨u,h⟩ := redeem (mul_nonneg (Real.sqrt_nonneg J) r.vpos.le) r.ok y hy
  refine ⟨u,(pay hp x v).trans ((mul_le_mul hv nx (nonneg _) r.vpos.le).trans ?_)⟩
  rw [← mul_assoc,mul_comm r.V]
  exact h

variable {dem sup} [Fintype P] [DecidableEq S]

/-- Passing from a menu template at multiplicity n to all the needed
bounds, at a permissible multiplicity. -/
theorem efficient (hp : ∀ i, 0 < p i) (hn : 0 ≤ J')
    {M C : ℕ} (hm : 0 < M) (cm : M ≤ C)
    (cs : Fintype.card S*M^2 ≤ C) (cb : r.B^2 ≤ C)
    {R m n : ℕ} {w : D → ℕ} (np : 0 < n) (nw : n ≤ m + ∑ i, w i)
    (na : n = m ∨ n*r.L ≤ A p w)
    {t : Template dem sup w} (q : Quality (@Subtype.val _ _ : Menu S r.B → _) trunk 1 M R n t) :
    t.Efficient p J' C R m := by
  have sz : t.size = n := q.size.trans (one_mul _)
  have sm : Fintype.card S*M ≤ C := by
    apply le_trans _ cs
    gcongr
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hm
  refine ⟨q.valid,?_,?_,?_, fun i => (q.power_sq i).trans (by gcongr), ?_⟩
  · rw [sz]
    exact nw.trans (Nat.le_mul_of_pos_left _ (hm.trans_le cm))
  · exact q.card.trans ((Nat.pow_le_pow_right np cm).trans (Nat.pow_le_pow_left nw C))
  · intro i
    apply le_trans (Finset.sum_le_sum fun s _ => q.width i s)
    simpa [← mul_assoc] using Nat.mul_le_mul sm nw
  intro i
  rw [← sq_A hp,sz]
  by_cases hi : t.corr i = none
  · obtain ⟨f,hf⟩ := q.ordinary i hi
    rw [hi]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,add_zero]
    rw [← sq (fun s => ((t.move i).width s : ℝ))]
    apply le_trans (pow_le_pow_left₀ (nonneg _) (width f hf) 2)
    rcases na with rfl|na
    · rw [mul_pow,mul_comm _ (r.B^2)]
      exact (mul_le_mul_of_nonneg_right cb (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    · apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [r.eq,← mul_assoc,mul_pow, Real.sq_sqrt hn,mul_comm _ J']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by positivity) r.lpos.le) na 2) hn
  · rw [_root_.ite_eq_left (by cases e : t.corr i; exact (hi e).elim; rfl)]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    have q' s : ((t.move i).width s : ℝ)^2 ≤ M^2 * (n:ℝ)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast q.width i s) _
    apply le_trans (Finset.sum_le_sum fun s _ => q' s)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul (by exact_mod_cast cs) (by simp) (by positivity) (by positivity)

end Radii

public theorem energy_templates [Fintype P] [Nonempty P] [DecidableEq S]
    (conn : WireConn sup) (hp : ∀ i, 0 < p i) (hn : 0 ≤ J) (hlt : J < J')
    (hineq : ∀ d : P → P → ℝ, Allowed d →
      (∑ i, p i * d (dem i false) (dem i true)^2) ≤
      J * ∑ e, d (sup e false) (sup e true)^2) :
    ∀ᶠ C in atTop, ∀ᶠ R in atTop, ∀ᶠ m in atTop, ∀ w,
      ∃ t : Template dem sup w, t.Efficient p J' C R m := by
  obtain ⟨r⟩ := radii (S:=S) p hn hlt
  let I := {v // A p v ≤ r.V}
  have : Finite I := finite hp r.V
  have := r.menu_nonempty
  have := finite_menu (S:=S) r.B
  have hc : Connected sup trunk := fun f h => conn f (fun s => h s rfl)
  have key : ∀ᶠ M in atTop, ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ v : I,
      ∀ w, (∀ i, w i ≤ n * v.val i) →
        ∃ u : Template dem sup w, Quality (fun j : Menu S r.B => j.val) trunk 1 M R n u := by
    simp only [eventually_all (ι:=I)]
    intro v
    exact templates _ hc (fun d hd =>
      r.dominates dem sup hp hn v.property d hd (hineq d hd)) Nat.one_pos
  obtain ⟨M,k,hM⟩ := (key.and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (Fintype.card S*M^2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r.B^2))] with C cm cs cb
  filter_upwards [k] with R kR
  obtain ⟨n₀,kn⟩ := kR.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop n₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r.L),
    eventually_gt_atTop 0] with m mn ml mp
  intro w
  obtain ⟨n,nm,nw,na,v,hv,av⟩ := round p r.lpos r.lunit ml w
  obtain ⟨t,q⟩ := kn n (mn.trans nm) ⟨v,av⟩ w hv
  exact ⟨t,r.efficient hp (hn.trans hlt.le) hM cm cs cb (mp.trans_le nm) nw na q⟩

end MomentImpl
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
