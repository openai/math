module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stakes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ladder
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rail

/-!
# Loss tails (§45)

We use the stake schedule on a lattice of slope five; constant shifts
in log radius are harmless. Convert estimates of loss at each lattice
index to an exponential tail.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

lemma eventual_exp_dominates (C : ℝ) (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℝ in atTop, C * s^d ≤ Real.exp (a*s) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_exp_mul_div_rpow_atTop d a ha).eventually (eventually_ge_atTop C)] with s hs h
  rw [Real.rpow_natCast] at h
  exact (le_div_iff₀ (pow_pos hs _)).mp h

lemma stakeW.pick {c L α : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (ha : α < 2) :
    ∀ᶠ s in atTop, ∃ j, 5*(j:ℕ)+(L:ℝ) ≤ s ∧ Real.exp (α*s) ≤ stakeW c j := by
  filter_upwards [eventually_ge_atTop (2+L),
    eventual_exp_dominates (Real.exp (10+2*L)/c) 2 (sub_pos.mpr ha)] with s hs h
  let j := ⌊(s-L)/5⌋₊
  have h1 : (j:ℝ) ≤ (s-L)/5 := Nat.floor_le (by linarith)
  have h2 : (s-L)/5 < j + (1:ℝ) := Nat.lt_floor_add_one _
  refine ⟨j, by linarith, (le_div_iff₀ (by positivity)).mpr ?_⟩
  have e := Real.exp_pos (α*s-(10+2*L))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (j:ℝ)+1 ≤ s by linarith) 2) (Real.exp_pos (α*s)).le).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
  have := mul_le_mul_of_nonneg_left h e.le
  rw [← mul_assoc,←Real.exp_add,sub_add_cancel, ← mul_assoc _ _ c,
    ← Real.exp_add,mul_comm _ c] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le)

lemma tail_compare {g : ℝ → ℝ} {r r' v M D E : ℝ} (m : 0 < M) (e : 0 ≤ E)
    (step : ∀ s, r' ≤ s → g (s+1) - g s + M ≤ E/2 * Real.exp (r'-s))
    (dist : ∀ s, (v-g s)^2 ≤ D + (M*(s-r))^2) :
    M*(r-r')-E ≤ g r'-v := by
  have b (j : ℕ) :
      g (r'+j)-g r'+M*j ≤ E - E * Real.exp (-(j:ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,←add_assoc]
      have s := step (r'+j) (le_add_of_nonneg_right (by positivity))
      rw [sub_add_eq_sub_sub, sub_self,zero_sub] at s
      have h : 2*Real.exp (-((j:ℝ)+1)) ≤ Real.exp (-(j:ℝ)) := by
        refine (mul_le_mul_of_nonneg_right
          (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
          (Real.exp_pos (-((j:ℝ)+1))).le).trans (le_of_eq ?_)
        rw [←Real.exp_add]
        congr 1
        ring
      linear_combination ih+s+E/2*h
  by_contra! vlt
  let δ := M*(r-r')-E-(g r'-v)
  have p : 0 < δ := by unfold δ; linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (max 0 (D/(2*M*δ)) + (r-r'))
  have s : max 0 (D/(2*M*δ)) < r'+j-r := by linarith
  obtain ⟨u,t⟩ := max_lt_iff.mp s
  have q : δ+M*(r'+j-r) ≤ v-g (r'+j) := by
    unfold δ
    linarith [b j,mul_nonneg e (Real.exp_pos (-(j:ℝ))).le]
  have := (pow_le_pow_left₀ (by positivity) q 2).trans (dist _)
  linarith [(div_lt_iff₀ (by positivity)).mp t,sq_nonneg δ]

lemma stake_tail {c C k L : ℝ} (hc : 0 < c) (hk : 1 ≤ k) (hL : 0 ≤ L) :
    ∀ᶠ n in atTop, ∀ {ξ r r' v M D : ℝ} {g : ℝ → ℝ},
      n ≤ ξ → ξ ≤ k*n → 16*n ≤ r' → 0 < M →
      (∀ s, r' ≤ s → ∀ j : ℕ, 5*j+L ≤ s+ξ/2 →
        stakeW c j * (g (s+1)-g s+M) ≤ C*n) →
      (∀ s, (v-g s)^2 ≤ D + (M*(s-r))^2) →
      M*(r-r')-Real.exp (-ξ-10*n) ≤ g r'-v := by
  have p : 0 < k := by linarith
  let a := 2-k⁻¹
  have lb : 1 ≤ a := by unfold a; linarith [inv_le_one_of_one_le₀ hk]
  obtain ⟨s₀,h⟩ := eventually_atTop.mp (stakeW.pick hc hL
    (show a < 2 by unfold a; linarith [inv_pos.mpr p]))
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop s₀,
    eventual_exp_dominates (2*C) 1 zero_lt_one] with n hn hs bound
  intro ξ r r' v M D g lo hi base m cap dist
  refine tail_compare m (by positivity) ?_ dist
  intro s hs'
  obtain ⟨j,u,w⟩ := h (s+ξ/2) (by linarith)
  apply le_of_mul_le_mul_left _ (stakeW.pos hc j)
  apply (cap s hs' j u).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w (by positivity))
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, le_div_iff₀ (by norm_num)]
  have hx : k⁻¹*ξ ≤ n := by
    simpa [← mul_assoc,p.ne'] using mul_le_mul_of_nonneg_left hi (inv_pos.mpr p).le
  refine le_trans (by linarith : C*n*2 ≤ Real.exp (1*n)) (Real.exp_le_exp.mpr ?_)
  have sy := mul_le_mul_of_nonneg_right lb (show 0 ≤ s by linarith)
  unfold a at *
  linarith

lemma stake_spark {c C L : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ K, 0 ≤ K ∧ ∀ s y, y ≤ 2 → (∀ j : ℕ, 5*j+L ≤ s → stakeW c j * y ≤ C) →
      y ≤ K * Real.exp (-(3/2)*s) := by
  obtain ⟨a,h⟩ := eventually_atTop.mp (stakeW.pick hc hL (show (3:ℝ)/2 < 2 by norm_num))
  refine ⟨max C (2 * Real.exp (3/2*a)),hC.trans (le_max_left ..),fun s y lo cap => ?_⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  by_cases yn : y ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg yn (by positivity)).trans (hC.trans (le_max_left ..))
  rcases le_total a s with hs|hs
  · obtain ⟨j,u,w⟩ := h s hs
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right w (not_le.mp yn).le).trans
      ((cap j u).trans (le_max_left ..))
  · refine le_trans ?_ (le_max_right ..)
    exact mul_le_mul lo (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Geometry of §45

Use the precision ladder and convert local loss estimates into
the train comparison.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal Cov

variable {κ : Type} {E : κ → Type} {G : Grove E} {a b c d e : Rack E}

lemma Glass.triangle {f : Windowpane G a} (h : Glass G f) (P Q R : Point a.ι) :
    dist P R ≤ dist P Q + dist Q R := by
  let o := G.o (.nil E)
  have v (P Q : Point a.ι) : dist P Q = dist (f o P) (f o Q) * √G.n := by
    apply (sq_eq_sq₀ (Point.dist_nonneg ..) (by positivity)).mp
    rw [mul_pow,h.metric,Real.sq_sqrt h.base.n_pos.le]
    simp [h.base.n_pos.ne']
  simp only [v,← add_mul]
  exact mul_le_mul_of_nonneg_right (dist_triangle ..) (by positivity)

abbrev kitOf (α : Type) [Fintype α] [DecidableEq α] (s : Stack E α) : Rack E where
  ι := α
  stack := s

def Ladder.rail (G : Grove E) (a : Rack E) {t : ℕ}
    (s : Stack E (Rungs a.ι t)) (N : ℝ) : Rail G (.plain a (kitOf _ s)) where
  pt r := (Cov.scale r (Ladder.frame a.ι t N • (1 : Point (Ladder a.ι t))))⁻¹
  block r := (Ladder.principal _ _ _ _).trans (Cov.scale_one _)
  speed x y := by
    rw [Cov.dist_inv,Point.dist_comm,Grove.mass]
    conv_lhs => arg 1; arg 1; arg 2; rw [← sub_add_cancel x y, Cov.scale_add]
    rw [Cov.dist_scale_sq, Point.dist_self,sub_self]
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Torch G a} {U : Torch G d}
variable {j : Join a b c} {k : Join a d e} {p : Ports ι G.ground}

def stop (W : StripPane T j) (n : ℝ) (R : Rail G j)
    (m : ℕ) (r : ℝ) : G.X c := W.window (G.walk n m) (R.pt r)

lemma Balcony.ladder (B : Balcony T U k p) {t : ℕ}
    (s : Stack E (Rungs a.ι t)) (W : StripPane T (.plain a (kitOf _ s)))
    {C} (h : G.Capped C) (k' : ℝ) :
    ∃ K, ∃ hK : 0 < K, ∀ᶠ n : ℝ in atTop,
      ∃ tr : (W.strip B.ok.left (h.reserve _) K hK).Train p n,
        tr.a = stop W n (Ladder.rail G a s (k'*n)) := by
  obtain ⟨D,d,b⟩ := Ladder.bound a.ι t W.glass.triangle k'
  have p := W.glass.base.n_pos
  let K := max (max 1 C) (D / √G.n)
  have k1 : 1 ≤ K := le_trans (le_max_left ..) (le_max_left ..)
  have k2 : C ≤ K := le_trans (le_max_right ..) (le_max_left ..)
  have k0 : 0 < K := zero_lt_one.trans_le k1
  refine ⟨K,k0,?_⟩
  filter_upwards [B.train W h K k0 k2, eventually_ge_atTop 1] with n t hn
  let R := Ladder.rail G a s (k'*n)
  suffices h : dist (R.pt 0) 1 ^ 2 / G.n ≤ (K*n)^2 by
    obtain ⟨tr,g⟩ := t R h
    exact ⟨tr,funext₂ g⟩
  simp only [R,Ladder.rail,Cov.scale_zero]
  rw [Point.dist_comm]
  have iv {α : Type} [Fintype α] [DecidableEq α] (P : Point α) :
      dist 1 P⁻¹ = dist 1 P := by rw [← Cov.inv_one_point,Cov.dist_inv,Cov.inv_one_point]
  rw [iv]
  rw [← Real.sq_sqrt p.le, ← div_pow]
  apply pow_le_pow_left₀ (div_nonneg (Point.dist_nonneg ..) (by positivity))
  refine (div_le_div_of_nonneg_right (b n hn) (Real.sqrt_nonneg _)).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)

lemma compare_stop (W : StripPane T j) (M : 0 < G.mass c)
    {c' C k' L : ℝ} (hc : 0 < c') (hk : 1 ≤ k') (hL : 0 ≤ L) :
    ∀ᶠ n : ℝ in atTop, ∀ (R : Rail G j) {ξ : ℝ} {J : G.X c → ℝ},
      n ≤ ξ → ξ ≤ k'*n →
      (∀ x y, (J x-J y)^2 ≤ G.mass c * dist x y^2) →
      (∀ m : ℕ, (m:ℝ) ≤ n^3 → ∀ s, 16*n ≤ s → ∀ l : ℕ, 5*l+L ≤ s+ξ/2 →
        stakeW c' l * (J (stop W n R m (s+1)) - J (stop W n R m s) + G.mass c) ≤ C*n) →
      ∀ (m m' : ℕ) (r r' : ℝ), (m':ℝ) ≤ n^3 → 16*n ≤ r' →
        G.mass c * (r-r') - Real.exp (-ξ-10*n) ≤ J (stop W n R m' r') - J (stop W n R m r) := by
  filter_upwards [stake_tail (C := C) hc hk hL] with n h
  intro R ξ J lo hi lip cap m m' r r' hm hr
  refine h (D := G.mass c * dist (G.walk n m) (G.walk n m')^2)
    (g := fun s => J (stop W n R m' s)) lo hi hr M
    (fun s hs => cap m' hm s (hr.trans hs)) ?_
  intro s
  refine (lip ..).trans ?_
  rw [stop,stop,W.glass.metric,R.speed]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.BlochKato.SR
