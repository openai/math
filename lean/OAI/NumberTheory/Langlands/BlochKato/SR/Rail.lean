module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Glass
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.MoreauMap

/-!
# Cold train

The geometric part of §45 in P9 SR. On a strip chart with a prescribed precision line,
we get a vertical-proximal trajectory with good horizontal cold estimates on the entire line
at sufficiently cold radii.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c d e : Rack E} {T : Torch G a} {U : Torch G d}
variable {j : Join a b c} {k : Join a d e}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Ports ι G.ground}

/-- Cold log radius trajectory in precision coordinates. -/
structure Rail (G : Grove E) {a b c : Rack E} (j : Join a b c) where
  pt : ℝ → Cov.Point c.ι
  speed (r s) : dist (pt r) (pt s)^2 / G.n = G.mass c * (r-s)^2
  block (r) : (pt r).sub j.left = ballQ (-r)

def Grove.walk (G : Grove E) (n : ℝ) : ℕ → G.ground.X
  | 0 => G.o _
  | m+1 => (G.d _).v.prox (1/n^2) (G.walk n m)

lemma Rail.prox (R : Rail G j) (B : Balcony T U k p) (W : StripPane T j) (x r) {t}
    (ht : 0 < t) :
    (G.d c).v.prox t (W.window x (R.pt r)) =
      W.window ((G.d _).v.prox t x) (R.pt r) := by
  have := W.prox B.ok.left x ht (R.block r)
  rw [← B.ok.symm.sides,B.ok.v] at this
  exact this

private lemma carries {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X] {D : DegreePair X}
    (h : D.HasReserve 0) {q} (hq : 0 < q) :
    Concave.Carries D.h D.h (D.v.prox q) :=
  ⟨D.v.dist_prox hq, fun _ hx => (h.h_gain hq hx).1,
    fun _ hx => by simpa using (h.h_gain hq hx).2⟩

lemma Balcony.walk_le (B : Balcony T U k p) {C} (h : G.Capped C)
    {n} (hn : 0 < n) (m) (s) {t} (ht : 0 < t) :
    p.H (G.o _) t s ≤ p.H (G.walk n m) t s := by
  rw [B.H _ _ ht,B.H _ _ ht]
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    apply ih.trans
    have hq : 0 < 1/n^2 := by positivity
    have e := B.ok.left.prox (.start _) (G.walk n m) (-s/2) hq
    rw [←B.ok.symm.sides,B.ok.v] at e
    rw [Grove.walk]
    change (G.d a).v.prox _ _ = T.act _ ((G.d _).v.prox _ _) _ at e
    rw [←e]
    exact (carries (h.reserve _) hq).M_le ht _

lemma Balcony.walk_cold (B : Balcony T U k p) {C} (h : G.Capped C) :
    ∀ᶠ r : ℝ in atTop, ∀ n, 0 < n → ∀ m, -1 ≤ p.H (G.walk n m) (Real.exp (-r)) (-2*r) := by
  obtain ⟨-,K,hK,e⟩ := B.ok.left.start (.start _) (h.mem _)
  have lt : Tendsto (fun r => K^2*Real.exp (-(1/2)*r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(1/2:ℝ)<0 by norm_num))).const_mul (K^2)
  filter_upwards [eventually_ge_atTop 0, lt.eventually_le_const (by norm_num : (0:ℝ)<2)]
    with r hr hlt
  intro n hn m
  have ht := Real.exp_pos (-r)
  refine le_trans ?_ (B.walk_le h hn m (-2*r) ht)
  rw [B.H _ _ ht,show -(-2*r)/2 = r by ring]
  obtain ⟨hx,hz⟩ := B.ok.left.base.ins_good (.start a) (ballQ r) false _ (h.mem _).1
  refine le_trans ?_ ((G.d a).h.le_M ht _ hx)
  rw [h.zero] at hz
  change 0 ≤ (G.d a).h (G.split _ _ _) at hz
  have d := pow_le_pow_left₀ dist_nonneg (e r hr) 2
  rw [mul_pow,show Real.exp (-(3/4)*r)^2 = Real.exp (-(1/2)*r)*Real.exp (-r) by
    rw [sq,←Real.exp_add,←Real.exp_add]; congr 1; ring,←mul_assoc] at d
  apply le_trans (show (-1:ℝ) ≤ 0-1 by norm_num)
  refine sub_le_sub hz ?_
  rw [div_le_iff₀ (by positivity),one_mul]
  exact d.trans (mul_le_mul_of_nonneg_right hlt ht.le)

lemma Grove.Capped.walk_pos {C} (h : G.Capped C) {n} (hn : 0 < n) (m) :
    G.walk n m ∈ (G.d _).dom ∧ 0 ≤ (G.d _).h (G.walk n m) ∧ 0 ≤ (G.d _).v (G.walk n m) := by
  induction m with
  | zero => exact ⟨h.mem _,(h.zero _ false).ge,(h.zero _ true).ge⟩
  | succ m ih =>
    have hq : 0 < 1/n^2 := by positivity
    have cr := carries (h.reserve (.nil E)) hq
    rw [Grove.walk]
    refine ⟨⟨cr.mem ih.1.1,(G.d _).v.prox_mem hq _⟩,
      ih.2.1.trans (cr.le ih.1.1),ih.2.2.trans ?_⟩
    refine ((G.d _).v.le_M_self hq ih.1.2).trans ?_
    rw [(G.d _).v.M_eq hq]
    exact sub_le_self _ (by positivity)

lemma Grove.Capped.walk_dist {C C'} (h : G.Capped C) (hC' : 0 ≤ C') (hc : C ≤ C')
    {n} (hn : 0 < n) (m) :
    dist (G.walk n m) (G.o _) ≤ C' * (m/n^2) := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    let o := G.o (.nil E)
    let f := (G.d (.nil E)).v
    have hq : 0 < 1/n^2 := by positivity
    have s : f.SlopeLe o C' :=
      ⟨(h.mem _).2,hC',fun x hx => by
        rw [show f o = 0 from h.zero _ true,sub_zero,dist_comm]
        exact (h.upper _ true hx).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)⟩
    rw [walk,Nat.cast_succ,add_div,mul_add]
    refine (dist_triangle _ (f.prox _ o) _).trans (add_le_add ((f.dist_prox hq _ _).trans ih) ?_)
    rw [dist_comm]
    exact (div_le_iff₀ hq).mp (s.speed_le hq)

def StripPane.strip (W : StripPane T j) (lit : T.Lit)
    (res : (G.d c).HasReserve 0) (C : ℝ) (hC : 0 < C) : Strip where
  D := G.deck c res
  o := W.window (G.o _) 1
  C := C
  C_pos := hC
  M := G.mass c
  M_pos := by
    have := lit.base.n_pos
    rw [G.mass_join j,lit.unit]
    unfold Grove.mass; positivity

lemma Balcony.train (B : Balcony T U k p) (W : StripPane T j)
    {C} (h : G.Capped C) (K : ℝ) (hK : 0 < K) (hk : C ≤ K) :
    ∀ᶠ n : ℝ in atTop, ∀ R : Rail G j, dist (R.pt 0) 1^2 / G.n ≤ (K*n)^2 →
      ∃ tr : (W.strip B.ok.left (h.reserve c) K hK).Train p n,
        ∀ m r, tr.a m r = W.window (G.walk n m) (R.pt r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.walk_cold h)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n hn hn'
  intro R start
  let tr : (W.strip B.ok.left (h.reserve c) K hK).Train p n := {
    y := G.walk n
    a := fun m r => W.window (G.walk n m) (R.pt r)
    step := fun _ _ => R.prox B W _ _ (by positivity)
    link := by
      intro m r t ht
      rw [B.H _ _ ht,show -(-2*r)/2 = -(-r) by ring]
      exact (W.env false _ ht (R.block r)).symm
    speed := fun m r s => by
      change dist (W.window _ _) (W.window _ _) ^ 2 = _
      rw [W.glass.metric,dist_self,R.speed]
      simp [StripPane.strip]
    start := by
      change dist (W.window (G.o _) _) (W.window _ _) ≤ K*n
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [W.glass.metric,dist_self]
      simpa using start
    move := by
      intro m
      refine (h.walk_dist hK.le hk hn m).trans ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK.le
    cold := fun m _ hr => hN _ (by linarith) n hn m
  }
  exact ⟨tr,fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
