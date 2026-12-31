module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Line
public import OAI.NumberTheory.Langlands.Concave
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BlochKato.SR.Wind
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Saturation from experiments at a single base point

This file is part of our variant of the endpoint proof (§§26–28).
A 1-Lipschitz concave function on a CAT space is a negative Busemann function
as soon as energies arbitrarily far out grow at the full asymptotic rate in
the distance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- Full asymptotic rate is attained. -/
def Peak (f : X → ℝ) (o : X) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < 1 → ∀ B : ℝ, ∃ y, B + c * dist o y < f y

/-- A unit endpoint and its negative Busemann. -/
structure Beacon (f : X → ℝ) (h : Tits X) : Prop where
  unit : dist h 0 = 1
  buse (x y : X) : h.busemann x y = f x - f y

variable [CAT0 X]

section Flow
variable [CompleteSpace X]

private lemma saturation (f : Concave X) (mem : ∀ x, x ∈ f.dom)
    (lip : ∀ x y, f y - f x ≤ dist x y)
    {o} (h : Peak f o) (x : X) {t} (ht : 0 < t) :
    dist x (f.prox t x) = t ∧ f (f.prox t x) = f x + t := by
  have e : dist x (f.prox t x) / t = 1 := by
    have hi : f.SlopeLe x 1 :=
      ⟨mem x, zero_le_one, fun y _ => by simpa using lip x y⟩
    refine le_antisymm (hi.speed_le ht) ?_
    by_contra! hn
    let z := f.prox t x
    let c := dist x z / t
    have c0 : 0 ≤ c := by unfold c; positivity
    obtain ⟨y,hy⟩ := h c c0 hn (f z + c * dist z o)
    have hz : f y - f z ≤ c * dist z y := (f.slopeLe_prox ht x).le (mem y)
    linarith [mul_le_mul_of_nonneg_left (dist_triangle z o y) c0]
  rw [div_eq_iff ht.ne',one_mul] at e
  have d := f.gap' ht x (mem x)
  rw [dist_comm,e,dist_self] at d
  refine ⟨e, le_antisymm ?_ ?_⟩
  · linarith [lip x (f.prox t x)]
  · nlinarith

private lemma make_beacon (f : Concave X) (mem : ∀ x, x ∈ f.dom)
    (lip : ∀ x y, f y - f x ≤ dist x y) {o} (h : Peak f o) :
    ∃ h, Beacon f h := by
  let l (x : X) (s : ℝ) := if 0 < s then f.prox s x else x
  have v (x) (s) (hs : 0 ≤ s) : dist x (l x s) = s ∧ f (l x s) = f x + s := by
    rcases hs.eq_or_lt with rfl | hs
    · simp [l]
    · simpa only [l, ite_eq_left hs] using saturation f mem lip h x hs
  let g : Tits X := {
    ray := l
    ray_nonpos := fun _ _ hs => ite_eq_right (not_lt.mpr hs)
    ray_dist_le := fun x y s => by
      unfold l
      split
      · exact f.dist_prox (by assumption) _ _
      · exact le_rfl
    exists_speed := by
      refine ⟨1,zero_le_one,?_⟩
      intro x s t hs ht
      rw [mul_one]
      apply le_antisymm
      · rcases hs.eq_or_lt with rfl | hs
        · rw [show l x 0 = x by simp [l], (v x t ht).1]; simp [abs_of_nonneg ht]
        apply le_of_sq_le_sq _ (abs_nonneg _)
        have d := f.gap' hs x (mem (l x t))
        rw [←show l x s = _ from ite_eq_left hs, (v x t ht).1,(v x s hs.le).1,
          (v x t ht).2,(v x s hs.le).2] at d
        rw [sq_abs]
        linarith
      · rw [abs_le]
        constructor <;> linarith [dist_triangle x (l x s) (l x t),
          dist_triangle x (l x t) (l x s),dist_comm (l x t) (l x s),
          (v x s hs).1,(v x t ht).1]
  }
  have un : dist g 0 = 1 := by
    have := g.dist_ray o (le_refl (0:ℝ)) zero_le_one
    rw [g.ray_zero, (v o 1 zero_le_one).1] at this
    simpa using this.symm
  have bound (x y) : g.busemann x y ≤ f x - f y := by
    have ee := (tendsto_const_nhds (x := f x - f y)).add
      ((tendsto_const_nhds (x := dist x y ^ 2 / 2)).div_atTop
        (tendsto_id (x := atTop)))
    rw [add_zero] at ee
    apply le_of_tendsto_of_tendsto (b_inf ..) ee
    filter_upwards [eventually_gt_atTop 0] with t ht
    have d := f.gap' ht x (mem y)
    rw [dist_comm,←show l x t = _ from ite_eq_left ht,(v x t ht.le).1,(v x t ht.le).2] at d
    rw [un,id_eq]
    field_simp
    linear_combination d
  refine ⟨g,un,fun x y => le_antisymm (bound x y) ?_⟩
  linarith [bound y x,Tits.busemann_add g x y x,Tits.busemann_self g x]

lemma Peak.beacon {f : X → ℝ} {o} (h : Peak f o)
    (lip : ∀ x y, f y - f x ≤ dist x y)
    (seg : ∀ x y t, 0 ≤ t → t ≤ 1 →
      (1-t)*f x + t*f y ≤ f (interp x y t)) :
    ∃ h, Beacon f h := by
  have c : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
    exact ⟨(lip y x).trans_eq (dist_comm ..),lip x y⟩
  let F : Concave X := {
    dom := Set.univ
    val := f
    nonempty := ⟨o,Set.mem_univ _⟩
    concave := ⟨fun _ _ _ _ _ _ _ => Set.mem_univ _,fun _ _ _ _ _ => seg _ _ _⟩
    isClosed := fun t => by
      simpa using isClosed_le (continuous_const (y := t)) c
  }
  exact make_beacon F (fun _ => Set.mem_univ _) lip h

end Flow

/-- Saturations at two temperatures are forced to coincide. -/
lemma Beacon.eq {f g : X → ℝ} {m n} (h : Beacon f m) (k : Beacon g n)
    {a b : ℝ} (ha : 0 < a)
    (mixed : ∀ x y, b*(g y - g x) - a*(f y-f x) ≤ (b-a)*dist x y) :
    m = n := by
  ext x t
  rcases le_total t 0 with ht | ht
  · rw [m.ray_nonpos x ht, n.ray_nonpos x ht]
  have d := n.dist_ray x le_rfl ht
  rw [n.ray_zero, k.unit,zero_sub, abs_neg, abs_of_nonneg ht,mul_one] at d
  apply ray_eq ht
  · rw [d, h.unit]; simp
  · rw [h.buse, h.unit]; simp only [one_pow,mul_one]
    apply le_of_mul_le_mul_left _ ha
    have gg := Tits.busemann_ray n x ht
    rw [k.buse,k.unit,one_pow,mul_one] at gg
    have e := mixed x (n.ray x t)
    rw [d, show g (n.ray x t) - g x = t by linarith] at e
    linarith

/-- A second energy rises along the saturated direction as soon as its proximal
outputs see nonnegative Busemann gains (convex-sign decreases). -/
lemma rise_along [CompleteSpace X] {g : Concave X} {h : Tits X}
    (gain : ∀ x t, 0 < t → h.busemann x (g.prox t x) ≤ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    ∀ x ∈ g.dom, h.ray x s ∈ g.dom ∧ g x ≤ g (h.ray x s) := by
  have c : Concave.Carries g g (h.ray · s) := by
    refine Concave.carries_of_M_le (fun _ _ => h.ray_dist_le ..) ?_
    intro t ht x
    let K := dist h 0 ^ 2 / (2*t)
    have lo (n : ℕ) (x : X) (d) (hd : 0 ≤ d) :
        (2:ℝ)^n * (g.M t x - g.M t (h.ray x d)) ≤ d^2*K := by
      induction n generalizing x d with
      | zero =>
        rw [pow_zero,one_mul,g.M_eq ht x]
        have y := g.le_M ht (h.ray x d) (g.prox_mem ht x)
        have b := ray_evi h x (g.prox t x) hd
        rw [dist_comm, dist_comm (g.prox t x)] at b
        unfold K
        field_simp at y ⊢
        linear_combination y + b + 2*d*gain x t ht
      | succ n ih =>
        have p := backflow h x (show 0 ≤ d/2 by positivity) (show d/2 ≤ d by linarith)
        rw [sub_zero,sub_zero, show d-d/2=d/2 by ring] at p
        have m := ih (h.ray x (d/2)) _ (show 0 ≤ d/2 by positivity)
        rw [p] at m
        rw [pow_succ]
        linarith [ih x _ (show 0 ≤ d/2 by positivity)]
    by_contra! neg
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s^2*K/(g.M t x - g.M t (h.ray x s)))
      (show (1:ℝ) < 2 by norm_num)
    rw [div_lt_iff₀ (sub_pos.mpr neg)] at hn
    exact hn.not_ge (lo n x s hs)
  exact fun x hx => ⟨c.mem hx,c.le hx⟩


/-! ### Calibration criteria -/

omit [CAT0 X] in
lemma of_ray_gain (f : X → ℝ) (h : Tits X)
    (lip : ∀ x y, f y-f x ≤ dist h 0 * dist x y)
    (x : X) (g : ∀ t, 0 ≤ t → t*dist h 0 ^ 2 ≤ f (h.ray x t) - f x)
    (y : X) :
    f x - f y ≤ h.busemann x y := by
  apply ge_of_tendsto (b_inf ..)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀ (by positivity : 0 < 2*t)]
  linear_combination 2*t*(g t ht.le + lip y (h.ray x t)) +
    sq_nonneg (dist y (h.ray x t)-t*dist h 0)

lemma of_ray_gains (f : X → ℝ) (h : Tits X)
    (lip : ∀ x y, f y-f x ≤ dist h 0 * dist x y)
    (g : ∀ x t, 0 ≤ t → t*dist h 0 ^ 2 ≤ f (h.ray x t) - f x)
    (x y) :
    h.busemann x y = f x - f y := by
  linarith [of_ray_gain _ h lip _ (g x) y, of_ray_gain _ h lip _ (g y) x,
    Tits.busemann_add h x y x,Tits.busemann_self h x]

lemma of_one_ray (f : X → ℝ) (h : Tits X)
    (lip : ∀ x y, f y-f x ≤ dist h 0 * dist x y)
    (mid : ∀ x y, f x + f y ≤ 2 * f (interp x y (1/2)))
    (o) (g : ∀ t, 0 ≤ t → t*dist h 0 ^ 2 ≤ f (h.ray o t) - f o)
    (x y) :
    h.busemann x y = f x - f y := by
  refine of_ray_gains _ _ lip ?_ x y
  intro x t ht
  let d (u : ℝ) := u*dist h 0 ^ 2 - (f (h.ray x u) - f x)
  apply sub_nonpos.mp
  change d t ≤ 0
  have dd (s) (hs : 0 ≤ s) : 2*d s ≤ d (s+s) := by
    have e : h.ray x s = interp (h.ray x 0) (h.ray x (s+s)) (1/2) := by
      apply eq_interp (by norm_num) (by norm_num) <;>
        apply le_of_sq_le_sq _ (by positivity) <;>
        rw [mul_pow]
      all_goals
        rw [h.dist_ray,h.dist_ray,mul_pow,mul_pow,sq_abs,sq_abs]
        · exact le_of_eq (by ring)
        all_goals positivity
    rw [h.ray_zero] at e
    dsimp only [d]
    rw [e]; linarith [mid x (h.ray x (s+s))]
  have hi (n : ℕ) (s) (hs : 0 ≤ s) :
      (2:ℝ)^n*d s ≤ f x-f o+dist h 0*dist x o := by
    induction n generalizing s with
    | zero =>
        dsimp [d]
        linear_combination g s hs + lip (h.ray x s) (h.ray o s) + dist h 0*h.ray_dist_le x o s
    | succ n ih =>
        rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (dd s hs) (by positivity)).trans
          (ih _ (add_nonneg hs hs))
  by_contra! hn
  obtain ⟨n,hlt⟩ := pow_unbounded_of_one_lt ((f x-f o+dist h 0*dist x o)/d t)
    (show (1:ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hn).mp hlt).not_ge (hi n t ht)


/-- Leakage comparison (§33). If the free test is calibrated along the activation
line, even though not necessarily saturated from every point, its loss on an interval
of the asymptote is bounded by the tail Busemann loss there. -/
lemma leakage_compare (f : X → ℝ) {h : Tits X}
    (lip : ∀ x y, f y-f x ≤ dist h 0 * dist x y)
    {l r} (a : Faces l h)
    (d : Ruler r (dist h 0 ^ 2)) (c : Chills l r)
    (g : ∀ t, f (l t) = f (l 0) - t*dist h 0 ^ 2)
    (s) {B} (bound : ∀ u, s ≤ u →
      (u-s)*dist h 0 ^ 2 + h.busemann (r u) (r s) ≤ B)
    (t) :
    (t-s)*dist h 0 ^ 2 + (f (r t)-f (r s)) ≤ B := by
  have e := of_ray_gain f h lip (l 0) (by
    intro u hu
    have m := a (neg_nonpos.mpr hu)
    rw [zero_sub,neg_neg] at m
    rw [m,g (-u)]
    linarith) (r s)
  have c0 := ((Tendsto.const_mul (2*dist h 0) c).const_add B)
  rw [mul_zero,add_zero] at c0
  apply ge_of_tendsto c0
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop t] with u hus hut
  have b := (abs_le.mp (b_lip h (l u) (r u))).2
  have v : dist (r u) (r t) = (u-t)*dist h 0 :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hut) dist_nonneg)).mp
      (by rw [d,mul_pow])
  have w := lip (r u) (r t)
  rw [v] at w
  linarith [lip (l u) (r u), Tits.busemann_add h (l 0) (r u) (r s),
    Tits.busemann_add h (l 0) (l u) (r u),a.b 0 u,bound u hus,g u]

end OAI.NumberTheory.Langlands.BlochKato.SR
