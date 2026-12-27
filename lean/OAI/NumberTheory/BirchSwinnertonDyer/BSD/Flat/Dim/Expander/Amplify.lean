module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.Barycenter

/-!
## Amplification

First, powering: n lazy steps improve a Poincaré constant K to
6 + 12 K / n. Inductively we show a two-map version: for any f,g,
`total f` (mean squared distance for independent vertices mapped via f)
is bounded by this constant times the n-step cost (mean squared distance
with initial vertex mapped via f and terminal vertex via g).

Indeed smooth g by neighbor barycenters for the last step to get g'.
By variance, dropping one step and replacing g by g' saves cost, at
least one fourth the single-step energy of g in the original graph.
Apply the Poincaré inequality to g in the original graph, and
bound `total f` by six times cost plus three times `total g`. Thus

    total f ≤ 6 cost + 12 K (cost - cost').

Adding the induction hypothesis at n-1 gives the step.

Second, the replacement product. Third, iterate powering and replacement
using the seed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
open Finset

variable {V A B X : Type} [Finite V] [Nonempty V]
  [Finite A] [Nonempty A] [Finite B] [Nonempty B]

private theorem three {d : X → X → ℝ} (hd : Allowed d) (x y u v : X) :
    d x y ^ 2 ≤ 3 * (d u x ^ 2 + d v y ^ 2 + d u v ^ 2) := by
  have h : d x y ≤ d u x + d v y + d u v := by
    linarith only [hd.triangle x u y, hd.triangle u v y, hd.comm x u]
  refine (pow_le_pow_left₀ (hd.nonneg ..) h _).trans ?_
  linarith only [sq_nonneg (d u x - d v y), sq_nonneg (d u x - d u v), sq_nonneg (d v y - d u v)]

private theorem perturb {d : X → X → ℝ} (hd : Allowed d)
    (f g : V → X) :
    total (fun x y => d (f x) (f y)) ≤
    6 * (av fun x => d (g x) (f x) ^ 2) + 3 * total (fun x y => d (g x) (g y)) := by
  have h := av_mono fun x => av_mono fun y => three hd (f x) (f y) (g x) (g y)
  simp only [av_mul, av_add, av_const] at h
  unfold total
  linarith only [h]

section Power

private def idle (p : A → Equiv.Perm V) : Bool × A → Equiv.Perm V
  | (true, a) => p a
  | (false, _) => .refl _

private def concat (q : B → Equiv.Perm V) (p : A → Equiv.Perm V) :
    B × A → Equiv.Perm V :=
  fun a => (q a.1).trans (p a.2)

private def weight (I : Type) [Finite I] [Nonempty I] : CAT.Weight I where
  avg := av
  avg_const := av_const
  avg_mono := av_mono
  avg_add := av_add
  avg_const_mul := av_mul
  continuous_avg := continuous_av (fun i => continuous_apply i)

variable [MetricSpace X]

private def C (p : A → Equiv.Perm V) (f g : V → X) : ℝ :=
  av fun a => av fun x => dist (g (p a x)) (f x) ^ 2

private def T (g : V → X) : ℝ := total fun x y => dist (g x) (g y)

private theorem T_le (h : Allowed (dist : X → X → ℝ))
    (p : A → Equiv.Perm V) (f g : V → X) :
    T f ≤ 6 * C p f g + 3 * T g := by
  have u (a) :
      T f ≤ 6 * (av fun x => dist (g (p a x)) (f x) ^ 2) + 3 * T g := by
    refine (perturb h f (g ∘ p a)).trans_eq ?_
    have e : total (fun x y => dist ((g ∘ p a) x) ((g ∘ p a) y)) = T g :=
      av_equiv (p a) fun _ => av_equiv (p a) fun _ => rfl
    rw [e]
    rfl
  have v := le_av u
  rwa [av_add, av_mul, av_const] at v

omit [Nonempty V] in
private theorem smooth [CompleteSpace X] [CAT.CAT0 X]
    (p : A → Equiv.Perm V) (q : B → Equiv.Perm V) (f g : V → X) :
    ∃ g' : V → X, C p g' g + C q f g' ≤ C (concat q p) f g := by
  let g' x := (weight A).bar fun a => g (p a x)
  use g'
  let r x := av fun a => dist (g (p a x)) (g' x) ^ 2
  have v (b) (x) :
      r (q b x) + dist (g' (q b x)) (f x) ^ 2 ≤
      av fun a => dist (g (p a (q b x))) (f x) ^ 2 :=
    (weight A).variance (fun a => g (p a (q b x))) _
  have h := av_mono fun b => av_mono (v b)
  simp only [av_add, av_map _ r, av_const, av_comm (X := V) (Y := A)] at h
  unfold C
  rw [av_comm, av_prod]
  exact h

omit [Nonempty V] [Nonempty A] in
private theorem idle_edge (p : A → Equiv.Perm V) (g g' : V → X) :
    edge p (fun x y => dist (g x) (g y)) ≤ 4 * C (idle p) g' g := by
  have h (x y z : X) : dist x y ^ 2 ≤ 2 * (dist y z ^ 2 + dist x z ^ 2) := by
    refine (pow_le_pow_left₀ dist_nonneg (dist_triangle x z y) _).trans ?_
    rw [dist_comm z y]
    linarith only [sq_nonneg (dist x z - dist y z)]
  have v := av_mono fun a => av_mono fun x => h (g x) (g (p a x)) (g' x)
  simp only [av_mul, av_add] at v
  unfold edge C
  rw [av_comm, av_prod, av_bool]
  simp only [idle, Equiv.refl_apply]
  linarith only [v]

private theorem C_nonneg (p : A → Equiv.Perm V) (f g : V → X) :
    0 ≤ C p f g :=
  le_av fun _ => le_av fun _ => sq_nonneg _

private def PowerOK (p : A → Equiv.Perm V) (K : ℝ) (n : ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] [CAT.CAT0 Y],
    Allowed (dist : Y → Y → ℝ) →
    ∀ f g : V → Y, n * T f ≤ (6 * n + 12 * K) * C p f g

private theorem power_step {p : A → Equiv.Perm V} {q : B → Equiv.Perm V}
    {K : ℝ} (hK : 0 ≤ K) (hp : PI p K)
    {n : ℕ} (ih : PowerOK q K n) :
    PowerOK (concat q (idle p)) K (n+1) := by
  intro Y m c cat h f g
  obtain ⟨g',j⟩ := smooth (idle p) q f g
  have pg : T g ≤ K * (4 * C (idle p) g' g) :=
    (hp _ (h.pull g)).trans (mul_le_mul_of_nonneg_left (idle_edge ..) hK)
  have j' := mul_le_mul_of_nonneg_left j hK
  have yn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have jn := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (C_nonneg ..)).trans j) yn
  rw [Nat.cast_succ]
  linarith only [pg, j', jn, ih Y h f g', T_le h (concat q (idle p)) f g]

private theorem power {p : A → Equiv.Perm V} {K : ℝ}
    (hK : 0 ≤ K) (hp : PI p K) (n : ℕ) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I),
      Nat.card I = (2 * Nat.card A) ^ n ∧
      ∃ q : I → Equiv.Perm V, PowerOK q K n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, by simp, fun _ => .refl _, ?_⟩
    intro Y m c cat h f g
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (C_nonneg ..)
  | succ n ih =>
    obtain ⟨I, _, _, card, q, hq⟩ := ih
    refine ⟨_, _, inferInstance, ?_, _, power_step hK hp hq⟩
    have : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [Nat.card_prod, Nat.card_prod, card, this, pow_succ]

theorem PI.amplify {p : A → Equiv.Perm V}
    {n : ℕ} (hn : 0 < n) (hp : PI p n)
    (card : (2 * Nat.card A)^n ∣ Nat.card B) :
    ∃ q : B → Equiv.Perm V, PI q 18 := by
  have h : (0 : ℝ) < n := by positivity
  obtain ⟨I, _, _, c, q, hq⟩ := power h.le hp n
  refine PI.repeat_degree (g := q) ?_ (by rwa [c])
  intro d hd
  obtain ⟨Y, _, _, _, hY, f, e⟩ := hd.realize
  have eg : C q f f = edge q d := by
    unfold C edge
    rw [av_comm]
    refine av_congr fun x => av_congr fun a => ?_
    rw [dist_comm, e]
  have u := hq Y hY f f
  rw [eg, T, show (fun x y => dist (f x) (f y)) = d from funext fun _ => funext (e _)] at u
  exact le_of_mul_le_mul_left (u.trans_eq (by ring)) h

end Power

section Replacement

variable (p : A → Equiv.Perm V) (q : B → Equiv.Perm A)

def jump : Equiv.Perm (V × A) where
  toFun x := (p x.2 x.1, x.2)
  invFun x := ((p x.2).symm x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

def replace : Bool × B → Equiv.Perm (V × A)
  | (true, b) => Equiv.prodCongr (.refl _) (q b)
  | (false, _) => jump p

private def outerEdge (d : V × A → V × A → ℝ) : ℝ :=
  av fun x => d x (jump p x) ^ 2

private def innerEdge (d : V × A → V × A → ℝ) : ℝ :=
  av fun v => edge q (fun a b => d (v,a) (v,b))

omit [Nonempty V] [Nonempty A] in
private theorem edge_replace (d) :
    edge (replace p q) d = (innerEdge q d + outerEdge p d) / 2 := by
  unfold edge
  rw [av_comm, av_prod, av_bool]
  simp only [replace, av_const]
  rw [av_comm, av_prod]
  rfl

private def dev (d : V × A → V × A → ℝ) (r : V → V × A) : ℝ :=
  av fun x => d (r x.1) x ^ 2

variable {p q} {d : V × A → V × A → ℝ} {J : ℝ}

omit [Nonempty V] [Nonempty B] in
private theorem repr_exists (hd : Allowed d) (hq : PI q J) :
    ∃ r, dev d r ≤ J * innerEdge q d := by
  let D v (a b : A) := d (v,a) (v,b)
  choose a ha using fun v => av_exists (fun a => av fun b => D v a b ^ 2)
  refine ⟨fun v => (v, a v), ?_⟩
  rw [dev, av_prod, innerEdge, ← av_mul]
  exact av_mono fun v => (ha v).trans (hq (D v) (hd.pull _))

omit [Nonempty V] [Nonempty A] in
private theorem repr_edge (p : A → Equiv.Perm V)
    (hd : Allowed d) (r : V → V × A) :
    edge p (fun x y => d (r x) (r y)) ≤ 6 * dev d r + 3 * outerEdge p d := by
  let f (x : V × A) := r x.1
  let j := jump p
  have h (x) :
      d (f x) (f (j x)) ^ 2 ≤
        3 * (d (f x) x ^ 2 + d (f (j x)) (j x) ^ 2 + d x (j x) ^ 2) := by
    rw [hd.comm (f x) x, hd.comm (f (j x)) (j x)]
    exact three hd ..
  have u := av_mono h
  rw [av_mul, av_add, av_add, av_map j (fun x => d (f x) x ^ 2), av_prod] at u
  refine u.trans_eq ?_
  change 3 * (dev d r + dev d r + outerEdge p d) = _
  ring

theorem PI.replacement (hp : PI p 18) (hq : PI q J) (hJ : 1 ≤ J) :
    PI (replace p q) (660 * J) := by
  intro d hd
  obtain ⟨r, hr⟩ := repr_exists hd hq
  have ht : total d ≤ 6 * dev d r + 3 * total (fun x y => d (r x) (r y)) := by
    refine (perturb hd id (fun x => r x.1)).trans_eq ?_
    congr 2
    simp only [total, av_prod (X := V) (Y := A), av_const]
  rw [edge_replace]
  have ho : 0 ≤ outerEdge p d := le_av fun _ => sq_nonneg _
  linarith only [hp _ (hd.pull r), repr_edge p hd r, hr, ht,
    ho, mul_le_mul_of_nonneg_right hJ ho]

end Replacement

/-- Bootstrap with a fixed good seed. -/
private theorem bootstrap {m n : ℕ} {J : ℝ}
    (hn : 0 < n) (card : (2*m+2)*n ≤ m*m)
    (good : PI (seed m) J) (pos : 1 ≤ J) (save : 660 * J ≤ n) (t : ℕ) :
    ∃ g : Bool × Label m → Equiv.Perm (Fin (2^(m*m*t))), PI g n := by
  induction t with
  | zero =>
    rw [mul_zero, pow_zero]
    exact ⟨fun _ => .refl _, pi_trivial _ _⟩
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih
    have div : (2 * Nat.card (Bool × Label m)) ^ n ∣ Nat.card (Vtx m) := by
      have b : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
      rw [Nat.card_prod, b, card_label, card_vtx,
        show 2 * (2 * 2^(2*m)) = (2:ℕ)^(2*m+2) by ring, ← pow_mul]
      exact pow_dvd_pow _ card
    obtain ⟨q,hq⟩ := hg.amplify hn div
    refine ((hq.replacement good pos).mono save).rename ?_
    rw [Nat.card_prod, card_vtx, Nat.card_fin, Nat.card_fin, Nat.mul_succ, pow_add]

theorem expansions {k : ℕ} (h : Step k) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ 0 < c ∧
      ∀ n : ℕ, ∃ m ≥ n, ∃ g : Fin c → Equiv.Perm (Fin (2^m)), ∀ d, Allowed d →
        (∑ u, ∑ v, d u v ^ 2) ≤ K * (2:ℝ)^m * ∑ i, ∑ u, d u (g i u) ^ 2 := by
  obtain ⟨m, hm, good⟩ := seed_arbitrarily_good h 4000
    (show (0:ℝ) < 1/4000 by norm_num)
  let n := m / 4
  have hn : 0 < n := by dsimp [n]; omega
  have upper : 4*n ≤ m := by dsimp [n]; omega
  have lower : m ≤ 5*n := by dsimp [n]; omega
  have card : (2*m+2)*n ≤ m*m := by
    calc
      _ ≤ (m*4)*n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ upper
  have hr : (4000 : ℝ) ≤ m := by exact_mod_cast hm
  have lr : (m : ℝ) ≤ 5*n := by exact_mod_cast lower
  let c := Nat.card (Bool × Label m)
  have cp : 0 < c := Nat.card_pos
  have : NeZero c := ⟨cp.ne'⟩
  refine ⟨n, c, by positivity, cp, fun t => ?_⟩
  obtain ⟨g,hg⟩ := bootstrap hn card good (by linarith only [hr])
    (by linarith only [lr,hr]) t
  obtain ⟨q,hq⟩ := hg.repeat_degree (B := Fin c) (by rw [Nat.card_fin])
  have mt : t ≤ m*m*t := by
    have mp : 0 < m := by omega
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos mp mp)
  refine ⟨_, mt, q, fun d hd => ?_⟩
  simpa only [Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hq.sums (by positivity) d hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
