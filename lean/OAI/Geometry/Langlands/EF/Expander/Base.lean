module

public import OAI.Geometry.Langlands.EF.Expanders
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
namespace OAI.Geometry.Langlands.EF.Expander

open NumberTheory.Langlands

noncomputable section

open Finset
open scoped BigOperators

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

lemma av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : 𝔼 x, f x ≤ 𝔼 x, g x :=
  expect_le_expect fun x _ => h x

lemma av_eq {f g : X → ℝ} (h : ∀ x, f x = g x) : 𝔼 x, f x = 𝔼 x, g x := by
  rw [funext h]

lemma av_pos {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ 𝔼 x, f x :=
  expect_nonneg fun x _ => h x

lemma av_comp (e : X ≃ Y) (f : Y → ℝ) : 𝔼 x, f (e x) = 𝔼 y, f y :=
  Fintype.expect_equiv e _ _ fun _ => rfl

lemma av_shift [AddGroup X] (a : X) (f : X → ℝ) : 𝔼 x, f (x + a) = 𝔼 x, f x :=
  av_comp (Equiv.addRight a) _

lemma av_prod (f : (X × Y) → ℝ) : 𝔼 p, f p = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

lemma av_bool (f : Bool → ℝ) : 𝔼 b, f b = (f false + f true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [add_comm]

lemma av_rigid {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (h' : 𝔼 x, g x ≤ 𝔼 x, f x) (x : X) :
    f x = g x := by
  refine (h x).eq_or_lt.resolve_right fun hl => (not_lt_of_ge h') ?_
  exact expect_lt_expect (fun y _ => h y) ⟨x, mem_univ _, hl⟩

/-- Nonlinear spectral gap bound. -/
def Expands (W : World) (π : I → Equiv.Perm X) (g : ℝ) : Prop :=
  ∀ (d : X → X → ℝ), W.Has d →
    (𝔼 x, 𝔼 y, d x y ^ 2) ≤ g * 𝔼 i, 𝔼 x, d x (π i x) ^ 2

variable {W : World} {π : I → Equiv.Perm X} {g h : ℝ}

lemma Expands.mono (hπ : Expands W π g) (gh : g ≤ h) : Expands W π h :=
  fun d hd => (hπ d hd).trans <| mul_le_mul_of_nonneg_right gh <|
    av_pos fun _ => av_pos fun _ => sq_nonneg _

lemma Expands.reindex (hπ : Expands W π g) (e : J ≃ I) :
    Expands W (fun j => π (e j)) g := by
  intro d hd
  rw [av_comp e (fun i => 𝔼 x, d x (π i x) ^ 2)]
  exact hπ d hd

lemma Expands.transport (hπ : Expands W π g) (e : X ≃ Y) :
    Expands W (fun i => (e.symm.trans (π i)).trans e) g := by
  intro d hd
  refine le_trans ?_ ((hπ _ (W.pull hd e)).trans ?_)
  · apply le_of_eq; symm
    exact Fintype.expect_equiv e _ _ fun x => Fintype.expect_equiv e _ _ fun y => rfl
  · apply le_of_eq; congr 1
    exact av_eq fun i => Fintype.expect_equiv e _ _ fun x => by simp

abbrev F (n : ℕ) := Fin (2 ^ n)

def Graph (W : World) (n l : ℕ) (g : ℝ) : Prop :=
  ∃ π : F l → Equiv.Perm (F n), Expands W π g

variable {n l m p : ℕ}

lemma Expands.graph (hπ : Expands W π g) (hx : Fintype.card X = 2 ^ n)
    (hi : Fintype.card I = 2 ^ l) :
    Graph W n l g :=
  ⟨_, (hπ.transport (Fintype.equivFinOfCardEq hx)).reindex (Fintype.equivFinOfCardEq hi).symm⟩

lemma Graph.obtain (hg : Graph W n l g) (hx : Fintype.card X = 2 ^ n) :
    ∃ π : F l → Equiv.Perm X, Expands W π g := by
  obtain ⟨_, hπ⟩ := hg
  exact ⟨_, hπ.transport (Fintype.equivFinOfCardEq hx).symm⟩

lemma Graph.mono (hg : Graph W n l g) (gh : g ≤ h) : Graph W n l h :=
  hg.imp fun _ hπ => hπ.mono gh

lemma Graph.pad (hg : Graph W n l g) (lp : l ≤ p) : Graph W n p g := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le lp
  obtain ⟨π, hπ⟩ := hg
  have : Expands W (fun i : F l × F q => π i.1) g := by
    intro d hd
    rw [av_prod]
    simpa only [Fintype.expect_const] using hπ d hd
  exact this.graph (by simp [F]) (by simp [F, pow_add])

lemma Graph.complete (W : World) (n : ℕ) : Graph W n n 1 := by
  have : Expands W (fun i : ZMod (2 ^ n) => Equiv.addLeft i) 1 := by
    intro d hd
    rw [one_mul, expect_comm (κ := ZMod (2 ^ n)) _ _ (fun i x => d x (Equiv.addLeft i x) ^ 2)]
    exact le_of_eq (av_eq fun x => (av_shift x (fun y => d x y ^ 2)).symm)
  exact this.graph (ZMod.card _) (ZMod.card _)

lemma expanders (hg : 1 ≤ g) (h : ∀ n, Graph W n l g) : Expanders W := by
  refine ⟨l + 1, 2 * g, by linarith, fun n σ => ?_⟩
  obtain ⟨π, hπ⟩ := h n
  let e : F (l + 1) ≃ Bool × F l :=
    (Fintype.equivFinOfCardEq (by simp [F, pow_succ, mul_comm])).symm
  let π' (i : Bool × F l) := if i.1 = (e 0).1 then σ else π i.2
  suffices Expands W π' (2 * g) from ⟨_, by simp [π'], this.reindex e⟩
  intro d hd
  rw [av_prod, av_bool]
  have : 0 ≤ g * 𝔼 x, d x (σ x) ^ 2 :=
    mul_nonneg (by linarith) (av_pos fun _ => sq_nonneg _)
  cases he : (e 0).1 <;>
    simp [π', he] <;> linarith [hπ d hd]

lemma via2 {Z : Type} {d : Z → Z → ℝ} (hd : W.Has d) (a b c : Z) :
    d a c ^ 2 ≤ 2 * (d a b ^ 2 + d b c ^ 2) := by
  calc
    _ ≤ (d a b + d b c) ^ 2 := by gcongr; exacts [hd.nonneg .., hd.triangle ..]
    _ ≤ _ := by linarith [sq_nonneg (d a b - d b c)]

lemma via3 {Z : Type} {d : Z → Z → ℝ} (hd : W.Has d) (a b c e : Z) :
    d a e ^ 2 ≤ 3 * (d a b ^ 2 + d b c ^ 2 + d c e ^ 2) := by
  calc
    _ ≤ (d a b + d b c + d c e) ^ 2 :=
      pow_le_pow_left₀ (hd.nonneg ..) (by linarith [hd.triangle a c e, hd.triangle a b c]) _
    _ ≤ _ := by
      linarith [sq_nonneg (d a b - d b c), sq_nonneg (d b c - d c e), sq_nonneg (d c e - d a b)]

/-- Outer move of the replacement product. -/
def outer (σ : Y → Equiv.Perm X) : Equiv.Perm (X × Y) where
  toFun p := (σ p.2 p.1, p.2)
  invFun p := ((σ p.2).symm p.1, p.2)
  left_inv _ := by simp
  right_inv _ := by simp

def replacement (σ : Y → Equiv.Perm X) (τ : I → Equiv.Perm Y) :
    Bool × I → Equiv.Perm (X × Y)
  | (false, _) => outer σ
  | (true, i) => Equiv.prodCongr (Equiv.refl X) (τ i)

section
variable [Nonempty X] [Nonempty Y] [Nonempty I]

lemma Expands.replace {σ : Y → Equiv.Perm X} {τ : I → Equiv.Perm Y}
    (hσ : Expands W σ g) (hτ : Expands W τ h) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    Expands W (replacement σ τ) (28 * g * h) := by
  intro d hd
  let H := 𝔼 x, 𝔼 y, 𝔼 b, d (x, y) (x, b) ^ 2
  let V := 𝔼 y, 𝔼 x, 𝔼 a, d (x, y) (a, y) ^ 2
  let E := 𝔼 i, 𝔼 x, 𝔼 y, d (x, y) (x, τ i y) ^ 2
  let D := 𝔼 x, 𝔼 y, d (x, y) (σ y x, y) ^ 2
  have hH : H ≤ h * E := by
    dsimp [E]
    rw [expect_comm, mul_expect]
    exact av_mono fun x => hτ _ (W.pull hd (fun y => (x, y)))
  have edge : (𝔼 y, 𝔼 b, 𝔼 x, d (x, y) (σ b x, y) ^ 2) ≤ 3 * (H + D + H) := by
    refine (av_mono fun y => av_mono fun b => av_mono fun x =>
      via3 hd (x, y) (x, b) (σ b x, b) (σ b x, y)).trans (le_of_eq ?_)
    have re : ∀ y b, (𝔼 x, d (σ b x, b) (σ b x, y) ^ 2) = 𝔼 x, d (x, b) (x, y) ^ 2 :=
      fun y b => av_comp (σ b) (fun x => d (x, b) (x, y) ^ 2)
    have tr : (𝔼 y, 𝔼 b, 𝔼 x, d (x, y) (x, b) ^ 2) = H := by
      conv_lhs => arg 2; ext y; rw [expect_comm]
      exact expect_comm ..
    simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, re, tr]
    rw [expect_comm, expect_comm (ι := Y) (κ := Y), tr]
  have hV : V ≤ g * (3 * (H + D + H)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left edge (by linarith))
    rw [mul_expect]
    exact av_mono fun y => hσ _ (W.pull hd (fun x => (x, y)))
  have tally : (𝔼 i, 𝔼 p, d p (replacement σ τ i p) ^ 2) = (D + E) / 2 := by
    simp only [av_prod, av_bool, replacement, Fintype.expect_const]
    rfl
  rw [tally]
  calc
    _ ≤ 2 * (V + H) := by
      simp only [av_prod]
      rw [expect_comm]
      refine (av_mono fun y => av_mono fun x => av_mono fun a => av_mono fun b =>
        via2 hd (x, y) (a, y) (a, b)).trans (le_of_eq ?_)
      simp only [← mul_expect, expect_add_distrib, Fintype.expect_const]
      rw [expect_comm (κ := X) (f := fun y a => 𝔼 b, d (a, y) (a, b) ^ 2)]
    _ ≤ 2 * (g * (3 * (H + D + H)) + g * H) := by
      have : 0 ≤ H := av_pos fun _ => av_pos fun _ => av_pos fun _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_left (add_le_add hV (le_mul_of_one_le_left this hg)) (by norm_num)
    _ ≤ _ := by
      have hd0 : 0 ≤ D := av_pos fun _ => av_pos fun _ => sq_nonneg _
      have hg0 : 0 ≤ g := by linarith
      linarith only [mul_le_mul_of_nonneg_left hH hg0,
        mul_nonneg (show 0 ≤ 14 * h - 6 by linarith) (mul_nonneg hg0 hd0)]

end

lemma Graph.replace (hg : Graph W n m g) (hh : Graph W m p h) (g1 : 1 ≤ g) (h1 : 1 ≤ h) :
    Graph W (n + m) (p + 1) (28 * g * h) := by
  obtain ⟨_, hσ⟩ := hg
  obtain ⟨_, hτ⟩ := hh
  exact (hσ.replace hτ g1 h1).graph (by simp [F, pow_add]) (by simp [F, pow_succ, mul_comm])

end

/-! ## Lazy graph powers amplify expansion -/
noncomputable section

open Finset
open scoped BigOperators

variable {X : Type} [Fintype X] [Nonempty X] {W : World} {g : ℝ} {n l : ℕ}

section
variable {Z : Type} [MetricSpace Z] [CAT0 Z]

lemma halfway (x y : Z) : ∃ m, ∀ z,
    dist m z ^ 2 ≤ (dist x z ^ 2 + dist y z ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨m, hm⟩ := CAT0.comparison x y (1 / 2) (by norm_num) (by norm_num)
  exact ⟨m, fun z => (hm z).trans (le_of_eq (by ring))⟩

lemma average (f : F l → Z) : ∃ m, ∀ z, dist m z ^ 2 ≤ 𝔼 i, dist (f i) z ^ 2 := by
  induction l with
  | zero =>
    refine ⟨f 0, fun z => le_expect univ_nonempty fun i _ => ?_⟩
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
  | succ l ih =>
    let e : Bool × F l ≃ F (l + 1) :=
      Fintype.equivFinOfCardEq (by simp [F, pow_succ, mul_comm])
    obtain ⟨x, hx⟩ := ih (fun i => f (e (false, i)))
    obtain ⟨y, hy⟩ := ih (fun i => f (e (true, i)))
    obtain ⟨m, hm⟩ := halfway x y
    refine ⟨m, fun z => ?_⟩
    rw [← av_comp e, av_prod, av_bool]
    linarith [hm z, hx z, hy z, sq_nonneg (dist x y)]

def lazyStep (π : F l → Equiv.Perm X) : Bool × F l → Equiv.Perm X
  | (false, _) => Equiv.refl X
  | (true, i) => π i

def q (f : X → Z) : ℝ := 𝔼 x, 𝔼 y, dist (f x) (f y) ^ 2

omit [Nonempty X] [CAT0 Z] in
lemma q_pos (f : X → Z) : 0 ≤ q f :=
  av_pos fun _ => av_pos fun _ => sq_nonneg _

variable {π : F l → Equiv.Perm X}

lemma contract (hπ : Expands W π g) (hg : 1 ≤ g)
    (hz : W.Has (dist (α := Z))) (f : X → Z) :
    ∃ u : X → Z, (∀ x z, dist (u x) z ^ 2 ≤ 𝔼 i, dist (f (lazyStep π i x)) z ^ 2) ∧
      4 * g * q u ≤ 4 * g * q f - q f := by
  choose m hm using fun x i => halfway (f x) (f (π i x))
  choose u hu using fun x => average (m x)
  let e := 𝔼 i, 𝔼 x, dist (f x) (f (π i x)) ^ 2
  have step (x : X) (z : Z) : dist (u x) z ^ 2 ≤
      (𝔼 i, dist (f (lazyStep π i x)) z ^ 2) - (𝔼 i, dist (f x) (f (π i x)) ^ 2) / 4 := by
    refine (hu x z).trans ((av_mono (fun i => hm x i z)).trans ?_)
    rw [av_prod, av_bool]
    simp only [lazyStep, Equiv.refl_apply, expect_sub_distrib, ← expect_div, expect_add_distrib]
    exact le_rfl
  refine ⟨u, fun x z => (step x z).trans (sub_le_self _
    (div_nonneg (av_pos fun i => sq_nonneg _) (by norm_num))), ?_⟩
  have row (z : Z) : (𝔼 x, dist (u x) z ^ 2) ≤ (𝔼 x, dist (f x) z ^ 2) - e / 4 := by
    refine (av_mono (fun x => step x z)).trans (le_of_eq ?_)
    rw [expect_sub_distrib, ← expect_div, expect_comm, expect_comm (κ := F l)]
    simp only [av_comp _ (fun x => dist (f x) z ^ 2), Fintype.expect_const]
    rfl
  have two : q u ≤ q f - e / 4 - e / 4 := by
    unfold q
    rw [expect_comm]
    refine (av_mono fun y => row (u y)).trans ?_
    rw [expect_sub_distrib, Fintype.expect_const, expect_comm]
    gcongr ?_ - _
    rw [← Fintype.expect_const (ι := X) (e / 4), ← expect_sub_distrib]
    apply av_mono; intro x
    simp only [dist_comm (f x)]
    exact row _
  have gap : q f ≤ g * e := hπ _ (W.pull hz f)
  linarith [q_pos f, mul_le_mul_of_nonneg_left two (show 0 ≤ g by linarith)]

end

variable {π : F l → Equiv.Perm X}

/-- Iterating gives decay on iteration scale linear in g. -/
lemma smoothing (hπ : Expands W π g) (hg : 1 ≤ g) (t : ℕ) :
    ∃ σ : F (t * (l + 1)) → Equiv.Perm X,
    ∀ {Z : Type} [MetricSpace Z] [CAT0 Z], W.Has (dist (α := Z)) →
    ∀ f : X → Z,
    ∃ u : X → Z, (∀ x z, dist (u x) z ^ 2 ≤ 𝔼 i, dist (f (σ i x)) z ^ 2) ∧
      (4 * g + t) * q u ≤ 4 * g * q f := by
  induction t with
  | zero =>
    refine ⟨fun _ => Equiv.refl _, fun _ f => ⟨f, fun x z => ?_, ?_⟩⟩ <;>
      simp
  | succ t ih =>
    obtain ⟨σ, hs⟩ := ih
    let e : (Bool × F l) × F (t * (l + 1)) ≃ F ((t + 1) * (l + 1)) :=
      Fintype.equivFinOfCardEq (by simp [F, Nat.succ_mul, pow_add]; ring)
    refine ⟨fun i => (lazyStep π (e.symm i).1).trans (σ (e.symm i).2), ?_⟩
    intro Z _ _ hz f
    obtain ⟨v, row, hv⟩ := hs hz f
    obtain ⟨u, step, hu⟩ := contract hπ hg hz v
    refine ⟨u, fun x z => (step x z).trans ?_, ?_⟩
    · rw [← av_comp e, av_prod (X := Bool × F l)]
      simpa only [Equiv.symm_apply_apply, Equiv.trans_apply] using
        av_mono (fun i => row (lazyStep π i x) z)
    · have hd : q u ≤ q v := le_of_mul_le_mul_left
        (hu.trans (sub_le_self _ (q_pos v))) (by linarith)
      push_cast
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (t : ℝ) + 1 by positivity)]

lemma Graph.amplify (h : Graph W n l g) (hg : 1 ≤ g) (t : ℕ) (ht : 24 * g ≤ t) :
    Graph W n (t * (l + 1)) 12 := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨σ, hs⟩ := smoothing hπ hg t
  refine ⟨σ, fun d hd => ?_⟩
  obtain ⟨Z, _, _, hz, f, hf⟩ := W.realize hd
  obtain ⟨u, row, hu⟩ := hs hz f
  have dev : (𝔼 x, dist (u x) (f x) ^ 2) ≤ 𝔼 i, 𝔼 x, d x (σ i x) ^ 2 := by
    refine (av_mono fun x => row x (f x)).trans (le_of_eq ?_)
    rw [expect_comm]
    exact av_eq fun i => av_eq fun x => by rw [hf, dist_comm]
  have pair : q f ≤ 3 * ((𝔼 x, dist (u x) (f x) ^ 2) + q u + (𝔼 x, dist (u x) (f x) ^ 2)) := by
    refine (av_mono fun x => av_mono fun y => via3 hz (f x) (u x) (u y) (f y)).trans
      (le_of_eq ?_)
    simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, dist_comm (f _) (u _), q]
  have gap : 6 * q u ≤ q f := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * g by linarith)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith) (q_pos u)).trans hu
  rw [show (𝔼 x, 𝔼 y, d x y ^ 2) = q f by simp [hf, q]]
  linarith only [dev, pair, gap]

/-- Vertex log growth faster than gap loss; bounded increase in degree log. -/
def Growth (W : World) : Prop :=
  ∃ (r h : ℕ) (c : ℝ), 1 ≤ c ∧ c < r ∧
    ∀ (n l : ℕ) (g : ℝ), 1 ≤ g → Graph W n l g → Graph W (n * r) (l + h) (g * c)

open Filter Topology

lemma Growth.seed (hw : Growth W) (A : ℕ) :
    ∃ B d, A * (d + 2) ≤ B ∧ Graph W B d 12 := by
  obtain ⟨r, h, c, hc, cr, step⟩ := hw
  have cp : 0 < c := by linarith
  have rp : 0 < (r : ℝ) := cp.trans cr
  have r0 : 0 ≤ c / r := by positivity
  have r1 : c / r < 1 := (div_lt_one rp).mpr cr
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  have u := tendsto_self_mul_const_pow_of_lt_one r0 r1
  have v : Tendsto (fun m : ℕ => (A : ℝ) * (25 * (c / r) ^ m * (1 + m * h + 1) + 2 * (c / r) ^ m))
      atTop (𝓝 0) := by
    convert ((t.const_mul 52).add (u.const_mul (25 * (h : ℝ)))).const_mul (A : ℝ) using 1
    · ext m; ring
    · simp
  obtain ⟨m, hm⟩ := (v.eventually (ge_mem_nhds zero_lt_one)).exists
  have raw (a : ℕ) : Graph W (r ^ a) (1 + a * h) (c ^ a) := by
    induction a with
    | zero => simpa using Graph.complete W 1
    | succ a ih =>
      rw [pow_succ, Nat.succ_mul, ← add_assoc, pow_succ]
      exact step _ _ _ (one_le_pow₀ hc) ih
  let p := ⌈24 * c ^ m⌉₊
  have m1 : 1 ≤ c ^ m := one_le_pow₀ hc
  refine ⟨_, _, ?_, (raw m).amplify m1 p (Nat.le_ceil _)⟩
  have hp : (p : ℝ) ≤ 25 * c ^ m := by
    have : (p : ℝ) < 24 * c ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc
    _ ≤ A * (25 * c ^ m * (1 + m * h + 1) + 2 * c ^ m) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← div_le_one (pow_pos rp m), mul_div_assoc, add_div, mul_div_right_comm,
        mul_div_assoc, mul_div_assoc, ← div_pow]
      exact hm

lemma Growth.expanders (hw : Growth W) : Expanders W := by
  obtain ⟨B, d, hB, seed⟩ := hw.seed (24 * 4032)
  have bp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have big (n : ℕ) (hn : B ≤ n) : Graph W n (d + 1) 4032 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have small : Graph W (n - B) B 12 := by
        rcases le_total B (n - B) with h | h
        · have hg := ih (n - B) (by omega) h
          exact (hg.amplify (by norm_num) (24 * 4032) (by norm_num)).pad hB
        · exact ((Graph.complete W _).pad h).mono (by norm_num)
      convert small.replace seed (by norm_num) (by norm_num) using 1
      · omega
      · norm_num
  apply Expander.expanders (l := B) (g := 4032) (by norm_num)
  intro n
  rcases le_total B n with h | h
  · exact (big n h).pad (by omega)
  · exact ((Graph.complete W _).pad h).mono (by norm_num)

end

/-! ## Tensor growth by matrix inequality -/
noncomputable section

open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev M (I : Type) := Matrix I I Bit
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev BasisUnit (I : Type) [Fintype I] [DecidableEq I] := (M I)ˣ
abbrev E (i j : I) : M I := Matrix.single i j 1

/-- Average squared translation cost. -/
def L {G : Type} [Fintype G] [Add G] (d : G → G → ℝ) (a : G) : ℝ :=
  𝔼 x, d x (x + a) ^ 2

abbrev Bases (I : Type) [Fintype I] [DecidableEq I] := BasisUnit I × BasisUnit I

def atom (b : Bases I) (i : I) : M I := (b.1 : M I) * E i i * (b.2 : M I)

def diagonal (b : Bases I) : BasisUnit I := b.1 * b.2

variable {s : ℕ}

def MatrixBound (W : World) (ν : F s → Bases I) (c : ℝ) : Prop :=
  ∀ (d : M I → M I → ℝ), W.Has d →
    (𝔼 j, L d (diagonal (ν j))) ≤ c * 𝔼 j, 𝔼 i, L d (atom (ν j) i)

abbrev Child (n : ℕ) := Fin n → Bit
abbrev Parent (I : Type) (n : ℕ) := Matrix I (Fin n) Bit
abbrev Rest (i : I) (n : ℕ) := {a : I // a ≠ i} → Child n

variable {n l : ℕ} {W : World} {c g : ℝ}

def act (u : BasisUnit I) : Equiv.Perm (Parent I n) where
  toFun x := (u : M I) * x
  invFun x := (↑u⁻¹ : M I) * x
  left_inv x := by simp [← Matrix.mul_assoc]
  right_inv x := by simp [← Matrix.mul_assoc]

def rows (i : I) : Rest i n × Child n ≃ Parent I n :=
  ((Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun _ => Child n)).symm).trans Matrix.of

lemma rows_shift (i : I) (r t : Rest i n) (x y : Child n) :
    rows i (r, x) + E i i * rows i (t, y) = rows i (r, x + y) := by
  ext j k
  rw [Matrix.add_apply]
  by_cases h : j = i
  · subst j
    simp [E, rows, Matrix.mul_apply, Matrix.single, Equiv.piSplitAt_symm_apply]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
    simp [rows, Equiv.piSplitAt_symm_apply, h]

def cell (u : BasisUnit I) (i : I) : Rest i n × Child n ≃ Parent I n :=
  (rows i).trans (act u)

lemma atom_shift (b : Bases I) (i : I) (r t : Rest i n) (x y : Child n) :
    cell b.1 i (r, x) + atom b i * cell b.2⁻¹ i (t, y) = cell b.1 i (r, x + y) := by
  change (b.1 : M I) * rows i (r, x) +
    ((b.1 : M I) * E i i * b.2.val) * ((↑(b.2⁻¹) : M I) * rows i (t, y)) =
    _ * rows i (r, x + y)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc b.2.val, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_add, rows_shift]

def liftMove (b : Bases I) (i : I) (σ : Equiv.Perm (Child n)) : Equiv.Perm (Parent I n) :=
  ((cell b.1 i).symm.trans (Equiv.prodCongr (Equiv.refl _) σ)).trans (cell b.1 i)

variable {d : Parent I n → Parent I n → ℝ}

/-- Changing along the chosen basis direction costs at most the lifted edge energy
times the child's Poincaré constant. -/
lemma atom_bound (hd : W.Has d) {π : F l → Equiv.Perm (Child n)} (hπ : Expands W π g)
    (b : Bases I) (i : I) :
    (𝔼 t, L d (atom b i * t)) ≤ g * 𝔼 j, 𝔼 x, d x (liftMove b i (π j) x) ^ 2 := by
  let p := cell (n := n) b.1 i
  calc
    _ = 𝔼 r, 𝔼 x, 𝔼 y, d (p (r, x)) (p (r, y)) ^ 2 := by
      unfold L
      rw [expect_comm, ← av_comp p, av_prod]
      refine av_eq fun r => av_eq fun x => ?_
      rw [← av_comp (cell b.2⁻¹ i), av_prod]
      simp only [p, atom_shift, Fintype.expect_const]
      exact av_comp (Equiv.addLeft x) (fun y => d (p (r, x)) (p (r, y)) ^ 2)
    _ ≤ 𝔼 r, g * 𝔼 j, 𝔼 x, d (p (r, x)) (p (r, π j x)) ^ 2 :=
      av_mono fun r => hπ _ (W.pull hd (fun x => p (r, x)))
    _ = _ := by
      rw [← mul_expect, expect_comm]
      congr 1
      refine av_eq fun j => ?_
      rw [← av_comp p, av_prod]
      exact av_eq fun r => av_eq fun x => by simp [liftMove, p]

/-- Pull back and then average the matrix inequality. -/
lemma transfer {ν : F s → Bases I} (hc : MatrixBound W ν c) (hd : W.Has d)
    (t : Parent I n) :
    (𝔼 j, L d ((diagonal (ν j)).val * t)) ≤ c * 𝔼 j, 𝔼 i, L d (atom (ν j) i * t) := by
  let f (x : Parent I n) := fun a b : M I => d (x + a * t) (x + b * t)
  have avg (m : M I) : (𝔼 x, L (f x) m) = L d (m * t) := by
    unfold L
    rw [expect_comm]
    suffices ∀ a : M I, (𝔼 x, f x a (a + m) ^ 2) = 𝔼 x, d x (x + m * t) ^ 2 by
      simp only [this, Fintype.expect_const]
    intro a
    simp only [f, Matrix.add_mul, ← add_assoc]
    exact av_shift (a * t) (fun x => d x (x + m * t) ^ 2)
  have hh := av_mono fun x => hc (f x) (W.pull hd (fun a => x + a * t))
  rw [expect_comm, ← mul_expect, expect_comm (ι := Parent I n)] at hh
  have rhs (j : F s) : (𝔼 x, 𝔼 i, L (f x) (atom (ν j) i)) = 𝔼 i, L d (atom (ν j) i * t) := by
    rw [expect_comm]
    exact av_eq fun i => avg _
  simpa only [rhs, avg] using hh

lemma lift_expand {ν : F s → Bases I} (hc : MatrixBound W ν c) (hc0 : 0 ≤ c)
    {π : F l → Equiv.Perm (Child n)} (hπ : Expands W π g) :
    Expands W (fun p : F s × I × F l => liftMove (ν p.1) p.2.1 (π p.2.2)) (g * c) := by
  intro d hd
  have diag (u : BasisUnit I) : (𝔼 t, L d (u.val * t)) = 𝔼 x, 𝔼 y, d x y ^ 2 := by
    unfold L
    rw [expect_comm]
    exact av_eq fun x => av_comp ((act u).trans (Equiv.addLeft x)) (fun y => d x y ^ 2)
  have h := av_mono fun t => transfer hc hd t
  rw [expect_comm, ← mul_expect, expect_comm (ι := Parent I n)] at h
  simp only [diag, Fintype.expect_const] at h
  rw [mul_comm g, mul_assoc, av_prod]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc0)
  rw [mul_expect]
  refine av_mono fun j => ?_
  rw [expect_comm, av_prod, mul_expect]
  exact av_mono (atom_bound hd hπ (ν j))

lemma MatrixBound.growth {ν : F s → Bases I} (hc : MatrixBound W ν c) (hc1 : 1 ≤ c)
    (cr : c < Fintype.card I) (p : ℕ) (hr : Fintype.card I = 2 ^ p) :
    Growth W := by
  refine ⟨_, s + p, c, hc1, cr, ?_⟩
  intro n l g _ hg
  have hcard : Fintype.card (Child n) = 2 ^ n := by simp [Child, Bit, ZMod.card]
  obtain ⟨π, hπ⟩ := hg.obtain hcard
  apply (lift_expand hc (by linarith) hπ).graph
  · rw [← Fintype.card_congr (Matrix.of : (I → Child n) ≃ Parent I n)]
    rw [Fintype.card_fun, hcard, pow_mul]
  · simp only [Fintype.card_prod, F, Fintype.card_fin, hr, pow_add]
    ac_rfl

end
end OAI.Geometry.Langlands.EF.Expander
