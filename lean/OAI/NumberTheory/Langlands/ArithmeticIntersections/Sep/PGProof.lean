module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawXPG.RawPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawPG.RawPG
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rectangle.PGPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Priced PG from a nearly optimizing sector, then limit. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Finset Filter Tensor
open scoped BigOperators Topology

namespace Rectangle

private theorem tent {Ω : Type} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ)
    (t : PGTest) (n : ℕ) (p : ℝ)
    (mean : 𝔼 ω, g ω = n*p)
    (var : 𝔼 ω, (g ω - n*p)^2 ≤ n*p) :
    t.bound n p ≤ 𝔼 ω, t.fn (g ω) := by
  have v : 𝔼 ω, |g ω - n*p| ≤ Real.sqrt (n*p) := by
    apply Real.le_sqrt_of_sq_le
    have m := expect_mul_sq_le_sq_mul_sq univ (fun ω ↦ |g ω - n*p|) (fun _ ↦ 1)
    refine le_trans ?_ var
    simpa using m
  have b : 𝔼 ω, |g ω - t.b| ≤ Real.sqrt (n*p) + |n*p - t.b| := by
    refine le_trans (expect_le_expect fun ω _ ↦ abs_sub_le _ (n*p) _) ?_
    rw [expect_add_distrib, Fintype.expect_const]
    gcongr
  simp only [PGTest.fn, PGTest.bound, expect_sub_distrib, ← mul_expect, mean]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left b t.hd) _

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] [Nonempty K]

private theorem split (j : J) (k : K) (x : K → ℝ) (g : (J → Equiv.Perm K) → ℝ)
    (hg : ∀ π σ, (∀ i, i ≠ j → π i = σ i) → g π = g σ) :
    (𝔼 π : J → Equiv.Perm K, x (π j k) * g π) = (𝔼 r, x r) * 𝔼 π, g π := by
  have h (r : K) : (𝔼 π : J → Equiv.Perm K, x (π j k) * g π) =
      𝔼 π : J → Equiv.Perm K, x (π j r) * g π := by
    let s (i : J) : Equiv.Perm K := if i = j then Equiv.swap r k else 1
    apply Fintype.expect_equiv (Equiv.mulRight s)
    intro π
    change _ = x (π j (s j r)) * g (π*s)
    congr 1
    · simp [s]
    · exact hg _ _ (fun i e ↦ by simp [s,e])
  calc
    _ = 𝔼 r, 𝔼 π : J → Equiv.Perm K, x (π j r) * g π :=
      (Fintype.expect_const (ι := K) _).symm.trans (expect_congr rfl fun r _ ↦ h r)
    _ = _ := by
      rw [expect_comm, mul_expect]
      refine expect_congr rfl fun π _ ↦ ?_
      rw [← expect_mul]
      congr 1
      exact Fintype.expect_equiv (π j) _ _ (fun _ ↦ rfl)

private theorem column (k : K) (x : J → K → ℝ) (p : ℝ) (t : PGTest)
    (hx : ∀ j r, x j r = 0 ∨ x j r = 1)
    (hp : ∀ j, (𝔼 r, x j r) = p) :
    t.bound (Fintype.card J) p ≤ 𝔼 π : J → Equiv.Perm K, t.fn (∑ j, x j (π j k)) := by
  have h (j : J) : (𝔼 π : J → Equiv.Perm K, x j (π j k)) = p := by
    simpa [hp] using split j k (x j) (fun _ ↦ 1) (by intros; rfl)
  apply tent
  · simp only [expect_sum_comm, h, sum_const, card_univ, nsmul_eq_mul]
  rw [show (Fintype.card J : ℝ) * p = ∑ _ : J, p by simp]
  simp only [← sum_sub_distrib, sq, sum_mul_sum, expect_sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have q (r : K) : (x j r - p) * (x j r - p) = x j r - (2*p) * x j r + p^2 := by
      rcases hx j r with e|e <;> rw [e] <;> ring
    simp only [q, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      Fintype.expect_const, h]
    linarith [sq_nonneg p]
  · intro i _ e
    rw [split j k (fun r ↦ x j r - p) _ (fun π σ m ↦ by rw [m _ e])]
    rw [expect_sub_distrib, hp, Fintype.expect_const, sub_self, zero_mul]

-- Penalize words outside a good set by a sufficiently negative number.
private theorem penalty {A : Type} [Finite A] (P : A → Prop) (E : (J → A) → ℝ)
    (d : ℝ) (h : ∀ c, (∀ j, P (c j)) → d ≤ E c) :
    ∃ f : A → ℝ, (∀ a, P a → 0 ≤ f a) ∧ ∀ c, (∑ j, f (c j)) + d ≤ E c := by
  classical
  obtain ⟨b,hb⟩ := Set.finite_range E |>.bddBelow
  let f a := if P a then 0 else min 0 (b - d)
  have m a : f a ≤ 0 := by unfold f; split <;> simp
  refine ⟨f, fun a ha ↦ by simp [f,ha], fun c ↦ ?_⟩
  by_cases hc : ∀ j, P (c j)
  · simpa [f,hc] using h c hc
  obtain ⟨j,hj⟩ := not_forall.mp hc
  refine le_trans ?_ (hb (Set.mem_range_self c))
  rw [← add_sum_erase _ _ (mem_univ j), ← le_sub_iff_add_le]
  refine le_trans (add_le_of_nonpos_right (sum_nonpos (fun _ _ ↦ m _))) ?_
  simp [f,hj]

variable {F R B C I : Type} [Field F] [Fintype R] [Fintype B] [Fintype C] [Fintype I]

private def bonus (χ : I → C → ℝ) (g : I → ℝ → ℝ) (c : J → C) : ℝ :=
  ∑ i, g i (∑ j, χ i (c j))

variable {X : Tri F R B C} {E : Type} [PseudoMetricSpace E]
variable {rwy : Runway E} (D : Format E B) {p : Price E F} {τ : Tariff F}

private theorem approx (V : rwy.VolLaw p τ) (S : p.ScoreLaw τ) (hX : X.Sound) (l : ℝ)
    (χ : I → C → ℝ) (hx : ∀ i c, χ i c = 0 ∨ χ i c = 1)
    (b : ℝ) (hb : b < rwy.priced p D X l) :
    PGMulti (Fintype.card J) fun g ↦
      rwy.priced p (.pi fun _ ↦ D) ((X.pow J).bump (bonus χ g)) l - Fintype.card J * b := by
  obtain ⟨L,_,_,_,w,hw⟩ := protected_power D V S hX l b hb
  let q i := 𝔼 k, χ i (w k)
  refine ⟨q, fun i ↦ ⟨?_,?_⟩, fun t ↦ ?_⟩
  · refine expect_nonneg fun k _ ↦ ?_
    rcases hx i (w k) with e|e <;> simp [e]
  · refine expect_le univ_nonempty fun k _ ↦ ?_
    rcases hx i (w k) with e|e <;> simp [e]
  let g : (J → C) → ℝ := bonus χ fun i ↦ (t i).fn
  let d := Fintype.card L * ∑ i, (t i).bound (Fintype.card J) (q i)
  let P (a : L → C) := ∃ π : Equiv.Perm L, a = w ∘ π
  let E (c : J → L → C) := 𝔼 π : J → Equiv.Perm L, ∑ k, g (fun j ↦ c j (π j k))
  have hgood : ∀ c, (∀ j, P (c j)) → d ≤ E c := by
    intro c hc
    simp only [E, g, bonus, expect_sum_comm]
    refine le_trans ?_ (sum_le_sum (f := fun _ ↦ ∑ i, (t i).bound (Fintype.card J) (q i)) ?_)
    · simp [d]
    intro k _
    refine sum_le_sum fun i _ ↦ column k (fun j r ↦ χ i (c j r)) _ _ (fun _ _ ↦ hx ..) ?_
    intro j
    obtain ⟨π,e⟩ := hc j
    rw [e]
    exact Fintype.expect_equiv π _ _ (fun _ ↦ rfl)
  obtain ⟨f,hf,hE⟩ := penalty P E d hgood
  have hfb := hw f (fun π ↦ hf _ ⟨π,rfl⟩)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card L : ℝ) by positivity)
  rw [mul_sub, mul_left_comm (Fintype.card L : ℝ) (Fintype.card J), le_sub_iff_add_le,
    add_comm]
  refine le_trans ?_ (compare D V S hX l f g d id hE)
  exact add_le_add (mul_le_mul_of_nonneg_left hfb (by positivity)) (le_refl _)

private theorem pg_price (V : rwy.VolLaw p τ) (S : p.ScoreLaw τ) (hX : X.Sound) (l : ℝ)
    (χ : I → C → ℝ) (hx : ∀ i c, χ i c = 0 ∨ χ i c = 1) :
    PGMulti (Fintype.card J) fun g ↦
      rwy.priced p (.pi fun _ ↦ D) ((X.pow J).bump (bonus χ g)) l -
        Fintype.card J * rwy.priced p D X l := by
  refine PGMulti.limit (l := 𝓝[<] (rwy.priced p D X l))
    (eventually_mem_nhdsWithin.mono fun b hb ↦ approx (J := J) D V S hX l χ hx b hb) ?_
  intro g
  exact tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_const_nhds.mul tendsto_id))

private theorem pg_raw (V : rwy.VolLaw p τ) (S : p.ScoreLaw τ) (hX : X.Sound)
    (χ : I → C → ℝ) (hx : ∀ i c, χ i c = 0 ∨ χ i c = 1) :
    PGMulti (Fintype.card J) fun g ↦
      (rwy.ofPrice p).val (.pi fun _ ↦ D) ((X.pow J).bump (bonus χ g)) -
        Fintype.card J * (rwy.ofPrice p).val D X := by
  refine PGMulti.limit (l := atTop)
    (Eventually.of_forall fun l ↦ pg_price (J := J) D V S hX l χ hx) ?_
  intro g
  refine (V.tendsto _ ((hX.pow J).bump (bonus χ g)) |>.sub
    ((V.tendsto _ hX).const_mul (Fintype.card J : ℝ))).congr' ?_
  apply Eventually.of_forall
  intro l
  simp only [Runway.net, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  ring

end Rectangle

public theorem proveRawXPG [VolXAPI] [ScoreAPI] : RawXPG := by
  constructor
  intro E _ r F _ p hr hp R B C _ _ _ D X hX I J _ _ _ χ hx
  exact Rectangle.pg_raw D (VolXAPI.price hr hp rfl) hp.toLaw.score hX χ hx

-- Specialization to the legacy plane and singleton bath.
private def plane : Runway ℂ := ⟨Complex.ofReal⟩

private theorem plane_val {F R B C : Type} [Field F] [Fintype R] [Fintype B] [Fintype C]
    (p : Price ℂ F) (X : Tri F R B C) :
    (plane.ofPrice p).val (.single Complex.I) X = (Raw.ofPrice p).val X := by
  rfl

public theorem proveRawPG [RawXPG] : RawPG := by
  constructor
  intro F _ p hp R B C _ _ _ X hX I J _ _ _ χ hx
  have h := RawXPG.price (r := plane) Complex.isometry_ofReal hp (.single Complex.I) hX I J χ hx
  have e : (Format.pi (fun _ : J ↦ .single Complex.I) : Format ℂ (J → B)) =
      .single Complex.I := by
    ext
    simp [funext_iff]
    grind
  simpa only [e, plane_val] using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
