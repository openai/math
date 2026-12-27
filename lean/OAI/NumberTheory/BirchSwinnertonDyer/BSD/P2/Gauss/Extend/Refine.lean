module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Initial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Growth.Refine

/-!
# Forcing additivity on tensor products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

-- Uniform blocks of assumptions in this proof.

variable {d : Type} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
    [Length C] [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C]
variable {p : SVal d} {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}
  {x y z : Term d C} {q : Term d C → ℝ} {a b c r k : ℝ}

open Filter Topology Growth

/-- Gauges for the argument over a fixed set s. Functions defined everywhere,
conditions localized only as needed (price and sum laws on s). -/
structure Good (p : SVal d) (s : Finset (Point d)) (k : ℝ) (q : Term d C → ℝ) : Prop
    extends Scale q where
  yields {x y : _} (h : Yields x y) : q y ≤ q x
  price {x : _} {a : _} (hx : Here s x) (h : Price p x a) : q x = a
  triangle : Quasi q s k

lemma good_cost (hp : Scalar p) (safe : ∀ X : C, Safe p X) (hs : OK s)
    (hb : Allows p s k) (pos : 0 ≤ k) :
    Good p s (3*k) (cost p : Term d C → ℝ) :=
  let h := cost_core hp safe
  ⟨⟨h.nonneg,h.price (.one hp),h.mul⟩, h.yields, fun _ => h.price, cost_quasi hp hs hb pos⟩

omit [TensorExact C] [Length.Multiplicative C] in
lemma good_limit [TensorExact C] [Length.Multiplicative C]
    {p : SVal d} {s : Finset (Point d)} {q : Term d C → ℝ} {k : ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → Term d C → ℝ}
    (h : ∀ i, Good p s k (g i)) (lim : ∀ x, Tendsto (g · x) l (𝓝 (q x))) :
    Good p s k q where
  nonneg x := ge_of_tendsto' (lim x) (fun i => (h i).nonneg x)
  one := tendsto_nhds_unique (lim _) (by simp [fun i => (h i).one])
  yields e := le_of_tendsto_of_tendsto' (lim _) (lim _) (fun i => (h i).yields e)
  price {x} _ hx e := tendsto_nhds_unique (lim x) (by simp [fun i => (h i).price hx e])
  mul x y := le_of_tendsto_of_tendsto' (lim _) ((lim x).mul (lim y)) (fun i => (h i).mul x y)
  triangle x y z e := le_of_tendsto_of_tendsto' (lim z) (((lim x).max (lim y)).const_mul _)
    (fun i => (h i).triangle e)

lemma minimal_good (hq : Good p s k q) :
    ∃ g : Term d C → ℝ, g ≤ q ∧ Minimal (Good p s k) g := by
  refine zorn_le_nonempty₀ (α := (Term d C → ℝ)ᵒᵈ) {g | Good p s k g} ?_ q hq
  intro K sub chain y hy
  have : Nonempty K := ⟨⟨y,hy⟩⟩
  have : IsDirectedOrder K := chain.directedOn.isDirectedOrder
  let f (g : K) : Term d C → ℝ := g.val
  have h (g) : Good p s k (f g) := sub g.2
  have bdd (x) : BddBelow (Set.range (f · x)) :=
    ⟨0,by rintro _ ⟨g,rfl⟩; exact (h g).nonneg x⟩
  exact ⟨_,good_limit h (fun x => tendsto_atTop_ciInf (fun i j e => (show f j ≤ f i from e) x) (bdd x)),
    fun g hg x => ciInf_le (bdd x) ⟨g,hg⟩⟩

section
variable (hp : Scalar p) (m : Minimal (Good p s k) q)
include hp m

/-- Saturation step. -/
lemma saturate (u : Term d C) (hu : Here s u)
    (paid : ∀ {x a}, Here s x → Price p x a → ∀ n : ℕ, q (x*u^n) = a*q u^n) (x) :
    q (x*u) = q x * q u := by
  have h := m.1.toScale
  refine le_antisymm (h.mul ..) ?_
  rcases (h.nonneg u).eq_or_lt with e|pos
  · rw [← e, mul_zero]; exact h.nonneg _
  have hom (n : ℕ) : q (u^n) = q u ^ n := by simpa using paid .one (.one hp) n
  have good : Good p s k (sat q u) := by
    refine ⟨h.sat_scale pos hom,
      fun e => h.sat_mono pos (fun n => m.1.yields (e.mul_right _)),
      fun hx e => h.sat_constant pos (paid hx e), ?_⟩
    intro a b c e
    refine le_of_tendsto_of_tendsto' (h.tendstoSat pos c)
      (((h.tendstoSat pos a).max (h.tendstoSat pos b)).const_mul k) (fun n => ?_)
    rw [max_div_div_right (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (m.1.triangle (e.mul_right (hu.pow n))) (by positivity)
  have eq : sat q u = q := (h.sat_le pos).antisymm (m.2 good (h.sat_le pos))
  simpa [eq] using h.sat_step pos x

lemma first (hy : Here s y) (e : Price p y b) (x) : q (x*y) = q x * q y := by
  refine saturate hp m y hy (fun hx f n => ?_) x
  rw [m.1.price hy e]
  exact m.1.price (hx.mul (hy.pow n)) (f.mul hp (e.pow hp n))

variable (pos : 0 ≤ k)
include pos

lemma homogeneous (x : Term d C) (n : ℕ) : q (x^n) = q x ^ n := by
  have h := m.1.toScale
  have good : Good p s k (root q) := by
    refine ⟨h.root_scale,
      fun e => h.root_mono (fun i => m.1.yields (e.pow i)),
      fun hx e => h.root_constant (fun i => m.1.price (hx.pow i) (e.pow hp i)), ?_⟩
    intro a b c e
    obtain ⟨ha,hb,hc⟩ := e.here
    refine h.root_triangle (fun u v => k * max u v)
      (continuous_const.mul (continuous_fst.max continuous_snd))
      (fun _ _ f g => mul_le_mul_of_nonneg_left (max_le_max f g) pos)
      (fun {_} p _ _ => by rw [← mul_max_of_nonneg _ _ p,mul_left_comm])
      (fun i j l => m.1.triangle (e.mul_right (((ha.pow i).mul (hb.pow j)).mul (hc.pow l))))
  have eq : root q = q := h.root_le.antisymm (m.2 good h.root_le)
  simpa [eq] using h.root_pow x n

theorem multiplicative (hy : Here s y) (x) : q (x*y) = q x * q y := by
  refine saturate hp m y hy (fun hx f n => ?_) x
  rw [mul_comm, first hp m hx f, homogeneous hp m pos, m.1.price hx f, mul_comm]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
