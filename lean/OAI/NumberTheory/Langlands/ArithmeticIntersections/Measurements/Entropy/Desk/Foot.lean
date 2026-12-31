module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith

/-!
# One-sided limits and finite clocks

Finite dependence, and linear motion forms with finite dependence (clocks).
Some basic calculus for lower asymptotics.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false


/-- Filter underlying lex. -/
abbrev through : Filter Scale := Scale.lex

/-- Lower bound in limit. -/
def Reaches {ι : Type*} (l : Filter ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, c - ε ≤ f i

namespace Reaches

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : Reaches l f a :=
  fun ε he => h.eventually (le_mem_nhds (by linarith))

lemma const : Reaches l (fun _ => a) a := of_tendsto tendsto_const_nhds

lemma mono (h : Reaches l f a) (k : f ≤ᶠ[l] g) : Reaches l g a :=
  fun ε he => (h ε he).mp (k.mono fun _ hk h' => h'.trans hk)

lemma of_ge (k : ∀ᶠ i in l, a ≤ f i) : Reaches l f a := const.mono k

lemma lower (h : Reaches l f a) (k : b ≤ a) : Reaches l f b := by
  intro ε he; exact (h ε he).mono fun i hi => by linarith

lemma add (h : Reaches l f a) (k : Reaches l g b) :
    Reaches l (fun i => f i + g i) (a + b) := by
  intro ε he
  filter_upwards [h _ (half_pos he), k _ (half_pos he)] with i hi ki
  linarith

lemma sum {J : Type*} {F : J → ι → ℝ} {c : J → ℝ} (s : Finset J)
    (h : ∀ j ∈ s, Reaches l (F j) (c j)) :
    Reaches l (fun i => ∑ j ∈ s, F j i) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (a := 0) (l := l))
  | insert j s hj ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simp_rw [Finset.sum_insert hj]
    exact h.1.add (ih h.2)

lemma le_of_const [l.NeBot] (h : Reaches l (fun _ => b) a) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact sub_le_iff_le_add.mp ((h ε he).exists.choose_spec)

lemma le [l.NeBot] (h : Reaches l f a) (k : Tendsto f l (𝓝 b)) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact sub_le_iff_le_add.mp (ge_of_tendsto k (h ε he))

lemma tendsto (h : Reaches l f a) (k : Reaches l (fun i => -f i) (-a)) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [h _ (half_pos (sub_pos.mpr hb))] with i hi; linarith
  · filter_upwards [k _ (half_pos (sub_pos.mpr hb))] with i hi; linarith

lemma fresh (n : ℕ) {F : Scale → ℝ → ℝ}
    (hf : Scale.Uses n F)
    (h : ∀ᶠ t in atTop, Reaches through (fun σ => F σ t) a) :
    Reaches through (fun σ => F σ (σ n)) a := by
  intro ε he
  refine (Scale.eventually_fresh n (P := fun σ d => a - ε ≤ F σ d) ?_).mpr ?_
  · intro σ δ hd; dsimp; rw [hf hd]
  · exact Scale.free_le_atTop (tendsto_natCast_atTop_atTop.eventually (h.mono
      fun _ ht => ht _ he))

/-- Leverage an inequality at arbitrary large scales,
so any bounded intercept drops out. -/
lemma leverage (C : ℝ)
    (h : ∀ᶠ K in atTop, Reaches l (fun i => K * f i) (K*a - C)) :
    Reaches l f a := by
  intro ε he
  obtain ⟨K,hK,k,Kbig⟩ := (h.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop ((C + 1)/ε)))).exists
  filter_upwards [hK _ zero_lt_one] with i hi
  apply le_of_mul_le_mul_left _ k
  linarith [(div_le_iff₀ he).mp Kbig]

end Reaches

/-- Eventually, dependence only on the first n scales. -/
def Sparse {X : Sort*} (f : Scale → X) : Prop :=
  ∀ᶠ n in atTop, Scale.Uses n f


namespace Sparse

variable {X Y Z : Sort*} {f : Scale → X} {g : Scale → Y}

lemma const (x : X) : Sparse (fun _ => x) := Eventually.of_forall fun _ _ _ _ => rfl

lemma coord (n : ℕ) : Sparse (fun σ => σ n) :=
  (eventually_gt_atTop n).mono fun _ hn _ _ h => h _ hn

lemma map (hf : Sparse f) (φ : X → Y) : Sparse (fun σ => φ (f σ)) :=
  hf.mono fun _ h _ _ k => congrArg φ (h k)

lemma map₂ (hf : Sparse f) (hg : Sparse g) (φ : X → Y → Z) :
    Sparse (fun σ => φ (f σ) (g σ)) :=
  (hf.and hg).mono fun _ h _ _ k => congr (congrArg φ (h.1 k)) (h.2 k)

end Sparse

/-- Clocks form a vector space. -/
def clocks : Submodule ℝ (Scale →ₗ[ℝ] ℝ) where
  carrier := {f | Sparse f}
  zero_mem' := Sparse.const 0
  add_mem' := fun hf hg => Sparse.map₂ hf hg (· + ·)
  smul_mem' := fun c _ hf => Sparse.map hf (c • ·)

/-- Linear forms with finite support. -/
abbrev Clock := ↥clocks

namespace Clock

def read (c : Clock) (σ : Scale) := c.val σ

@[simp] lemma zero (σ) : (0 : Clock).read σ = 0 := rfl

@[simp] lemma add (c d : Clock) (σ) :
    (c + d).read σ = c.read σ + d.read σ := rfl

@[simp] lemma neg (c : Clock) (σ) :
    (-c).read σ = -c.read σ := rfl

@[simp] lemma smul (c : Clock) (a : ℝ) (σ) :
    (a • c).read σ = a * c.read σ := rfl

@[simp] lemma read_add (c : Clock) (σ δ) :
    c.read (σ+δ) = c.read σ + c.read δ := c.val.map_add ..

@[simp] lemma read_smul (c : Clock) (a : ℝ) (σ) :
    c.read (a • σ) = a * c.read σ := c.val.map_smul ..

lemma sparse (c : Clock) : Sparse c.read := c.property

def tick (n : ℕ) : Clock := ⟨
  { toFun := fun σ => σ n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
  Sparse.coord n⟩

@[simp] lemma tick_read (n : ℕ) (σ) : (tick n).read σ = σ n := rfl

end Clock

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
