module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree.Tree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar.Event


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P3.Global

namespace Polar

open scoped Topology

/-- Square-root potential (Hajek bound). -/
def v (p : ℝ) := Real.sqrt (p*(1-p))

theorem v_nonneg (p) : 0 ≤ v p := Real.sqrt_nonneg _

variable {p : ℝ}

theorem sq_v (h : p ∈ Set.Icc (0:ℝ) 1) : (v p)^2 = p*(1-p) :=
  Real.sq_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem v_le (h : p ∈ Set.Icc (0:ℝ) 1) : v p ≤ 1 := by
  nlinarith [sq_v h, sq_nonneg (p-1/2)]

theorem min_le_v (h : p ∈ Set.Icc (0:ℝ) 1) : min p (1-p) ≤ v p := by
  rw [min_le_iff]
  by_contra! k
  have := mul_lt_mul'' k.1 k.2 (v_nonneg _) (v_nonneg _)
  nlinarith [sq_v h]

theorem v_compl (p) : v (1-p) = v p := by
  simp [v, mul_comm]

private theorem v_branch (h : p ∈ Set.Icc (0:ℝ) 1) :
    v (p*p) ≤ (3/10 + 6/5*p) * v p := by
  have hp := h.1
  have hs : Real.sqrt (p*(1+p)) ≤ 3/10 + 6/5*p := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (p-7/22)]⟩
  unfold v
  rw [show p*p*(1-p*p) = p*(1+p)*(p*(1-p)) by ring, Real.sqrt_mul (by positivity : 0 ≤ p*(1+p))]
  gcongr

theorem v_contract (h : p ∈ Set.Icc (0:ℝ) 1) :
    v (p*p) + v (2*p-p*p) ≤ 2*(9/10)*v p := by
  have h' : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  have k := v_branch h'
  rw [v_compl p] at k
  rw [show 2*p-p*p = 1 - (1-p)*(1-p) by ring, v_compl]
  linarith [v_branch h]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree
open scoped BigOperators

def z (p : ℝ) : {n : ℕ} → Path n → ℝ
 | 0, _ => p
 | _+1, (false,x) => z p x * z p x
 | _+1, (true,x) => 2*z p x - z p x * z p x

variable {n : ℕ}

lemma z_left (p) (x : Path n) : z p (cons false x) = z p x * z p x := rfl

lemma z_right (p) (x : Path n) : z p (cons true x) = 2*z p x - z p x * z p x := rfl

lemma z_mem (h : p ∈ Set.Icc (0:ℝ) 1) (x : Path n) : z p x ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    obtain ⟨l,r⟩ := ih x
    cases b <;> rw [z] <;> constructor <;> nlinarith

lemma mean_z (p) (n) : 𝔼 x : Path n, z p x = p := by
  induction n with
  | zero => rw [start]; rfl
  | succ n ih =>
    rw [average]
    simp only [z_left,z_right,add_sub_cancel, ← Finset.mul_expect,ih]
    ring

lemma contraction (h : p ∈ Set.Icc (0:ℝ) 1) (n) :
    𝔼 x : Path n, v (z p x) ≤ (9/10)^n * v p := by
  induction n with
  | zero => rw [start,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [average,pow_succ]
    rw [div_le_iff₀ (by norm_num)]
    simp only [z_left,z_right]
    refine (Finset.expect_le_expect fun x _ => v_contract (z_mem h x)).trans ?_
    rw [← Finset.mul_expect]
    linarith

lemma polar (h : p ∈ Set.Icc (0:ℝ) 1) (n) :
    𝔼 x : Path n, v (z p x) ≤ (9/10)^n :=
  (contraction h n).trans (mul_le_of_le_one_right (by positivity) (v_le h))

lemma decay : Tendsto (fun n : ℕ => (9/10:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {ι : Type*}

lemma inject_child {a : Path (n+1) → ι} (h : Function.Injective a) (b) :
    Function.Injective (a ∘ cons b) :=
  h.comp (fun _ _ e => congrArg Prod.snd e)

private lemma support (s : Set ι) (a : Path n → ι) (h : ∀ i, a i ∈ s) (x) :
    DependsOn (root (bit ∘ a) x : Event ι) s := by
  induction n with
  | zero => exact fun _ _ h' => h' _ (h ())
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    intro y z' r
    have k (d) := ih (a ∘ cons d) (fun _ => h _) x r
    cases b
    · exact congrArg₂ (· ⊓ ·) (k false) (k true)
    · exact congrArg₂ (· ⊔ ·) (k false) (k true)

lemma root_P (D : Law ι) (k : ∀ i, D.P (bit i) = p)
    {a : Path n → ι} (h : Function.Injective a) (x) :
    D.P (root (bit ∘ a) x) = z p x := by
  induction n with
  | zero => exact k _
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    let f (b) := root (bit ∘ (a ∘ cons b)) x
    have r (d) : D.P (f d) = z p x := ih (inject_child h d) x
    have s (d) : DependsOn (f d) (Set.range (a ∘ cons d)) :=
      support _ (a ∘ cons d) (Set.mem_range_self) x
    have w : D.P (f false ⊓ f true) = z p x * z p x := by
      rw [D.indep (s _) (s _), r, r]
      rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,e⟩
      cases congrArg Prod.fst (h e)
    cases b
    · exact w
    · change D.P (f false ⊔ f true) = 2*z p x - z p x * z p x
      linarith [D.modLaw (f false) (f true), r false, r true]

/-- A tree bound by submodularity; `G t` describes the allowed states at parameter `t`.
The `good` hypothesis covers all subtrees. -/
lemma upper {L : Type*} [Lattice L] (G : ℝ → L → Prop) (s : ℝ → L → ℝ)
    (pair : ∀ t U V, G t U → G t V → G (t*t) (U ⊓ V) → G (2*t-t*t) (U ⊔ V) →
      s (t*t) (U ⊓ V) + s (2*t-t*t) (U ⊔ V) ≤ s t U + s t V)
    (f : ι → L) (p)
    (good : ∀ {m} {a : Path m → ι}, Function.Injective a → ∀ x, G (z p x) (root (f ∘ a) x))
    {a : Path n → ι} (h : Function.Injective a) :
    𝔼 x, s (z p x) (root (f ∘ a) x) ≤ 𝔼 i, s p (f (a i)) := by
  induction n with
  | zero => rw [start,start]; exact le_rfl
  | succ n ih =>
    rw [average, average (fun i => s p (f (a i)))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    let f' (b) x := s (z p x) (root (f ∘ (a ∘ cons b)) x)
    apply le_trans (b := 𝔼 x, (f' false x + f' true x))
    · exact Finset.expect_le_expect fun x _ =>
        pair _ _ _ (good (inject_child h _) x) (good (inject_child h _) x)
          (good h (cons false x)) (good h (cons true x))
    · rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
      exact add_le_add (ih (inject_child h false)) (ih (inject_child h true))

end Polar
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
