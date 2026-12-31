module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Lor

/-! Families of probes for a rectangle. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

/-- Family of probes. -/
structure Probes (ι I : Type) where
  block : I → Fin 2
  col : I → ι → ℝ

namespace Probes

open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]
variable {I J : Type} [Fintype I] [Fintype J]

def test (X : Probes ι I) : Test ι :=
  ∑ i, probe (X.block i) (X.col i)

def z (X : Probes ι I) (Y : Probes ι J) (κ : Fin 2 → ℝ) (k : I × J) : Test ι :=
  if X.block k.1 = Y.block k.2 then
    Real.sqrt (κ (X.block k.1)) • mix (X.block k.1) (X.col k.1) (Y.col k.2)
  else 0

/-- Cut degree on the rectangle given by functional g. -/
def val (X : Probes ι I) (Y : Probes ι J) (κ : Fin 2 → ℝ)
    (g : Test ι →ₗ[ℝ] ℝ) : Lor (I × J) :=
  (g X.test, g Y.test, fun k => g (X.z Y κ k))

def Supported (X : Probes ι I) (Y : Probes ι J) (h : I × J → ℝ) : Prop :=
  ∀ i j, X.block i ≠ Y.block j → h (i,j) = 0

/-- Allowed charge coefficient. -/
def Allowed (X : Probes ι I) (Y : Probes ι J) (p : Lor (I × J)) : Prop :=
  X.Supported Y p.2.2 ∧ ∃ (s : I → ℝ) (t : J → ℝ),
    (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ t j) ∧ (∑ i, s i) ≤ p.1 ∧ (∑ j, t j) ≤ p.2.1 ∧
    ∀ i j, p.2.2 (i,j)^2 ≤ s i * t j

variable (X : Probes ι I) (Y : Probes ι J)

lemma mem : X.test ∈ tests ι := by
  apply Finset.sum_induction _ (· ∈ tests ι) (@Cone.add _ _ _ _ (tests_cone ι)) ?_
  · exact fun _ _ => probe_mem _ _
  · simpa using probe_mem (ι:=ι) 0 0

lemma exists_eq {M : Test ι} (h : M ∈ tests ι) :
    ∃ X : Probes ι (Fin 2 × ι), X.test = sym M := by
  obtain ⟨v, hv⟩ := exists_sum_probe h
  exact ⟨⟨Prod.fst, Function.uncurry v⟩, by rw [hv, test, Fintype.sum_prod_type]; rfl⟩

omit [Fintype ι] in
@[simp] lemma sym_test : sym X.test = X.test := by simp [test]

omit [Fintype ι] in
lemma allowed_axial {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X.Allowed Y (s,t,0) :=
  ⟨fun _ _ _ => rfl, 0, 0, by simp [hs, ht]⟩

omit [Fintype ι] in
lemma supported_val (κ) (g) : X.Supported Y (X.val Y κ g).2.2 := by
  intro i j h
  simp [val, z, h]

omit [Fintype ι] in
lemma Allowed.causal {X : Probes ι I} {Y : Probes ι J}
    {p : Lor (I × J)} (h : X.Allowed Y p) : p.Causal := by
  obtain ⟨-, s,t, hs,ht, hs',ht',hle⟩ := h
  have hs₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hs i)
  have ht₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => ht i)
  refine ⟨hs₀.trans hs', ht₀.trans ht', ?_⟩
  rw [Lor.Q_eq, sub_nonneg]
  apply le_trans _ (mul_le_mul hs' ht' ht₀ (hs₀.trans hs'))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j

omit [Fintype ι] in
lemma Supported.exists_allowed {X : Probes ι I} {Y : Probes ι J}
    {h : I × J → ℝ} (hh : X.Supported Y h) : ∃ s t, X.Allowed Y (s,t,h) := by
  let S i := ∑ j, h (i,j)^2
  refine ⟨∑ i, S i, ∑ _j : J, 1, hh, S, (fun _ => 1),
    fun _ => by unfold S; positivity, fun _ => zero_le_one, le_rfl, le_rfl, fun i j => ?_⟩
  simpa only [mul_one] using Finset.single_le_sum (f:=fun j => h (i,j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
