module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Release
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Attain
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seed

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι j k : Type} [Fintype ι] [Fintype j] [Fintype k]

/-- Take only terminal probes (after any projection). -/
def finalVia (A B : Matrix ι j ℝ) : SS ι →ₗ[ℝ] State (Test j) :=
  via fun b => atPort b (if b = 0 then A else B)

omit [Fintype k] in
lemma signedMap_mul_atPort (E : Matrix k ι ℝ) (b) (C : Matrix ι j ℝ) :
    signedMap E * atPort b C = atPort b (E * C) := by
  classical
  refine Matrix.ext_of_mulVec_single ?_
  intro i
  rw [← mulVec_mulVec]
  generalize (Pi.single i 1 : j → ℝ) = v
  fin_cases b <;> simp

lemma final_project (A B : Matrix ι j ℝ) (E : Matrix k ι ℝ) (s : SS k) :
    finalVia A B (project E s) = finalVia (E*A) (E*B) s := by
  change finalVia A B (via (fun _ => signedMap E) s) = _
  unfold finalVia
  rw [via_via]
  simp only [signedMap_mul_atPort, apply_ite (E * ·)]


lemma Entangled.released [DecidableEq ι] {α a : ℝ} {s : SS ι}
    (h : Entangled s α) (ha : 0 ≤ a) (hα : 0 < α) :
    Released a (finalVia 1 (Real.sqrt (a/α) • (1 : Matrix ι ι ℝ)) s) := by
  have key (r : ℝ) : Real.sqrt (a/α)^2 * (α * r) = a * r := by
    rw [Real.sq_sqrt (by positivity),← mul_assoc,div_mul_cancel₀ _ hα.ne']
  rw [finalVia,via_def]
  constructor
  · intro b x
    rw [State.r_pull _ _ (J := tests ι) (x := probe b x) (probe_mem _ _), substitute_probe]
    fin_cases b <;> simp [h.flatA,h.flatB]
  · intro b x y
    fin_cases b <;> simp [h.bAA,h.bBB]
  · intro x y; simp [h.bAB,smul_mulVec,key]
  · intro x y; simp [h.gAA]
  · intro x y; simp [h.gAB,smul_mulVec,key]

theorem release [ExtractionAPI] {κ : Fin 2 → ℝ} {δ L : ℝ} (hp : Params κ δ)
    {I : Type} (u : Ultrafilter I) {n : I → ℕ} (hn : Tendsto n ↑u atTop)
    {S : ∀ i, Set (SS (Fin (n i)))}
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (↑u : Filter I), Ready κ δ L ε (S i))
    {m : ℕ} {T : I → Set (State (Test (Fin m)))}
    (hT : ∀ᶠ i in (↑u : Filter I), Convex ℝ (closure (T i)) ∧
      ∀ A B, MapsTo (finalVia A B) (S i) (closure (T i)))
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ s ∈ attained ↑u T, Legal (tests _) s ∧ Correct κ s ∧ Released a s := by
  obtain ⟨s,hs,hl,hseed,α,hα,he⟩ := ExtractionAPI.extract hp u hn hS m
  let B := Real.sqrt (a / α) • (1 : Matrix (Fin m) (Fin m) ℝ)
  refine ⟨finalVia 1 B s,?_,hl.via _, hseed.toCorrect.pull _, he.released ha ?_⟩
  · rw [←attained_closure]
    refine attained_map (f := finalVia 1 B) (continuous_via _) ?_ hs
    filter_upwards [hT] with i hi
    refine convexHull_min ?_ (hi.1.linear_preimage (finalVia 1 B))
    rintro _ ⟨E,_,x,hx,rfl⟩
    change finalVia 1 B (project E x) ∈ closure (T i)
    rw [final_project]
    exact hi.2 _ _ hx
  · linarith [hp.gap]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
