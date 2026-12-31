module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Attain

/-!
# Rational-port convex release

Interface for the After Stop token step. If raw material permits producing
coupons from every good flag and port test pair (B rational isotropic),
then the closed convex hull of coupons contains a released state.
-/

@[expose] public noncomputable section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

def RationalEntries {I J : Type} (A : Matrix I J ℝ) :=
  ∀ i j, ∃ q : ℚ, A i j = q


theorem RationalEntries.mul {I J K : Type} [Fintype J]
    {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    (hA : RationalEntries A) (hB : RationalEntries B) :
    RationalEntries (A * B) := by
  choose a ha using hA
  choose b hb using hB
  intro i k
  exact ⟨∑ j, a i j * b j k, by simp [Matrix.mul_apply, ha, hb]⟩

theorem dense_rationalEntries {I J : Type} :
    Dense {A : Matrix I J ℝ | RationalEntries A} := by
  let f (a : I → J → ℚ) : Matrix I J ℝ := of fun i j => a i j
  have h : DenseRange f :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  exact h.mono (by rintro _ ⟨a, rfl⟩ i j; exact ⟨a i j, rfl⟩)

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {m : ℕ}

namespace RawBase

/-- Hall ushers can issue individual coupons. -/
def Tickets (R : RawBase C) (κ : Fin 2 → ℝ) (U : Set (State (Test (Fin m)))) :=
  ∀ {k} (G : FlagChain (Sb (bipro R.X)) k), R.P.chart.Good G →
    ∀ (D : Fin 2 → Matrix R.ι (Fin m) ℝ), RationalEntries (D 1) →
    (∀ s, 0 < len C (R.X s) → ∀ x, R.P.slope s (probe 1 (D 1 *ᵥ x)) = 0) →
    R.mass⁻¹ • via D (R.P.chart.state κ R.P.e G) ∈ U

theorem Tickets.hull {R : RawBase C} {κ : Fin 2 → ℝ} {ε : ℝ}
    {U : Set (State (Test (Fin m)))}
    (h : R.Tickets κ U) (hcal : R.Calibrated ε)
    (hw : RationalEntries (R.wire 1)) :
    R.results κ {B | RationalEntries B} ⊆ convexHull ℝ U := by
  rintro _ ⟨b, -, hb, rfl⟩
  rw [Batch.state, Finset.smul_expect, Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    Finset.smul_sum]
  apply (convex_convexHull ℝ U).sum_mem
  · intro i _; positivity
  · simp
  intro ω _
  apply subset_convexHull
  refine h _ (b.good ω) _ ?_ ?_
  · rw [Batch.map, Adapter.map, ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
    refine hw.mul ?_
    intro i j
    simpa [atPort] using (show RationalEntries _ from hb ω) i.2 j
  · intro s hs x
    rw [Batch.map, Adapter.map_B]
    exact hcal.diag s hs _

end RawBase

theorem release_hall [EntangleAPI] {κ : Fin 2 → ℝ} (hκ : κ 1 = 1)
    {U : Set (State (Test (Fin m)))}
    {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ N, ∀ ε : ℝ, 0 < ε → ∃ n ≥ N, ∃ R : RawBase C,
      R.Raw κ K n ε ∧ RationalEntries (R.wire 1) ∧ R.Tickets κ U)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ s ∈ closure (convexHull ℝ U), Legal (tests _) s ∧ Correct κ s ∧ Released a s := by
  choose n hn R hr hw ht using fun N : ℕ => h N (1 / ((N:ℝ)+1)) (by positivity)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hn' : Tendsto n ↑u atTop :=
    (tendsto_atTop_mono hn tendsto_id).mono_left (Ultrafilter.of_le _)
  have hR (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in (↑u : Filter ℕ), (R i).Raw κ K (n i) ε := by
    have he' := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)
    exact (he'.mono fun i hi => (hr i).mono hi.le).filter_mono (Ultrafilter.of_le _)
  obtain ⟨s, hs, k⟩ := EntangleAPI.raw hκ hK u hn' hR m ha (fun _ => dense_rationalEntries)
  refine ⟨s, attained_closed_bound isClosed_closure (Eventually.of_forall ?_) hs, k⟩
  intro i
  exact (RawBase.Tickets.hull (ht i) (hr i).cal (hw i)).trans subset_closure

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
