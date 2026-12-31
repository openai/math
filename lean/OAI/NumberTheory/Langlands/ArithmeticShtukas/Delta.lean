module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat

/-! Taking limits up a column. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Filter
open scoped Topology

theorem delta {I : Type} (U : UFrame I) {J : I → Type} (V : ∀ i, UFrame (J i))
    {x : I → ℝ} {y : (Σ i, J i) → ℝ}
    (h : ∀ i, Tendsto (fun j => y ⟨i,j⟩) (V i).f (𝓝 (x i))) (s : ℝ) :
    Tendsto y (U.bind V).f (𝓝 s) ↔ Tendsto x U.f (𝓝 s) := by
  constructor
  · intro t p hp
    obtain ⟨c,hc,cl,cp⟩ := exists_mem_nhds_isClosed_subset hp
    have e : ∀ᶠ z in (U.bind V).f, y z ∈ c := t hc
    exact ((U.eventually_bind).mp e).mono fun i a => cp (cl.mem_of_tendsto (h i) a)
  · intro t p hp
    obtain ⟨c,cp,op,hc⟩ := mem_nhds_iff.mp hp
    exact U.eventually_bind.mpr ((t.eventually (op.mem_nhds hc)).mono
      fun i a => (h i).eventually (mem_of_superset (op.mem_nhds a) cp))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat
open LatticeModifications Filter
open scoped Ac Topology
variable [Wires.ExtensionKit.{0,0}]


lemma rk_rows (q : Boat) (w : Height) (X : q.N) :
    Tendsto (fun i => q.A.B.rank (q.each X i)) q.U.f (𝓝 (q.D.B.rank X)) := by
  have h (X : q.N) :
      Tendsto (fun i => (q.A.eye w).scale * q.A.B.rank (q.each X i))
        q.U.f (𝓝 ((q.E.eye w).scale * q.D.B.rank X)) := by
    erw [← q.rank, ← Bench.Eye.len_eval]
    have d := (q.ferry w).size X (fun _ => ⊤)
    rw [(q.ferry w).top, Sb.rk_top] at d
    exact d.congr fun _ => (Sb.rk_top _).trans ((q.A.eye w).len_eval _)
  have s := h (tUnit _)
  change Tendsto (fun _ => _ * q.A.B.rank (tUnit _)) _ _ at s
  simp only [Bench.rank_unit,mul_one] at s
  have d := (h X).div s (q.E.eye w).scale_pos.ne'
  rw [mul_div_cancel_left₀ _ (q.E.eye w).scale_pos.ne'] at d
  exact d.congr fun _ => mul_div_cancel_left₀ _ (q.A.eye w).scale_pos.ne'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat
