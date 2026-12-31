module

public import OAI.NumberTheory.Langlands.ED.PriceAPI
public import OAI.NumberTheory.Langlands.ED.FieldPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Retract
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Passing price for arriving projectors -/

public section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]
  {A : ∀ i, Diagram d (R i).B} {B : Diagram d S.B}

open Filter Topology

namespace FieldPass

variable (h : FieldPass p A B)

theorem arrives_end (dz : B.EndAtZero)
    {f : ∀ i W, Mor (A i W) (A i W)} {g : ∀ W, Mor (B W) (B W)}
    (hf : ∀ i, (A i).Natural (A i) Set.univ (f i)) (hg : B.Natural B Set.univ g)
    (at0 : (h.bridge 0).Arrives (h.bridge 0) (fun i => f i 0) (g 0))
    (W) : (h.bridge W).Arrives (h.bridge W) (fun i => f i W) (g W) := by
  let g' := fun V => (h.bridge V).morB (h.bridge V) (fun i => f i V)
  have arr (V) : (h.bridge V).Arrives (h.bridge V) (fun i => f i V) (g' V) := rfl
  have ng : B.Natural B Set.univ g' := by
    intro V U hv hu x
    exact ((h.map x).seq (arr U)).unique
      (((arr V).seq (h.map x)).of_eq (fun i => hf i hv hu x))
  rw [← dz ng hg at0.eq]
  exact arr W

private theorem natural_proj (b : B.Summand) :
    B.Natural B Set.univ b.proj := by
  intro W V hw hv x
  unfold Diagram.Summand.proj
  rw [← Mor.seq_assoc, b.nat_p hw hv, Mor.seq_assoc, b.nat_i hw hv, Mor.seq_assoc]

variable {M : I → Type} [∀ i, MeasurableSpace (M i)]
  {N : Type} [MeasurableSpace N]
  {m : ∀ i, (A i).EMeter (M i)} {n : B.EMeter N}
  {E : ∀ i, Set (M i)} {F : Set N}

theorem slice_bridge (dz : B.EndAtZero)
    (at0 : (h.bridge 0).Arrives (h.bridge 0)
      (fun i => (A i).proj (m i) (E i) 0) (B.proj n F 0)) (W) :
    Nonempty (Bridge p (fun i => ((A i).slice (m i) (E i)) W) ((B.slice n F) W)) := by
  let a i := (A i).part (m i) (E i)
  let b := B.part n F
  obtain ⟨c,_⟩ := (h.bridge W).retract (fun i => (a i).i W) (fun i => (a i).p W)
    (fun i => (a i).id W) (b.i W) (b.p W) (b.id W)
    (h.arrives_end dz (fun i => natural_proj (a i)) (natural_proj b) at0 W)
  exact ⟨c⟩

omit [Division] in
private theorem tendsto_mul_cancel {L : Filter I} {x y : I → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => x i * y i) L (𝓝 (a*b)))
    (g : Tendsto y L (𝓝 b)) (pos : 0 < b) : Tendsto x L (𝓝 a) := by
  have k := h.div g pos.ne'
  rw [mul_div_cancel_right₀ _ pos.ne'] at k
  exact k.congr' ((g.eventually_ne pos.ne').mono (fun _ e => mul_div_cancel_right₀ _ e))

theorem price (dz : B.EndAtZero) (pos : 0 < brank (B 0))
    (hm : ∀ i, (A i).Priced (m i) (E i)) (hn : B.Priced n F)
    (at0 : (h.bridge 0).Arrives (h.bridge 0)
      (fun i => (A i).proj (m i) (E i) 0) (B.proj n F 0)) :
    PriceLimit U A B m n E F := by
  let c W := (h.slice_bridge dz at0 W).some
  have k : Tendsto (fun i => brank (A i 0)) U.f (𝓝 (brank (B 0))) :=
    (h.bridge 0).tendsto_rank
  constructor
  · refine tendsto_mul_cancel ?_ k pos
    simp only [← hn.rank, ← fun i => (hm i).rank]
    exact (c 0).tendsto_rank
  · intro x
    dsimp only
    refine tendsto_mul_cancel ?_ k pos
    simp only [hn.price, fun i => (hm i).price]
    exact (c (Width.sq x)).tendsto_deg.sub (c 0).tendsto_deg

end FieldPass
end OAI.NumberTheory.Langlands.ED
