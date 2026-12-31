module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Budget

/-! # Register anchors through relay -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry

open Arith Selection Filter ProbabilityTheory

variable [HaveSun] [Enamel]
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] [∀ i, (A i).Regular] [B.Regular]
    {r : Base.Relay U A B}
    {K : LabelKit}
    {F : ∀ i, Regs K.groupoid (A i).R} {G : Regs K.groupoid B.R}

/-- Given registers and a relay, a family of generic lines at like speed
can be transported. -/
lemma lines (j : Junction r.p F G)
    {c : ∀ i L, ℝ → (A i).R.generic ((F i).row L)}
    {rate : Lab K → ℝ} (hc : ∀ i, LineReq (c i) rate) :
    ∃ b : ∀ L, ℝ → B.R.generic (G.row L),
      LineReq b rate ∧ ∀ L t, (j.row L).Drawing (fun i => c i L t) (b L t) := by
  have hs i L t : dist (c i L t) 0 ^ 2 = t ^ 2 * rate L := by
    have h := (hc i).rail.line L t 0
    rw [(hc i).rail.zero,sub_zero] at h
    rw [h,mul_pow,sq_abs,(hc i).speed]
  have hg i L t : displacement 0 (c i L t) =
      gaussianReal 0 (t ^ 2 * rate L).toNNReal := by
    rw [(hc i).gaussian,hs]
  have hz i L t : LevelBudget (c i L t) 0 :=
    level_zero ((F i).dim _) ((F i).neutral _) ((hc i).clear _ _)
  choose b hb using fun L t => (j.row L).draw (fun i => (F i).dim _) (G.dim _)
    (fun i => hg i L t) (fun i => hs i L t) (.inl (fun i => hz i L t))
  have hk L t : B.R.rowCost (b L t) = 0 := by
    refine le_antisymm ?_ (B.R.rowCost_nonneg (G.neutral _) _)
    simpa using ((hb L t).budget (fun i => hz i L t)).cost
      (G.dim _) (G.neutral _) le_rfl
  obtain ⟨i₀⟩ := NeBot.nonempty U.f
  let p : Nat.Primes := Classical.ofNonempty
  have hr L t := (r.prime p).rays (hb L t)
  have ht L s t : Tendsto (fun i => dist (c i L s) (c i L t)) U.f
      (nhds (dist (b L s) (b L t))) := by
    have hm := ((r.prime p).sun_drawing (hb L s)).loc.tendsto_dist
      ((r.prime p).sun_drawing (hb L t)).loc
    rw [Enamel.clear B _ (G.neutral _) (hk L s) (hk L t)] at hm
    exact hm.congr' (Eventually.of_forall fun i =>
      Enamel.clear (A i) _ ((F i).neutral _) ((hc i).clear L s) ((hc i).clear L t))
  refine ⟨b,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,hk⟩,hb⟩
  · intro L
    have h := (hb L 0).dist_sq i₀
    simpa [hs] using h.symm
  · intro L s t
    exact tendsto_nhds_unique_of_eventuallyEq (ht L s t)
      ((ht L 1 0).const_mul _) (Eventually.of_forall fun i => (hc i).rail.line L s t)
  · intro L t
    rw [LMS.centered_iff_rk,← (hb L t).rank i₀,← LMS.centered_iff_rk]
    exact (hc i₀).rail.centered _ _
  · intro L M e t
    exact ((hr L t).act (j.iso e)).agree (hr M t)
      (Eventually.of_forall fun i => (hc i).rail.push e t)
  · intro L M t
    exact (((hr L t).mul (hr M t)).act (j.mul L M)).agree (hr _ t)
      (Eventually.of_forall fun i => (hc i).rail.mul L M t)
  · intro L M e he s t h
    have hu := ((hr L s).mul (hr M t)).act (j.mul L M)
    exact (hu.act (j.iso e)).agree hu
      (Eventually.of_forall fun i => (hc i).rail.control e he s t h)
  · intro L
    rw [← (hb L 1).dist_sq i₀,(hc i₀).speed]
  · intro L t
    rw [← (hb L t).law i₀,(hc i₀).gaussian,(hb L t).dist_sq i₀]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
