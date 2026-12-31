module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Surj

/-! # A small ball over a fixed target -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ACloud

open scoped NNReal Pointwise

variable {E : Point} {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (B : ACloud E Y)

/-- Shear against a shrinking ball. -/
private theorem siphon_step (hf : B.rank ≠ ∞)
    {S : Set Y} (sc : E.Compact S)
    {c : ℝ≥0∞} (h : ∀ r, 0 < r → c ≤ E.h (B.ball r) S)
    (a : ℝ≥0) (ha : 0 < a) :
    E.h (B.ball (a/2)) S + c ≤ E.h (B.ball a) S := by
  -- As in L32–60 of ACloud.Thin (there Kᵢ decreases, S is ball)
  let I := Set.Ioi (0:ℝ≥0)
  let : Nonempty I := ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩⟩
  let r (i : I) := min i.val (a/2)
  have pos (i : I) : 0 < r i := lt_min i.property (by positivity)
  let R (i : I) := S ×ˢ B.ball (r i)
  let d (p : Y × Y) := p.1 - p.2
  have e : E.Equivar d := fun _ _ => (smul_sub ..).symm
  have rc (i) : E.Compact (R i) :=
    B.stone.compact_prod B.stone sc (B.compact _)
  have rm : Monotone R := fun _ _ h => prod_mono .rfl (B.mono (min_le_min h le_rfl))
  have rd : Directed (· ⊇ ·) R := rm.directed_ge
  have dm : Monotone (fun i => d '' R i) := fun _ _ h => image_mono (rm h)
  have dt : (⋂ i, d '' R i) ⊆ S := by
    rw [← (B.stone.prod B.stone).image_iInter B.stone e rd rc]
    rintro _ ⟨⟨x,y⟩,w,rfl⟩
    change x-y ∈ _
    have : y = 0 := by
      rw [← mem_singleton_iff, ← B.sep]
      exact B.right fun s hs =>
        B.mono (min_le_left _ _) (mem_iInter.mp w ⟨s,hs⟩).2
    rw [this,sub_zero]
    exact (mem_iInter.mp w (Classical.arbitrary _)).1
  refine (add_le_add_left (E.h_mono .rfl dt) c).trans ?_
  rw [B.stone.h_iInter dm.directed_ge (fun i => (rc i).image e), ENNReal.iSup_add]
  refine iSup_le fun i => ?_
  have step : ∀ x ∈ B.ball (a/2), ∀ y ∈ B.ball (r i), x+y ∈ B.ball a := by
    intro x hx y hy
    rw [← add_halves a]
    exact B.add hx (B.mono (min_le_right _ _) hy)
  have sh := (B.tether hf _).shear B.stone (B.stable _) (B.compact _) (B.nonempty _)
    (B.nonempty _) step sc
  refine le_trans (add_le_add (E.h_mono .rfl ?_) (h _ (pos i))) sh
  rintro _ ⟨x,wx,y,wy,rfl⟩
  exact ⟨(x,y),⟨wx,wy⟩,rfl⟩


/-- For a compact target, if a positive-radius ball can reach it at
finite cost, then the cost from sufficiently small balls is small. -/
theorem siphon (hf : B.rank ≠ ∞) {S : Set Y} (sc : E.Compact S)
    {a : ℝ≥0} (ha : 0 < a) (fin : E.h (B.ball a) S ≠ ∞)
    (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ b, 0 < b ∧ E.h (B.ball b) S < c := by
  by_contra! h
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_mul_gt hc.ne' fin
  apply hn.not_ge
  clear hn fin
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left (ih (by positivity)) c).trans (B.siphon_step hf sc h a ha)

variable {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X) (f : X →ₗ[E.R] Y)

theorem siphon_lift (hf : B.rank ≠ ∞)
    {a b : ℝ≥0} (ha : 0 < a) (fin : E.h (B.ball a) (f '' A.ball b) ≠ ∞)
    (r : ℝ≥0) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ s, E.h (B.ball r) (f '' A.ball s) ≤ c := by
  obtain ⟨t,ht,h⟩ := B.siphon hf ((A.compact b).image (E.equivar_linearMap f)) ha fin c hc
  obtain ⟨n,hn⟩ := exists_nat_gt (r/t)
  have np : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt zero_le hn)
  refine ⟨n*b,le_trans ?_ h.le⟩
  apply E.h_le.mpr
  intro y hy
  obtain ⟨z,hz,rfl⟩ := B.root np (B.mono ((div_lt_iff₀ ht).mp hn).le hy)
  refine E.payMono (E.le_h hz _) ?_
  rintro g ⟨x,hx,e⟩
  refine ⟨n • x,A.nsmul n hx, ?_⟩
  rw [map_nsmul,e,smul_comm]

/-- In `surjective_of_cost`, a single finite cost suffices
if target has finite rank. -/
theorem surjective_of_finite (hf : B.rank ≠ ∞)
    {a b : ℝ≥0} (ha : 0 < a) (fin : E.h (B.ball a) (f '' A.ball b) ≠ ∞)
    (inj : InjOn f A.tame) :
    (B.tame : Set Y) ⊆ f '' A.tame :=
  A.surjective_of_cost B f inj (B.siphon_lift A f hf ha fin)

end ACloud
end OAI.NumberTheory.Langlands.BlochKato.TP
