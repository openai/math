module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
public import Mathlib.Data.Matrix.Mul

/-!
# Block calculus and matching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric.Spokes

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H B : Fabric R D} {K L : Set D} {d e : D} {ι κ : Type} [Fintype ι] [Fintype κ]
  (s : F.Spokes G ι) (t : H.Spokes B κ)

theorem match_iff (f : B.Op G K d) (g : B.Op G K e) :
    f.Matches g ↔ ∀ i j, (s.entry t f i j).Matches (s.entry t g i j) := by
  constructor
  · intro h i j
    exact (h.putLeft _).putRight _
  · intro h _ a b
    apply s.ext_entry t
    intro i j
    rw [entry_pay, entry_pay, h i j a b]

theorem block_matches (M : Matrix ι κ (H.Op F K d)) (N : Matrix ι κ (H.Op F K e))
    (h : ∀ i j, (M i j).Matches (N i j)) :
    (s.block t M).Matches (s.block t N) := by
  rwa [s.match_iff t, entry_block, entry_block]

theorem block_pay (M : Matrix ι κ (H.Op F K d)) (p : d ≤ e) :
    (s.block t M).pay p = s.block t (M.map fun f => f.pay p) := by
  apply s.ext_entry t
  intro i j
  rw [entry_pay, entry_block, entry_block]
  rfl

theorem repeatOp_matches (u : H.Spokes B ι) (f : H.Op F K d) (g : H.Op F K e)
    (h : f.Matches g) :
    (s.repeatOp u f).Matches (s.repeatOp u g) := by
  intro _ a b
  rw [← repeatOp_pay, ← repeatOp_pay, h a b]

include s in
theorem floating (h : F.Floating K d) : G.Floating K d := by
  obtain ⟨c, hc, hi⟩ := h
  exact ⟨c, s.monic hc, hi⟩

include s in
theorem grants (h : F.Grants K d) : G.Grants K d := by
  obtain ⟨f, hf⟩ := h.witness
  refine ⟨s.floating h.float, s.repeatOp s f, ?_⟩
  rw [← s.repeatOp_id K]
  exact s.repeatOp_matches s _ _ hf

theorem block_restrict (M : Matrix ι κ (H.Op F K d))
    (a : F.Covers K L) (b : B.Covers K L) :
    (s.block t M).restrict (s.covers a) = s.block t (M.map fun f => f.restrict a) := by
  apply s.ext_entry t
  intro i j
  rw [entry_restrict _ _ _ _ a b, entry_block, entry_block]
  rfl

theorem block_cut (M : Matrix ι κ (H.Op F K d)) (h : K ⊆ L) :
    (s.block t M).cut h = s.block t (M.map fun f => f.cut h) :=
  s.block_restrict t M _ (B.covers_subset h)

variable {α : Type} [Fintype α] {U V : Fabric R D} (u : U.Spokes V α)

theorem block_comp (M : Matrix ι κ (H.Op F K d)) (N : Matrix κ α (U.Op H K e)) :
    (s.block t M).comp (t.block u N) =
      s.block u (Matrix.of fun i j => ∑ k, (M i k).comp (N k j)) := by
  apply s.ext_entry u
  intro i j
  rw [s.entry_comp t, entry_block, entry_block, entry_block]
  rfl

theorem entry_putL (g : B.Op G K 0) (f : V.Op B K d) (i j) :
    s.entry u (g.putL f) i j =
      ∑ k, (s.entry t g i k).putL (t.entry u f k j) := by
  rw [Op.putL, entry_pay, s.entry_comp t, Op.pay_sum]
  rfl

theorem entry_putR (g : B.Op G K d) (f : V.Op B K 0) (i j) :
    s.entry u (g.putR f) i j =
      ∑ k, (s.entry t g i k).putR (t.entry u f k j) := by
  rw [Op.putR, entry_pay, s.entry_comp t, Op.pay_sum]
  rfl

theorem block_mul (t : F.Spokes B κ) (u : F.Spokes V α)
    (M : Matrix ι κ (F.Op F K 0)) (N : Matrix κ α (F.Op F K 0)) :
    s.block u (M * N) = (s.block t M).putL (t.block u N) := by
  apply s.ext_entry u
  intro i j
  rw [entry_block, s.entry_putL t, entry_block, entry_block, Matrix.mul_apply]
  rfl

def blockRing [DecidableEq ι] (K) : Matrix ι ι (F.Op F K 0) ≃+* (G.Op G K 0) where
  __ := (s.equiv s K 0).symm
  map_mul' := s.block_mul s s

@[simp] theorem blockRing_apply [DecidableEq ι] (K M) : s.blockRing K M = s.block s M := rfl

end Studio.Fabric.Spokes
end OAI.NumberTheory.Langlands.BlochKato.TP
