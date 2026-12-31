module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track.TrackPath

/-!
# Retracing along a reordered track

Localization arithmetic for evaluation based on a geometric return
along the reversed path, reordered by color.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step

variable {n r : ℕ} {E : Type} {A B : Word n E} {P : Set E} {d : Bool}

namespace Track

lemma wordDim_eq (t : Track r P d A) :
    wordDim A = Nat.card P * (r * (n-r)) := by
  let := Fintype.ofEquiv _ t.pos.symm
  rw [wordDim_eq_sum, ← t.pos.sum_comp]
  simp only [t.get, dim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

lemma down (t : Track r P true A) (j) : (A.get j).down := by
  obtain ⟨σ, rfl⟩ := t.pos.surjective j
  rw [t.get]

variable (t : Track r P d A) (u : Track r P d B)

/-- Input-output index pairing. -/
def reroute : Idxs B ≃ Idxs (dual A) :=
  u.index.symm.trans t.rev.index

lemma reroute_index (x) : t.reroute u (u.index x) = t.rev.index x := by simp [reroute]

lemma basis_index {K : Type} [Field K] [Fintype P] (z : E → Fin n → K) (x) :
    basisFactor z (t.index x) = ∏ σ : P, basisAtom z (t.step σ) (x σ) :=
  t.chart.prod₂ (fun s i _ => basisAtom z s i) x x

variable (t : Track r P true A) (u : Track r P true B)

lemma basis_match {K : Type} [Field K] {z : E → Fin n → K}
    (hz : ∀ e, Function.Injective (z e)) (x) :
    basisFactor z (u.index x) * basisFactor z (t.rev.index x) = Fix.total z (u.index x) := by
  let := Fintype.ofEquiv _ t.pos.symm
  rw [← basis_dual_mul hz u.down, index_rev, mul_comm,
    t.rev.basis_index, u.rev.basis_index]
  rfl

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]

variable (p k) in
/-- Retrace a `B`-path in the order `dual A`. -/
def retrace : Retrace p k B (dual A) where
  back := t.rev.liftPath (chain.tgt ..) (chain.src ..) (fun c => (u.ends c).rev)
  src := rfl
  tgt := rfl

variable [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [PairProper p k n E] [CorrMatrixLaws p k n E]

theorem realizes_cap {v : Retrace p k B (dual A)}
    (loc : v.Localizes (t.reroute u)) :
    Realizes v.take (t.cap u) := by
  classical
  refine ⟨v.take_mid (by rw [wordDim_dual, t.wordDim_eq, u.wordDim_eq]), fun i j => ?_⟩
  obtain ⟨x, y, rfl⟩ := split j
  obtain ⟨x, rfl⟩ := u.index.surjective x
  obtain ⟨y, rfl⟩ := t.rev.index.surjective y
  simp only [loc.take, reroute_index, Equiv.apply_eq_iff_eq, cap_index, basis_nil]
  split
  · subst y
    rw [Rat.cast_one, mul_one, basis_join, t.basis_match u (Fix.z_injective ℚ)]
  · simp

end Track

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
