module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Contact
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank

/-!
# Unary adapted basis
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open Matrix AG Curve

variable {E : Curve} {n : ℕ} (p : Site E)

def bit (j : Fin n) : (E.X KB).Fn :=
  E.bandSec KB n ((E.adapt n p)⁻¹ *ᵥ Pi.single j 1)

lemma bit_mem (j : Fin n) : bit p j ∈ (n • E.theta KB).sects :=
  E.bandSec_mem ..

lemma band_eq_sum (i : Fin n) : E.band KB n i =
    ∑ j, E.adapt n p j i • bit p j := by
  simp only [bit, ←map_smul, ←map_sum, ←mulVec_smul, ←mulVec_sum]
  have : ∑ j, E.adapt n p j i • (Pi.single j 1 : Fin n → KB) =
      E.adapt n p *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one]
    ext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [this, mulVec_mulVec, nonsing_inv_mul _ (E.adapt_unit_det ..),
    one_mulVec, bandSec_single, one_smul]

open scoped Classical in
def skip (j : Fin n) : ℕ :=
  if j.val+1 = n ∧ E.Van p.toProj n (bit p j) then n else j.val

lemma le_skip (j : Fin n) : j.val ≤ skip p j := by unfold skip; split <;> omega

lemma skip_le (j : Fin n) : skip p j ≤ j.val+1 := by unfold skip; split <;> omega

lemma skip_le_degree (j : Fin n) : skip p j ≤ n := (skip_le ..).trans j.isLt

lemma skip_injective : Function.Injective (skip p (n := n)) := by
  intro i j h
  unfold skip at h
  split_ifs at h <;> omega

variable [JetRowThm]

lemma van_skip (j : Fin n) : E.Van p.toProj (skip p j) (bit p j) := by
  rw [skip]
  split
  · rename_i h
    exact h.2
  · exact (E.adapt_van n p j.isLt _).mp (cutRowsInv (E.adapt_unit ..) j le_rfl)

variable [BandBasis] [JetDivision] [Unary] [CubeLaw]

lemma not_van_skip (j : Fin n) : ¬ E.Van p.toProj (skip p j + 1) (bit p j) := by
  rw [skip]
  split
  · intro h
    have hz := (Line.HasDiv.nsmul_theta n).eq_zero_of_van (by omega) (bit_mem ..) h
    rw [bit] at hz
    have hh := BandBasis.injective E KB n (hz.trans (map_zero _).symm)
    have := congrArg (fun x => E.adapt n p *ᵥ x) hh
    simp only [mulVec_zero, mulVec_mulVec, mul_nonsing_inv _ (E.adapt_unit_det ..),
      one_mulVec] at this
    simpa using congrFun this j
  · rename_i hv
    intro h
    by_cases hj : j.val+1 = n
    · rw [hj] at h
      exact hv ⟨hj,h⟩
    rw [bit, ←adapt_van _ _ _ (by omega), cutRows_mulVec_zero_iff,
      mulVec_mulVec, mul_nonsing_inv _ (E.adapt_unit_det ..), one_mulVec] at h
    simpa using h j (by omega)

lemma exists_early (G : Finset (Site E)) (hG : 0 < G.card)
    {v : Fin n → KB} (hne : v ≠ 0) :
    ∃ p ∈ G, ∃ j, (E.adapt n p *ᵥ v) j ≠ 0 ∧
      (skip p j : ℝ) ≤ n / (G.card : ℝ) + 1 := by
  let k := n / G.card + 1
  have hk : n < G.card * k := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hG).mp (Nat.lt_succ_self _)
  by_contra! h
  have cut (p) (hp : p ∈ G) : cutRows k (E.adapt n p) *ᵥ v = 0 := by
    rw [cutRows_mulVec_zero_iff]
    intro j hj
    by_contra ne
    refine (h p hp j ne).not_ge ?_
    have hu : skip p j ≤ n / G.card + 1 := (skip_le p j).trans hj
    have : ((n / G.card : ℕ) : ℝ) ≤ n / (G.card : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hG)]
      exact_mod_cast Nat.div_mul_le_self n G.card
    exact le_trans (by exact_mod_cast hu) (add_le_add_left this 1)
  apply hne
  rcases le_or_gt n k with hs | hs
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp hG
    exact (cutRowsLarge (E.adapt_unit ..) v hs).mp (cut p hp)
  apply BandBasis.injective E KB n
  rw [map_zero]
  refine (Line.HasDiv.nsmul_theta n).eq_zero_of_van_many
    (fun p : G => (p.val).toProj) ((E.project KB).injective.comp Subtype.val_injective)
    (fun _ => k) ?_ (E.bandSec_mem ..) (fun p => (E.adapt_van n _ hs _).mp (cut p p.property))
  simpa using (Int.ofNat_lt.mpr hk)

end OAI.NumberTheory.BSD.RADCOM.Sand
