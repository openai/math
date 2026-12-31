module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat

/-!
# Port and tariff for a priced move

Pick consistent labels for each edge end, independent of width or cutoff.
Normalize the second cutoff and replace the local fee with a uniform tariff.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

variable (q : Floor K)

abbrev dock (z : ℕ) (B : Seam K) : Boom K :=
  .edge z B 1 (q.P.allows B zero_lt_one).choose

variable {l h b : ℝ} {B : Seam K} {x z y : ℕ}

structure Berth (B : Seam K) : Prop where
  narrow : ∃ l h b, B.Sash l h b ∧ h - l ≤ Real.log 2 / 10 ∧ 0 < b

namespace Berth

variable (narrow : Berth B)
include narrow

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma flip : Berth B.flip := by
  obtain ⟨l, h, b, sash, thin, pos⟩ := narrow.narrow
  exact ⟨_, _, _, sash.flip, by linarith, mul_pos (Real.exp_pos _) pos⟩

lemma edge (ne : x ≠ z) (hx : x ≠ y) (hz : z ≠ y)
    {bad : Set ℝ} {c : ℝ} (pos : 0 < c) (reg : c ∉ bad) :
    Port q y bad (dock q z B) x c {seam x z B} := by
  refine ⟨?_, ?_, narrow.narrow, pos, reg, rfl⟩
  · obtain ⟨_, _, _, sash, _, _⟩ := narrow.narrow
    exact .edge ne sash.nonneg sash.compact (q.P.allows B zero_lt_one).choose_spec
  · simpa [dock] using And.intro hx.symm hz.symm

lemma back (ne : x ≠ z) (hx : x ≠ y) (hz : z ≠ y)
    {bad : Set ℝ} {c : ℝ} (pos : 0 < c) (reg : c ∉ bad) :
    Port q y bad (dock q x B.flip) z c {seam x z B} := by
  rw [← Seam.seam_flip]
  exact narrow.flip.edge q ne.symm hz hx pos reg

end Berth

lemma Port.vertex (hx : x ≠ y) {bad : Set ℝ} {c : ℝ} (pos : 0 < c) (reg : c ∉ bad) :
    Port q y bad .nil x c ∅ :=
  ⟨.nil, by simpa using hx.symm, trivial, pos, reg, rfl⟩

variable {E : Point} {p : ℕ} [Fact p.Prime]
  {U : Shader p Unit} {X : Warp E.R (Paint K)} {T : ENV.Staff X Unit}
  {O : Coat U T}
  {S : Finset (Place ℚ)} {k a α c γ : ℝ} {r s : Paint K}

lemma price_berth (p : O.Price S x z B c γ a α l h b r) (thin : h - l ≤ Real.log 2 / 10) :
    Berth B :=
  ⟨_, _, _, p.sash, thin, p.pos⟩

lemma price_visa (p : O.Price S x z B c γ a α l h b r)
    (thin : h - l ≤ Real.log 2 / 10) (active : ¬ U.idle) :
    Visa S k x B l h b c a (tariff K S k x b) := by
  rcases p.eligible with e | e | e
  · refine ⟨p.sash, thin, p.pos, ?_, e.2.2.1, rfl⟩
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos l).le
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr p.sash.lo_hi) p.pos.le).trans_lt
      (e.2.1.trans (e.1 ▸ e.2.2.1))
  · exact ⟨p.sash, thin, p.pos, e.2.1, e.2.2, rfl⟩
  · exact False.elim (active e.1)

lemma Visa.price (v : Visa S k x B l h b c a s) (ne : x ≠ z) (n : U.n = 0) (le : O.c ≤ k) :
    O.Price S x z B c 0 a 0 l h b s := by
  rw [v.tariff]
  apply Coat.Price.of_le ne v.sash v.positive (.inr (.inl ⟨n, v.small, v.early⟩)) .tariff
  apply (tack K x).monotone'
  exact Finset.sum_le_sum (fun w _ i =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le v.positive.le) (Pin.base_nonneg w i))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
