module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# The rank-reduction device

This tame operator should have small global rank, yet act as
identity at the given sensor after projection to the exceptional
sector.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category Preadditive P2 P3 Log BSD.Bound

variable {R : Realization} [R.World] {p : Nat.Primes}

structure Trim (C : ℝ) (w : Loom R p) (n : ℕ) (s : ℝ) (t : Stamp p) (h : Fuzz p) where
  cut : w.win s ⟶ w.win s
  small : R.rankA.raw cut ≤ C * (1+w.d) * h.δ
  fix : (R.eye p n).map cut ≫ w.ticket n s (smudged t h.δ) = w.ticket n s (smudged t h.δ)

/-- Availability of trims, in tame families. -/
def Trims (R : Realization) [R.World] (p : Nat.Primes) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} {u S W n}, Stage (R := R) (p := p) u S W n →
    ∀ (s : I → ℝ) (t : I → Stamp p) (h : I → Fuzz p),
    Moderate u s →
    ScaledModerate u 0 (fun i => (h i).δ⁻¹) →
    ∃ a : ∀ i, Trim C (W i) (n i) (s i) (t i) (h i),
      Tight R (.basic u) S (fun i => (a i).cut)


namespace Trim

variable {C : ℝ} {w : Loom R p} {n : ℕ} {s} {t : Stamp p} {h : Fuzz p}
    (a : Trim C w n s t h)

lemma fixes (f : w.see n s ⟶ w.see n s)
    (hf : w.ticket n s (smudged t h.δ)ᶜ ≫ f = 0) :
    (R.eye p n).map a.cut ≫ f = f := by
  rw [Loom.ticket_compl,sub_comp,id_comp,sub_eq_zero] at hf
  rw [hf, ← assoc,a.fix]

lemma err (hn : 1 ≤ n) :
    (R.eye p n).map a.cut ≫
      ((R.eye p n).map (w.blur n s t h) - w.ticket n s (cap p t)) =
    (R.eye p n).map (w.blur n s t h) - w.ticket n s (cap p t) := by
  apply a.fixes
  rw [comp_sub,w.blur_good n s t h hn le_rfl, sub_self]

def gain (k : Fuzz p) := a.cut ≫ (w.blur n s t k - w.blur n s t h)

lemma gain_small (k : Fuzz p) :
    R.rankA.raw (a.gain k) ≤ C * (1+w.d) * h.δ :=
  (R.rankA.raw_comp_le_left ..).trans a.small

lemma gain_eq (hn : 1 ≤ n) {k : Fuzz p} (le : k.δ ≤ h.δ) :
    (R.eye p n).map (a.gain k) =
    (R.eye p n).map (w.blur n s t k) - (R.eye p n).map (w.blur n s t h) := by
  rw [gain,Functor.map_comp,Functor.map_sub]
  apply a.fixes
  rw [comp_sub,w.blur_good n s t h hn le_rfl,
    w.blur_good n s t k hn (compl_le_compl (smudged_mono t le)),sub_self]

end Trim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
