module
public import OAI.NumberTheory.BSD.C10.Match.Diagonal
public import OAI.NumberTheory.BSD.C10.Match.PatchBuild
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# The normalized mass germs

For the standard ribbon at each pair count, divide out the known
`tiny` factors. Every layout mass is a finite weighted sum of
these normalized germs (pulled back under permutations), even
agreeing on the legal domain. This is the crucial uniformity allowing
the coordinated second-variation forms in the patch.

For coordinate-plane arguments we come down to the one-pair germ
by factorization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.PairSeed

open Filter Match QHerm
open scoped Topology Matrix Matrix.Norms.Frobenius

variable {e : Engine} (s : PairSeed e)

def normalized (P : Type) [Fintype P] [DecidableEq P] (Z : QHerm (P × Bool)) : ℝ :=
  (s.tiny ^ Fintype.card P)⁻¹ * s.mass (s.batch P) Z

def onePair (Z : QHerm Bool) : ℝ :=
  s.tiny⁻¹ * s.mass s.pair Z

namespace Core
variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
    {s} (h : s.Core)
    {P Q : Type} [Fintype P] [DecidableEq P]

include h

theorem normalized_reindex [Fintype Q] [DecidableEq Q] (f : P ≃ Q) :
    ∀ᶠ Z in 𝓝 0, s.normalized Q Z = s.normalized P (Z.submatrix (f.prodCongr (.refl _))) := by
  filter_upwards [(s.root.pow (.of (Q × Bool))).legal_zero.eventually] with Z hZ
  rw [normalized, normalized, h.mass_batch_reindex f hZ, Fintype.card_congr f]

theorem onePair_zero : s.onePair 0 = 1 :=
  inv_mul_cancel₀ h.tiny_pos.ne'

theorem normalized_diagonal [Nonempty P] (z : P × Bool → ℝ)
    (hz : (s.root.pow (.of (P × Bool))).Legal (diagonal z)) :
    s.normalized P (diagonal z) =
      ∏ i : P, s.onePair (diagonal fun b => z (i,b)) := by
  unfold onePair
  rw [normalized, h.mass_batch_diagonal z hz, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, inv_pow]

private theorem plane (i j : P) (b c : Bool) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ᶠ v : ℝ in 𝓝 0,
      s.normalized P (u • axis (j,c) + v • axis (i,b)) =
        ∏ k : P, s.onePair ((if k = j then u else 0) • axis c +
                            (if k = i then v else 0) • axis b) := by
  have : Nonempty P := ⟨i⟩
  let t := s.root.pow (.of (P × Bool))
  have hu : Tendsto (fun u : ℝ => u • axis (j,c)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).smul_const (axis (j,c))
  filter_upwards [hu.eventually t.legal_zero.eventually] with u hu
  have hv : Tendsto (fun v : ℝ => u • axis (j,c) + v • axis (i,b))
      (𝓝 0) (𝓝 (u • axis (j,c))) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).smul_const (axis (i,b))).const_add (u • axis (j,c))
  filter_upwards [hv.eventually hu.eventually] with v hv
  simp only [axis, ← diagonal_single, ← diagonal_add] at hv ⊢
  rw [h.normalized_diagonal _ hv]
  refine Finset.prod_congr rfl fun k _ => congrArg (s.onePair ∘ diagonal) ?_
  funext d
  simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  congr 1
  · by_cases h : d = c <;> simp [h]
  · by_cases h : d = b <;> simp [h]

theorem normalized_same (i : P) (b c : Bool) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ᶠ v : ℝ in 𝓝 0,
      s.normalized P (u • axis (i,c) + v • axis (i,b)) =
        s.onePair (u • axis c + v • axis b) := by
  filter_upwards [h.plane i i b c] with u hu
  filter_upwards [hu] with v hv
  rw [hv, Fintype.prod_eq_single i]
  · simp
  · intro k hk; simp [hk, h.onePair_zero]

theorem normalized_diff {i j : P} (hij : i ≠ j) (b c : Bool) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ᶠ v : ℝ in 𝓝 0,
      s.normalized P (u • axis (j,c) + v • axis (i,b)) =
        s.onePair (v • axis b) * s.onePair (u • axis c) := by
  filter_upwards [h.plane i j b c] with u hu
  filter_upwards [hu] with v hv
  rw [hv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_single_of_mem j (by simp [hij.symm])]
  · simp [hij, hij.symm]
  · intro k hk hk'
    simp [hk', (Finset.mem_erase.mp hk).1, h.onePair_zero]

theorem panel_normalized {I : Idx} {E : e.External} {R : Type} [Fintype R]
    (d : Layout s.duo.lim E.lim R P I)
    {Z : QHerm I} (hZ : (s.root.pow I).Legal Z) :
    s.mass (s.panel I E d) Z =
      ∑ r, d.weight s.tiny r * s.normalized P (Z.submatrix (d.ribbon r).order) := by
  rw [mass_panel]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [stripe, h.mass_prog _ (.refl P) hZ, normalized, Layout.weight, mul_comm _ (d.piece r).vol,
    mul_assoc, ← mul_assoc (s.tiny ^ _), mul_inv_cancel₀ (pow_ne_zero _ h.tiny_pos.ne'),
    one_mul, mul_comm]
  rfl

end Core
end OAI.NumberTheory.BSD.C10.PairSeed
