module

public import OAI.NumberTheory.BSD.AG.Metric.ArithFrobCore
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
## Compatibility with Frobenius on number fields

For unramified Galois number fields under the ambient field, the
absolute lift restricts to the usual arithmetic Frobenius.
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits ShaFiniteness

variable {p : Nat.Primes}

public lemma arithFrob_restrict (e : Pad p) (K : Amb) [Normal ℚ K] :
    ∃ g : Gal(K/ℚ), ∀ x : K, (g x : ℂ) = arithFrob e x :=
  let f : Gal(ℂ/ℚ) :=
    { arithFrob e with commutes' := (arithFrob e).toRingHom.toRatAlgHom.commutes' }
  ⟨_, f.restrictNormal_commutes K⟩

public lemma arithFrob_mem (e : Pad p) {K : Amb} [Normal ℚ K] {x : ℂ} (hx : x ∈ K) :
    arithFrob e x ∈ K := by
  obtain ⟨g,h⟩ := arithFrob_restrict e K
  exact (h ⟨x,hx⟩) ▸ (g ⟨x,hx⟩).prop

variable {K : Amb} [NumberField K] [IsGalois ℚ K]

public lemma arithFrob_eq (h : Unram K p) (e : Pad p) (v : FinEmb K p)
    (hv : ∀ x : K, ‖e x‖ = ‖v x‖) (x : K) :
    arithFrob e x = (frobeniusAt v x : ℂ) := by
  obtain ⟨g,hg⟩ := arithFrob_restrict e K
  have his : IsFrobenius v g := by
    intro y hy
    rw [← map_pow, ← map_sub, ← hv]
    change ‖e ((g y : ℂ) - (y:ℂ)^p.val)‖ < _
    rw [hg]
    exact arithFrob_congr e y ((hv y).trans_le hy)
  rw [← pad_frob_unique h his, hg]

public lemma arithFrob_congr_of_unram (h : Unram K p) (e : Pad p)
    {x : ℂ} (hx : x ∈ K) (hxe : ‖e x‖ ≤ 1) :
    ‖e (arithFrob e x - x ^ p.val)‖ ≤ (p.val : ℝ)⁻¹ :=
  Unram.le_inv_p h (e.toRingHom.comp K.val.toRingHom)
    (x := ⟨_, K.sub_mem (arithFrob_mem e hx) (pow_mem hx p.val)⟩)
    (arithFrob_congr e x hxe)

end OAI.NumberTheory.BSD
