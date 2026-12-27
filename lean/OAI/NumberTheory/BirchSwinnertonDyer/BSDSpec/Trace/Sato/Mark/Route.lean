module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.CabinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Embedding the Galois group

The route condition for restriction, by the cartesian localization square.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

open P3

lemma route_restrict {K : Type} [Field K] [NumberField K] [Places K]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    Route (GalAbs.restrict i).toMonoidHom := by
  intro v r hr
  let p := ratPlace v.p
  have H : p.IsCompletionTower v := v.isCompletionTower_rat
  let j : AlgebraicClosure p.Completion →ₐ[p.Completion] AlgebraicClosure v.Completion :=
    IsAlgClosed.lift
  obtain ⟨σ, s⟩ := H.exists_square_fin i j
  let w : WeilGroup v.p := WeilGroup.mk
    (GalAbs.restrict j (localFrob v.Completion)) (v.inertiaDeg ℚ) (by
      rw [zpow_natCast, div_eq_mul_inv]; exact H.localFrob_restrict j)
  refine ⟨σ⁻¹, w^r, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [WeilGroup.deg_pow]
    exact mul_pos (Int.natCast_pos.mpr hr) (Int.natCast_pos.mpr (v.inertiaDeg_pos ℚ))
  · rw [FPlace.arithFrob, ← map_pow]
    have he := s.restrict_loc_fin (localFrob v.Completion ^ r)
    rw [map_pow (GalAbs.restrict j)] at he
    erw [map_pow WeilGroup.gal, ← he]
    simp [mul_assoc]
  · intro z hz g he
    apply (s.mem_inertia_iff g).mp
    change GalAbs.restrict i g = _ at he
    rw [he, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, inv_inv,
      mul_inv_cancel, mul_one]
    exact (p.loc_mem_inertia _).mpr (WeilGroup.gal_mem z hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
