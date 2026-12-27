module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Swift.Swift

/-! # Curvature via square-root levels -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory P3 Paired Vol Fold Depth Jensen SharedCat

variable {P : Probe} [P.Saturated]

theorem Plots.of_strict (i : Precision.Index) {Q : Pair (EntCat (Ban ℂ P)) ℤ}
    {b : Q ⟶ Q} (hb : b ≫ b = b) (h : Fold.Strict Ban.rank (Q.mask b hb)) (s : Speed) :
    Plots i b (pot (realize (Q.mask b hb) s).blocks.p) := by
    have w := (h.rapidBounds s).hyp.bounds
    refine ⟨w.normalized_entire, _, w.curvature_entire, fun D => ?_⟩
    have k := (Swift.measurement h s _ i D _ (Lv.plain_eq i D)).2.2
    rw [Lv.substitutionId.integral_injOn (fun _ _ => trivial) (Set.injOn_id _), Set.image_id] at k
    refine Alternates.congr ⟨k.1,k.2.symm⟩ fun j => ?_
    rw [Len.rk_eq_len_image]
    exact (LengthInf.std _).len_iso (Q.maskImageIso b hb (diskRealization i D) (std _) (std _) j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
