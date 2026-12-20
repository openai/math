module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Torsion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top

/-! # Torsion from tame groups -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {p n : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))}

lemma Tame.torsion_bijective (h : Tame A n)
    {X Y : Scheme} {s : X ⟶ Sp (G p)} {t : Y ⟶ Sp (G p)}
    (f : Y ⟶ X) (e : f ≫ s = t) (y : Y.GeomPt) :
    Function.Bijective (((A.etPull f e).torsion n).app y) := by
  exact (h.bijOn f e y).bijective

lemma Tame.pulls (h : Tame A n) :
    Pulls (A.pocket.torsion n) where
  base _ := rfl
  bijective _ x := h.torsion_bijective _ (Category.comp_id _) x

lemma Tame.pulls_geo (h : Tame A n) :
    (A.pocketG.torsion n).Pulling (fun v => EtSite.map (Sp.map (ιg v))) where
  base _ := rfl
  bijective v x := h.torsion_bijective _ (tipg_hom p v) x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
