module

public import OAI.NumberTheory.Langlands.ED.Realize
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
import OAI.NumberTheory.Langlands.ED.TowerGeometry
import OAI.NumberTheory.Langlands.ED.TE.TowerMaps
import OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit.ExactFamily

/-!
# Scaling a finite list of arrows to level one
-/

namespace OAI.NumberTheory.Langlands.ED.Dome

open _root_.CategoryTheory AG LineData

noncomputable section

/-- Integer scaling of the coordinate. -/
@[expose] public def times (n : ℕ) : Matrix Unit Unit GaussRat :=
  Matrix.of fun _ _ => n

variable [Curve] [OriginData] [LineData] [Division] [Realize] [CurveLaw] [AffineLimitLaw]
variable {W V : Width Unit} {ι : Type} [Finite ι]
variable (f : ι → Division.Arrow W V)

private theorem lower :
    ∃ (n : ℕ), n ≠ 0 ∧
    ∃ (X Y : Bund (EP Unit))
      (u : (L W).sheaf ≅ (QC.pull (TE.level n)).obj X.obj)
      (v : (L V).sheaf ≅ (QC.pull (TE.level n)).obj Y.obj),
      ∀ i, ∃ g, realize (f i) ≫ v.hom = u.hom ≫ (QC.pull (TE.level n)).map g := by
  obtain ⟨n, D, t, ht⟩ := ((TE.isAffineLimit Unit).eventually_diagram
    (fun _ : ι => false) (fun _ => true)
    (Bool.rec (L W).bund (L V).bund) (fun i => ⟨realize (f i)⟩)).exists
  refine ⟨n.val, n.val_ne_zero, D false, D true,
    (Bund.ι _).mapIso (t false), (Bund.ι _).mapIso (t true), fun i => ?_⟩
  obtain ⟨g, e⟩ := ht i
  rw [← Category.assoc] at e
  have k := (t true).eq_comp_inv.mp e
  have k := congrArg ((Bund.ι _).map) k
  exact ⟨g.hom, k⟩

/-- After simultaneous integer scaling, all the arrows come from level one
(with uniform choices of bundles and isomorphisms). -/
public theorem scale :
    ∃ (n : ℕ), n ≠ 0 ∧
    ∃ (X Y : Bund (EP Unit))
      (u : (L (W.pull (times n))).sheaf ≅ (QC.pull (TE.level 1)).obj X.obj)
      (v : (L (V.pull (times n))).sheaf ≅ (QC.pull (TE.level 1)).obj Y.obj),
      ∀ i, ∃ g, realize (Division.pull (times n) (f i)) ≫ v.hom =
        u.hom ≫ (QC.pull (TE.level 1)).map g := by
  obtain ⟨n, hn, X, Y, u, v, e⟩ := lower f
  let a := times n
  have eq : TE.change a ≫ TE.level n = TE.level 1 := by
    refine Space.hom_ext fun _ x => funext fun ⟨⟩ => ?_
    simp [a, times, hn]
  rw [← eq]
  let F := QC.pull (TE.change a)
  refine ⟨n, hn, X, Y, (pullIso a W).symm ≪≫ F.mapIso u,
    (pullIso a V).symm ≪≫ F.mapIso v, fun i => ?_⟩
  obtain ⟨g, p⟩ := e i
  refine ⟨g, ?_⟩
  change realize (Division.pull a (f i)) ≫ ((pullIso a V).inv ≫ F.map v.hom) =
    ((pullIso a W).inv ≫ F.map u.hom) ≫ F.map ((QC.pull (TE.level n)).map g)
  simp only [realize_pull, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp, p, F.map_comp]

end
end OAI.NumberTheory.Langlands.ED.Dome
