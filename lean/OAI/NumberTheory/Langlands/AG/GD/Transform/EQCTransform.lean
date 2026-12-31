module

public import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform
public import OAI.NumberTheory.Langlands.AG.VDivReal
import OAI.NumberTheory.Langlands.AG.EQC.Dual
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Pullback along naturally isomorphic maps -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Transform
open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f g : X ⟶ Y} {a : Map G H f} {b : Map G H g}
  (r : Transform a b)

def eqc (M : EQC H) : (EQC.pull a).obj M ⟶ (EQC.pull b).obj M where
  hom := {
    app x := M.act (r.edge x)
    app_add _ := map_add _
    app_smul _ := map_smul _
    naturality := by
      intro A B x y φ h v
      exact (M.map_act φ (r.edge x) (r.edge y)
        (by rw [← f.naturality,h]) (by rw [← g.naturality,h])
        ((r.obj.naturality φ x).symm.trans (congrArg _ h)) v).symm
  }
  app_act := by
    rintro A _ _ d ⟨rfl,rfl⟩ v
    have e : G.Edge d _ _ := ⟨rfl,rfl⟩
    have k := (e.push a).comp (r.edge _)
    exact (M.act_act (e.push a) (r.edge _) k rfl v).trans
      (M.act_act (r.edge _) (e.push b) k (r.natural d) v).symm

instance (M : EQC H) : IsIso (r.eqc M) := by
  have : IsIso ((EQC.forget G).map (r.eqc M)) :=
    QC.isIso_of_app_bijective _ fun _ x => M.act_bij (r.edge x)
  exact isIso_of_reflects_iso _ (EQC.forget G)


def iso : EQC.pull a ≅ EQC.pull b :=
  NatIso.ofComponents (fun M => asIso (r.eqc M)) <| by
    intro M N φ
    ext A x v
    exact (φ.app_act (r.edge x) v).symm

include r

lemma epic : EPic.pull a = EPic.pull b :=
  AddMonoidHom.ext (by
    rintro ⟨M⟩
    exact (ELine.cls_eq_iff (M.pull a) (M.pull b)).mpr ⟨r.iso.app M.sheaf⟩)

lemma epicR : EPicR.pull a = EPicR.pull b := congrArg RealCoeff.map r.epic

end OAI.NumberTheory.Langlands.AG.GD.Transform
