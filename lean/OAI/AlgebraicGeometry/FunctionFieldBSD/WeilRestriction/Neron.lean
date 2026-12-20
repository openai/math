module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Mapping
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Abelian
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# Weil restriction of Néron models

Along a Belyi map étale on the window: the Weil restriction
of the Néron model is the new Néron model,
and preserves the good window there.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

variable {B C : Base} {A : AGp (Sp B.K)} {f : BaseCover B C} {s : Window B} {t : Window C}

public structure Restricted (f : BaseCover B C) (t : Window C)
    (N : NeronModel B.η.hom A) where
  A : AGp (Sp C.K)
  av : A.AbVar
  model : NeronModel C.η.hom A
  res : WeilRes f.hom model.G N.G
  good : AGp t.U
  cart : AGp.Cart t.j good model.G
  ab : good.AbVar

public theorem exists_restricted [WeilTheory] [Neron]
    (u : OverCover f s t) [Etale u.hom]
    (hA : A.AbVar) (N : NeronModel B.η.hom A)
    {G : AGp s.U} (c : AGp.Cart s.j G N.G) (hg : G.AbVar) :
    Nonempty (Restricted f t N) := by
  have : AlgebraicGeometry.IsNoetherian C.X := {}
  have hq := Neron.qp B hA N
  obtain ⟨R,⟨r⟩⟩ := WeilTheory.exists_res f.hom N.G hq
  have hs := r.smooth
  let Q := R.baseChange t.j
  let d := R.cart t.j
  let M : NeronModel _ (R.baseChange C.η.hom) :=
    ⟨R,R.cart _,hs,r.mapping f.cart N.mapping⟩
  let w : WeilRes u.hom Q G := r.baseChange u.cart.flip d c
  have hp := w.proper hg
  have hc := w.geo hg
  have hs' : Smooth Q.alg.π :=
    MorphismProperty.of_isPullback (P := @Smooth) d.alg.pb hs
  have hav : (R.baseChange C.η.hom).AbVar := by
    obtain ⟨a,-⟩ := (R.cart _).exists_factor d t.triangle
    rw [AGp.abVar_iff_of_field, ← AGp.good_iff_of_field]
    exact ⟨MorphismProperty.of_isPullback (P := @IsProper) a.alg.pb hp,
      MorphismProperty.of_isPullback (P := @Smooth) a.alg.pb hs',
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) a.alg.pb hc⟩
  have hq' := MorphismProperty.of_isPullback (P := @IsQuasiProjective) d.alg.pb
    (Neron.qp C hav M)
  exact ⟨_, hav, M, r, Q, d, ⟨hs',hc⟩, (isProjective_iff _).mpr ⟨hq',hp⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
