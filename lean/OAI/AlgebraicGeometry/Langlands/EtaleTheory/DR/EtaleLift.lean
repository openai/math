module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Printed
public import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBCTensor

/-! # Étale base change for the affine excision certificate -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG

variable {K : Type} [Field K] {X Y Y' : Over (spec K)}

public lemma Die.locally {P : RingProperty} (a : Die X) (b : Die Y) {f : Y ⟶ X}
    (h : Locally P f.left) : P (a.res b f) :=
  (h.base (IsPullback.of_horiz_isIso ⟨a.w b.toPlot f.left⟩)).spec

public lemma Die.formal (a : Die X) (b : Die Y) {f : Y ⟶ X}
    (h : Etale f.left) : (a.res b f).FormallyEtale := by
  let := (a.res b f).toAlgebra
  have : Algebra.Etale a.A b.A := a.locally b h
  exact inferInstanceAs (Algebra.FormallyEtale a.A b.A)

open CommRingCat (ofHom)

namespace Scene

open NumberTheory.Langlands

variable {f : Y' ⟶ Y} (y : Die Y) (y' : Die Y')

public lemma Stretch.push (s : Stretch f) :
    IsPushout (ofHom (y.res s.a s.q)) (ofHom (y.res y' f))
      (ofHom (s.a.res s.a' s.g)) (ofHom (y'.res s.a' s.q')) := by
  have h : IsPullback (sp (s.a.res s.a' s.g)) (sp (y'.res s.a' s.q'))
      (sp (y.res s.a s.q)) (sp (y.res y' f)) := by
    simp only [Die.res,Plot.ringMap,AffCoeff.sp_ring]
    apply s.pb.flip.of_iso (asIso s.a'.x).symm (asIso s.a.x).symm
      (asIso y'.x).symm (asIso y.x).symm <;> simp
  exact h.of_spec.cr

def Stretch.ep (h : Etale f.left) (s : Stretch f) :
    letI := (y.res y' f).toAlgebra
    Pad y.A y'.A s.a.Ω s.a'.Ω :=
  letI := (y.res y' f).toAlgebra
  { act r := .mk' (fun x => y.res s.a s.q r • x) (fun _ _ => smul_add ..)
    add m := .mk' (fun x => y'.res s.a' s.q' m • s.a.bar s.a' s.g x) (by intros; rw [map_add,smul_add])
    ok := by
      have b := Forms.bc_formallyEtale (s.a.allows s.a' s.g) (s.a.over s.a' s.g)
        (s.a.formal s.a' (h.base s.pb))
      have k := b.res (s.push y y')
      exact ⟨Module.compHom _ (y.res s.a s.q),fun _ _ => rfl,
        (k.fromTensor (R:=y.A) (S:=y'.A)).toAddEquiv,
        fun m x => k.fromTensor_tmul (R:=y.A) (S:=y'.A) m x⟩
  }

public lemma Printed.etale {S : Scene Y} {T : Scene Y'} (h : Printed S)
    (c : Cart S T f) (g : Etale f.left) (u : IsAffine Y'.left) : Printed T := by
  obtain ⟨y⟩ := Die.exists_of h.aff
  obtain ⟨y'⟩ := Die.exists_of u
  let := (y.res y' f).toAlgebra
  have : Module.Flat y.A y'.A := y.locally y' g.smooth.flat
  refine Roller.printed ⟨Stretch.ep y y' g, ?_⟩ c h u
  intro s t i i' a b d
  constructor
  · intro r x
    change s.a.bar t.a i (y.res s.a s.q r • x) =
      y.res t.a t.q r • s.a.bar t.a i x
    rw [Forms.map_form_smul,Die.res_res,a]
  · intro m x
    change s.a'.bar t.a' i' (y'.res s.a' s.q' m • s.a.bar s.a' s.g x) =
      y'.res t.a' t.q' m • t.a.bar t.a' t.g (s.a.bar t.a i x)
    rw [Forms.map_form_smul, Die.res_res,b,Die.bar_bar, Die.bar_bar,d]

end Scene
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
