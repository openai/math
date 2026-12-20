module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-!
# Raw units and the principal line map
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}}

lemma Hom.rawUnitMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (u : Z.Rawˣ) :
    f.rawUnitMap (g.rawUnitMap u) = (f ≫ g).rawUnitMap u := by
  ext1; simp

lemma rawUnitMap_id (u : X.Rawˣ) : (𝟙 X : X ⟶ X).rawUnitMap u = u := by
  ext1; simp

lemma Hom.principal_rawUnitMap (f : X ⟶ Y) (u : Y.Rawˣ) :
    X.principalLine (f.rawUnitMap u) = f.lineMap (Y.principalLine u) :=
  (f.lineMap_principalLine u).symm

def rawΓ (X : Scheme.{0}) : (Γ(X, ⊤))ˣ →* X.Rawˣ :=
  Units.map X.toSpecΓ.spCoord

lemma rawΓ_injective (X : Scheme.{0}) : Function.Injective X.rawΓ := by
  intro u v h
  have e : X.toSpecΓ.spCoord u = X.toSpecΓ.spCoord v := congrArg Units.val h
  refine Units.ext (X.germOs_ext fun x hx => ?_)
  rw [← Hom.spCoord_toSpecΓ, ← Hom.spCoord_toSpecΓ, e]

lemma Hom.rawUnitMap_rawΓ (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    f.rawUnitMap (Y.rawΓ u) = X.rawΓ (f.unitMap u) := by
  apply Units.ext
  funext x
  change (f.rawMap (Y.toSpecΓ.spCoord u)) x = X.toSpecΓ.spCoord (f.appTop u) x
  rw [rawMap_apply, spCoord_toSpecΓ, spCoord_toSpecΓ]
  exact f.mapOs_germOs ⊤ x trivial u

lemma pt.evalU_rawΓ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (u : Γ(X, ⊤)ˣ) :
    x.evalU (X.rawΓ u) = x.evalUnit u := by
  apply Units.ext
  change x.eval (X.toSpecΓ.spCoord u) = x.evalΓ u
  rw [← Hom.rawOf_adj, Sp.adj_toSpecΓ, RingHom.id_apply, x.eval_rawOf_top]

lemma exists_rawΓ {u : X.Rawˣ} (h : X.principalLine u = 1) :
    ∃ v, X.rawΓ v = u := by
  have hu := X.reg_principalLine u
  rw [h] at hu
  obtain ⟨v,hv⟩ := RegOn.exists_section (U := ⊤) (fun x _ => (hu x).scheme)
  have : IsUnit v := X.toRingedSpace.isUnit_of_isUnit_germ ⊤ v fun x hx =>
    show IsUnit (X.germOs ⊤ x hx v) from (hv x hx).symm ▸ Pi.isUnit_iff.mp u.isUnit x
  exact ⟨this.unit, Units.ext (funext fun x => (Hom.spCoord_toSpecΓ v x).trans (hv x trivial))⟩

lemma Hom.exists_rawΓ (f : X ⟶ Y) (hf : Function.Bijective f.appTop)
    {u : X.Rawˣ} (h : X.principalLine u = 1) :
    ∃ v, f.rawUnitMap (Y.rawΓ v) = u := by
  obtain ⟨v,rfl⟩ := Scheme.exists_rawΓ h
  have : Function.Bijective f.unitMap := Units.map_bijective hf
  obtain ⟨w,rfl⟩ := this.surjective v
  exact ⟨w, f.rawUnitMap_rawΓ _⟩

lemma exists_principalLine {L : X.Line} (h : X.pic L = 0) : ∃ u, X.principalLine u = L := by
  have : X.pic 1 = X.pic L := h.symm
  obtain ⟨u,hu⟩ := X.pic_eq.mp this
  exact ⟨u, by simpa only [mul_one] using hu⟩

end AlgebraicGeometry.Scheme
