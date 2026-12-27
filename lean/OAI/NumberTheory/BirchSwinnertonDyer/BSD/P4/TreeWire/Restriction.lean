module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireRefines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Verified

/-!
# Restriction maps on tree wires
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace TreeWire

variable {C : Context} (X Y : TreeWire C)

/-- Characterization via cell restrictions. -/
structure ResSpec (f : X.wide ⟶ Y.wide) : Prop where
  fits : f.Fits 1
  onE {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b) :
    f.onE ha hb (fits.le ab) = (X.dressE a).res (Y.dressE b)
  app (v k l) :
    (f.localMap v).app ((fits v).refl k) ((fits v).refl l) =
      (X.dressB v k l).res (Y.dressB v k l)

lemma ResSpec.unique {f g} (h : X.ResSpec Y f) (k : X.ResSpec Y g) : f = g :=
  Wide.Hom.ext _ _ fun v => Wide.Band.Hom.ext_strict (h.fits v) (k.fits v)
    fun i j => (h.app v i j).trans (k.app v i j).symm

open Classical in
/-- Restriction from X to Y. -/
def res : X.wide ⟶ Y.wide :=
  if h : ∃ f, X.ResSpec Y f then h.choose else 0

lemma ResSpec.eq {f} (h : X.ResSpec Y f) : X.res Y = f := by
  have e : ∃ f, X.ResSpec Y f := ⟨_,h⟩
  rw [res,dite_eq_left e]
  exact e.choose_spec.unique _ _ h


lemma ResSpec.exists (h : ∃ f, X.ResSpec Y f) : X.ResSpec Y (X.res Y) := by
  rw [res,dite_eq_left h]
  exact h.choose_spec

namespace Valid
variable {X Y} {Z : TreeWire C}
variable (hx : X.Valid) (hy : Y.Valid) (h : X.Refines Y.toTreeWireData)
include hx hy h

lemma res_spec : X.ResSpec Y (X.res Y) := by
  exact (hx.exists_restriction hy h).elim (fun f ⟨p,a,b⟩ => ResSpec.exists _ _ ⟨f,p,a,b⟩)

lemma res_fits : (X.res Y).Fits 1 := (hx.res_spec hy h).fits

lemma res_onE {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b) :
    (X.res Y).onE ha hb ((hx.res_fits hy h).le ab) =
      (X.dressE a).res (Y.dressE b) :=
  (hx.res_spec hy h).onE ha hb ab

lemma res_app (v k l) :
    ((X.res Y).localMap v).app ((hx.res_fits hy h v).refl k) ((hx.res_fits hy h v).refl l) =
      (X.dressB v k l).res (Y.dressB v k l) :=
  (hx.res_spec hy h).app ..

lemma res_read {a k} (v l) (ha : X.High a) (hb : Y.High a) (hk : k ≤ -a v) :
    (X.dressE a).res (Y.dressE a) ≫ Y.wide.read v l hb hk =
      X.wide.read v l ha hk ≫ (X.dressB v k l).res (Y.dressB v k l) := by
  rw [← hx.res_onE hy h ha hb le_rfl, ← hx.res_app hy h]
  exact ((X.res Y).read_app' ..).symm


open Wide.Band.Hom

omit hy h in
lemma res_id : X.res X = 𝟙 _ := by
  refine Wide.Hom.ext _ _ fun v =>
    ext_strict (hx.res_fits hx (.refl _) v) (Fits.id _) (fun k l => ?_)
  rw [hx.res_app hx (.refl _),(hx.validB ..).res_id]
  exact (app_id_self (X.wide.band v) k l).symm

lemma res_comp (hz : Z.Valid) (t : Y.Refines Z.toTreeWireData) :
    X.res Y ≫ Y.res Z = X.res Z := by
  refine Wide.Hom.ext _ _ fun v => ?_
  rw [Wide.Hom.localMap_comp]
  have a := hx.res_fits hy h v
  have b := hy.res_fits hz t v
  refine ext_strict (a.trans b) (hx.res_fits hz (h.trans t) v) (fun k l => ?_)
  rw [← app_app (a.refl k) (a.refl l) (b.refl k) (b.refl l),
    hx.res_app hy h,hy.res_app hz t,hx.res_app hz (h.trans t)]
  exact (hx.validB ..).res_comp (hy.validB ..) (hz.validB ..) (h.cellB ..) (t.cellB ..)

@[expose] def resIso (t : Y.Refines X.toTreeWireData) : X.wide ≅ Y.wide where
  hom := X.res Y
  inv := Y.res X
  hom_inv_id := (hx.res_comp hy h hx t).trans hx.res_id
  inv_hom_id := (hy.res_comp hx t hy h).trans hy.res_id

end Valid
end TreeWire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
