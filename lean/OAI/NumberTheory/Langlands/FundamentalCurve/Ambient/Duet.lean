module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Stem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Braid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Unison

/-!
A dock for two presentations; canonical unison via braid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Dock

variable {l : Type} [Field l] {C : Type 2} [Category.{1} C]
variable {F : Aff l ⥤ C} (N : Dock F) {X Y : N.site.Test}

def isoEquiv : (X ≅ Y) ≃ (N.obj X ≅ N.obj Y) where
  toFun f := ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id⟩
  invFun f := ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma dense (i : N.I) : IsDenseView (N.add i) := inferInstance

lemma pool (i : N.I) {U : Display (N.b i).k} (j : DisplayMap U (N.b i).D)
    (h : Stem j) (p : IsPrest U) : Pool (N.rooted i j) := inferInstance

end Dock

namespace Duet

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D U : Display k} {E V : Display l}
variable {S : Scene D C} {T : Scene E C}
variable {e : Retag k l} [IsSite D] [IsSite E]
variable (σ : S.aff ≅ e.functor ⋙ T.aff)

/-- Two-bank dock. -/
abbrev pair : Dock T.aff where
  I := Bool
  b
  | false => { k := k, D := D, S := S, e := e, iso := σ }
  | true => { k := l, D := E, S := T, e := .refl l, iso := Iso.refl _ }

abbrev site := (pair σ).site

abbrev L : View e D (site σ) := (pair σ).add false
abbrev R : View (.refl l) E (site σ) := (pair σ).add true

instance : IsDenseView (L σ) := (pair σ).dense false
instance : IsDenseView (R σ) := (pair σ).dense true

variable (i : DisplayMap U D) (j : DisplayMap V E)

abbrev x : View e U (site σ) := (pair σ).rooted false i
abbrev y : View (.refl l) V (site σ) := (pair σ).rooted true j

lemma tuned {P} (a : U.Obj P) (b : V.Obj (e.obj P))
    (v : (x σ i).obj ⟨_, a⟩ ≅ (y σ j).obj ⟨_, b⟩) :
    Tuned σ i j a b ((pair σ).isoEquiv v) ↔ baseMap v.hom = 𝟙 _ := by
  let X := (x σ i).obj ⟨_,a⟩
  let Y := (y σ j).obj ⟨_,b⟩
  have h : Tuned σ i j a b ((pair σ).isoEquiv v) ↔
      (pair σ).arr v.hom ≫ ((pair σ).mark Y).go =
        ((pair σ).mark X).go ≫ T.aff.map (𝟙 _) := by
    rw [T.aff.map_id,Category.comp_id]
    have r : ((pair σ).mark Y).go = T.port (j.obj ⟨_,b⟩) := Category.comp_id _
    rw [r]
    rfl
  rw [h,(pair σ).over]
  exact (((pair σ).mark X).bij.1).eq_iff

def eqv (P) :
    Braid (x σ i) (y σ j) P ≃ Unison.Pair σ i j P where
  toFun s := ⟨s.x,s.y,(pair σ).isoEquiv s.v,(tuned ..).2 s.base⟩
  invFun t := ⟨t.x,t.y,(pair σ).isoEquiv.symm t.iso,(tuned ..).1 t.base⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [p : IsPrest U] [q : IsPrest V] [h : Stem i] [d : Stem j]

instance : Pool (x σ i) := (pair σ).pool false i h p
instance : Pool (y σ j) := (pair σ).pool true j d q

omit q in
lemma visite : Pool.Visits (x σ i) (y σ j) :=
  @Dock.visits _ _ _ _ _ (pair σ) false _ i h p true _ j d

omit p in
lemma visiter : Pool.Visits (y σ j) (x σ i) :=
  @Dock.visits _ _ _ _ _ (pair σ) true _ j d q false _ i h

/-- The canonical span of matched unary tests is dense over both presentations. -/
theorem unison : ∃ u : Unison σ i j, u.Exact := by
  refine ⟨{
    W := Braid.site (x σ i) (y σ j)
    L := Braid.L ..
    R := Braid.R ..
    left := Braid.dense_L (visite σ i j) (visiter σ i j)
    right := Braid.dense_R (visite σ i j) (visiter σ i j)
    twin X := (pair σ).isoEquiv (Braid.twin X)
    base X := (tuned ..).2 (Braid.base_twin X)
    natural f := Braid.natural f
  }, ⟨(fun P => (eqv σ i j P).bijective), ?_⟩⟩
  intro X Y f g e
  exact ⟨⟨f,g,e⟩,⟨rfl,rfl⟩,fun _ k => Braid.ext k.1 k.2⟩

end Duet
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
