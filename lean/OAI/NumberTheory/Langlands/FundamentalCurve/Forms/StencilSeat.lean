module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskWindow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilPrice

/-!
# Spectator placements

Two placements of an invariant orbit agree up to gauge if they agree
after possibly different initial row injections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Via

variable {k : Type} [Field k] {ι : Type}
variable {R S T : CommAlgCat.{0} k} {d : Deco R} {d' : Deco S} {e : Deco T}

section
variable [Points k] {f f' : R ⟶ S} {g : S ⟶ T}

lemma cols_two (h : d.Hom d' f) (j : d'.Hom e g) (z : Col ι d.O) :
    cols j.omap (cols h.omap z) = cols (h.comp j).omap z :=
  PiLp.ext fun _ => (h.omap_comp j _).symm

lemma cols_same (h : d.Hom d' f) (h' : d.Hom d' f') (eq : f = f') (z : Col ι d.O) :
    cols h.omap z = cols h'.omap z := by subst eq; rfl

end

namespace Desk

variable (X : Desk k) [X.Geared]

def Matched (f g : X.R ⟶ R) : Prop :=
  ∃ p q, X.row p ≫ f = X.row q ≫ g

variable {X} {f g : X.R ⟶ R}

lemma Matched.push (h : X.Matched f g) : X.d.push f = X.d.push g := by
  obtain ⟨p,q,e⟩ := h
  have : (X.d.push (X.row p)).push f = (X.d.push (X.row q)).push g := by
    rw [Deco.push_push,Deco.push_push,e]
  rwa [X.gear.marked.backward,X.gear.marked.backward] at this

variable (X) [Points k] [Fintype ι] [DecidableEq ι]

def invariant (z : Col ι X.d.O) : Prop :=
  ∀ p, Tints (cols (X.row_ok p).omap z) z

variable {X} {z : Col ι X.d.O}

lemma invariant.tints (hz : X.invariant z)
    (hf : X.d.Hom d f) (hg : X.d.Hom d g)
    (h : X.Matched f g) :
    Tints (cols hf.omap z) (cols hg.omap z) := by
  obtain ⟨p,q,eq⟩ := h
  refine ((hz p).map hf).symm.trans (Tints.trans ?_ ((hz q).map hg))
  rw [cols_two,cols_two,cols_same _ ((X.row_ok _).comp hg) eq]
  apply Tints.refl

lemma invariant.fixed (hz : X.invariant z)
    {f : X.R ⟶ X.R} (hf : X.d.Hom X.d f) (h : X.Matched f (𝟙 X.R)) :
    Tints (cols hf.omap z) z := by
  have H := hz.tints hf X.d.hom_id h
  rwa [show cols X.d.hom_id.omap z = z from PiLp.ext fun _ => Deco.omap_id ..] at H

omit [X.Geared] [Points k] in
lemma matched_fold (X : Desk k) (p : X.B.Fold) : X.Matched (X.fold p) (𝟙 X.R) := by
  obtain ⟨i,j,h⟩ := p.compare
  exact ⟨i,j,by rw [Category.comp_id]; exact CommAlgCat.hom_ext (AlgHom.ext h)⟩

variable (X)

abbrev put_ok (A) : X.d.Hom (X.decoration A) (X.put A) := X.d.hom_push _

abbrev placed (A) (z : Col ι X.d.O) := cols (X.put_ok A).omap z

variable {X} {A B : X.B.State} {f : X.state A ⟶ X.state B}

omit [Points k] in
lemma place_ok (h : X.Matched (X.put A ≫ f) (X.put B)) :
    (X.decoration A).Hom (X.decoration B) f :=
  Deco.hom_of_push (by rw [decoration,Deco.push_push,h.push])

lemma invariant.placed (hz : X.invariant z)
    (h : X.Matched (X.put A ≫ f) (X.put B)) :
    Tints (cols (place_ok h).omap (X.placed A z)) (X.placed B z) := by
  rw [Desk.placed,cols_two]
  exact hz.tints _ _ h

variable (X)

instance see_regular (A) : (X.see A).meter.Regular := Valid.regular (X := X)

instance see_carries (A) : (X.see A).meter.Carries (X.see A).meter.height :=
  Valid.carries (X := X)


omit [X.Geared] [Points k] in
lemma through_id : X.meter.Through X.meter 1 id where
  nonneg := zero_le_one
  one := rfl
  mul _ _ := rfl
  rat := id
  bound := ⟨0, by simp⟩

variable [Points.HeightAPI k]

lemma put_roll (A) : Stencil.Roll X.probe (X.see A) (X.put A) :=
  Stencil.roll_of_through X.rat (X.gear.rational_see _) X.through_id (fun _ => rfl)

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
