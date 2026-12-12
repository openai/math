module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ZPi

/-!
# Properties of the structure morphism and products
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y]
variable (P : MorphismProperty Scheme.{0})

lemma MorphWith.comp_π [P.IsStableUnderComposition] {f : X → Y}
    (hf : MorphWith P f) (h : P (model Y).π) : P (model X).π := by
  rw [← hf.morph.arrow.over]
  exact P.comp_mem _ _ hf.prop h

lemma IsoMorph.prop_π [P.RespectsIso] {f : X → Y}
    (hf : IsoMorph f) : P (model X).π ↔ P (model Y).π := by
  have := hf.isIso
  rw [← hf.morph.arrow.over, P.cancel_left_of_respectsIso]

lemma isIso_π [Unique X] : IsIso (model X).π := by
  let g := (model X).sectionEquiv (points X default)
  have e : (model X).toBase ≫ g = 𝟙 _ := onPts_injective (Subsingleton.elim ..)
  exact ⟨g.hom,congrArg SFT.Hom.hom e,g.over⟩

lemma isoMorph_piOption {ι : Type} [Finite ι] (A : Option ι → Type) [∀ i, Var (A i)] :
    IsoMorph (Equiv.piOptionEquivProd (β := A)) := by
  apply IsoMorph.of_equiv
  · exact (morph_apply none).prodMk (Morph.pi (fun i => morph_apply (some i)))
  · refine Morph.pi ?_
    rintro (_ | i)
    · exact morph_fst
    · exact morph_snd.apply i

lemma isoMorph_piCongrLeft {ι κ : Type} [Finite ι] [Finite κ] (A : κ → Type)
    [∀ i, Var (A i)] (e : ι ≃ κ) : IsoMorph (Equiv.piCongrLeft A e) := by
  apply IsoMorph.of_equiv
  · refine Morph.pi (fun i => ?_)
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (morph_apply j).congr (fun _ => (Equiv.piCongrLeft_apply_apply ..).symm)
  · exact Morph.pi (fun i => morph_apply (e i))

variable [P.IsStableUnderBaseChange]

lemma morphWith_fst (h : P (model Y).π) : MorphWith P (Prod.fst : X × Y → X) :=
  .mk _ fst_points_prod (MorphismProperty.of_isPullback (SFT.prod_pb ..).flip h)

lemma morphWith_snd (h : P (model X).π) : MorphWith P (Prod.snd : X × Y → Y) :=
  .mk _ snd_points_prod (MorphismProperty.of_isPullback (SFT.prod_pb ..) h)

lemma prop_prod [P.IsStableUnderComposition] (h : P (model X).π) (k : P (model Y).π) :
    P (model (X × Y)).π := (morphWith_fst P k).comp_π P h

lemma prop_pi [P.IsMultiplicative] {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)]
    (h : ∀ i, P (model (A i)).π) : P (model (∀ i, A i)).π := by
  let Q (ι : Type) := ∀ [Finite ι] {A : ι → Type} [∀ i, Var (A i)],
    (∀ i, P (model (A i)).π) → P (model (∀ i, A i)).π
  refine Finite.induction_empty_option (P := Q) ?_ ?_ ?_ ι h
  · intro α β e ih _ A _ h
    have : Finite α := Finite.of_equiv _ e.symm
    exact ((isoMorph_piCongrLeft A e).prop_π P).mp (ih (fun i => h (e i)))
  · intro _ A _ h
    have := isIso_π (X := ∀ i, A i)
    exact P.of_isIso _
  · intro α _ ih _ A _ h
    exact ((isoMorph_piOption A).prop_π P).mpr
      (prop_prod P (h none) (ih (fun i => h (some i))))

end OAI.AlgebraicGeometry.ZilberPink.AG
