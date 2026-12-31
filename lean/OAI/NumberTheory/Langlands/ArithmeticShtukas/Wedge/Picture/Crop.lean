module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Cropping tickets

Uniform backward movement through solved crops.
Use Span resolution at the joint representation, Fraction expressing
span arrows on crops simultaneously in all pictures. From the Form
Gaussian reduction the big ticket is again a ticket on the little stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture

open _root_.CategoryTheory DG CategoryTheory.Langlands.Form

set_option backward.isDefEq.lazyProjDelta false

variable {G H K : Graph} {I : Type*} {C : Type*} [Category* C] [Preadditive C]

section Abstract

variable {Z : G.Rep C} {D : I → TriCat}
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).Additive]

lemma fraction_span {x y} {f : Z.obj x ⟶ Z.obj y} (h : Z.Span f) :
    Fraction (fun i => model (Z.post (F i))) (.var x) (.var y) (fun i => (F i).map f) := by
  induction h with
  | @edge i j e => exact Fraction.edge (fun i => model (Z.post (F i))) (x := i) (y := j) e
  | id i => exact (Fraction.id ..).congr fun _ => (CategoryTheory.Functor.map_id ..).symm
  | zero => exact (Fraction.zero ..).congr fun _ => (Functor.map_zero ..).symm
  | add _ _ ih jh => exact (ih.add jh).congr fun _ => (Functor.map_add ..).symm
  | neg _ ih => exact ih.neg.congr fun _ => (Functor.map_neg ..).symm
  | comp _ _ ih jh => exact (ih.comp jh).congr fun _ => (Functor.map_comp ..).symm
  | inv p _ ih =>
    exact (@Fraction.inv _ _ _ _ _ _ _ _ _ _ _ _
      (fun i => inferInstanceAs (IsIso ((F i).map p.hom))) ih).congr
        fun i => by
          change inv ((F i).mapIso p).hom = ((F i).mapIso p).inv
          exact IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id _)


lemma crop_ticket {u : H.Map G} (hz : Z.Resolves u)
    (a : Ticket G) :
    ∃ b : Ticket H, ∀ i, Nonempty
      (a.eval (Z.post (F i)) ≅ b.eval ((Z.pre u).post (F i))) := by
  let M i := model (Z.post (F i))
  let N i := model ((Z.pre u).post (F i))
  let v i := a.eval (Z.post (F i))
  have c : Cloud M v := ⟨_,_,a.proof,fun i => a.cone ..⟩
  suffices d : Cloud N v by
    obtain ⟨x,y,e,t⟩ := d
    let b : Ticket H := ⟨x,y,e⟩
    exact ⟨b,fun i => (t i).iso (b.cone _)⟩
  choose r p hp using hz.cover
  refine c.map N (fun _ => 𝟭 _) (fun i => TriCat.exact_id (D i)) (fun x => .var (r x))
    (fun i x => ((F i).mapIso (p x)).symm) ?_
  intro x y e
  have w := hz.full ((hp x).comp ((Graph.Rep.Span.edge e).comp (.inv _ (hp y))))
  refine (fraction_span F w).congr fun i => ?_
  rw [Functor.map_comp, Functor.map_comp]
  rfl


end Abstract

/-- Restrict a picture to a crop. -/
abbrev trim (X : Picture G) (u : H.Map G) : Picture H :=
  ⟨X.C, X.gen.pre u⟩

/-- The crop supplies all tickets uniformly. -/
def Crops (X : I → Picture G) (u : H.Map G) : Prop :=
  ∀ a, ∃ b, ∀ i, Nonempty ((X i).see a ≅ ((X i).trim u).see b)

/-- Uniform resolution criterion. The whole seed representation resolved by
the crop in one additive category C; all pictures arise by additive functors.
E.g. joint resolution in a product. -/
lemma crops_resolves {X : I → Picture G} {u : H.Map G} {Z : G.Rep C}
    (hz : Z.Resolves u)
    (F : ∀ i, C ⥤ (X i).C.Obj) [∀ i, (F i).Additive]
    (p : ∀ i, Z.post (F i) ≅ (X i).gen) :
    Crops X u := by
  intro a
  obtain ⟨b,k⟩ := crop_ticket (D := fun i => (X i).C.triCat) F hz a
  refine ⟨b,fun i => ?_⟩
  obtain ⟨l⟩ := a.eval_iso (C := (X i).C.triCat) (p i)
  obtain ⟨r⟩ := b.eval_iso (C := (X i).C.triCat) (Graph.Rep.isoPre (p i) u)
  exact ⟨l.symm ≪≫ (k i).some ≪≫ r⟩


variable {X : I → Picture G} {u : H.Map G}

lemma Crops.pass (h : Crops X u) {Y : I → Picture K}
    {f : ∀ i, (X i).C ⟶ (Y i).C}
    (k : Pass (fun i => (X i).trim u) Y f) :
    Pass X Y f := by
  intro a
  obtain ⟨b,q⟩ := h a
  obtain ⟨c,p⟩ := k b
  exact ⟨c,fun i => ⟨(f i).h.mapIso (q i).some ≪≫ (p i).some⟩⟩

lemma Crops.pass_inverse (h : Crops X u) {Y : I → Picture H}
    {f : ∀ i, (Y i).C ⟶ (X i).C} [∀ i, IsIso (f i)]
    (e : ∀ i, Nonempty ((Y i).gen.post (f i).h ≅ (X i).gen.pre u)) :
    Pass X Y (fun i => inv (f i)) := by
  refine h.pass fun b => ⟨b,fun i => ?_⟩
  apply Sends.inverse
  obtain ⟨l⟩ := b.eval_post (C := (Y i).C.triCat) (D := (X i).C.triCat)
    (Y i).gen _ (f i).exact
  exact ⟨l ≪≫ (b.eval_iso (e i).some).some⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture
