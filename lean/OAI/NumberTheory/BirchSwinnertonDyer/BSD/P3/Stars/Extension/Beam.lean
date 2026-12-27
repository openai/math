module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Gluing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Subdivision.SubdivLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.ExactProof

/-!
# Extending short exact sequences by subdivision

In particular a row with a finite sum in the middle still glues to
an exact sequence when prescribed the individual extensions of the
terms, as long as shrinking is epic on the left extension.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
    {b : Base ι G} (hp : Domain b p)
    {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : Subtype p ⥤ C}

lemma isZero_wide (E : Extension X hp.valid) (h : IsZero X) : IsZero E.wide := by
  rw [IsZero.iff_id_eq_zero]
  exact (E.descend_bijective E (E.subdiv.morphismUP hp (.long b) hp.valid)).injective
    (h.eq_of_src _ _)

omit [Abelian C] in
lemma map_short (E : Extension X hp.valid) (F : Extension Y hp.valid) (f : X ⟶ Y)
    (a : Subtype p) :
    (E.iso.app a).inv ≫ (E.map hp F f).app (widen hp.valid a) =
      f.app a ≫ (F.iso.app a).inv := by
  erw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact NatTrans.congr_app (E.map_iso_hom hp F f) a

private lemma wide_exact {X Y Z : Subtype b.Valid ⥤ C}
    (x : Subdivision X) (y : Subdivision Y) (z : Subdivision Z)
    (e : EpicShrink X)
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ a, IsSES (f.app (widen hp.valid a)) (g.app (widen hp.valid a))) :
    IsSES f g := by
  obtain ⟨_,st⟩ := hp
  exact .of_app fun A => Proof.wide_on_face st.span x y z e (fun a _ => h a) A rfl

lemma map_ses (E : Extension X hp.valid) (F : Extension Y hp.valid)
    (H : Extension Z hp.valid) (e : EpicShrink E.wide)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (E.map hp F f) (F.map hp H g) :=
  wide_exact hp E.subdiv F.subdiv H.subdiv e fun a =>
    (h.app a).of_iso (E.iso.app a).symm (F.iso.app a).symm (H.iso.app a).symm
      (E.map_short hp F f a) (F.map_short hp H g a)

private lemma row_iso {A A' D D' : C} {I : Type} {B B' : I → C}
    {f : ∀ i, A ⟶ B i} {g : ∀ i, B i ⟶ D} {f' : ∀ i, A' ⟶ B' i} {g' : ∀ i, B' i ⟶ D'}
    (h : RowSES f g) [Finite I]
    (u : A ≅ A') (v : ∀ i, B i ≅ B' i) (w : D ≅ D')
    (e : ∀ i, u.hom ≫ f' i = f i ≫ (v i).hom)
    (k : ∀ i, (v i).hom ≫ g' i = g i ≫ w.hom) :
    RowSES f' g' := by
  intro _ q
  let p := Parts.pi B
  refine (h p).of_iso u (p.diagIso q v) w (q.π_ext fun i => ?_) (p.ι_ext fun i => ?_)
  · rw [Category.assoc, Parts.lift_π, Category.assoc, Parts.diagIso_hom, Parts.diag_π,
      Parts.lift_π_assoc, e]
  · rw [Parts.diagIso_hom, Parts.ι_diag_assoc, Parts.ι_desc, Parts.ι_desc_assoc, k]

lemma map_row (E : Extension X hp.valid) {I : Type} [Finite I]
    {W : I → Subtype p ⥤ C} (F : ∀ i, Extension (W i) hp.valid)
    (H : Extension Z hp.valid) (e : EpicShrink E.wide)
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Z} (h : RowSES f g) :
    RowSES (fun i => E.map hp (F i) (f i)) (fun i => (F i).map hp H (g i)) := by
  let P := Parts.pi fun i => (F i).wide
  refine RowSES.of P (wide_exact hp E.subdiv (.pi fun i => (F i).subdiv) H.subdiv e
    (fun a => ?_))
  let ev := (evaluation _ C).obj (widen hp.valid a)
  change IsSES (ev.map (P.lift _)) (ev.map (P.desc _))
  rw [Parts.functor_lift, Parts.functor_desc]
  exact row_iso (h.map ((evaluation _ C).obj a))
    (E.iso.app a).symm (fun i => ((F i).iso.app a).symm) (H.iso.app a).symm
    (fun i => E.map_short hp (F i) (f i) a)
    (fun i => (F i).map_short hp H (g i) a) (P.map ev)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
