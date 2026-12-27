module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Oar
public import OAI.NumberTheory.BirchSwinnertonDyer.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.IsLimit.LimitEpi
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-! # Separation on the pane -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight



namespace BSD.P4.Rec
open SharedCat Rect

variable {C : Type*} [Category.{1} C] [Abelian C]

def ClearGlass (A : PIP C) : Prop :=
  ∀ (P : Panel C) a (f : A ⟶ P.V a), (∀ b, f ≫ (P.trim a).tail b = f) → f = 0

namespace ClearGlass

lemma const (X : IP C) : ClearGlass (Pro.const.obj X) :=
  fun P _ => P.trim_separated

lemma zero {X : PIP C} (h : IsZero X) : ClearGlass X := fun _ _ _ _ => h.eq_of_src ..

lemma parts {I : Type} {A : PIP C} {X} (p : Parts (C:=PIP C) (I:=I) X A)
    (h : ∀ i, ClearGlass (X i)) : ClearGlass A := by
  intro P a f e
  refine p.ι_ext fun i => ?_
  rw [comp_zero]
  exact h i P a _ fun b => by rw [assoc,e]

open Opposite



lemma factor {D : Type*} [Category.{1} D]
    {I : Type} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ Pro D} {c : Cone F} (h : IsLimit c)
    {A} (f : c.pt ⟶ Pro.const.obj A) :
    ∃ i g, c.π.app i ≫ g = f := by
  let G := coyoneda.obj (op (Ind.yoneda.obj (op A)))
  have := preservesFilteredColimitsOfSize_shrink.{0,1,0,1} G
  obtain ⟨i,g,e⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves G (isColimitOfPreserves (unopUnop _) h.op))
    f.unop
  exact ⟨i.unop, Quiver.Hom.op g, congrArg Quiver.Hom.op e⟩

lemma limit {I : Type} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ PIP C} {c : Cone F} (h : IsLimit c)
    (ep : ∀ i, Epi (c.π.app i)) (ok : ∀ i, ClearGlass (F.obj i)) :
    ClearGlass c.pt := by
  intro P a f e
  obtain ⟨i,g,rfl⟩ := factor h f
  have z : g = 0 := ok i P a g fun b =>
    (cancel_epi (c.π.app i)).mp ((assoc ..).symm.trans (e b))
  rw [z, comp_zero]

open ProductsFromFiniteCofiltered

lemma finiteProduct {I : Type} [Finite I] {X : I → PIP C} (h : ∀ i, ClearGlass (X i)) :
    ClearGlass (∏ᶜ X) := by
  classical
  exact parts (.product .finite) h

lemma product {I : Type} {X : I → PIP C} (h : ∀ i, ClearGlass (X i)) :
    ClearGlass (∏ᶜ X) := by
  classical
  refine limit (c:=finiteSubproductsCone X) (isLimitFiniteSubproductsCone X) ?_ (fun s => finiteProduct fun (i : s.unop) => h i.val.as)
  intro s
  let Y (i : s.unop) := X i.val.as
  let l : ∏ᶜ Y ⟶ ∏ᶜ X :=
    Pi.lift fun i => if w : Discrete.mk i ∈ s.unop then Pi.π Y ⟨_,w⟩ else 0
  change Epi (Pi.lift (f:=Y) fun i => Pi.π X _)
  refine epi_of_epi_fac (f:=l) (h:=𝟙 _) ?_
  refine Pi.hom_ext (f:=Y) _ _ ?_
  rintro ⟨⟨i⟩,w⟩
  unfold l
  rw [assoc,Pi.lift_comp_π, Pi.lift_comp_π, dite_eq_left w,id_comp]

variable {p : Cfg} {X : Rect.Raw p C} (x : Valid X) {i : Finset ℝ}

include x
lemma act_epi {A B : Plate} (l : A ≤ B) (e : A.face = B.face) :
    Epi (PIP.const.map (X.sight.act l)) := by
  have : Epi (X.sight.act l) := epi_of_epi_fac (x.sight.inset_act l e)
  infer_instance

lemma pane_epi (n : i.Nonempty) b : Epi (x.pane n b) :=
  (x.paneLimit n).epi_π_of_epi_map (op b) fun {_} _ => act_epi x _ rfl

lemma exposed_epi (n : i.Nonempty) {I : Slab} (h : p.floor ≤ I.lo) :
    Epi (x.cell (i:=i) (I.plate i n) (fun _ _ => h) le_rfl) := by
  have l : (p.paneSlab I.hi).plate i n ≤ I.plate i n :=
    ⟨le_rfl, fun _ _ => ⟨h,le_rfl⟩⟩
  rw [← x.cell_act (i:=i) l (fun _ _ => le_rfl) _ le_rfl]
  have := pane_epi x n I.hi
  have := act_epi x l rfl
  infer_instance

lemma pane (i) : ClearGlass (x.A.obj i) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact zero x.A_empty
  exact limit (c:=x.paneCone n) (x.paneLimit n) (fun _ => pane_epi x n _)
    (fun _ => const _)

end ClearGlass

namespace Venue
variable (E : Venue C)

abbrev Loch := E.B.reel.obj E.raw.A
lemma clearGlass (i) : ClearGlass (E.Loch.X i) :=
  ClearGlass.product fun _ => ClearGlass.pane E.raw _


abbrev RA : E.R ⟶ E.Loch := E.B.reel.map E.raw.RA

attribute [local instance] Abelian.hasFiniteBiproducts
lemma ab4 : AB4StarOfSize.{0} (PIP C) := AB4Star.of_AB5Star _

attribute [local instance] ab4

lemma ses : IsSES E.germIn E.RA := E.raw.KR_RA_ses.map _

lemma viaSES {X Y Z A : PIP C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (e : IsSES i p) (t : ℝ → (A ⟶ A))
    (h : ∀ x : Z ⟶ A, (∀ b, x ≫ t b = x) → x = 0)
    (x : Y ⟶ A) (l : i ≫ x = 0) (m : ∀ b, x ≫ t b = x) : x = 0 := by
  have := e.epi
  have w := e.g_desc x l
  rw [← w, h (e.desc x l) _,comp_zero]
  intro b
  rw [← cancel_epi p, ← assoc,w,m]


lemma two {A : PIP C} (h : ClearGlass A) (P Q : Panel C)
    (s : BinSum (P.V 0) (Q.V 0))
    (f : A ⟶ s.pt)
    (e : ∀ b, f ≫ s.map s ((P.trim 0).tail b) ((Q.trim 0).tail b) = f) :
    f = 0 := by
  refine s.hom_ext ?_ ?_
  · rw [zero_comp]
    exact h P _ _ fun b => by rw [assoc, ← s.map_fst _ _ ((Q.trim 0).tail b), ← assoc,e]
  · rw [zero_comp]
    exact h Q _ _ fun b => by rw [assoc, ← s.map_snd _ ((P.trim 0).tail b), ← assoc,e]

lemma sep (i) (x : E.R.X i ⟶ E.D.A (i+1)) (h : E.germIn.f i ≫ x = 0)
    (g : ∀ b, x ≫ (E.D.s _).tail b = x) : x = 0 :=
  viaSES (E.ses.map (HomologicalComplex.eval _ _ i)) (E.D.s _).tail
    (two (E.clearGlass i) (E.boil (i+1-1)).panel (E.boil (i+1)).panel (E.scope.sums _))
    x h g

end Venue
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
