module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Gr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Tail.Sys
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : Sys C}

lemma Strict.ses (s : Strict X) : IsSES (tr1 X) (grπ X) :=
  have : Mono (tr1 X) := s
  IsSES.cokernel _

lemma gr_ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    (s : Strict Y) (t : Strict Z) : IsSES (gr.map f) (gr.map g) :=
  have := h.mono
  IsSES.nine_right (s.of_mono f).ses s.ses t.ses (h.map (shift 1)) h
    (tr_naturality _ f).symm (grπ_naturality f).symm
    (tr_naturality _ g).symm (grπ_naturality g).symm

instance : (gr (C := C)).PreservesEpimorphisms where
  preserves f _ := epi_of_epi_fac (grπ_naturality f).symm

section

open Opposite

set_option backward.isDefEq.respectTransparency false

variable (d : ℝ)

private def swap (X : Tower C) :
    (towerShift 1).obj ((towerShift d).obj X) ≅
      (towerShift d).obj ((towerShift 1).obj X) :=
  NatIso.ofComponents (fun i => X.mapIso (eqToIso (show
    op (i.unop + 1 + d) = op (i.unop + d + 1) by rw [add_right_comm]))) (by
      intro i j f
      have thin {a b c n : ℝᵒᵖ} (f : a ⟶ b) (g : b ⟶ n) (h : a ⟶ c) (k : c ⟶ n) :
          X.map f ≫ X.map g = X.map h ≫ X.map k := by
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _)
      exact thin _ _ _ _)

omit [Abelian C] in
private lemma comm (X : Sys C) :
    tr1 ((shift d).obj X) =
      q.map (swap d X.tw).hom ≫ (shift d).map (tr1 X) := by
  unfold tr1 tr
  rw [shift_q_map, ← q.map_comp]
  congr 1
  ext i
  exact X.tw.map_comp _ _

private def objIso (X : Sys C) :
    gr.obj ((shift d).obj X) ≅ (shift d).obj (gr.obj X) :=
  cokernel.mapIso (tr1 ((shift d).obj X)) ((shift d).map (tr1 X))
    (q.mapIso (swap d X.tw)) (Iso.refl _) ((Category.comp_id _).trans (comm d X)) ≪≫
  (PreservesCokernel.iso _ _).symm

@[reassoc]
private lemma objIso_π (X : Sys C) :
    grπ ((shift d).obj X) ≫ (objIso d X).hom = (shift d).map (grπ X) := by
  simp [objIso, grπ]

/-- Shifts commute with unit annuli. -/
def grShift : shift d ⋙ gr ≅ gr ⋙ shift (C := C) d :=
  NatIso.ofComponents (objIso d) fun {X Y} f => by
    rw [← cancel_epi (grπ ((shift d).obj X)), Functor.comp_map, Functor.comp_map,
      objIso_π_assoc, ← Category.assoc, ← grπ_naturality, Category.assoc, objIso_π,
      ← Functor.map_comp, ← Functor.map_comp, grπ_naturality]

end

section

open _root_.HomologicalComplex HomologicalComplex

variable [HasCofilteredLimitsOfSize.{v,v} C] [AB5StarOfSize.{v,v} C]
  {K L : CochainComplex (Sys C) ℤ}

set_option backward.isDefEq.respectTransparency false

/-- Vanishing on the unit annulus implies vanishing for the filtration. -/
lemma exact_of_gr (hk : ∀ i, Good (K.X i)) (i : ℤ)
    (h : ((gr.mapHomologicalComplex _).obj K).ExactAt i) : K.ExactAt i := by
  have hc : Complete (K.homology i) := Complete.prop_of_epi (K.homologyπ i)
    (Complete.prop_of_mono (K.iCycles i) (hk i).complete)
  rw [exactAt_iff_isZero_homology]
  refine hc.isZero ?_
  let τ := trNat (C := C) zero_le_one
  let π : 𝟭 (Sys C) ⟶ gr :=
    ⟨grπ, fun _ _ f => grπ_naturality f⟩
  have s : IsSES ((τ.mapHomologicalComplex _).app K) ((π.mapHomologicalComplex _).app K) :=
    IsSES.of_f fun j => (hk j).strict.ses
  have := s.les.epi_f i h.isZero_homology
  have w := K.mapHomologyIso_inv_naturality_natTrans τ i
  change Epi (τ.app _)
  rw [Iso.comp_inv_eq] at w
  rw [w]
  infer_instance

/-- Two-degree lifting for homology maps, via mapping cones. -/
lemma epi_mono_of_gr (f : K ⟶ L)
    (hk : ∀ i, Good (K.X i)) (hl : ∀ i, Good (L.X i)) (i : ℤ)
    (h : Epi (homologyMap ((gr.mapHomologicalComplex _).map f) i))
    (h' : Mono (homologyMap ((gr.mapHomologicalComplex _).map f) (i+1))) :
    Epi (homologyMap f i) ∧ Mono (homologyMap f (i+1)) := by
  rw [← (CochainComplex.mappingCone.les f).isZero₃_iff, ← exactAt_iff_isZero_homology]
  apply exact_of_gr
  · intro j
    let t := biprod.lift (CochainComplex.mappingCone.fstX f j)
      (CochainComplex.mappingCone.sndX f j)
    have : Mono t := ⟨fun a b h => CochainComplex.mappingCone.ext_toX f j
      (by simpa [t] using h =≫ biprod.fst) (by simpa [t] using h =≫ biprod.snd)⟩
    exact Good.of_mono t (Good.biprod (hk _) (hl _))
  · apply ExactAt.of_iso _ (CochainComplex.mappingCone.mapHomologicalComplexIso f gr).symm
    rw [exactAt_iff_isZero_homology,
      (CochainComplex.mappingCone.les ((gr.mapHomologicalComplex _).map f)).isZero₃_iff]
    exact ⟨h, h'⟩

end

section

attribute [local instance] Abelian.hasFiniteBiproducts

variable [HasCofilteredLimitsOfSize.{v,v} C] [AB5StarOfSize.{v,v} C]
  {J : Type} [Preorder J] [Finite J]

set_option backward.isDefEq.respectTransparency false

omit [AB5StarOfSize.{v,v} C] in
lemma good_cell (c : Cell J) (F : J ⥤ Sys C) (h : ∀ j, Good (F.obj j)) (i : ℤ) :
    Good ((c.cochain F).X i) := by
  exact Good.of_limit _ (limit.isLimit _) (fun _ => h _)

lemma cell_exact_of_gr (c : Cell J) (F : J ⥤ Sys C)
    (h : ∀ j, Good (F.obj j)) (i : ℤ)
    (k : (c.cochain (F ⋙ gr)).ExactAt i) : (c.cochain F).ExactAt i :=
  exact_of_gr (good_cell c F h) i (k.of_iso (c.cochainIso gr F).symm)

end
end BSD.P4.Tail.Sys

namespace BSD.P4.Tail
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Stars

universe v u v' u'

variable {ι G : Type} [LinearOrder ι] [Group G] {p : Aster ι G → Prop}
    {ℓ : ℝ} {bw : ι → ℝ}
    {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Post

omit [LinearOrder ι] [Abelian C] in
lemma iso_subdivision {X X' : Subtype p ⥤ C} (e : X ≅ X') (h : Subdivision X) :
    Subdivision X' where
  empty A ha := (h.empty A ha).of_iso (e.app A).symm
  pullback c w := (h.pullback c w).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

variable {D : Type u'} [Category.{v'} D] [Abelian D]
  {X : Subtype p ⥤ C} {Y : Subtype p ⥤ D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma cell_exact {J : Type} [Preorder J] [Finite J] (c : Cell J)
    {X : J ⥤ C} {Y : J ⥤ D} (e : X ⋙ F ≅ Y) (i : ℤ)
    (h : (c.cochain X).ExactAt i) : (c.cochain Y).ExactAt i := by
  have := F.additive_of_preserves_binary_products
  apply HomologicalComplex.ExactAt.of_iso _
    (c.cochainIso F X ≪≫ (c.cochainFunctor).mapIso e)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (F.map_isZero h.isZero_homology).of_iso (_root_.OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.mapHomologyIso _ _ _)

lemma insert (e : X ⋙ F ≅ Y) (h : AcyclicInsert X ℓ bw) : AcyclicInsert Y ℓ bw :=
  fun _ t ht n hn => cell_exact F _ (Functor.isoWhiskerLeft t.stars e) n (h t ht n hn)

lemma shrink (e : X ⋙ F ≅ Y) (h : AcyclicShrink X) : AcyclicShrink Y :=
  fun _ t n hn => cell_exact F _ (Functor.isoWhiskerLeft t.stars e) n (h t n hn)

omit [LinearOrder ι] [PreservesFiniteColimits F] in
lemma subdivision (e : X ⋙ F ≅ Y) (h : Subdivision X) : Subdivision Y :=
  iso_subdivision e ⟨fun A ha => F.map_isZero (h.empty A ha),
    fun c hc => (h.pullback c hc).map F⟩

omit [LinearOrder ι] [Abelian C] [PreservesFiniteLimits F] in
lemma epic (e : X ⋙ F ≅ Y) (h : EpicShrink X) : EpicShrink Y := by
  intro A B f k l
  have := h f k l
  have : Epi ((X ⋙ F).map f) := inferInstanceAs (Epi (F.map (X.map f)))
  exact epi_of_epi_fac (e.hom.naturality f).symm

lemma tests (e : X ⋙ F ≅ Y) (h : Tests12 X ℓ bw) : Tests12 Y ℓ bw :=
  ⟨subdivision F e h.toSubdivision, shrink F e h.shrink, insert F e h.insert⟩

end Post

namespace Filtered

variable [HasCofilteredLimitsOfSize.{v,v} C]
  {X : Subtype p ⥤ Pro C} {D : Filtered X}

lemma Basic.shrink_run (h : D.Basic) : AcyclicShrink X :=
  .of_fixed fun i => Post.shrink _ (D.iso i) (h.shrink i)

omit [LinearOrder ι] in
lemma Cuts.epic_run (h : D.Cuts) : EpicShrink X :=
  .of_fixed fun i => Post.epic _ (D.iso i) (h.epic i)

omit [LinearOrder ι] [Abelian C] [HasCofilteredLimitsOfSize.{v,v} C] in
/-- Horizontal parent → left is epic. -/
lemma cut_epi (S : Subtype p ⥤ C) (h : EpicShrink S)
    (c : BinaryCut ι G) (w : c.Within p) : Epi (cutSquare c w S).f₁₂ :=
  h (cut c w).f₁₂ rfl rfl

omit [LinearOrder ι] in
lemma Cuts.subdivision_run (h : D.Cuts) : Subdivision X := by
  refine .of_fixed fun i => Post.iso_subdivision (D.iso i) ⟨fun A k =>
    Sys.run.map_isZero (h.empty i A k), fun c w => ?_⟩
  have g := (h.guard i c w 1 zero_lt_one).map Sys.run
  have t (A : Sys C) : IsIso (Sys.run.map (Sys.tr1 A)) := by
    unfold Sys.tr1
    rw [Sys.run_tr]
    infer_instance
  apply (g.id_of_isIso_target (Guard.square_isIso _ (t _) (t _) (t _) (t _))).pullback
  have := cut_epi _ (h.epic i) c w
  exact inferInstanceAs (Epi (Sys.run.map (cutSquare c w (D.root i)).f₁₂))

lemma Insert.insert_run [AB5StarOfSize.{v,v} C] (h : D.Insert ℓ bw) :
    AcyclicInsert X ℓ bw := by
  refine .of_fixed fun i => Post.insert _ (D.iso i) ?_
  intro _ t ht n hn
  exact Sys.cell_exact_of_gr _ (t.diagram (D.root i)) (fun _ => D.good i _) n (h i t ht n hn)

end Filtered
end BSD.P4.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
