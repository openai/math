module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Factorization


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion
open Log

namespace Theme.Recital

set_option maxHeartbeats 30000

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

section

variable {R : Type*} [Ring R] {S : Subring R} {A B C' : RawOver S}

lemma pre_relabel (r : A.Relabel B) (f : B ⟶ C') (i j) :
    (r.hom ≫ f).mat () i j = f.mat () i (r.e () j) := by
  rw [Proj.Hom.mat_comp,r.mat_hom,r.mat_eq₁,← MF.mul_assoc,f.right_eq,
    Proj.Relabel.perm,MF.mul_insert_apply]
  rfl

lemma post_relabel (r : B.Relabel C') (f : A ⟶ B) (i j) :
    (f ≫ r.hom).mat () i j = f.mat () ((r.e ()).symm i) j := by
  rw [Proj.Hom.mat_comp,r.mat_hom,r.mat_eq₂,MF.mul_assoc,f.left_eq,
    r.perm_eq_select,MF.select_mul_apply]
  rfl

end

abbrev band (T C) := orderedSpan (ring T C .al) (ring T C .ba)

section

variable {I I' : room T C .l} {B B' : room T C .b} {A : room T C .a}

include h in
lemma spectator (b p q l : C.R.A)
    (hb : b ∈ ring T C .b) (hp : p ∈ ring T C .al)
    (hq : q ∈ ring T C .ba) (hl : l ∈ ring T C .l) :
    (b*p) * (q*l) ∈ band T C := by
  have hb' := (h.cross .ba).left hb
  have hl' := (h.cross .al).right hl
  rw [((h.cross .bal').commute _ hb _ hp).eq,
    ((h.cross .bal).commute _ hq _ hl).eq,
    ((h.cross .bal').commute _ hb _ hl').mul_mul_mul_comm]
  exact mul_mem_orderedSpan ((ring _ _ _).mul_mem hp hl') ((ring _ _ _).mul_mem hb' hq)

lemma contract (η : U T C ⟶ (h.K .ba).obj B A)
    (ε : (h.K .al).obj A I ⟶ V T C)
    (f : I' ⟶ I) (g : B ⟶ B') (i j) :
    ((h.lunit.app I').inv ≫
      (h.K .bal).map η f ≫
      (h.σ.app B A I).hom ≫
      (h.K .bal').map g ε ≫ (h.runit.app B').hom).mat () i j ∈ band T C := by
  let l := (h.kron .bal).lunit (RawOver.enlargeReindex (h.cross _).right) I'
  let r := (h.kron .bal').runit (RawOver.enlargeReindex (h.cross _).left) B'
  let a := (h.kron .ba).assoc (h.kron .bal) (h.kron .al) (h.kron .bal') B A I
  change (l.symm.hom ≫ (h.kron .bal).map η f ≫ a.hom ≫ (h.kron .bal').map g ε ≫
    r.hom).mat () i j ∈ _
  rw [pre_relabel,Proj.Hom.mat_comp, MF.mul_apply, Matrix.mul_apply]
  refine (band T C).sum_mem fun k _ => ?_
  rw [pre_relabel,post_relabel,Kronecker.mat_map,Kronecker.mat_map,MF.kron_apply,MF.kron_apply]
  exact h.spectator _ _ _ _ (g.raw_over ..) (ε.raw_over ..) (η.raw_over ..) (f.raw_over ..)

lemma contract_segment (η : U T C ⟶ (h.K .ba).obj B A)
    (ε : (h.K .al).obj A I ⟶ V T C)
    (f : I' ⟶ I) (g : B ⟶ B') (i j) :
    (((h.lunit.app I').inv ≫ (h.K .bal).map (𝟙 _) f) ≫
      ((h.K .bal).map η (𝟙 _) ≫
        (h.σ.app B A I).hom ≫
        (h.K .bal').map (𝟙 _) ε) ≫
      (h.K .bal').map g (𝟙 _) ≫ (h.runit.app B').hom).mat () i j ∈ band T C := by
  simp only [Category.assoc,(h.K .bal).comp_map_assoc,(h.K .bal').comp_map_assoc,
    Category.id_comp,Category.comp_id]
  exact h.contract η ε f g i j

end

lemma framedRestriction {A : Type*} [Category* A] [Preadditive A] [HasFiniteProducts A]
    {J S : Finset ℝ} (q : J ⊆ S) {Y : Faces S ⥤ A} {Z : CochainComplex A ℤ}
    (w : (fan J).Frame ((subfan q).functor ⋙ Y) Z)
    (f : (fan S).cochain Y ⟶ Z)
    (hne : ∀ n i, f.f n ≫ w.π n i = (fan S).π Y n (subfan q i)) :
    f ≫ w.comparison.hom = (subfan q).res Y := by
  ext n : 1
  refine (fan J).π_ext ((subfan q).functor ⋙ Y) fun i _ => ?_
  rw [HomologicalComplex.comp_f,Category.assoc,Cell.Frame.comparison_hom_π,hne,
    Cell.FaceMap.res_π]

section

open _root_.HomologicalComplex HomologicalComplex

variable {R : Type*} [Ring R] {U V S : Subring R}
  {J L B : Finset ℝ} (l : L ⊆ J) (b : B ⊆ J)
  {Y : Faces J ⥤ RawOver S}
  {Z W : CochainComplex (RawOver S) ℤ}

/-- Framewise factorization suffices. -/
lemma framedFactorization
    (c : (fan L).Frame ((subfan l).functor ⋙ Y) Z)
    (d : (fan B).Frame ((subfan b).functor ⋙ Y) W)
    (r : (fan J).cochain Y ⟶ Z) (s' : (fan J).cochain Y ⟶ W)
    (hr : r ≫ c.comparison.hom = restr (-1) l Y)
    (hs : s' ≫ d.comparison.hom = restr (-1) b Y)
    (f : Z ⟶ W) (hf : Nonempty (Homotopy (r ≫ f) s'))
    (hh : ∀ n i j k m, (c.ι n i ≫ f.f n ≫ d.π n j).mat () k m ∈ orderedSpan U V) :
    Nonempty (Factorization (-1) l b Y U V) := by
  refine ⟨c.comparison.inv ≫ f ≫ d.comparison.hom, ?_, ?_⟩
  · erw [← hr,← hs,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc]
    exact hf.some.compRight _
  · intro n i j k m
    erw [comp_f,comp_f,Category.assoc, Category.assoc,
      d.comparison_hom_π,c.ι_comparison_inv_assoc]
    exact hh n i j k m

end

namespace Folder
open Dawn Maneuver _root_.HomologicalComplex HomologicalComplex

variable (D : Folder T C)

section
variable {Q : Type*} [Category* Q] [Preadditive Q]
variable {J : Finset ℝ} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T)
  (F : BiAdd (room T C o) Q (room T C .joint)) (u : Q) (e : F.right u ≅ enlarge T C o)

/-- Comparison frames on hook targets. -/
abbrev cage : (fan J).Frame ((subfan q).functor ⋙ D.Y.faces)
    (Maneuver.stop F (D.arc o q sub).curve u) :=
  ((Cell.Frame.canonical (fan J) (D.arc o q sub).faces).map (F.right u)).change
    (D.chime q sub F u e)

lemma cage_projection (n i) :
    (D.cage q sub F u e).π n i =
      F.map ((D.arc o q sub).frame.π n i) (𝟙 u) ≫
        ((D.hook q sub F u e).bell i).hom := rfl

abbrev onto : Maneuver.stop F (D.arc o q sub).curve u ≅ part (-1) q D.Y.faces :=
  (D.cage q sub F u e).comparison

lemma hook_onto : (D.hook q sub F u e).pull ≫ (D.onto q sub F u e).hom =
    restr (-1) q D.Y.faces := by
  refine framedRestriction q (Y := D.Y.faces) (D.cage q sub F u e)
    (D.hook q sub F u e).pull (fun n i => ?_)
  rw [cage_projection]
  exact (D.hook q sub F u e).square n i

end

abbrev cageL := D.cage (o := .l) T.L_pos le_rfl (h.K .bal).flip _ h.lunit

abbrev cageR := D.cage (o := .b) T.B_pos le_rfl (h.K .bal') _ h.runit

/-- Enter the left complex, face component. -/
lemma cageL_ι (n i) :
    (D.cageL h).ι n i =
      (h.lunit.app (D.L.faces.obj i)).inv ≫ (h.K .bal).map (𝟙 _) (D.L.frame.ι n i) := rfl

/-- Leave the right complex, face component. -/
lemma cageR_π (n i) :
    (D.cageR h).π n i =
      (h.K .bal').map (D.B.frame.π n i) (𝟙 _) ≫ (h.runit.app (D.B.faces.obj i)).hom := rfl

variable {back : ↥T.A → room T C .a}

/-- We use this restatement of factors to display all products over raw rooms. -/
abbrev chain (back : ↥T.A → room T C .a) :=
  Factors (h.K .ba) (h.K .al) D.B.curve (pool back) D.L.curve (U T C) (V T C)

lemma entry (f : D.chain h back) (n i j k m) :
    ((D.cageL h).ι n i ≫ (f.pass h.σ).f n ≫ (D.cageR h).π n j).mat () k m ∈ band T C := by
  rw [cageL_ι,cageR_π,Maneuver.Factors.pass_f]
  exact h.contract_segment (f.η n) (f.e n) (D.L.frame.ι n i) (D.B.frame.π n j) k m

theorem of_finale (done : (D.lyrics h back).Finale) :
    Nonempty (Factorization (-1) T.L_pos T.B_pos D.Y.faces
      (ring T C .al) (ring T C .ba)) := by
  obtain ⟨f,good⟩ := done
  let ff : D.chain h back := f
  exact framedFactorization _ _ (D.cageL h) (D.cageR h)
    (D.hookL h).pull (D.hookR h).pull
    (D.hook_onto (o := .l) T.L_pos le_rfl (h.K .bal).flip _ h.lunit)
    (D.hook_onto (o := .b) T.B_pos le_rfl (h.K .bal') _ h.runit)
    (ff.pass h.σ) good (D.entry h ff)

end Folder
end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
