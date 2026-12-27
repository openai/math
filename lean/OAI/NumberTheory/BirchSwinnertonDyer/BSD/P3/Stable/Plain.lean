module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AcyclicProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core.RailExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Abelian

/-!
# Projection off Draft rows
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}
variable [LinearOrder ι]
variable {j : Join A B} {ℓ : ℝ} {bw : ι → ℝ} {u h η l : ℝ}

namespace DraftInsert

lemma along {X Y : Subtype p ⥤ C} (x : DraftInsert X ℓ bw) (f : X ≅ Y) :
    DraftInsert Y ℓ bw :=
  fun J e _ _ _ d n hn => (x e d n hn).of_iso
    ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft e.stars f))


-- As Stars.Proof.span_insert.
lemma along_span {b : Base ι G} {q : Aster ι G → Prop} {X : Subtype p ⥤ C}
    (s : Span b p q ℓ) (E : Extension X s.incl) (epic : EpicShrink E.wide)
    (draft : DraftInsert X ℓ bw) : DraftInsert E.wide ℓ bw := by
  rintro J e u h l ⟨x,le,d⟩
  refine Mayer.Pass.induction s.large E.subdiv epic s.pos e.w ?_ e rfl
  intro a w t
  rw [← w] at d
  have g j (sub : j ⊆ J) : p (a.base.put a.w j) :=
    s.cover (a.good j sub)
      ⟨s.large.valid _ (a.good j sub),
       Aster.put_leaves (P:=fun _ => ShortWind ℓ) t.2 (fun i hi => (d i (sub hi)).short)⟩
  exact draft.along E.iso.symm { a with good := g } ⟨x,le,d⟩

/-- As Stars.Join.View.row_exact. -/
lemma tape {X : Subtype p ⥤ C} (x : DraftInsert X ℓ bw) (epic : EpicShrink X)
    {J : Finset ι} {a : Subtype p} (t : Tape a J)
    (piece : ∀ i, Draft ℓ bw u h l (t.piece i))
    (overlap : ∀ i, Draft ℓ bw u h l (t.overlap i))
    {K : Subsets J ⥤ C} (π : (t.eval X).Legs K) (core : Rail.Core π)
    (i : ℤ) (hi : i < J.card) : ((cubeFr J).cochain K).ExactAt i := by
  refine core.cell_exact ?_ _ _ (fun k => x _ (piece k) _ hi)
    (fun k => x _ (overlap k) _ (by omega))
  intro k
  have : ∀ s, Epi (((t.eval X).right k).app s) := fun s =>
    epic (homOfLE (t.right k s.val s.property)) rfl rfl
  exact NatTrans.epi_of_epi_app _

end DraftInsert

open HomologicalComplex

private lemma count {k : ℤ} (hk : k < bnd A B) (a : FaceIx B.block) :
    k - -1 - a.val.card < (A.block \ a.val).card := by
  unfold bnd at hk
  split at hk
  · rename_i disj
    rw [Finset.sdiff_eq_self_of_disjoint (disj.mono_right a.property.1)]
    have := Finset.card_pos.mpr a.property.2
    omega
  · have := Finset.le_card_sdiff a.val A.block
    omega

lemma Edges.post {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {b : ℤ}
    (h : Edges f b) (e : Y ≅ Z) : Edges (f ≫ e.hom) b := by
  have iso (i) : IsIso (homologyMap e.hom i) := by
    change IsIso ((homologyFunctor C _ i).map _)
    infer_instance
  constructor
  · intro k hk
    have := h.mono k hk
    rw [homologyMap_comp]
    infer_instance
  · intro k hk
    have := h.epi k hk
    rw [homologyMap_comp]
    infer_instance

lemma Edges.rows (M : Mix A.block B.block ⥤ C) {Y} (e : Mix.sourceDiag M ≅ Y)
    (row : ∀ a (i : ℤ), i < (A.block \ (a : FaceIx B.block).val).card →
      ((cubeFr _).cochain (Mix.rowDiag M a)).ExactAt i) :
    Edges (((Mix.sourceMap _ _).offset (-1)).resWith (X:=M) e.hom) (bnd A B) := by
  apply Edges.post (f := ((Mix.sourceMap _ _).offset (-1)).res M) _
    (((simplex _).offset (-1)).cochainFunctor.mapIso e)
  have both k (hk : k < bnd A B) :=
    Mix.mono_epi_source (-1) M k (fun a => row a _ (count hk a))
  refine ⟨fun k hk => (both k hk).1,fun k hk => ?_⟩
  rw [← add_sub_cancel_right k 1]
  exact (both (k+1) (by omega)).2

lemma Edges.plain {X : Subtype p ⥤ C} (t : Tested X ℓ bw)
    (d : Drift ℓ bw u h η l j) (R : j.View X) :
    Edges (R.source (-1)) (bnd A B) :=
  .rows R.diagram R.sourceIso fun a => t.draft.tape t.epic (j.tape a)
    (d.piece a) (d.overlap a) (R.legs a) (Rail.Core.of_app (R.core a))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
