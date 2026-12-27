module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory

namespace Played

variable {B C J : Type*} [Category* B] [Category* C] [Category* J]
    {S : B ⥤ C} {V W : J ⥤ B} {X : J → C}

lemma same [S.Faithful] (t : Played S V X) (u : Played S W X)
    (h : ∀ j, (t.dot j).Same (u.dot j))
    (e : ∀ {i j} (l : i ⟶ j), t.hop l = u.hop l) :
    Nonempty (V ≅ W) := by
  have hj j : IsIso (h j).hom.pick :=
    (h j).iso_lift (Rig.ap_injective ..) (Rig.ap_injective ..) (h j).hom.ap_pick
  refine ⟨NatIso.ofComponents (fun j => asIso (h j).hom.pick) ?_⟩
  intro i j l
  apply (t.dot i).ap_injective (u.dot j)
  change Rig.ap _ _ (_ ≫ (h j).hom.pick) = Rig.ap _ _ ((h i).hom.pick ≫ _)
  rw [Rig.ap_comp _ (t.dot j), Rig.ap_comp _ (u.dot i),
    Rig.Lift.ap_pick, Rig.Lift.ap_pick, Iso.refl_hom, Iso.refl_hom,
    Category.comp_id, Category.id_comp]
  exact e l

end Played

open Factor Dawn
open P2 Log SharedCat Short CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Factor.Kit

variable {X C} (z : Kit X C j)

abbrev choral :
    Played (X.hear b j.B) (z.patch.canvas ⋙ X.echo b j.B)
      (fun d => j.pq (wire d.val)) :=
  ⟨fun d => (chime (z.patch.tie d.prop)).iso⟩

lemma choral_hop {d e} (l : d ⟶ e) : z.choral.hop l = z.voice.hop l :=
  (Rig.ap_push (X.sill b j.B) (u := z.patch.tie d.prop) (v := z.patch.tie e.prop)
      (z.patch.canvas.map l)).trans
    ((congrArg (S.size.echo b).map (z.patch.ap_map (X.sense_faithful ..) l)).trans
      (z.p_hop l).symm)

lemma patch_frame : z.patch.Frame := by
  obtain ⟨g⟩ := z.choral.same z.voice (fun _ => z.chime_patch z _) z.choral_hop
  have := X.echo_faithful b j.B
  refine IsProjectiveFrame.of_map (X.echo b j.B) (.of_gInv (X.reflects b j.B)) ?_
  obtain ⟨_,h,⟨i⟩⟩ := z.frame
  exact ⟨_,h,⟨i ≪≫ Functor.isoWhiskerRight g.symm (reps _)⟩⟩

end Factor.Kit

@[instance_reducible]
def Dawn.yard (fits : X.Fits (S := S)) : X.Yard C where
  patch p := (p.haveKit fits).some.patch
  frame p := (p.haveKit fits).some.patch_frame
  samples p _ := (p.haveKit fits).some.patch_samples p
  matches_pull p _ q := (p.haveKit fits).some.patch_matches q _
  splays p e := (p.haveKit fits).some.patch_splays e _

theorem Dawn.multitude (_fits : X.Fits (S := S)) : Nonempty (X.Yard C) :=
  ⟨X.yard C _fits⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
