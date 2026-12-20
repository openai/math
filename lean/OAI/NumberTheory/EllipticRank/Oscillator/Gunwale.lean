module
public import OAI.NumberTheory.EllipticRank.Oscillator.Skip
public import OAI.NumberTheory.EllipticRank.Oscillator.Canal
public import OAI.NumberTheory.EllipticRank.Oscillator.Strings

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Station.Scope Butterfly HX.Obj

variable (z : Archive) [z.Ukulele]

@[internal] def pep (f : HPerm (Actor z.E)) : HPerm z.lanes :=
  pprod 1 (pprod (pprod f 1) 1)

theorem pep_act (f : HPerm (Actor z.E)) :
    z.pilotZ (awaken z.E (z.k.pm f)) = z.scope.tint (pprod (z.pep f) 1) := by
  rw [awaken, z.k.strand_pm]
  apply Iso.hom_injective
  rw [z.pilotZ_hom (z.k.audition_pm _)]
  have hs : hiSlot.Good z.main.u := by trop
  refine Eq.trans ?_ (z.main.play_pm hs _)
  have e : z.mainLift (z.k.pm (pprod f 1)) = z.k.pm (z.pep f) := by
    rw [mainLift,z.k.strand_pm,z.k.ditto_pm]; rfl
  rw [← e]
  apply Hom.ext
  apply z.packed_eq_ver
  · rw [Obs.top_q,Obs.top_unit]; rtrop
  · rw [Obs.top_q,NF.price_pm]; trop

variable [z.main.C.FullStock]

theorem canal_perm (F H : z.Ferry z.scope) (f : HPerm (Actor z.E))
    (e : ∀ a i, H.val.val (ipair a (f i)) = F.val.val (ipair a i)) :
    (z.pilotZ (awaken z.E (z.k.pm f))).image (z.canal z.scope F) =
      z.canal z.scope H := by
  let α : HPerm (Addr z.E) := pprod (pprod f 1) 1
  have g : pprod (z.pep f) 1 * z.taw = z.taw * z.marina.boost α := by
    unfold Pier.boost
    dsimp only [marina]
    standardize
    exact Equiv.ext fun _ => rfl

  rw [pep_act,canal,canal,← Iso.image_mul,← tint_mul,g,tint_mul,Iso.image_mul]
  congr 1
  refine z.marina.pave_boost _ _ fun x => ?_
  obtain ⟨a,i,j,k⟩ : ∃ a i, z.mouth x = ipair a i ∧ z.mouth (α x) = ipair a (f i) := by
    standardize; exact ⟨_,_,rfl,rfl⟩
  change F.val.val (z.mouth x) = H.val.val (z.mouth (α x))
  rw [j,k,e]

theorem canal_drive (s : z.HasStrings) (F : z.Ferry z.scope)
    {I : NSA.Obj.{0}} (tag : Actor z.E ⟶ᵢ I)
    (e : ∀ i j, tag (isnd i) = tag (isnd j) → F.val.val i = F.val.val j)
    {A : ActorMat z.E} (a : NF.Audition A)
    (supp : ∀ i j, A i j ≠ 0 → tag i = tag j) :
    (z.pilotZ (awaken z.E A)).image (z.canal z.scope F) = z.canal z.scope F := by
  apply Sub.eq_of_le_of_dim_ge _ ((z.pilotZ _).dim_image _).ge
  rw [z.pilotZ_hom a.awaken]
  refine s tag _ ?_ _ a supp
  intro B h b
  refine Buttoned.pass ?_ h b
  let t : Span z.E ⟶ᵢ I := ★(fun x => tag x.2)
  exact (z.canal_button z.scope F t
    (fun i j h => e i j (by standardize with h; exact h))).refineKey (by
      standardize; exact fun _ _ h => h)

end OAI.NumberTheory.RankCircuits.Archive
