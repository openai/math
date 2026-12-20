module
public import OAI.NumberTheory.EllipticRank.Oscillator.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

variable {z : Archive} {I : NSA.Obj.{0}} {tag : Span z.E ⟶ᵢ I} {x : z.Z.Pt}

open Arena

theorem Gobo.projected (h : z.Gobo tag x) :
    z.Projected (z.scrKey tag) (z.Zdrop x) := by
  intro M f s
  obtain ⟨X,p,b,i⟩ := h
  have q := z.Zg.drop_rep (by trop) p b
  exact (q.leak _ q).eq (Arena.Obj.reads_zero _)
    (HX.Obj.Flag.leak_eq_zero _ _ _ fun a => i a _ f s)

theorem Gobo.walk (h : z.Gobo (actorTag z.E) x) : z.walk (z.Zdrop x) = z.Zdrop x := by
  refine z.walk_fixed h.projected ?_
  standardize
  intro i j e
  simp [e]

theorem driveActor_of_maps_cut [z.Ukulele] (A : ActorMat z.E) {y X Y}
    (p : z.Z.Projects X x) (q : z.Z.Projects Y y)
    (e : ∀ a, (z.pilotZ (awaken z.E A)).image (X.cut a) = Y.cut a) :
    z.driveActor A x = y := by
  have g : (z.pilotZ (awaken z.E A)).move X = Y := HX.Obj.Flag.ext e
  subst Y
  exact (p.act _).eq.symm.trans q.eq

end OAI.NumberTheory.RankCircuits.Archive
