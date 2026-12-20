module

public import OAI.NumberTheory.EllipticRank.Geo.Harness

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

section
variable {p : ★(Stage)}

abbrev Choir (p : ★(Stage)) := SAM.Choir (Axes p) (Tests p) (Rows p)

@[internal] abbrev Verses (p : ★(Stage)) : NSA.Obj := ★(Stanza p)

/-- Choose phases from a SAM trial via fuel position
(rig ignores test index); zero for excess row indices. -/
@[internal] def verse (c : Choir p) : Verses p :=
  ★(fun i j y => if h : i < p.rows then (c ⟨i,h⟩ j).2 (posY y) else 0)

@[internal] def verseStory (f : Steps p) (t : Verses p) : Stories p := ★(f.amp t)

end

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

variable (f : Steps p) (c : Choir p)

/-- Amplified recipe operator from a stanza for just this step. -/
def sing (t : Verses p) := a.run (verseStory f t) f

omit track in
@[legal] theorem legal_sing : Legal a.sing := by unfold sing; legal

open IPred

private theorem block (i : HFin (Rows p)) (j : HFin (cols f)) :
    ((a.Z f).inc).comp ((a.rig f).eval (c i (hval j))) =
      ((a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.liftS (sendX f j)))).comp (a.X f).inc := by
  let s : Notes p := icomp (isnd (c i (hval j))) (poseY p)
  have e : a.run (note f s fullP) f =
      (a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.liftS (sendX f j))) := by
    apply a.sandwich
    unfold s
    standardize
    refine ⟨Recipe.gate .., Switch.scalar .., Switch.scalar .., ?_⟩
    rw [f.block_note, Recipe.full]
    simp [Function.comp_def]
  rw [←e]
  ext x; rw [Hom.comp_apply,Hom.comp_apply]
  exact a.shift_inc f s fullP x

/-- Array action recovered componentwise: harness, sing and read back
by output band switch inverses. -/
theorem readout (i : HFin (Rows p)) :
    (a.Z f).inc.comp ((Hom.eval _ i).comp ((a.rig f).run (cols f) c)) =
      (a.backS (sendZ f i)).comp ((a.sing f (verse c)).comp (a.harness f)) := by
  refine Hom.pi_left_ext ?_
  intro j
  ext x
  simp only [Hom.comp_apply,Hom.eval_apply,SAM.Rig.run,a.harness_single]
  rw [Hom.eval_pi,Hom.copi_single]
  simpa using Hom.congr (a.block f c i j) x

/-- Loss on head at most kernel length of array. -/
theorem verse_bound :
    (a.head f ⊓ (a.sing f (verse c)).ker).dim ≤ ((a.rig f).run (cols f) c).ker.dim := by
  apply le_trans _ (Hom.dim_image_le (a.harness f) _)
  apply Sub.dim_mono
  rw [Sub.le_iff, ← a.harness_range]
  intro x hx
  rw [Sub.mem_inf,Hom.mem_range,Hom.mem_ker] at hx
  obtain ⟨⟨y,rfl⟩,hy⟩ := hx
  apply Hom.mem_image_of_mem
  rw [Hom.mem_ker]
  ext i
  apply (a.Z f).inc_injective
  simpa [hy] using Hom.congr (a.readout f c i) y

end Console
end OAI.NumberTheory.EllipticRank.Geo
