module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Reduced pullbacks in charted spaces
-/

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}

public lemma Charted.red_square (hx : Charted X) (hy : Charted Y)
    (f : Y ⟶ X) {s : Set X.Pt} (hs : IsLocallyClosed s) :
    ∃ g, IsPullback (Y.red (ptMap f ⁻¹' s)).ι g f (X.red s).ι := by
  let i := (X.red s).ι
  let t := ptMap f ⁻¹' s
  let j := (Y.red t).ι
  obtain ⟨g, hg⟩ := (reduced_red t).exists_red_lift (T := s) (j ≫ f) (by
    rintro _ ⟨z, rfl⟩
    rw [ptMap_comp]
    exact (range_red t).subset (mem_range_self _))
  have sq := pb.isPullback f i
  obtain ⟨a, ha⟩ := (hy.pb (hx.red hs) hx f i).reduced.exists_red_lift (T := t)
    (pb.fst f i) (by rw [sq.range_ptMap, range_red])
  refine ⟨g, .mk' hg.symm (fun _ _ _ h _ => (cancel_mono _).mp h) ?_⟩
  intro _ b c h
  have hh : (sq.lift b c h ≫ a) ≫ j = b := by rw [Category.assoc, ha, sq.lift_fst]
  refine ⟨_, hh, (cancel_mono (X.red s).ι).mp ?_⟩
  rw [Category.assoc, hg, ← Category.assoc, hh, h]

end OAI.NumberTheory.Langlands.AG
