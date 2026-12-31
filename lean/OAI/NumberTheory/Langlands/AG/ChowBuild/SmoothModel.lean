module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerHomeo
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Permanence of smooth modeling
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
variable {X Y : Space k} {d e : ℕ}

local notation "p" => ringChar k
variable [OrdinaryAPI k] [RootGeoAPI k]

lemma RFlat.smooth_model {f : X ⟶ Y} (hf : RFlat true f e) (hy : SmoothModel p Y d) :
    SmoothModel p X (d + e) := by
  obtain ⟨_,S,_,hs,hd,m,hm⟩ := hy
  obtain ⟨U,_,_,sq⟩ := obtain_pb f m
  obtain ⟨a,q⟩ := hf.staged (twist S) sq
  have := hf.zar.dom
  have := (hf.zar.base sq).dom
  rw [← (hm.base sq.flip).smoothModel_iff, a.pe.smoothModel_iff,add_comm]
  have ht : Smooth (toPt a.obj) := (q.smooth_if rfl).comp (smooth_stage hs a.i)
  exact ht.smoothModel p (qpure q.flat q.dim (pure_stage hd a.i))

variable [ChowBM k] [BMLibrary k] [Biv (Space k)] [Orientation k] [MatchFlat k]
variable [TowerAPI k] [Refinement k]

lemma smoothModelAPI : SmoothModelAPI k where
  source := by
    intro q _ _ _ _ _ _ _ _ hf hy
    obtain rfl := chow_char k q
    exact (MatchFlat.smooth.mp hf).smooth_model hy
  descend := by
    intro q _ _ _ X Y _ d f hf
    obtain rfl := chow_char k q
    by_cases h : BSmooth f d
    · obtain ⟨a,g⟩ := (MatchFlat.smooth.mp h).staged.get (twist Y)
      have hg := RFlat.qp_iff.mpr ⟨inferInstance,g⟩
      exact ⟨a.i,(twist Y).qp a.i,a.obj,a.qp,a.q,a.g,a.sq,
        MatchFlat.flat.mpr hg.flat,fun _ => MatchFlat.smooth.mpr hg⟩
    · obtain ⟨a,g⟩ := (MatchFlat.flat.mp hf).staged.get (twist Y)
      have hg := RFlat.qp_iff.mpr ⟨inferInstance,g⟩
      exact ⟨a.i,(twist Y).qp a.i,a.obj,a.qp,a.q,a.g,a.sq,
        MatchFlat.flat.mpr hg,fun hh => (h hh).elim⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
