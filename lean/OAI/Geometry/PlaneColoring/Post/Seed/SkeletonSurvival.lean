module

public import OAI.Geometry.PlaneColoring.Atlas.SkeletonIsland
public import OAI.Geometry.PlaneColoring.CarrierSampling

/-!
# Survival of a specified seed in the graph of links

Suppose only finitely many tiles are reachable along through bands from the seed's
center tile. These tiles form an island enclosed by a single mark, close to all the
arc tests.

Each gap edge of the mark uses two distinct colors, forcing the mark to carry all
the exterior test colors. This exceeds the bound of three colors per mark.
-/

public section
namespace OAI.Geometry.PlaneColoring.Post.Seed
open Grid Filter _root_.Topology

variable {P : Post} {c : P.Token}

/-- For small enough scale, any enclosing mark at the seed contains every
test color. -/
private theorem detects (seed : P.Seed c) (d : Color) (hd : d ≠ P.color c) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ {C : Carrier P} {A : Atlas} (s : Sampling C A),
      A.δ = δ → ∀ m,
      (∀ a b, A.tile a = (s.fan c seed.center).hub → A.tile b = (s.fan c seed.center).hub →
        ∃ u v, A.Gap u v ∧ A.mark u v = m ∧
          dist (A.pos u) (A.pos a) + dist (A.pos a) (A.pos b) ≤ 1 + 8*A.δ) →
      d ∈ A.pal m := by
  obtain ⟨x,p,hxp,xc,pc,locality⟩ := seed.test d hd
  obtain ⟨r, hr, test⟩ := Metric.eventually_nhds_iff.mp locality
  have bound : ∀ᶠ δ : ℝ in 𝓝 0, δ < r / 18 := gt_mem_nhds (by positivity)
  filter_upwards [bound] with δ small
  intro C A s scale m mark
  subst δ
  obtain ⟨a,ta,ax⟩ := (s.fan c seed.center).cover xc
  obtain ⟨b,tb,bp⟩ := (s.fan c seed.center).cover pc
  have long : 1 - 4*A.δ ≤ dist (A.pos a) (A.pos b) := by
    linarith only [dist_triangle4 x (A.pos a) (A.pos b) p, dist_comm x (A.pos a), hxp, ax, bp]
  obtain ⟨u,v,g,rfl,hits⟩ := mark a b ta tb
  have ux : dist (A.pos u) x < 14*A.δ := by
    linarith only [dist_triangle (A.pos u) (A.pos a) x, hits, ax, long]
  have vx : dist (A.pos v) x < 15*A.δ := by
    linarith only [dist_triangle (A.pos v) (A.pos u) x, A.adj_dist g.1.symm, ux]
  by_contra miss
  have reads w (wx : dist (A.pos w) x < 15*A.δ)
      (hw : A.label (A.tile w) ∈ A.pal (A.mark u v)) :
      A.label (A.tile w) = P.color c := by
    obtain ⟨t,y,hy,col,wy⟩ := s.locate w
    have yx : dist y x < r := by
      linarith only [dist_triangle y (A.pos w) x, dist_comm y (A.pos w), wy, wx, small, A.δ_pos]
    rcases test yx _ hy with same | ext
    · exact col.symm.trans same
    · rw [← col,ext] at hw
      exact (miss hw).elim
  have vcol := A.mark_label (A.gap_symm g)
  rw [A.mark_symm] at vcol
  exact A.gap_label g
    ((reads u (by linarith [A.δ_pos]) (A.mark_label g)).trans (reads v vx vcol).symm)

theorem survives (seed : P.Seed c) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ {C : Carrier P} {A : Atlas} (s : Sampling C A),
      A.δ = δ → (A.linkComp (s.fan c seed.center).hub).Infinite := by
  filter_upwards [Filter.eventually_all.mpr (fun d : {d // d ≠ P.color c} =>
      detects seed d.1 d.2)] with δ each
  intro C A s scale fin
  obtain ⟨m,hm⟩ := A.island_opposed (A.island_comp fin)
  have full : Finset.univ.erase (P.color c) ⊆ A.pal m := by
    intro d hd
    apply each ⟨d,(Finset.mem_erase.mp hd).1⟩ s scale m
    intro a b ha hb
    apply hm
    · rw [ha]; exact A.linkComp_refl _
    · rw [hb]; exact A.linkComp_refl _
  have bad := (Finset.card_le_card full).trans (A.mark_card m)
  simp [Color] at bad

end OAI.Geometry.PlaneColoring.Post.Seed
