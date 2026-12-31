module

public import OAI.Geometry.PlaneColoring.GridAtlas
public import OAI.Geometry.PlaneColoring.Carrier

/-!
# Sampling interface

`Sampling C A` relates an atlas to the carrier it samples. Only the facts
later used (position access, centers, probing and profiles) are exposed.
-/

@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring

/-- Oriented spokes of a center. Link neighbors are exactly the tips. -/
structure Radials (A : Atlas) {P : Post} (c : P.Token) where
  star : P.Star c
  hub : A.Tile
  tip : ℤ → A.Tile
  center : A.Center hub
  label_hub : A.label hub = P.color c
  label_tip (i) : A.label (tip i) = P.color (star.spoke i)
  link {t} : A.Link hub t ↔ ∃ i, tip i = t
  tip_eq {i j} : tip i = tip j ↔ star.spoke i = star.spoke j
  oppose {i j} : A.label (tip i) = A.label (tip j) →
    (¬A.Near (tip i) (tip j) ↔ tip (i+star.n) = tip j)
  oriented (i) : ∃! d, A.src d = hub ∧ A.tgt d = tip i
  third {i d} : A.src d = hub → A.tgt d = tip i → A.corner d.1 (d.2+2) = tip (i+1)
  shield : star.period = 5 → ∀ i j S, Odd j →
    A.triple S = {A.label (tip i), A.label (tip (i+1)), A.label (tip (i+2))} →
    ∀ x, A.Occurs S x → ¬A.Near (tip j) x
  cover {x} : P.Pos c x → ∃ v, A.tile v = hub ∧ dist (A.pos v) x < 2*A.δ

structure Sampling {P : Post} (C : Carrier P) (A : Atlas) where
  locate (v) : ∃ t x, P.Pos t x ∧ P.color t = A.label (A.tile v) ∧
    dist (A.pos v) x < 2*A.δ
  light {x t} : t ∈ C.pal x → P.Light t →
    ∀ v, A.h.symm x ∈ Grid.box v → ¬A.Active (A.tile v)
  fan (c) (hc : P.Center c) : Radials A c
  centers (t) : A.Center t → ∃ c, ∃ hc, (fan c hc).hub = t

  comp : P.Comparison A.δ
  site : A.J → ℂ
  rep : A.J → Fin 3 → P.Token
  rep_mem (j i) : rep j i ∈ C.pal (site j)
  rep_color (j i) : P.color (rep j i) = A.label (A.corner j i)
  site_close (j : A.J) (i) :
    dist (A.pos (j.1.vert i)) (C.proj (site j)) < 2*A.δ
  site_dist {j k} : A.sys j = A.sys k →
    dist (C.proj (site j)) (C.proj (site k)) ≤ 1 + A.δ

  Cluster : Type
  cluster : A.J → Cluster
  cluster_sys {j k} : cluster j = cluster k → A.sys j = A.sys k
  cluster_dist {j k} : cluster j = cluster k →
    dist (C.proj (site j)) (C.proj (site k)) < A.δ

  profile_cluster {j k i r s} : cluster j = cluster k →
    A.label (A.corner j i) = A.label (A.corner k r) → P.Firm s →
    comp.b (rep j i) s = comp.b (rep k r) s
  profile_tile {j k i r s t J} : A.corner j i = A.corner k r → P.AA s t J →
    comp.b (rep j i) s = comp.b (rep k r) s
  profile_active {j i s t J} : A.Active (A.corner j i) → P.AA s t J →
    comp.b (rep j i) s = comp.b (rep j i) t

  band_compare {d : A.D} {s t} : P.Edge s t →
    P.color s = A.label (A.src d) → P.color t = A.label (A.tgt d) →
      comp.b (rep d.1 d.2) s = comp.b (rep (A.back d).1 ((A.back d).2+1)) s ∧
      comp.b (rep d.1 (d.2+1)) t = comp.b (rep (A.back d).1 (A.back d).2) t
  mismatch {d : A.D} {s t} : P.Tame → P.Edge s t →
    P.color s = A.label (A.src d) → P.color t = A.label (A.tgt d) →
    comp.b (rep d.1 d.2) s ≠ comp.b (rep d.1 (d.2+1)) t →
    cluster d.1 = cluster (A.back d).1

variable {P : Post} {C : Carrier P} {A : Atlas}

theorem Sampling.hasColors (m : Sampling C A) (j) :
    P.HasColors (C.pal (m.site j)) (A.triple (A.sys j)) := by
  intro a ha
  obtain ⟨i,rfl⟩ := (A.triple_spec _ _).mp ha
  exact ⟨_,m.rep_mem j i,m.rep_color j i⟩

end OAI.Geometry.PlaneColoring
