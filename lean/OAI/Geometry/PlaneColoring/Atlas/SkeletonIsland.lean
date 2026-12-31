module

public import OAI.Geometry.PlaneColoring.Grid.SkeletonCut
public import OAI.Geometry.PlaneColoring.GridAtlas

/-!
# Islands

Lift the marked cut lemma to finite connected tile sets closed under links.
Bounds on those sets will control connected pieces of the light locus.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Atlas
open Set Grid Relation

variable (A : Atlas)

def Touch (t u : A.Tile) : Prop :=
  ∃ v w, Adj v w ∧ A.tile v = t ∧ A.tile w = u

theorem link_touch {t u} (h : A.Link t u) : A.Touch t u := by
  obtain ⟨⟨j,i⟩, _, rfl, rfl⟩ := h
  exact ⟨_,_,j.1.adj i,rfl,rfl⟩

structure Island (s : Set A.Tile) : Prop where
  ne : s.Nonempty
  finite : s.Finite
  conn (p : A.Tile → ℤ) (hp : ∀ t ∈ s, ∀ u ∈ s, A.Touch t u → p t = p u) :
    ∀ t ∈ s, ∀ u ∈ s, p t = p u
  sealed : ∀ ⦃t u⦄, t ∈ s → A.Link t u → u ∈ s

theorem island_single {t} (ht : ¬ A.Active t) : A.Island {t} where
  ne := singleton_nonempty _
  finite := finite_singleton _
  conn := by rintro p hp t rfl u rfl; rfl
  sealed := by rintro _ _ rfl link; exact (ht (A.link_active link)).elim

theorem Island.enlarge {A : Atlas} {s} (h : A.Island s)
    {t u} (ht : t ∈ s) (hcl : A.Touch t u) (hu : ¬ A.Active u) :
    A.Island (insert u s) where
  ne := ⟨u,mem_insert _ _⟩
  finite := h.finite.insert _
  conn p hp := by
    suffices H : ∀ v ∈ insert u s, p t = p v from fun v hv w hw => (H v hv).symm.trans (H w hw)
    rintro v (rfl | hv)
    · exact hp _ (.inr ht) _ (.inl rfl) hcl
    · exact h.conn p (fun _ ha _ hb => hp _ (.inr ha) _ (.inr hb)) _ ht _ hv
  sealed := by
    rintro _ _ (rfl|hm) hl
    · exact (hu (A.link_active hl)).elim
    · exact .inr (h.sealed hm hl)

/-- The link-component of a tile, for both finite islands and infinite skeleton. -/
def linkComp (t : A.Tile) : Set A.Tile := {u | ReflTransGen A.Link t u}

theorem linkComp_refl (t) : t ∈ A.linkComp t := ReflTransGen.refl

theorem linkComp_tail {t v w} (hv : v ∈ A.linkComp t) (l : A.Link v w) : w ∈ A.linkComp t :=
  ReflTransGen.tail hv l

theorem island_comp {t} (hf : (A.linkComp t).Finite) : A.Island (A.linkComp t) where
  ne := ⟨t, A.linkComp_refl t⟩
  finite := hf
  sealed _ _ h l := A.linkComp_tail h l
  conn p hp := by
    suffices H : ∀ v ∈ A.linkComp t, p t = p v from fun v hv w hw => (H v hv).symm.trans (H w hw)
    intro v hv
    change ReflTransGen _ _ _ at hv
    induction hv with
    | refl => rfl
    | tail hw l ih => exact ih.trans (hp _ hw _ (A.linkComp_tail hw l) (A.link_touch l))

private def optMark (v w : V) : Option A.Mark := by
  classical exact if A.Gap v w then some (A.mark v w) else none

private theorem opt_spec {v w m} (h : A.optMark v w = some m) :
    A.Gap v w ∧ A.mark v w = m := by
  unfold optMark at h; split at h
  · exact ⟨‹_›,Option.some.inj h⟩
  · contradiction

private theorem marked {s} (h : A.Island s) : IsMarked (A.tile ⁻¹' s) A.optMark where
  ne := by obtain ⟨t,ht⟩ := h.ne; exact ⟨A.base t,by simpa⟩
  finite := by
    refine (h.finite.biUnion (fun t _ => A.finite_fiber t)).subset ?_
    exact fun v hv => mem_iUnion₂.mpr ⟨_,hv,rfl⟩
  conn p hp := by
    have down t (ht : t ∈ s) v (hv : A.tile v = t) : p (A.base t) = p v := by
      have path := A.tile_conn ((A.tile_base t).trans hv.symm)
      induction path with
      | refl => rfl
      | @tail x y _ adj ih =>
        have hx := adj.2.trans hv
        exact (ih hx).trans (hp x (by simpa [hx]) y (by simpa [hv]) adj.1)
    intro v hv w hw
    rw [← down _ hv v rfl, ← down _ hw w rfl]
    apply h.conn (fun t => p (A.base t)) _ _ hv _ hw
    rintro t ht u hu ⟨v,w,adj,rfl,rfl⟩
    exact (down _ ht v rfl).trans ((hp _ ht _ hu adj).trans (down _ hu w rfl).symm)
  symm {u v} _ := by
    have iff : A.Gap u v ↔ A.Gap v u := ⟨fun h => A.gap_symm h, fun h => A.gap_symm h⟩
    by_cases hg : A.Gap u v
    · simp [optMark,hg,iff.mp hg,A.mark_symm u v]
    · simp [optMark,hg,iff.not.mp hg]
  cut {u v} adj hu hv := by
    change A.tile u ∈ s at hu
    change A.tile v ∉ s at hv
    have gap : A.Gap u v :=
      ⟨adj, fun e => hv (e ▸ hu), fun l => hv (h.sealed hu l)⟩
    simp [optMark,gap]
  cons f i j := by
    unfold optMark
    split
    · split
      · exact fun _ _ => congrArg some (A.mark_triangle f i j ‹_› ‹_›)
      · exact fun _ hn => False.elim (hn rfl)
    · exact fun hn => False.elim (hn rfl)

theorem smallBox (v x) (hx : A.h.symm x ∈ box v) :
    dist (A.pos v) x ≤ A.δ := by
  simpa [dist_comm, Paving.pos] using
    (A.mesh ((dist_le_of_mem_box hx).trans (by norm_num))).le

theorem island_opposed {s} (h : A.Island s) :
    ∃ m, ∀ ⦃a b⦄, A.tile a ∈ s → A.tile b ∈ s →
      ∃ u v, A.Gap u v ∧ A.mark u v = m ∧
        dist (A.pos u) (A.pos a) + dist (A.pos a) (A.pos b) ≤ 1 + 8*A.δ := by
  obtain ⟨m, hm⟩ := (A.marked h).opposed A.h A.δ (1+5*A.δ) A.smallBox (by
    intro m u v u' v' _ hm _ hm'
    obtain ⟨g,rfl⟩ := A.opt_spec hm
    obtain ⟨g',eq⟩ := A.opt_spec hm'
    exact A.mark_dist g g' eq.symm)
  refine ⟨m, ?_⟩
  intro a b ha hb
  obtain ⟨u,v,_,opt,ds⟩ := hm a ha b hb
  obtain ⟨g,mrk⟩ := A.opt_spec opt
  exact ⟨u,v,g,mrk,ds.trans (by linarith)⟩

/-- Bound a connected set that avoids all active tiles. -/
theorem diam_misses {s : Set ℂ} (hs : IsPreconnected s)
    (miss : ∀ x ∈ s, ∀ v, A.h.symm x ∈ box v → ¬ A.Active (A.tile v)) :
    ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 3 := by
  intro x hx y hy
  obtain ⟨a,ha⟩ := exists_box (A.h.symm x)
  obtain ⟨b,hb⟩ := exists_box (A.h.symm y)
  let P (v : V) := ∃ T, A.Island T ∧ A.tile a ∈ T ∧ A.tile v ∈ T
  have reached : P b := by
    refine box_induction (hs.image _ A.h.symm.continuous.continuousOn) P
      ⟨_, ⟨x,hx,rfl⟩, ha⟩ ⟨_, ⟨y,hy,rfl⟩, hb⟩ ?_ ?_
    · rintro i j adj ⟨_, ⟨z,hz,rfl⟩, _, hj⟩ ⟨T,hT,h₀,hi⟩
      exact ⟨_, hT.enlarge hi ⟨_,_,adj,rfl,rfl⟩ (miss z hz _ hj), .inr h₀, .inl rfl⟩
    · exact ⟨_, A.island_single (miss x hx _ ha), rfl, rfl⟩
  obtain ⟨T,hT,h₀,h₁⟩ := reached
  obtain ⟨m,hm⟩ := A.island_opposed hT
  obtain ⟨u,_,_,_,ds⟩ := hm h₀ h₁
  apply (dist_triangle4 x (A.pos a) (A.pos b) y).trans
  rw [dist_comm x]
  linarith [A.smallBox a x ha, A.smallBox b y hb, dist_nonneg (x := A.pos u) (y := A.pos a),
    A.δ_small]

end OAI.Geometry.PlaneColoring.Atlas
