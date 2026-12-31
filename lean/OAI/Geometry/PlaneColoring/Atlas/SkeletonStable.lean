module

public import OAI.Geometry.PlaneColoring.Atlas.SkeletonIsland
public import OAI.Geometry.PlaneColoring.Atlas.SkeletonWeight

/-!
# Erasing finite link components

We keep all tiles and all pure systems, but erase adjacency and incidence at
any tile in a finite link-component. We also set the corresponding weights
to zero; because nonzero weights follow links, all balance equations persist.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Atlas
open Set Relation

variable (A : Atlas)

def Stable (v : A.Tile) : Prop := (A.linkComp v).Infinite

theorem stable_link {v w} (hv : A.Stable v) (h : A.Link v w) : A.Stable w :=
  Set.Infinite.mono (fun _ e => ReflTransGen.head (A.link_symm h) e) hv

theorem stable_active {v} (hv : A.Stable v) : A.Active v := by
  by_contra hn
  apply hv
  refine (finite_singleton v).subset ?_
  intro w hw
  change ReflTransGen _ _ _ at hw
  change w = v
  induction hw with
  | refl => rfl
  | tail _ h ih =>
    rw [ih] at h
    exact (hn (A.link_active h)).elim

def Edge (v w : A.Tile) : Prop := A.Link v w ∧ A.Stable v

def Inc (f : A.Sys) (v : A.Tile) : Prop := A.Occurs f v ∧ A.Stable v

def CenterS (v : A.Tile) : Prop := A.Center v ∧ A.Stable v

def colors (f : A.Sys) : Finset Color := by
  classical exact (A.triple f).filter fun i => ∃ v, A.Inc f v ∧ A.label v = i

theorem mem_colors {f i} : i ∈ A.colors f ↔ ∃ v, A.Inc f v ∧ A.label v = i := by
  classical
  rw [colors, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨v,h,rfl⟩
  exact A.occurs_label h.1

theorem colors_sub (f) : A.colors f ⊆ A.triple f := by
  classical exact Finset.filter_subset ..

theorem card_colors (f) : (A.colors f).card ≤ 3 :=
  (Finset.card_le_card (A.colors_sub f)).trans (A.triple_card f).le

theorem edge_symm {v w} (h : A.Edge v w) : A.Edge w v :=
  ⟨A.link_symm h.1,A.stable_link h.2 h.1⟩

theorem edge_inc {v w} (h : A.Edge v w) : ∃ f, A.Inc f v ∧ A.Inc f w := by
  have hw := (A.edge_symm h).2
  obtain ⟨⟨d,_,rfl,rfl⟩,hv⟩ := h
  exact ⟨_,⟨A.occurs_corner _ _,hv⟩,A.occurs_corner _ _,hw⟩

theorem infinite_edge {c} (hc : A.Stable c) : Set.Infinite {v | ReflTransGen A.Edge c v} := by
  refine Set.Infinite.mono ?_ hc
  intro v hv
  change ReflTransGen _ _ _ at hv
  suffices ReflTransGen A.Edge c v ∧ A.Stable v from this.1
  induction hv with
  | refl => exact ⟨.refl,hc⟩
  | tail _ h ih => exact ⟨ih.1.tail ⟨h,ih.2⟩, A.stable_link ih.2 h⟩

def wt (f : A.Sys) (v w : A.Tile) : ℚ := by
  classical exact if A.Stable v then A.net f v w else 0

theorem wt_ne {f v w} (h : A.wt f v w ≠ 0) :
    A.Inc f v ∧ A.Inc f w ∧ A.Edge v w := by
  unfold wt at h
  split at h
  next s =>
    obtain ⟨l,x,y⟩ := A.net_support h
    exact ⟨⟨x,s⟩,⟨y,A.stable_link s l⟩,l,s⟩
  · contradiction

theorem wt_anti (f v w) : A.wt f v w = -A.wt f w v := by
  by_cases z : A.net f v w = 0
  · simp [wt,A.net_anti f w v,z]
  · have l := (A.net_support z).1
    have e : A.Stable v ↔ A.Stable w :=
      ⟨fun h => A.stable_link h l, fun h => A.stable_link h (A.link_symm l)⟩
    by_cases hv : A.Stable v
    · simpa [wt,hv,e.mp hv] using A.net_anti f v w
    · simp [wt,hv,e.not.mp hv]

theorem wt_vertex (f v) : ∑ᶠ w, A.wt f v w = 0 := by
  by_cases h : A.Stable v <;> simp [wt,h,A.net_vertex]

theorem wt_edge (v w) : ∑ᶠ f, A.wt f v w = 0 := by
  by_cases h : A.Stable v <;> simp [wt,h,A.net_edge]

end OAI.Geometry.PlaneColoring.Atlas
