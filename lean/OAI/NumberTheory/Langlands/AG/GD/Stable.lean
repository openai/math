module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.AG.SpacePoint

/-!
# Stable sets of points of a groupoid

And genericity for stable closed sets. No openness hypotheses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD

open CategoryTheory Space Set

variable {k : Type} [CommRing k] {X Y : Space k} (G : GD X) {H : GD Y}
  {f : X ⟶ Y}

def Stable (s : Set X.Pt) : Prop :=
  ∀ a : G.arr.Pt, ptMap G.src a ∈ s ↔ ptMap G.tgt a ∈ s

@[simp] lemma stable_univ : G.Stable univ := fun _ => Iff.rfl
@[simp] lemma stable_empty : G.Stable ∅ := fun _ => Iff.rfl

variable {G} {s t : Set X.Pt}

lemma Map.pt_src (F : Map G H f) (a : G.arr.Pt) :
    ptMap H.src (ptMap F.arr a) = ptMap f (ptMap G.src a) := by
  cases a
  simp

lemma Map.pt_tgt (F : Map G H f) (a : G.arr.Pt) :
    ptMap H.tgt (ptMap F.arr a) = ptMap f (ptMap G.tgt a) := by
  cases a
  simp

namespace Stable

lemma preimage {u : Set Y.Pt} (hu : H.Stable u) (F : Map G H f) :
    G.Stable (ptMap f ⁻¹' u) := by
  intro a
  rw [mem_preimage, mem_preimage, ← F.pt_src, ← F.pt_tgt]
  exact hu _

lemma union (hs : G.Stable s) (ht : G.Stable t) : G.Stable (s ∪ t) :=
  fun a => or_congr (hs a) (ht a)

lemma inter (hs : G.Stable s) (ht : G.Stable t) : G.Stable (s ∩ t) :=
  fun a => and_congr (hs a) (ht a)

lemma compl (hs : G.Stable s) : G.Stable sᶜ :=
  fun a => not_congr (hs a)

lemma diff (hs : G.Stable s) (ht : G.Stable t) : G.Stable (s \ t) :=
  hs.inter ht.compl

lemma iUnion {ι : Sort*} {s : ι → Set X.Pt} (hs : ∀ i, G.Stable (s i)) :
    G.Stable (⋃ i, s i) := by
  intro a
  simp only [mem_iUnion]
  exact exists_congr fun i => hs i a

lemma iInter {ι : Sort*} {s : ι → Set X.Pt} (hs : ∀ i, G.Stable (s i)) :
    G.Stable (⋂ i, s i) := by
  intro a
  simp only [mem_iInter]
  exact forall_congr' fun i => hs i a

end Stable

variable (G)

/-- Smallest stable closed superset. -/
def hull (s : Set X.Pt) :=
  ⋂ (t : Set X.Pt) (_ : IsClosed t) (_ : G.Stable t) (_ : s ⊆ t), t

lemma stable_hull (s : Set X.Pt) : G.Stable (G.hull s) :=
  Stable.iInter fun _ => Stable.iInter fun _ => Stable.iInter fun h => Stable.iInter fun _ => h

lemma isClosed_hull (s : Set X.Pt) : IsClosed (G.hull s) :=
  isClosed_iInter fun _ => isClosed_iInter fun h =>
  isClosed_iInter fun _ => isClosed_iInter fun _ => h

lemma subset_hull : s ⊆ G.hull s :=
  subset_iInter fun _ => subset_iInter fun _ => subset_iInter fun _ => subset_iInter fun h => h

lemma mem_hull_singleton (x : X.Pt) : x ∈ G.hull {x} :=
  G.subset_hull rfl

/-- Generic for stable closed sets. -/
def PrincipalPoint (x : X.Pt) : Prop :=
  ∀ ⦃s⦄, IsClosed s → G.Stable s → x ∈ s → s = univ

variable {G}

lemma hull_min (hst : s ⊆ t) (hc : IsClosed t) (hs : G.Stable t) :
    G.hull s ⊆ t := by
  intro x hx
  simp only [hull, mem_iInter] at hx
  exact hx _ hc hs hst

lemma hull_mono (hst : s ⊆ t) :
    G.hull s ⊆ G.hull t :=
  hull_min (hst.trans G.subset_hull) (G.isClosed_hull _) (G.stable_hull _)

lemma mapsTo_hull {u : Set Y.Pt} (F : Map G H f) (hs : MapsTo (ptMap f) s u) :
    MapsTo (ptMap f) (G.hull s) (H.hull u) :=
  hull_min (fun _ hx => H.subset_hull (hs hx))
    ((H.isClosed_hull u).preimage (continuous_ptMap f))
    ((H.stable_hull _).preimage F)

lemma principalPoint_iff (x : X.Pt) :
    G.PrincipalPoint x ↔ G.hull {x} = univ :=
  ⟨fun h => h (G.isClosed_hull _) (G.stable_hull _) (G.mem_hull_singleton x),
    fun h _ hc hs hx =>
      univ_subset_iff.mp ((subset_of_eq h.symm).trans
        (hull_min (singleton_subset_iff.mpr hx) hc hs))⟩

lemma PrincipalPoint.range_subset {x : X.Pt} (hx : G.PrincipalPoint x)
    (F : Map G H f) {u : Set Y.Pt} (hc : IsClosed u) (hs : H.Stable u)
    (hu : ptMap f x ∈ u) : range (ptMap f) ⊆ u :=
  range_subset_iff.mpr fun y =>
    univ_subset_iff.mpr
      (hx (hc.preimage (continuous_ptMap f)) (hs.preimage F) hu)
      (mem_univ y)

lemma PrincipalPoint.mem_of_isOpen {x : X.Pt} (hx : G.PrincipalPoint x)
    (hs : G.Stable s) (ho : IsOpen s) (hne : s.Nonempty) : x ∈ s := by
  by_contra h
  obtain ⟨y, hy⟩ := hne
  exact univ_subset_iff.mpr (hx ho.isClosed_compl hs.compl h) (mem_univ y) hy

end OAI.NumberTheory.Langlands.AG.GD
