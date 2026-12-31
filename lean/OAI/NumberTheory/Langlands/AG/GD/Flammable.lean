module

public import OAI.NumberTheory.Langlands.AG.GD.Crystal
public import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Hasse criterion: test on an arbitrary stratum through the orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory Space Topology

variable {k : Type} [Field k] {X : Space k}

/-- Sections required on closures in `s` (reduced induced structure). `T`
can be any invariant stratum through the point of interest. -/
def Flammable (G : GD X) (s : Set X.Pt) (r : EPicR G) (x : X.Pt) : Prop :=
  ∃ T ⊆ s, G.Stable T ∧ x ∈ T ∧
    ∀ Z, T ∩ closure Z = Z → G.Stable Z → x ∈ Z → IsIrreducible Z →
      ∃ U, EPicR.Shade (EPicR.pull (G.redMap (s ∩ closure Z)) r) U ∧ U.Nonempty

variable {G : GD X} {s t : Set X.Pt} {r : EPicR G} {x : X.Pt}

lemma LitOn.subset (h : G.LitOn t r x) (i : s ⊆ t) :
    G.LitOn s r x := by
  have hx : G.LitOn t r (ptMap (𝟙 X) x) := by simpa using h
  have := hx.pull (T := s) G.refl (fun y hy => by simpa using i hy)
  simpa [EPicR.pull_id] using this

section
variable [ChartedAPI k]

lemma Flammable.lit (h : G.Flammable s r x)
    (f : G.Fresh) (a : Charted X) (o : IsLocallyClosed s) (hs : G.Stable s) :
    G.LitOn (s ∩ G.hull {x}) r x := by
  have w := (f.arr a).2
  obtain ⟨T,-,st,m,test⟩ := h
  let Z := T ∩ G.hull {x}
  have sz : G.Stable Z := st.inter (stable_hull G _)
  have mz : x ∈ Z := ⟨m,mem_hull_singleton G x⟩
  have d : closure Z = G.hull {x} :=
    Subset.antisymm (closure_minimal inter_subset_right (isClosed_hull ..))
      (hull_min (singleton_subset_iff.mpr (subset_closure mz)) isClosed_closure (sz.closure w))
  have z := test Z (by rw [d]) sz mz
    (isIrreducible_iff_closure.mp (d ▸ f.irred_hull a isIrreducible_singleton))
  rw [d] at z
  obtain ⟨U,e,y,hy⟩ := z
  refine ⟨_,e, fun z ez => by_contra fun h => ?_⟩
  have l := o.inter (isClosed_hull G {x}).isLocallyClosed
  have c := (f.tileBase a).cart_red (hs.inter (stable_hull G _)) l
  have inBad := hull_min (singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ (show z ∈ Uᶜ from h))))
    isClosed_closure ((c.image e.stable.compl).closure w)
  rw [ez] at inBad
  have bad : y ∈ closure Uᶜ := by
    rw [(a.red_immersion l).pt.isInducing.closure_eq_preimage_closure_image]
    exact inBad ((range_red (s ∩ G.hull {x})).subset (mem_range_self y)).2
  exact e.isOpen.isClosed_compl.closure_subset bad hy

end

lemma Flammable.of_lit (st : G.Stable t) (ct : s ∩ closure t = t)
    (m : x ∈ t) (h : G.LitOn t r x) :
    G.Flammable s r x := by
  have i := ct.symm.subset.trans inter_subset_left
  refine ⟨t,i,st,m,fun Z eq _ hx _ => ?_⟩
  have d := (inter_subset_inter_right s (closure_mono
    (eq.symm.subset.trans inter_subset_left))).trans ct.subset
  obtain ⟨U,e,n⟩ := h.subset d
  obtain ⟨y,hy⟩ := (range_red _).symm.subset (show x ∈ s ∩ closure Z from
    ⟨i m,subset_closure hx⟩)
  exact ⟨_,e,y,n y hy⟩

/-- Successive cuts on a selected closed union within `s` suffice. -/
lemma flammable_of_series {t : ℕ → Set X.Pt} (n : ℕ) (end_ : t n = ∅)
    (st : ∀ i < n, G.Stable (t i)) (ct : ∀ i < n, s ∩ closure (t i) = t i)
    (step : ∀ i < n, ∀ x ∈ t i, x ∉ t (i+1) → G.LitOn (t i) r x) :
    ∀ x ∈ t 0, G.Flammable s r x := by
  intro x hx
  by_contra hf
  have stays (i : ℕ) (hi : i ≤ n) : x ∈ t i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have m := ih (le_of_lt hi)
      by_contra h
      exact hf (.of_lit (st i hi) (ct i hi) m (step i hi x m h))
  simpa [end_] using stays n le_rfl

lemma LitOn.flammable (h : G.LitOn (s ∩ G.hull {x}) r x)
    (hs : G.Stable s) (m : x ∈ s) :
    G.Flammable s r x := by
  refine .of_lit (hs.inter (stable_hull G _)) ?_ ⟨m,mem_hull_singleton G x⟩ h
  exact Subset.antisymm (inter_subset_inter_right _
    (closure_minimal inter_subset_right (isClosed_hull ..)))
    (subset_inter inter_subset_left subset_closure)

lemma Flammable.pull [ChartedAPI k] (fr : G.Fresh) (a : Charted X)
    (o : IsLocallyClosed s) (hs : G.Stable s)
    {Y : Space k} {H : GD Y} {t} {f : Y ⟶ X}
    (F : Map H G f) (ht : H.Stable t) (i : MapsTo (ptMap f) t s)
    {y} (m : y ∈ t) (h : G.Flammable s r (ptMap f y)) :
    H.Flammable t (EPicR.pull F r) y :=
  ((h.lit fr a o hs).pull F fun _ p =>
    ⟨i p.1,mapsTo_hull F (mapsTo_singleton.mpr (mem_singleton _)) p.2⟩).flammable ht m

lemma LitOn.add {q} (h : G.LitOn t r x) (p : G.LitOn t q x) :
    G.LitOn t (r + q) x := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := p
  have p := a.add c
  rw [←map_add] at p
  exact ⟨_,p,fun y e => ⟨b y e,d y e⟩⟩

variable [ChartedAPI k]

lemma Tile.lit (h : G.Tile r) (b : G.TileBase) :
    G.LitOn (G.hull {x}) r x := by
  obtain ⟨u,e,p⟩ := b.hull_point x
  have c := G.isClosed_hull {x}
  obtain ⟨_,m,a⟩ := (h.red b (G.stable_hull _) c).patch (b.obj.red c.isLocallyClosed) p
  exact ⟨_,a.shade,fun y ey => injective_ptMap _ (e.trans ey.symm) ▸ m⟩

lemma LitOn.of_red (b : G.TileBase) (hs : G.Stable s) (c : IsClosed s)
    (ht : IsLocallyClosed t) {u}
    (h : (G.red s).LitOn (ptMap (X.red s).ι ⁻¹' t ∩ (G.red s).hull {u})
      (EPicR.pull (G.redMap s) r) u) :
    G.LitOn (t ∩ G.hull {ptMap (X.red s).ι u}) r (ptMap (X.red s).ι u) := by
  obtain ⟨_,a,m⟩ := h
  let i := (X.red s).ι
  let H := G.hull {ptMap i u}
  let V := ptMap i ⁻¹' t ∩ (G.red s).hull {u}
  have sur : H ⊆ ptMap i '' (G.red s).hull {u} :=
    hull_min (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_hull_singleton _ u)))
      ((b.obj.red_closed c).universallyClosed.isClosedMap _ (isClosed_hull ..))
      ((b.cart_red hs c.isLocallyClosed).image (stable_hull _ _))
  have d : Reduced (X.red (t ∩ H)).space := (b.obj.red (ht.inter (isClosed_hull _ _).isLocallyClosed)).reduced
  obtain ⟨f,e⟩ := d.exists_red_lift (T := s) (X.red (t ∩ H)).ι
    (by rw [range_red]; exact inter_subset_right.trans (sur.trans ((image_subset_range ..).trans (range_red s).subset)))
  obtain ⟨g,v⟩ := d.exists_red_lift (T := V) f (by
    rintro _ ⟨y,rfl⟩
    have p : ptMap i (ptMap f y) ∈ t ∩ H := by
      rw [←ptMap_comp,e]
      exact (range_red _).subset (mem_range_self y)
    obtain ⟨z,hz,ez⟩ := sur p.2
    exact ⟨p.1,injective_ptMap i ez ▸ hz⟩)
  let F := (G.redMap _).lift _ e
  have q := a.pull (F.lift _ v)
  rw [←EPicR.pull_comp,pull_eq _ F v rfl,←EPicR.pull_comp,
    pull_eq _ (G.redMap _) e rfl] at q
  refine ⟨_,q,fun y hy => m (ptMap g y) (injective_ptMap (X.red s).ι ?_)⟩
  rwa [←ptMap_comp g,v,←ptMap_comp,e]

end OAI.NumberTheory.Langlands.AG.GD
