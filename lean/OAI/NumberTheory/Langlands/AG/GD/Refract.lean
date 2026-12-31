module

public import OAI.NumberTheory.Langlands.AG.GD.Stellar
public import OAI.NumberTheory.Langlands.AG.GD.Flammable

public section
namespace OAI.NumberTheory.Langlands.AG.GD
open Set _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma Radiant.flammable {L : EPicR G} {s} (r : (G.red s).Radiant (EPicR.pull (G.redMap s) L))
    (st : G.Stable s) {x} (m : x ∈ s) : G.Flammable s L x := by
  refine Flammable.of_lit st (inter_eq_self_of_subset_left subset_closure) m ?_
  obtain ⟨y,rfl⟩ := (range_red s).symm.subset m
  obtain ⟨_,u,h⟩ := r y
  exact ⟨_,u, fun z e => (injective_ptMap _ e).symm ▸ h⟩

variable {f : Y ⟶ X}

lemma Radiant.along {L : EPicR G} (r : G.Radiant L) (F : Map H G f) :
    H.Radiant (EPicR.pull F L) := by
  intro y
  obtain ⟨_,u,m⟩ := r (ptMap f y)
  exact ⟨_,u.pull F,m⟩

private theorem arr_unique {Z : Space k} {K : GD Z} {g : Z ⟶ Y}
    (a b : Map K (G.restrict f) g)
    (h : ∀ {A} (x : K.arr A), (a.arr.app x).val = (b.arr.app x).val) :
    a.arr = b.arr := by
  ext _ x
  exact Restrict.Arrow.ext ((a.src x).trans (b.src x).symm)
    ((a.tgt x).trans (b.tgt x).symm) (h x)

variable {s : Set X.Pt} {L : EPicR (G.red s)}

lemma flare (F : Map H G f) {t v} (i : MapsTo (ptMap f) t s)
    (j : MapsTo (ptMap f) (v ∩ t) s)
    (r : (H.red (v ∩ t)).Radiant (EPicR.pull (Crystal.restrict F j) L))
    (st : H.Stable v) {y} (m : ptMap (Y.red t).ι y ∈ v) :
    (H.red t).Flammable (ptMap (Y.red t).ι ⁻¹' v) (EPicR.pull (Crystal.restrict F i) L) y := by
  refine Radiant.flammable ?_ (st.preimage (H.redMap t)) m
  have k : MapsTo (ptMap (Y.red t).ι) (ptMap (Y.red t).ι ⁻¹' v) (v ∩ t) :=
    fun _ hx => ⟨hx, (range_red t).subset (mem_range_self _)⟩
  have u := r.along (Crystal.restrict (H.redMap t) k)
  rw [←EPicR.pull_comp] at u
  rw [←EPicR.pull_comp]
  rw [pull_eq _ ((Crystal.restrict (H.redMap t) k).trans (Crystal.restrict F j))]
  · exact u
  · ext; rfl
  · exact arr_unique _ _ (fun _ => rfl)

end OAI.NumberTheory.Langlands.AG.GD
