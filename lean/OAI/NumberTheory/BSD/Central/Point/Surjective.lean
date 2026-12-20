module

public import OAI.NumberTheory.BSD.Central.Point.Good
import OAI.NumberTheory.BSD.Central.Point.Sum
import OAI.NumberTheory.BSD.C03.Place.Local

/-!
# Transfer of surjectivity
-/

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Function

private theorem surjective_iff {S : Stage} {X Y : S.Obj} (f : X ⟶ₒ Y) :
    Surjective f ↔ f.graph ⊔ (0 : X ⟶ₒ Y).graph = ⊤ := by
  constructor
  · intro h
    apply top_unique
    rintro ⟨x,y⟩ -
    obtain ⟨u, rfl⟩ := h y
    exact Cut.mem_sup.mpr ⟨_, f.graph_mem u, _, (0 : X ⟶ₒ Y).graph_mem (x-u),
      Prod.ext (add_sub_cancel ..) (add_zero _)⟩
  · intro h y
    obtain ⟨a,ha,b,hb,e⟩ := Cut.mem_sup.mp (h.ge (Cut.mem_top (x := (0,y))))
    refine ⟨a.1,(Hom.mem_graph.mp ha).trans ?_⟩
    have he : a.2 + b.2 = y := congrArg Prod.snd e
    have hz : 0 = b.2 := Hom.mem_graph.mp hb
    rwa [← hz, add_zero] at he

variable {A : AC} [A.Tensor] {B C : A.Bundle}

private theorem vtop (v : A.Place) (t : ℝ) (B : A.Bundle) :
    v.spec t B ⊤ = ⊤ := by
  by_contra h
  have hh := A.dlen_strictMono (v.vol_R t B) (lt_of_le_of_ne le_top h)
  rw [v.dlen_spec, A.dlen_top, v.toBarePlace.degree_R, Obj.len_top] at hh
  exact lt_irrefl _ hh

private theorem vgraph (v : A.Place) (t : ℝ) (f : B ⟶ᵦ C) :
    ((v.red t).map f.obj).graph ≤
      ((v.red t).prodIso B.obj C.obj).hom.map (v.spec t (B ×ᵦ C) f.fiber.graph) := by
  let g := B.id.prod f
  have h := v.map_spec_le t (X := ⊤) (Y := f.fiber.graph) g
    (Hom.map_le.mpr fun x _ => f.fiber.graph_mem x)
  rw [vtop] at h
  rintro ⟨x,y⟩ hxy
  refine Hom.mem_map.mpr ⟨_, Hom.map_le.mp h (Cut.mem_top (x := x)), Prod.ext ?_ ?_⟩
  · have e : B.obj.fst C.obj ∘ₒ g.obj = B.obj.id := rfl
    change ((v.red t).map (B.obj.fst C.obj) ∘ₒ (v.red t).map g.obj) x = x
    rw [← AddFun.map_comp, e, AddFun.map_id]
    rfl
  · have e : B.obj.snd C.obj ∘ₒ g.obj = f.obj := rfl
    change ((v.red t).map (B.obj.snd C.obj) ∘ₒ (v.red t).map g.obj) x = y
    rw [← AddFun.map_comp, e]
    exact Hom.mem_graph.mp hxy

public theorem Good.surjective {ι : Type*} {P : A.Point} {v : ι → A.Place}
    (hp : P.Good v)
    (f : B ⟶ᵦ C) (hf : Surjective f.fiber)
    (h : ∀ i t, 0 < t → Surjective (((v i).red t).map f.obj)) :
    Surjective (P.map f) := by
  have ht : f.fiber.graph ⊔ (0 : B ⟶ᵦ C).fiber.graph = ⊤ := (surjective_iff _).mp hf
  have hr : P.Rigid (B ×ᵦ C) f.fiber.graph (0 : B ⟶ᵦ C).fiber.graph := by
    apply hp
    intro i t ht'
    rw [ht, vtop]
    let e := ((v i).red t).prodIso B.obj C.obj
    have hinv : LeftInverse e.hom.comap e.hom.map := Hom.comap_map_of_injective e.injective
    apply hinv.injective
    rw [Hom.map_sup, Hom.map_top, Iso.range_hom]
    apply top_unique
    rw [← (surjective_iff _).mp (h i t ht')]
    refine sup_le_sup (vgraph (v i) t f) ?_
    simpa using vgraph (v i) t (0 : B ⟶ᵦ C)
  rw [surjective_iff, ← P.map_zero, ← P.map_spec_graph, ← P.map_spec_graph, ← Hom.map_sup,
    ← hr.spec_sup, ht, P.spec_top, Hom.map_top, Iso.range_hom]

end OAI.NumberTheory.BSD.AC.Point
