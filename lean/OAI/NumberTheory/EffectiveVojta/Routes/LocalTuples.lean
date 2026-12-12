module

public import OAI.NumberTheory.EffectiveVojta.ChartTransitions
public import OAI.NumberTheory.EffectiveVojta.ProjectiveHeights
public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation

/-!
# Local tuples on a cover

Each frame law holds on a principal open in one patch and comes with a transition or
lift to that patch. The laws only need to cover the scheme collectively. The proofs
follow those in `HeightEncoding` and `HomogeneousContactEncoding`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta.Routes

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

/-- In each row: exact lift recipe to a patch, and a single local tuple there.
Collectively the tuples cover the preimage of the portal. -/
def Scattered (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π) (α : K)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) (R : Routes) : Prop :=
  ∃ L : List (Patch ρ × Recipe × LocalLaw n),
    R = L.map (fun p => (p.2.1, [p.2.2.clause])) ∧
    (∀ p ∈ L, Exact f a α p.1 p.2.1 ∧ p.2.2.Good p.1 α j e) ∧
    (∀ y ∈ f ⁻¹ᵁ a.U, ∃ p ∈ L, y ∈ p.2.2.domain p.1 α)

variable {f : Y ⟶ X} {a : Patch π} {α : K} {R : Routes}

private theorem Scattered.rep {ρ : Y ⟶ Sp K} {j : Y ⟶ PSpace ι} {e : Fin n ≃ ι}
    (h : Scattered ρ f a α j e R)
    (hf : f ≫ π = ρ)
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let vs := (R.compile a.n).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt y) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  obtain ⟨L, rfl, good, cov⟩ := h
  simp only [compile, List.map_map, Function.comp_def]
  constructor
  · obtain ⟨p, hp, hd⟩ := cov y.support (show f y.support ∈ a.U from
      Scheme.pt.support_pt f y ▸ hy)
    obtain ⟨v, hv⟩ := ((good p hp).2.eval y hd.1).1 hd
    refine ⟨v, Recipe.mem_eval_union.mpr ⟨_, List.mem_map_of_mem hp,
      (Recipe.mem_eval_comp (a.length_coord _)).mpr
        ⟨_, ((good p hp).1 y hy _).mpr ⟨hd.1, rfl⟩, _, List.mem_singleton_self _, ?_⟩⟩⟩
    rw [← Scheme.pt.pt_comp, hf]
    exact hv
  · intro v hv
    obtain ⟨_, hr, hv⟩ := Recipe.mem_eval_union.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ys, hl, c, hc, hv⟩ := (Recipe.mem_eval_comp (a.length_coord _)).mp hv
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨hy, rfl⟩ := ((good p hp).1 y hy _).mp hl
    rw [← Scheme.pt.pt_comp, hf] at hv
    exact ((good p hp).2.eval y hy).2 hv

/-- For generating systems (height presentation). -/
theorem Scattered.realizes {ρ : Y ⟶ Sp K} {G : Generator Y}
    (h : Scattered ρ f a α G.map (Equiv.refl _) R) (hf : f ≫ π = ρ) :
    G.Realizes f a α (R.compile a.n) := by
  intro F _ _ y hπ hx
  have hv := h.rep hf y hx
  rw [hπ, Sp.toRingHom_pt] at hv
  refine ⟨hv.1, fun v h => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hv.2 h
  exact (G.defines y u).mp hu

/-- For an embedding (homogeneous-contact presentation). -/
theorem Scattered.presented {e : ProjectiveEmbedding π}
    (h : Scattered π (𝟙 X) a α e.j e.index R) :
    e.Presented α a (R.compile a.n) := by
  intro F _ x hx
  have hx' := h.rep (Category.id_comp π) x
  rw [Scheme.pt.pt_id] at hx'
  exact ⟨(hx' hx).1, fun _ hw => (hx' hx).2 hw⟩

end OAI.NumberTheory.EffectiveVojta.Routes
