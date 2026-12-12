module

public import OAI.NumberTheory.EffectiveVojta.IntermediatePatches
public import OAI.NumberTheory.EffectiveVojta.PresentingProjectiveMaps
public import OAI.NumberTheory.EffectiveVojta.PatchGraphEquations

/-!
# Encoding a projective map using graph equations

Graph equations relate a source patch to patches on a modification.
On those patches, local polynomial tuples on principal opens give the
map. The transition can also be specified by local recipes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

theorem Routes.Valid.rep
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {a : Patch π} {α : K}
    {j : Y ⟶ PSpace ι} {e : Fin n ≃ ι} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) R)
    (hf : f ≫ π = ρ)
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let vs := (Routes.compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt y) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  refine h.eval_subset y hy fun b s hs hb => ?_
  rw [← Scheme.pt.pt_comp, hf]
  exact hs.eval y hb

/-- Each entry uses a patch: arity, graph equations, local tuples. -/
abbrev Via := List (ℕ × List Poly × Recipe)

namespace Via

/-- Meaning: given on patches covering the preimage of the source patch.
Graph equations and tuple recipes literally as in the supplied presentations. -/
def Valid (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π) (α : K)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) (v : Via) : Prop :=
  ∃ L : List (Patch ρ × List Poly × Recipe),
    v = L.map (fun p => (p.1.n, p.2)) ∧
    (∀ p ∈ L, GraphEqs a p.1 f α p.2.1 ∧ LocalLaws p.1 α j e p.2.2) ∧
    (∀ y ∈ f ⁻¹ᵁ a.U, ∃ p ∈ L, y ∈ p.1.U)

def routes (m : ℕ) (v : Via) : Routes :=
  v.map fun p => (Recipe.graph m p.1 p.2.1, p.2.2)

def compile (m : ℕ) (v : Via) : Recipe :=
  Routes.compile m (routes m v)

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec
set_option synthInstance.maxSize 512
open Primrec in
theorem primrec_routes : Primrec₂ routes :=
  .mk (snd.list_map (.mk (pair
    (Recipe.primrec_graph.comp
      (pair (fst.comp fst) (pair (fst.comp snd) ((fst.comp snd).comp snd))))
    ((snd.comp snd).comp snd))))

theorem primrec_compile : Primrec₂ compile :=
  Routes.primrec_compile.comp₂ .left primrec_routes

variable {a : Patch π} {α : K} {e : Fin n ≃ ι} {v : Via}

theorem Valid.routes
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {j : Y ⟶ PSpace ι}
    (h : Valid ρ f a α j e v)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y') :
    Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) (Via.routes a.n v) := by
  obtain ⟨L, rfl, hL, cov⟩ := h
  rw [Via.routes, List.map_map]
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p.1, fun y hy ys => (GraphEqs.eval (hL p hp).1 inj y hy ys).mp, (hL p hp).2⟩
  · intro F _ y hy
    obtain ⟨p, hp, hb⟩ := cov y.support (show f y.support ∈ a.U from
      Scheme.pt.support_pt f y ▸ hy)
    exact ⟨_, List.mem_map_of_mem hp, _, (GraphEqs.eval (hL p hp).1 inj y hy _).mpr ⟨hb, rfl⟩⟩

theorem Valid.eval_id {j : X ⟶ PSpace ι} (h : Valid π (𝟙 X) a α j e v)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := (compile a.n v).eval ((π.pt x).toRingHom α) (a.coord x)
    vs.Nonempty ∧ vs ⊆
      {w | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = w} := by
  have g := (h.routes (fun y y' _ h => by simpa using h)).rep (Category.id_comp π) x
  rw [Scheme.pt.pt_id] at g
  exact g hx

theorem exists_valid [NumberField K] (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (hf : f ≫ π = ρ) {q : Coeff} (hα : q.Represents α)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) :
    ∃ v : Via, Valid ρ f a α j e v := by
  obtain ⟨L, cov⟩ := Patch.exists_cover ρ
  choose E he using fun b => exists_graphEqs a b f hf hα
  choose s hs using fun b : Patch ρ => exists_localLaws b hα j e
  refine ⟨_, L.map (fun b => (b, E b, s b)), rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨he b, hs b⟩
  · intro y _
    obtain ⟨_, hb, hy⟩ := cov y
    exact ⟨_, List.mem_map_of_mem hb, hy⟩

end Via

end OAI.NumberTheory.EffectiveVojta
