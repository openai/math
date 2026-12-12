module

public import OAI.NumberTheory.EffectiveVojta.Recipe.Composition
public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

/-!
# Coordinate recipes through intermediate patches

Primitive recursive composition combines local lift data on a source
patch with recipes on the target patches. It applies to height data on
a projective modification and to changes of patch on the same scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

abbrev Routes := List (Recipe × Recipe)

namespace Routes

def compile (n : ℕ) (R : Routes) : Recipe :=
  Recipe.union (R.map fun p => Recipe.comp n p.2 p.1)

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec
set_option synthInstance.maxSize 512 in
open Primrec in
theorem primrec_compile : Primrec₂ compile :=
  .mk (Recipe.primrec_union.comp (snd.list_map (.mk
    (Recipe.primrec_comp.comp (pair (fst.comp fst) (pair (snd.comp snd) (fst.comp snd)))))))

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

def Lift (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)),
      y.support ∈ b.U ∧ ys = b.coord y

/-- Meaning: in each row the first recipe lifts to a certain patch when
it emits, the second is meaningful on that patch. Collectively the first
recipes always emit (on the source patch). -/
structure Valid (f : Y ⟶ X) (a : Patch π) (α : K) (L : Patch ρ → Recipe → Prop)
    (R : Routes) : Prop where
  row : ∀ p ∈ R, ∃ b, Lift f a α b p.1 ∧ L b p.2
  cover : ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∃ p ∈ R, (p.1.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))).Nonempty

variable {f : Y ⟶ X} {a : Patch π} {α : K} {L : Patch ρ → Recipe → Prop} {R : Routes}
variable {F : Type} [Field F]

private theorem eval (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let β := (π.pt (f.pt y)).toRingHom α
    let result := (compile a.n R).eval β (a.coord (f.pt y))
    (∃ b s, L b s ∧ y.support ∈ b.U ∧ s.eval β (b.coord y) ⊆ result) ∧
    (∀ vs ∈ result, ∃ b s, L b s ∧ y.support ∈ b.U ∧ vs ∈ s.eval β (b.coord y)) := by
  intro β
  constructor
  · obtain ⟨p, hp, ys, hr⟩ := h.cover y hy
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨b, p.2, hs, hb, fun _ hv => Recipe.mem_eval_union.mpr
      ⟨_, List.mem_map_of_mem hp, (Recipe.mem_eval_comp (a.length_coord _)).mpr ⟨_, hr, hv⟩⟩⟩
  · intro vs hv
    obtain ⟨r, hr, hv⟩ := Recipe.mem_eval_union.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ys, hr, hv⟩ := (Recipe.mem_eval_comp (a.length_coord _)).mp hv
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨_, _, hs, hb, hv⟩

theorem Valid.eval_exact (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    {Z : Set (List F)}
    (hz : ∀ b s, L b s → y.support ∈ b.U →
      s.eval ((π.pt (f.pt y)).toRingHom α) (b.coord y) = Z) :
    (compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)) = Z := by
  obtain ⟨⟨_, _, hs, hb, sub⟩, out⟩ := eval h y hy
  refine Set.Subset.antisymm (fun vs hv => ?_) (hz _ _ hs hb ▸ sub)
  obtain ⟨_, _, hs, hb, hv⟩ := out vs hv
  exact hz _ _ hs hb ▸ hv

theorem Valid.eval_subset (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    {Z : Set (List F)}
    (hz : ∀ b s, L b s → y.support ∈ b.U →
      let T := s.eval ((π.pt (f.pt y)).toRingHom α) (b.coord y)
      T.Nonempty ∧ T ⊆ Z) :
    let T := (compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    T.Nonempty ∧ T ⊆ Z := by
  obtain ⟨⟨_, _, hs, hb, sub⟩, out⟩ := eval h y hy
  refine ⟨(hz _ _ hs hb).1.mono sub, fun vs hv => ?_⟩
  obtain ⟨_, _, hs, hb, hv⟩ := out vs hv
  exact (hz _ _ hs hb).2 hv

end Routes

/-- Graph equations give literal transition recipes. -/
theorem GraphEqs.eval
    {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {E}
    (h : GraphEqs a b f α E)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y')
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    (ys : List F) :
    ys ∈ (Recipe.graph a.n b.n E).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
      ↔ y.support ∈ b.U ∧ ys = b.coord y := by
  let := (π.pt (f.pt y)).toRingHom.toAlgebra
  have h := h (f.pt y) (Sp.pt_toRingHom _).symm hy
  rw [Recipe.mem_eval_graph (a.length_coord _)]
  constructor
  · rintro ⟨hl, hg⟩
    obtain ⟨y', hy', he, rfl⟩ := (h _ hl).mp hg
    obtain rfl := inj y y' hy he.symm
    exact ⟨hy', rfl⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨b.length_coord y, (h _ (b.length_coord y)).mpr ⟨y, hb, rfl, rfl⟩⟩

end OAI.NumberTheory.EffectiveVojta
