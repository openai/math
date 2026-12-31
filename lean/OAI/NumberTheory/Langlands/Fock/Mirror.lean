module

public import OAI.NumberTheory.Langlands.Fock.Palette.Print
public import OAI.NumberTheory.Langlands.DG.TouchControl

/-!
# Mirror hypothesis on an active category

We see active generators through a display. The Touch uses selected
wires (basic steps); other wires are not needed during the rigidity
argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG _root_.CategoryTheory

variable {V : Type} {wire : V → V → Type} {B D : DGCat.{0}}

namespace Palette

/-- Which wires to use as generating steps, plus designated identity wires. -/
structure Steps (b : Palette wire B) where
  edge : V → V → Type
  wireOf : ∀ {i j}, edge i j → wire i j
  loop (i) : wire i i
  arr_loop (i) : b.arr (loop i) = 𝟙 _

-- The touch needs an identity loop as well; not a constraint
-- on naturality or vertex lift.

variable {b : Palette wire B}

abbrev Steps.arr (t : Steps b) {i j} (f : t.edge i j) := b.arr (t.wireOf f)

/-- An isomorphism of enhanced values at vertices need see only
the basic steps; we extend the graph to make it reflexive. -/
inductive Steps.Link (t : Steps b) : V → V → Type
  | path {i j} : t.edge i j → Link t i j
  | id (i) : Link t i i

@[instance_reducible]
def Steps.run (t : Steps b) : ∀ {i j}, t.Link i j → (b.obj i ⟶ b.obj j)
  | _, _, .path f => t.arr f
  | _, _, .id _ => 𝟙 _

@[instance_reducible]
def Steps.touch (t : Steps b) : Touch B.bar :=
  Touch.ofGraph b.obj t.Link t.run (.id ·) (fun _ => rfl)

/-- Enhanced functors to `D` in a class are controlled on steps. -/
structure Tested (t : Steps b) (good : Enh B D → Prop) : Prop where
  noNeg {F G} : good F → good G → (B ⇉ D).NoNeg F G
  inj {F G} (h : good F) (k : good G) (α β : F ⟶ G) :
    (∀ i, atV α (b.obj i) = atV β (b.obj i)) → α = β
  lift {F G} (h : good F) (k : good G)
    (u : ∀ i, F.h.obj (b.obj i) ⟶ G.h.obj (b.obj i))
    (nat : ∀ {i j} (a : t.edge i j), F.h.map (t.arr a) ≫ u j = u i ≫ G.h.map (t.arr a)) :
    ∃ α : F ⟶ G, ∀ i, atV α (b.obj i) = u i

end Palette

/-- Classes control the interaction of active functors with the display.
Beams upstairs = gentle; downstairs = lit functors. -/
structure Mirror (b : Palette wire B) (π : Enh B D) where
  steps : b.Steps
  gentle : Enh B B → Prop
  lit : Enh B D → Prop
  gentle_iso {F G} : gentle F → (F ≅ G) → gentle G
  gentle_id : gentle B.eta
  gentle_comp {F G} : gentle F → gentle G → gentle (F.comp G)
  down {F} : gentle F → lit (π.comp F)
  reflects : π.h.ReflectsIsomorphisms
  faithful {F G} (h : gentle F) (k : gentle G) (i j) :
    Function.Injective (fun f : F.ob (b.obj i) ⟶ G.ob (b.obj j) => π.h.map f)
  test_up : Palette.Tested steps gentle
  test_down : Palette.Tested steps lit
  /-- Lift on vertices. Note we do *not* require compatibility with `G`
  after the lift. -/
  lift {G} (h : lit G) (v : V → V)
    (w : ∀ {i j}, steps.edge i j → (b.obj (v i) ⟶ b.obj (v j)))
    (d : ∀ i, G.h.obj (b.obj i) ≅ π.h.obj (b.obj (v i)))
    (nat : ∀ {i j} (a : steps.edge i j),
      G.h.map (steps.arr a) ≫ (d j).hom = (d i).hom ≫ π.h.map (w a)) :
    ∃ F, gentle F ∧ ∃ u : ∀ i, F.h.obj (b.obj i) ≅ b.obj (v i),
      ∀ {i j} (a : steps.edge i j),
        F.h.map (steps.arr a) ≫ (u j).hom = (u i).hom ≫ w a

namespace Palette.Tested

variable {b : Palette wire B} {t : b.Steps} {good : Enh B D → Prop}
    (h : Tested t good) {F G} (f : good F) (g : good G)

include h f g

theorem lift_iso (u : ∀ i, F.h.obj (b.obj i) ≅ G.h.obj (b.obj i))
    (nat : ∀ {i j} (a : t.edge i j),
      F.h.map (t.arr a) ≫ (u j).hom = (u i).hom ≫ G.h.map (t.arr a)) :
    ∃ e : F ≅ G, ∀ i, atV e.hom (b.obj i) = (u i).hom := by
  obtain ⟨α,k⟩ := h.lift f g (fun i => (u i).hom) nat
  obtain ⟨β,l⟩ := h.lift g f (fun i => (u i).inv) (fun {i j} a => by
    apply (cancel_epi (u i).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← nat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  refine ⟨⟨α,β,h.inj f f _ _ ?_,h.inj g g _ _ ?_⟩, k⟩
  · intro i
    rw [atV_comp, atV_id, k, l]
    exact (u i).hom_inv_id
  · intro i
    rw [atV_comp, atV_id, k, l]
    exact (u i).inv_hom_id

theorem tight : t.touch.Tight F G := by
  refine ⟨⟨h.inj f g, ?_⟩, h.noNeg f g⟩
  intro e l p
  obtain ⟨u,k⟩ := h.lift_iso f g (fun i => (l i).iso)
    (fun a => (l _).naturality (l _) (p (.path a)))
  exact ⟨cord u.hom, (Cord.isIso_iff u.hom).mp u.isIso_hom, fun i =>
    (Cord.congr (k i)).trans (l i).iso_cord⟩

end Palette.Tested
end OAI.NumberTheory.Langlands.Fock
