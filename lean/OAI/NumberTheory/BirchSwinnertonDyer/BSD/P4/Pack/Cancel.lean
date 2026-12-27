module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ThinImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows

/-!
# Cancelling a thin scalar tensor factor

Pack in spectator support: a splitting seen after tensor with a trial
scalar (uniformly as trials vary) exists before tensor, on enlarging
support to include the pool. More generally, all arrow constructions
can be descended, preserving functorial equations. See
[`Trial`](../WX/Trial/Trial.lean) for the geometric applications.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log _root_.CategoryTheory CategoryTheory

namespace Pack

variable {D E F : Type*} [Category* D] [Category* E] [Category* F]
    [Preadditive E] [Preadditive F]

/-- Descend all arrows at the image objects. -/
structure Descends (a : D ⥤ E) (b : D ⥤ F) where
  map {X Y : D} : (a.obj X ⟶ a.obj Y) → (b.obj X ⟶ b.obj Y)
  map_add {X Y} (f g : a.obj X ⟶ a.obj Y) : map (f + g) = map f + map g
  map_comp {X Y Z} (f : a.obj X ⟶ a.obj Y) (g : a.obj Y ⟶ a.obj Z) :
    map (f ≫ g) = map f ≫ map g
  map_nat {X Y} (f : X ⟶ Y) : map (a.map f) = b.map f

namespace Descends
variable {a : D ⥤ E} {b b' : D ⥤ F} (d : Descends a b)

lemma map_id (X) : d.map (𝟙 (a.obj X)) = 𝟙 _ := by
  rw [← a.map_id, d.map_nat, b.map_id]

include d

lemma iso {X Y} (f : X ⟶ Y) (h : IsIso (a.map f)) :
    IsIso (b.map f) :=
  ⟨d.map (inv (a.map f)), by rw [← d.map_nat, ← d.map_comp, IsIso.hom_inv_id, d.map_id],
    by rw [← d.map_nat, ← d.map_comp, IsIso.inv_hom_id, d.map_id]⟩

def pre {a' : D ⥤ E} (e : a ≅ a') : Descends a' b where
  map f := d.map (e.hom.app _ ≫ f ≫ e.inv.app _)
  map_add f g := by simp [Preadditive.add_comp, Preadditive.comp_add, d.map_add]
  map_comp f g := by rw [← d.map_comp]; simp
  map_nat f := by rw [← NatTrans.naturality_assoc]; simp [d.map_nat]

lemma mono {X Y} (f : X ⟶ Y) (h : IsSplitMono (a.map f)) :
    IsSplitMono (b.map f) := by
  obtain ⟨⟨⟨g,hg⟩⟩⟩ := h
  exact ⟨⟨⟨d.map g, by rw [← d.map_nat, ← d.map_comp, hg, d.map_id]⟩⟩⟩

lemma epi {X Y} (f : X ⟶ Y) (h : IsSplitEpi (a.map f)) :
    IsSplitEpi (b.map f) := by
  obtain ⟨⟨⟨g,hg⟩⟩⟩ := h
  exact ⟨⟨⟨d.map g, by rw [← d.map_nat, ← d.map_comp, hg, d.map_id]⟩⟩⟩

def transport (e : b ≅ b') : Descends a b' where
  map f := e.inv.app _ ≫ d.map f ≫ e.hom.app _
  map_add f g := by rw [d.map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_comp f g := by simp [d.map_comp]
  map_nat f := by rw [d.map_nat, e.hom.naturality, Iso.inv_hom_id_app_assoc]

end Descends

variable {R : Type*} [Ring R] {L : Plot R} {I : Type} {b : Budget I}
    {W : I → Window R}
    {s : I → Subring R} {u v : I × ℕ → Subring R} {S T : I → Subring R}
    (h : Side W s u S v T)
    (hr : Ready L W v T)
    (hb : Ordinary b)

def Side.descends {x : VP L (b.comp Prod.fst) u} {X : VP L b S}
    {p : Patches W x X} (hp : Fits x X p) :
    Descends (VP.reindex Prod.fst ⋙ (VP.tensor h.loc).right x)
      ((VP.tensor h.glob).right X) where
  map := hr.map hb (hp.whiskerLeft h _) (hp.whiskerLeft h _)
  map_add _ _ := hr.map_add ..
  map_comp _ _ := hr.map_comp ..
  map_nat f := hr.map_eq hb _ _ _ _ fun i =>
    hp.has_whiskerLeft h hp f _ _ i (Patch.Has.id _)

end Pack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
