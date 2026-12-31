module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cradle
public import OAI.NumberTheory.Langlands.CoatFold

/-!
# Sums of dish settings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Boat

variable (q : Boat) (w : Height)

variable {ι : Type} [Fintype ι]

section

variable (X : ι → q.N)

abbrev stack₀ := cradle q.U (fun _ => q.pos) (fun j => q.bare (X j))

abbrev stack : BiproData X :=
  q.inD.toAF.mapBipro (q.stack₀ X)

abbrev bedD : BiproData (fun j => q.dv w (X j)) :=
  (q.D.eye w).eval.mapBipro (q.stack X)

abbrev bedA (i : q.I) : BiproData (fun j => q.av w (X j) i) :=
  (q.A.eye w).eval.mapBipro ((q.inA i).mapBipro (q.stack₀ X))

abbrev bedE : BiproData (fun j => q.ev w (X j)) :=
  (q.E.eye w).eval.mapBipro (q.inE.toAF.mapBipro (q.stack₀ X))

end

variable {q w}

structure Pier (x : ι → q.Dish w) where
  d : BiproData (fun j => (x j).d)
  a (i) : BiproData (fun j => (x j).a i)

namespace Pier

variable {x : ι → q.Dish w} (p : Pier x)

@[instance_reducible]
def gather : q.Dish w where
  X := (q.stack (fun j => (x j).X)).obj
  d := p.d.obj
  chartD := bundle (q.bedD w (fun j => (x j).X)) p.d (fun j => (x j).chartD)
  a i := (p.a i).obj
  chartA i := bundle (q.bedA w (fun j => (x j).X) i) (p.a i) (fun j => (x j).chartA i)

abbrev bp (_p : Pier x) := q.bedE w (fun j => (x j).X)

lemma projD (j : ι) :
    p.gather.ReadsD (x j) (p.d.proj j) (p.bp.proj j) :=
  ⟨_, (q.link ((q.stack₀ (fun k => (x k).X)).proj j)).seesD w,
    bundle_proj (q.bedD w (fun k => (x k).X)) p.d
      (fun k => (x k).chartD) j⟩

lemma inclD (j : ι) :
    (x j).ReadsD p.gather (p.d.incl j) (p.bp.incl j) :=
  ⟨_, (q.link ((q.stack₀ (fun k => (x k).X)).incl j)).seesD w,
    bundle_incl (q.bedD w (fun k => (x k).X)) p.d
      (fun k => (x k).chartD) j⟩

lemma projA (j : ι) :
    p.gather.ReadsA (x j) (fun i => (p.a i).proj j) (p.bp.proj j) :=
  ⟨_, (q.link ((q.stack₀ (fun k => (x k).X)).proj j)).seesA w,
    fun i => bundle_proj (q.bedA w (fun k => (x k).X) i) (p.a i)
      (fun k => (x k).chartA i) j⟩

lemma inclA (j : ι) :
    (x j).ReadsA p.gather (fun i => (p.a i).incl j) (p.bp.incl j) :=
  ⟨_, (q.link ((q.stack₀ (fun k => (x k).X)).incl j)).seesA w,
    fun i => bundle_incl (q.bedA w (fun k => (x k).X) i) (p.a i)
      (fun k => (x k).chartA i) j⟩

omit [Wires.ExtensionKit] in
private lemma expand {C : Ac.{0}} {κ : Type} [Fintype κ] {X : ι → C} {Y : κ → C}
    (a : BiproData X) (b : BiproData Y) (f : Mor a.obj b.obj) :
    f = ∑ k, ∑ j, a.proj j ≫ₐ (a.incl j ≫ₐ f ≫ₐ b.proj k) ≫ₐ b.incl k :=
  (a.blockMap_eq b f _ (fun _ _ => rfl)).symm.trans (a.blockMap_sum b _)

variable {κ : Type} [Fintype κ] {y : κ → q.Dish w} (r : Pier y)

lemma cellD {f : p.gather.DH r.gather} {g : p.gather.EH r.gather}
    (h : ∀ j k, (x j).ReadsD (y k)
      (p.d.incl j ≫ₐ f ≫ₐ r.d.proj k)
      (p.bp.incl j ≫ₐ g ≫ₐ r.bp.proj k)) :
    p.gather.ReadsD r.gather f g := by
  rw [expand p.d r.d f, expand p.bp r.bp g]
  exact Dish.readsD_sum _ fun k => Dish.readsD_sum _ fun j =>
    (p.projD j).seq ((h j k).seq (r.inclD k))

lemma cellA {f : p.gather.AH r.gather} {g : p.gather.EH r.gather}
    (h : ∀ j k, (x j).ReadsA (y k)
      (fun i => (p.a i).incl j ≫ₐ f i ≫ₐ (r.a i).proj k)
      (p.bp.incl j ≫ₐ g ≫ₐ r.bp.proj k)) :
    p.gather.ReadsA r.gather f g := by
  rw [funext (fun i => expand (p.a i) (r.a i) (f i)), expand p.bp r.bp g]
  exact Dish.readsA_sum _ fun k => Dish.readsA_sum _ fun j =>
    (p.projA j).seq ((h j k).seq (r.inclA k))

end Pier

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
