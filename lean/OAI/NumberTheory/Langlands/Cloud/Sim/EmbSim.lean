module

public import OAI.NumberTheory.Langlands.Cloud.Emb
public import OAI.NumberTheory.Langlands.Wires.Sim
public import OAI.NumberTheory.Langlands.ActiveShoes

/-!
# Embeddings via simulations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable (A B : Cloud)

/-- Simulate using pairs of arrows in a core, with denominators. -/
structure Sim (F : TFun A.N B.N) extends A.W.Sim B.W (fun X => F X) 1 where
  wire {X Y : A.N} (f : Mor X Y) : Val (A.W.wire.map f) (B.W.wire.map (F.map f))
  wr {X Y : A.N} {f : A.W.Mat X Y} {g}
      (h : Val f g) (Z : A.N) :
      ∃ z, Val (A.R.active.wr f Z) z ∧
        B.R.active.wr g (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom =
        B.W.wire.map (F.mul X Z).hom ≫ₐ z

namespace Sim

open CategoryTheory.Langlands

variable {A B}
variable {F : TFun A.N B.N} (q : Sim A B F)

theorem weakClears : Shoes.Clears (fun {X Y} (f : A.W.Mat X Y) => ∃ g, q.Val f g) := by
  intro X Y f
  obtain ⟨a,b,c,h,p,r⟩ := q.clears f
  exact ⟨a,h,⟨b,p⟩,⟨c,r⟩⟩

@[instance_reducible] def emb : A.Emb B where
  F := F
  mat := q.toSim.shoes.send
  mat_wire f := q.toSim.sent (q.wire f)
  mat_seq := q.toSim.shoes.send_seq
  mat_add := q.toSim.shoes.send_add
  mat_rk f d := (q.toSim.crk_send f d).trans (mul_one _)
  wr_square f Z := by
    refine Shoes.square q.weakClears
      (q.toSim.shoes.comp ((B.R.active.wrShoes (F Z)).reindex fun X => F X))
      ((A.R.active.wrShoes Z).comp (q.toSim.shoes.reindex fun X => X ⊗ₒ Z))
      (fun X => B.W.wire.map (F.mul X Z).hom) ?_ f
    rintro X Y x ⟨y,h⟩
    obtain ⟨z,hz,e⟩ := q.wr h Z
    simp only [Shoes.comp, Shoes.reindex, Active.wrShoes]
    rw [q.toSim.sent h, q.toSim.sent hz, e]

theorem mat {X Y : A.N} {f : A.W.Mat X Y} {g} (h : q.Val f g) :
    q.emb.mat f = g := q.toSim.sent h

theorem move (a : A.S.Move) (b : B.S.Move)
    (h : ∀ ⦃X Y⦄ (f : A.W.Mat X Y) g, q.Val f g →
      q.Val (A.R.stored.move a f) (B.R.stored.move b g)) :
    q.emb.Move a b := by
  intro X Y f
  refine Shoes.same q.weakClears
    ((A.R.stored.moveShoes a).comp q.toSim.shoes)
    (q.toSim.shoes.comp ((B.R.stored.moveShoes b).reindex fun X => F X))
    ?_ f
  rintro U V x ⟨y,hx⟩
  simp only [Shoes.comp, Shoes.reindex, Stored.moveShoes]
  rw [q.toSim.sent hx, q.toSim.sent (h x y hx)]

end Sim
end OAI.NumberTheory.Langlands.Cloud
