module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rain.Dry
public import OAI.NumberTheory.Langlands.AG.GD.Descent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Space _root_.CategoryTheory LatticeModifications.Rain

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {J : GD Z}
  {g : X ⟶ Y} {f : Z ⟶ Y} (p : ℕ)

private lemma dryLift {u : Z ⟶ X} (hx : Dry p X)
    (lift : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), FLocal A fun φ =>
      ∃ z, u.app z = X.map φ x) : FpqcSurj u := by
  intro A x
  refine (hx x).bind ?_
  rintro B φ ⟨C,hC,y,ψ,e⟩
  exact ((lift y).base ψ).mono fun ρ ⟨z,ez⟩ => ⟨z,by rw [ez,X.map_comp,e,X.map_comp]⟩

lemma portal [Fact p.Prime] [CharP k p] [PerfectRing k p] [ChartedAPI k]
    {F : J.Map H f} {D : G.Map H g} {u : Z ⟶ X}
    (hx : Charted X) (ha : Charted G.arr) (hz : Dry p Z) (over : u ≫ g = f)
    (lift : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), FLocal A fun φ =>
      ∃ z, u.app z = X.map φ x)
    (edge : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : Z A} {a}, G.Edge a (u.app x) (u.app y) →
      ∃ b, J.Edge b x y ∧ F.arr.app b = D.arr.app a) :
    Gate u F D := by
  refine ⟨over,dryLift p (dryChart p hx) lift, ?_⟩
  intro A x y a e
  let v := pb.fst G.src u ≫ G.tgt
  let w : (pb v u) A := ⟨(⟨(a,x),e.src⟩,y),e.tgt⟩
  have hw := dryPB p hx v u (dryPB p hx _ _ (dryChart p ha) hz) hz w
  refine hw.mono ?_
  rintro B φ ⟨C,hC,t,ψ,eq⟩
  let x' := t.1.1.1.2
  let y' := t.1.2
  let a' := t.1.1.1.1
  have d : G.Edge a' (u.app x') (u.app y') := ⟨t.1.1.2,t.2⟩
  obtain ⟨b,hb,eb⟩ := edge d
  have ex : Z.map ψ x' = Z.map φ x := congrArg (fun w => w.1.1.1.2) eq
  have ey : Z.map ψ y' = Z.map φ y := congrArg (fun w => w.1.2) eq
  have ea : G.arr.map ψ a' = G.arr.map φ a := congrArg (fun w => w.1.1.1.1) eq
  rw [← ex,← ey,← ea]
  exact ⟨_,hb.map ψ,by rw [F.arr.naturality,D.arr.naturality,eb]⟩

end OAI.NumberTheory.Langlands.AG.GD
