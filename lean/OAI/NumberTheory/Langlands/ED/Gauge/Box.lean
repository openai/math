module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.Framed.Constant
public import OAI.NumberTheory.Langlands.ED.Splitting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! # Gauges on external products -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Gauge

open CategoryTheory.Langlands

open ArithmeticIntersections Division
open scoped Ac

variable [Division] {R : Arith}
variable {d d' : Type} [Fintype d] [Fintype d']
variable {A : Diagram d R.B} {A' : Diagram d' R.B} {A'' : Diagram (d ⊕ d') R.B}
variable {X Y Z : R.Bundle}

public lemma op_eq (g : Gauge A X) {W W'} (a : Arrow W W') (x) :
    g.op a = x ↔ R.gen.map (A.map a) ≫ₐ (g.e W').hom = (g.e W).hom ≫ₐ x := by
  rw [eq_comm (a := _ ≫ₐ _), IsoA.hom_seq_eq_iff, op, eq_comm]

variable (g : Gauge A X) (g' : Gauge A' Y)
variable (r : Splitting (tensorBi R.B) Set.univ Set.univ A A' A'')
variable {P : R.G} (i : IsoA (X.gen ⊗ₒ Y.gen) P)

/-- The specified split frames. -/
@[expose] public def box (W : Width d) (V : Width d') : IsoA (R.gen (A'' (W.sum V))) P :=
  (R.gen.iso (r.iso trivial trivial)).trans (((g.e W).tensor (g'.e V)).trans i)

omit [Division] in
lemma paste {C : Ac} {U V P Q P' Q' : C} {x : Mor U V} {y : Mor P Q} {z : Mor P' Q'}
    {f : Mor U P} {f' : Mor V Q} {g : Mor P P'} {g' : Mor Q Q'}
    (hf : x ≫ₐ f' = f ≫ₐ y) (hg : y ≫ₐ g' = g ≫ₐ z) :
    x ≫ₐ f' ≫ₐ g' = (f ≫ₐ g) ≫ₐ z := by
  rw [← Mor.seq_assoc, hf, Mor.seq_assoc, hg, Mor.seq_assoc]

public lemma box_natural {W W' V V'} (a : Arrow W W') (b : Arrow V V')
    (z : Mor P P)
    (h : g.op a ⊗ₐ g'.op b ≫ₐ i.hom = i.hom ≫ₐ z) :
    R.gen.map (A''.map (Division.box a b)) ≫ₐ (g.box g' r i W' V').hom =
      (g.box g' r i W V).hom ≫ₐ z := by
  have h₀ : R.gen.map (A''.map (Division.box a b)) ≫ₐ R.gen.map (r.hom W' V') =
      R.gen.map (r.hom W V) ≫ₐ R.gen.map (A.map a) ⊗ₐ R.gen.map (A'.map b) := by
    rw [← AF.map_seq, r.natural trivial trivial trivial trivial, AF.map_seq]
    exact Mor.pre _ (Arith.Bundle.map_tensor (A W) (A' V) (A W') (A' V') _ _)

  have h₁ : R.gen.map (A.map a) ⊗ₐ R.gen.map (A'.map b) ≫ₐ (g.e W').hom ⊗ₐ (g'.e V').hom =
      (g.e W).hom ⊗ₐ (g'.e V).hom ≫ₐ g.op a ⊗ₐ g'.op b := by
    rw [← tMap_seq, ← tMap_seq,
      (g.op_eq a _).mp rfl, (g'.op_eq b _).mp rfl]
  exact paste h₀ (paste h₁ h)

omit [Division] in
public lemma reframe_gen {U V : R.B} (f : IsoA U V) :
    (Arith.Bundle.form U).reframe (R.gen.iso f) = Arith.Bundle.form V := by
  erw [Arith.Form.reframe_eq_iff, Arith.Bundle.integral_form, Arith.Bundle.integral_form]
  exact ⟨⟨f.hom,rfl⟩,⟨f.inv,rfl⟩⟩

public lemma box_lat (W : Width d) (V : Width d') :
    (Arith.Bundle.form (A'' (W.sum V))).reframe (g.box g' r i W V) =
      ((g.lat W).tensor (g'.lat V)).reframe i := by
  erw [box, lat, lat, Arith.Form.reframe_trans, reframe_gen, Arith.Form.reframe_trans,
    Arith.Form.tensor_reframe, Arith.Bundle.tensor_form]
  rfl

variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]

/-- Transport split frames to a gauge using the extension theorem in the generic
category. The frame here is only required to evaluate correctly at split widths;
no assumption on the two factor gauges separately. -/
public theorem extend_box [Laws] [PencilExtension.{0}]
    (j : IsoA (X.gen ⊗ₒ Y.gen) Z.gen)
    {T : Target R.G} (ht : T.Effective)
    (ha : IsPencil T Set.univ (A''.post R.gen))
    (p : Framed k (d ⊕ d') B) (ρ : B →+* Mor Z.gen Z.gen)
    (hs : ∀ a, ρ (algebraMap k B (algebraMap K0 k a)) = T.scalar a Z.gen)
    (h : ∀ {W W' V V'} (a : Arrow W W') (b : Arrow V V'),
      g.op a ⊗ₐ g'.op b ≫ₐ j.hom = j.hom ≫ₐ ρ (p.eval (Division.box a b))) :
    ∃ f : Gauge A'' Z, f.Reads p ρ ∧
      ∀ W V, f.e (Width.sum W V) = g.box g' r j W V := by
  obtain ⟨u,hu,he⟩ := Framed.extend_constant ρ p ht hs _ ha (g.box g' r j)
    (fun a b => g.box_natural g' r j a b _ (h a b))
  exact ⟨⟨u⟩,fun a => (op_eq ..).mpr (hu a),he⟩

end OAI.NumberTheory.Langlands.ED.Gauge
