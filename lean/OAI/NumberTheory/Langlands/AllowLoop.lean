module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowClass
public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.Pivot
public import OAI.NumberTheory.Langlands.ED.Pivoting.WordFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.KEnd
import OAI.NumberTheory.Langlands.Bind

/-! # Allowed gauges -/

@[expose] public section
namespace OAI.NumberTheory.Langlands
open scoped Ac
variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith}

namespace ArithmeticIntersections.Arith.ArrowClass

variable (S : ArrowClass R)

/-- Isomorphism in the allowed category. -/
def Both (X Y : R.Bundle) (i : IsoA X.gen Y.gen) : Prop :=
  S.allows X Y i.hom ∧ S.allows Y X i.inv

variable {S} {X Y Z : R.Bundle}

lemma Both.trans {i j} (h : S.Both X Y i) (k : S.Both Y Z j) :
    S.Both X Z (i.trans j) :=
  ⟨S.seq h.1 k.1, S.seq k.2 h.2⟩

lemma Both.symm {i} (h : S.Both X Y i) : S.Both Y X i.symm := ⟨h.2,h.1⟩

lemma Both.tensor {V : R.Bundle} {i j} (h : S.Both X Y i) (k : S.Both Z V j) :
    S.Both (X.tensor Z) (Y.tensor V) (i.tensor j) :=
  ⟨S.tensor h.1 k.1, S.tensor h.2 k.2⟩

end ArithmeticIntersections.Arith.ArrowClass

namespace ED.Gauge

open ArithmeticIntersections

variable [Division] {d : Type} [Fintype d] {A : Diagram d R.B} {X : R.Bundle}

/-- Isomorphisms in the allowed category. -/
def Allowed (g : Gauge A X) (S : Arith.ArrowClass R) : Prop :=
  ∀ W, S.Both (A W) X (g.e W)

end ED.Gauge
end OAI.NumberTheory.Langlands
end

/-! # Existence over the loop algebra -/

namespace OAI.NumberTheory.Langlands.ED.Pivoting
open Division FundamentalCurve
open scoped Ac

variable [Division] [Laws] {d : Type} [Fintype d] {C : Ac.{0}} {A : Diagram d C}
variable (p : Pivoting A) {k : Type} [Field k] [Algebra K0 k]
variable (s : k → (X : C) → Mor X X) [KAction s]

open scoped IsMulCommutative in
public theorem loop_algebra (hid : ∀ W, A.map (Division.id W) = aid (A W))
    (hadd : ∀ {W V} (a b : Arrow W V), A.map (a+b) = A.map a + A.map b)
    (hs : ∀ a : K0, s (algebraMap K0 k a) (A 0) = A.map (a • Division.id 0)) :
    ∃ (B : CommAlgCat.{0} k) (ρ : B →ₐ[k] KEnd s (A 0)) (x : Framed k d B),
      Function.Injective ρ ∧
      ρ.range = Algebra.adjoin k {a | p.Word (KEnd.hom a)} ∧
      (∀ {W V} (a : Arrow W V), KEnd.hom (ρ (x.eval a)) = p.cal (A.map a)) ∧
      ∃ z : B, KEnd.hom (ρ z) = p.z 0 ∧
        ∀ W u, IsUnit (x.eval (sqS W u) + z * x.eval (sqT W u)) := by
  let R := Algebra.adjoin k {a : KEnd s (A 0) | p.Word (KEnd.hom a)}
  have : IsMulCommutative R :=
    Algebra.isMulCommutative_adjoin k fun _ ha _ hb _ => KEnd.ext (p.loop_comm hb ha)
  let f := KEnd.hom.toRingHom.comp R.val.toRingHom
  have hi : Function.Injective f := KEnd.hom.injective.comp Subtype.val_injective
  have hr : ∀ g, p.Word g → g ∈ Set.range f := by
    intro g hg
    have hm : p.Word (KEnd.hom (KEnd.hom (s := s) |>.symm g)) := by simpa
    exact ⟨⟨_, Algebra.subset_adjoin hm⟩, KEnd.hom.apply_symm_apply _⟩
  obtain ⟨x,h⟩ := p.exists_framed (k := k) hid hadd f hi hs hr
  exact ⟨.of k R, R.val, x, Subtype.val_injective, R.range_val, h⟩

end OAI.NumberTheory.Langlands.ED.Pivoting

/-! # Frame generation with allowed pivots -/

namespace OAI.NumberTheory.Langlands.ED.Pivoting

open Division ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Division] {d : Type} [Fintype d] {R : Arith}
  {A : Diagram d R.B} {X : R.Bundle}
variable (p : Pivoting (A.post R.gen)) {S : Arith.ArrowClass R}
variable {k : Type} [Field k] [Algebra K0 k] (s : k →+* R.k)

public theorem allow_loop [Laws]
    (hid : ∀ W, A.map (Division.id W) = aid (A W))
    (hadd : ∀ {W V} (a b : Arrow W V), A.map (a+b) = A.map a + A.map b)
    (hs : ∀ a : K0, R.genericScalar s (algebraMap K0 k a) _ =
      R.gen.map (A.map (a • Division.id 0)))
    (hz : ∀ W, S.allows (A W) (A W) (p.z W))
    (hp : ∀ W x, S.allows (A (W + twice x)) (A W) (p.step W x).inv)
    {i} (hi : S.Both (A 0) X i) :
    ∃ (g : Gauge A X) (B : CommAlgCat.{0} k) (ρ : B →ₐ[k] R.End s X.gen) (x : Framed k d B),
      g.e 0 = i ∧ g.Allowed S ∧ g.Reads x (fun b => KEnd.hom (ρ b)) ∧
      Function.Injective ρ ∧ (∀ b, S.allows X X (KEnd.hom (ρ b))) ∧
      ∃ z : B, KEnd.hom (ρ z) = i.inv ≫ₐ p.z 0 ≫ₐ i.hom ∧
        ∀ W u, IsUnit (x.eval (sqS W u) + z * x.eval (sqT W u)) := by
  have hw {W V} {f : Mor ((A.post R.gen) W) ((A.post R.gen) V)}
      (hf : p.Word f) : S.allows (A W) (A V) f := by
    induction hf with
    | id => exact S.integral (Arith.Bundle.integral_aid _)
    | arrow => exact S.allows_map _ _ _
    | z => exact hz _
    | back => exact hp ..
    | add _ _ h k => exact S.add h k
    | seq _ _ h k => exact S.seq h k
  obtain ⟨B,ρ,x,hin,hran,he,z,heq,hun⟩ := p.loop_algebra (R.genericScalar s)
    (fun W => by dsimp only [Diagram.post]; rw [hid, AF.map_aid])
    (fun a b => by dsimp only [Diagram.post]; rw [hadd, AF.map_add]) hs
  let g : Gauge A X := ⟨fun W => (p.path W).trans i⟩
  let c := KEnd.conj (R.genericScalar s) i
  refine ⟨g,B, c.toAlgHom.comp ρ, x, ?_, ?_, ?_, c.injective.comp hin, ?_, z, ?_, hun⟩
  · simp [g,p.path_zero]
  · exact fun W => Arith.ArrowClass.Both.trans
      ⟨hw (p.path_word W).1, hw (p.path_word W).2⟩ hi
  · intro W V a
    change _ = i.inv ≫ₐ KEnd.hom (ρ _) ≫ₐ i.hom
    rw [he]
    simp only [Gauge.op,g,cal,IsoA.trans_hom,IsoA.trans_inv,Mor.seq_assoc]
    rfl
  · intro b
    suffices S.allows (A 0) (A 0) (KEnd.hom (ρ b)) from S.seq hi.2 (S.seq this hi.1)
    have h : ρ b ∈ ρ.range := ⟨_,rfl⟩
    rw [hran] at h
    generalize ρ b = a at *
    induction h using Algebra.adjoin_induction with
    | mem _ h => exact hw h
    | algebraMap => exact S.integral ⟨_, Arith.Bundle.map_scalar ..⟩
    | add _ _ _ _ h k => rw [map_add]; exact S.add h k
    | mul _ _ _ _ h k => exact S.seq k h
  · change i.inv ≫ₐ KEnd.hom (ρ z) ≫ₐ i.hom = _
    rw [heq]

end OAI.NumberTheory.Langlands.ED.Pivoting
