module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crossing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Scalar fiber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

open ArithmeticIntersections

variable {T : Arith} {s : Scalar T}
  {D : Ac.{0}} [Abel D] [Tensor D]
  {g : TFun T.G D}

def lifted (g : TFun T.G D) (s : Scalar T) : Target D where
  scalar a := tScalar (g.mapUnit (T.genT.mapUnit (s a)))
  short := ShortExactA

lemma effective (hs : s.Valid) (g : TFun T.G D) : (lifted g s).Effective := by
  let S (a) : Mor (tUnit T.B) (tUnit T.B) := s a
  have hadd (a b) : S (a+b) = S a + S b := hs.add a b
  have hmul (a b) : S (a*b) = S a ≫ₐ S b := hs.mul a b
  have hone : S 1 = aid _ := hs.one
  change Target.Effective ⟨fun a => tScalar (g.mapUnit (T.genT.mapUnit (S a))), _⟩
  refine ⟨?_, ?_, ?_, fun _ _ _ _ => tScalar_nat .., ⟨{
    cat := D
    j := AF.id _
    bijective := fun _ _ => Function.bijective_id
    short_iff := fun _ _ => .rfl
    retract := fun {_ Y} _ _ _ => ⟨Y, ⟨.refl _⟩⟩
    ext_or_ker := Or.inl fun {_ _ Z} _ _ _ => ⟨Z, ⟨.refl _⟩⟩
  }⟩⟩ <;> simp [hadd, hmul, hone]

variable [Measured D] (hs : s.Valid) (tight : g.toAF.Scales 1)
include tight

lemma preserves (s : Scalar T) : s.target.Preserves (lifted g s) (fiber g) where
  linear a X := by
    let z : Mor (tUnit T.B) (tUnit T.B) := s a
    change g.map (T.genT.map (tScalar z X)) =
      tScalar (g.mapUnit (T.genT.mapUnit z)) (g (T.genT X))
    rw [TFun.map_tScalar, TFun.map_tScalar]
  exact := by
    intro X Y Z i p h
    change ShortExactA (g.map (T.gen.map i)) (g.map (T.gen.map p))
    exact tight.exact ((T.exact (show ShortExactA (T.obj.map i) (T.obj.map p) from h)).of_iso
      _ _ _ (T.genericIso.natural i) (T.genericIso.natural p))

variable [Division] {d : Type} [Fintype d] {A B : Diagram d T.B}
include hs

lemma carries (hA : s.Horizontal A) :
    IsPencil (lifted g s) Set.univ (A.post (fiber g)) :=
  hA.pencil.post (effective hs g) (preserves tight s)

variable [PencilExtension.{0}]

lemma descend_fiber (hA : s.Horizontal A) (hB : s.Horizontal B) {u}
    (hu : (A.post (fiber g)).Natural (B.post (fiber g)) Set.univ u)
    {f} (hf : (fiber g).map f = u 0) :
    ∃ v, A.Natural B Set.univ v ∧ v 0 = f := by
  have a {A : Diagram d T.B} (h : s.Horizontal A) : Runs A (fiber g) :=
    fun W x => (preserves tight s).exact (h.pencil.pencil_sq hs.effective
      (Set.mem_univ W) x trivial trivial)
  have b {A : Diagram d T.B} (h : s.Horizontal A) : Runs A T.obj :=
    fun W x => h.pencil.pencil_sq hs.effective (Set.mem_univ W) x trivial trivial
  obtain ⟨v, hv, e, -⟩ := descend (j := fiber g)
    (fun _ _ _ _ e => T.faithful_gen (tight.faithful_one e))
    T.faithful_obj T.full_obj (a hA) (a hB) (b hA) (b hB) hu hf
  exact ⟨v, hv, e⟩

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
