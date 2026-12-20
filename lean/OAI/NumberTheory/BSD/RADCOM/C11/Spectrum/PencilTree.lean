module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Scalar
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Pencil
import OAI.NumberTheory.BSD.RADCOM.Cat.Box
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Pencil tree for scalar splitting

Using pencils along doubled letters, grade four copies of the scene
base into four line evaluations.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

namespace Scene

open AG

variable (D) (q : I → UQuat)

private abbrev twice (A : S.F) := S.plus A A

private theorem step (p : BVec) (a : Channel I) (L) :
    ∃ f g,
    (D.test q 1).Tight (D.line (L + onlyLine p (signed a false))) (twice (D.line L)) f ∧
    (D.test q 1).Tight (twice (D.line L)) (D.line (L + onlyLine p (signed a true))) g ∧
    ShortExact f g := by
  let M := onlyLine p (signed a true)
  have pen : M.HasPencil := by
    change (onlyLine p (2 • FreeAbelianGroup.of a)).HasPencil
    rw [map_nsmul]
    change (2 • (monoLine _).pull _).HasPencil
    rw [monoLine_of, ← Line.pull_comp]
    exact Curve.hasPencil_pull_theta _ _ _ (by decide)
  have e : L + onlyLine p (signed a false) = L - M := by
    rw [sub_eq_add_neg, show signed a false = -signed a true from rfl, map_neg]
  obtain ⟨_,f,_,g,h⟩ := pen
  have t := (D.good q Form.pd_one.nonneg).pencil
    (D.op.lframe_spec (L-M)) (D.op.lframe_spec _) (D.op.lframe_spec _) f g h
  rw [sub_add_cancel] at t
  rw [e]
  exact ⟨_,_,t⟩

@[expose] public def leaf (B : BiDir) (a : Channel I) (i : Split.Index) : S.F :=
  D.line (B.pureLine (signed a i.1) (signed a i.2))

private theorem tree (B : BiDir) (a : Channel I) :
    (D.test q 1).Tree (twice (twice D.base)) (Finset.univ.val.map (D.leaf B a)) := by
  have g := D.good q Form.pd_one.nonneg
  have law := g.law
  have zero : ∃ f, (D.test q 1).Isom D.base (D.line 0) f :=
    ⟨_, (g.isom_change_line D.op.lframe_zero (D.op.lframe_spec _)).comp law g.isom_zero⟩
  obtain ⟨_,zero⟩ := zero
  have z := zero.plus law zero
  refine .isom (z.plus law z) ?_
  let K := D.leaf B a
  have t (i) : (D.test q 1).Tree (twice (D.line (onlyLine B.p (signed a i))))
      ({K (i,false)} + {K (i,true)}) := by
    obtain ⟨_,_,f,g,h⟩ := D.step q B.r a (onlyLine B.p (signed a i))
    exact .split f g h (.single (D.ok_line _)) (.single (D.ok_line _))
  have enum : (Finset.univ : Finset Split.Index).val =
      ({(false,false)} + {(false,true)}) + ({(true,false)} + {(true,true)}) := by decide
  rw [enum]
  simp only [Multiset.map_add, Multiset.map_singleton]
  obtain ⟨_,_,f,g,h⟩ := D.step q B.p a 0
  rw [zero_add] at f g
  exact .split (f.plus law f) (g.plus law g) (h.plus h) (t false) (t true)

public theorem tree_good [HiddenEI] (h : D.Centered) (B : BiDir) (a : Channel I)
    (X : β.Form (I × Fin 2)) (pd : X.PD)
    (small : ∀ i, (((D.c.phase q).lat (D.leaf B a i)).test X).Small) :
    ((D.c.phase q).latProd (D.leaf B a)).EIGood 0 := by
  have law := D.law q Form.pd_one.nonneg
  have st := law.stable_pair D.ok D.ok
  simp at st
  have amp := st.plus law st
  rw [show Sum.elim (fun _ : Bool => D.base) (fun _ : Bool => D.base) = (fun _ => D.base)
      from funext (by rintro (_|_) <;> rfl)] at amp
  exact (HiddenEI.grade _ (fun _ hx => D.law q hx) ((h q).amp amp).ei (D.tree q B a)).2 X pd small

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
