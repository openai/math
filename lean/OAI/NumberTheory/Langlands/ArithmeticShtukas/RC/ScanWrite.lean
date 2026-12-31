module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Scanner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Flame
public import OAI.NumberTheory.Langlands.LawModel
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.Law.Pair
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Amplifying recipe arrows under the scanner -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law

@[expose] def bend {C : Ac.{0}} [Tensor C] (X H Y : C) :
    IsoA ((X ⊗ₒ Y) ⊗ₒ H) ((X ⊗ₒ H) ⊗ₒ Y) :=
  (tAssoc ..).trans (((IsoA.refl X).tensor (tBraid ..)).trans (tAssoc ..).symm)

variable {R : Arith} [R.NeutralTensor]

namespace Scanner

open CategoryTheory.Langlands

variable [ModelAPI] (s : Scanner R) (n : ℕ)

theorem scales (X : R.C) :
    ∃ r, ((R.nObj.seq (tLeft X)).seq (s.q n)).Scales r := by
  obtain ⟨E,_,_,_,_,_,j,F,_,sc,h⟩ := (s.real n).model
  refine ⟨len E (F X), (AF.scales_iff_rk ((len E).nonneg _)).mpr ?_⟩
  intro U V f
  have i := congrFun h (Test.one (aid X) f)
  rw [observe,observeBi,observeBi,Test.pair_one,Test.pair_one] at i
  refine i.trans ?_
  change (len E).rk (F.map (aid X) ⊗ₐ j.map f) = _
  rw [F.map_aid]
  exact (sc.one_seq (tLeft_scales _)).rk_mul _


variable {N M : Ac.{0}} {p : Pocket N M}
    {U V : N} {c : p.Card U V} {H : BiAF p.wires.ac p.J R.N}

theorem write {f : Mor (H c.src p.h) (H c.tgt p.h)}
    (h : c.Decodes H f) (X : R.C)
    {K : BiAF p.wires.ac p.J R.C} (e : BiAI (H.post (R.nObj.seq (tLeft X))) K)
    {Y Y' : R.C} {i : IsoA (K c.src p.h) Y} {j : IsoA (K c.tgt p.h) Y'} {g : Mor Y Y'}
    (comm : X ◁ₐ R.nObj.map f ≫ₐ (e.app c.tgt p.h).hom ≫ₐ j.hom =
      (e.app c.src p.h).hom ≫ₐ i.hom ≫ₐ g) :
    c.Writes (K.post (s.q n)) ((s.q n).iso i) ((s.q n).iso j) ((s.q n).map g) := by
  obtain ⟨_,sc⟩ := s.scales n X
  have a := congrArg (s.q n).map comm
  rw [AF.map_seq,AF.map_seq,AF.map_seq,AF.map_seq] at a
  exact h.write sc (e.post (s.q n)) a


variable {w : AF p.wires.ac R.N} {ψ : AF p.J R.N}

omit [ModelAPI] in
private def leftSpec (w : AF p.wires.ac R.N) (ψ : AF p.J R.N) (T : R.C) :
    BiAI (((tensorBi R.N).pre w ψ).post (R.nObj.seq (tLeft T)))
      ((tensorBi R.C).pre ((w.seq R.nObj).seq (tLeft T)) (ψ.seq R.nObj)) where
  app X j := (tAssoc T (R.nObj (w X)) (R.nObj (ψ j))).symm
  natural {X Y j k} f g := by
    change T ◁ₐ (R.nObj.map (w.map f) ⊗ₐ R.nObj.map (ψ.map g)) ≫ₐ (tAssoc ..).inv =
      (tAssoc T _ _).inv ≫ₐ (T ◁ₐ R.nObj.map (w.map f)) ⊗ₐ R.nObj.map (ψ.map g)
    strings

omit [ModelAPI] in
private def rightSpec (w : AF p.wires.ac R.N) (ψ : AF p.J R.N) (T : R.C) :
    BiAI (((tensorBi R.N).pre w ψ).post (R.nObj.seq (tLeft T)))
      ((tensorBi R.C).pre ((w.seq R.nObj).seq (tRight T)) (ψ.seq R.nObj)) :=
  (leftSpec w ψ T).trans ((tensorBi R.C).preAI
    ⟨fun X => tBraid T (R.nObj (w X)),fun f => tBraid_nat _ (R.nObj.map (w.map f))⟩ (.refl _))


theorem writeLeft {g : Mor (ψ p.h ⊗ₒ w c.src) (ψ p.h ⊗ₒ w c.tgt)}
    (h : c.Decodes ((tensorBi R.N).pre w ψ) (turn g)) (X : R.C) :
    c.Writes ((rack (s.q n)).pre ((w.seq R.nObj).seq (tLeft X)) ψ)
      ((s.q n).iso (bend X (R.nObj (ψ p.h)) (R.nObj (w c.src))))
      ((s.q n).iso (bend X (R.nObj (ψ p.h)) (R.nObj (w c.tgt))))
      ((s.q n).map (mount X (R.nObj.map g))) := by
  refine s.write n h X (leftSpec w ψ X) ?_
  have e : R.nObj.map (turn g) =
      turn (D := R.C) (X := R.nObj (ψ p.h)) (Y := R.nObj (w c.src))
        (X' := R.nObj (ψ p.h)) (Y' := R.nObj (w c.tgt)) (R.nObj.map g) := rfl
  rw [e]
  simp only [leftSpec,turn,bend,mount]
  strings

theorem writeRight {f : Mor (w c.src ⊗ₒ ψ p.h) (w c.tgt ⊗ₒ ψ p.h)}
    (h : c.Decodes ((tensorBi R.N).pre w ψ) f) (T : R.C) :
    c.Writes ((rack (s.q n)).pre ((w.seq R.nObj).seq (tRight T)) ψ)
      ((s.q n).iso (bend (R.nObj (w c.src)) (R.nObj (ψ p.h)) T))
      ((s.q n).iso (bend (R.nObj (w c.tgt)) (R.nObj (ψ p.h)) T))
      ((s.q n).map (R.nObj.map f ▷ₐ T)) := by
  refine s.write n h T (rightSpec w ψ T) ?_
  simp [rightSpec,leftSpec,bend,BiAF.iso,tensorBi]
  strings

end Scanner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
