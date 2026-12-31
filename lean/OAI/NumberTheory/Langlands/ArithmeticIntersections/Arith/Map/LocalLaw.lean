module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalBounded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.AtLShift
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.Probability.Langlands.CappedBasic

/-!
# Transport of singular measures at places

First integral arrows, then shift target (cost of shift maps
and their inverses is preserved; no requirement on central parameters).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open Probability.Langlands

open scoped Ac

variable {R S : Arith} (m : Map R S)
  {v : R.Place} {w : S.Place} (h : m.place v = w)

variable [v.Central] [w.Central] [EvalMPAPI] (e : w.Eval)

omit [v.Central] [w.Central] in
theorem eval_precomp : (m.eval v w e).length = e.length.precomp (m.onTors_exact h) :=
  Length.ext (fun X => m.eval_len h e (v.forget X))

variable [LocalSingAPI R] [LocalSingAPI S]

private theorem integral {X Y : v.L} {f : Mor X Y} (hf : v.HasBound f 0) (t : ℝ) :
    v.singCall (m.eval v w e) f t = w.singCall e ((m.onL h).map f) t := by
  obtain ⟨g, hg⟩ := hf
  have hg : (bd _).map g = v.bounded.map f := by simpa using hg
  let g' := (m.formalIso h X).inv ≫ₐ (m.localExact h).fb.map g ≫ₐ (m.formalIso h Y).hom
  have hg' : (bd _).map g' = w.bounded.map ((m.onL h).map f) := by
    dsimp only [g']
    rw [AF.map_seq, AF.map_seq, ← (m.localExact h).bmap_bd, hg]
    rfl
  rw [v.singCall_win_eq _ _ 0 g (by simpa), w.singCall_win_eq _ _ 0 g' (by simpa)]
  dsimp only [g']
  rw [m.eval_precomp h, Length.precomp_rk, AF.map_seq, AF.map_seq,
    Length.rk_epic_seq _ ((win _).map_isIso (m.formalIso h X).inv_isIso).epic,
    Length.rk_seq_monic _ _ ((win _).map_isIso (m.formalIso h Y).hom_isIso).monic]
  rfl

theorem onL_singCall {X Y : v.L} (f : Mor X Y) (t : ℝ) :
    v.singCall (m.eval v w e) f t = w.singCall e ((m.onL h).map f) t := by
  obtain ⟨a, ha⟩ := v.exists_hasBound f
  let i : IsoA Y _ := v.atLShift Y a
  let j := (m.onL h).iso i
  have x : v.HasBound i.hom (-a) := v.hasBound_atLShift_hom ..
  have y : v.HasBound i.inv (- -a) := (v.hasBound_atLShift_inv ..).mono (by simp)
  have x' : w.HasBound j.hom (-a) := (m.onL_hasBound h ..).mpr x
  have y' : w.HasBound j.inv (- -a) := (m.onL_hasBound h ..).mpr y
  rw [← add_sub_cancel_right t (-a), ← v.singCall_iso _ f i x y,
    ← w.singCall_iso _ _ j x' y', integral m h e ((ha.seq x).mono (by simp)), AF.map_seq]
  rfl

omit [EvalMPAPI] [LocalSingAPI S] in
private theorem capped (e : v.Eval) {X Y : v.L} (f : Mor X Y) :
    Capped (v.singLaw e f) :=
  ⟨by infer_instance,
    let ⟨_, ha⟩ := v.exists_hasBound f
    ⟨_, v.singLaw_ceiling _ ha⟩⟩

theorem onL_singLaw {X Y : v.L} (f : Mor X Y) :
    v.singLaw (m.eval v w e) f = w.singLaw e ((m.onL h).map f) :=
  (capped _ _).ext (capped _ _) (m.onL_singCall h e f)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
