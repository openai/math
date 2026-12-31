module

public import OAI.NumberTheory.Langlands.MapWire

/-!
# Graph formulae
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D) {X Y Z : C}

theorem graphSb_map (f : Mor X Y) :
    F.graphSb (F.map f) = (F.map (lift (aid X) f)).push ⊤ := by
  apply Sb.ext
  rw [F.forall_pair]
  simp [Mor.mem_push, F.map_lift_apply, F.pair_inj]

theorem graphSb_seq (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    F.graphSb (f ≫ₐ g) =
    (F.map (lift fst (snd ≫ₐ snd))).push
      (F.eqSb f fst (snd ≫ₐ fst) ⊓ F.eqSb g (snd ≫ₐ fst) (snd ≫ₐ snd)) := by
  apply Sb.ext
  rw [F.forall_pair]
  intro x z
  rw [Mor.mem_push, F.exists_pair]
  simp_rw [F.exists_pair (X := Y) (Y := Z)]
  simp [F.map_lift_apply, F.pair_inj]

theorem graphSb_add (f g : Mor (F X) (F Y)) :
    F.graphSb (f + g) =
    (F.map (lift fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)))).push
      (F.eqSb f fst (snd ≫ₐ fst) ⊓ F.eqSb g fst (snd ≫ₐ snd)) := by
  apply Sb.ext
  rw [F.forall_pair]
  intro x z
  rw [Mor.mem_push, F.exists_pair]
  simp_rw [F.exists_pair (X := Y) (Y := Y)]
  simp [F.map_lift_apply, F.pair_inj, and_assoc]

theorem graphSb_div {f : Mor (F X) (F Z)} {d : Mor (F Y) (F Z)}
    {q : Mor (F X) (F Y)} {e : Mor (F Z) (F Y)} (h : q ≫ₐ d = f)
    (k : d ≫ₐ e = aid _) :
    F.graphSb q =
      (F.map fst).push
        (F.eqSb f (fst ≫ₐ fst) snd ⊓ F.eqSb d (fst ≫ₐ snd) snd) := by
  subst f
  apply Sb.ext
  rw [F.forall_pair]
  intro x y
  rw [Mor.mem_push, F.exists_pair]
  simp
  constructor
  · rintro rfl; rfl
  · intro a
    have b := congrArg e a
    simpa only [← Mor.seq_apply d e, k, Mor.aid_apply] using b.symm

end OAI.NumberTheory.Langlands.AF
