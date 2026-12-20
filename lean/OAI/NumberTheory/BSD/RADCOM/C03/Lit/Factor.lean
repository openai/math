module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Glue
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Descend

/-! # Local factorization criteria

Descent from the algebraic closure and gluing. Finite places.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat
open Filter Budget

variable {p : Nat.Primes} {S : Zone (some p)} {h : ℝ}
variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}

/-- Solve simultaneously a finite family of local matrix constraints.
The error terms must commute with descent (e.g. affine) and respect Low. -/
lemma solve_many {X Y : ι → Mold} {Z T : κ → Mold} {c : ι → ℝ} {d : κ → ℝ} {F : NF}
    {err : ∀ j, (∀ i, (X i).Mat (Y i)) → (Z j).Mat (T j)}
    (hs : S.Over F) (hh : 0 ≤ h)
    (shape : ∀ i ∈ s, (X i).Good F ∧ (Y i).Good F ∧ (X i).grade = (Y i).grade)
    (target : ∀ j ∈ t, (Z j).Good F ∧ (T j).Good F ∧ (Z j).grade = (T j).grade)
    (aff : ∀ j ∈ t, ∀ (P : Press F) A, P.down (err j A) ≈ₘ err j (fun i => P.down (A i)))
    (bound : ∀ v ∈ S, ∀ A B, (∀ i ∈ s, Low v (c i - h) (entries (B i - A i))) →
      ∀ j ∈ t, Low v (d j) (entries (err j A - err j B)))
    (exists_sol : ∀ v ∈ S, ∃ A, (∀ i ∈ s, Low v (c i) (entries (A i))) ∧
      ∀ j ∈ t, Low v (d j) (entries (err j A))) :
    ∃ A, (∀ i ∈ s, (A i).Local S (c i)) ∧
      ∀ v ∈ S, ∀ j ∈ t, Low v (d j) (entries (err j A)) := by
  refine glue_forall (P := fun v A => ∀ j ∈ t, Low v (d j) (entries (err j A))) hs hh
    (fun i hi => (shape i hi).1.mono le_top) (fun i hi => (shape i hi).2.1.mono le_top)
    (fun i hi => (shape i hi).2.2) ?_ ?_
  · intro v hv
    obtain ⟨A,low,ok⟩ := exists_sol v hv
    have low' : ∀ᶠ P in Press.system F v,
        ∀ i ∈ s, (P.down (A i)).Local (v.restr F).zone (c i) := by
      rw [eventually_all_finset]
      intro i hi
      obtain ⟨hx,hy,e⟩ := shape i hi
      exact Press.down_local hx hy e (low i hi)
    have ok' : ∀ᶠ P in Press.system F v,
        ∀ j ∈ t, (P.down (err j A)).Local (v.restr F).zone (d j) := by
      rw [eventually_all_finset]
      intro j hj
      obtain ⟨hz,ht,e⟩ := target j hj
      exact Press.down_local hz ht e (ok j hj)
    obtain ⟨P,l,o⟩ := (low'.and ok').exists
    exact ⟨_,l,fun w hw j hj => ((o j hj).congr (aff j hj P A)).low w hw⟩
  · intro v hv A B ok dist j hj
    simpa using ent_sub (ok j hj) (bound v hv A B dist j hj)

lemma solve {X Y : ι → Mold} {Z T : Mold} {c : ι → ℝ} {d : ℝ} {F : NF}
    {err : (∀ i, (X i).Mat (Y i)) → Z.Mat T}
    (hs : S.Over F) (hh : 0 ≤ h)
    (shape : ∀ i ∈ s, (X i).Good F ∧ (Y i).Good F ∧ (X i).grade = (Y i).grade)
    (target : Z.Good F ∧ T.Good F ∧ Z.grade = T.grade)
    (aff : ∀ (P : Press F) A, P.down (err A) ≈ₘ err (fun i => P.down (A i)))
    (bound : ∀ v ∈ S, ∀ A B, (∀ i ∈ s, Low v (c i - h) (entries (B i - A i))) →
      Low v d (entries (err A - err B)))
    (exists_sol : ∀ v ∈ S, ∃ A, (∀ i ∈ s, Low v (c i) (entries (A i))) ∧
      Low v d (entries (err A))) :
    ∃ A, (∀ i ∈ s, (A i).Local S (c i)) ∧
      ∀ v ∈ S, Low v d (entries (err A)) := by
  simpa using solve_many (t := {()}) (err := fun _ => err) (d := fun _ => d) (c := c)
    hs hh shape (fun _ _ => target) (fun _ _ => aff) (by simpa) (by simpa)

variable {X Y : Mold} {Z : ι → Mold} {B : X.Mat Y} {c : ℝ}

lemma sum_same {f g : ι → X.Mat Y} (h : ∀ i ∈ s, f i ≈ₘ g i) :
    ∑ i ∈ s, f i ≈ₘ ∑ i ∈ s, g i := by
  filter_upwards [(eventually_all_finset s).mpr h] with D h
  simpa only [Finset.sum_apply] using Finset.sum_congr rfl h

/-- Factorization through a family on the target side. -/
lemma factor_right {A : ∀ i, (Z i).Mat Y} (hh : 0 ≤ h)
    (ha : ∀ i ∈ s, (A i).Local S c) (hb : B.Local S c)
    (pv : ∀ v ∈ S, ∃ C : ∀ i, X.Mat (Z i), (∀ i ∈ s, Low v 0 (entries (C i))) ∧
      Low v (c-h) (entries (B - ∑ i ∈ s, A i ⊚ₘ C i))) :
    ∃ C : ∀ i, X.Mat (Z i), (∀ i ∈ s, (C i).Local S 0) ∧
      ∀ v ∈ S, Low v (c-h) (entries (B - ∑ i ∈ s, A i ⊚ₘ C i)) := by
  obtain ⟨F,hs,gb,ga⟩ := (S.over_all.eventually.and (hb.toGood.eventually.and
    ((eventually_all_finset s).mpr (fun i hi => (ha i hi).toGood.eventually)))).exists
  refine solve (err := fun C => B - ∑ i ∈ s, A i ⊚ₘ C i) hs hh
    (fun i hi => ⟨gb.src,(ga i hi).src,gb.grade.trans (ga i hi).grade.symm⟩)
    ⟨gb.src,gb.tgt,gb.grade⟩ ?_ ?_ pv
  · intro P C
    rw [map_sub,map_sum]
    exact (P.down_fix gb).sub (sum_same fun i hi => P.down_left (ga i hi) _)
  · intro v hv C C' l
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    apply ent_sum
    intro i hi
    rw [← comp_sub]
    simpa only [← add_sub_assoc, add_zero] using ent_comp ((ha i hi).low v hv) (l i hi) (ha i hi).src

/-- Factorization through a family on the source side. -/
lemma factor_left {A : ∀ i, X.Mat (Z i)} (hh : 0 ≤ h)
    (ha : ∀ i ∈ s, (A i).Local S c) (hb : B.Local S c)
    (pv : ∀ v ∈ S, ∃ C : ∀ i, (Z i).Mat Y, (∀ i ∈ s, Low v 0 (entries (C i))) ∧
      Low v (c-h) (entries (B - ∑ i ∈ s, C i ⊚ₘ A i))) :
    ∃ C : ∀ i, (Z i).Mat Y, (∀ i ∈ s, (C i).Local S 0) ∧
      ∀ v ∈ S, Low v (c-h) (entries (B - ∑ i ∈ s, C i ⊚ₘ A i)) := by
  obtain ⟨F,hs,gb,ga⟩ := (S.over_all.eventually.and (hb.toGood.eventually.and
    ((eventually_all_finset s).mpr (fun i hi => (ha i hi).toGood.eventually)))).exists
  refine solve (err := fun C => B - ∑ i ∈ s, C i ⊚ₘ A i) hs hh
    (fun i hi => ⟨(ga i hi).tgt,gb.tgt,(ga i hi).grade.symm.trans gb.grade⟩)
    ⟨gb.src,gb.tgt,gb.grade⟩ ?_ ?_ pv
  · intro P C
    rw [map_sub,map_sum]
    exact (P.down_fix gb).sub (sum_same fun i hi => P.down_right _ (ga i hi))
  · intro v hv C C' l
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    apply ent_sum
    intro i hi
    rw [← sub_comp]
    simpa only [sub_add_eq_add_sub, zero_add] using ent_comp (l i hi) ((ha i hi).low v hv) (ha i hi).tgt

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat
