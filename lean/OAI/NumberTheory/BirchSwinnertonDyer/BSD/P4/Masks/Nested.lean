module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Mixed mask comparison on a slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open _root_.CategoryTheory CategoryTheory Limits Subobject P3.Jets SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] {P : ProCompletion C}
variable {T : Theatre P} {Z : Sector}
variable {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]

def mix (p : Set I → Operator T) (e : I → Set J → Operator T) (sA : I → Set J) :
    Operator T := ∑ i, p {i} * e i (sA i)

structure Nested (A : Chart (T.run Z) I) (EA : I → Chart (T.run Z) J)
    (b c : ℝ) (p : Set I → Operator T) (e : I → Set J → Operator T) : Prop where
  out : Production A b p
  inner (i) : Production (EA i) c (e i)
  comm (i j) : Commute (p {i}) (e i {j})

namespace Nested

variable {A : Chart (T.run Z) I} {EA : I → Chart (T.run Z) J}
variable {b c : ℝ} {p : Set I → Operator T} {e : I → Set J → Operator T}
variable (m : Nested A EA b c p e) (sA : I → Set J)
include m

lemma costs : Costs T Z (mix p e sA) (b+c) :=
  .sum fun i => (m.out.costs _).mul ((m.inner i).costs _)

lemma nonneg : 0 ≤ b+c := by
  have : Nonempty I := by
    by_contra! H
    simpa using m.out.sound.total
  exact add_nonneg m.out.sound.nonneg (m.inner (Classical.choice this)).sound.nonneg

lemma together : mix p e sA + mix p e sAᶜ = 1 := by
  classical
  rw [mix,mix,← Finset.sum_add_distrib]
  have sum (s : Finset I) : ∑ i ∈ s, p {i} = p ↑s := by
    induction s using Finset.induction with
    | empty =>
      symm
      simpa using (m.out.add (S := ∅) (A := ∅) (by simp))
    | @insert i s h ih =>
      rw [Finset.sum_insert h, ih, m.out.add (by simpa using h), Set.singleton_union,
        Finset.coe_insert]
  rw [← m.out.univ, ← Finset.coe_univ, ← sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ + _ * e i (sA i)ᶜ = _
  rw [← mul_add, (m.inner i).add disjoint_compl_right, Set.union_compl_self,
    (m.inner i).univ, mul_one]

lemma add (h d) :
    cue T Z (mix p e sA) h (h+(b+c)) d + cue T Z (mix p e sAᶜ) h (h+(b+c)) d =
      (T.run Z).move (le_add_of_nonneg_right m.nonneg) (by linarith [m.nonneg]) := by
  rw [← cue_add (m.costs _) (m.costs _) le_rfl, m.together]
  exact cue_one ..

lemma kills (h) {f g D d} (hf : 0 < f) (hg : 0 < g) (hD : 0 < D)
    (le : 1/f + 1/g + d/D ≤ 1) :
    (T.run Z).image d (A.fence EA sA h f g D) ≤
      kernelSubobject (cue T Z (mix p e sA) h (h+(b+c)) d) := by
  classical
  rw [mix, cue_sum (fun i => (m.out.costs _).mul ((m.inner i).costs _)) le_rfl,
    le_kernel_iff, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have eq : cue T Z (e i (sA i)) h (h+c) d =
      ∑ j ∈ (sA i).toFinset, cue T Z (e i {j}) h (h+c) d := by
    simpa only [Set.coe_toFinset, Production.action] using
      ((m.inner i).action.sum_act (sA i).toFinset h d).symm
  rw [cue_mul (m.out.costs _) ((m.inner i).costs _) le_rfl (by linarith),
    eq, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← le_kernel_iff]
  refine (Chart.fence_le sA m.out.sound.pos (fun i => (m.inner i).sound.pos)
    hf hg hD le i j (Set.mem_toFinset.mp hj)).trans (sup_le ?_ ?_)
  · rw [← cue_mul (m.out.costs _) ((m.inner i).costs _) le_rfl (by linarith),
      (m.comm i j).eq, cue_mul ((m.inner i).costs _) (m.out.costs _) le_rfl (by linarith)]
    have hk := m.out.action.kills {i} h d
    rw [A.K_singleton] at hk
    exact hk.trans (kernelSubobject_comp_le ..)
  · have hk := (m.inner i).action.kills {j} h d
    rw [(EA i).K_singleton] at hk
    exact hk.trans (kernelSubobject_comp_le ..)

variable {B : Chart (T.run Z) I'} {EB : I' → Chart (T.run Z) J}
variable {q : Set I' → Operator T} {k : I' → Set J → Operator T}

lemma thin (n : Nested B EB b c q k) {sA sB d η} (hd : 0 ≤ d)
    (str : A.Strong B EA EB sA sB d η) :
    Thin T Z (mix p e sA - mix q k sB) (b+c) d (η*d+(b+c)) := by
  refine ⟨(m.costs _).sub (n.costs _), fun h => ?_⟩
  obtain ⟨_,hf,_,hg,_,hD,le,u⟩ := str
  rw [cue_sub (m.costs _) (n.costs _) le_rfl, add_mul, mul_assoc]
  have len : len ((T.run Z).slot h d) = d * (T.run Z).weight := by
    rw [Run.len_slot, max_eq_left hd]
  rw [← len]
  refine Chart.moving m.nonneg _ _ _ _ (m.add ..) (n.add ..)
    ?_ ?_ ?_ ?_ (u h)
  · exact ((T.run Z).image_mono d inf_le_left).trans (m.kills _ _ hf hg hD le)
  · exact ((T.run Z).image_mono d inf_le_right).trans (n.kills _ _ hf hg hD le)
  · exact ((T.run Z).image_mono d inf_le_left).trans (m.kills _ _ hf hg hD le)
  · exact ((T.run Z).image_mono d inf_le_right).trans (n.kills _ _ hf hg hD le)

end Nested
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
