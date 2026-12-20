module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Mix
import Mathlib.Tactic.Linarith

/-!
# Simultaneous approximate readouts and classical shadow
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Readout
variable {R : Type*} [Ring R] {I L : Type*}

/-- Joint product, last feature first. -/
def op (list : List I) (a : I → R) : R := (list.map a).prod

@[simp] theorem op_nil (a : I → R) : op [] a = 1 := rfl

@[simp] theorem op_cons (i : I) (list : List I) (a : I → R) :
    op (i :: list) a = a i * op list a := rfl

theorem op_congr {a b : I → R} {list : List I} (h : ∀ i ∈ list, a i = b i) :
    op list a = op list b :=
  congrArg List.prod (List.map_congr_left h)

def word (p : I → L → R) (list : List I) (x : I → L) :=
  op list fun i => p i (x i)

theorem op_fix {list : List I} {a : I → R} {v : R}
    (h : ∀ i ∈ list, a i * v = v) : op list a * v = v := by
  induction list with
  | nil => simp
  | cons i list ih =>
    rw [op_cons, mul_assoc, ih (fun j hj => h j (by simp [hj])), h i (by simp)]

def Separator (f : L → R) : Prop := ∀ v : R, (∀ l, f l * v = 0) → v = 0

theorem separator_of_meas [Fintype L] {f : L → R}
    (hf : CompleteOrthogonalIdempotents f) : Separator f := by
  intro v h
  have hz : (∑ l, f l) * v = 0 := by simp [Finset.sum_mul, h]
  simpa [hf.complete] using hz

theorem separator_word [Nonempty L] {p : I → L → R}
    (h : ∀ i, Separator (p i)) {list : List I} (nd : list.Nodup) :
    Separator (word p list) := by
  classical
  induction list with
  | nil =>
    intro v hv
    simpa [word] using hv (Classical.ofNonempty)
  | cons i list ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.mp nd
    intro v hv
    apply ih nd
    intro x
    apply h i
    intro l
    have hh := hv (Function.update x i l)
    rw [word, op_cons, Function.update_self, mul_assoc] at hh
    rw [word, op_congr (b := fun j => p j (Function.update x i l j))]
    · exact hh
    · intro j hj
      rw [Function.update_of_ne (by rintro rfl; contradiction)]

variable [Lab R]

theorem Separator.bound [Fintype L] {f : L → R} (hf : Separator f) (U : Cut R) :
    mass U ≤ ∑ l, out (f l) U := by
  have he : Finset.univ.inf (fun l => ker (f l)) = ⊥ := by
    refine le_bot_iff.mp ?_
    intro v hv
    exact Cut.mem_bot.mpr (hf v (fun l =>
      mem_ker.mp (Cut.mem_inf_finset.mp hv l (Finset.mem_univ _))))
  exact (U.mass_inf_kers Finset.univ f).trans (by rw [he]; simp)

section

def intersection (a : I → R) (U : Cut R) (s : Finset I) :=
  U ⊓ s.inf fun i => im (a i)

@[simp] theorem mem_intersection {a : I → R} {U : Cut R} {s : Finset I} {v : R} :
    v ∈ intersection a U s ↔ v ∈ U ∧ ∀ i ∈ s, v ∈ im (a i) := by simp [intersection]

variable [DecidableEq I]

theorem refine_bound (a : I → R) (ha : ∀ i, IsIdempotentElem (a i))
    (U : Cut R) (s : Finset I) (i : I) :
    out (a i) (intersection a U s) ≤
      mass (intersection a U (insert i s)) + leak (a i) U +
        ∑ j ∈ s, out (cm (a j) (a i)) U := by
  let V := intersection a U s
  have hv : V ≤ U := inf_le_left
  obtain ⟨p, hp⟩ := U.exists_proj
  let d := (1-p)*a i
  have he : leak (a i) U = out d U := leak.proj hp _
  let W := (V ⊓ ker d) ⊓ s.inf (fun j => ker (cm (a j) (a i)))
  have hw : W ≤ V := inf_le_left.trans inf_le_left
  have bd : mass V ≤ mass W + leak (a i) U + ∑ j ∈ s, out (cm (a j) (a i)) U := by
    have b := ((V ⊓ ker d).mass_inf_kers s (fun j => cm (a j) (a i))).trans
      (add_le_add (le_refl (mass W))
        (Finset.sum_le_sum fun _ _ => out.mono _ (inf_le_left.trans hv)))
    linarith only [b, he, out.nullity d V, out.mono d hv]
  have into : W.map (a i) ≤ intersection a U (insert i s) := by
    intro v hv'
    obtain ⟨w, hw', rfl⟩ := Cut.mem_map.mp hv'
    rw [mem_intersection, hp.test]
    refine ⟨one_sub_zero.mp ?_, ?_⟩
    · rw [← mul_assoc]
      exact mem_ker.mp hw'.1.2
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mul_mem_im ..
      · have fix := (mem_im_idem (ha j)).mp
          ((mem_intersection.mp (hw hw')).2 j hj)
        have hz := mem_ker.mp (Cut.mem_inf_finset.mp hw'.2 j hj)
        rw [cm, sub_mul, mul_assoc, mul_assoc, fix, sub_eq_zero] at hz
        exact (mem_im_idem (ha j)).mpr hz
  have bi : out (a i) W ≤ _ := mass_mono into
  linarith only [bd, bi, out.lipschitz (a i) hw]

theorem op_bound (a : I → R) (ha : ∀ i, IsIdempotentElem (a i))
    (list : List I) (U : Cut R) {z : ℝ} (hz : 0 ≤ z)
    (leakage : ∀ i, leak (a i) U ≤ z)
    (error : ∀ i j, out (cm (a i) (a j)) U ≤ z) :
    out (op list a) U ≤ mass (intersection a U list.toFinset) + list.length^2 * z := by
  induction list with
  | nil => simpa [intersection] using out.le 1 U
  | cons i list ih =>
    let V := intersection a U list.toFinset
    have hv : V ≤ U.map (op list a) := by
      intro v hv
      obtain ⟨hu, h⟩ := mem_intersection.mp hv
      exact Cut.mem_map.mpr ⟨v, hu, op_fix fun j hj =>
        (mem_im_idem (ha j)).mp (h _ (by simpa))⟩
    rw [op_cons, out.mul, List.toFinset_cons, List.length_cons]
    push_cast
    have step := (refine_bound a ha U list.toFinset i).trans (add_le_add
      (add_le_add le_rfl (leakage i)) (Finset.sum_le_sum fun _ _ => error _ _))
    rw [Finset.sum_const, nsmul_eq_mul] at step
    have card : (list.toFinset.card : ℝ) ≤ 2 * list.length := by
      exact_mod_cast list.toFinset_card_le.trans (by omega)
    unfold out at ih
    linarith only [ih, step, out.lipschitz (a i) hv, mul_le_mul_of_nonneg_right card hz]

end

section
variable [Fintype I]

def joint (p : I → L → R) (U : Cut R) (x : I → L) :=
  intersection (fun i => p i (x i)) U Finset.univ

@[simp] theorem mem_joint {p : I → L → R} {U : Cut R} {x : I → L} {v : R} :
    v ∈ joint p U x ↔ v ∈ U ∧ ∀ i, v ∈ im (p i (x i)) := by simp [joint]

variable [Fintype L] {p : I → L → R}
variable (hp : ∀ i, CompleteOrthogonalIdempotents (p i))
include hp

/-- Joint readability. -/
theorem joint_bound [Nonempty L] [DecidableEq I]
    (U : Cut R) {z : ℝ} (hz : 0 ≤ z)
    (leakage : ∀ i k, leak (p i k) U ≤ z)
    (error : ∀ i j k l, out (cm (p i k) (p j l)) U ≤ z) :
    mass U ≤ (∑ x, mass (joint p U x)) +
      Fintype.card (I → L) * ((Fintype.card I : ℝ)^2 * z) := by
  have hs := separator_word (fun i => separator_of_meas (hp i))
    (Finset.nodup_toList Finset.univ)
  refine (hs.bound U).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa only [joint, word, Finset.toList_toFinset, Finset.length_toList, Finset.card_univ]
    using op_bound (fun i => p i (x i)) (fun i => (hp i).idem _)
      Finset.univ.toList U hz (fun _ => leakage ..) (fun _ _ => error ..)

open Classical in
theorem word_select {U : Cut R} {x : I → L} {v : R} (hv : v ∈ joint p U x)
    (list : List I) (y : I → L) :
    word p list y * v = if ∀ i ∈ list, y i = x i then v else 0 := by
  induction list with
  | nil => simp [word]
  | cons i list ih =>
    unfold word at *
    rw [op_cons, mul_assoc, ih]
    simp only [List.forall_mem_cons]
    by_cases h : ∀ j ∈ list, y j = x j
    · simp only [ite_eq_left h, and_iff_left h]
      split
      · next e =>
          rw [e]
          exact (mem_im_idem ((hp i).idem _)).mp ((mem_joint.mp hv).2 _)
      · next e => exact test_im_zero ((hp i).ortho e) ((mem_joint.mp hv).2 _)
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), mul_zero]

theorem joint_direct (U : Cut R) : Cut.Direct (joint p U) := by
  classical
  intro y
  refine ⟨word p Finset.univ.toList y, ?_, ?_⟩
  · intro v hv
    rw [word_select hp hv, ite_eq_left (by simp)]
  · intro x ne v hv
    rw [mem_ker, word_select hp hv, ite_eq_right]
    exact fun h => ne.symm (funext fun i => h i (by simp))

end

theorem kernel_weights [DecidableEq L] (f : L → R) (s : Finset L) (U : Cut R)
    (h : ∀ v ∈ U, (∀ i ∈ s, f i * v = 0) → v = 0) :
    ∃ w : L → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = mass U ∧
      ∀ t : Finset L, ∀ V : Cut R, V ≤ U →
        (∀ i ∈ s, i ∉ t → V ≤ ker (f i)) →
        mass V ≤ ∑ i ∈ s, if i ∈ t then w i else 0 := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hu : U = ⊥ := le_bot_iff.mp
      (fun v hv => Cut.mem_bot.mpr (h v hv (by simp)))
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp [hu], ?_⟩
    intro t V hv _
    simpa [hu] using mass_mono hv
  | @insert i s hi ih =>
    obtain ⟨w, nn, total, dom⟩ := ih (U ⊓ ker (f i)) (by
      intro v hv hk
      apply h v hv.1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mem_ker.mp hv.2
      · exact hk _ hj)
    let w' := Function.update w i (out (f i) U)
    have same j (hj : j ∈ s) : w' j = w j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have here : w' i = out (f i) U := Function.update_self ..
    refine ⟨w', ?_, ?_, ?_⟩
    · intro j
      by_cases e : j=i
      · rw [e, here]; exact out.nn ..
      · simpa [w', e] using nn j
    · rw [Finset.sum_insert hi, here, Finset.sum_congr rfl same, total, add_comm,
        out.nullity]
    · intro t V hv hk
      have bound := dom t (V ⊓ ker (f i)) (inf_le_inf_right _ hv)
        (fun j hj hj' => inf_le_left.trans (hk j (Finset.mem_insert_of_mem hj) hj'))
      rw [Finset.sum_insert hi, here]
      have e : (∑ j ∈ s, if j ∈ t then w' j else 0) =
          ∑ j ∈ s, if j ∈ t then w j else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [same j hj]
      rw [e]
      split
      · rw [← out.nullity (f i) V, add_comm]
        exact add_le_add (out.mono _ hv) bound
      · next h =>
          simpa [inf_eq_left.mpr (hk i (Finset.mem_insert_self ..) h)] using bound

omit [Lab R] in
theorem op_comm (list : List I) (a : I → R) {g : R}
    (h : ∀ i ∈ list, Commute g (a i)) : Commute g (op list a) := by
  induction list with
  | nil => simp
  | cons i list ih =>
    rw [op_cons]
    exact (h i (by simp)).mul_right (ih fun j hj => h _ (by simp [hj]))

omit [Lab R] in
theorem op_zero (list : List I) (nd : list.Nodup) (a : I → R) {v : R} {i : I}
    (h : Pairwise fun i j => Commute (a i) (a j))
    (hi : i ∈ list) (hv : a i * v = 0) : op list a * v = 0 := by
  induction list with
  | nil => simp at hi
  | cons j list ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.mp nd
    rw [op_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [(op_comm _ _ (g := a i) (fun k hk =>
        h (by rintro rfl; contradiction))).eq, mul_assoc, hv, mul_zero]
    · rw [mul_assoc, ih nd hi, mul_zero]

/-- Classical shadow. Simultaneously dominates any direct subcuts of
`U` with forced local output event `t`: for each subcut and each full
output string outside `t`, at least one site operator kills that cut. -/
theorem shadow [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    (probe : I → L → R) (sep : ∀ i, Separator (probe i))
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (probe i a) (probe j b))
    (U : Cut R) :
    ∃ w : (I → L) → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = mass U ∧
      ∀ {K : Type} (t : Finset (I → L)) (s : Finset K) (V : K → Cut R),
        Cut.Direct V → (∀ k ∈ s, V k ≤ U) →
        (∀ k ∈ s, ∀ x ∉ t, ∃ i, V k ≤ ker (probe i (x i))) →
        ∑ k ∈ s, mass (V k) ≤ ∑ x ∈ t, w x := by
  classical
  obtain ⟨w, nn, total, dom⟩ := kernel_weights (word probe Finset.univ.toList)
    Finset.univ U (fun v _ hv => separator_word sep (Finset.nodup_toList _)
      v (fun _ => hv _ (Finset.mem_univ _)))
  refine ⟨w, nn, total, ?_⟩
  intro K t s V hd hv hf
  rw [← hd.mass_sup]
  refine (dom t _ (Finset.sup_le hv) ?_).trans (by simp)
  intro x _ hx
  apply Finset.sup_le
  intro k hk v hv'
  obtain ⟨i,hi⟩ := hf k hk x hx
  rw [mem_ker, word]
  exact op_zero _ (Finset.nodup_toList _) _ (fun _ _ h => comm h _ _)
    (by simp : i ∈ _) (mem_ker.mp (hi hv'))

end Readout
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
