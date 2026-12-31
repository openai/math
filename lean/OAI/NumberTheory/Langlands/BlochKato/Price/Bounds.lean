module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.CoreTransfer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Uniform bounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Charge
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {C : Pre O K s} (P : Charge C)

lemma h_mark (m) : P.h (C.mark m) = 1 := by
  rw [← P.unit]
  exact P.bill_eq (by simp)

lemma h_label (m x) : P.h (C.label m x) = P.h x := P.bill_eq (C.bill_label ..)
lemma h_tag (p j x) : P.h (C.tag p j x) = P.h x := P.h_label ..

end Charge

namespace Room
variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} (C : Room k s) {p : Finset I} {t u : Test k I}

lemma h_mark (m) : C.h (C.mark m) = 1 := C.charge.h_mark _
lemma h_label (m x) : C.h (C.label m x) = C.h x := C.charge.h_label ..
lemma h_tag (p j x) : C.h (C.tag p j x) = C.h x := C.charge.h_tag ..

private lemma soft_bound {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soft d x y ≤ (2 : ℝ) ^ d * max x y := by
  by_cases e : d = 0
  · simp [soft,e]
  rw [soft,ite_eq_right e]
  calc
    _ ≤ ((max x y) ^ d⁻¹ + (max x y) ^ d⁻¹)^d :=
      Real.rpow_le_rpow (by positivity) (add_le_add
        (Real.rpow_le_rpow hx (le_max_left _ _) (by positivity))
        (Real.rpow_le_rpow hy (le_max_right _ _) (by positivity))) hd
    _ = _ := by
      rw [← two_mul, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),inv_mul_cancel₀ e,Real.rpow_one]

lemma add_le_max {x y} (hp : Active s p) (hx : C.Lives p x) (hy : C.Lives p y) :
    C.h (x+y) ≤ (2:ℝ)^C.width p * max (C.h x) (C.h y) :=
  (C.add_le_soft hp hx hy).trans (soft_bound (C.width_nonneg hp) (C.nn _) (C.nn _))

lemma sum_bound {α : Type} (q : Finset α) (b : α → ℝ) (w : ℝ) :
    ∃ B, 0 < B ∧ ∀ {s : Set I} (D : Room k s) {p}, Active s p → D.width p ≤ w →
      ∀ x : α → D.V, (∀ i ∈ q, D.Lives p (x i)) → (∀ i ∈ q, D.h (x i) ≤ b i) →
      D.h (∑ i ∈ q, x i) ≤ B := by
  induction q using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp
  | @insert i q hi ih =>
    obtain ⟨B,pos,h⟩ := ih
    refine ⟨(2:ℝ)^w * max (b i) B, by positivity, ?_⟩
    intro s D p hp hw x l g
    simp only [Finset.forall_mem_insert] at l g
    rw [Finset.sum_insert hi]
    refine (D.add_le_max hp l.1 (Pre.Lives.sum l.2)).trans ?_
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw)
      (max_le_max g.1 (h D hp hw x l.2 g.2)) ((D.nn _).trans (le_max_left _ _))
      (by positivity)

lemma profile_bound (t : Test k I) (w : ℝ) :
    ∃ B, 0 < B ∧ ∀ {s} (D : Room k s) {p}, Active s p → t.On p → D.width p ≤ w →
      D.profile t ≤ B := by
  obtain ⟨n,inj⟩ := index_exists t.rect
  obtain ⟨c,hc⟩ := t.expands
  obtain ⟨B,pos,h⟩ := sum_bound (k := k) (I := I) t.rect (fun i => ‖c i‖) w
  refine ⟨B,pos,?_⟩
  intro s D p hp ht hw
  have ht' : t.On s := ⟨fun _ i => Set.Subset.trans (ht.1 _ i) hp.2,
    fun _ i => Set.Subset.trans (ht.2 _ i) hp.2⟩
  have cost := D.deal_profile ht' (hc.selector D.toPre hp.2 ht n inj)
  rw [h_u,mul_one] at cost
  exact cost.trans (h D hp hw _ (fun _ _ => ((D.lives_u _).smul _).tag _)
    (fun _ _ => by simp [h_tag,h_smul]))

lemma profile_lower (t : Test k I) (hne : t.P ≠ 0) (w : ℝ) :
    ∃ b, 0 < b ∧ ∀ {s} (D : Room k s) {p}, Active s p → t.On p → D.width p ≤ w →
      b ≤ D.profile t := by
  obtain ⟨m,j,ne⟩ : ∃ m j, t.P m j ≠ 0 := by
    by_contra! e
    exact hne (Finsupp.ext fun m => Finsupp.ext (e m))
  obtain ⟨B,pos,h⟩ := sum_bound (k := k) (I := I) t.Q.support (fun n => ‖t.Q n j‖) w
  refine ⟨‖t.P m j‖ / B, div_pos (norm_pos_iff.mpr ne) pos, ?_⟩
  intro s D p hp ht hw
  have ht' : t.On s := ⟨fun _ i => Set.Subset.trans (ht.1 _ i) hp.2,
    fun _ i => Set.Subset.trans (ht.2 _ i) hp.2⟩
  let z (i) := if i = j then D.u else 0
  have e (v : Coeff k) : plug z v = v j • D.u := by
    by_cases g : v j = 0 <;>
      simp [plug,Finsupp.linearCombination_apply,Finsupp.sum,z,smul_ite,g]
  have le := (D.eval_entry_le ht'.1 m z).trans (D.eval_le_profile ht' z)
  rw [e,h_smul,h_u,mul_one] at le
  rw [div_le_iff₀ pos]
  refine le.trans (mul_le_mul_of_nonneg_left ?_ (D.profile_nn _))
  simp only [Pre.eval_eq,e]
  exact h D hp hw _ (fun n hn => ((D.lives_u _).smul _).label (ht.2 n hn))
    (fun _ _ => by simp [h_label,h_smul])

lemma bound_env (t : Test k I) (w : ℝ) :
    ∃ b : ℕ → ℝ, ∀ {s} (D : Room k s) {p}, Active s p → t.On p → D.width p ≤ w →
      ∀ z, ∃ z',
        D.eval t.P z' = D.eval t.P z ∧ D.eval t.Q z' = D.eval t.Q z ∧
        (∀ r, (∀ i, D.Lives r (z i)) → ∀ i, D.Lives r (z' i)) ∧
        ∀ i, D.h (z' i) ≤ b i * D.h (D.eval t.Q z) := by
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (K := k) (V := Coeff k)
    (V' := t.Q.space) (p := t.Q.space) LinearMap.id
  let g := t.Q.space.subtype ∘ₗ f
  have fix (x) (hx : x ∈ t.Q.space) : g x = x :=
    congrArg Subtype.val (LinearMap.congr_fun hf ⟨x,hx⟩)
  let x (i) := g (Finsupp.single i 1)
  let v (i) : Test k I := ⟨Finsupp.single 0 (x i),t.Q, by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    rw [Finsupp.single_apply]
    split
    · exact (f _).property
    · exact Submodule.zero_mem _⟩
  have onP (i r) : (v i).P.On r := by
    intro m hm
    by_cases e : 0 = m
    · exact e ▸ Mark.on_zero
    · simp [v,e] at hm
  choose b _ hb using fun i => profile_bound (v i) w
  refine ⟨b,?_⟩
  intro s D p hp ht hw z
  obtain ⟨z',hz⟩ := plug_surjective (plug z ∘ₗ g)
  have eval (P : Pencil k I) (le : P.space ≤ t.Q.space) :
      D.eval P z' = D.eval P z := by
    rw [Pre.eval_eq,Pre.eval_eq,hz]
    exact Finset.sum_congr rfl fun m _ => by
      rw [LinearMap.comp_apply,fix _ (le (P.mem_space _))]
  have zz (i) : z' i = plug z (x i) := by
    unfold x
    rw [← LinearMap.comp_apply,← hz]; simp [plug]
  refine ⟨z',eval _ t.spans,eval _ le_rfl, fun r h i => ?_, fun i => ?_⟩
  · rw [zz,plug,Finsupp.linearCombination_apply]
    exact Pre.Lives.sum fun j _ => (h j).smul _
  · have onS : (v i).On s := ⟨onP i s, fun _ hm => Set.Subset.trans (ht.2 _ hm) hp.2⟩
    have h := D.eval_le_profile onS z
    change D.h (D.eval (Finsupp.single 0 (x i)) z) ≤ _ at h
    rw [Pre.eval_single,h_label,← zz] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hb i D hp ⟨onP i _,ht.2⟩ hw) (D.nn _))

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
