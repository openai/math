module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Transferring inequalities along profile dominance
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k V I : Type} [NormedField k] [IsUltrametricDist k]
variable [AddCommGroup V] [Module k V]

namespace Room
variable {s t p : Set I} {C : Room k s} {D : Room k t}

omit [IsUltrametricDist k] in
lemma plug_surjective (f : Coeff k →ₗ[k] V) : ∃ z, plug z = f :=
  (Finsupp.lift V k ℕ).surjective f

omit [IsUltrametricDist k] in
private lemma compress (a : Finset V) :
    ∃ (f : V →ₗ[k] Coeff k) (g : Coeff k →ₗ[k] V), ∀ x ∈ a, g (f x) = x := by
  obtain ⟨z,e⟩ := (a.countable_toSet.insert 0).exists_eq_range (by simp)
  let g : Coeff k →ₗ[k] V := plug z
  obtain ⟨r,hr⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨f,rfl⟩ := r.exists_extend
  refine ⟨f,g, fun x hx => ?_⟩
  have hx' : x ∈ g.range := by
    obtain ⟨i,rfl⟩ := (show x ∈ Set.range z by rw [← e]; exact .inr hx)
    exact ⟨Finsupp.single i 1, by simp [g,plug]⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨x,hx'⟩)

lemma spans_of_eval {P Q : Pencil k I} (hP : P.On s) {L : ℝ}
    (h : ∀ z, C.h (C.eval P z) ≤ L * C.h (C.eval Q z)) :
    P.space ≤ Q.space := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  change P m ∈ Q.space
  by_contra hne
  obtain ⟨g,hg,gm⟩ := LinearMap.exists_extend_of_notMem 0 hne C.u
  obtain ⟨z,rfl⟩ := plug_surjective g
  have q (i) : plug z (Q i) = 0 :=
    LinearMap.congr_fun hg ⟨Q i,Submodule.subset_span ⟨i,rfl⟩⟩
  have le := (C.eval_entry_le hP m z).trans (h z)
  apply not_le_of_gt (zero_lt_one' ℝ)
  simpa [gm,Pre.eval_eq,q] using le

omit [IsUltrametricDist k] in
private lemma mono {P : Pencil k I} (h : P.On p) (le : p ⊆ s) : P.On s :=
  fun m hm => Set.Subset.trans (h m hm) le

lemma transfer_eval (l : p ⊆ s) (r : p ⊆ t)
    (dom : ∀ τ : Test k I, τ.On p → C.profile τ ≤ D.profile τ)
    {P Q : Pencil k I} (hP : P.On p) (hQ : Q.On p) {L : ℝ} (nn : 0 ≤ L)
    (h : ∀ z, D.h (D.eval P z) ≤ L * D.h (D.eval Q z)) (z) :
    C.h (C.eval P z) ≤ L * C.h (C.eval Q z) := by
  let τ : Test k I := ⟨P,Q,spans_of_eval (mono hP r) h⟩
  have le := (dom τ ⟨hP,hQ⟩).trans (D.profile_le_of_eval ⟨mono hP r,mono hQ r⟩ nn h)
  exact (C.eval_le_profile (t := τ) ⟨mono hP l,mono hQ l⟩ z).trans
    (mul_le_mul_of_nonneg_right le (C.nn _))

variable {α β : Type}

omit [IsUltrametricDist k] in
private lemma penOn {a : Finset α} {m : α → Mark I} (hm : ∀ i ∈ a, (m i).On p) (x : α → Coeff k) :
    Pencil.On (∑ i ∈ a, Finsupp.single (m i) (x i)) p := by
  intro n hn
  by_contra h
  apply Finsupp.mem_support_iff.mp hn
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne
    (fun e => h (e ▸ hm i hi))

private lemma evalPen {a : Finset α} (m : α → Mark I) (x : α → Coeff k) (z) (y : α → C.V)
    (e : ∀ i ∈ a, plug z (x i) = y i) :
    C.eval (∑ i ∈ a, Finsupp.single (m i) (x i)) z =
      ∑ i ∈ a, C.label (m i) (y i) := by
  rw [← Pre.evalAt_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => by simp [e i hi]

lemma transfer (l : p ⊆ s) (r : p ⊆ t)
    (dom : ∀ τ : Test k I, τ.On p → C.profile τ ≤ D.profile τ)
    (a : Finset α) (b : Finset β) (m : α → Mark I) (n : β → Mark I)
    (hm : ∀ i ∈ a, (m i).On p) (hn : ∀ i ∈ b, (n i).On p)
    (x : α → V) (y : β → V) {L : ℝ} (nn : 0 ≤ L)
    (h : ∀ z : V →ₗ[k] D.V, D.h (∑ i ∈ a, D.label (m i) (z (x i))) ≤
      L * D.h (∑ i ∈ b, D.label (n i) (z (y i))))
    (z : V →ₗ[k] C.V) :
    C.h (∑ i ∈ a, C.label (m i) (z (x i))) ≤ L * C.h (∑ i ∈ b, C.label (n i) (z (y i))) := by
  obtain ⟨f,g,e⟩ := compress (k := k) (a.image x ∪ b.image y)
  obtain ⟨w,hw⟩ := plug_surjective (z ∘ₗ g)
  rw [← evalPen m (fun i => f (x i)) w _ (fun i hi => by
        rw [hw,LinearMap.comp_apply,e _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]),
      ← evalPen n (fun i => f (y i)) w _ (fun i hi => by
        rw [hw,LinearMap.comp_apply,e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))])]
  refine transfer_eval l r dom (penOn hm _) (penOn hn _) nn ?_ w
  intro u
  rw [evalPen _ _ _ _ (fun _ _ => rfl),evalPen _ _ _ _ (fun _ _ => rfl)]
  exact h (plug u ∘ₗ f)

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
