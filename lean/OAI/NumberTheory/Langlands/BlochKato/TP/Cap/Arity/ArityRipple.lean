module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityTree

/-!
# Small waves
The peeled residue of a degree-(8,8) wave is a degree-(4,4) wave. It lies in the
degree-two-by-two space, by interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

open ED.Code

variable {X : Type} [Division] [TorsionData] [Phases] [UnaryLaws] [Quartic] [QuarticLaws]
variable (x y : X → P)

def S (d : ℤ) : Space X :=
  (code d 0).map ({
    toFun := fun f => f ∘ x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : (P → K0) →ₗ[K0] (X → K0))

omit [Quartic] [QuarticLaws] in
lemma S_mul (d e) : S x d * S x e ≤ S x (d + e) := by
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact ⟨f * g, by simpa using code_add_mul hf hg, rfl⟩

lemma C_eq : C x = S x 4 := by
  apply le_antisymm
  · rw [C, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, coord_mem i, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    change f ∘ x ∈ C x
    obtain ⟨c, rfl⟩ := lin_coord hf
    rw [C, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, funext fun t => by simp [col, coord]⟩

lemma C_sq : C x ^ 2 = S x 8 := by
  rw [pow_two, C_eq]
  refine le_antisymm (S_mul ..) ?_
  rintro _ ⟨f, hf, rfl⟩
  change f ∘ x ∈ S x 4 * S x 4
  obtain ⟨g, hg, e⟩ := peel (d := 4) le_rfl hf
  have e' : f ∘ x = ∑ i, (coord i ∘ x) * (g i ∘ x) := funext fun t => by simp [e]
  rw [e']
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mul_mem_mul ⟨_, coord_mem i, rfl⟩ ⟨_, hg i, rfl⟩

lemma C_four : C x ^ 4 ≤ S x 16 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, C_sq]
  exact S_mul ..

omit [Quartic] [QuarticLaws] in
lemma grid8 : ∃ t : Fin 8 → P, Function.Bijective (Code.eval 8 0 t) := by
  obtain ⟨t, ht, h⟩ := exists_generic_sum (Fin 8) gen_not_period
  have hi := (eval_injective_iff (d := 8) 0 ht (by decide)).mpr (by simpa)
  exact ⟨t, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [UnaryLaws.finrank (by decide : (0 : ℤ) < 8)])).mp hi⟩

lemma interpolate (F : P → P → K0) (hr : ∀ a, F a ∈ code 8 0)
    (hc : ∀ b, (fun a => F a b) ∈ code 8 0) :
    (fun z => F (x z) (y z)) ∈ (C x * C y) ^ 2 := by
  obtain ⟨t, ht⟩ := grid8
  choose h eh using fun i => ht.surjective (Pi.single i 1)
  have e (a b) : F a b = ∑ i, (h i).val a * F (t i) b := by
    have s : (⟨_, hc b⟩ : code 8 0) = ∑ i, F (t i) b • h i :=
      ht.1 (funext fun i => by simp only [map_sum, map_smul, eh]; simp [Pi.single_apply])
    simpa [mul_comm] using congrFun (congrArg Subtype.val s) a
  have eq : (fun z => F (x z) (y z)) = ∑ i, ((h i).val ∘ x) * (F (t i) ∘ y) :=
    funext fun z => by rw [Finset.sum_apply]; exact e ..
  rw [eq, mul_pow, C_sq, C_sq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mul_mem_mul ⟨_, (h i).property, rfl⟩ ⟨_, hr _, rfl⟩

lemma ripple {u v : P} (hv : Period v) (e : u + u + v = 0)
    {f g} (hf : f ∈ code 4 u) (hg : g ∈ code 4 u) :
    (fun t => phase v (x t) * f (x t + y t) * g (x t - y t)) ∈ (C x * C y) ^ 2 := by
  refine interpolate x y (fun a b => phase v a * f (a + b) * g (a - b)) ?_ ?_
  · intro a
    have h := (code _ _).smul_mem (phase v a)
      (code_add_mul (code_shift hf a) (code_scale (code_shift hg a) (-1)))
    norm_num at h
    convert h using 1
    funext b
    simp [mul_assoc, add_comm, sub_eq_add_neg]
  · intro b
    have h := code_phase (code_add_mul (code_shift hf b) (code_shift hg (-b))) hv
    rw [show u + _ + _ + v = 0 from ?_] at h
    · convert h using 1
      · rfl
      funext a
      simp [sub_eq_add_neg]
      ring
    · rw [← e]; ring

lemma exchange_le [PhaseLaws] : C (x + y) * C (x - y) ≤ (C x * C y) ^ 2 := by
  rw [C_eq (x + y), C_eq (x - y)]
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  simpa using! ripple x y (show Period 0 by simp) (by simp) hf hg

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
