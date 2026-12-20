module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Weak
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Lang property for additive groups

Here `Lang` means solvability for all positive powers of a given
endomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open OAI.NumberTheory.Transcendence Function Crystal

def Lang {M : Type*} [AddCommGroup M] (f : M → M) :=
  ∀ d : ℕ, 0 < d → Surjective (fun x => x - f^[d] x)

lemma Lang.map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    {f : M → M} {g : N → N} (h : Lang f)
    (i : F) (hi : Semiconj i f g) (hs : Surjective i) :
    Lang g := by
  intro d hd x
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨z,rfl⟩ := h d hd y
  exact ⟨i z, by rw [map_sub, hi.iterate_right d]⟩

lemma Lang.inv {M : Type*} [AddCommGroup M] {f g : M → M} (h : Lang f)
    (e : LeftInverse g f) : Lang g := by
  intro d hd x
  obtain ⟨y,hy⟩ := h d hd (-x)
  refine ⟨f^[d] y, ?_⟩
  dsimp only at hy ⊢
  rw [e.iterate d y, ← neg_sub, hy, neg_neg]

variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ}

lemma complete_surj [IsAdicComplete (powerIdeal p A) A]
    {r : A →+* B} (hr : Reduction p r) {f : A → A}
    (hf : ∀ x y, f (x+y) = f x + f y)
    (h : Surjective (r ∘ f)) : Surjective f := by
  have : IsAdicComplete (powerIdeal p ℤ) A :=
    (IsAdicComplete.map_algebraMap_iff (S := A) _ _).mp (by
      rw [powerIdeal, Ideal.map_span, Set.image_singleton, map_natCast]
      exact inferInstanceAs (IsAdicComplete (powerIdeal p A) A))
  refine surjective_of_mkQ_comp_surjective (I := powerIdeal p ℤ)
    (f := (AddMonoidHom.mk' f hf).toIntLinearMap) ?_
  intro y
  obtain ⟨y,rfl⟩ := (Submodule.mkQ_surjective _) y
  obtain ⟨x,hx⟩ := h (r y)
  obtain ⟨z,hz⟩ := hr.eq_iff.mp hx
  refine ⟨x,(Submodule.Quotient.eq _).mpr ?_⟩
  have e : f x - y = (p:ℤ) • z := by simpa [nsmul_eq_mul] using hz
  change f x - y ∈ _
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

lemma lang_complete [IsAdicComplete (powerIdeal p A) A]
    (f : A ≃+* A) {r : A →+* B} (hr : Reduction p r)
    {g : B → B} (h : Lang g) (hi : Semiconj r f g) : Lang f := by
  intro d hd
  apply complete_surj hr (fun x y => by rw [iterate_map_add]; abel)
  intro b
  obtain ⟨b,rfl⟩ := h d hd b
  obtain ⟨x,rfl⟩ := hr.surjective b
  exact ⟨x, by rw [comp_apply, map_sub, hi.iterate_right d]⟩

lemma lang_returns_lift {f : A ≃+* A} (h : Lang f) {r : A →+* B}
    (hr : Reduction p r) {g : B → B} (hi : Semiconj r f g)
    {b : B} (hb : Returns g b) : ∃ a, r a = b ∧ Returns f a := by
  obtain ⟨a,rfl⟩ := hr.surjective b
  obtain ⟨d,hd,hb⟩ := hb
  rw [← hi.iterate_right d, hr.eq_iff] at hb
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,rfl⟩ := h d hd y
  refine ⟨a+p*z, by rw [map_add, map_mul, map_natCast, hr.kill, zero_mul, add_zero],d,hd,?_⟩
  rw [iterate_map_add, iterate_map_mul,
    iterate_fixed (map_natCast f p) d]
  rw [mul_sub] at hy
  linear_combination (norm := abel) hy

open LaurentSeries

lemma lang_Lequiv {f : A ≃+* A} (h : Lang f) : Lang (Lequiv f) := by
  intro d hd x
  have (i : ℤ) : ∃ a, a - f^[d] a = x.coeff i ∧ (i < x.order → a = 0) := by
    by_cases hi : i < x.order
    · exact ⟨0, by rw [iterate_fixed (map_zero f) d, sub_self,
        (hasOrder_order x).coeff_eq_zero hi], fun _ => rfl⟩
    · obtain ⟨a,ha⟩ := h d hd (x.coeff i)
      exact ⟨a,ha,fun e => (hi e).elim⟩
  choose a ha he using this
  let y := mkOfBound a x.order he
  refine ⟨y, ?_⟩
  ext i
  have H : Semiconj (fun z => z.coeff i) (Lequiv f) f := fun _ => rfl
  have e : ((Lequiv f)^[d] y).coeff i = f^[d] (y.coeff i) := H.iterate_right d y
  rw [HahnSeries.coeff_sub,e]
  exact ha i

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
