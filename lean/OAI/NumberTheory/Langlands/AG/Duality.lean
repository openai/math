module

public import OAI.NumberTheory.Langlands.AG.Strong

/-!
# Absolute bivariant Poincaré duality
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y : C} [Good X]

/-- A homology class of dimension `n` inducing duality: every homology class
over `X` is obtained by the action of an operation, compatibly with degrees.
The operation is unique (by interchange). -/
structure Duality (x : CH X) (n : ℤ) : Prop where
  degree : x ∈ grade X n
  surj : ∀ {Y : C} [Good Y] (f : Y ⟶ X) (y : CH Y), ∃ α : Op f, α.eval x = y
  graded_surj : ∀ {Y : C} [Good Y] (f : Y ⟶ X) {j : ℤ} {y : CH Y},
    y ∈ grade Y j → ∃ α : Op f, α.eval x = y ∧ α.HasDegree (n - j)

/-- Evaluate operations on a fixed class. -/
@[expose] def Op.onClass (x : CH X) (f : Y ⟶ X) : Op f →ₗ[ℚ] CH Y :=
  (Op.actₗ (.id_horiz f)).flip x

open Classical in
/-- Inverse to evaluation in the presence of duality. -/
def Op.fromClass (x : CH X) (f : Y ⟶ X) : CH Y →ₗ[ℚ] Op f :=
  if h : Function.Bijective (Op.onClass x f) then
    (LinearEquiv.ofBijective _ h).symm.toLinearMap
  else 0

lemma Op.exchange {f : Y ⟶ X} {T U : C} [Good Y] [Good T]
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (α : Op f) (β : Op u) (s : IsPullback v p f u) (x : CH X) :
    α.act s (β.eval x) = β.act s.flip (α.eval x) := by
  simpa only [Category.comp_id, Op.eval] using
    α.comm β (.of_good _) (.id_horiz f) (.id_horiz u) s x

namespace Duality

variable {x : CH X} {n : ℤ} [Good Y] {f : Y ⟶ X}

lemma ext (h : Duality x n) {α β : Op f} (he : α.eval x = β.eval x) : α = β := by
  apply Op.ext
  intro T U _ u v p s y
  obtain ⟨γ, rfl⟩ := h.surj u y
  rw [Op.exchange, Op.exchange β γ, he]

lemma reflect_degree (h : Duality x n) {α : Op f} {j : ℤ}
    (he : α.eval x ∈ grade Y j) : α.HasDegree (n - j) := by
  obtain ⟨β, e, hd⟩ := h.graded_surj f he
  rwa [← h.ext e]

lemma bijective (h : Duality x n) (f : Y ⟶ X) :
    Function.Bijective (Op.onClass x f) :=
  ⟨fun _ _ => h.ext, h.surj f⟩

lemma fromClass_eval (h : Duality x n) (f : Y ⟶ X) (y : CH Y) :
    (Op.fromClass x f y).eval x = y := by
  rw [Op.fromClass, dite_eq_left (h.bijective f)]
  exact (LinearEquiv.ofBijective _ (h.bijective f)).apply_symm_apply y

lemma fromClass_degree (h : Duality x n) (f : Y ⟶ X)
    {j : ℤ} {y : CH Y} (hy : y ∈ grade Y j) :
    (Op.fromClass x f y).HasDegree (n - j) :=
  h.reflect_degree (by rw [h.fromClass_eval]; exact hy)

/-- Duality transports along strong orientations. -/
lemma strong [HasPullbacks C] (h : Duality x n)
    {α : Op f} {d : ℤ} (ha : α.Strong d) :
    Duality (α.eval x) (n - d) where
  degree := ha.degree.eval h.degree
  surj := by
    intro Z _ g z
    obtain ⟨γ, rfl⟩ := h.surj (g ≫ f) z
    obtain ⟨β, rfl, -⟩ := ha.exists_divide (.of_good g) rfl γ
    exact ⟨β, (Op.thenAs_eval _ _ _ (.of_good g) _).symm⟩
  graded_surj := by
    intro Z _ g j z hz
    obtain ⟨γ, rfl, hd⟩ := h.graded_surj (g ≫ f) hz
    obtain ⟨β, rfl, hb⟩ := ha.exists_divide (.of_good g) rfl γ
    refine ⟨β, (Op.thenAs_eval _ _ _ (.of_good g) _).symm, ?_⟩
    rw [sub_right_comm]
    exact hb _ hd

end Duality
end OAI.NumberTheory.Langlands.AG
