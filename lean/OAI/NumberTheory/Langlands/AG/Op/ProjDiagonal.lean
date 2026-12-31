module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw

/-!
# Projective bundle law via a diagonal decomposition

Criterion using a coevaluation class on the diagonal. Both generation
and normalization are consequences of one identity applied in two
directions. Thus does not require localization sequences or the
affine-space formula.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Op

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z T U : C} {f : Y ⟶ X} {o : Op f} {ξ : A Y}

/-- "Integral" of an operational class. -/
def projTrace (o : Op f) (ζ : A Y) : A X :=
  (capOut ζ f o).post f (Category.comp_id _)

lemma cap_projTrace [Good T] (o : Op f) (ζ : A Y) (hf : BProper f)
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} [Good U]
    (s : IsPullback v p f u) (x : CH T) :
    A.cap u (o.projTrace ζ) x = push p (A.cap v ζ (o.act s x)) := by
  rw [A.cap_apply, projTrace, post_act _ hf (.id _) _ s (Category.comp_id _) s,
    capOut_act _ hf.rep]

lemma HasDegree.projTrace {i j : ℤ} (ho : o.HasDegree i) (hξ : ξ.HasDegree j) :
    (o.projTrace ξ).HasDegree (i + j) :=
  (ho.capOut hξ).post _

lemma triangular_of_projTrace [Good T] [Good U]
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (hf : BProper f)
    (s : IsPullback v p f u) {r : ℕ}
    (h : ∀ i < r, o.projTrace (ξ^i) = if i+1 = r then 1 else 0) :
    Triangular r (projPut o ξ s) (projGet ξ s) := by
  refine ⟨fun {i j} hij x => ?_⟩
  have e := cap_projTrace o (ξ^(i+j)) hf s x
  rw [h _ hij, pow_add, map_mul] at e
  exact e.symm.trans (by split <;> simp)

variable {n : ℕ} {β : ℕ → A Y}

/-- Expansion of the graph class for any test `u` into `Y`. -/
def Reproducing (o : Op f) (ξ : A Y) (n : ℕ) (β : ℕ → A Y) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] [Good U]
    ⦃u : T ⟶ Y⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f (u ≫ f)),
    ∃ e : T ⟶ U, BProper e ∧ e ≫ p = 𝟙 T ∧ e ≫ v = u ∧
      ∀ x : CH T, push e x =
        ∑ j ∈ Finset.range (n+1), projPut o ξ s j (A.cap u (β j) x)

lemma Reproducing.trace
    (h : Reproducing o ξ n β) (hf : BProper f)
    (hβ : β n = 1) (hinj : Function.Injective (A.pull f))
    (hz : ∀ i < n, o.projTrace (ξ^i) = 0) :
    o.projTrace (ξ^n) = 1 := by
  apply hinj
  apply A.ext
  intro T _ u x
  obtain ⟨U, v, p, s⟩ := obtain_pb f (u ≫ f)
  have := hf.rep s
  obtain ⟨e, he, he₁, -, h⟩ := h s
  rw [map_one, map_one, Module.End.one_apply, A.cap_pull, cap_projTrace _ _ hf s]
  have eq : push p (push e x) = x := by
    rw [← push_comp he (hf.base s), he₁, push_id]
  rw [h, Finset.sum_range_succ, hβ, map_one, Module.End.one_apply,
    map_add, map_sum, Finset.sum_eq_zero, zero_add] at eq
  · exact eq
  · intro j hj
    rw [projPut, LinearMap.comp_apply, ← cap_projTrace _ _ hf s, hz j (Finset.mem_range.mp hj),
      map_zero, LinearMap.zero_apply]

lemma Reproducing.expand
    (h : Reproducing o ξ n β) (hf : BProper f) [Good T] [Good U]
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) (x : CH U) :
    ∑ j ∈ Finset.range (n+1), projPut o ξ s j (push p (A.cap v (β j) x)) = x := by
  obtain ⟨V, r, q, t⟩ := obtain_pb p p
  have s' : IsPullback (r ≫ v) q f (v ≫ f) := by
    rw [s.w]
    exact t.paste_horiz s
  have hp := hf.base s
  have hr := hp.base t.flip
  have := hf.rep s'
  obtain ⟨e, he, he₁, he₂, h⟩ := h s'
  have eq : e ≫ r = 𝟙 U := by
    apply s.hom_ext
    · rw [Category.assoc, he₂, Category.id_comp]
    · rw [Category.assoc, t.w, ← Category.assoc, he₁]
  refine Eq.trans ?_ (show push r (push e x) = x by rw [← push_comp he hr, eq, push_id])
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [projPut, LinearMap.comp_apply]
  rw [o.natural s' s hp s.w.symm rfl t.w, A.cap_push hr]

lemma Reproducing.projLaw
    (h : Reproducing o ξ n β) (hf : BProper f)
    (ho : o.HasDegree (-n : ℤ)) (hξ : ξ.HasDegree 1) (hβ : β n = 1)
    (hinj : Function.Injective (A.pull f))
    (hneg : ∀ (d : ℤ), d < 0 → ∀ (a : A X), a.HasDegree d → a = 0) :
    ProjLaw o ξ (n+1) := by
  refine ⟨hf, ?_⟩
  have hz (i : ℕ) (hi : i < n) : o.projTrace (ξ^i) = 0 :=
    hneg _ (by omega) _ (ho.projTrace (hξ.pow i))
  intro T U _ _ u v p s
  refine ⟨triangular_of_projTrace hf s ?_, fun x => ⟨_, h.expand hf s x⟩⟩
  intro i hi
  split
  · have : i = n := by omega
    subst i
    exact h.trace hf hβ hinj hz
  · exact hz i (by omega)

/-- Reproduction from an operational decomposition on the fiber square.
Here `a` is the input side, `b` the output. -/
lemma reproducing_of_diagonal
    {a b : Z ⟶ Y} {d : Y ⟶ Z} {δ : Op d}
    (hf : BProper f) (sq : IsPullback b a f f)
    (ha : d ≫ a = 𝟙 Y) (hb : d ≫ b = 𝟙 Y) (hd : BProper d)
    (cut : (o.base sq).thenAs δ ha = unit Y)
    (exp : δ.post d (Category.comp_id _) =
      ∑ j ∈ Finset.range (n+1), A.pull b (ξ^j) * A.pull a (β j)) :
    Reproducing o ξ n β := by
  intro T U _ _ u v p s
  obtain ⟨w, t, hv⟩ := map_pb (a := u) s sq rfl
  subst v
  obtain ⟨e, hw, he⟩ := t.exists_lift (u ≫ d) (𝟙 T) (by simp [ha])
  have i : IsPullback u e d w :=
    .of_bot (by rw [ha, he]; exact .id_vert u) hw.symm t
  refine ⟨e, hd.base i, he, by rw [← Category.assoc, hw, Category.assoc, hb, Category.comp_id], ?_⟩
  intro x
  have c := thenAs_act (e := ha) (o.base sq) δ (hf.base sq).rep hd.rep
    t i he (.id_vert u) x
  rw [cut, unit_act, base_act] at c
  have p₀ : A.cap w (δ.post d (Category.comp_id _)) (o.act s x) = push e x := by
    rw [A.cap_apply, post_act δ hd (.id _) _ i (Category.comp_id _) i]
    exact congrArg (push e) c.symm
  rw [← p₀, exp, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, A.cap_pull, A.cap_pull, t.w, projPut, LinearMap.comp_apply, A.act_cap]
  rfl

end Op
end OAI.NumberTheory.Langlands.AG
