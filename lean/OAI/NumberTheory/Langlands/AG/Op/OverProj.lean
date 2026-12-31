module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
public import OAI.NumberTheory.Langlands.AG.Strong

/-!
# Operations over projective bundles

We transport the operational triangular basis via the strong orientation.
In particular this shows that every homogeneous class is pulled from the base
modulo the hyperplane class.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Op

open CategoryTheory Limits

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S] [HasPullbacks S]
  {X Y Z : S} {f : Y ⟶ X}

def capIn (ξ : A X) (f : Y ⟶ X) : Op f →ₗ[ℚ] Op f :=
  thenAsₗ (Category.comp_id f) ξ

lemma HasDegree.capIn {ξ : A X} {β : Op f} {i j : ℤ} (hb : β.HasDegree i)
    (hx : ξ.HasDegree j) : (Op.capIn ξ f β).HasDegree (j + i) :=
  hx.thenAs hb _

lemma capIn_eq_capOut (rf : BRep f) (ξ : A X) (β : Op f) :
    capIn ξ f β = capOut (A.pull f ξ) f β := by
  have e := interchange β ξ rf (.id _) (.id_horiz f)
    (Category.id_comp _) (Category.comp_id _)
  rw [base_id] at e
  exact e

lemma capIn_base {W : S} {p : Z ⟶ X} {q : W ⟶ Z} {r : W ⟶ Y}
    (s : IsPullback r q f p) (rf : BRep f) (ξ : A X) (β : Op f) :
    (capIn ξ f β).base s = capIn (A.pull p ξ) q (β.base s) :=
  thenAs_base (e := Category.comp_id _) ξ β (.id _) rf
    (.id_vert p) s (Category.comp_id _) s

lemma capIn_mul (rf : BRep f) (ξ η : A X) (β : Op f) :
    capIn (ξ * η) f β = capIn η f (capIn ξ f β) :=
  assoc η ξ β (.id _) (.id _) rf (Category.id_comp _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _)

lemma capIn_one (rf : BRep f) (β : Op f) :
    capIn 1 f β = β := unit_thenAs _ rf

lemma capIn_neg (ξ : A X) (β : Op f) :
    capIn (-ξ) f β = -(capIn ξ f β) := by
  simp only [capIn, map_neg, LinearMap.neg_apply]

lemma thenAs_capOut {g : Z ⟶ Y} {l : Z ⟶ X}
    (rf : BRep f) (rg : BRep g) (α : Op f) (β : Op g) (ξ : A Z) (e : g ≫ f = l) :
    α.thenAs (capOut ξ g β) e = capOut ξ l (α.thenAs β e) :=
  (assoc α β ξ rf rg (.id _) e (Category.id_comp _) (Category.id_comp _) e).symm

variable {E : S} {q : E ⟶ X} {ze : Z ⟶ E} {qz : Z ⟶ Y} {Q : Op q} {ξ : A E} {m : ℕ}

/-- The operational projective bundle expansion, with arbitrary support. -/
theorem ProjLaw.capIn_expansion (h : Q.ProjLaw ξ m)
    (strong : Q.Strong (1 - m)) (dξ : ξ.HasDegree 1)
    (rf : BRep f) (s : IsPullback qz ze f q)
    {B : Op ze} {k : ℤ} (deg : B.HasDegree k) :
    ∃ a : ℕ → Op f, (∑ i ∈ Finset.range m, capIn (ξ ^ i) ze ((a i).base s)) = B ∧
      ∀ i < m, (a i).HasDegree (k - i) := by
  have hz := h.base s.flip
  obtain ⟨a, eq⟩ := (hz.ops rf s.w).spanning (Q.thenOp B)
  refine ⟨a, strong.cancel (rf.base s) rfl ?_, fun i hi => ?_⟩
  · rw [← thenAsₗ_apply, map_sum]
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [thenAsₗ_apply, capIn_eq_capOut (rf.base s), thenAs_capOut h.proper.rep (rf.base s),
      map_pow, interchange (a i) Q rf h.proper.rep s s.w rfl]
    rfl

  · have := hz.coeff_degree (strong.degree.base _) (dξ.pull _) rf s.w a (d := 1 - m + k)
        (by rw [eq]; exact strong.degree.thenAs deg rfl) i hi
    convert this using 1
    omega

/-- Every homogeneous operation on the projective bundle is pulled from the base
modulo the hyperplane class. -/
theorem ProjLaw.mod_hyperplane (h : Q.ProjLaw ξ m) (pos : 0 < m)
    (strong : Q.Strong (1 - m)) (dξ : ξ.HasDegree 1)
    (rf : BRep f) (s : IsPullback qz ze f q)
    {B : Op ze} {k : ℤ} (deg : B.HasDegree k) :
    ∃ T : Op f, ∃ κ : Op ze, T.HasDegree k ∧ κ.HasDegree (k - 1) ∧
      B = T.base s - capIn ξ ze κ := by
  cases m with
  | zero => omega
  | succ r =>
    obtain ⟨a, eq, da⟩ := h.capIn_expansion strong dξ rf s deg
    refine ⟨a 0, -(∑ i ∈ Finset.range r, capIn (ξ ^ i) ze ((a (i+1)).base s)), ?_, ?_, ?_⟩
    · simpa using da 0 pos
    · rw [← mem_graded]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [mem_graded]
      convert ((da (i+1) (by omega)).base s).capIn (dξ.pow i) using 1
      omega
    · rw [map_neg, map_sum, sub_neg_eq_add, ← eq, Finset.sum_range_succ', pow_zero,
        capIn_one (rf.base s), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, capIn_mul (rf.base s)]

end OAI.NumberTheory.Langlands.AG.Op
