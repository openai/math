module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology

/-!
# Topology of series

Morphisms in `Formal C` for `C` a cost category carry the complete
pointwise cost topology. Also defines evaluation and recentering (the
latter via the affine substitution `ζ ↦ z + r ζ`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

noncomputable section

namespace BSD.P3.Vol.Formal

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
variable {X Y Z : Formal C} {A B : C}

instance : UniformSpace (X ⟶ Y) :=
  (inferInstance : UniformSpace (ℕ → (X.base ⟶ Y.base)))

instance : CompleteSpace (X ⟶ Y) :=
  (inferInstance : CompleteSpace (ℕ → (X.base ⟶ Y.base)))

instance : IsUniformAddGroup (X ⟶ Y) :=
  (inferInstance : IsUniformAddGroup (ℕ → (X.base ⟶ Y.base)))

instance : T2Space (X ⟶ Y) :=
  (inferInstance : T2Space (ℕ → (X.base ⟶ Y.base)))

variable {ι : Type*}

lemma tendsto_iff {f : ι → (X ⟶ Y)} {g : X ⟶ Y} {l : Filter ι} :
    Tendsto f l (𝓝 g) ↔ ∀ n : ℕ, Tendsto (fun i => f i n) l (𝓝 (g n)) :=
  tendsto_pi_nhds

lemma continuous_iff [TopologicalSpace ι] {f : ι → (X ⟶ Y)} :
    Continuous f ↔ ∀ n : ℕ, Continuous (fun i => f i n) :=
  continuous_pi_iff

lemma hasSum_iff {f : ι → (X ⟶ Y)} {g : X ⟶ Y} :
    HasSum f g ↔ ∀ n : ℕ, HasSum (fun i => f i n) (g n) :=
  Pi.hasSum

lemma summable_iff {f : ι → (X ⟶ Y)} :
    Summable f ↔ ∀ n : ℕ, Summable (fun i => f i n) :=
  Pi.summable

lemma tsum_apply {f : ι → (X ⟶ Y)} (hf : Summable f) (n : ℕ) :
    (∑' i, f i) n = ∑' i, f i n :=
  Pi.tsum_apply hf

lemma tendsto_comp {l : Filter ι} {f : ι → (X ⟶ Y)} {f' : X ⟶ Y}
    {g : ι → (Y ⟶ Z)} {g' : Y ⟶ Z}
    (hf : Tendsto f l (𝓝 f')) (hg : Tendsto g l (𝓝 g')) :
    Tendsto (fun i => f i ≫ g i) l (𝓝 (f' ≫ g')) := by
  rw [tendsto_iff] at hf hg ⊢
  intro n
  simp only [comp_apply]
  exact tendsto_finsetSum _ (fun p _ => tendsto_cost_comp (hf _) (hg _))

lemma continuous_comp [TopologicalSpace ι] {f : ι → (X ⟶ Y)} {g : ι → (Y ⟶ Z)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => f i ≫ g i :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_comp hf.continuousAt hg.continuousAt

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C]

instance [CostLinear 𝕜 C] : ContinuousSMul 𝕜 (X ⟶ Y) :=
  (inferInstance : ContinuousSMul 𝕜 (ℕ → (X.base ⟶ Y.base)))

/-- Evaluate a summable series at a scalar. -/
def eval (f : Series A B) (z : 𝕜) : A ⟶ B :=
  ∑' n : ℕ, z^n • f n

/-- Coefficient of `ζ^n` in `(z + r ζ)^m`. -/
def bin (z r : 𝕜) (m n : ℕ) : 𝕜 :=
  m.choose n * z^(m-n) * r^n

/-- Substitute `z + r ζ` for the parameter. -/
def center (f : Series A B) (z r : 𝕜) : Series A B :=
  fun n => ∑' m : ℕ, bin z r m n • f m

lemma center_apply (f : Series A B) (z r : 𝕜) (n : ℕ) :
    center f z r n = ∑' m : ℕ, bin z r m n • f m := rfl

@[simp] lemma center_apply_zero (f : Series A B) (z r : 𝕜) :
    center f z r 0 = eval f z := by simp [center_apply, bin, eval]

@[simp] lemma center_zero_apply (f : Series A B) (r : 𝕜) (n : ℕ) :
    center f 0 r n = r^n • f n := by
  rw [center_apply, tsum_eq_single n]
  · simp [bin]
  · intro m hm
    rcases lt_or_gt_of_ne hm with h|h
    · simp [bin, Nat.choose_eq_zero_of_lt h]
    · simp [bin, zero_pow (Nat.sub_ne_zero_of_lt h)]

@[simp] lemma eval_zero (f : Series A B) : eval f (0 : 𝕜) = f 0 := by
  rw [← center_apply_zero (r := 1), center_zero_apply]; simp

@[simp] lemma center_zero_one (f : Series A B) : center f (0 : 𝕜) 1 = f := by ext; simp

@[simp] lemma center_const (f : A ⟶ B) (z r : 𝕜) : center (const f) z r = const f := by
  ext n
  rw [center_apply, tsum_eq_single 0]
  · cases n <;> simp [bin]
  · intro m hm
    simp [const_apply, hm]

@[simp] lemma eval_const (f : A ⟶ B) (z : 𝕜) : eval (const f) z = f := by
  rw [← center_apply_zero (r := 1), center_const, const_apply_zero]

end BSD.P3.Vol.Formal

end
end OAI.NumberTheory.BirchSwinnertonDyer
