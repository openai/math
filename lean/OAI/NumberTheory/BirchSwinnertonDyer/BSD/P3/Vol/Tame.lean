module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Tame arrows

In a cost category, a tame arrow is one satisfying the polynomial
weight bound individually.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open CategoryTheory BSD.Bound

section

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y Z : C}

/-- The polynomial cost bound for explicit, non-family arrows. -/
def Tame (f : X ⟶ Y) : Prop :=
  Weight (fun _ : Unit => 0) (fun _ => 0) (fun _ => f)

namespace Tame

variable {f g : X ⟶ Y}

lemma id (X : C) : Tame (𝟙 X) := ScaledWeight.id

lemma zero : Tame (0 : X ⟶ Y) := ScaledWeight.zero

lemma neg (hf : Tame f) : Tame (-f) := ScaledWeight.neg hf

lemma add (hf : Tame f) (hg : Tame g) : Tame (f + g) := ScaledWeight.add hf hg

lemma sub (hf : Tame f) (hg : Tame g) : Tame (f - g) := ScaledWeight.sub hf hg

lemma comp {g : Y ⟶ Z} (hf : Tame f) (hg : Tame g) : Tame (f ≫ g) :=
  (ScaledWeight.comp hf hg).of_le fun _ => (add_zero _).le

lemma smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (c : 𝕜) (hf : Tame f) : Tame (c • f) :=
  ScaledWeight.smul_moderate hf (Moderate.const _ _)

lemma sum {ι : Type*} {f : ι → (X ⟶ Y)} {s : Finset ι}
    (hf : ∀ i ∈ s, Tame (f i)) : Tame (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Tame (0 : X ⟶ Y))
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf _ (Finset.mem_insert_self ..))
      (ih fun i hi' => hf _ (Finset.mem_insert_of_mem hi'))

lemma one : Tame (1 : End X) := id X

lemma mul {f g : End X} (hf : Tame f) (hg : Tame g) : Tame (f * g) :=
  hg.comp hf

lemma pow {f : End X} (hf : Tame f) (n : ℕ) : Tame (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

lemma weight {ι : Type*} (hf : Tame f) (u : ι → ℝ) :
    Weight u (fun _ => 0) (fun _ => f) :=
  (ScaledWeight.reindex hf (fun _ : ι => ())).mono (Poly.const _ _)

lemma of_ocost_zero {w : ℝ} (h : ocost f w = 0) : Tame f :=
  (ScaledWeight.of_ocost_zero (fun _ => h)).of_le_add
    (Poly.const _ w) (fun _ => (zero_add _).ge)

lemma of_ocost_le (hf : Tame f)
    {D : Type*} [Category D] [Preadditive D] [CostCat D] {X Y : D} {g : X ⟶ Y}
    (h : ∀ t, ocost g t ≤ ocost f t) :
    Tame g :=
  ScaledWeight.of_ocost_le hf (fun _ => h)

end Tame
end

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i} {u T w : ι → ℝ} {F : ∀ i, X i ⟶ Y i}

lemma ScaledWeight.tame (h : ScaledWeight u T w F) (i : ι) : Tame (F i) :=
  ((h.reindex (fun _ : Unit => i)).weight (Poly.const _ _) (Poly.const _ _)).of_le_add
    (Poly.const _ (w i)) (fun _ => (zero_add _).ge)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
