module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.RCLike.Basic

/-!
# Rescaling depth matrices

Raw change of sequence gauges. Used also with very large log
radii, not necessarily resulting in propagators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth.Mat

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
  (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] {X Y Z W : DSeq C}

/-- Express a matrix in gauges `p` and `q`, where a larger value means a larger ball. -/
def rescale (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) : Mat X Y :=
  .of fun i j => (Real.exp (p j - q i) : 𝕜) • F i j

theorem rescale_apply (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) (i j) :
    F.rescale 𝕜 p q i j = (Real.exp (p j - q i) : 𝕜) • F i j := rfl

variable (p : X.ι → ℝ) (q : Y.ι → ℝ) (r : Z.ι → ℝ) (s : W.ι → ℝ)

theorem rescale_zero : (0 : Mat X Y).rescale 𝕜 p q = 0 := by
  ext; simp [rescale_apply]

theorem rescale_add (F G : Mat X Y) :
    (F + G).rescale 𝕜 p q = F.rescale 𝕜 p q + G.rescale 𝕜 p q := by
  ext; simp [rescale_apply]

theorem rescale_neg (F : Mat X Y) :
    (-F).rescale 𝕜 p q = -F.rescale 𝕜 p q := by
  ext; simp [rescale_apply]

theorem rescale_smul (a : 𝕜) (F : Mat X Y) :
    (a • F).rescale 𝕜 p q = a • F.rescale 𝕜 p q := by
  ext; simp [rescale_apply, smul_comm a]

theorem rescale_sum (I : Type*) (t : Finset I) (F : I → Mat X Y) :
    (∑ i ∈ t, F i).rescale 𝕜 p q = ∑ i ∈ t, (F i).rescale 𝕜 p q := by
  ext; simp [rescale_apply, Finset.smul_sum]

theorem rescale_id :
    (id X).rescale 𝕜 p p = id X := by
  ext i j
  by_cases h : i = j
  · subst j; simp [rescale_apply]
  · simp [rescale_apply, id_ne h]

theorem rescale_base (F : Mat X Y) :
    F.rescale 𝕜 (fun _ => 0) (fun _ => 0) = F := by
  ext; simp [rescale_apply]

theorem rescale_rescale (F : Mat X Y) (p' q') :
    (F.rescale 𝕜 p q).rescale 𝕜 p' q' = F.rescale 𝕜 (p'+p) (q'+q) := by
  ext; simp only [rescale_apply, smul_smul, ← RCLike.ofReal_mul, ← Real.exp_add, Pi.add_apply,
    sub_add_sub_comm]

theorem rescale_cancel (F : Mat X Y) :
    (F.rescale 𝕜 p q).rescale 𝕜 (-p) (-q) = F := by
  rw [rescale_rescale, neg_add_cancel, neg_add_cancel]
  exact rescale_base 𝕜 _

theorem rescale_comp_pair (F : Mat X Y) (G : Mat Y Z) (i j k) :
    F.rescale 𝕜 p q k j ≫ G.rescale 𝕜 q r i k =
      (Real.exp (p j - r i) : 𝕜) • (F k j ≫ G i k) := by
  rw [rescale_apply, rescale_apply, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← RCLike.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel]

variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
variable {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}

theorem HasComp.rescale {K : Mat X Z} (h : F.HasComp G K) :
    (F.rescale 𝕜 p q).HasComp (G.rescale 𝕜 q r) (K.rescale 𝕜 p r) := by
  intro i j
  simp only [rescale_comp_pair]
  rw [rescale_apply]
  exact (h i j).const_smul _

theorem Pair.rescale (h : F.Pair G) :
    (F.rescale 𝕜 p q).Pair (G.rescale 𝕜 q r) :=
  (h.hasComp.rescale 𝕜 p q r).pair

theorem pair_rescale :
    (F.rescale 𝕜 p q).Pair (G.rescale 𝕜 q r) ↔ F.Pair G :=
  ⟨fun h => by simpa only [rescale_cancel] using h.rescale 𝕜 (-p) (-q) (-r),
   fun h => h.rescale 𝕜 p q r⟩

theorem Pair.rescale_comp (h : F.Pair G) :
    (F.comp G).rescale 𝕜 p r = (F.rescale 𝕜 p q).comp (G.rescale 𝕜 q r) :=
  (h.hasComp.rescale 𝕜 p q r).eq.symm

theorem Triple.rescale (h : F.Triple G H) :
    (F.rescale 𝕜 p q).Triple (G.rescale 𝕜 q r) (H.rescale 𝕜 r s) := by
  intro i j
  apply ((h i j).const_smul (Real.exp (p j - s i) : 𝕜)).congr
  intro t
  rw [rescale_comp_pair, rescale_apply, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← RCLike.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel]

theorem triple_rescale :
    (F.rescale 𝕜 p q).Triple (G.rescale 𝕜 q r) (H.rescale 𝕜 r s) ↔ F.Triple G H :=
  ⟨fun h => by simpa only [rescale_cancel] using h.rescale 𝕜 (-p) (-q) (-r) (-s),
   fun h => h.rescale 𝕜 p q r s⟩

end BSD.Depth.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
