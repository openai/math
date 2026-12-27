module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.MatrixKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# Tensor rule for kernel columns

Under suitable left exactness, membership in the tensor column
is given by the matrix equations on each side.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Patch

variable {C : Type*} [Category* C]
variable {s t : Type}
variable {A X D : C}

def Detects (f : s → (A ⟶ X)) : Prop :=
  ∀ {B} {g h : B ⟶ A}, (∀ i, g ≫ f i = h ≫ f i) → g = h

def InColumn (f : s → (A ⟶ X)) (g : s → (D ⟶ X)) : Prop :=
  ∃ h, ∀ i, h ≫ f i = g i

theorem inColumn_self (f : s → (A ⟶ X)) : InColumn f f := ⟨𝟙 _, by simp⟩


variable {f : s → (A ⟶ X)}

theorem Detects.iso {A' X' : C} {f' : t → (A' ⟶ X')}
    (df : Detects f) (df' : Detects f')
    (e : s ≃ t) (σ : X ≅ X')
    (h : ∀ {D} (g : s → (D ⟶ X)) (g' : t → (D ⟶ X')),
      (∀ i, g' (e i) = g i ≫ σ.hom) → (InColumn f g ↔ InColumn f' g')) :
    ∃ δ : A ≅ A', ∀ i, δ.hom ≫ f' (e i) = f i ≫ σ.hom := by
  obtain ⟨d, hd⟩ := (h f (fun j => f (e.symm j) ≫ σ.hom) (by simp)).mp (inColumn_self f)
  obtain ⟨c, hc⟩ := (h (fun i => f' (e i) ≫ σ.inv) f' (by simp)).mpr (inColumn_self f')
  dsimp only at hc hd
  refine ⟨⟨d, c, df (fun i => ?_), df' (fun i => ?_)⟩, fun i => by simpa using hd (e i)⟩
  · rw [Category.assoc, hc, ← Category.assoc, hd]; simp
  · rw [Category.assoc, hd, ← Category.assoc, hc]; simp

namespace MatrixKernel

variable [Abelian C] [Fintype s]
variable {u : Type} {X' : u → C} {M : ∀ k : u, s → (X ⟶ X' k)}
variable (hf : MatrixKernel f M)
include hf

theorem detects : Detects f := fun h => hf.ext h

theorem inColumn (g : s → (D ⟶ X)) :
    InColumn f g ↔ ∀ k, ∑ i, g i ≫ M k i = 0 :=
  ⟨by rintro ⟨a, h⟩; simpa [h] using hf.comp_zero a, hf.lift g⟩

variable {C' E : Type*} [Category* C'] [Category* E] [Abelian C'] [Preadditive E]
variable {B Y : C'} {g : t → (B ⟶ Y)}
variable {H : E}

theorem inColumn_left (μ : BiAdd C C' E) {p : s × t → (H ⟶ μ.obj X Y)}
    (h : InColumn (fun ij : s × t => μ.map (f ij.1) (g ij.2)) p) (k : u) (j : t) :
    ∑ i, p (i,j) ≫ μ.map (M k i) (𝟙 _) = 0 := by
  obtain ⟨b, hb⟩ := h
  simp only [← hb, Category.assoc, μ.comp_map, Category.comp_id, ← Preadditive.comp_sum]
  change b ≫ ∑ i, μ.mapAdd₁ (g j) (f i ≫ M k i) = _
  rw [← map_sum, hf.zero, map_zero]; simp

variable [Fintype t]
variable {v : Type} [Finite u] [Finite v] {Y' : v → C'} {N : ∀ l : v, t → (Y ⟶ Y' l)}
variable (hg : MatrixKernel g N)
include hg

variable (μ : BiAdd C C' E)
variable [∀ y, PreservesFiniteLimits (μ.right y)] [PreservesFiniteLimits (μ.left A)]

set_option backward.isDefEq.respectTransparency false
theorem detects_tensor : Detects (fun ij : s × t => μ.map (f ij.1) (g ij.2)) := by
  intro _ _ _ h
  apply (hg.map (μ.left A)).ext
  intro j
  apply (hf.map (μ.right Y)).ext
  intro i
  simpa [μ.comp_map] using h (i,j)

theorem inColumn_tensor (p : s × t → (H ⟶ μ.obj X Y)) :
    InColumn (fun ij : s × t => μ.map (f ij.1) (g ij.2)) p ↔
      (∀ k j, ∑ i, p (i,j) ≫ μ.map (M k i) (𝟙 _) = 0) ∧
        (∀ l i, ∑ j, p (i,j) ≫ μ.map (𝟙 _) (N l j) = 0) := by
  constructor
  · intro h
    refine ⟨hf.inColumn_left μ h,
      hg.inColumn_left μ.flip (g := f) (p := fun ji => p ji.swap) ?_⟩
    obtain ⟨b, hb⟩ := h
    exact ⟨b, fun ji => hb ji.swap⟩
  · rintro ⟨hl, hr⟩
    choose b hb using fun j =>
      (hf.map (μ.right Y)).lift (fun i => p (i,j)) (fun k => hl k j)
    have w (l) : ∑ j, b j ≫ μ.map (𝟙 _) (N l j) = 0 := by
      refine (hf.map (μ.right _)).ext fun i => ?_
      specialize hr l i
      simp_rw [← hb] at hr
      simpa [Preadditive.sum_comp, μ.comp_map] using hr
    obtain ⟨a,ha⟩ := (hg.map (μ.left A)).lift b w
    refine ⟨a, fun (i,j) => ?_⟩
    rw [← hb, ← ha]
    simp [μ.comp_map]

end MatrixKernel
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
