module
public import OAI.NumberTheory.BSD.AG.Coh.Clean
public import OAI.NumberTheory.BSD.AG.Coh.TensorSplit
public import OAI.NumberTheory.BSD.AG.VB.Pi

/-!
# Retracts of finite sums

If the identity is a sum of composites through other bundles,
the same holds on sections or cohomology. Stability of sections,
acyclicity, cleanness can all be transferred through such a splitting.
As a special case we get these results for finite direct sums.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

variable {X Y : Space} {A : Type} [CommRing A] [Over A X]

section
variable {ι : Type*} [Fintype ι] {E : VB X} {F : ι → VB X}

def Splits (p : ∀ i, E ⟶ᵥ F i) (q : ∀ i, F i ⟶ᵥ E) : Prop :=
  ∑ i, (q i).comp (p i) = E.id

namespace Splits

variable {p : ∀ i, E ⟶ᵥ F i} {q : ∀ i, F i ⟶ᵥ E}

theorem pull (h : Splits p q) (f : AG.Hom Y X) :
    Splits (fun i ↦ (p i).pull f) (fun i ↦ (q i).pull f) := by
  unfold Splits at h ⊢
  simp only [← Hom.comp_pull, ← Hom.sum_pull, h, Hom.id_pull]

theorem Γ (h : Splits p q) :
    SumSplit (fun i ↦ (p i).Γ) (fun i ↦ (q i).Γ) := by
  have e := congrArg (Hom.ΓLinear E E) h
  rw [map_sum] at e
  change ∑ i, ((q i).comp (p i)).Γ = E.id.Γ at e
  simpa only [SumSplit, Hom.comp_Γ, Hom.id_Γ] using e

theorem H (h : Splits p q) (n : ℕ) :
    SumSplit (fun i ↦ (p i).H n) (fun i ↦ (q i).H n) := by
  unfold Splits at h
  unfold SumSplit
  simp only [← Hom.comp_H, ← Hom.sum_H, h, Hom.id_H]

variable (A) in
theorem Γbase (h : Splits p q) :
    SumSplit (fun i ↦ (p i).Γbase A) (fun i ↦ (q i).Γbase A) :=
  h.Γ.restrictScalars A

variable (A) in
theorem Hbase (h : Splits p q) (n : ℕ) :
    SumSplit (fun i ↦ (p i).Hbase A n) (fun i ↦ (q i).Hbase A n) :=
  (h.H n).restrictScalars A

theorem van (h : Splits p q) {n} (hv : ∀ i, Subsingleton ((F i).H n)) :
    Subsingleton (E.H n) :=
  (h.H n).subsingleton hv

theorem acyclic (h : Splits p q) (hv : ∀ i, (F i).Acyclic) : E.Acyclic :=
  fun n ↦ h.van (fun i ↦ hv i n)

theorem fiberZero (h : Splits p q) {n} (hv : ∀ i, (F i).FiberZero A n) : E.FiberZero A n :=
  fun c ↦ (h.pull _).van (fun i ↦ hv i c)

theorem stableSections (h : Splits p q) (hv : ∀ i, (F i).StableSections A) :
    E.StableSections A where
  finite := (h.Γbase A).finite (fun i ↦ (hv i).finite)
  proj := (h.Γbase A).projective (fun i ↦ (hv i).proj)
  bc := by
    intro B _ σ Y _ f c
    exact (h.Γbase A).bc ((h.pull f).Γbase B) _ (fun i ↦ (F i).ΓpullBase c.overMap)
      (fun i ↦ (p i).Γpull_Γ f) (fun i ↦ (q i).Γpull_Γ f) (fun i ↦ (hv i).bc c)

theorem clean (h : Splits p q) (hv : ∀ i, (F i).Clean A) : E.Clean A where
  toStableSections := h.stableSections (fun i ↦ (hv i).toStableSections)
  acyclic_pull c := (h.pull _).acyclic (fun i ↦ (hv i).acyclic_pull c)

end Splits
end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : ι → VB X}

theorem splits_pi (F : ι → VB X) : Splits (proj F) (single F) := sum_single_comp_proj F

theorem van_pi {n} (h : ∀ i, Subsingleton ((F i).H n)) : Subsingleton ((pi F).H n) :=
  (splits_pi F).van h

theorem Acyclic.pi (h : ∀ i, (F i).Acyclic) : (pi F).Acyclic :=
  (splits_pi F).acyclic h

theorem FiberZero.pi {n} (h : ∀ i, (F i).FiberZero A n) : (pi F).FiberZero A n :=
  (splits_pi F).fiberZero h

theorem StableSections.pi (h : ∀ i, (F i).StableSections A) : (pi F).StableSections A :=
  (splits_pi F).stableSections h

theorem Clean.pi (h : ∀ i, (F i).Clean A) : (pi F).Clean A :=
  (splits_pi F).clean h

def piHEquiv (F : ι → VB X) (n : ℕ) :
    (pi F).H n ≃ₗ[O X] ∀ i, (F i).H n :=
  LinearEquiv.ofBijective _ <| ((splits_pi F).H n).pi_bijective
    (fun i x ↦ by rw [← LinearMap.comp_apply, ← Hom.comp_H, proj_single, Hom.id_H]; rfl)
    (fun i j h x ↦ by
      rw [← LinearMap.comp_apply, ← Hom.comp_H, proj_single_of_ne F h, Hom.zero_H]; rfl)

theorem piHEquiv_apply {n} (x : (pi F).H n) (i) : piHEquiv F n x i = (proj F i).H n x :=
  rfl

end OAI.NumberTheory.BSD.AG.VB
