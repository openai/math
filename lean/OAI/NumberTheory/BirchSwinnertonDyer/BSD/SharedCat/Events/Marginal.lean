module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Marginals

Events on a product induce commuting systems of events on each factor. In the countably
additive case, marginals characterize the joint system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Function MeasurableSpace

namespace BSD.SharedCat.Events

variable {R S : Type*} [Ring R] [Ring S]
variable {ι : Type*} {X : ι → Type*} [m : ∀ i, MeasurableSpace (X i)]
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]


section Pi

variable (E : Events (∀ i, X i) R)

/-- Marginal on one factor. -/
def marginal (i : ι) : Events (X i) R := E.push _ (measurable_pi_apply i)

theorem marginal_apply (i : ι) {s} (hs : MeasurableSet s) :
    E.marginal i s = E (eval i ⁻¹' s) :=
  E.push_apply _ _ hs

theorem commutes_marginal (i : ι) : E.Commutes (E.marginal i) :=
  E.commutes_self.push_right _ _

theorem marginal_commutes (i j : ι) : (E.marginal i).Commutes (E.marginal j) :=
  (E.commutes_marginal j).push_left _ _

@[simp] theorem marginal_map (φ : R →+* S) (i : ι) :
    (E.map φ).marginal i = (E.marginal i).map φ :=
  (E.push_map _ _ _).symm

@[simp] theorem marginal_push (F : Events A R) (f : A → ∀ i, X i) (hf : Measurable f) (i : ι) :
    (F.push f hf).marginal i = F.push (fun a => f a i) (measurable_pi_iff.mp hf i) :=
  F.push_push _ _ _ _

theorem apply_pi_finset (I : Finset ι) {s : ∀ i, Set (X i)}
    (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    E ((I : Set ι).pi s) = I.noncommProd (fun i => E.marginal i (s i))
      (fun _ _ _ _ _ => E.marginal_commutes _ _ _ _) := by
  have h : ∀ i ∈ I, MeasurableSet (eval i ⁻¹' s i) :=
    fun i hi => measurable_pi_apply i (hs i hi)
  rw [Set.pi_def]
  exact (E.biInter_finset I h).trans
    (Finset.noncommProd_congr rfl (fun i hi => (E.marginal_apply i (hs i hi)).symm) _)

variable [TopologicalSpace R] {E}

theorem IsCountablyAdditive.marginal (hE : E.IsCountablyAdditive) (i : ι) :
    (E.marginal i).IsCountablyAdditive :=
  hE.push _ _

variable [T2Space R]

theorem IsCountablyAdditive.ext_pi (hE : E.IsCountablyAdditive)
    {F : Events (∀ i, X i) R} (hF : F.IsCountablyAdditive)
    (h : ∀ i, E.marginal i = F.marginal i) : E = F := by
  apply hE.ext hF pi_eq_generateFrom_projections
  rintro _ ⟨i, s, hs, rfl⟩
  rw [← E.marginal_apply i hs, ← F.marginal_apply i hs, h]

variable [SeparatelyContinuousMul R]

theorem IsCountablyAdditive.commutesWith_pi (hE : E.IsCountablyAdditive)
    {a : R} (h : ∀ i, (E.marginal i).CommutesWith a) : E.CommutesWith a := by
  apply hE.commutesWith pi_eq_generateFrom_projections
  rintro _ ⟨i, s, hs, rfl⟩
  rw [← E.marginal_apply i hs]
  exact h i s

theorem IsCountablyAdditive.commutes_pi (hE : E.IsCountablyAdditive)
    {F : Events A R} (h : ∀ i, (E.marginal i).Commutes F) : E.Commutes F :=
  fun s t => hE.commutesWith_pi (fun i x => h i x t) s

end Pi

section Prod

variable (E : Events (A × B) R)

/-- First marginal. -/
def fst : Events A R := E.push _ measurable_fst

/-- Second marginal. -/
def snd : Events B R := E.push _ measurable_snd

theorem fst_apply {s} (hs : MeasurableSet s) : E.fst s = E (Prod.fst ⁻¹' s) :=
  E.push_apply _ _ hs

theorem snd_apply {s} (hs : MeasurableSet s) : E.snd s = E (Prod.snd ⁻¹' s) :=
  E.push_apply _ _ hs

theorem apply_prod {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s ×ˢ t) = E.fst s * E.snd t := by
  rw [E.fst_apply hs, E.snd_apply ht]
  exact E.inter (measurable_fst hs) (measurable_snd ht)

theorem commutes_fst : E.Commutes E.fst := E.commutes_self.push_right _ _

theorem commutes_snd : E.Commutes E.snd := E.commutes_self.push_right _ _

theorem commutes_fst_snd : E.fst.Commutes E.snd := E.commutes_snd.push_left _ _

@[simp] theorem fst_map (φ : R →+* S) : (E.map φ).fst = E.fst.map φ :=
  (E.push_map _ _ _).symm

@[simp] theorem snd_map (φ : R →+* S) : (E.map φ).snd = E.snd.map φ :=
  (E.push_map _ _ _).symm

@[simp] theorem fst_push (F : Events C R) (f : C → A × B) (hf : Measurable f) :
    (F.push f hf).fst = F.push _ hf.fst :=
  F.push_push _ _ _ _

@[simp] theorem snd_push (F : Events C R) (f : C → A × B) (hf : Measurable f) :
    (F.push f hf).snd = F.push _ hf.snd :=
  F.push_push _ _ _ _

variable [TopologicalSpace R] {E}

theorem IsCountablyAdditive.fst (hE : E.IsCountablyAdditive) :
    E.fst.IsCountablyAdditive :=
  hE.push _ _

theorem IsCountablyAdditive.snd (hE : E.IsCountablyAdditive) :
    E.snd.IsCountablyAdditive :=
  hE.push _ _

variable [T2Space R]

theorem IsCountablyAdditive.ext_prod (hE : E.IsCountablyAdditive)
    {F : Events (A × B) R} (hF : F.IsCountablyAdditive)
    (h₁ : E.fst = F.fst) (h₂ : E.snd = F.snd) : E = F := by
  apply hE.ext hF generateFrom_prod.symm
  rintro _ ⟨s, (hs : MeasurableSet s), t, (ht : MeasurableSet t), rfl⟩
  rw [E.apply_prod hs ht, F.apply_prod hs ht, h₁, h₂]

variable [SeparatelyContinuousMul R]

theorem IsCountablyAdditive.commutesWith_prod (hE : E.IsCountablyAdditive)
    {a : R} (h₁ : E.fst.CommutesWith a) (h₂ : E.snd.CommutesWith a) : E.CommutesWith a := by
  apply hE.commutesWith generateFrom_prod.symm
  rintro _ ⟨s, (hs : MeasurableSet s), t, (ht : MeasurableSet t), rfl⟩
  rw [E.apply_prod hs ht]
  exact (h₁ s).mul_left (h₂ t)

theorem IsCountablyAdditive.commutes_prod (hE : E.IsCountablyAdditive)
    {F : Events C R} (h₁ : E.fst.Commutes F) (h₂ : E.snd.Commutes F) : E.Commutes F :=
  fun s t => hE.commutesWith_prod (fun x => h₁ x t) (fun x => h₂ x t) s

end Prod

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
