module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Point
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Verifying finite reads in the detection chase

Both properties are additive in the mask. It suffices to explain how to
read from a singleton target index; here we give the abstract criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat FM
open Filter
open scoped Topology ENNReal

variable {C : Type*} [Category C] [Abelian C]

variable {X Y S R : C}
variable {q : X ⟶ Y} {Q : S ⟶ S} {h : X ⟶ S}
    {p : X ⟶ X} {Δ : S ⟶ R} {α : X ⟶ R}

lemma responds_sum {ι : Type*} {s : Finset ι} {m : ι → (X ⟶ X)}
    (H : ∀ i ∈ s, Responds q Q h p Δ α (m i)) :
    Responds q Q h p Δ α (∑ i ∈ s, m i) := by
  intro Z x hx
  choose! b hb using fun i hi ↦ H i hi x hx
  refine ⟨∑ i ∈ s, b i, fun t ↦ ?_⟩
  simp only [ap_sum, map_sum]
  exact ⟨Finset.sum_congr rfl (fun i hi ↦ (hb i hi t).1),
    Finset.sum_congr rfl (fun i hi ↦ (hb i hi t).2.1),
    Finset.sum_congr rfl (fun i hi ↦ (hb i hi t).2.2)⟩

lemma predicts_sum {ι : Type*} {s : Finset ι} {m : ι → (S ⟶ S)}
    (H : ∀ i ∈ s, Predicts q Q h (m i)) :
    Predicts q Q h (∑ i ∈ s, m i) := by
  intro Z x hx
  choose! b hb using fun i hi ↦ H i hi x hx
  refine ⟨∑ i ∈ s, b i, fun t ↦ ?_⟩
  simp only [ap_sum, map_sum]
  exact ⟨Finset.sum_congr rfl (fun i hi ↦ (hb i hi t).1),
    fun z hz ↦ Finset.sum_congr rfl (fun i hi ↦ (hb i hi t).2 z hz)⟩

/-- Property needed just at the singleton target list, where Q is
itself identity minus flat. -/
structure Reads (q : X ⟶ Y) (Q : S ⟶ S) (h : X ⟶ S)
    (p : X ⟶ X) (Δ : S ⟶ R) (α : X ⟶ R) : Prop where
  mono : Mono Q
  solve : ∀ {Z : C} (x : Z ⟶ X), (∀ t, ap q (ap x t) = 0) → ∃ b : Z ⟶ S, ∀ t,
    ap p (ap x t) = ap x t ∧
    ap Q (ap b t) = ap h (ap x t) ∧
    ap Δ (ap b t) = ap α (ap x t)

lemma reads (Q' : R ⟶ R) (mono : Mono Q) (mono' : Mono Q')
    (comm : Q ≫ Δ = Δ ≫ Q') (delta_h : h ≫ Δ = α ≫ Q')
    (solve : ∀ x, ap q x = 0 → ap p x = x ∧ ∃ y, ap Q y = ap h x) :
    Reads q Q h p Δ α := by
  refine ⟨mono, ?_⟩
  intro Z x hx
  have zero : (x ≫ h) ≫ cokernel.π Q = 0 := ap_ext fun t ↦ by
    rw [ap_zero, ap_comp, ap_comp, FM.cokernel_iff]
    exact (solve _ (hx t)).2
  let b := Abelian.monoLift Q _ zero
  refine ⟨b, fun t ↦ ?_⟩
  have ht : ap Q (ap b t) = ap h (ap x t) := square (Abelian.monoLift_comp _ _ zero) t
  refine ⟨(solve _ (hx t)).1, ht, injective_ap Q' ?_⟩
  rw [← square comm, ht, square delta_h]

variable {X' Y' S' R' : C}
    {q' : X' ⟶ Y'} {Q' : S' ⟶ S'} {h' : X' ⟶ S'}
    {p' : X' ⟶ X'} {Δ' : S' ⟶ R'} {α' : X' ⟶ R'}

lemma Reads.responds (r : Reads q' Q' h' p' Δ' α')
    (π : X ⟶ X') (πY : Y ⟶ Y') (ι : X' ⟶ X)
    (ιS : S' ⟶ S) (ιR : R' ⟶ R)
    (πq : π ≫ q' = q ≫ πY)
    (ιp : ι ≫ p = p' ≫ ι)
    (ιh : ι ≫ h = h' ≫ ιS)
    (ια : ι ≫ α = α' ≫ ιR)
    (ιQ : ιS ≫ Q = Q' ≫ ιS)
    (ιΔ : ιS ≫ Δ = Δ' ≫ ιR) :
    Responds q Q h p Δ α (π ≫ ι) := by
  intro Z x hx
  obtain ⟨b, hb⟩ := r.solve (x ≫ π) (fun t ↦ by
    rw [ap_comp, square πq, hx, map_zero])
  refine ⟨b ≫ ιS, fun t ↦ ?_⟩
  obtain ⟨hp, hh, hd⟩ := hb t
  rw [ap_comp] at hp hh hd
  rw [ap_comp, ap_comp, square ιp, square ιQ, square ιh,
    square ιΔ, square ια, hp, hh, hd]
  exact ⟨rfl, rfl, rfl⟩

lemma Reads.predicts (r : Reads q' Q' h' p' Δ' α')
    (π : X ⟶ X') (πY : Y ⟶ Y') (πS : S ⟶ S')
    (ιS : S' ⟶ S)
    (πq : π ≫ q' = q ≫ πY)
    (πh : π ≫ h' = h ≫ πS)
    (πQ : πS ≫ Q' = Q ≫ πS)
    (ιQ : ιS ≫ Q = Q' ≫ ιS) :
    Predicts q Q h (πS ≫ ιS) := by
  intro Z x hx
  obtain ⟨b, hb⟩ := r.solve (x ≫ π) (fun t ↦ by
    rw [ap_comp, square πq, hx, map_zero])
  refine ⟨b ≫ ιS, fun t ↦ ?_⟩
  have hh := (hb t).2.1
  rw [ap_comp, square πh] at hh
  constructor
  · rw [ap_comp, ap_comp, square ιQ, hh]
  · intro z hz
    have : ap πS z = ap b t :=
      (FM.mono_iff_injective _).mp r.mono (by rw [square πQ, hz, hh])
    rw [ap_comp, this, ap_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
