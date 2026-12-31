module

import Mathlib.RingTheory.LocalProperties.Reduced

public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.StalkBasic

/-!
# Reducedness on opens, charts and stalks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k} {X Y : Space k}

lemma OpenImm.red_iff {f : X ⟶ Y} (hf : OpenImm f) (s : X A) (T : Set Y.Pt) :
    (X.red (ptMap f ⁻¹' T)).mem s ↔ (Y.red T).mem (f.app s) := by
  refine ⟨map_mem_red f (fun _ h => h), ?_⟩
  rw [mem_red, mem_red]
  intro h
  apply h.bind
  rintro B φ ⟨C, hC, u, hu, ψ, e⟩
  apply ZLocal.fpqc
  intro p
  have hp : point u (primeMap ψ p) ∈ Set.range (ptMap f) := by
    rw [← point_map, e, ← f.naturality, ← ptMap_point]
    exact Set.mem_range_self _
  have ne : Near (primeMap ψ p)
      (fun i => ∃ v, f.app v = Y.map i u) := by
    apply Near.of_open (hf.isOpen.preimage (continuous_point u)) hp
    intro _ i hi
    exact hf.exists_lift_point _ (fun q => by rw [point_map]; exact hi q)
  obtain ⟨a, ha, v, hv⟩ := ne.exists_away
  refine ⟨ψ a, ha, ?_⟩
  intro _ τ hτ
  obtain ⟨σ, hσ⟩ := exists_liftAway a (ψ ≫ τ) hτ
  refine ⟨_, inferInstanceAs (IsReduced (Localization.Away a)), v, ?_, σ, ?_⟩
  · intro q
    change ptMap f _ ∈ T
    rw [ptMap_point, hv, point_map]
    apply hu
  · have := hf.mono
    apply app_injective f
    rw [f.naturality, hv, ← map_comp, hσ, map_comp, e, f.naturality, map_comp]

lemma OpenImm.reduced {f : X ⟶ Y} (hf : OpenImm f) (h : Reduced Y) : Reduced X :=
  fun _ s => (hf.red_iff s _).mpr (h _)

lemma IsChart.isReduced {s : X A} (hs : IsChart s) (h : Reduced X) :
    IsReduced A := by
  have hx : Reduced (Spec A) := OpenImm.reduced hs h
  constructor
  intro a ha
  apply FLocal.ring_eq
  apply ((mem_red _).mp (hx (𝟙 A))).mono
  rintro B φ ⟨C, hC, u, -, ψ, e⟩
  change A ⟶ C at u
  change u ≫ ψ = φ at e
  rw [map_zero, ← e]
  have : u a = 0 := (ha.map u.hom).eq_zero
  change ψ (u a) = 0
  rw [this, map_zero]

lemma Reduced.stalk [IsScheme X] (h : Reduced X) (x : X.Pt) : IsReduced (AG.stalk x) := by
  obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  have := hs.isReduced h
  have : IsReduced (atAlg p) :=
    inferInstanceAs (IsReduced (Localization.AtPrime p.asIdeal))
  exact isReduced_of_injective _
    (CommAlgCat.algEquivOfIso (hs.stalkIso p)).injective

end OAI.NumberTheory.Langlands.AG
