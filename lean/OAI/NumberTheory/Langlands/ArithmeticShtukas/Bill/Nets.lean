module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Cast
import OAI.NumberTheory.Langlands.MassSplit

/-!
# Finite cone nets
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill

open CategoryTheory

variable {D E : TriCat.{0}} {P : Price D} {Q : Price E}

private lemma near_of_retract (P : Price D) {x y : D}
    (h : Nonempty (Retract x y) ∨ Nonempty (Retract y x)) :
    ∃ u, D.ext x y u ∧ P.mass u ≤ |P.mass x - P.mass y| := by
  rcases h with ⟨⟨r⟩⟩ | ⟨⟨r⟩⟩
  · obtain ⟨u, _, t⟩ := D.cone r.i
    obtain ⟨e, -⟩ := t.iso_biprod r.retract
    refine ⟨_, t.ext, ?_⟩
    rw [P.mass_iso e, P.mass_biprod]
    simpa using le_abs_self (P.mass u)
  · obtain ⟨u, _, t⟩ := D.fiber r.r
    obtain ⟨_, split⟩ := t.splits_iff.mpr ⟨_, r.retract⟩
    obtain ⟨e, -⟩ := t.iso_biprod split
    obtain ⟨_, s⟩ := D.exists_susp u
    refine ⟨_, t.ext.rot s, ?_⟩
    rw [P.mass_iso e, P.mass_biprod, P.mass_susp s]
    simpa using le_abs_self (P.mass u)

/-- A mass-bounded family totally ordered (up to ties) by retraction
has finite nets: just take representatives on the one-dimensional
mass interval. -/
lemma netted_of_retract {s : Set D} {c : ℝ} (b : ∀ x ∈ s, P.mass x ≤ c)
    (total : ∀ x ∈ s, ∀ y ∈ s, Nonempty (Retract x y) ∨ Nonempty (Retract y x)) :
    Netted P s := by
  let : PseudoMetricSpace D := .induced P.mass inferInstance
  have iso : Isometry P.mass := fun _ _ => rfl
  have cover : s ⊆ P.mass ⁻¹' Set.Icc 0 c := fun x h => ⟨P.mass_nonneg x, b x h⟩
  have tb : TotallyBounded s := TotallyBounded.subset cover
    (totallyBounded_preimage iso.isUniformInducing isCompact_Icc.totallyBounded)
  intro ε pos
  obtain ⟨t, sub, fin, net⟩ := totallyBounded_iff_subset.mp tb _ (Metric.dist_mem_uniformity pos)
  refine ⟨t, sub, fin, fun x hx => ?_⟩
  obtain ⟨y, hy, near⟩ := Set.mem_iUnion₂.mp (net hx)
  obtain ⟨u, hu, m⟩ := near_of_retract P (total y (sub hy) x hx)
  have near' : dist y x ≤ ε := by rw [dist_comm]; exact le_of_lt near
  exact ⟨y, hy, u, hu, m.trans near'⟩

/-- Finite nets are preserved under bounded exact functors. -/
lemma Netted.image {s : Set D} (n : Netted P s)
    {F : D ⥤ E} (e : TriCat.Exact F) {c : ℝ}
    (b : ∀ x, Q.mass (F.obj x) ≤ c * P.mass x) :
    Netted Q (F.obj '' s) := by
  intro ε pos
  have hp : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t, sub, fin, net⟩ := n _ (div_pos pos hp)
  refine ⟨F.obj '' t, Set.image_mono sub, fin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, u, t, m⟩ := net x hx
  refine ⟨_, ⟨y, hy, rfl⟩, _, t.map e, (b u).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.mass_nonneg u)).trans
    ((le_div_iff₀' hp).mp m)

open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot

lemma coals_netted {X : RatSlot}
    (total : ∀ {x y}, X.Q.Icc 0 0 x → X.Q.Icc 0 0 y →
      Nonempty (Retract x y) ∨ Nonempty (Retract y x)) (c : ℝ) :
    Netted X.Q (Coals X c) :=
  netted_of_retract (fun _ hx => hx.2) (fun _ hx _ hy => total hx.1 hy.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill
