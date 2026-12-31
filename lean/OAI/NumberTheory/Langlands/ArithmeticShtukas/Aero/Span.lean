module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole

/-!
# A finite orbit span by negative, ordered moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

private lemma separate {ι : Type} [Finite ι] {n : ℕ} (k : ι → Fin n → ℤ) :
    ∃ l, ∀ i, 0 ≤ l - k i ∧ Monotone (l - k i) := by
  obtain ⟨a, ha⟩ := (Set.finite_range (fun t : ι × Fin n => |k t.1 t.2|)).bddAbove
  let b := max a 0
  have hb : 0 ≤ b := le_max_right ..
  have h i j : |k i j| ≤ b := (ha ⟨(i,j), rfl⟩).trans (le_max_left ..)
  refine ⟨fun j => b + j.val * (2 * b), fun i => ⟨fun j => ?_, ?_⟩⟩
  · suffices u : k i j ≤ b + j.val * (2 * b) from sub_nonneg.mpr u
    exact (abs_le.mp (h i j)).2.trans (le_add_of_nonneg_right (by positivity))
  refine monotone_iff_forall_lt.mpr fun j j' hj => ?_
  have : (j.val : ℤ) + 1 ≤ j'.val := by omega
  simp only [Pi.sub_apply]
  linarith [(abs_le.mp (h i j)).1, (abs_le.mp (h i j')).2,
    mul_le_mul_of_nonneg_right this hb]

namespace Pole

variable (q : Pole g K) (G : Galaxy g K)

/-- A finite spanning set of displacements to later sites. -/
structure Span where
  basis : Finset (g.d.High → ℤ)
  nonneg : ∀ k ∈ basis, 0 ≤ k
  mono : ∀ k ∈ basis, Monotone k
  span : Submodule.span ℂ ((q.z G) '' basis) = ⊤

instance : Nonempty (q.Span G) := by
  classical
  let o := q.orbit G
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ)
    (Set.range fun k => o.move k o.z)).mp (by rw [o.span]; exact Module.Finite.fg_top)
  choose k hk using fun i : s => hs i.property
  obtain ⟨l, hl⟩ := separate k
  refine ⟨Finset.univ.image (fun i => l - k i), ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun i _ => (hl i).1
  · simp only [Finset.forall_mem_image]
    exact fun i _ => (hl i).2
  have span : Submodule.span ℂ (o.move (-l) '' (s : Set _)) = ⊤ := by
    rw [Submodule.span_image, ← hs', o.span, Submodule.map_top]
    refine LinearMap.range_eq_top.mpr fun x => ⟨o.move l x, ?_⟩
    rw [← Module.End.mul_apply, ← o.move_add, neg_add_cancel, o.move_zero]
    rfl
  apply top_unique
  rw [← span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  let i : s := ⟨x, hx⟩
  refine ⟨l - k i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  change o.move _ o.z = o.move (-l) i.val
  rw [← hk i, ← Module.End.mul_apply, ← o.move_add, neg_sub, sub_eq_add_neg, add_comm]

def spanChoice : q.Span G := Classical.ofNonempty

/-- Room not just at the site but also at each displaced site. -/
structure Runway (k : g.d.High → ℤ) (v : Vista g K) : Prop where
  site : q.Site k v
  later : ∀ l ∈ (q.spanChoice G).basis, q.Site (k + l) v

variable {q G}

lemma Runway.full {k : g.d.High → ℤ} {v : Vista g K}
    (h : q.Runway G k v) : q.Full G v := by
  have span : Submodule.span ℂ
      (q.back G k '' (q.z G '' (q.spanChoice G).basis)) = ⊤ := by
    rw [Submodule.span_image, Span.span, Submodule.map_top]
    refine LinearMap.range_eq_top.mpr fun x => ⟨(q.orbit G).move k x, ?_⟩
    rw [back, ← Module.End.mul_apply, ← DetOrbit.move_add, neg_add_cancel, DetOrbit.move_zero]
    rfl
  apply top_unique
  rw [← span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact ⟨k + l, h.later l hl, (q.back_z G k l).symm⟩

end Pole
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
