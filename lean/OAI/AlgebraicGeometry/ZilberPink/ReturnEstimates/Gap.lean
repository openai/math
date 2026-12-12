module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial gap transfer

Filter wrapper on quantitative Diophantine elimination.
Adapts parts of `Arith.Diophantine.Fixed`, `ReturnBounds.Heights.SamplingProof`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Dioph Elim Filter Topology Real MvPolynomial

variable {ι κ B : Type} {d h : ℝ}

/-- Uniform magnitude bound and gap away from zero. -/
def GapControlled (d h : ℝ) (l : Filter B) (x : B → ι → ℂ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ b in l, Bi (x b) d d h M

namespace GapControlled

variable {l : Filter B} {x : B → ι → ℂ}

lemma mono {d' h' : ℝ} (hx : GapControlled d h l x)
    (hd : d' ≤ d) (hh : h' ≤ h) : GapControlled d' h' l x :=
  let ⟨_, hM, hb⟩ := hx
  ⟨_, hM, hb.mono fun _ h => h.mono hd hd hh le_rfl⟩

lemma lift [Finite ι] [Finite κ]
    (hd : (Nat.card ι : ℝ) + Nat.card κ + 2 ≤ d) (hh : 1 ≤ h)
    (hx : GapControlled (d^(12^Nat.card κ : ℕ)) (d^(12^Nat.card κ : ℕ)*h) l x)
    {y : B → κ → ℂ}
    (hy : ∀ᶠ b in l, ∀ j, ∃ A : MvPolynomial (Option ι) qbar,
      MvSize d d h A ∧ Holds (x b) A (y b j)) :
    GapControlled d h l y := by
  obtain ⟨M, hM, hb⟩ := hx
  refine ⟨3^(Nat.card κ) * M, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM, ?_⟩
  let r : Fin (Nat.card κ) ≃ κ := (Finite.equivFin κ).symm
  have hd' : 1 ≤ d := by linarith
  filter_upwards [hb, hy] with b hb hy
  have hp : Paths (x b) (y b ∘ r) d d h := paths_of_individual fun i => hy (r i)
  have hz := (Bi.paths hp hd hd' hh hM hb).comp Sum.inr_injective
  rw [Sum.elim_comp_inr] at hz
  exact Bi.of_surj r.surjective hz

lemma stable (hx : GapControlled d h l x) {z : ι → ℂ} (ht : Tendsto x l (𝓝 z))
    {p : MvPolynomial ι qbar} (hp : MvSize d d h p) :
    ∀ᶠ b in l, aeval (x b) p = 0 ↔ aeval z p = 0 := by
  have hc : Continuous (fun y : ι → ℂ => aeval y p) := by
    simpa only [eval_map] using! (p.map (algebraMap qbar ℂ)).continuous_eval
  by_cases hz : aeval z p = 0
  · obtain ⟨M, -, hm⟩ := hx
    have hb : ‖aeval z p‖ < exp (-M) := by rw [hz, norm_zero]; exact exp_pos _
    filter_upwards [hm, ht.eventually (hc.norm.continuousAt.eventually (gt_mem_nhds hb))]
      with b hb lt
    refine iff_of_true ?_ hz
    by_contra ne
    exact not_le.mpr lt ((log_bounds ne).mp (hb hp ne)).1
  · exact (ht.eventually (hc.continuousAt.eventually_ne hz)).mono fun _ ne => iff_of_false ne hz

lemma propagate [TopologicalSpace B] [PreconnectedSpace B]
    (hx : ∀ b, GapControlled d h (𝓝 b) x) (hc : Continuous x)
    (b c : B) {p : MvPolynomial ι qbar} (hp : MvSize d d h p) :
    aeval (x b) p = 0 ↔ aeval (x c) p = 0 := by
  have hl : IsLocallyConstant (fun b => aeval (x b) p = 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun b =>
      ((hx b).stable hc.continuousAt hp).mono fun _ h => propext h
  exact (hl.apply_eq_of_preconnectedSpace b c).to_iff

end GapControlled

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
