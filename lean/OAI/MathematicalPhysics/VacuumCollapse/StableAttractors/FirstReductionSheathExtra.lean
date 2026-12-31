module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Adapting packed fields

More flexibility with radial shells in gas packing. See also `GasPack`.

* First: dyadic Sobolev estimates for a weighted linear pullback
  (`stable_weighted`). Reduce to the local roll-composition bound:
  in a fixed output octave, insert an auxiliary input cutoff equal
  to one where needed. To fit the cutoff in the unit-scale region,
  factor the linear coordinate change through a dyadic dilation;
  absorb this dilation into the input field.
* Use this result to transfer estimates to a different packing cutoff,
  see `Adaptor.transfer`. Cover the new momentum shell using finitely
  many dilations of the old cutoff, so changing cutoff is a finite
  sum of weighted linear pullbacks, each based on a squeeze in momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

/-! ## Fixed linear coordinate changes on dyadic fields -/

section
namespace DSS

open Set

variable {d : ℕ}

/-- Fixed-order endomorphism estimate, in total and uniform-local norms. -/
@[expose] def ActsBd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (T : (X d → E) → X d → E) : Prop :=
  ∃ C > (0 : ℝ),
    (∀ ⦃k f r⦄, Bd k s f r → Bd k s (T f) (C*r)) ∧
    ∀ ⦃f r⦄, Ub s f r → Ub s (T f) (C*r)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)

-- begin internal

private theorem acts_of_loc (T : (X d → E) → X d → E)
    (per : ∀ k f, Per k f → Per k (T f))
    {φ : X d → ℝ} (hw : Window φ) (j : ℤ) {C : ℝ} (hc : 0 ≤ C)
    (l : ∀ (i : ℤ) (f : X d → E) (r : ℝ), Torus.Bd s (loc φ i (patch j f)) r →
      Torus.Bd s (loc χ i (T f)) (C*r)) : ActsBd s T := by
  obtain ⟨A, _, a⟩ := hw.stripNorm_bound E s
  obtain ⟨B, _, b⟩ := hw.loc_ub E s
  refine ⟨max (C*A) (max 1 (C*B)), by positivity, ?_, ?_⟩
  · intro k f r hf
    have g := hf.patch j
    refine (bd_of_loc (per k f hf.1.per) (fun i => l i f _ (g.1.loc hw i).bd)).mono ?_
    rw [periodNorm_mul, abs_of_nonneg hc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (a g) hc
  · intro f r hf i
    refine (l i f _ (b (hf.patch j) i)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) hf.nonneg

-- end internal

/-- Stability under linear coordinate change with smooth dyadically periodic weight. -/
theorem stable_weighted (e : X d →L[ℝ] X d) (hi : Function.Injective e)
    {v : X d → ℝ} (hv : COn ⊤ v {0}ᶜ)
    (hom : ∀ (j : ℤ) x, v ((2^j : ℝ) • x) = v x) :
    ActsBd s (fun f y => v y • (f (e y) : E)) := /-impl-/ by
  -- Small enough to land in the input window region.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖e‖ (by norm_num : (1 : ℝ) < 2)
  let j : ℤ := n
  have hj : ‖e‖ ≤ 2^j := by simpa [j] using hn.le
  let g := (2^j : ℝ)⁻¹ • e
  have ht : (0 : ℝ) < 2^j := by positivity
  have gi : Function.Injective g := (smul_right_injective _ (inv_ne_zero ht.ne')).comp hi
  have small (x) : ‖g x‖ ≤ ‖x‖ := by
    change ‖(2^j : ℝ)⁻¹ • e x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
    exact (e.le_opNorm x).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  have sub : g '' tsupport χ ⊆ {x | ‖x‖ < Real.pi ∧ x ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, b⟩ := window_χ.supp hx
    exact ⟨(small x).trans_lt a, fun eq => b (gi (eq.trans (map_zero _).symm))⟩
  obtain ⟨φ, hw, one⟩ :=
    exists_larger_window (window_χ.compact.image g.continuous) sub
  have out := window_χ.mul_right hv
  obtain ⟨C, hc, l⟩ := Torus.roll_comp_bound E s isOpen_univ
    (fun _ _ => g.contDiff.contDiffAt) gi.injOn
    (fun _ _ => by rw [g.fderiv]; exact gi)
    out.smooth out.compact (subset_univ _)
  refine acts_of_loc E s _ ?_ hw j hc ?_
  · intro k f hf y
    have vper := hom (k : ℤ) y
    rw [zpow_natCast] at vper
    simp only [map_smul, hf (e y), vper]
  · intro i f r h
    have eq : (fun x => (χ x * v x) • loc φ i (patch j f) (g x)) =
        fun x => χ x • patch i (fun y => v y • f (e y)) x := by
      funext x
      by_cases hx : χ x = 0
      · simp [hx]
      rw [(hw.loc_eq_patch i (patch j f) (one _ ⟨x, subset_tsupport _ hx, rfl⟩)).eq_of_nhds]
      simp only [patch, hom, map_smul, mul_smul]
      rw [smul_comm (2^j : ℝ)]
      simp [g, smul_smul, ht.ne']
    have b := l h
    rw [eq] at b
    exact b

theorem stable_sum {ι : Type} (z : Finset ι) (T : ι → (X d → E) → X d → E)
    (h : ∀ t ∈ z, ActsBd s (T t)) :
    ActsBd s (fun f y => ∑ t ∈ z, T t f y) := /-impl-/ by
  rw [← sum_fn₂]
  refine Finset.sum_induction _ _ ?_ ?_ h
  · rintro _ _ ⟨A, ha, u, v⟩ ⟨B, hb, g, j⟩
    refine ⟨_, add_pos ha hb, ?_, ?_⟩
    · intro k f r hf
      rw [add_mul]
      exact (u hf).add (g hf)
    · intro f r hf
      rw [add_mul]
      exact (v hf).add (j hf)
  · exact ⟨1, zero_lt_one, fun _ _ _ hf => (bd_zero ..).mono (by simpa using hf.nonneg),
      fun _ _ hf => (ub_zero s).mono (by simpa using hf.nonneg)⟩

end DSS
end

/-! ## Changing packing cutoffs -/

namespace First.Red.Sheath
open scoped Est

variable {d : ℕ}

@[expose] def squeeze (t : ℝ) (y : X (d+3)) :=
  Fin.append (spac y) (t • last y)

theorem spac_squeeze (t : ℝ) (y : X (d+3)) : spac (squeeze t y) = spac y := /-impl-/
  X.fst_append ..

theorem last_squeeze (t : ℝ) (y : X (d+3)) : last (squeeze t y) = t • last y := /-impl-/
  X.snd_append ..

theorem mom_squeeze (t : ℝ) (y : X (d+3)) : mom (squeeze t y) = t • mom y := /-impl-/ by
  unfold mom; rw [spac_squeeze, last_squeeze, smul_comm]

open DSS

variable {φ : ℝ → ℝ} {s : ℝ}

-- begin internal

private theorem stable_term {t : ℝ} (ht : 0 < t) (h : Adaptor φ) (w : ℕ) :
    ActsBd s (fun f (y : X (d+3)) => t^w * φ (rad y) * f (squeeze t y)) := by
  let F := (X.appendEquiv d 3).toContinuousLinearEquiv
  let e := F.symm.trans ((ContinuousLinearEquiv.prodCongr (.refl ℝ (X d))
    (.smulLeft (Units.mk0 t ht.ne'))).trans F)
  refine stable_weighted ℝ s e.toContinuousLinearMap e.injective
    (v := fun y => t^w * φ (rad y)) ?_ ?_
  · exact fun _ hy => contDiffAt_const.mul (h.rad_reg _ hy)
  · exact fun j y => by rw [rad_smul y _ (by positivity)]

private theorem partition (h : Adaptor φ) :
    ∃ (s : Finset {r : ℝ // 0 < r}) (ψ : {r : ℝ // 0 < r} → ℝ → ℝ),
      (∀ t, Adaptor (ψ t)) ∧
      ∀ r, φ r = ∑ t ∈ s, ψ t r * window (t.val*r) := by
  classical
  obtain ⟨a, c, ha, e⟩ := h.range
  have win (r : ℝ) : CAt ⊤ window r := window_spec.1.contDiffAt
  let U (t : {r : ℝ // 0 < r}) := {r : ℝ | window (t.val*r) ≠ 0}
  have ho (t) : IsOpen (U t) :=
    isOpen_ne_fun (window_spec.1.continuous.comp
      (continuous_const.mul continuous_id')) continuous_const
  have cover : Set.Icc a c ⊆ ⋃ t, U t := by
    intro r hr
    have hp := ha.trans_le hr.1
    obtain ⟨R, hR, u⟩ := exists_window
    refine Set.mem_iUnion.mpr ⟨⟨R/r, div_pos (zero_lt_one.trans hR) hp⟩, ?_⟩
    change window (_ / r * r) ≠ 0
    rwa [div_mul_cancel₀ R hp.ne']
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U ho cover
  let d := fun r => ∑ t ∈ s, window (t.val*r)^2
  have pos (r) (hr : r ∈ Set.Icc a c) : 0 < d r := by
    obtain ⟨t, u⟩ := Set.mem_iUnion.mp (hs hr)
    obtain ⟨ht, h₁⟩ := Set.mem_iUnion.mp u
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero h₁⟩
  refine ⟨s, fun t r => φ r * ((d r)⁻¹ * window (t.val*r)), ?_, ?_⟩
  · intro t
    refine ⟨?_, a, c, ha, fun r h => e (left_ne_zero_of_mul h)⟩
    intro r _
    refine contDiffAt_smul_of_tsupport (h.reg r trivial)
      (f := fun r => (d r)⁻¹ * window (t.val*r)) (fun hz => ?_)
    have nz := (pos r (closure_minimal e isClosed_Icc hz)).ne'
    change CAt ⊤ _ _
    unfold d at nz ⊢
    est
  · intro r
    simp only [mul_assoc, ← sq, ← Finset.mul_sum]
    change φ r = φ r * ((d r)⁻¹ * d r)
    by_cases hz : φ r = 0
    · simp [hz]
    rw [inv_mul_cancel₀ (pos r (e hz)).ne', mul_one]

-- end internal

/-- Change the window in a packed Sobolev bound. -/
theorem Adaptor.transfer (d w : ℕ) (s : ℝ) (h : Adaptor φ) :
    ∃ C > (0 : ℝ), ∀ ⦃b : X d → X 3 → ℝ⦄, RepGas w b →
      (∀ ⦃k r⦄, Bd k s (pack b) r → Bd k s (packWith φ b) (C*r)) ∧
      ∀ ⦃r⦄, Ub s (pack b) r → Ub s (packWith φ b) (C*r) := /-impl-/ by
  obtain ⟨z, ψ, hψ, eq⟩ := partition h
  let T (t : {r : ℝ // 0 < r}) (f : X (d+3) → ℝ) y := t.val^w * ψ t (rad y) * f (squeeze t y)
  obtain ⟨C, hc, u, v⟩ := stable_sum ℝ s z T (fun t _ => stable_term t.property (hψ t) w)
  refine ⟨C, hc, fun b hb => ?_⟩
  have e : packWith φ b = fun y => ∑ t ∈ z, T t (pack b) y := by
    funext y
    rw [packWith, eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have tp := t.property
    dsimp only [T, rad]
    rw [pack_eq, mom_squeeze, len_smul, abs_of_pos tp, hb.hom _ _ _ tp, spac_squeeze, inv_pow]
    field_simp
  rw [e]
  exact ⟨fun _ _ p => u p, fun _ p => v p⟩

end First.Red.Sheath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
