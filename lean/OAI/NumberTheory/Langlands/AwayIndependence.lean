module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Cocycle
public import OAI.NumberTheory.Langlands.WDOps
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Properties of Deligne realizations

We allow changing from one parameter to any other for which a Deligne
realization exists. If monodromy is nontrivial, comparing on an open
subgroup shows proportionality there. Then we need just an adjustment
by a coboundary (and as usual, Deligne's lemma that scaling monodromy
is immaterial).
-/

public section

noncomputable section

open OAI.LieTheory.Langlands

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open Module WeilDegree Filter Topology

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {c c' : W → k} {V : FRep k W} {D D' : WD k W}

theorem Realizes.of_zero (h : Realizes c V D) (hN : D.N = 0) : D.r.Iso V := by
  obtain ⟨e, he⟩ := h
  refine ⟨.mk e fun w => LinearMap.ext fun x => ?_⟩
  change e (D.r.ρ w x) = V.ρ w (e x)
  rw [he, hN, smul_zero, endExp_zero, End.one_apply]

theorem realizes_of_zero (h : D.r.Iso V) (hN : D.N = 0) : Realizes c V D := by
  obtain ⟨e⟩ := h
  refine ⟨e.toLinearEquiv, fun w x => ?_⟩
  rw [hN, smul_zero, endExp_zero, End.one_apply]
  exact (DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' w) x).symm

theorem Realizes.logarithm (h : Realizes c V D) :
    ∃ N : End k V, IsNilpotent N ∧ (N = 0 ↔ D.N = 0) ∧
      ∀ᶠ w in 𝓝 (1 : W), V.ρ w = endExp (c w • N) := by
  obtain ⟨e, he⟩ := h
  let N := e.conjAlgEquiv k D.N
  have hN : IsNilpotent N := D.nilpotent.map (e.conjAlgEquiv k)
  refine ⟨N, hN, map_eq_zero_iff _ (e.conjAlgEquiv k).injective, ?_⟩
  filter_upwards [D.openKer.eventually] with w hw
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [he, hw, End.one_apply]
  have hf (x : D) : e (D.N x) = (1 : k) • N (e x) := by
    rw [one_smul]
    change _ = e (D.N (e.symm (e x)))
    rw [e.symm_apply_apply]
  have := commute_exp_smul D.nilpotent hN e.toLinearMap 1 hf (c w) x
  rw [mul_one] at this
  exact this

private theorem proportional (hc : IsParameter c)
    (h : Realizes c V D) (h' : Realizes c' V D') (hn : D.N ≠ 0) :
    ∃ u : k, u ≠ 0 ∧ ∀ᶠ w in 𝓝 (1 : W), c w = c' w * u := by
  obtain ⟨N, hN, hN₀, he⟩ := h.logarithm
  obtain ⟨N', hN', _, he'⟩ := h'.logarithm
  have ha : N ≠ 0 := mt hN₀.mp hn
  have heq : ∀ᶠ w in 𝓝 (1 : W), c w • N = c' w • N' := by
    filter_upwards [he, he'] with w hw hw'
    exact endExp_inj (hN.smul _) (hN'.smul _) (hw.symm.trans hw')
  obtain ⟨w, hw, hw'⟩ := (hc.frequently.and_eventually heq).exists
  have hw'' : c' w ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hw'
    exact smul_ne_zero hw ha hw'
  refine ⟨c w / c' w, div_ne_zero hw hw'', ?_⟩
  filter_upwards [heq] with v hv
  rw [← mul_div_assoc, eq_div_iff hw'', mul_comm (c v)]
  apply smul_left_injective k ha
  dsimp only
  rw [mul_smul, hv, smul_comm, ← hw', mul_smul]

/-- Given one parameter, change to any one admitting a realization. -/
theorem Realizes.reparameterize (hc : IsParameter c) (hc' : Cocycle c')
    (h : Realizes c V D) (h' : Realizes c' V D')
    (hs : ∀ u : k, u ≠ 0 → D.Iso (D.scale u)) : Realizes c' V D := by
  by_cases hn : D.N = 0
  · exact realizes_of_zero (h.of_zero hn) hn
  obtain ⟨u, hu, he⟩ := proportional hc h h' hn
  have hc'' : Cocycle fun w => c' w * u - c w := by
    intro g h
    dsimp only
    rw [hc.mul, hc' g h]
    ring
  obtain ⟨a, ha⟩ := hc''.coboundary (he.mono fun _ e => sub_eq_zero.mpr e.symm)
  have h'' : Realizes (fun w => c' w * u) V D :=
    h.shift a (fun w => by linear_combination -ha w)
  obtain ⟨e⟩ := hs u hu
  exact h''.change e.r u e.map_N (fun _ => rfl)

end OAI.NumberTheory.Langlands.LocalWD.Away

/-! ## Characters -/

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open WeilDegree Module

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {c : W → k} {V : FRep k W} {D : WD k W}

private theorem norm_ne_one {w : W} (hw : deg w ≠ 0) : normChar W k w ≠ 1 := by
  have hq : (1 : ℚ) < q W := by exact_mod_cast (one_lt_q (W := W))
  have h : (q W : ℚ) ^ deg w ≠ 1 := by
    simpa using (zpow_right_strictMono₀ hq).injective.ne hw
  have h' := (algebraMap ℚ k).injective.ne h
  rwa [map_one, map_zpow₀, map_natCast] at h'

theorem Realizes.conj (h : Realizes c V D) {w : W} (hw : deg w ≠ 0) :
    ∃ e : D ≃ₗ[k] V, e.conj (D.r.ρ w) = V.ρ w := by
  let a := -c w / (normChar W k w - 1)
  let c' (g) := c g + a * (normChar W k g - 1)
  have hz : c' w = 0 := by
    unfold c' a
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (norm_ne_one hw)), add_neg_cancel]
  obtain ⟨e, he⟩ := h.shift a (c' := c') (fun g => by unfold c'; ring)
  refine ⟨e, ?_⟩
  ext y
  rw [LinearEquiv.conj_apply_apply]
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [he, hz, zero_smul, endExp_zero, End.one_apply, e.symm_apply_apply]

theorem Realizes.char (h : Realizes c V D) : D.r.char = V.char := by
  funext w
  change LinearMap.trace k D (D.r.ρ w) = LinearMap.trace k V (V.ρ w)
  by_cases hw : deg w ≠ 0
  · obtain ⟨e, he⟩ := h.conj hw
    rw [← he, LinearMap.trace_conj']
  obtain ⟨e, he⟩ := h
  have he' : e.conj (endExp (c w • D.N) * D.r.ρ w) = V.ρ w := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, he, e.symm_apply_apply, End.mul_apply]
  have hc : Commute (D.r.ρ w) D.N := LinearMap.ext fun x => by
    rw [End.mul_apply, D.relation, not_not.mp hw, zpow_zero, one_smul, End.mul_apply]
  let := Module.compHom D (algebraMap ℚ k)
  rw [← he', LinearMap.trace_conj', endExp_eq, eq_comm, ← sub_eq_zero, ← map_sub]
  apply (LinearMap.isNilpotent_trace_of_isNilpotent _).eq_zero
  have hc' := IsNilpotent.commute_exp_right (hc.smul_right (c w))
  have hnil := (hc'.sub_right (Commute.one_right _)).symm.isNilpotent_mul_right
    (D.nilpotent.smul _).isNilpotent_exp_sub_one
  rwa [sub_mul, one_mul] at hnil

theorem Realizes.roots (h : Realizes c V D) : D.r.roots = V.roots :=
  FRep.roots_eq_of_char_eq h.char

end OAI.NumberTheory.Langlands.LocalWD.Away

namespace OAI.NumberTheory.Langlands.FRep

open Module Filter Topology

variable {k G : Type} [NormedField k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {X : FRep k G}

theorem IsContinuous.unit_root (h : X.IsContinuous)
    {g : G} {a : k} (ha : a ∈ X.roots g) : ‖a‖ = 1 := by
  obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly (X.ρ g) a).mpr
    (Polynomial.isRoot_of_mem_roots ha)).exists_hasEigenvector
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k hx.2
  have he (n : ℕ) : X.ρ (g ^ n) x = a ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, End.mul_apply, ih, map_smul, hx.apply_eq_smul,
        ← mul_smul, pow_succ]
  have hom : Tendsto (fun g => ‖f (X.ρ g x)‖) (𝓝 (1 : G)) (𝓝 1) := by
    simpa [hf] using (h x f).norm.tendsto 1
  have ret (s : Set ℝ) (hs : s ∈ 𝓝 1) : ∃ n : ℕ, ‖a‖ ^ n ∈ s ∧ 1 ≤ n := by
    obtain ⟨n, hn, h1⟩ := (((mapClusterPt_one_atTop_pow g).frequently (hom hs)).and_eventually
      (eventually_ge_atTop 1)).exists
    change ‖f (X.ρ (g ^ n) x)‖ ∈ s at hn
    rw [he, map_smul, hf, smul_eq_mul, mul_one, norm_pow] at hn
    exact ⟨n, hn, h1⟩
  rcases lt_trichotomy ‖a‖ 1 with hlt | h | hgt
  · obtain ⟨n, hn, h1⟩ := ret _ (Ioi_mem_nhds hlt)
    exact False.elim ((pow_le_of_le_one (norm_nonneg a) hlt.le (show n ≠ 0 by omega)).not_gt hn)
  · exact h
  · obtain ⟨n, hn, h1⟩ := ret _ (Iio_mem_nhds hgt)
    have hle : ‖a‖ ≤ ‖a‖ ^ n := by simpa using pow_le_pow_right₀ hgt.le h1
    exact False.elim (hle.not_gt hn)

end OAI.NumberTheory.Langlands.FRep
