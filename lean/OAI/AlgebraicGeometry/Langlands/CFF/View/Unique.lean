module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Draw
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Patch.Read
import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize

/-! # Injectivity of draw -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace View

open NumberTheory.Langlands

variable [IsAlgClosed K] {Γ : Frame K S A} (V : View Γ R)
  {x y : BLine K}

theorem by_ratio (hx : x ∈ V.c.box.set) (v : K) (a b : A) {c : ℝ}
    (hc : 0 < c)
    (he : ∀ᶠ z in V.cn x, z * V.point z b = V.point z a ∧ c ≤ ‖V.point z b‖) :
    0 < V.draw x b ∧ x v * V.draw x b = V.draw x (a - v • b) := by
  have := V.cn_neBot hx
  refine ⟨hc.trans_le (ge_of_tendsto (V.tendsto_val hx b) (he.mono fun _ h => h.2)), ?_⟩
  refine tendsto_nhds_unique
    ((((continuous_eval v).tendsto x).comp (V.cn_pt x)).mul (V.tendsto_val hx b))
    ((V.tendsto_val hx _).congr' ?_)
  filter_upwards [he] with z hz
  rw [map_sub, map_smul, smul_eq_mul, ← hz.1, ← sub_mul, norm_mul]
  simp [dist_eq_norm_sub]

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] [IsAlgClosed K] in
theorem pole_eq (x : BLine K) (w) :
    V.D.r V.D.pole x = (max 1 (x (V.D.c w)))⁻¹ := by
  rw [V.D.r_pole]
  congr 1
  apply le_antisymm
  · exact max_le (le_max_left ..) ((x.le_max ..).trans
      (max_le (le_max_right ..) (le_max_of_le_left (by simpa using V.D.bound w))))
  · exact max_le (le_max_left ..) ((x.le_max ..).trans
      (max_le (le_max_right ..) (le_max_of_le_left (by simpa using V.D.bound w))))

variable (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)
include h

theorem exposes {w} (hw : w ≠ V.D.pole) :
    ∃ (a : A) (n : ℕ), 0 < n ∧ ∀ x ∈ V.c.box.set,
      V.draw x a = x (V.D.c w) ^ n := by
  obtain ⟨n, hn, f, hm, hf, eq⟩ := V.c.witness p h hw
  have hn' : (⟨f, hm⟩ : affine (S : Set (Place k F))) ≠ 0 :=
    fun e => hf (congrArg Subtype.val e)
  exact ⟨_, n, hn, fun x hx => (V.draw_eval hx hn').trans (eq x)⟩

theorem injOn : InjOn V.draw V.c.box.set := by
  intro x hx y hy he
  have eqc w (hw : w ≠ V.D.pole) : x (V.D.c w) = y (V.D.c w) := by
    obtain ⟨a, n, hn, h⟩ := V.exposes p h hw
    exact (pow_left_inj₀ (x.nonneg _) (y.nonneg _) hn.ne').mp
      ((h x hx).symm.trans (he ▸ h y hy))
  have eqr w : V.D.r w x = V.D.r w y := by
    by_cases hw : w = V.D.pole
    · obtain ⟨u, hu⟩ := exists_ne V.D.pole
      rw [hw, V.pole_eq x u, V.pole_eq y u, eqc _ hu]
    · rw [V.D.r_ne hw, V.D.r_ne hw, eqc _ hw]
  by_cases hg : x = gauss 0 1
  · subst x
    exact (V.D.center_iff.mpr (fun w => (eqr w).symm.trans (V.D.r_center w))).symm
  obtain ⟨w, hw⟩ := V.D.exists_r_lt hg
  obtain ⟨s, hl, hs⟩ := exists_between hw
  obtain ⟨a, b, c, hc, hr⟩ := (V.patch hl hs).1.read
  have hl' : V.D.r w y < s := by rwa [← eqr]
  ext t
  have ex := V.by_ratio hx t a b hc (eventually_of_mem (V.patch hl hs).2 (fun _ => hr _))
  have ey := V.by_ratio hy t a b hc (eventually_of_mem (V.patch hl' hs).2 (fun _ => hr _))
  rw [he] at ex
  exact mul_right_cancel₀ ey.1.ne' (ex.2.trans ey.2.symm)

end View

end OAI.AlgebraicGeometry.Langlands.CFF
