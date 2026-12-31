module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Mesh
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
import OAI.NumberTheory.Langlands.Fr.Present
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# The catalyst as a single-sheet frame
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands
open LatticeModifications Period Digit Fr Sheet Matrix Real

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "φ" => algebraMap A R

local notation "P" => logP p
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "up" => GeneralLinearGroup.map φ

variable {U : Fr p ι} {g b : GL ι ℚ_[p]} {θ : Equiv.Perm ι} {i : ι}
local notation "D" => Rel g b

lemma present_sum (x : ι → A) :
    present g b x = ∑ j, x j • DA.ι p (digit g b (ratCol g j)) := by
  conv_lhs =>
    rw [show x = ∑ j, x j • Pi.single j (1 : A) by ext; simp [Pi.single_apply]]
  simp [present_single]

lemma present_phi [Digit.PeriodAPI] (n : ℤ) (x : ι → A) :
    locFrob n (dp g b x) = dp g b (boxPhi p n ∘ x) := by
  unfold dp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, locFrob_inc, present_sum, present_sum]
  simp only [map_sum (DA.frob ..), frob_smul, frob_ι, Function.comp_apply]

lemma match_shape [Digit.PeriodAPI] (M : Fr p ι) (z : ℝ)
    (n : ℤ) (K : Submodule A (DA p D))
    (h : ∀ x, cols (rat g).val x ∈ Fr.span z M ↔ present g b (boxPhi p (-n) ∘ x) ∈ K) :
    raw g b M z = frobRaw n (K.map (inc p _)) := by
  have mem (y : DLoc p D) :
      y ∈ frobRaw n (K.map (inc p _)) ↔ locFrob (-n) y ∈ K.map (inc p _) := by
    rw [← locFrob_mem (j := -n), ← frobRaw_add, neg_add_cancel, frobRaw_zero]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem, present_phi]
    exact ⟨_,(h x).mp hx,rfl⟩
  · intro y hy
    obtain ⟨z', hz, ez⟩ := (mem y).mp hy
    obtain ⟨x,rfl⟩ := present_surjective g b z'
    refine ⟨boxPhi p n ∘ x, (h _).mpr ?_, ?_⟩
    · rwa [show boxPhi p (-n) ∘ (boxPhi p n ∘ x) = x by funext; simp [boxPhi_neg]]
    · change dp g b x = _ at ez
      rw [← present_phi, ez, ← locFrob_add, add_neg_cancel, locFrob_zero]

lemma row_test {t : ℝ} (d : D →+ DepthRing p t)
    (n : ℤ) (H : GL ι A)
    (u : (DepthRing p t)ˣ)
    (row : ∀ j, algebraMap A _ (boxPhi p (-n) (H.val i j)) =
      u.val * d (digit g b (ratCol g j)))
    (x : ι → A) {s : ℝ} (hs : s ≤ t) :
    algebraMap A (DepthRing p s) (boxPhi p (-n) ((H.val *ᵥ x) i)) = 0 ↔
    present g b (boxPhi p (-n) ∘ x) ∈ LinearMap.ker (DA.extend p
      ((depthMap p hs).toAddMonoidHom.comp d)) := by
  rw [present_sum, LinearMap.mem_ker, map_sum]
  simp only [map_smul, DA.extend_ι, AddMonoidHom.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, Function.comp_apply, mulVec, dotProduct,
    map_sum, map_mul, Algebra.smul_def]
  conv_rhs => rw [← (u.isUnit.map (depthMap p hs)).mul_right_eq_zero, Finset.mul_sum]
  congr! 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have map (a : A) : algebraMap A (DepthRing p s) a =
      depthMap p hs (algebraMap A (DepthRing p t) a) := by
    rw [depthRing_algebraMap, depthRing_algebraMap, depthMap_depthMk]
  rw [map, row, map_mul, mul_assoc, mul_comm ((depthMap p hs) (d _))]
  rfl

variable {l h u : ℝ} {n : ℤ}

omit [Fintype ι] in
lemma one_layer (width : h - l ≤ P) (hu : u + n • P ∈ Set.Ioc l (l + P)) (j : ι) :
    (Sheet.single i l h).fold P θ (betaU p) u j =
    if (θ ^ n) i = j ∧ u + n • P ≤ h then betaU p n else 1 := by
  unfold Sheet.fold
  rw [finprod_eq_single _ n]
  · simp only [turn, count_single, ← zsmul_eq_mul, Set.mem_Ioc, hu.1,
      true_and, Equiv.Perm.eq_inv_iff_eq]
    split <;> simp
  · intro m hm
    rw [turn, count_single, ← zsmul_eq_mul, ite_eq_right, pow_zero]
    rintro ⟨-, lo, hi⟩
    exact hm ((existsUnique_add_zsmul_mem_Ioc (logP_pos p) u l).unique
      ⟨lo, hi.trans (by linarith)⟩ hu)

lemma window (width : h - l ≤ P) (hu : u + n • P ∈ Set.Ioc l (l + P)) (z : ℝ)
    (H : GL ι A) (split : ∃ c, U * rat g = gdiag c * up H) (x : ι → A) :
    cols (rat g).val x ∈ Fr.span ((p:ℝ)^n * z) ((Sheet.single i l h).path p θ U g u) ↔
    (u + n • P ≤ h →
      algebraMap A (DepthRing p z) (boxPhi p (-n) ((H.val *ᵥ x) ((θ^n) i))) = 0) := by
  rw [Sheet.path, weft_wheel H split]
  simp_rw [one_layer width hu]
  constructor
  · intro ha hz
    apply (bite_test ..).mp
    simpa only [hz, and_self, ite_true, ↓reduceIte] using ha ((θ ^ n) i)
  · intro hx j
    split
    · next h => rcases h with ⟨rfl, hu'⟩; exact (bite_test ..).mpr (hx hu')
    · simp

lemma readLat_of_le {s t} (d : D →+ DepthRing p t) (h : s ≤ t) : readLat d s =
    (LinearMap.ker (DA.extend p ((depthMap p h).toAddMonoidHom.comp d))).map (inc p _) := by
  let f (u : ℝ) (h : u ≤ t) :=
    (LinearMap.ker (DA.extend p ((depthMap p h).toAddMonoidHom.comp d))).map (inc p _)
  change f _ (min_le_right ..) = f _ h
  congr 1
  exact min_eq_left h

public lemma path_single [Digit.PeriodAPI] {a r t : ℝ}
    (H : GL ι A)
    (split : ∃ c, U * rat g = gdiag c * up H)
    (d : D →+ DepthRing p (r*t))
    (row : ∀ n : ℤ, ∃ u : (DepthRing p (r*t))ˣ, ∀ j,
      algebraMap A _ (boxPhi p (-n) (H.val ((θ^n) i) j)) = u.val * d (digit g b (ratCol g j)))
    (lo : l = -log r) (hi : h = -log a) (hr : 0 < r) (ht : 0 ≤ t) (width : h - l ≤ P) :
    Fr.path g b ((Sheet.single i l h).path p θ U g) t = catalyst a r t d := by
  funext u
  obtain ⟨n,hu⟩ := (existsUnique_add_zsmul_mem_Ioc (logP_pos p) u l).exists
  have e : t * exp (-u) = (p:ℝ)^n * (t * exp (-(u + n • P))) := by
    rw [show (p:ℝ)^n = exp (n • P) by
      have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      rw [zsmul_eq_mul, logP, ← Real.log_zpow, exp_log (by positivity)]]
    rw [mul_left_comm, ← exp_add, show n • P + -(u + n • P) = -u by ring]
  rw [Fr.path, e, catalyst, periodize, ← lo, unfoldFrom_eq _ hu, catalystBand,
    ← lo, ← hi]
  by_cases hon : u + n • P ≤ h
  · have hs : t * exp (-(u + n • P)) ≤ r * t := by
      rw [mul_comm]
      gcongr
      rw [← le_log_iff_exp_le hr]
      linarith [hu.1]
    rw [Set.piecewise, ite_eq_left (show _ ∈ Set.Ioc l h from ⟨hu.1,hon⟩), readLat_of_le d hs]
    apply match_shape
    intro x
    obtain ⟨v,hv⟩ := row n
    rw [window width hu _ H split, imp_iff_right hon]
    exact row_test d n H v hv x hs
  · rw [Set.piecewise, ite_eq_right (show u + n • P ∉ Set.Ioc l h from fun hf => hon hf.2),
        std, ← Submodule.map_top]
    apply match_shape
    intro x
    rw [window width hu _ H split]
    exact iff_of_true (fun h => (hon h).elim) trivial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
