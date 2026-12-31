module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# The offset scale

Sobolev weights and norms with a positive offset in the **weight**
(not in the data). Here:
* Change of offset (also on products).
* Vector level shifting `liftR` and its norm identity.
* Relation between the two pairings: `HScale.pair` vs `Torus.pair` (Hermitian
  vs bilinear conventions).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped ComplexConjugate

namespace Torus

variable {d : ℕ} {u : D d} {R s a : ℝ}

theorem tor_pair (u v : D d) : (tor d).pair u v = pair (conjD u) v :=
  ((Equiv.neg (Z d)).tsum_eq (fun k => conj (u k) * v k)).symm

theorem torR_pair (R : ℝ) (u v : D d) : (torR d R).pair u v = pair (conjD u) v :=
  tor_pair u v

theorem wt_le_wtR (R : ℝ) (k : Z d) : wt k ≤ wtR R k := by
  apply brR_mono
  rw [abs_one]
  exact (le_max_left ..).trans (le_abs_self _)

theorem le_wtR (R : ℝ) (k : Z d) : R ≤ wtR R k :=
  (le_max_right ..).trans (le_brR ..)

theorem wtR_pos (R : ℝ) (k : Z d) : 0 < wtR R k :=
  one_pos.trans_le (one_le_wtR R k)

private theorem shrink (R : ℝ) (x : X d) :
    br ((max 1 R)⁻¹ • x) ≤ br x := by
  have h : 0 < max 1 R := one_pos.trans_le (le_max_left ..)
  simpa only [abs_of_pos (inv_pos.mpr h),
    max_eq_left (inv_le_one_of_one_le₀ (le_max_left (1:ℝ) R)), one_mul]
    using br_smul_le (max 1 R)⁻¹ x

theorem wtR_le (R : ℝ) (k : Z d) : wtR R k ≤ max 1 R * wt k := by
  have h : 0 < max 1 R := one_pos.trans_le (le_max_left ..)
  rw [wtR, brR_of_div h]
  exact mul_le_mul_of_nonneg_left (shrink R (lat k)) h.le

theorem sq_wtR (R : ℝ) (k : Z d) : wtR R k ^ 2 = (max 1 R)^2 + ∑ i, (k i : ℝ)^2 := by
  rw [wtR, sq_brR]
  simp [dotProduct, lat, sq]

theorem wtR_le_add (hR : 1 ≤ R) (k : Z d) : wtR R k ≤ R + wt k := by
  rw [wtR, max_eq_right hR]
  simpa only [abs_of_nonneg (zero_le_one.trans hR)] using!
    (brR_le R (lat k)).trans (add_le_add le_rfl (len_le_brR 1 _))

theorem bd_torR_iff : (torR d R).Bd s u a ↔ HScale.Sq (wtR R) s u a := by
  exact ⟨fun h => h.toSq, fun h => ⟨h, trivial⟩⟩

theorem proper_torR (d : ℕ) (R : ℝ) : (torR d R).Proper := by
  intro r
  exact (finite_wt r).subset fun k hk => (wt_le_wtR R k).trans hk

section
variable {I : Type} {z : I → ℂ}

-- Transfer an ℓ² bound by comparing weights on a frequency region.

private theorem changeSq {w v : I → ℝ} {c t : ℝ} {S : Set I}
    (h : HScale.Sq w s z a) (hc : 0 ≤ c) (vpos : ∀ k, 0 < v k)
    (hv : ∀ k ∈ S, v k ^ t ≤ c * w k ^ s) :
    HScale.Sq v t (S.indicator z) (c * a) := by
  have h' := h.smul (c : ℂ)
  have hn : ‖(c : ℂ)‖ = c := by simp [abs_of_nonneg hc]
  rw [hn] at h'
  refine h'.comp_inj Function.injective_id (fun i => ?_)
  rw [id_eq, Pi.smul_apply, norm_smul, hn, ← mul_assoc, mul_comm _ c]
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi]
    have := vpos i
    gcongr
    exact hv i hi
  · rw [Set.indicator_of_notMem hi, norm_zero, mul_zero, zero_pow (by decide)]
    positivity

private theorem bump (R : ℝ) (k : Z d) (s : ℝ) :
    wtR R k ^ s ≤ max 1 R ^ max s 0 * wt k ^ s := by
  rcases le_total 0 s with h|h
  · rw [max_eq_left h, ← Real.mul_rpow (by positivity) (wt_pos k).le]
    exact Real.rpow_le_rpow (wtR_pos ..).le (wtR_le ..) h
  · rw [max_eq_right h, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_nonpos (wt_pos k) (wt_le_wtR ..) h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Sq.toWtR (f : I → Z d)
    (h : HScale.Sq (fun i => wtR 1 (f i)) s z a) (R : ℝ) :
    HScale.Sq (fun i => wtR R (f i)) s z (max 1 R ^ max s 0 * a) := by
  rw [wtR_one] at h
  rw [← Set.indicator_univ z]
  exact changeSq h (by positivity) (fun i => wtR_pos R (f i)) (fun i _ => bump R (f i) s)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Sq.ofWtR (f : I → Z d)
    (h : HScale.Sq (fun i => wtR R (f i)) s z a) :
    HScale.Sq (fun i => wtR 1 (f i)) s z (max 1 R ^ max (-s) 0 * a) := by
  rw [wtR_one, ← Set.indicator_univ z]
  refine changeSq h (by positivity) (fun i => wt_pos (f i)) (fun i _ => ?_)
  generalize f i = k
  have hb := bump R k (-s)
  rw [Real.rpow_neg (wtR_pos ..).le, Real.rpow_neg (wt_pos k).le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul] at hb
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (wtR_pos R k) s)).mp hb

/-- Two-term estimate, splitting below and above the offset. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Sq.toWtR_two (f : I → Z d) (hR : 1 ≤ R) (hs : 0 ≤ s) {b : ℝ}
    (ha : HScale.Sq (fun i => wtR 1 (f i)) 0 z a)
    (hb : HScale.Sq (fun i => wtR 1 (f i)) s z b) :
    HScale.Sq (fun i => wtR R (f i)) s z ((2*R)^s * a + 2^s * b) := by
  rw [wtR_one] at ha hb
  have rp := zero_lt_one.trans_le hR
  have vp i := wtR_pos R (f i)
  rw [← Set.indicator_self_add_compl {i | wt (f i) ≤ R} z]
  refine (changeSq ha (by positivity) vp ?_).add (changeSq hb (by positivity) vp ?_)
  · intro i hi
    rw [Real.rpow_zero, mul_one]
    refine Real.rpow_le_rpow (vp i).le ((wtR_le_add hR _).trans ?_) hs
    rw [two_mul]
    exact add_le_add le_rfl hi
  · intro i hi
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (wt_pos ..).le]
    refine Real.rpow_le_rpow (vp i).le ((wtR_le_add hR _).trans ?_) hs
    rw [two_mul]
    exact add_le_add (le_of_not_ge hi) le_rfl

end

theorem bd_to_torR (hu : (tor d).Bd s u a) (R : ℝ) :
    (torR d R).Bd s u (max 1 R ^ max s 0 * a) := by
  rw [← torR_one] at hu
  exact bd_torR_iff.mpr ((bd_torR_iff.mp hu).toWtR id R)

theorem bd_of_torR (hu : (torR d R).Bd s u a) :
    (tor d).Bd s u (max 1 R ^ max (-s) 0 * a) := by
  rw [← torR_one]
  exact bd_torR_iff.mpr ((bd_torR_iff.mp hu).ofWtR id)

theorem torR_has (d : ℕ) (R : ℝ) : (torR d R).Has = (tor d).Has := by
  funext s u
  exact propext ⟨fun ⟨_, h⟩ => ⟨_, bd_of_torR h⟩, fun ⟨_, h⟩ => ⟨_, bd_to_torR h R⟩⟩

variable {ι : Type}

theorem liftR_zero (R : ℝ) (u : ι → D d) : liftR R 0 u = u := by
  funext i k
  simp [liftR]

theorem liftR_add (R j k : ℝ) (u : ι → D d) :
    liftR R (j+k) u = liftR R j (liftR R k u) := by
  funext i n
  simp only [liftR, Real.rpow_add (wtR_pos R n), mul_smul]

variable [Countable ι]

theorem torR_pi_has (d : ℕ) (R : ℝ) (ι : Type) [Countable ι] :
    ((torR d R).pi ι).Has = ((tor d).pi ι).Has := by
  funext s u
  apply propext
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, HScale.bd_pi_map h (by positivity) fun _ _ hi => bd_of_torR hi⟩
  · rintro ⟨_, h⟩
    exact ⟨_, HScale.bd_pi_map h (by positivity) fun _ _ hi => bd_to_torR hi R⟩

theorem bd_liftR_iff {j : ℝ} {u : ι → D d} :
    ((torR d R).pi ι).Bd s (liftR R j u) a ↔ ((torR d R).pi ι).Bd (s+j) u a := by
  let S := (torR d R).pi ι
  have h := HScale.sq_weight (s := s) (c := j) (a := S.read u) (r := a) S.one_le
  exact ⟨fun hu => ⟨h.mp hu.toSq, fun _ => trivial⟩, fun hu => ⟨h.mpr hu.toSq, fun _ => trivial⟩⟩

theorem has_liftR_iff {j : ℝ} {u : ι → D d} :
    ((torR d R).pi ι).Has s (liftR R j u) ↔ ((torR d R).pi ι).Has (s+j) u := by
  exact exists_congr fun _ => bd_liftR_iff

theorem norm_liftR (R s j : ℝ) (u : ι → D d) :
    ((torR d R).pi ι).norm s (liftR R j u) = ((torR d R).pi ι).norm (s+j) u := by
  let S := (torR d R).pi ι
  exact congrArg Real.sqrt <| tsum_congr fun i =>
    HScale.weight_term (s := s) (c := j) (a := S.read u) S.one_le ..

theorem op_liftR (d : ℕ) (ι : Type) [Countable ι] (R s j : ℝ) :
    ((torR d R).pi ι).Op (s+j) ((torR d R).pi ι) s (liftR R j) 1 := by
  constructor
  · intro u v _ _
    funext i k
    exact smul_add _ _ _
  · intro z u _
    funext i k
    exact smul_comm (wtR R k ^ j) z (u i k)
  · intro u a hu
    rwa [one_mul, bd_liftR_iff]

theorem pair_liftR (R j : ℝ) (u v : ι → D d) :
    ((torR d R).pi ι).pair (liftR R j u) v =
      ((torR d R).pi ι).pair u (liftR R j v) := by
  apply tsum_congr
  rintro ⟨i, k⟩
  change Z d at k
  change conj (wtR R k ^ j • u i k) * v i k = conj (u i k) * (wtR R k ^ j • v i k)
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.real_smul, mul_assoc,
    mul_left_comm]

end Torus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
