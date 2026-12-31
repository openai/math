module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Stability
import OAI.NumberTheory.Langlands.Kronecker

/-!
# Pairs of codes adapted to transversal frames

For two limiting frame systems related by a linear change R, "transversal"
means that the corresponding lattices intersect trivially. Then we can code
the two grids simultaneously so that the hashes, when comparing samples,
are compatible up to bounded rounding errors. This is robust to sufficiently
small perturbations of R.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Topology _root_.Filter

variable {ι : Type} [Fintype ι] {N : ℕ}

local notation "E" => ι → ℝ
local notation "D" => Bool × ι → ℝ

/-- Transversality condition. -/
def Transversal (R : (E) →L[ℝ] E) : Prop :=
  ∀ k l : ι → ℤ, R (vec k) = vec l → k = 0

namespace Code

open scoped Classical

private def basis (i : ι) : E := Pi.single i 1

private lemma expansion (x : E) : ∑ i, x i • basis i = x := by
  ext
  simp [basis, Pi.single_apply]

private lemma expansion_int (k : ι → ℤ) :
    ∑ i, k i • basis i = vec k := by
  simpa only [vec_apply, Int.cast_smul_eq_zsmul] using expansion (vec k)

private lemma make (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (G : (E) →L[ℝ] D)
    (k : ι → Bool × ι → ℤ)
    (hr : ∀ i j, residue N (k i) j = if j = (b,i) then 1 else 0)
    (ha : ∀ i, ‖G (basis i) - vec (k i)‖ ≤ δ) :
    ∃ c : Code ι N b, ‖G - c.M‖ ≤ Fintype.card ι * δ := by
  let M : (E) →L[ℝ] D :=
    { toFun := fun x => ∑ i, x i • vec (k i)
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have hm (i) : M (basis i) = vec (k i) := by
    change ∑ j, basis i j • _ = _
    simp [basis, Pi.single_apply]
  have e (l : ι → ℤ) : M (vec l) = vec (∑ i, l i • k i) := by
    rw [← expansion_int]
    simp only [map_sum, map_zsmul, hm]
  refine ⟨⟨M, fun l => ⟨_,e l,fun d j => ?_⟩⟩,?_⟩
  · simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, hr]
    by_cases hd : d = b
    · simp [hd,residue_apply]
    · simp [hd]
  apply (G-M).opNorm_le_bound (by positivity)
  intro x
  conv_lhs => rw [← expansion x, map_sum]
  calc
    _ ≤ ∑ _i : ι, ‖x‖ * δ := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [map_smul, norm_smul, sub_apply, hm]
      exact mul_le_mul (norm_le_pi_norm _ _) (ha _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private lemma prescribe (v : Bool × ι → (E))
    (hv : ∀ m : Bool × ι → ℤ, ∑ i, m i • v i = 0 → m = 0)
    (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : (E) →L[ℝ] D) (k : Bool × ι → Bool × ι → ℤ),
      (∀ i j, residue N (k i) j = if j = i then 1 else 0) ∧
      ∀ i, ‖H (v i) - vec (k i)‖ ≤ δ := by
  choose l t h using fun j => prescribe_form v hv (fun i => if j = i then 1 else 0)
    (show (0 : ℝ) < N from Nat.cast_pos.mpr (NeZero.pos N)) hδ
  refine ⟨ContinuousLinearMap.pi l, fun i j => (if j = i then 1 else 0) + t j i * N,
    fun i j => by simp [residue_apply], fun i => (pi_norm_le_iff_of_nonneg hδ.le).mpr fun j => ?_⟩
  rw [Pi.sub_apply, vec_apply]
  push_cast
  exact (h j i).le

private lemma approx (R : (E) →L[ℝ] E) (hR : Transversal R)
    (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Code ι N false) (d : Code ι N true), ‖d.M.comp R - c.M‖ < ε := by
  obtain ⟨δ,hδ,hs⟩ : ∃ δ : ℝ, 0 < δ ∧
      Fintype.card ι * δ * ‖R‖ + Fintype.card ι * δ < ε := by
    have ct : Continuous fun d : ℝ => Fintype.card ι * d * ‖R‖ + Fintype.card ι * d := by fun_prop
    have he : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    exact (he.and ((ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa)))).exists
  let v (p : Bool × ι) := cond p.1 (basis p.2) (R (basis p.2))
  obtain ⟨H,k,hr,ha⟩ := prescribe v (by
    intro m hm
    let a i := m (false,i)
    let b i := m (true,i)
    have e : vec b + R (vec a) = 0 := by
      rw [← expansion_int, ← expansion_int a, map_sum]
      simp only [map_zsmul]
      rwa [Fintype.sum_prod_type, Fintype.sum_bool] at hm
    have ea : a = 0 := hR a (-b) (by rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]; exact e)
    rw [ea,map_zero,map_zero,add_zero] at e
    ext ⟨(_|_),i⟩
    · exact congrFun ea i
    · exact_mod_cast (show (b i : ℝ) = 0 from congrFun e i)) N hδ
  obtain ⟨c,hc⟩ := make false hδ.le (H.comp R) (k ∘ Prod.mk false)
    (fun i => hr (false,i)) (fun i => ha (false,i))
  obtain ⟨d,hd⟩ := make true hδ.le H (k ∘ Prod.mk true)
    (fun i => hr (true,i)) (fun i => ha (true,i))
  have hn : ‖d.M.comp R - H.comp R‖ ≤ Fintype.card ι * δ * ‖R‖ := by
    rw [norm_sub_rev]
    exact ((H-d.M).opNorm_comp_le R).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  exact ⟨c,d,
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hn hc)).trans_lt hs⟩

end Code

/-- Compatibility from the c-frame to the d-frame. -/
def Compatible (B : ℕ) (c : Code ι N false) (d : Code ι N true)
    (R : (E) →L[ℝ] E) : Prop :=
  ‖R‖ ≤ B ∧ ‖d.M.comp R - c.M‖ ≤ 1 / N

theorem compatible_pair (R : (E) →L[ℝ] E) (hR : Transversal R)
    (B : ℕ) (hB : ‖R‖ < B) (N : ℕ) [NeZero N] :
    ∃ (c : Code ι N false) (d : Code ι N true), ∀ᶠ R' in 𝓝 R, Compatible B c d R' := by
  obtain ⟨c,d,h⟩ := Code.approx R hR N (one_div_pos.mpr
    (show (0:ℝ) < N from Nat.cast_pos.mpr (NeZero.pos N)))
  have ct : Continuous fun R' : (E) →L[ℝ] E => ‖d.M.comp R' - c.M‖ := by fun_prop
  refine ⟨c,d,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hB),
    ct.continuousAt.eventually (gt_mem_nhds h)] with _ h₁ h₂
  exact ⟨le_of_lt h₁,le_of_lt h₂⟩

variable {F : Type} [Field F] [NumberField F]

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame in
/-- The matching consequence. -/
lemma Compatible.match_grid [NeZero N] {B : ℕ} {c : Code ι N false} {d : Code ι N true}
    {R : (E) →L[ℝ] E} (h : Compatible B c d R)
    {w w' : FinPlace F} (T : Frame ι w) (U : Frame ι w')
    (hi : T.I = U.I) (he : ∀ y, U.x y = R (T.x y))
    (ha : (U.grid d).amount ≤ 2 * (T.grid c).amount) :
    (T.grid c).Match (U.grid d) (Sample.fee (coef ι B)) := by
  refine Sample.match_fee (coef_pos _ _) (U.few_grid d _ T.letter_injective (fun a => ?_)
    B (fun a => ?_) ha)
  · refine accurate_compare c T U d a _ (hi ▸ T.mem a) ?_
    change ‖d.M (U.x (T.letter a)) - c.M (T.x (T.letter a))‖ ≤ 1
    rw [he]
    refine ((d.M.comp R - c.M).le_opNorm (T.x (T.letter a))).trans
      ((mul_le_mul h.2 (T.bound_letter _) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  · rw [he]
    exact (R.le_opNorm _).trans
      (mul_le_mul h.1 (T.bound_letter _) (norm_nonneg _) (by positivity))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
