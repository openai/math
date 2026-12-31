module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Hahn–Banach for gauges

Because a gauge can have a proper domain, extending a functional controlled by
it is useful even if the original functional was itself defined partly outside
the domain. We use linear maps into the ambient space to specify the extension
constraint.

* `p.dual`: gauge on linear forms
* `Gauge.Valid.ball_iff_dual`: closed ball membership tested by dual unit forms
* `Gauge.Valid.lift_dual`: Hahn–Banach with an (extended) seminorm
* `Gauge.Valid.separator`: dual forms modulo subspace
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge

set_option autoImplicit false

public section

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

@[expose] def dual (p : Gauge E) : Gauge (E →ₗ[ℝ] ℝ) :=
  (p.op ofNorm).pull (⇑)

namespace Valid

variable {p : Gauge E} (hp : p.Valid) {x : E} {f : E →ₗ[ℝ] ℝ} {a r C : ℝ}
include hp

theorem dual : p.dual.Valid :=
  (hp.op ofNorm_valid).pull (fun _ _ => rfl) (fun _ _ => rfl)

omit hp in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.abs_dual_le (hf : p.dual f C) (hx : p x r) :
    |f x| ≤ C * r := hf.2 hx

omit hp in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.dual_le (hf : p.dual f C) (hx : p x r) :
    f x ≤ C * r := le_of_abs_le (abs_dual_le hf hx)

theorem dual_iff :
    p.dual f C ↔ ∀ x, p x 1 → f x ≤ C := by
  constructor
  · exact fun h x hx => by simpa only [mul_one] using dual_le h hx
  · intro h
    refine op_of_unit hp ofNorm_valid (f := f)
      (fun a x _ => map_smul f a x) (fun x hx => ?_)
    have := h (-x) (hp.neg hx)
    rw [map_neg] at this
    exact abs_le.mpr ⟨neg_le.mp this, h x hx⟩

theorem norm_dual (hx : p.mem x) :
    ∃ f, p.dual f 1 ∧ f x = p.norm x := by
  let y : hp.Space := ⟨x, hx⟩
  obtain ⟨g, hg, hy⟩ := exists_dual_vector'' ℝ y
  let l : hp.dom →ₗ[ℝ] ℝ := g.toLinearMap
  obtain ⟨f, hf⟩ := l.exists_extend
  have he (x' : hp.Space) : f x'.val = g x' :=
    DFunLike.congr_fun hf (show hp.dom from x')
  refine ⟨f, hp.dual_iff.mpr ?_, (he y).trans hy⟩
  intro x hx
  let x' : hp.Space := ⟨x, 1, hx⟩
  exact (he x').le.trans (le_of_abs_le ((g.le_opNorm x').trans
    ((mul_le_of_le_one_left (_root_.norm_nonneg x') hg).trans (hp.norm_le hx))))

theorem dual_not_mem (hx : ¬p.mem x) (a : ℝ) :
    ∃ f, p.dual f 0 ∧ f x = a := by
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : hp.dom →ₗ[ℝ] ℝ) hx a
  refine ⟨f, hp.dual_iff.mpr ?_, hfx⟩
  exact fun _ hy => (DFunLike.congr_fun hf ⟨_, 1, hy⟩).le

theorem ball_iff_dual :
    p x r ↔ ∀ f, p.dual f 1 → f x ≤ r := by
  constructor
  · exact fun h f hf => (dual_le hf h).trans_eq (one_mul r)
  · intro h
    by_cases hm : p.mem x
    · obtain ⟨f, hf, he⟩ := hp.norm_dual hm
      exact hp.ball_iff.mpr ⟨hm, he ▸ h f hf⟩
    · obtain ⟨f, hf, he⟩ := hp.dual_not_mem hm (r + 1)
      exact False.elim ((lt_add_one r).not_ge
        (he ▸ h f (hp.dual.mono hf zero_le_one)))

/-- Obtain any allowed value. -/
theorem dual_exact (hC : 0 ≤ C) (ha : ∀ r, p x r → |a| ≤ C * r) :
    ∃ f, p.dual f C ∧ f x = a := by
  by_cases hm : p.mem x
  · have ha := ha _ (hp.self hm)
    rcases (hp.norm_nonneg x).eq_or_lt with h | h
    · rw [← h, mul_zero, abs_nonpos_iff] at ha
      exact ⟨0, hp.dual.zero_of_nonneg hC, ha.symm⟩
    obtain ⟨f, hf, he⟩ := hp.norm_dual hm
    refine ⟨(a / p.norm x) • f, hp.dual.mono (hp.dual.smul _ hf) ?_, ?_⟩
    · rwa [mul_one, abs_div, abs_of_pos h, div_le_iff₀ h]
    · rw [LinearMap.smul_apply, smul_eq_mul, he, div_mul_cancel₀ _ h.ne']
  · obtain ⟨f, hf, he⟩ := hp.dual_not_mem hm a
    exact ⟨f, hp.dual.mono hf hC, he⟩

/-- Extend across a map; domination is needed only on inputs landing in-domain. -/
theorem lift_dual (L : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] ℝ)
    (hC : 0 ≤ C) (h : ∀ x r, p (L x) r → f x ≤ C * r) :
    ∃ g : E →ₗ[ℝ] ℝ, g ∘ₗ L = f ∧ p.dual g C := by
  -- Use gauge modulo the graph, on E × ℝ.
  let m : E × D →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ E D - L ∘ₗ LinearMap.snd ..).prod (f ∘ₗ LinearMap.snd ..)
  have hp' : (p.pull (Prod.fst (β := D))).Valid := hp.pull (fun _ _ => rfl) (fun _ _ => rfl)
  have hq := hp'.push (f := m) (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..)
  suffices hs : ∀ r, (p.pull Prod.fst).push m (0, 1) r → |(1 : ℝ)| ≤ C * r by
    obtain ⟨k, hk, he⟩ := hq.dual_exact hC hs
    refine ⟨k ∘ₗ LinearMap.inl .., ?_, hp.dual_iff.mpr ?_⟩
    · refine LinearMap.ext fun x => ?_
      change k (L x, 0) = f x
      have hf : |k (m (0, x))| ≤ C * 0 :=
        abs_dual_le hk (hp'.push_apply m hp.zero)
      have hm : m (0, x) = f x • (0, 1) - (L x, 0) :=
        Prod.ext (by change 0 - L x = f x • (0 : E) - L x; rw [smul_zero])
          (by change f x = f x * 1 - 0; rw [mul_one, sub_zero])
      rw [mul_zero, abs_nonpos_iff, hm, map_sub, map_smul, he,
        smul_eq_mul, mul_one, sub_eq_zero] at hf
      exact hf.symm
    · intro y hy
      have hm : m (y, 0) = (y, 0) :=
        Prod.ext (show y - L 0 = y by rw [map_zero, sub_zero]) (map_zero f)
      change k (y, 0) ≤ C
      exact (dual_le hk (hm ▸ hp'.push_apply m (x := (y, 0)) hy)).trans_eq (mul_one _)
  · intro r hr
    rw [abs_one]
    have hs (s : ℝ) (hs : r < s) : 1 ≤ C * s := by
      obtain ⟨⟨y, x⟩, he, hy⟩ := hr s hs
      have hyx : y = L x := sub_eq_zero.mp (congrArg Prod.fst he)
      subst y
      exact ((congrArg Prod.snd he : f x = 1).symm.le).trans (h _ _ hy)
    rcases hC.eq_or_lt with hC | hC
    · subst C
      simpa only [zero_mul] using hs _ (lt_add_one r)
    · rw [← div_le_iff₀' hC]
      exact le_of_forall_gt_imp_ge_of_dense fun s h => (div_le_iff₀' hC).mpr (hs s h)

/-- Sharp separator modulo a subspace given by a linear image. -/
theorem separator (L : D →ₗ[ℝ] E) (ha : 0 ≤ a)
    (h : ∀ y r, p (x - L y) r → a ≤ r) :
    ∃ f, p.dual f 1 ∧ f x = a ∧ ∀ y, f (L y) = 0 := by
  let M : ℝ × D →ₗ[ℝ] E :=
    (LinearMap.fst ..).smulRight x - L ∘ₗ LinearMap.snd ..
  let v : ℝ × D →ₗ[ℝ] ℝ :=
    (LinearMap.fst ..).smulRight a
  have hv : ∀ y r, p (M y) r → v y ≤ 1 * r := by
    rintro ⟨t, y⟩ r hM
    rw [one_mul]
    change t * a ≤ r
    rcases le_or_gt t 0 with ht | ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht ha).trans (hp.nonneg hM)
    rw [← le_inv_mul_iff₀ ht]
    apply h (t⁻¹ • y)
    have hz := hp.smul t⁻¹ hM
    change p (t⁻¹ • (t • x - L y)) _ at hz
    rwa [smul_sub, inv_smul_smul₀ ht.ne', ← map_smul, abs_of_pos (inv_pos.mpr ht)] at hz
  obtain ⟨f, hf, hb⟩ := hp.lift_dual M v zero_le_one hv
  have he (t : ℝ) (y : D) : f (t • x - L y) = t * a := DFunLike.congr_fun hf (t, y)
  exact ⟨f, hb, by simpa using he 1 0, fun y => by simpa using he 0 y⟩

/-- Approximation criterion. -/
theorem approx_iff_dual (L : D →ₗ[ℝ] E) :
    (∀ s > r, ∃ y, p (x - L y) s) ↔
      ∀ f, p.dual f 1 → (∀ y, f (L y) = 0) → f x ≤ r := by
  constructor
  · intro h f hf he
    refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    obtain ⟨y, hy⟩ := h s hs
    simpa only [map_sub, he, sub_zero, one_mul] using dual_le hf hy
  · intro h s hs
    by_contra hn
    have hr : 0 ≤ r := h 0 (hp.dual.zero_of_nonneg zero_le_one) fun _ => rfl
    have hm (y : D) (t : ℝ) (hy : p (x - L y) t) : s ≤ t :=
      le_of_not_gt fun ht => hn ⟨y, hp.mono hy ht.le⟩
    obtain ⟨f, hf, he, hz⟩ := hp.separator L (hr.trans hs.le) hm
    exact hs.not_ge (he ▸ h f hf hz)

end Valid

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge
