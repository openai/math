module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Optical-chart displacement cost

On a compact set, suppose we have:

* a regular optical label `u` (its differential nonzero and nonnegative
  on the future cone);
* an angle coordinate `z`;
* a parameter `t`;
* at each point, a future causal ray on which `u,z` have derivative zero
  and `t` has derivative positive.

Then `(∆z)^2 ≤ C ∆u` on causal paths. This will be used at the horizon
and to transfer angular information through the exterior (cf. Am2.2, Ao).

In fact one can perturb `u` by adding a little bit of `z`; since `z` has
derivative zero in the ray direction, restoring monotonicity on the cone
costs only a second-order correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Matrix Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
sb_fix_matrix

variable {n : ℕ} {c : Cone n} {p q r v : V n}

/-- Perturbation of a null monotone covector.

Here p=du, q=dz, r=dt. Pairings below are for the *dual* metric.
-/
private lemma Cone.tilt
    (hc : c.Good) (hp : c.mono p) (hp0 : p ≠ 0)
    (hv : c.causal v) (hpv : p ⬝ᵥ v = 0) (hqv : q ⬝ᵥ v = 0) (hrv : 0 < r ⬝ᵥ v) :
    bil c.g⁻¹ p r < 0 ∧ ∀ ε δ : ℝ,
      2 * bil c.g⁻¹ p r +
        (ε^2 * bil c.g⁻¹ q q + 2 * (ε * (δ * bil c.g⁻¹ q r)) +
         δ^2 * bil c.g⁻¹ r r) < 0 →
      c.mono (p + δ • (ε • q + δ • r)) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hrv
  obtain ⟨b, hb, align⟩ := hc.eq_smul_pos hv hv0
    (hc.mono_iff.mp hp) (neg_ne_zero.mpr (hc.raise_ne_zero hp0))
    (by rw [bil_neg_right, hc.bil_raise_right, hpv, neg_zero])
  have pair (a : V n) : bil c.g⁻¹ p a = -(b * (a ⬝ᵥ v)) := by
    rw [hc.inv.bil_comm]
    change a ⬝ᵥ _ = _
    rw [neg_eq_iff_eq_neg.mp align, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have pp : bil c.g⁻¹ p p = 0 := by rw [pair, hpv, mul_zero, neg_zero]
  have pq : bil c.g⁻¹ p q = 0 := by rw [pair, hqv, mul_zero, neg_zero]
  refine ⟨by rw [pair, neg_lt_zero]; exact mul_pos hb hrv, ?_⟩
  intro ε δ h
  by_cases hδ : δ = 0
  · rwa [hδ, zero_smul, add_zero]
  let s := ε • q + δ • r
  have neg : 2 * bil c.g⁻¹ p r + bil c.g⁻¹ s s < 0 := by
    unfold s
    rwa [bil_add_self hc.inv.isSymm, bil_smul_smul, bil_smul_smul,
      bil_smul_left, bil_smul_right]
  have ps : bil c.g⁻¹ p s = δ * bil c.g⁻¹ p r := by
    unfold s
    rw [bil_add_right, bil_smul_right, bil_smul_right, pq, mul_zero, zero_add]
  have norm : bil c.g⁻¹ (p + δ • s) (p + δ • s) < 0 := by
    rw [bil_add_self hc.inv.isSymm, pp, bil_smul_right, bil_smul_smul, ps]
    exact lt_of_eq_of_lt (by ring) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hδ) neg)
  rcases hc.temporal_or_neg norm with pos | neg
  · exact pos.mono
  · have hn := neg _ hv hv0
    unfold s at hn
    rw [neg_dotProduct, neg_pos, add_dotProduct, smul_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hpv, zero_add, hqv, mul_zero, zero_add, ← mul_assoc, ← sq] at hn
    exact (mul_pos (sq_pos_of_ne_zero hδ) hrv).not_gt hn |>.elim

namespace Lor
open SmoothBranching.Extensions

variable {M : Mfd 4} {g : Lor M} {K : Set M} {u z t : M → ℝ} {x : M}

private lemma continuousAt_jac_row (hu : CdAt M line 1 u x) :
    ContinuousAt
      (fun y => jac (flat 4) line (u ∘ (M.chart x).symm) (M.chart x y) 0) x := by
  have h : ContDiffAt ℝ 1 (inCharts M line u x (u x)) (M.chart x x) := by
    unfold CdAt CdWithinAt at hu
    simpa only [preimage_univ, contDiffWithinAt_univ] using hu.2 _ _ (M.mem x) (line.mem _)
  have hc : Continuous (fun A : Mat 1 4 => A 0) :=
    continuous_apply (0 : Fin 1) (A := fun _ => V 4)
  exact hc.continuousAt.comp ((matCL 1 4).symm.continuous.continuousAt.comp
    ((h.continuousAt_fderiv one_ne_zero).comp ((M.chart x).continuousAt (M.mem x))))

/-- Continuity of a scalar dual pairing, by computing in one chart. -/
public lemma GoodOn.continuousOn_bil_inv_jac (hg : g.GoodOn K)
    (hu : ∀ x ∈ K, CdAt M line 1 u x) (ht : ∀ x ∈ K, CdAt M line 1 t x) :
    ContinuousOn (fun x => bil (g.mat x)⁻¹ (jac M line u x 0) (jac M line t x 0)) K := by
  intro x hx
  let e := M.chart x
  let A (y) := jac (flat 4) M e.symm (e y)
  let H (y) := (g.inChart e).mat (e y)
  have H_def {y} (hy : y ∈ e.source) : H y = pull (g.mat y) (A y) := by
    change pull (g.mat (e.symm (e y))) (A y) = _
    rw [e.left_inv hy]
  have Hx : H x = g.mat x := by
    have Ax : A x = 1 := jac_chart_symm
    rw [H_def (M.mem x), Ax, pull_one]
  have hc : Continuous (Cone.g (n := 4)) :=
    continuous_def.mpr fun _ h => TopologicalSpace.isOpen_generateFrom_of_mem
      (.inl ⟨_, h, rfl⟩)
  have hH : ContinuousWithinAt H K x :=
    hc.continuousAt.comp_continuousWithinAt (hg.cont x hx x (M.mem x))
  have hi : ContinuousAt Inv.inv (H x) := by
    apply continuousAt_matrix_inv
    rw [Hx, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hg.good x hx).det_ne
  refine ((hi.comp_continuousWithinAt hH).bil
    (continuousAt_jac_row (hu x hx)).continuousWithinAt
    (continuousAt_jac_row (ht x hx)).continuousWithinAt).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (M.mem x))] with y hy he
  have row {f : M → ℝ} (hf : CdAt M line 1 f y) :
      jac (flat 4) line (f ∘ e.symm) (e y) 0 = (A y)ᵀ *ᵥ jac M line f y 0 := by
    rw [((hasJacAt_iff_source (M.isChart x) he).mp (hf.hasJacAt le_rfl)).jac,
      Matrix.mulVec_transpose]
    rfl
  have det : (A y).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse ((M.isChart x).jac_right_inv he)
  rw [Function.comp_apply, H_def he, row (hu y hy), row (ht y hy), bil_inv_pull _ det]

private lemma pick_parameter {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ × X → ℝ} (hf : Continuous f) (hf0 : ∀ x, f (0,x) < 0) :
    ∃ s > 0, ∀ x, f (s,x) < 0 := by
  have sub : {(0 : ℝ)} ×ˢ (univ : Set X) ⊆ f ⁻¹' Iio 0 := by
    rintro ⟨_, x⟩ ⟨rfl, _⟩
    exact hf0 x
  obtain ⟨U, V, ho, -, hu, hv, neg⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_Iio.preimage hf) sub
  obtain ⟨s, hs, h⟩ := (frequently_gt_nhds (0 : ℝ) |>.and_eventually
    (ho.mem_nhds (hu (mem_singleton _)))).exists
  exact ⟨s, hs, fun x => @neg (s,x) ⟨h, hv trivial⟩⟩

/-- A scalar angle `z` transported along the optical rays for `u`, with a
parameter `t` increasing along them. -/
public structure OpticalAt (g : Lor M) (u z t : M → ℝ) (x : M) : Prop where
  wTimeAt : g.WTimeAt u x
  ne : jac M line u x 0 ≠ 0
  cd_z : CdAt M line 1 z x
  cd_t : CdAt M line 1 t x
  ray : ∃ v, g.causal x v ∧ (jac M line u x *ᵥ v) 0 = 0 ∧
    (jac M line z x *ᵥ v) 0 = 0 ∧ 0 < (jac M line t x *ᵥ v) 0

private lemma OpticalAt.wTimeAt_tilt (h : g.OpticalAt u z t x)
    {ε δ : ℝ} (hp : (g.cone x).mono
      (jac M line u x 0 + δ • (ε • jac M line z x 0 + δ • jac M line t x 0))) :
    g.WTimeAt (fun y => u y + δ * (ε * z y + δ * t y)) x := by
  refine ⟨h.wTimeAt.cdAt.add (cdAt_const.mul
    ((cdAt_const.mul h.cd_z).add (cdAt_const.mul h.cd_t))), ?_⟩
  have hj : HasJacAt M line (fun y => u y + δ * (ε * z y + δ * t y))
      (jac M line u x + δ • (ε • jac M line z x + δ • jac M line t x)) x :=
    (h.wTimeAt.cdAt.hasJacAt le_rfl).add
      ((((h.cd_z.hasJacAt le_rfl).const_smul ε).add
        ((h.cd_t.hasJacAt le_rfl).const_smul δ)).const_smul δ)
  rw [hj.jac]
  exact hp

/-- Angular cost estimate. -/
public lemma GoodOn.optical_cost (hg : g.GoodOn K) (hc : IsCompact K)
    (h : ∀ x ∈ K, g.OpticalAt u z t x) :
    ∃ C > 0, ∀ ⦃x y⦄, g.Causal K x y → (z x - z y)^2 ≤ C * (u y - u x) := by
  have hu := fun x hx => (h x hx).wTimeAt.cdAt
  have hz := fun x hx => (h x hx).cd_z
  have ht := fun x hx => (h x hx).cd_t
  have tilt := fun x hx =>
    (h x hx).ray.elim fun v ⟨hv,h₁,h₂,h₃⟩ =>
      Cone.tilt (hg.good x hx) (h x hx).wTimeAt.nonneg (h x hx).ne hv h₁ h₂ h₃
  -- For a path from x to y, we'll tilt by ε=s(1+t(y)-t(x)), δ=s(z(x)-z(y)).
  -- Uniform s via compactness and strict negativity at s=0.
  let ε (a : ℝ × K × K × K) := a.1 * (1 + (t a.2.2.2 - t a.2.2.1))
  let δ (a : ℝ × K × K × K) := a.1 * (z a.2.2.1 - z a.2.2.2)
  let b (f f' : M → ℝ) (a : ℝ × K × K × K) :=
    let p : M := a.2.1
    bil (g.mat p)⁻¹ (jac M line f p 0) (jac M line f' p 0)
  have cb {f f' : M → ℝ} (h₁ : ∀ p ∈ K, CdAt M line 1 f p)
      (h₂ : ∀ p ∈ K, CdAt M line 1 f' p) : Continuous (b f f') :=
    (hg.continuousOn_bil_inv_jac h₁ h₂).domRestrict.comp continuous_snd.fst
  have cε : Continuous ε := by
    have ct : ContinuousOn t K := fun x hx => (ht x hx).continuousAt.continuousWithinAt
    exact continuous_fst.mul (continuous_const.add
      ((ct.domRestrict.comp continuous_snd.snd.snd).sub
       (ct.domRestrict.comp continuous_snd.snd.fst)))
  have cδ : Continuous δ := by
    have cz : ContinuousOn z K := fun x hx => (hz x hx).continuousAt.continuousWithinAt
    exact continuous_fst.mul ((cz.domRestrict.comp continuous_snd.snd.fst).sub
      (cz.domRestrict.comp continuous_snd.snd.snd))
  let f a := 2 * b u t a +
    (ε a ^ 2 * b z z a + 2 * (ε a * (δ a * b z t a)) + δ a ^ 2 * b t t a)
  have cf : Continuous f :=
    (continuous_const.mul (cb hu ht)).add
      ((((cε.pow 2).mul (cb hz hz)).add
        (continuous_const.mul (cε.mul (cδ.mul (cb hz ht))))).add
        ((cδ.pow 2).mul (cb ht ht)))
  have neg (a : K × K × K) : f (0,a) < 0 := by
    simpa [f, ε, δ] using mul_neg_of_pos_of_neg (show (0:ℝ)<2 from zero_lt_two)
      (tilt _ a.1.2).1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨s, hs, small⟩ := pick_parameter cf neg
  refine ⟨(s^2)⁻¹, by positivity, ?_⟩
  intro x y hxy
  let e := s * (1 + (t y - t x))
  let d := s * (z x - z y)
  have test : ∀ p ∈ K,
      g.WTimeAt (fun q => u q + d * (e * z q + d * t q)) p := by
    intro p hp
    apply (h p hp).wTimeAt_tilt
    exact (tilt p hp).2 e d (small
      (⟨p, hp⟩, ⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩))
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hs)]
  have hle := hxy.test_le test
  unfold d e at hle
  linear_combination hle

/-- Also useful when the optical label is clamped to constants outside a strip.
Only the label values strictly between the (out-of-order) endpoints matter. -/
public lemma Causal.test_le_of_between {y : M} (h : g.Causal K x y) (hu : ContinuousOn u K)
    (hw : ∀ p ∈ K, u y < u p → u p < u x → g.WTimeAt u p) : u x ≤ u y := by
  by_contra! hy
  obtain ⟨r, hry, hrx⟩ := exists_between hy
  refine hry.not_gt (h.of_local (fun a b => r < u a → r < u b)
    (fun h₁ h₂ ha => h₂ (h₁ ha)) ?_ hrx)
  intro p hp
  have cont {I : Set ℝ} (hI : I ∈ 𝓝 (u p)) : ∃ V ∈ 𝓝 p, MapsTo u (K ∩ V) I := by
    obtain ⟨V, hV, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hu p hp hI)
    exact ⟨V, hV, fun _ h => sub ⟨h.2, h.1⟩⟩
  rcases lt_trichotomy (u p) r with hr | hr | hr
  · obtain ⟨V, hV, hm⟩ := cont (Iio_mem_nhds hr)
    exact ⟨V, hV, fun _ _ hab ha => (ha.not_gt (hm hab.left_mem)).elim⟩
  · subst r
    obtain ⟨V, hV, hm⟩ := cont (Ioo_mem_nhds hry hrx)
    exact ⟨V, hV, fun _ _ hab ha => ha.trans_le (hab.test_le
      fun q hq => hw q hq.1 (hm hq).1 (hm hq).2)⟩
  · obtain ⟨V, hV, hm⟩ := cont (Ioi_mem_nhds hr)
    exact ⟨V, hV, fun _ _ hab _ => hm hab.right_mem⟩

public lemma GoodOn.optical_cost_vec [NeZero n] {f : M → V n}
    (hg : g.GoodOn K) (hc : IsCompact K)
    (h : ∀ x ∈ K, ∀ i, g.OpticalAt u (fun p => f p i) t x) :
    ∃ C > 0, ∀ ⦃x y⦄, g.Causal K x y → dist (f x) (f y) ^ 2 ≤ C * (u y - u x) := by
  choose C pos bound using fun i => hg.optical_cost hc fun x hx => h x hx i
  obtain ⟨i, hi⟩ := Finite.exists_max C
  refine ⟨C i, pos i, ?_⟩
  intro x y hxy
  have hu : 0 ≤ u y - u x :=
    sub_nonneg.mpr (hxy.test_le fun p hp => (h p hp i).wTimeAt)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j => dist (f x j) (f y j))
  calc
    _ ≤ dist (f x j) (f y j) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg ((dist_pi_le_iff dist_nonneg).mpr hj) _
    _ ≤ C j * (u y - u x) := by rw [Real.dist_eq, sq_abs]; exact bound j hxy
    _ ≤ _ := mul_le_mul_of_nonneg_right (hi j) hu

end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
