module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.Bridge
import OAI.NumberTheory.BSD.AG.Widths.Add
import Mathlib.Analysis.Normed.Field.Approximation

/-!
## Inverse metric bound for tensor products of ordinary sections

Successively test a tensor at points of the different scopes.
The sup is over geometric points, but to apply factor coordinate bounds
we want algebraic coefficients. We can approximate any complex coefficient
arbitrarily closely by algebraic numbers for the world under consideration.
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits RankCircuits.EC ShaFiniteness

/-! ### Density at each world -/

-- As in RankCircuits.XL.North.Global
open Polynomial in
lemma approx_padic_alg (p : Nat.Primes) (x : PadicAlgCl p.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, IsAlgebraic ℚ y ∧ ‖x - y‖ < ε := by
  let f := minpoly ℚ_[p] x
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hm : f.Monic := minpoly.monic hx
  let n := f.natDegree
  have hn : 0 < n := minpoly.natDegree_pos hx
  let r := max ‖x‖ 1
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right ..)
  let δ := (ε/r)^n / ((n : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hden : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
  obtain ⟨g,hg,hdeg,hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hden hm hd
  obtain ⟨y,hy,hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hd
    (show aeval x f = 0 from minpoly.aeval _ _) hm (hg.map _)
    ((hg.natDegree_map _).trans hdeg.symm) hc (IsAlgClosed.splits _)
  have hy0 : aeval y g = 0 := by simpa using (mem_aroots.mp hy).2
  refine ⟨y, (show IsIntegral ℚ y from ⟨g,hg,hy0⟩).isAlgebraic, hxy.trans_le ?_⟩
  change (((n : ℝ)+1) * δ)^((n : ℝ)⁻¹) * r ≤ ε
  have hδ : ((n : ℝ)+1) * δ = (ε/r)^n := mul_div_cancel₀ _ (by positivity)
  rw [hδ, Real.pow_rpow_inv_natCast (by positivity) hn.ne', div_mul_cancel₀ _ hr.ne']

public lemma approx_world (w : World) (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Kalg, w.v (x - y) < ε := by
  cases w with
  | inf g =>
    obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (g x).re _ (half_pos hε)
    obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (g x).im _ (half_pos hε)
    let y := (a : ℂ) + b * Complex.I
    have hq (x : ℚ) : (x : ℂ) ∈ alg := by simp
    have hy : y ∈ alg := add_mem (hq _) (mul_mem (hq _) Kalg.I_mem)
    have mem := (map_mem_algebraicClosure_iff g.symm.toRingHom.toRatAlgHom).mpr hy
    refine ⟨⟨g.symm y, mem⟩, ?_⟩
    change ‖g (x - g.symm y)‖ < _
    rw [map_sub, RingEquiv.apply_symm_apply]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp [y]
    rw [Real.dist_eq] at ha hb
    linarith only [ha,hb]
  | @fin p e =>
    have dense : DenseRange (fun z : PadicAlgCl p.val => (z : Cp p)) :=
      UniformSpace.Completion.denseRange_coe
    obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp dense (e x) _ (half_pos hε)
    obtain ⟨b,hb,bd⟩ := approx_padic_alg p a (half_pos hε)
    let φ : PadicAlgCl p.val →+* ℂ := e.symm.toRingHom.comp (algebraMap _ _)
    have mem := (map_mem_algebraicClosure_iff φ.toRatAlgHom).mpr (mem_algebraicClosure_iff.mpr hb)
    refine ⟨⟨φ b, mem⟩, ?_⟩
    change ‖e (x - e.symm b)‖ < _
    rw [map_sub, RingEquiv.apply_symm_apply, ← dist_eq_norm]
    apply (dist_triangle _ (a : Cp p) _).trans_lt
    refine (add_lt_add ha ?_).trans_eq (add_halves ε)
    exact (UniformSpace.Completion.dist_eq a b).trans_lt (by simpa [dist_eq_norm] using bd)

open Filter Topology in
lemma bound_extend (w : World) {X : Type*} {ι : Type} [Fintype ι]
    (f : X → ι → ℂ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (n : ι → ℝ) (bd : ∀ x i, w.v (f x i) * m x ≤ n i)
    (C : ℝ) (i : ι)
    (h : ∀ (d : ι → Kalg) (b : ℝ),
      (∀ x, w.v (∑ j, d j * f x j) * m x ≤ b) → w.v (d i) ≤ C * b)
    (c : ι → ℂ) (b : ℝ)
    (hc : ∀ x, w.v (∑ j, c j * f x j) * m x ≤ b) :
    w.v (c i) ≤ C * b := by
  let r (ε : ℝ) := b + ε * ∑ j, n j
  have lim : Tendsto (fun ε => C * r ε + ε) (𝓝[>] 0) (𝓝 (C*b)) := by
    have : Continuous (fun ε => C * r ε + ε) := by unfold r; fun_prop
    simpa [ContinuousWithinAt,r] using this.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  choose d hd using fun j => approx_world w (c j) hε
  rw [← add_sub_cancel (d i : ℂ) (c i)]
  refine (w.v.add_le _ _).trans (add_le_add (h d (r ε) ?_) (hd i).le)
  intro x
  have eq : ∑ j, d j * f x j =
      (∑ j, c j * f x j) - ∑ j, (c j - d j) * f x j := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  refine le_trans (mul_le_mul_of_nonneg_right (w.v.sub_le _ 0 _) (hm x)) ?_
  rw [sub_zero, zero_sub, w.v.map_neg, add_mul]
  refine add_le_add (hc x) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (w.v.sum_le _ _) (hm x)) ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_mul,mul_assoc]
  exact mul_le_mul (hd j).le (bd x j) (mul_nonneg (w.v.nonneg _) (hm x)) hε.le

namespace TensorEstimate

-- Avoid costly searches via ℂ-scalar restriction
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

open AG AG.stage Module

variable {E : Geo} {U V : Width} {I J K : Scope}
variable {ι κ : Type}

local notation "R" => LR.of ℂ
local notation "k" => Kalg
local notation "S" => sections E false
local notation "N" => supOrd E
local notation "L" => line E Kalg.I false
local notation "P" => power E false
local notation "ρ" => algebraMap Kalg ℂ

def ev (U : Width) (x : P I R) : MarkVal →ₗ[k] ℂ where
  toFun a := decode (L I U) a (ρ,x)
  map_add' := by simp
  map_smul' := by
    intro c a
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, Val.mul_apply]
    rfl

def wt (U : Width) (w : World) (x : P I R) : ℝ :=
  metric (L I U) w (ρ,x)

lemma wt_pos (w : World) (x : P I R) : 0 < wt U w x := metric_pos ..

local notation "pr" => power.resize E false

lemma pair (hi : I ⊆ K) (hj : J ⊆ K) (hd : Disjoint I J)
    (x : P I R) (y : P J R) :
    ∃ z : P K R, pr K I z = x ∧ pr K J z = y := by
  let z : P K R := fun i => if h : i.val ∈ I then x ⟨i.val,h⟩
    else power.get E false J i.val y
  refine ⟨z, ?_, ?_⟩
  · funext i
    change power.get E false K i.val z = _
    rw [power.get_apply _ (hi i.property)]
    simp [z,i.property]
  · funext i
    change power.get E false K i.val z = _
    rw [power.get_apply _ (hj i.property)]
    have ne : i.val ∉ I := Finset.disjoint_right.mp hd i.property
    simp [z, ne, power.get_apply _ i.property]

lemma mem [EncodeAPI] (hu : RawWidth false U) (hi : U.In I) (x : S U) :
    x.val ∈ realized (L I U) := by
  rw [realized_line _ hu hi]
  exact x.property

lemma ev_def (x : P I R) (a : MarkVal) :
    ev U x a = decode (L I U) a (ρ,x) := rfl

variable [GradeAPI]

lemma ev_resize [MarkAPI] [EncodeAPI] (hu : RawWidth false U) (hi : U.In I)
    (ik : I ⊆ K) (a : S U) (z : P K R) :
    ev U z a = ev U (pr K I z) a := by
  have h := (EncodePull.resize E false K I).decode_pull (mem hu hi a)
  rw [pull_line_resize _ _ _ _ hi, pullM_proj_of_mem_sections a.property (hi.mono ik)] at h
  rw [ev_def, ev_def, h]
  rfl

lemma ev_mul [EncodeAPI] (hu : RawWidth false U) (hv : RawWidth false V)
    (hi : U.In I) (hj : V.In I) (a : S U) (b : S V) (x : P I R) :
    ev (U+V) x (a.val * b.val) = ev U x a * ev V x b := by
  rw [ev_def, line_add_right _ _ _ _ _ hv, decode_mul (mem hu hi a) (mem hv hj b)]
  rfl

variable [MetricAPI]

lemma wt_resize (hi : U.In I) (w : World) (z : P K R) :
    wt U w z = wt U w (pr K I z) := by
  unfold wt
  rw [← pull_line_resize E Kalg.I false K hi,
    metric_pull (thetalike_line ..) (mul_comp_resize _).symm]
  rfl

lemma wt_add (hv : RawWidth false V) (w : World) (z : P K R) :
    wt (U+V) w z = wt U w z * wt V w z := by
  unfold wt
  rw [line_add_right _ _ _ _ _ hv,
    metric_add (thetalike_line ..) (thetalike_line ..)]

variable [SupOrdBridge]

lemma sup_le (hu : RawWidth false U) (hi : U.In I) (w : World) (a : MarkVal) (b : ℝ) :
    N U w a ≤ b ↔ ∀ x : P I R, w.v (ev U x a) * wt U w x ≤ b := by
  rw [supOrd_eq_decode_line E hu hi]
  exact sNorm_le_iff (thetalike_line ..) (decode_section (L I U) a) ρ w b

lemma test (hu : RawWidth false U) (hi : U.In I) (w : World) (a : MarkVal) (x : P I R) :
    w.v (ev U x a) * wt U w x ≤ N U w a :=
  (sup_le hu hi w a _).mp le_rfl x

variable [Fintype ι]

lemma test_pair [MarkAPI] [EncodeAPI]
    (hu : RawWidth false U) (hv : RawWidth false V)
    (hi : U.In I) (hj : V.In J) (hd : Disjoint I J)
    (f : ι → S U) (g : ι → S V) (x : P I R) (y : P J R) (w : World) :
    w.v (∑ i, ev V y (g i) * ev U x (f i)) * wt U w x * wt V w y ≤
      N (U+V) w (∑ i, (f i).val * (g i).val) := by
  let K' := I ∪ J
  have ik : I ⊆ K' := Finset.subset_union_left
  have jk : J ⊆ K' := Finset.subset_union_right
  have ui := hi.mono ik
  have vj := hj.mono jk
  obtain ⟨z,rfl,rfl⟩ := pair ik jk hd x y
  rw [← wt_resize hi, ← wt_resize hj, mul_assoc, ← wt_add hv]
  refine le_trans (le_of_eq ?_) (test (hu.add hv) (ui.add vj) w _ z)
  rw [map_sum (ev _ _)]
  simp_rw [ev_mul hu hv ui vj, ev_resize hu hi ik, ev_resize hv hj jk]
  simp only [mul_comm]

lemma scalar (hu : RawWidth false U) (hi : U.In I)
    (f : Basis ι k (S U)) (i : ι) (w : World)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : S U, w.v (f.repr a i) ≤ C * N U w a)
    (c : ι → ℂ) (b : ℝ)
    (hc : ∀ x : P I R, w.v (∑ j, c j * ev U x (f j)) * wt U w x ≤ b) :
    w.v (c i) ≤ C * b := by
  refine bound_extend w (fun x j => ev U x (f j)) (wt U w)
    (fun _ => (wt_pos ..).le) _ (fun x j => test hu hi w _ x) C i ?_ c b hc
  intro d B hB
  have ha := h (∑ j, d j • f j)
  rw [f.repr_sum_self] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left ((sup_le hu hi w _ B).mpr ?_) hC)
  intro x
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]
  exact hB x

variable [MarkAPI] [EncodeAPI]

lemma slice (hu : RawWidth false U) (hv : RawWidth false V)
    (hi : U.In I) (hj : V.In J) (hd : Disjoint I J)
    (f : Basis ι k (S U)) (g : ι → S V) (i : ι) (w : World)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : S U, w.v (f.repr a i) ≤ C * N U w a) :
    N V w (g i) ≤ C * N (U+V) w (∑ j, (f j).val * (g j).val) := by
  refine (sup_le hv hj w _ _).mpr fun y => ?_
  rw [← le_div_iff₀ (wt_pos ..), mul_div_assoc]
  refine scalar hu hi f i w hC h (fun j => ev V y (g j)) _ (fun x => ?_)
  exact (le_div_iff₀ (wt_pos ..)).mpr (test_pair hu hv hi hj hd f g x y w)

/-- Tensor product estimate: if the two bases give bounds on coordinates,
so does the product basis, with product cost. -/
public lemma tensor [Fintype κ]
    (hu : RawWidth false U) (hv : RawWidth false V)
    (hi : U.In I) (hj : V.In J) (hd : Disjoint I J)
    (f : Basis ι k (S U)) (g : Basis κ k (S V)) (b : Basis (ι × κ) k (S (U+V)))
    (prod : ∀ i j, (b (i,j)).val = (f i).val * (g j).val)
    (w : World) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ a : S U, ∀ i, w.v (f.repr a i) ≤ C * N U w a)
    (hg : ∀ a : S V, ∀ i, w.v (g.repr a i) ≤ D * N V w a)
    (a : S (U+V)) (t) :
    w.v (b.repr a t) ≤ C * D * N (U+V) w a := by
  let s (i) := ∑ j, b.repr a (i,j) • g j
  have eq : a.val = ∑ i, (f i).val * (s i).val := by
    conv_lhs => rw [← b.sum_repr a, Fintype.sum_prod_type]
    simp only [s, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      prod, Finset.mul_sum, mul_smul_comm]
  obtain ⟨i,j⟩ := t
  have repr : g.repr (s i) j = b.repr a (i,j) := by unfold s; rw [g.repr_sum_self]
  rw [← repr, mul_comm C D, mul_assoc, eq]
  exact (hg _ _).trans (mul_le_mul_of_nonneg_left
    (slice hu hv hi hj hd f s i w hC (fun x => hf x i)) hD)

end TensorEstimate

end OAI.NumberTheory.BSD
