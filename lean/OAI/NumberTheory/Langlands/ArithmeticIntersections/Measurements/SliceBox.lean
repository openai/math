module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Leaf.Leaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Sharp
public import OAI.ArithmeticGeometry.Langlands.QuotientLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
import OAI.ArithmeticGeometry.Langlands.BoxSmallModules
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Managed observations for boxes with several rows, and the sharp example

* A box state is the finite join of its records and one **fair**
  (thus managed) request per tested row.
* Colength convention for its price: finite and continuous in all real
  levels; quotient length by the joint kernel.
* Sharpness after W:act: fair request and robust-cost upper bound (matching
  the standalone increase of `Sharp.ratio_cost`).
* Many tests bundled in one.
* Small-module criterion at value-group depths.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open Exposure Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]

namespace Ensemble.Pattern

variable {ι : Type} [Finite ι] (P : Pattern p ι) (b : Pack p ι X)
variable (a : Apt N)

/-- One row from its own holding, with all records in the box pattern. -/
def request (l : Line p ι) : Request p N X Unit P.sites where
  a := a
  t := l.time
  v i := i.1 - axis l.time
  r _ := l.read.comap b.mat
  f _ := l.f

omit [Finite ι] in
theorem state_eq [Nontrivial N] [VerticalSystem] (c : LocalScene p N) :
    P.state b c a = recs c a P.sites ⊔
      ⨆ l ∈ P.rows, (P.request b a l).exactObs c := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [state, recs, Request.exactObs, Request.recs, request, Line.test,
    sup_le_iff, iSup_le_iff, atTime_sub, Subtype.forall, forall_const]
  exact and_congr_right fun h =>
    forall_congr' fun _ => forall_congr' fun _ => (and_iff_right h).symm

variable {P b} {t : ℝ}

theorem Valid.fair (h : P.Valid b t) {l} (hl : l ∈ P.rows) :
    (P.request b a l).Fair := by
  have hx := h.rows l hl
  refine ⟨⟨⟨⟨_, hx.site⟩, sub_self _⟩, fun _ => hx.allowed.1.comap _, fun _ => hx.lsc⟩, fun _ => ?_⟩
  have fin := hx.finite
  rw [Pack.μ, ← lintegral_indicator b.open_shell.measurableSet] at fin
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) fin
  filter_upwards [hx.off] with q hq
  by_cases hy : q ∈ b.shell
  · rw [Set.indicator_of_mem hy]
    exact tsub_le_self
  obtain ⟨v, hv, eq⟩ := g_attain h.nonempty l.time q
  rw [eq] at hq
  exact (tsub_eq_zero_of_le ((hq hy).trans
    (le_iSup (fun i : P.sites => ENNReal.ofReal ⟪i.1 - axis l.time, q⟫) ⟨v, hv⟩))).trans_le zero_le

omit [Finite X] in
/-- The pointwise L uses the finite continuous colength by joint kernel.
For branch rows, at value-group levels this is literal by `slice_rat`. -/
theorem Valid.colength [ProfileAPI] (h : P.Valid b t) :
    let v := fun d : P.Index → ℝ => boxLen p ((ι → AinfC p) ⧸ balls (P.read b) d)
    Continuous v ∧
    (∀ d, v d ≠ ∞) ∧
    P.L b t = fun q => (v (P.levels t q)).toReal := by
  simp only [boxLen_quotient]
  refine ⟨?_, fun d => ?_, rfl⟩
  · simpa [Capacity.gen_apply] using
      (Capacity.gen (fun _ : Unit => ⊤)).continuous_balls h.read
  · let := Fintype.ofFinite P.Index
    have bound := out_bound h.read (x := 0) le_rfl d
    rw [balls] at bound
    simp only [(h.read _).ball_top le_rfl, iInf_top] at bound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound

end Ensemble.Pattern

/-- Branch readings are independent of lifts from the branch quotient:
here `X` can index the box coordinates, or the letters. -/
theorem branch_eq_lifts {K : Type} [Field K] (σ : K →+* Cp p) (m : ℕ)
    {u v : X → AinfOrder p K} (h : ∀ x, AinfOrder.branch p σ 0 ^ m ∣ u x - v x) :
    branch σ m u = branch σ m v := by
  refine Reading.ext ?_ rfl
  funext d
  ext z
  let f := AinfOrder.branch p σ 0 ^ m
  let I := slice p f d
  have hf : f ∈ I := mem_slice_self _ _ _
  have hi : combine p u z - combine p v z ∈ I := by
    let := Fintype.ofFinite X
    rw [combine_apply, combine_apply, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    refine I.sum_mem fun x _ => ?_
    obtain ⟨a, ha⟩ := h x
    rw [← smul_sub, ha, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hf)
  change combine p u z ∈ I ↔ combine p v z ∈ I
  exact ⟨fun hu => by simpa using I.sub_mem hu hi,
    fun hv => by simpa using I.add_mem hi hv⟩

namespace Sharp

def request (ap : Apt N) (y : X → unitBall (Cp p)) (v u : Plane) (a r : ℝ) :
    Request p N X Unit (Leaf.Index []) where
  a := ap
  t := 0
  v := Subtype.val
  r _ := .physical y
  f _ q := ENNReal.ofReal (depth v u a r q)

variable [Nontrivial X] [Nontrivial N] [VerticalSystem] [TestAPI]
variable (c : LocalScene p N) (ap : Apt N)
variable (y : X → unitBall (Cp p)) (v : Plane) {u : Plane} {a r : ℝ}

/-- The sharp example: as well as standalone increase (`ratio_cost`),
that difference works as a robust upper bound. Also, realized by a
fair request and the destination record. -/
theorem increment [RunPricing]
    (hy : ∀ i j, i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (hu : u ≠ 0) (ha : 0 < a) (le : r ≤ Nat.card X) :
    (request ap y v u a r).Fair ∧
    (request ap y v u a r).exactObs c = before c ap y v u a r ∧
    (after c ap y v u a r).val ≤ (before c ap y v u a r).val.shift
      ((after c ap y v u a r).val.price - (before c ap y v u a r).val.price) := by
  let G : Game p X Unit := ⟨u, a, Nat.card X, fun _ => (), .physical y⟩
  let eq : X ≃ (Unit × Unit) × X := ⟨fun x => (((), ()), x), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  have hG : G.Valid :=
    ⟨hu, ha, by change (1 : ℝ) < Nat.card X; exact_mod_cast Finite.one_lt_card (α := X),
      .active eq (fun _ => rfl) rfl y (fun i j _ => hy i j) rfl⟩
  have hd : IsDepth (depth v u a r) := IsDepth.indicator (.of_continuous (by fun_prop)) isOpen_slab
  let l : Leaf := ⟨0, [], fun q => ENNReal.ofReal (depth v u a r q)⟩
  have hl : l.Valid G := by
    refine ⟨ExtendedTest.ofReal_lsc.mpr hd, ?_, ae_of_all _ fun q hn => ?_⟩
    · have i : Integrable (depth v u a r) G.μ :=
        ((integrable_zero _ _ _).sup
          (integrableOn_inner_slab hu ha v).integrable).indicator measurableSet_slab
      exact i.lintegral_lt_top
    · have h : q ∉ slab u a (r * a) := fun hq =>
        hn ⟨hq.1, hq.2.trans_le (mul_le_mul_of_nonneg_right le ha.le)⟩
      simp [l, depth, h]
  have e : (request ap y v u a r).exactObs c = before c ap y v u a r := by
    simp [request, Request.exactObs, Request.recs, before,
      Leaf.Index, iSup_subtype, c.etest_ofReal _ _ (valid_physical _) hd, Apt.atTime]
  refine ⟨hl.fair _ hG.valid, e, ?_⟩
  rw [after, ← e]
  have h₁ := hl.run ap c
  have h₂ := h₁.record v
  change G.Run c ap ((request ap y v u a r).exactObs c) _ _ _ at h₁
  change G.Run c ap ((request ap y v u a r).exactObs c ⊔ _) _ _ _ at h₂
  rw [h₁.price hG, h₂.price hG, ← EReal.coe_sub]
  simpa only [sup_left_idem] using h₁.increment h₂ hG

/-- Thus an actual negative example for activation at smaller ratio. -/
theorem failure [Pricing]
    (hy : ∀ i j, i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (hu : u ≠ 0) (ha : 0 < a) (hr : 1 ≤ r) (lt : r < Nat.card X) (hv : v ≠ 0) :
    let s := before c ap y v u a r
    c.Held s (0,0) id ∧ c.Held s (ap.atTime 0 v) (fun _ => ()) ∧
      (∀ᵐ q ∂Λ Plane, q ∈ slab u a (r * a) → ENNReal.ofReal ⟪v,q⟫ ≤
        (c.spectrum s).profile ap 0 id (.physical y) q) ∧
      ¬ c.Held s (ap.atTime 0 v) id := by
  intro s
  have hd : IsDepth (depth v u a r) := IsDepth.indicator (.of_continuous (by fun_prop)) isOpen_slab
  have h := (c.test_le_iff_id (a := ap) (t := 0) (s := s) (valid_physical y) hd).mp le_sup_right
  rw [Spectrum.accepts_iff _ (valid_physical y) hd] at h
  refine ⟨h.1, by simp [c.held_iff], ?_, fun hn => ?_⟩
  · filter_upwards [h.2] with q hq hmem
    rw [depth, Set.indicator_of_mem hmem] at hq
    exact (ENNReal.ofReal_le_ofReal (le_max_right ..)).trans hq
  have k := price_rises c ap y v hy hu ha hr lt hv
  simp [Apt.atTime, c.held_iff] at hn
  change c.D.record (ap.site v) id ≤ s at hn
  rw [after, sup_eq_left.mpr hn] at k
  exact lt_irrefl _ k

end Sharp

namespace LocalScene

variable [Nontrivial N] [Nonempty X] [VerticalSystem] [TestAPI]

/-- The box patterns use finitely many tests, but each can already bundle
many thresholds at a given record and reading (apply price results when
the supremum satisfies the integrability requirement). -/
theorem bundle (c : LocalScene p N) (a : Apt N) (t : ℝ)
    {r : Reading p X} (hr : r.Valid) {ι : Type*} [Nonempty ι]
    {f : ι → Plane → ℝ≥0∞} (hf : ∀ i, LowerSemicontinuous (f i)) :
    let F := fun q => ⨆ i, f i q
    LowerSemicontinuous F ∧
      (∀ (off : Plane → Prop) (g : Plane → ℝ≥0∞),
        (∀ᵐ q ∂Λ Plane, off q → F q ≤ g q) ↔
          ∀ i, ∀ᵐ q ∂Λ Plane, off q → f i q ≤ g q) ∧
      c.etest a t r F = ⨆ i, c.etest a t r (f i) := by
  intro F
  let U (i : ι) : Set (Plane × ℝ≥0∞) := {x | x.2 < f i x.1}
  have op (i) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨z, l, u⟩ := exists_between (show x.2 < f i x.1 from hx)
    filter_upwards [(continuous_snd.tendsto x).eventually (gt_mem_nhds l),
      (continuous_fst.tendsto x).eventually (hf i _ _ u)] with y h k
    exact h.trans k
  obtain ⟨T, cte, e⟩ := TopologicalSpace.isOpen_iUnion_countable U op
  have iff (off : Plane → Prop) (g : Plane → ℝ≥0∞) :
      (∀ᵐ q ∂Λ Plane, off q → F q ≤ g q) ↔
        ∀ i, ∀ᵐ q ∂Λ Plane, off q → f i q ≤ g q := by
    refine ⟨fun h i => h.mono fun q k ho => iSup_le_iff.mp (k ho) i, fun h => ?_⟩
    have : ∀ᵐ q ∂Λ Plane, ∀ i ∈ T, off q → f i q ≤ g q :=
      (ae_ball_iff cte).mpr fun i _ => h i
    filter_upwards [this] with q hq ho
    refine iSup_le fun i => le_of_not_gt fun hlt => ?_
    have : (q, g q) ∈ ⋃ i, U i := Set.mem_iUnion.mpr ⟨i, hlt⟩
    rw [← e] at this
    obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp this
    exact (hq j hj ho).not_gt hj'
  have ls : LowerSemicontinuous F := lowerSemicontinuous_iSup hf
  refine ⟨ls, iff, ?_⟩
  rw [← State.pull_id (x := c.etest a t r F), ← State.pull_id (x := ⨆ i, c.etest a t r (f i))]
  apply eq_of_forall_ge_iff
  intro s
  simp only [State.pull_iSup, iSup_le_iff, c.etest_le_iff hr ls, c.etest_le_iff hr (hf _),
    forall_and, forall_const]
  exact and_congr_right fun _ => by simpa only [true_implies] using iff (fun _ => True) _

end LocalScene

namespace Reading

private theorem small_iInf {ι : Type} [Finite ι]
    (U : ι → Submodule (AinfC p) (X → AinfC p))
    (h : ∀ i, BoxSmall p ((X → AinfC p) ⧸ U i)) :
    BoxSmall p ((X → AinfC p) ⧸ (⨅ i, U i)) := by
  let f := LinearMap.pi fun i => (U i).mkQ
  rw [show (⨅ i, U i) = f.ker from by simp [f, LinearMap.ker_pi]]
  exact ((BoxSmall.pi h).range f).equiv f.quotKerEquivRange.symm

/-- At depths in the value group, quotient by joint kernel
lies in the small module class. -/
theorem balls_small {ι : Type} [Finite ι] {r : ι → Reading p X}
    (h : ∀ i, (r i).Valid) (a : ι → ℚ) :
    BoxSmall p ((X → AinfC p) ⧸ balls r (fun i => a i * Real.log p)) := by
  apply small_iInf
  intro i
  obtain ⟨_, _, k, y, hr⟩ := (h i).model' (a i * Real.log p)
  rw [hr _ le_rfl]
  apply small_iInf
  intro j
  let f := (boxRect p (k j) (a i)).mkQ.comp (combine p (y j))
  have eq : (digit (k j) (y j)).ball (a i * Real.log p) = f.ker := by
    simp [f, LinearMap.ker_comp, digit, slice_digit]
  rw [eq]
  exact ((boxSmall_rect ..).range f).equiv f.quotKerEquivRange.symm

end Reading

namespace Ensemble

open NumberField Module

variable {ι F : Type} [Finite ι] [Field F] (e : Basis ι ℤ (𝓞 F)) (L : ι → ℕ) (c : ι → ℤ)

/-- Applicability to literal boxes in the ring of integers. -/
theorem box (h : ∀ i, 0 < L i) :
    let T := {x : 𝓞 F // ∀ i, e.repr x i ∈ Set.Ico (c i) (c i + L i)}
    Finite T ∧ Nonempty T ∧ Nat.card T = ∏ᶠ i, L i ∧
      Function.Injective (fun x : T => fun i => e.repr x.val i) := by
  intro T
  let B := fun i => Finset.Ico (c i) (c i + L i)
  let f : T ≃ (∀ i, B i) := {
    toFun x i := ⟨_, Finset.mem_Ico.mpr (x.property i)⟩
    invFun x := ⟨e.equivFun.symm (fun i => x i), fun i => by
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      exact Finset.mem_Ico.mp (x i).property⟩
    left_inv x := Subtype.ext (by simp only [← Basis.equivFun_apply, LinearEquiv.symm_apply_apply])
    right_inv x := funext fun i => Subtype.ext (by
      simp only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply])
  }
  have card : Nat.card T = ∏ᶠ i, L i := by
    let _ := Fintype.ofFinite ι
    rw [Nat.card_congr f, Nat.card_pi, finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ico]
    simp
  have pos : 0 < Nat.card T := by
    let _ := Fintype.ofFinite ι
    rw [card, finprod_eq_prod_of_fintype]
    exact Finset.prod_pos fun i _ => h i
  have := Nat.card_pos_iff.mp pos
  exact ⟨this.2, this.1, card, fun _ _ he => f.injective (funext fun i =>
    Subtype.ext (congrFun he i))⟩

open scoped TensorProduct

/-- The tensor product order in box coordinates. -/
theorem coords (p : ℕ) [Fact p.Prime] :
    ∃ g : AinfOrder p F ≃ₗ[AinfC p] (ι → AinfC p),
      ∀ x : 𝓞 F, ∀ i, g (algebraMap (𝓞 F) _ x) i = (e.repr x i : AinfC p) := by
  let f := Algebra.IsPushout.equiv ℤ (AinfC p) (𝓞 F) (AinfOrder p F)
  refine ⟨f.toLinearEquiv.symm.trans (e.baseChange (AinfC p)).equivFun, fun x i => ?_⟩
  rw [show algebraMap (𝓞 F) _ x = f.toLinearEquiv (1 ⊗ₜ x) by
    simp [f, Algebra.IsPushout.equiv_tmul]]
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Basis.equivFun_apply, Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]

/-- For the side coordinate of the residue activation lemma. -/
theorem card_prod_fiber {C I : Type} (a : C) :
    Nat.card {x : C × I // x.1 = a} = Nat.card I :=
  Nat.card_congr
    ⟨fun x => x.val.2, fun i => ⟨(a,i), rfl⟩,
      fun x => Subtype.ext (Prod.ext x.property.symm rfl), fun _ => rfl⟩

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
