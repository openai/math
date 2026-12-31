module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.BasicCalculusOfQCBounds
public import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
import Mathlib.Data.Set.Finite.List

/-!
# Transferring QC estimates

Besides the direct algebra (`BasicCalculusOfQCBounds.lean`), we need some structural ways
to prove QC.

* Integral bounds.
* Extracting from jets.
* Smaller generators.
* Change of variables compatible with generators. In particular:
  `qc_movement` for testing via displacement coordinates.
* Inverting a small scalar perturbation.
* `NearPull`, `QC.compose`, `QC.uncompose`: a change of variables
  **almost** compatible with generators, as needed in `Z` for
  time-dependent relabeling.

For the last part, think of the change of variables as a bridge:
we want to take a whole string of generators across. See
`fill`. Index a table by pairs of strings (the outer and inner
generators with respect to the change). By moving across one at
a time, the total error is small in terms of the whole-table bound.
So it suffices to have bounds when the outer string is empty;
or just when the inner string is empty. This works in the same QC
norm with no loss of radius; and we require no QC perturbation
calculation on an inverse.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {X B E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {p : CostBounds} {k n : ℕ} {A : ℝ} {s : Set X}

section Direct

/-! ## Exact compatibility -/

variable {Y C : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

variable {ι : Type*}

section

variable (g : ι → X) (h : ι → Y) (l : List ι) {f : Y → E}

/-- Precomposing by a smooth map whose derivative takes generators
to generators. -/
theorem gdirs_comp {w : X → Y} (sw : ContDiff ℝ ∞ w)
    (hw : ∀ x i, fderiv ℝ w x (g i) = h i) (sf : ContDiff ℝ ∞ f) :
    gdirs g l (f ∘ w) = gdirs h l f ∘ w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [gdirs_cons, ih, gdir,
      fderiv_comp x ((smooth_gdirs h l sf).differentiable (by simp) _)
        (sw.differentiable (by simp) x), ContinuousLinearMap.comp_apply, hw]
    rfl

theorem gdirs_affine (a : Y) (L : X →L[ℝ] Y)
    (hw : ∀ i, L (g i) = h i) (sf : ContDiff ℝ ∞ f) :
    gdirs g l (fun x => f (a + L x)) = fun x => gdirs h l f (a + L x) := by
  exact gdirs_comp g h l (contDiff_const.add L.contDiff)
    (fun x i => by rw [fderiv_const_add, L.fderiv]; exact hw i) sf

end

variable {d : Set B}
variable {g : ι → X × B} {h : ι → X × B} {f : X × B → E}

/-- Shrink each generator independently. -/
theorem QC.gens (hf : QC p k n g f s d A)
    (hh : ∀ i, ∃ c : ℝ, |c| ≤ 1 ∧ h i = c • g i) :
    QC p k n h f s d A := by
  choose c hc he using hh
  refine ⟨hf.nonneg, hf.smooth, fun l hl b hb => ?_⟩
  let r := ∏ i, c (l.get i)
  have e : gdirs h l f = fun z => r • gdirs g l f z := by
    funext z
    rw [gdirs_iter _ _ _ hf.smooth, gdirs_iter _ _ _ hf.smooth]
    simp only [Function.comp_def, he, r, ContinuousMultilinearMap.map_smul_univ]
  rw [e]
  refine ((hf.bound l hl b hb).const_smul r).weaken
    (mul_le_of_le_one_left (by have := hf.nonneg; positivity) ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (by intros; positivity) (fun _ _ => hc _)

theorem QC.rescale {R r : ℝ} (hf : QC p k n (R • g) f s d A) (hr : 0 < r) (hle : r ≤ R) :
    QC p k n (r • g) f s d A := by
  have hR := hr.trans_le hle
  exact hf.gens fun i => ⟨r / R, (abs_of_pos (by positivity)).trans_le ((div_le_one hR).mpr hle),
    by simp [smul_smul, hR.ne']⟩

theorem QC.unscale {R : ℝ} (hf : QC p k n (R • g) f s d A) (hR : 1 ≤ R) :
    QC p k n g f s d A := by
  simpa only [one_smul] using hf.rescale zero_lt_one hR

/-- Precompose, when each spatial slice maps to a slice by translation. -/
theorem QC.reparam (hf : QC p k n g f s d A)
    {g' : ι → X × C} {s' : Set X} {d' : Set C} {w : X × C → X × B}
    (sw : ContDiff ℝ ∞ w) (hw : ∀ z i, fderiv ℝ w z (g' i) = g i)
    (hw' : ∀ c ∈ d', ∃ b ∈ d, ∃ a : X,
      (∀ x, w (x, c) = (a + x, b)) ∧ MapsTo (fun x => a + x) s' s) :
    QC p k n g' (f ∘ w) s' d' A := by
  refine ⟨hf.nonneg, hf.smooth.comp sw, fun l hl c hc => ?_⟩
  rw [gdirs_comp _ g _ sw hw hf.smooth]
  obtain ⟨b, hb, a, ha, ham⟩ := hw' c hc
  exact ((hf.bound l hl b hb).shift ham).congr fun _ _ => .of_forall fun x => by simp [slice, ha]

/-- Characterize QC by movements at every offset. At each `b` it
suffices to take QC at a single displacement parameter, if the motion
takes the test generators precisely to desired directions. -/
theorem qc_movement {g' : ι → X × C} (sf : ContDiff ℝ ∞ f)
    (w : B → X × C → X × B)
    (sw : ∀ b ∈ d, ContDiff ℝ ∞ (w b))
    (hw : ∀ b ∈ d, ∀ z i, fderiv ℝ (w b) z (g' i) = g i)
    (hz : ∀ b ∈ d, ∀ x, w b (x, 0) = (x, b)) :
    QC p k n g f s d A ↔
    0 ≤ A ∧ ∀ b ∈ d, QC p k n g' (f ∘ w b) s {0} A := by
  constructor
  · intro hf
    exact ⟨hf.nonneg, fun b hb => hf.reparam (sw b hb) (hw b hb)
      (by rintro _ rfl; exact ⟨b, hb, 0, by simpa using hz b hb, by simp [MapsTo]⟩)⟩
  · rintro ⟨ha, hf⟩
    refine ⟨ha, sf, fun l hl b hb => ?_⟩
    have h := (hf b hb).bound l hl 0 rfl
    rw [gdirs_comp _ g _ (sw b hb) (hw b hb) sf] at h
    exact h.congr fun _ _ => .of_forall fun x => by simp [slice, hz b hb]

/-! ## Extraction from large jets -/

theorem jet_strings {f : Y → E} {y : Y} {r : ℝ} {m : ℕ}
    (hf : JetBoundAt m 1 r f y A) (hr : 0 < r) (G : ι → Y) (hg : ∀ i, m * ‖G i‖ ≤ r)
    (l : List ι) (hl : k + l.length ≤ m) :
    JetBoundAt k 1 r (gdirs G l f) y A := by
  induction l generalizing k with
  | nil => exact hf.order (by simpa using hl)
  | cons i l ih =>
    rw [List.length_cons] at hl
    have hi : JetBoundAt (k + 1) 1 r (gdirs G l f) y A := ih (by omega)
    apply (hi.dir hr (G i)).weaken
    rw [max_self, Real.rpow_one, mul_right_comm, div_mul_eq_mul_div]
    exact mul_le_of_le_one_left hi.nonneg ((div_le_one hr).mpr
      ((mul_le_mul_of_nonneg_right
        (show (k : ℝ) + 1 ≤ m by exact_mod_cast show k + 1 ≤ m by omega)
        (norm_nonneg _)).trans (hg i)))

/-- Extract QC from large jets in alternate coordinates. At each pair
`(x,b)` we can pull back by a separate linear map L. Need a large jet
of the pullback and room at its radius for the spatial viscous scale
and many times each generator. -/
theorem QC.of_jet (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hV : 0 < p.V) (ha : 0 ≤ A) (hs : Convex ℝ s) (sf : ContDiff ℝ ∞ f)
    (h : ∀ b ∈ d, ∀ x ∈ s,
      ∃ (r : ℝ) (L : Y →L[ℝ] X × B) (M : X →L[ℝ] Y),
        0 < r ∧
        JetBoundAt (k + 1 + n) 1 r (fun y => f ((x, b) + L y)) 0 A ∧
        (∀ v, L (M v) = (v, 0)) ∧ ‖M‖ * p.V⁻¹ ≤ r ∧
        (∀ i, ∃ v, L v = g i ∧ ((k : ℝ) + 1 + n) * ‖v‖ ≤ r)) :
    QC p k n g f s d ((k + 2 : ℝ) * A) := by
  refine ⟨by positivity, sf, fun l hl b hb => ?_⟩
  refine (JetBoundOn.holder (A := A) ?_ hs ⟨by norm_num, by norm_num⟩ (by positivity)).weaken
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _))
  intro x hx
  obtain ⟨r, L, M, hr, hj, hM, hM', hg⟩ := h b hb x hx
  choose G hG hG' using hg
  have hj' := jet_strings (k := k + 1) hj hr G (fun i => by push_cast; exact hG' i) l (by omega)
  rw [gdirs_affine _ g _ _ _ hG sf, ← neg_add_cancel (M x)] at hj'
  apply (hj'.pull M hM').congr
  exact .of_forall fun z => by simp [slice, hM, ← add_assoc]

/-! ## Integral QC bounds

Need commutation for the full integral through all derivative orders.
Then `row_factor` gives it on slices and on strings of generator directions.
-/

theorem gdirs_ofFn {i : ℕ} {f : X → E} (g : ι → X)
    (hf : ContDiff ℝ ∞ f) (x) (l : Fin i → ι) :
    gdirs g (List.ofFn l) f x = iteratedFDeriv ℝ i f x (g ∘ l) := by
  let h (j : ℕ) (e : j = i) :
      iteratedFDeriv ℝ j f x (g ∘ l ∘ Fin.cast e) = iteratedFDeriv ℝ i f x (g ∘ l) := by
    subst j; rfl
  have hm : (List.ofFn l).get = l ∘ Fin.cast (List.length_ofFn) :=
    funext (List.get_ofFn l)
  rw [gdirs_iter _ _ _ hf, hm]
  exact h _ _

open _root_.MeasureTheory

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

open ContinuousLinearMap

/-- Feed one direction into the first slot of the derivative tensor. -/
private theorem iter_dir_factor (x a : X) (j : ℕ) :
    ∃ L : (X [×(j + 1)]→L[ℝ] E) →L[ℝ] (X [×j]→L[ℝ] E), ∀ f, ContDiff ℝ ∞ f →
      iteratedFDeriv ℝ j (gdir a f) x = L (iteratedFDeriv ℝ (j + 1) f x) := by
  let K := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) E
  refine ⟨(apply ℝ _ a).comp K.toContinuousLinearEquiv.toContinuousLinearMap, fun f hf => ?_⟩
  ext v
  change iteratedFDeriv ℝ j (gdir a f) x (id ∘ v) = K _ a v
  rw [continuousMultilinearCurryLeftEquiv_apply,
    ← gdirs_ofFn id (smooth_gdir _ hf), gdirs_gdir _ _ _ hf]
  change _ = iteratedFDeriv ℝ (j + 1) f x (id ∘ Fin.cons a v)
  rw [← gdirs_ofFn id hf, List.ofFn_succ, Fin.cons_zero]
  simp [gdirs_cons]

/-- Derivatives of a row on a slice factor by a CLM from a single
derivative of the input. That lets the integral commute not only
with making the row and slicing but with taking all spatial derivatives.
No finite-dimensionality assumptions. -/
private theorem row_factor (g : ι → X × B) (b : B) (x : X) (i : ℕ) (l : List ι) :
    ∃ (j : ℕ) (L : ((X × B) [×j]→L[ℝ] E) →L[ℝ] (X [×i]→L[ℝ] E)), ∀ f, ContDiff ℝ ∞ f →
      iteratedFDeriv ℝ i (slice (gdirs g l f) b) x =
        L (iteratedFDeriv ℝ j f (x, b)) := by
  induction l with
  | nil =>
    let K := inl ℝ X B
    refine ⟨i, ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => K),
      fun f hf => ?_⟩
    ext v
    change iteratedFDeriv ℝ i (slice f b) x (id ∘ v) = iteratedFDeriv ℝ i f (x, b) (K ∘ v)
    rw [← gdirs_ofFn id (smooth_slice hf b), ← gdirs_ofFn K hf]
    exact congrFun (gdirs_comp id K _ (contDiff_id.prodMk (contDiff_const (c := b)))
      (fun x i => DFunLike.congr_fun
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)).fderiv i) hf) x
  | cons a l ih =>
    obtain ⟨j, L, h⟩ := ih
    -- Commute the directional derivative inside, then factor again
    obtain ⟨K, e⟩ := iter_dir_factor (E := E) (x, b) (g a) j
    refine ⟨j + 1, L.comp K, fun f hf => ?_⟩
    rw [gdirs_cons, ← gdirs_gdir _ _ _ hf, h _ (smooth_gdir _ hf), e _ hf, comp_apply]

variable [CompleteSpace E]

private theorem rowIntegral {f : T → X × B → E} (hf : SmoothIntegrand ∞ f μ univ)
    (g : ι → X × B) (l) (b) (x) :
    IntegralJetAt k μ (fun t => slice (gdirs g l (f t)) b)
      (slice (gdirs g l (fun v => ∫ t, f t v ∂μ)) b) x := by
  have h := contDiff_iff_contDiffAt.mpr fun _ => hf.contDiffAt trivial
  have row (i : ℕ) :
      Integrable (fun t => iteratedFDeriv ℝ i (slice (gdirs g l (f t)) b) x) μ ∧
        iteratedFDeriv ℝ i (slice (gdirs g l (fun v => ∫ t, f t v ∂μ)) b) x =
          ∫ t, iteratedFDeriv ℝ i (slice (gdirs g l (f t)) b) x ∂μ := by
    obtain ⟨j, L, e⟩ := row_factor (E := E) g b x i l
    have hi := hf.iter_integrable (x := (x, b)) trivial (nat_le_infty j)
    have ee : (fun t => L (iteratedFDeriv ℝ j (f t) (x, b))) =ᵐ[μ]
        (fun t => iteratedFDeriv ℝ i (slice (gdirs g l (f t)) b) x) :=
      hf.smooth.mono fun t ht => (e _ (contDiff_iff_contDiffAt.mpr fun y => ht y trivial)).symm
    refine ⟨(L.integrable_comp hi).congr ee, ?_⟩
    rw [e _ h, hf.iter_integral trivial (nat_le_infty j), ← L.integral_comp_comm hi]
    exact integral_congr_ae ee
  exact ⟨((smooth_slice (smooth_gdirs g l h) b).of_le (nat_le_infty k)).contDiffAt,
    fun i _ => (row i).1, fun i _ => (row i).2⟩

/-- Integral of QC families; `SmoothIntegrand` is a qualitative
condition (local domination sufficient). -/
theorem QC.integral {f : T → X × B → E} {A : T → ℝ}
    (hf : SmoothIntegrand ∞ f μ univ) (ha : Integrable A μ)
    (hq : ∀ᵐ t ∂μ, QC p k n g (f t) s d (A t)) :
    QC p k n g (fun z => ∫ t, f t z ∂μ) s d (∫ t, A t ∂μ) := by
  have h := contDiff_iff_contDiffAt.mpr fun _ => hf.contDiffAt trivial
  refine ⟨integral_nonneg_of_ae (hq.mono fun t ht => ht.nonneg), h, fun l hl b hb => ?_⟩
  rw [← integral_const_mul]
  exact HolderJetOn.integral (fun x _ => rowIntegral hf g l b x) (ha.const_mul _)
    (hq.mono fun t ht => ht.bound l hl b hb)

end Direct

/-! ## Testing on finite sets -/

/-- Some finite price on any finite spatial set. -/
theorem exists_holder_finite {f : X → E} (hf : ContDiff ℝ ∞ f) (hs : s.Finite) (k : ℕ) (α r : ℝ) :
    ∃ A, HolderJetOn k α r f s A := by
  obtain ⟨a, ha⟩ := (hs.image (jetNorm k 1 r f)).exists_le
  obtain ⟨b, hb⟩ := ((hs.prod hs).image
    (fun (x, y) => djet k 1 r f x f y / (dist x y / r) ^ α)).exists_le
  refine ⟨max 0 (max a b), HolderJetOn.of_djet (fun x hx =>
    ⟨(hf.of_le (nat_le_infty _)).contDiffAt,
      (ha _ (mem_image_of_mem _ hx)).trans (le_max_of_le_right (le_max_left ..))⟩) ?_⟩
  intro hr x hx y hy
  by_cases h : x = y
  · subst y
    rw [djet_self]
    positivity
  have := dist_pos.mpr h
  rw [← div_le_iff₀ (by positivity)]
  exact (hb _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_of_le_right (le_max_right ..))

/-- Test only on finite subsets. -/
theorem holder_of_finite {f : X → E} {α r : ℝ}
    (h : ∀ t ⊆ s, t.Finite → HolderJetOn k α r f t A) :
    HolderJetOn k α r f s A :=
  ⟨fun x hx => (h {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).jetOn x rfl,
    fun hr x hx y hy => (h {x, y}
      (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
      ((finite_singleton y).insert x)).sub_le hr x (Or.inl rfl) y (Or.inr rfl)⟩

section

variable {ι : Type*}

private theorem finite_fee {f : ι → X → E} {t : Set ι} (ht : t.Finite) (w : ι → ℕ)
    (h : ∀ i, ∃ C, EOn p k (f i) s C) :
    ∃ C, 0 ≤ C ∧ ∀ i ∈ t, EOn p k (f i) s ((w i).factorial * C) := by
  choose d hd using h
  obtain ⟨a, ha⟩ := (ht.image d).bddAbove
  refine ⟨max a 0, le_max_right .., fun i hi => (hd i).weaken ?_⟩
  refine (ha ⟨i, hi, rfl⟩).trans ((le_max_left a 0).trans ?_)
  exact le_mul_of_one_le_left (le_max_right ..) (by exact_mod_cast Nat.factorial_pos _)

variable [Finite ι] {g : ι → X × B} {f : X × B → E}

theorem exists_qc {b : B} (hs : ContDiff ℝ ∞ f)
    (h : ∀ l, ∃ C, EOn p k (slice (gdirs g l f) b) s C) :
    ∃ C, QC p k n g f s {b} C := by
  have L : {l : List ι | l.length ≤ n}.Finite := List.finite_length_le ..
  obtain ⟨C, h₀, h⟩ := finite_fee L List.length h
  exact ⟨C, h₀, hs, fun l hl _ hb => (mem_singleton_iff.mp hb).symm ▸ h l hl⟩

/-- Therefore, at each fixed parameter, QC finiteness on any
finite spatial set is automatic. -/
theorem finite_QC (hf : ContDiff ℝ ∞ f) (hs : s.Finite) (b : B) :
    ∃ C, QC p k n g f s {b} C :=
  exists_qc hf fun l => exists_holder_finite (smooth_slice (smooth_gdirs g l hf) b) hs ..

/-! ## Small scalar inversion -/

theorem inv_feedback {t : ℝ} (ht : 0 < 1 + t) :
    (1 + t)⁻¹ = 1 - t * (1 + t)⁻¹ := by
  rw [eq_sub_iff_add_eq, ← one_add_mul, mul_inv_cancel₀ ht.ne']

variable {z : X × B → ℝ}

/-- Reciprocal of one plus a small discrepancy. Work on a finite set,
where there's some price C for the reciprocal before feedback.
Subtracting the discrepancy times the reciprocal from one
gives the reciprocal again, now with price ≤ 1 + C/2. -/
theorem QC.invSmall {d : Set B} (h : QC p k n g z s d A)
    (ha : (n + 1 : ℝ) * A ≤ 1 / 4) (hp : ∀ v, 0 < 1 + z v) :
    QC p k n g (fun v => (1 + z v)⁻¹) s d 3 := by
  let w v := (1 + z v)⁻¹
  have sw : ContDiff ℝ ∞ w := (contDiff_const.add h.smooth).inv (fun v => (hp v).ne')
  have fb : w = fun v => 1 - z v • w v := funext fun v => inv_feedback (hp v)
  refine ⟨by norm_num, sw, fun l hl b hb => holder_of_finite fun t ht ft => ?_⟩
  suffices QC p k n g w t {b} 3 from this.bound l hl b rfl
  apply QC.priceTest.absorb (finite_QC sw ft b)
  intro C c H
  refine ⟨1 + C / 2, by linarith only [c], ?_⟩
  have z' := h.subset ht (singleton_subset_iff.mpr hb)
  rw [fb]
  refine ((QC.const (1 : ℝ)).sub (z'.smul H)).weaken ?_
  rw [norm_one]
  linarith only [mul_le_mul_of_nonneg_right ha H.nonneg]

/-- Same estimate on spatial bounds; simply use zero string depth. -/
theorem EOn.invSmall {f : X → ℝ}
    (hf : EOn p k f s A) (sf : ContDiff ℝ ∞ f) (ha : A ≤ 1 / 4) (hp : ∀ x, 0 < 1 + f x) :
    EOn p k (1 + f)⁻¹ s 3 := by
  have h : QC p k 0 (fun _ : Unit => (0, (0 : ℝ))) (fun z => f z.1) s univ (1 / 4) :=
    ⟨by norm_num, sf.comp contDiff_fst, by
      rintro (_ | _) hl b hb
      · rw [List.length_nil, Nat.factorial_zero, Nat.cast_one, one_mul]
        exact hf.weaken ha
      · simp at hl⟩
  exact (h.invSmall (by norm_num) (fun z => hp z.1)).eOn (mem_univ 0)

end

/-! ## Near compatibility -/

variable {C : ℝ}

section Transfer

variable {ι : Type*} [Fintype ι] {g : ι → X × B}

/-- Table row with the generators outside the coordinate change in `l`,
and generators inside in `r`. -/
private def row (g : ι → X × B) (u : List ι → X × B → E) (b : B)
    (l r : List ι) : X → E :=
  slice (gdirs g l (u r)) b

private def Table (p : CostBounds) (k n : ℕ) (g : ι → X × B)
    (u : List ι → X × B → E) (b : B) (s : Set X) (C : ℝ) : Prop :=
  ∀ l r : List ι, (l ++ r).length ≤ n →
    EOn p k (row g u b l r) s ((l ++ r).length.factorial * C)

variable {u : List ι → X × B → E} {b : B}

/-- For absorption we may work on a finite subset, where this finite
table has some initial bound. No compactness hypotheses on the chart. -/
private theorem absorb_table (hu : ∀ r, ContDiff ℝ ∞ (u r)) (ha : 0 ≤ A)
    (h : ∀ t ⊆ s, ∀ C, 0 ≤ C → Table p k n g u b t C →
      Table p k n g u b t (A + C / 2)) :
    Table p k n g u b s (2 * A) := by
  suffices H : ∀ t ⊆ s, t.Finite → Table p k n g u b t (2 * A) from
    fun l r hl => holder_of_finite fun t ht ft => H t ht ft l r hl
  intro t ht ft
  have price : AbsorptionTest (Table p k n g u b t) :=
    .all fun _ => .all fun _ => .all fun _ => HolderJetOn.priceTest.scale (by positivity)
  refine price.absorb_half ?_ fun C hc => h t ht C ((by positivity : 0 ≤ 2 * A).trans hc.le)
  have L : {l : List ι | l.length ≤ n}.Finite := List.finite_length_le ..
  obtain ⟨D, _, hD⟩ := finite_fee (p := p) (L.prod L)
    (fun q => (q.1 ++ q.2).length) (fun q => exists_holder_finite
      (smooth_slice (smooth_gdirs g q.1 (hu q.2)) b) ft k (1 / 2) p.V⁻¹)
  refine ⟨D, fun l r hl => hD (l, r) ?_⟩
  simp at hl ⊢
  omega

open ContinuousLinearMap

omit [Fintype ι]

/-- One drift coefficient times one row's source term.
Besides the drift cost, lose only a factor `2(n+1)`:
start the rising-factorial rule at order `r.length` on the row side. -/
private theorem product_cell (tab : Table p k n g u b s C) (hc : 0 ≤ C)
    (hu : ∀ r, ContDiff ℝ ∞ (u r))
    (l r : List ι) (hl : (l ++ r).length ≤ n)
    {e : X × B → ℝ} {δ : ℝ} (he : QC p k l.length g e s {b} δ) :
    EOn p k (slice (gdirs g l (fun z => e z • u r z)) b) s
      ((l ++ r).length.factorial * (2 * (n + 1 : ℝ) * δ * C)) := by
  rw [List.length_append, add_comm l.length] at hl ⊢
  have hr : Raised p k l.length (r.length + 1) g (u r) s b (r.length.factorial * C) := by
    intro m hm
    rw [mul_left_comm, ← mul_assoc, ← Nat.cast_mul, Nat.factorial_mul_ascFactorial,
      add_comm r.length, ← List.length_append]
    exact tab m r (by rw [List.length_append]; omega)
  have hδ := he.nonneg
  apply (((he.raised (show b ∈ ({b} : Set B) from rfl)).bilin
    (lsmul ℝ ℝ) he.smooth (hu r) hr) l le_rfl).weaken
  calc
    _ ≤ ((r.length + 1 + 1).ascFactorial l.length : ℝ) *
        (2 * (1 * (δ * ((r.length + 1).factorial * C)))) := by
      rw [add_comm 1 (r.length + 1)]
      gcongr
      · exact opNorm_lsmul_le
      · exact Nat.le_succ _
    _ = (r.length + 1 + l.length).factorial * (2 * δ * C) := by
      rw [← Nat.factorial_mul_ascFactorial _ l.length, Nat.cast_mul]
      ring
    _ = (r.length + l.length).factorial *
        (2 * ((r.length + l.length : ℕ) + 1 : ℝ) * δ * C) := by
      rw [add_right_comm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by gcongr

/-- Moving a substring across the row boundary, one generator at a time.
This is purely a telescoping triangle inequality. -/
private theorem walk {φ : List ι → List ι → X → E} {fee : ℝ}
    (step : ∀ l i r, (l ++ i :: r).length ≤ n →
      EOn p k (φ (l ++ [i]) r - φ l (i :: r)) s ((l ++ i :: r).length.factorial * fee))
    (w r l : List ι) (hl : (l ++ (w ++ r)).length ≤ n) :
    EOn p k (φ (l ++ w) r - φ l (w ++ r)) s
      ((l ++ (w ++ r)).length.factorial * (w.length * fee)) := by
  induction w generalizing l with
  | nil =>
    simp only [List.append_nil, List.nil_append, sub_self, List.length_nil,
      Nat.cast_zero, zero_mul, mul_zero]
    exact HolderJetOn.zero
  | cons i w ih =>
    rw [List.cons_append] at hl
    have j := ih (l ++ [i]) (by rwa [List.append_assoc])
    rw [List.append_assoc, List.append_assoc] at j
    have h := j.add (step l i (w ++ r) hl)
    -- telescope
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_add]
    simp only [Pi.sub_apply, sub_add_sub_cancel] at h
    exact h

end Transfer

variable {ι : Type*} [Fintype ι] {g : ι → X × B} {b : B}

variable {Y D : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Near identity on the generators, with tiny QC error coefficients.
Require the pushforward identity globally, though QC bounds can
be regional. For `QC.compose`, also bound composition on the E norm;
for `QC.uncompose`, instead bound the reverse action on E. -/
structure NearPull (p : CostBounds) (k n : ℕ) (g : ι → X × B) (g' : ι → Y × D)
    (φ : X × B → Y × D) (s : Set X) (v : Set B)
    (e : ι → ι → X × B → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  push (i z) : gdir (g i) φ z = g' i + ∑ j, e i j z • g' j
  qc (i j) : QC p k (n - 1) g (e i j) s v δ
  nonneg : 0 ≤ δ
  small : n * (Fintype.card ι * (2 * (n + 1 : ℝ)) * δ) ≤ 1 / 2

variable {g' : ι → Y × D} {φ : X × B → Y × D} {e : ι → ι → X × B → ℝ}
variable {v : Set B} {δ P : ℝ} {f : Y × D → E} {s' : Set Y} {v' : Set D}

/-- Core absorption. The table has entries
```
  D_l [ (D'_r f) ∘ φ ] ,
```
where `D` and `D'` use `g` and `g'`, respectively; a row cost
always measures the slice at `b` (and divides by the factorial of
the total order). The boundary data can be either the entries
with no outer derivatives or the entries with no inner derivatives.

Work with a provisional table bound C (using finite sets).
Push one generator across: the discrepancy according to `push`
has row cost controlled using C again (`product_cell`). After
accumulating discrepancies, still at most `C/2` is spent.
So a boundary bound A propagates to `A + C/2` for the whole table. -/
private theorem fill (h : NearPull p k n g g' φ s v e δ)
    (hb : b ∈ v) (hf : ContDiff ℝ ∞ f) (ha : 0 ≤ A)
    (boundary :
      (∀ w : List ι, w.length ≤ n →
        EOn p k (slice (gdirs g' w f ∘ φ) b) s (w.length.factorial * A)) ∨
      QC p k n g (f ∘ φ) s v A) :
    Table p k n g (fun r => gdirs g' r f ∘ φ) b s (2 * A) := by
  let u r := gdirs g' r f ∘ φ
  have hu r : ContDiff ℝ ∞ (u r) := (smooth_gdirs g' r hf).comp h.smooth
  apply absorb_table hu ha
  intro t ht C hc tab
  let fee := Fintype.card ι * (2 * (n + 1 : ℝ)) * δ * C
  -- With provisional bound C on the mixed table, one swap has a
  -- small error, itself estimated using the mixed table.
  have step l i r (hl : (l ++ i :: r).length ≤ n) :
      EOn p k (row g u b (l ++ [i]) r - row g u b l (i :: r)) t
        ((l ++ i :: r).length.factorial * fee) := by
    have turn : gdir (g i) (u r) = fun z =>
        u (i :: r) z + ∑ j, e i j z • u (j :: r) z := by
      funext z
      have drift := h.push i z
      unfold gdir at drift
      unfold u gdir
      rw [fderiv_comp z ((smooth_gdirs g' r hf).differentiable (by simp) _)
        (h.smooth.differentiable (by simp) z),
        ContinuousLinearMap.comp_apply, drift, map_add, map_sum]
      simp_rw [map_smul]
      rfl
    have smooth j (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (fun z => e i j z • u (j :: r) z) :=
      (h.qc i j).smooth.smul (hu _)
    unfold row
    rw [gdirs_append, gdirs_cons, gdirs_nil, turn,
      gdirs_add _ _ (hu _) (ContDiff.sum smooth), gdirs_sum _ _ _ smooth]
    simp only [slice, Pi.sub_def, add_sub_cancel_left]
    apply (HolderJetOn.sum (s := Finset.univ) (fun j _ =>
      product_cell tab hc hu l (j :: r) (by simpa using hl)
        (((h.qc i j).subset ht (singleton_subset_iff.mpr hb)).depth
          (by simp only [List.length_append, List.length_cons] at hl; omega)))).weaken
    simp only [List.length_append, List.length_cons, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, fee]
    exact le_of_eq (by ring)
  have small (w : List ι) (hw : w.length ≤ n) : w.length * fee ≤ C / 2 := by
    have := h.nonneg
    rw [div_eq_inv_mul, ← one_div]
    unfold fee
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc
    refine le_trans ?_ h.small
    gcongr
  intro l r hl
  rcases boundary with base | base
  · -- Known row prices with all generators inside. Move l outside.
    have j : EOn p k (row g u b [] (l ++ r)) t ((l ++ r).length.factorial * A) :=
      (base _ hl).subset ht
    have h := j.add (walk step l r [] hl)
    simp only [List.nil_append, Pi.sub_apply, add_sub_cancel] at h
    apply h.weaken
    rw [← mul_add]
    gcongr
    exact small _ (by rw [List.length_append] at hl; omega)
  · -- Known row prices with all generators outside. Move r inside.
    have j : EOn p k (row g u b (l ++ r) []) t ((l ++ r).length.factorial * A) :=
      (base.bound _ hl b hb).subset ht
    have h := j.sub (walk step r [] l (by rwa [List.append_nil]))
    simp only [List.append_nil, Pi.sub_apply, sub_sub_cancel] at h
    apply h.weaken
    rw [← mul_add]
    gcongr
    exact small _ (by rw [List.length_append] at hl; omega)

/-- Composition, given control of the composition map for underlying
spatial Hölder estimates (`he`). -/
theorem QC.compose (h : NearPull p k n g g' φ s v e δ) (hp : 0 ≤ P)
    (he : ∀ (u : Y × D → E) (C : ℝ), ContDiff ℝ ∞ u → 0 ≤ C →
      (∀ d ∈ v', EOn p k (slice u d) s' C) →
      ∀ b ∈ v, EOn p k (slice (u ∘ φ) b) s (P * C))
    (hf : QC p k n g' f s' v' A) :
    QC p k n g (f ∘ φ) s v (2 * (P * A)) := by
  have := hf.nonneg
  refine ⟨by positivity, hf.smooth.comp h.smooth, fun l hl b hb => ?_⟩
  have tab := fill h hb hf.smooth (A := P * A) (by positivity)
  suffices (∀ w : List ι, w.length ≤ n →
      EOn p k (slice (gdirs g' w f ∘ φ) b) s (w.length.factorial * (P * A))) by
    simpa only [row, gdirs_nil, List.append_nil] using tab (.inl this) l [] (by simpa)
  intro m hm
  rw [mul_left_comm]
  exact he _ _ (smooth_gdirs g' m hf.smooth) (by positivity) (hf.bound m hm) b hb

/-- Reverse composition, given control on passing back to the
original coordinates for underlying spatial Hölder estimates (`he`). -/
theorem QC.uncompose (h : NearPull p k n g g' φ s v e δ) (hp : 0 ≤ P)
    (he : ∀ (u : Y × D → E) (C : ℝ), ContDiff ℝ ∞ u → 0 ≤ C →
      (∀ b ∈ v, EOn p k (slice (u ∘ φ) b) s C) →
      ∀ d ∈ v', EOn p k (slice u d) s' (P * C))
    (hf : ContDiff ℝ ∞ f) (hcomp : QC p k n g (f ∘ φ) s v A) :
    QC p k n g' f s' v' (P * (2 * A)) := by
  have := hcomp.nonneg
  refine ⟨by positivity, hf, fun l hl d hd => ?_⟩
  rw [mul_left_comm]
  exact he _ _ (smooth_gdirs g' l hf) (by positivity)
    (fun b hb => fill h hb hf hcomp.nonneg (.inr hcomp) [] l hl) d hd

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
