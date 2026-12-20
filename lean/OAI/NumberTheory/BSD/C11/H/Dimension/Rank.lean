module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Model
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

noncomputable section
set_option autoImplicit false
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C11
open Gram Multi
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a n : ℕ}

namespace Gram


@[expose] public section

variable {q : Gram ι} {y : ι → Multi n}

def Definite (q : Gram ι) : Prop :=
  ∃ k : ℕ, ∀ x : ι → ℝ, ‖x‖ ≤ k * Real.sqrt (q (fun i => x i))

theorem measurable_definite : MeasurableSet {q : Gram ι | q.Definite} := by
  simp only [Definite, Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun k => (isClosed_iInter fun x =>
    isClosed_le continuous_const (continuous_const.mul (Continuous.sqrt ?_))).measurableSet
  exact Continuous.quad_app (E := ι → ℍ) (F := ℝ) continuous_id continuous_const

theorem Model.real (h : q.Model y) (x : ι → ℝ) :
    q (fun i => x i) = ‖∑ i, x i • y i‖^2 := by
  rw [h]
  simp [mix_apply]

theorem Model.definite_iff (h : q.Model y) : q.Definite ↔ LinearIndependent ℝ y := by
  simp only [Definite, h.real, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · rintro ⟨k,hk⟩
    refine Fintype.linearIndependent_iff.mpr fun x hx => ?_
    have : x = 0 := by simpa [hx] using hk x
    simp [this]
  · intro hi
    have hinj : Function.Injective (Fintype.linearCombination ℝ y) := by
      intro x z e
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply] at e
      exact funext (Fintype.linearIndependent_iffₛ.mp hi x z e)
    obtain ⟨K,_,hK⟩ := LinearMap.exists_antilipschitzWith _
      (LinearMap.ker_eq_bot_of_injective hinj)

    obtain ⟨k,hk⟩ := exists_nat_gt (K:ℝ)
    refine ⟨k, fun x => le_trans ?_ (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))⟩
    simpa only [map_zero, dist_zero_right, Fintype.linearCombination_apply]
      using hK.le_mul_dist x 0

theorem Model.exists_definite_minor [DecidableEq ι] (h : q.Model y)
    (hκ : Fintype.card κ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y))) :
    ∃ e : κ ↪ ι, (q.minor e).Definite := by
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' ℝ y
  classical
  let : Fintype J := Fintype.ofInjective _ hf
  rw [← hs, finrank_span_eq_card hi] at hκ
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hκ
  exact ⟨g.trans ⟨f,hf⟩, (h.minor _).definite_iff.mpr (hi.comp g g.injective)⟩


theorem spans_of_list {f : κ → ι} (hc : Fintype.card κ = 4*n)
    (hi : LinearIndependent ℝ (y ∘ f)) : Function.Surjective (mix y) := by
  classical
  have hs : Submodule.span ℝ (Set.range (y ∘ f)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hi, hc, Multi.finrank])
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨Pi.single (f i) 1, (mix_single ..).trans (rsmul_one _)⟩

theorem spans_of_indep (hc : Fintype.card ι = 4*n)
    (hi : LinearIndependent ℝ y) : Function.Surjective (mix y) :=
  spans_of_list (f := id) hc hi

theorem rot_ext (hy : Function.Surjective (mix y)) {r s : Rot n}
    (h : ∀ i, r (y i) = s (y i)) : r = s := by
  apply Rot.ext
  rintro x
  obtain ⟨z,rfl⟩ := hy x
  have : r ∘ y = s ∘ y := funext h
  rw [← mix_rot, ← mix_rot, this]


theorem Model.compare {y' : ι → Multi n} (h : q.Model y) (h' : q.Model y')
    (hy : Function.Surjective (mix y)) :
    ∃ r : Rot n, ∀ i, r (y i) = y' i := by
  classical
  have norm (z) : ‖mix y' z‖ = ‖mix y z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((h' z).symm.trans (h z))
  obtain ⟨g,hg⟩ := (mix y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hy)
  have he (x) : mix y (g x) = x := DFunLike.congr_fun hg x
  let L : Multi n →ₗᵢ[ℝ] Multi n := ⟨mix y' ∘ₗ g, fun x => (norm _).trans (congrArg _ (he x))⟩
  let e := LinearIsometryEquiv.ofSurjective L
    (L.toLinearMap.surjective_of_injective L.injective)
  have eq (z) : e (mix y z) = mix y' z := by
    change mix y' (g (mix y z)) = _
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm, map_sub, he, sub_self, norm_zero]
  have comm (x p) : e (x ⬝ᵣ p) = e x ⬝ᵣ p := by
    obtain ⟨z,rfl⟩ := hy x
    rw [eq, ← mix_mul, eq, mix_mul]
  refine ⟨⟨e, comm⟩, fun i => ?_⟩
  change e (y i) = _
  simpa only [mix_single, rsmul_one] using eq (Pi.single i 1)

end
end Gram

namespace IsScore

variable {v : Score ι} {y : ι → Multi n}
variable (hv : IsScore v) (h : v.gram.Model y) (hr : v.BoundedRank a)
include hv h

public theorem score (z : ι → ℍ) (x : ι → ℝ) :
    v z (fun i => x i) = ‖∑ i, x i • (y i ⬝ᵣ z i)‖^2 := by
  rw [← hv.gram_apply, h, mix_apply]
  simp only [rsmul_smul]

include hr

private abbrev span (y : ι → Multi n) := Submodule.span ℝ (Set.range y)

private theorem rank (z : ι → ℍ) :
    Module.finrank ℝ (span (fun i => y i ⬝ᵣ z i)) ≤ 4*a := by
  let w i := y i ⬝ᵣ z i
  let b := stdOrthonormalBasis ℝ (span w)
  choose x hx using fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (b i).2
  refine hr z _ (fun i j => x i j) (fun i j => ?_)
  have hb : ⟪(b i).1,(b j).1⟫ = _ := b.inner_eq_ite i j
  rw [← hb, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have add : (fun k => (x i k : ℂ)) + (fun k => (x j k : ℂ)) =
      fun k => (((x i + x j) k : ℝ) : ℂ) := by funext k; simp
  rw [assoc_formula, add, hv.score h, hv.score h, hv.score h]
  simp only [← hx, Pi.add_apply, add_smul, Finset.sum_add_distrib, w, sq]


private theorem rotate_mem (hc : Fintype.card κ = 4*a)
    {f : κ → ι} (hf : LinearIndependent ℝ (y ∘ f))
    {i : ι} (hi : ∀ j, f j ≠ i) (p : ℍ) :
    y i ⬝ᵣ p ∈ span y := by
  classical
  let z : ι → ℍ := fun j => if j = i then p else 1
  let w j := y j ⬝ᵣ z j
  have hs : span (y ∘ f) = span w := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨f j, by simp [w,z,hi j]⟩
    · unfold span
      rw [finrank_span_eq_card hf, hc]
      exact hv.rank h hr z
  have hu : span (y ∘ f) ≤ span y := Submodule.span_mono (Set.range_comp_subset_range ..)
  apply hu
  rw [hs]
  exact Submodule.subset_span ⟨i, by simp [w,z]⟩


private theorem dimension (hy : Function.Surjective (mix y))
    (hc : Fintype.card κ = 4*a) {f g : κ → ι} (hd : ∀ i j, f i ≠ g j)
    (hf : LinearIndependent ℝ (y ∘ f)) (hg : LinearIndependent ℝ (y ∘ g)) : n = a := by
  have hs : span y = ⊤ := by
    apply top_unique
    rintro x -
    obtain ⟨z,rfl⟩ := hy x
    rw [mix_apply]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hi
      exact hv.rotate_mem h hr hc hg (fun k => Ne.symm (hd j k)) _
    · exact hv.rotate_mem h hr hc hf (not_exists.mp hi) _
  have hu := hv.rank h hr (fun _ => 1)
  change Module.finrank ℝ (span (fun i => y i ⬝ᵣ 1)) ≤ _ at hu
  rw [show (fun i => y i ⬝ᵣ 1) = y from funext fun _ => rsmul_one _, hs, finrank_top,
    Multi.finrank] at hu
  have hl := hf.fintype_card_le_finrank
  rw [hc, Multi.finrank] at hl
  omega

omit h in
/-- The two-block basis argument. -/
public theorem realize [DecidableEq ι] (hc : Fintype.card κ = 4*a)
    {f g : κ → ι} (hd : ∀ i j, f i ≠ g j)
    (hf : (v.gram.minor f).Definite) (hg : (v.gram.minor g).Definite) :
    ∃ y' : ι → Multi a, v.gram.Model y' := by
  obtain ⟨m,w,k,hw⟩ := hv.model
  have e := hv.dimension k hr hw hc hd
    ((k.minor f).definite_iff.mp hf) ((k.minor g).definite_iff.mp hg)
  subst m
  exact ⟨w,k⟩

end IsScore

namespace Gram

section CompactSelection

variable {X Y : Type*}

private theorem closed_exists [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hr : IsClosed {p : X × Y | R p.1 p.2}) :
    IsClosed {x | ∃ y, R x y} := by
  simpa [Set.image] using isClosedMap_fst_of_compactSpace _ hr

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Y] [Nonempty Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem select_total {R : X → Y → Prop} (hr : IsClosed {p : X × Y | R p.1 p.2})
    (he : ∀ x, ∃ y, R x y) : ∃ f, Measurable f ∧ ∀ x, R x (f x) := by
  -- Pull back to the Cantor set and choose the leftmost witness.
  obtain ⟨u,hu,hs⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let e := cantorSetHomeomorphNatToBool
  have : CompactSpace cantorSet := e.symm.compactSpace
  let v := u ∘ e
  have hv : Continuous v := hu.comp e.continuous
  have surj : Function.Surjective v := hs.comp e.surjective
  have hc (x) : IsClosed {t | R x (v t)} := hr.preimage (continuous_const.prodMk hv)
  have hn (x) : {t | R x (v t)}.Nonempty := by
    obtain ⟨y,hy⟩ := he x
    obtain ⟨t,rfl⟩ := surj y
    exact ⟨t,hy⟩
  choose w hw hm using fun x =>
    (hc x).isCompact.exists_isMinOn (hn x) continuous_subtype_val.continuousOn
  have mw : Measurable (fun x => (w x : ℝ)) := by
    refine measurable_of_Iic (fun a => ?_)
    have : (fun x => (w x : ℝ)) ⁻¹' Set.Iic a = {x | ∃ t, R x (v t) ∧ (t:ℝ) ≤ a} := by
      ext x
      exact ⟨fun h => ⟨w x,hw x,h⟩, fun ⟨_, ht, h⟩ => (hm x ht).trans h⟩
    rw [this]
    apply IsClosed.measurableSet
    apply closed_exists
    exact (hr.preimage (continuous_fst.prodMk (hv.comp continuous_snd))).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  exact ⟨v ∘ w, hv.measurable.comp mw.subtype_mk, hw⟩

public theorem select {R : X → Y → Prop} (hr : IsClosed {p : X × Y | R p.1 p.2}) :
    ∃ f, Measurable f ∧ ∀ x, (∃ y, R x y) → R x (f x) := by
  classical
  let A := {x | ∃ y, R x y}
  have h : IsClosed {p : A × Y | R p.1 p.2} :=
    hr.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨f,mf,hf⟩ := select_total (R := fun x : A => R x.1) h (fun x => x.2)
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨fun x => if h : x ∈ A then f ⟨x,h⟩ else y,
    mf.dite measurable_const (closed_exists hr).measurableSet, fun x hx => ?_⟩
  simp only [dite_eq_left (show x ∈ A from hx)]
  exact hf ⟨x,hx⟩

end CompactSelection

/-- A unary basis event with selected coordinates. On pairs select relative
rotation whenever a rotation makes these coordinates realize the pair. -/
public structure Chart (ι : Type*) [Fintype ι] (a : ℕ) where
  card : Fintype.card ι = 4*a
  K : Set (ι → Multi a)
  compact : IsCompact K
  indep {y} : y ∈ K → LinearIndependent ℝ y
  U : Set (Gram ι)
  Y : Gram ι → (ι → Multi a)
  R : Gram (ι ⊕ ι) → Rot a
  mU : MeasurableSet U
  mY : Measurable Y
  mR : Measurable R
  mem {q} : q ∈ U → Y q ∈ K
  unary {q} : q ∈ U → q.Model (Y q)
  selected (q : Gram (ι ⊕ ι)) :
    (∃ r : Rot a, q.Model (Sum.elim (Y q.left) (r ∘ Y q.right))) →
    q.Model (Sum.elim (Y q.left) (R q ∘ Y q.right))

private theorem select_Y (K : Set (ι → Multi a)) (hc : IsCompact K) :
    ∃ Y : Gram ι → (ι → Multi a), Measurable Y ∧
      ∀ q, (∃ y ∈ K, q.Model y) → Y q ∈ K ∧ q.Model (Y q) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  rcases isEmpty_or_nonempty K with he | he
  · exact ⟨fun _ => 0, measurable_const, fun _ ⟨y,hy,_⟩ => isEmptyElim (⟨y,hy⟩ : K)⟩
  obtain ⟨w,mw,hw⟩ := select (R := fun q (y : K) => Model q y.1)
    (closed_model.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  exact ⟨fun q => (w q).1, measurable_subtype_coe.comp mw,
    fun q ⟨y,hy,g⟩ => ⟨(w q).2,hw q ⟨⟨y,hy⟩,g⟩⟩⟩

private theorem chart_K (card : Fintype.card ι = 4*a)
    (K : Set (ι → Multi a)) (hc : IsCompact K)
    (hi : ∀ y ∈ K, LinearIndependent ℝ y) :
    ∃ C : Chart ι a, ∀ q, (∃ y ∈ K, Model q y) → q ∈ C.U := by
  obtain ⟨Y,mY,hY⟩ := select_Y K hc
  let A := ι → Multi a
  let X := Gram (ι ⊕ ι) × A × A
  let P (p : X) (r : Rot a) := p.1.Model (Sum.elim p.2.1 (r ∘ p.2.2))
  have hP : IsClosed {z : X × Rot a | P z.1 z.2} := by
    apply closed_model.preimage
      (f := fun z : X × Rot a => (z.1.1,Sum.elim z.1.2.1 (z.2 ∘ z.1.2.2)))
    refine continuous_fst.fst.prodMk (continuous_pi ?_)
    rintro (i|i)
    · exact (continuous_apply i).comp continuous_fst.snd.fst
    · exact continuous_snd.eval ((continuous_apply i).comp continuous_fst.snd.snd)
  obtain ⟨r,mr,hr⟩ := select hP
  let j (q : Gram (ι ⊕ ι)) : X := (q, Y q.left, Y q.right)
  have mj : Measurable j := measurable_id.prodMk ((mY.comp continuous_left.measurable).prodMk
    (mY.comp continuous_right.measurable))
  exact ⟨{
    card := card
    K := K
    compact := hc
    indep := hi _
    U := {q | Y q ∈ K ∧ q.Model (Y q)}
    Y := Y
    R := r ∘ j
    mU := (mY hc.measurableSet).inter
      ((measurable_id.prodMk mY) closed_model.measurableSet)
    mY := mY
    mR := mr.comp mj
    mem := fun h => h.1
    unary := fun h => h.2
    selected := fun q => hr (j q)
  }, hY⟩

public theorem cover (card : Fintype.card ι = 4*a) :
    ∃ C : ℕ → Chart ι a, ∀ (q : Gram ι) (y : ι → Multi a),
      q.Model y → q.Definite → ∃ n, q ∈ (C n).U := by
  let S := {y : ι → Multi a | LinearIndependent ℝ y}
  have : LocallyCompactSpace S := isOpen_setOfPred_linearIndependent.locallyCompactSpace
  let K n := Subtype.val '' compactCovering S n
  choose C hC using fun n => chart_K card (K n)
    ((isCompact_compactCovering S n).image continuous_subtype_val)
    (by rintro _ ⟨z,_,rfl⟩; exact z.2)
  refine ⟨C, fun q y h hd => ?_⟩
  let z : S := ⟨y,h.definite_iff.mp hd⟩
  have : z ∈ ⋃ n, compactCovering S n := by rw [iUnion_compactCovering]; trivial
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp this
  exact ⟨n,hC n q ⟨y,⟨z,hn,rfl⟩,h⟩⟩

namespace Chart

variable (C : Chart ι a)

public theorem definite {q} (h : q ∈ C.U) : q.Definite :=
  (C.unary h).definite_iff.mpr (C.indep (C.mem h))

private theorem spans {q} (h : q ∈ C.U) : Function.Surjective (mix (C.Y q)) :=
  spans_of_indep C.card (C.indep (C.mem h))

private theorem pick {q y} (h : q ∈ C.U) (hy : Model q y) :
    ∃ r : Rot a, ∀ i, r (C.Y q i) = y i :=
  (C.unary h).compare hy (C.spans h)


variable {q : Gram (ι ⊕ ι)} {y : ι ⊕ ι → Multi a}

private theorem binary (hl : q.left ∈ C.U) (hr : q.right ∈ C.U) (hy : q.Model y) :
    q.Model (Sum.elim (C.Y q.left) (C.R q ∘ C.Y q.right)) := by
  classical
  have h1 := hy.minor Sum.inl
  have h2 := hy.minor Sum.inr
  rw [minor_inl] at h1
  rw [minor_inr] at h2
  obtain ⟨r,er⟩ := C.pick hl h1
  obtain ⟨s,es⟩ := C.pick hr h2
  apply C.selected
  refine ⟨r⁻¹*s, ?_⟩
  have : (r⁻¹ : Rot a) ∘ y = Sum.elim (C.Y q.left) ((r⁻¹*s : Rot a) ∘ C.Y q.right) := by
    funext i
    cases i with
    | inl i => exact (congrArg (r⁻¹ : Rot a) (er i).symm).trans (r.inv_apply_apply _)
    | inr i => exact congrArg (r⁻¹ : Rot a) (es i).symm
  rw [← this]
  exact hy.rot _

private theorem rel (hl : q.left ∈ C.U) (hr : q.right ∈ C.U) (hy : q.Model y)
    {r s : Rot a} (er : ∀ i, r (C.Y q.left i) = y (.inl i))
    (es : ∀ i, s (C.Y q.right i) = y (.inr i)) : C.R q = r⁻¹*s := by
  obtain ⟨t,et⟩ := (C.binary hl hr hy).compare hy
    (spans_of_list (f := Sum.inl) C.card (C.indep (C.mem hl)))
  have : t = r := rot_ext (C.spans hl) (fun i => (et (.inl i)).trans (er i).symm)
  subst t
  have : r * C.R q = s := rot_ext (C.spans hr) (fun i => (et (.inr i)).trans (es i).symm)
  rw [← this, inv_mul_cancel_left]

public theorem binary_of_score {v : Score (ι ⊕ ι)} (hv : IsScore v) (hr : v.BoundedRank a)
    (h1 : v.gram.left ∈ C.U) (h2 : v.gram.right ∈ C.U) :
    v.gram.Model (Sum.elim (C.Y v.gram.left) (C.R v.gram ∘ C.Y v.gram.right)) := by
  classical
  obtain ⟨y,hy⟩ := hv.realize hr C.card (f := Sum.inl) (g := Sum.inr)
    (by simp) (by rw [minor_inl]; exact C.definite h1) (by rw [minor_inr]; exact C.definite h2)
  exact C.binary h1 h2 hy

variable [DecidableEq κ]

private theorem edge {p : Gram κ} {w : κ → Multi a} (hw : p.Model w)
    {f g : ι → κ} (hf : p.minor f ∈ C.U) (hg : p.minor g ∈ C.U)
    {r s : Rot a}
    (er : ∀ i, r (C.Y (p.minor f) i) = w (f i))
    (es : ∀ i, s (C.Y (p.minor g) i) = w (g i)) :
    C.R (p.minor (Sum.elim f g)) = r⁻¹*s := by
  classical
  have hl : (p.minor (Sum.elim f g)).left = p.minor f := by
    rw [← minor_inl, minor_minor]; rfl
  have hr : (p.minor (Sum.elim f g)).right = p.minor g := by
    rw [← minor_inr, minor_minor]; rfl
  refine C.rel (by rwa [hl]) (by rwa [hr]) (hw.minor _) ?_ ?_
  · rw [hl]; exact er
  · rw [hr]; exact es


public theorem triangle {v : Score κ} (hv : IsScore v) (hr : v.BoundedRank a)
    {f g l : ι → κ} (hd : ∀ i j, f i ≠ g j)
    (hf : v.gram.minor f ∈ C.U) (hg : v.gram.minor g ∈ C.U) (hl : v.gram.minor l ∈ C.U) :
    C.R (v.gram.minor (Sum.elim f g)) * C.R (v.gram.minor (Sum.elim g l)) =
      C.R (v.gram.minor (Sum.elim f l)) := by
  obtain ⟨w,hw⟩ := hv.realize hr C.card hd (C.definite hf) (C.definite hg)
  obtain ⟨r,er⟩ := C.pick hf (hw.minor f)
  obtain ⟨s,es⟩ := C.pick hg (hw.minor g)
  obtain ⟨t,et⟩ := C.pick hl (hw.minor l)
  rw [C.edge hw hf hg er es, C.edge hw hg hl es et, C.edge hw hf hl er et,
    mul_assoc, mul_inv_cancel_left]

end Chart
end Gram
end OAI.NumberTheory.BSD.C11
