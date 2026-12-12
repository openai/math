import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
A homotopy pushes a collared manifold into its interior by changing the collar height and fixing
points away from the boundary.
-/

/-! ## Reparametrizing strips -/

namespace OAI.Geometry.Manifold.Gluing

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section

-- Simple affine changes (used in marking flat torus coords too).
def affine (a b : ℝ) (h : a ≠ 0) : realLine.Diffeo realLine where
  toFun x := a*x+b
  invFun y := (y-b)/a
  left_inv x := by dsimp; field_simp; ring
  right_inv x := by dsimp; field_simp; ring
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x : ℝ => a*x+b) from by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun x : ℝ => (x-b)/a) from by fun_prop).contMDiff

lemma localDiffeo_affine (a b : ℝ) (h : a ≠ 0) :
    realLine.LocalDiffeo realLine (fun x : ℝ => a*x+b) :=
  (affine a b h).isLocalDiffeomorph

lemma localDiffeo_interval {W : Type} [TopologicalSpace W] {n : ℕ} (K : SmoothStructure W n)
    {a b : ℝ}
    (f : W → Ioo a b) (h : K.LocalDiffeo realLine (fun x => (f x).1)) : K.LocalDiffeo
      (intervalAtlas a b) f :=
  fun x => SmoothStructure.cancel_left (localDiffeo_val a b (f x)) Subtype.val_injective (h x)

namespace CollarShift

abbrev width : ℝ := 1/8

lemma width_pos : 0 < width := by unfold width; norm_num

lemma width_lt_one : width < 1 := by unfold width; norm_num

def minHeight : Half := ⟨width, width_pos.le, width_lt_one⟩

def cutoff (t : ℝ) := Real.smoothTransition (4*t-2)

def η (t : ℝ) := cutoff t * t + (1-cutoff t)*(width*t+width)

lemma eta_affine {t : ℝ} (h : t ≤ 1/2) : η t = width*t+width := by
  simp only [η, cutoff, Real.smoothTransition.zero_of_nonpos (show 4*t-2 ≤ 0 by linarith), zero_mul,
      zero_add, sub_zero, one_mul]

lemma eta_eq_self {t : ℝ} (h : 3/4 ≤ t) : η t = t := by
  simp only [η, cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*t-2 by linarith), one_mul,
      sub_self, zero_mul, add_zero]

@[simp] lemma eta_one : η 1 = 1 := eta_eq_self (by norm_num)

@[simp] lemma eta_neg : η (-1) = 0 := by rw [eta_affine (by norm_num)]; ring

@[simp] lemma eta_zero : η 0 = width := by rw [eta_affine (by norm_num)]; ring

@[fun_prop] private lemma cutoff_smooth : ContDiff ℝ ∞ cutoff := Real.smoothTransition.contDiff.comp
  (show ContDiff ℝ ∞ (fun t : ℝ => 4*t-2) from by fun_prop)

@[fun_prop] theorem smooth : ContDiff ℝ ∞ η := by unfold η; fun_prop

private lemma cutoff_mono : Monotone cutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

lemma deriv_pos (x : ℝ) : 0 < deriv η x := by
  by_cases h : x < 1/2
  · rw [show deriv η x = deriv (fun x : ℝ => width*x+width) x from EventuallyEq.deriv_eq
        (show η =ᶠ[𝓝 x] _ from
      (eventually_lt_nhds h).mono fun y hy => eta_affine hy.le), show deriv (fun x : ℝ => width*x+width) x = width by simp]; exact width_pos
  have L := (cutoff_smooth.differentiable (by norm_num) x).hasDerivAt
  let k := deriv cutoff x * (x - (width*x+width)) + cutoff x + (1-cutoff x)*width
  have H : HasDerivAt η k x := by
    convert! ((L.mul <| hasDerivAt_id x).add (((hasDerivAt_const x (1:ℝ)).sub L).mul
      (((hasDerivAt_id x).const_mul width).add_const width))) using 1
    dsimp [k]; ring
  rw [H.deriv]
  have μ : 0 ≤ cutoff x := Real.smoothTransition.nonneg _
  have uu : cutoff x ≤ 1 := Real.smoothTransition.le_one _
  have A : 0 ≤ deriv cutoff x * (x - (width*x+width)) := mul_nonneg cutoff_mono.deriv_nonneg (by dsimp [width]; linarith)
  dsimp [k]; dsimp only [width] at *; linarith

lemma strictMono : StrictMono η := strictMono_of_deriv_pos deriv_pos

lemma surjective : Surjective η := by
  apply smooth.continuous.surjective
  · exact tendsto_id.congr' ((eventually_ge_atTop (3/4 : ℝ)).mono fun x hx => (eta_eq_self hx).symm)
  exact (tendsto_atBot_add_const_right atBot width (tendsto_id.const_mul_atBot width_pos)).congr'
    ((eventually_le_atBot (1/2 : ℝ)).mono fun x hx => (eta_affine hx).symm)

def orderIso : ℝ ≃o ℝ := strictMono.orderIsoOfSurjective _ surjective

lemma eta_local : realLine.LocalDiffeo realLine η := by
  let e := orderIso.toHomeomorph
  let E : realLine.Diffeo realLine := {
    toEquiv := e
    contMDiff_toFun := smooth.contMDiff
    contMDiff_invFun := (Homeomorph.contDiff_symm_deriv e (fun x => (deriv_pos x).ne')
      (fun x => (smooth.differentiable (by norm_num) x).hasDerivAt) smooth).contMDiff }
  exact E.isLocalDiffeomorph

lemma eta_mem (x : Band) : η x.1 ∈ OpenUnit := by
  simpa only [Set.mem_Ioo, eta_neg, eta_one] using And.intro (strictMono x.2.1) (strictMono x.2.2)

def shift (x : Half) : Half := toHalf (⟨η x.1, eta_mem (Band.pos x)⟩)

@[simp] lemma shift_zero : shift 0 = minHeight := Subtype.ext eta_zero

lemma shift_bound (x : Half) : minHeight ≤ shift x := by
  rw [← shift_zero]; exact strictMono.monotone x.2.1

lemma shift_strict : StrictMono shift := fun _ _ h => strictMono h

lemma mem_range_shift (x : Half) (h : minHeight ≤ x) : x ∈ range shift := by
  obtain ⟨z, H⟩ := surjective x
  have Q : 0 ≤ z := strictMono.le_iff_le.1 (by rw [eta_zero, H]; exact h)
  have K : z < 1 := strictMono.lt_iff_lt.1 (by rw [eta_one, H]; exact x.2.2)
  exact ⟨⟨z, Q, K⟩, Subtype.ext H⟩

def threshold : Half := ⟨3/4, by norm_num, by norm_num⟩

lemma shift_eq_self (x : Half) (h : threshold ≤ x) : shift x = x := Subtype.ext (eta_eq_self h)

def toPositive (x : Band) : OpenUnit := ⟨η x.1, eta_mem x⟩

def rightShift (x : Band) : Band := posBand (toPositive x)

lemma toPositive_local : bandAtlas.LocalDiffeo unitIntervalAtlas toPositive :=
  localDiffeo_interval bandAtlas toPositive (SmoothStructure.LocalDiffeo.comp
      (localDiffeo_val (-1) 1) eta_local)

lemma rightShift_local : bandAtlas.LocalDiffeo bandAtlas rightShift :=
  SmoothStructure.LocalDiffeo.comp toPositive_local localDiffeo_posBand

lemma shift_ne_zero (x : Half) : shift x ≠ 0 := toHalf_ne_zero (toPositive (Band.pos x))

end CollarShift
end

end OAI.Geometry.Manifold.Gluing

/-! Mapping layer∪bars decomposition to actual smooth Z. No statement beyond scalar. -/

namespace OAI.Geometry.Manifold.Gluing.QuarterCollar

open Set Function Real _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section

def startHeight := (1/32 : ℝ)

def cutoff (x : ℝ) := Real.smoothTransition (32*x-1)

def affine (x : ℝ) := x/8+1/8

def compress (x : ℝ) := cutoff x * QuarterCollar.affine x + (1-cutoff x)*x

lemma start {x : ℝ} (h : x ≤ 1/32) : compress x = x := by
  rw [compress, cutoff, Real.smoothTransition.zero_of_nonpos (show 32*x-1 ≤ 0 by linarith)]
  simp

lemma stop {x : ℝ} (h : 1/16 ≤ x) : compress x = QuarterCollar.affine x := by
  rw [compress, cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 32*x-1 by linarith)]
  simp

lemma smooth : ContDiff ℝ ∞ compress := by
  have a : ContDiff ℝ ∞ cutoff :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 32*x-1) from by fun_prop)
  unfold compress QuarterCollar.affine; fun_prop

lemma deriv_pos (x : ℝ) : 0 < deriv compress x := by
  by_cases h : 1/16 < x
  · rw [EventuallyEq.deriv_eq (f := QuarterCollar.affine) (f₁ := compress)
        ((eventually_gt_nhds h).mono fun y hy => stop hy.le)]
    have k : HasDerivAt QuarterCollar.affine (1/8) x :=
      ((hasDerivAt_id' x).div_const 8).add_const (1/8 : ℝ)
    rw [k.deriv]; norm_num
  have a := Real.smoothTransition.nonneg (32*x-1)
  have b := Real.smoothTransition.le_one (32*x-1)
  change 0 ≤ cutoff x at a
  change cutoff x ≤ 1 at b
  let τ := deriv cutoff x
  have tnon : 0 ≤ τ :=
    (show Monotone cutoff from fun x y h => Real.smoothTransition.monotone
        (by linarith)).deriv_nonneg
  let f :=
    (((show ContDiff ℝ ∞ cutoff from Real.smoothTransition.contDiff.comp
            (show ContDiff ℝ ∞ (fun x : ℝ => 32*x-1) from by fun_prop)).differentiable
          (by norm_num)) x).hasDerivAt
  have H : HasDerivAt QuarterCollar.affine (1/8) x :=
    ((hasDerivAt_id' x).div_const 8).add_const (1/8 : ℝ)
  have J := (f.mul H).add (((hasDerivAt_const x (1 : ℝ)).sub f).mul (hasDerivAt_id x))
  unfold compress; change 0 < deriv (cutoff * QuarterCollar.affine + ((fun x => (1 : ℝ)) - cutoff) * id) x
  rw [J.deriv]; have hin : x ≤ 1/16 := le_of_not_gt h
  dsimp [QuarterCollar.affine]; dsimp only [τ] at tnon
  nlinarith only [tnon, a, b, mul_nonneg tnon (show 0 ≤ x/8+1/8-x by linarith)]

lemma mono : StrictMono compress := strictMono_of_deriv_pos deriv_pos

lemma surj : Surjective compress := by
 apply smooth.continuous.surjective
 · have e : Tendsto QuarterCollar.affine atTop atTop :=
     (tendsto_atTop_add_const_right _ _ (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id))
   exact e.congr' ((eventually_ge_atTop (1/16 : ℝ)).mono fun x hx => (stop hx).symm)
 exact tendsto_id.congr' ((eventually_le_atBot (1/32 : ℝ)).mono fun x hx => (start hx).symm)

def orderIso := mono.orderIsoOfSurjective compress surj

def diffeo : realLine.Diffeo realLine where
 toEquiv := orderIso.toHomeomorph
 contMDiff_toFun := smooth.contMDiff
 contMDiff_invFun := (Homeomorph.contDiff_symm_deriv orderIso.toHomeomorph (fun x => (deriv_pos x).ne') (fun x => (smooth.differentiable (by norm_num) x).hasDerivAt) smooth).contMDiff

lemma localDiffeo : realLine.LocalDiffeo realLine compress := diffeo.isLocalDiffeomorph

@[simp] lemma compress_zero : compress 0 = 0 := start (by norm_num)

@[simp] lemma compress_one : compress 1 = 1/4 := by
  rw [stop (by norm_num), QuarterCollar.affine]; ring

def quarter := (⟨1/4, by norm_num, by norm_num⟩ : OpenUnit)

def rescale (x : Half) : Half :=
  ⟨compress x.1, compress_zero ▸ (mono.monotone x.prop.1),
      lt_trans ((compress_one ▸ mono x.prop.2) : compress x.1 < 1/4) (by norm_num)⟩

lemma strictMono_rescale : StrictMono rescale := fun _x _y k => mono k

lemma range_rescale : range rescale = Iio (toHalf quarter) := by
 ext x; constructor
 · rintro ⟨y, rfl⟩; exact show (rescale y).1 < 1/4 from (compress_one ▸ mono y.prop.2)
 intro h; obtain ⟨y, a⟩ := surj (x : ℝ); exact ⟨⟨y, mono.le_iff_le.mp (by rw [a, compress_zero]; exact x.prop.1), mono.lt_iff_lt.mp (by rw [a, compress_one]; exact h)⟩, Subtype.ext a⟩

lemma isOpenEmbedding_rescale : IsOpenEmbedding rescale := by
 let φ : Half→Iio (toHalf quarter) :=
   fun x => ⟨rescale x, (range_rescale ▸ mem_range_self x : rescale x ∈ Iio (toHalf quarter))⟩
 have μο : StrictMono φ := fun x y h => strictMono_rescale h
 refine IsOpenEmbedding.comp isOpen_Iio.isOpenEmbedding_subtypeVal (f := φ) ?_
 have e : Surjective φ := by rintro ⟨x,h⟩; obtain ⟨x,rfl⟩ := (range_rescale.symm ▸ h : x ∈ range rescale); exact ⟨x,rfl⟩
 exact (μο.orderIsoOfSurjective φ e).toHomeomorph.isOpenEmbedding

end

end OAI.Geometry.Manifold.Gluing.QuarterCollar

/-! ## The slot cylinder -/

namespace OAI.Geometry.Manifold.Gluing

open Set _root_.Topology TopologicalSpace _root_.Manifold Function
open scoped ContDiff
noncomputable section
open Sum (inl inr)

abbrev ClosedBand := Icc (-1 : ℝ) 1

namespace ClosedBand

def left (x : Half) : ClosedBand :=
  ⟨x.1 - 1, by have := x.2.1; linarith, by have := x.2.2; linarith⟩

def neg : (ClosedBand : Type) ≃ₜ ClosedBand where
  toFun x := ⟨-x.1, neg_le_neg x.2.2, by linarith only [x.2.1]⟩
  invFun x := ⟨-x.1, neg_le_neg x.2.2, by linarith only [x.2.1]⟩
  left_inv x := Subtype.ext (neg_neg _)
  right_inv x := Subtype.ext (neg_neg _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def right (x : Half) : ClosedBand := neg (left x)

lemma right_apply (x : Half) : (right x).1 = 1-x.1 := by change -(_-_) = _; ring

@[simp] lemma left_val : (left 0).1 = -1 := zero_sub _

@[simp] lemma right_val : (right 0).1 = 1 := (right_apply 0).trans (sub_zero _)

private theorem range_left : range left = Subtype.val ⁻¹' Iio (0 : ℝ) := by
  ext x; change (∃ u, left u = x) ↔ x.1 < 0; constructor
  · rintro ⟨v, rfl⟩; exact sub_neg.mpr v.2.2
  intro H
  exact ⟨⟨x.1+1, by have := x.2.1; linarith, by linarith⟩, Subtype.ext (add_sub_cancel_right ..)⟩

lemma isOpenEmbedding_left : IsOpenEmbedding left := by
  refine ⟨IsEmbedding.of_comp_iff (show IsEmbedding (Subtype.val : ClosedBand →
          ℝ) from IsEmbedding.subtypeVal) |>.1 ?_, ?_⟩
  · have h := (affine 1 (-1) one_ne_zero).toHomeomorph.isEmbedding.comp
      (show IsEmbedding (Subtype.val : Half → ℝ) from IsEmbedding.subtypeVal)
    have A :
        ((affine 1 (-1) one_ne_zero).toHomeomorph) ∘ (Subtype.val : Half → ℝ) = Subtype.val ∘
          left :=
      funext fun x => (show _ * x.1 + _ = x.1-1 from by ring)
    rw [A] at h; exact h
  · rw [range_left]; exact isOpen_Iio.preimage continuous_subtype_val

lemma isOpenEmbedding_right : IsOpenEmbedding right := neg.isOpenEmbedding.comp isOpenEmbedding_left

lemma sep (x y) : left x ≠ right y := by
  intro h; have p : x.val - 1 = 1-y.val := (congrArg Subtype.val h).trans (right_apply y)
  have A := x.2.2; have B := y.2.2; linarith

def into (x : Band) : ClosedBand := ⟨x.1, x.2.1.le, x.2.2.le⟩

lemma isOpenEmbedding_into : IsOpenEmbedding into := by
  change IsOpenEmbedding (inclusion (show Band ⊆ ClosedBand from Ioo_subset_Icc_self))
  exact .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)

lemma mem_range_into (x : ClosedBand) : x ∈ range into ↔ x ≠ left 0 ∧ x ≠ right 0 := by
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨fun h => s.2.1.ne' ((congrArg Subtype.val h).trans left_val), fun h => s.2.2.ne ((congrArg Subtype.val h).trans right_val)⟩
  rintro ⟨h, k⟩
  exact ⟨⟨x.1, lt_of_le_of_ne x.2.1 (fun e => h (Subtype.ext (e.symm.trans left_val.symm))),
      lt_of_le_of_ne x.2.2 (fun e => k (Subtype.ext (e.trans right_val.symm)))⟩, rfl⟩

def innerLeft (x : OpenUnit) : Band :=
  ⟨x.1 - 1, by have := x.2.1; linarith, by have := x.2.2; linarith⟩

def innerRight (x : OpenUnit) := Band.reflect (innerLeft x)

lemma innerLeft_local : unitIntervalAtlas.LocalDiffeo bandAtlas innerLeft := by
  apply localDiffeo_interval unitIntervalAtlas
  rw [show (fun x : OpenUnit => (innerLeft x).1) = (fun x : ℝ => 1*x+(-1)) ∘
      Subtype.val from funext fun x => (show x.1-1 = 1*x.1+(-1) from by ring)]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val 0 1) (localDiffeo_affine _ _ one_ne_zero)

lemma innerRight_local : unitIntervalAtlas.LocalDiffeo bandAtlas innerRight :=
  SmoothStructure.LocalDiffeo.comp innerLeft_local reflection.isLocalDiffeomorph

end ClosedBand

namespace Cylinder
variable {n : ℕ} (T : OpenManifold n)

abbrev Space (T : OpenManifold n) := T.X × ClosedBand

abbrev boundary (T : OpenManifold n) := T.sum T

abbrev lower : T.X × Half → Space T := Prod.map id ClosedBand.left

abbrev upper : T.X × Half → Space T := Prod.map id ClosedBand.right

def collarMap : (T.X ⊕ T.X) × Half → Space T :=
  Sum.elim (lower T) (upper T) ∘ Homeomorph.sumProdDistrib

lemma isOpenEmbedding_collarMap : IsOpenEmbedding (collarMap T) := by
  refine (Topology.IsOpenEmbedding.sumElim (f := lower T) (g := upper T)
      (IsOpenEmbedding.id.prodMap ClosedBand.isOpenEmbedding_left)
    (IsOpenEmbedding.id.prodMap ClosedBand.isOpenEmbedding_right) ?_).comp Homeomorph.sumProdDistrib.isOpenEmbedding
  rintro (x|x) (y|y) k
  exact congrArg inl ((IsOpenEmbedding.id.prodMap ClosedBand.isOpenEmbedding_left).injective k)
  exact (ClosedBand.sep _ _ (congrArg Prod.snd k)).elim; exact (ClosedBand.sep _ _ (congrArg Prod.snd k.symm)).elim
  exact congrArg inr ((IsOpenEmbedding.id.prodMap ClosedBand.isOpenEmbedding_right).injective k)

def collar : Collar (boundary T).X (Space T) where
  map := collarMap T
  emb := isOpenEmbedding_collarMap T
  closed := by
    let l (x : T.X) := (x, ClosedBand.left 0)
    let r (x : T.X) := (x, ClosedBand.right 0)
    have k (u : ClosedBand) : range (fun x : T.X => (x, u)) = univ ×ˢ {u} := by
      ext ⟨x, t⟩; constructor; rintro ⟨x, e⟩; exact ⟨mem_univ _, (congrArg Prod.snd e).symm⟩; intro h; exact ⟨x, Prod.ext rfl (show t = u from h.2).symm⟩
    have h : range (collarMap T ∘ zeroSection) = range l ∪ range r := by
      ext x; constructor
      · rintro ⟨i|i,rfl⟩; exact Or.inl (mem_range_self i); exact Or.inr (mem_range_self i)
      rintro (⟨i,rfl⟩|⟨i,rfl⟩); exact ⟨inl i,rfl⟩; exact ⟨inr i,rfl⟩
    change IsClosed (range (collarMap T ∘ (zeroSection : T.X ⊕ T.X → _)))
    rw [h, k (u := ClosedBand.left 0), k (u := ClosedBand.right 0)]
    exact (isClosed_univ.prod isClosed_singleton).union (isClosed_univ.prod isClosed_singleton)

lemma mem_boundary_iff (x u) :
    (x, u) ∈ range (collar T).boundary ↔ u = ClosedBand.left 0 ∨ u = ClosedBand.right 0 := by
  constructor
  · rintro ⟨i|i,h⟩; exact Or.inl (congrArg Prod.snd h).symm; exact Or.inr (congrArg Prod.snd h).symm
  rintro (rfl|rfl); exact ⟨inl x,rfl⟩; exact ⟨inr x,rfl⟩

def manifold : CollaredManifold (Space T) (boundary T) := by
  let I : Patch (Space T) (n+1) :=
    ⟨T.prod openBand, Prod.map id ClosedBand.into, IsOpenEmbedding.id.prodMap
        ClosedBand.isOpenEmbedding_into⟩
  have l : ∀ x, x ∈ range I.f ↔ x ∉ range (collar T).boundary := by
    rintro ⟨x, u⟩; change (x, u) ∈ range (Prod.map _ _) ↔ _; rw [range_prodMap, mem_boundary_iff, not_or]; exact (and_iff_right (mem_range_self (f := id) x)).trans (ClosedBand.mem_range_into u)
  let f : (T.X ⊕ T.X) × OpenUnit → I.domain.X :=
    I.pull (collar T).inside fun x => (l _).2 ((collar T).inside_away x)
  refine ⟨collar T, I, l, ?_⟩
  change ((T.atlas.sum T.atlas).prod unitIntervalAtlas).LocalDiffeo I.domain.atlas f
  apply SmoothStructure.localDiffeo_of_sum_prod
  · rw [show f ∘ Prod.map Sum.inl id = Prod.map id ClosedBand.innerLeft by
      funext x; apply I.open_emb.injective; exact I.map_pull (f := (collar T).inside) (fun x => (l _).2 ((collar T).inside_away x)) (inl x.1, x.2)]
    exact SmoothStructure.LocalDiffeo.prod T.atlas.id_local ClosedBand.innerLeft_local
  · rw [show f ∘ Prod.map Sum.inr id = Prod.map id ClosedBand.innerRight by
      funext x; apply I.open_emb.injective; exact I.map_pull (f := (collar T).inside) (fun x => (l _).2 ((collar T).inside_away x)) (inr x.1, x.2)]
    exact SmoothStructure.LocalDiffeo.prod T.atlas.id_local ClosedBand.innerRight_local

end Cylinder
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing.IsotopyCutoff

open Set Function Filter TopologicalSpace _root_.Topology _root_.Manifold
open scoped Filter ContDiff
noncomputable section

variable (r : OpenUnit)

def height : Half := toHalf r

def cutoff (x : ℝ) := Real.smoothTransition ((4/(r : ℝ))*x-1)

lemma inverseWidth_pos : 0 < 4/(r : ℝ) := div_pos (by norm_num) r.2.1

lemma cutoff_smooth : ContDiff ℝ ∞ (cutoff r) := Real.smoothTransition.contDiff.comp
  (show ContDiff ℝ ∞ (fun x : ℝ => 4/(r : ℝ)*x-1) from by fun_prop)

lemma cutoff_zero {x : ℝ} (h : x ≤ (r : ℝ)/4) : cutoff r x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have t := mul_le_mul_of_nonneg_left h (inverseWidth_pos r).le
  have u : 4/(r:ℝ)*((r:ℝ)/4) = 1 := by have := r.prop.1.ne'; field_simp
  linarith

lemma cutoff_one {x : ℝ} (h : (r : ℝ)/2 ≤ x) : cutoff r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have t := mul_le_mul_of_nonneg_left h (inverseWidth_pos r).le
  have u : 4/(r:ℝ)*((r:ℝ)/2) = 2 := by have := r.prop.1.ne'; field_simp; ring
  linarith

end

end OAI.Geometry.Manifold.Gluing.IsotopyCutoff

/-! ## The bar as an angle -/

namespace OAI.Geometry.Manifold.Gluing.CollaredCylinder

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
open Sum (inl inr)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} {R S : OpenManifold n} (P : CollaredManifold X R)

def endCollars (w : (X ⊕ X) × Half) : X × ClosedBand :=
  Sum.elim (Prod.map id ClosedBand.left) (Prod.map id ClosedBand.right)
  (Homeomorph.sumProdDistrib w)

variable (X) in
def endCollar : Collar (X ⊕ X) (X × ClosedBand) := by
  let d (x : ClosedBand) : X → X × ClosedBand := fun u => (u, x)
  have k (x : ClosedBand) : range (d x) = Prod.snd ⁻¹' ({x} : Set ClosedBand) := by
    ext y; constructor; rintro ⟨a, rfl⟩; exact (rfl : x = x); intro h; exact ⟨y.1, Prod.ext rfl (show y.2 = x from h).symm⟩
  have l := (IsOpenEmbedding.id (X := X)).prodMap ClosedBand.isOpenEmbedding_left
  have r := (IsOpenEmbedding.id (X := X)).prodMap ClosedBand.isOpenEmbedding_right
  refine ⟨endCollars, (Topology.IsOpenEmbedding.sumElim l r ?_).comp
      Homeomorph.sumProdDistrib.isOpenEmbedding, ?_⟩
  · rintro (x|x) (y|y) E; exact congrArg inl (l.injective E); exact (ClosedBand.sep x.2 y.2 (congrArg Prod.snd E)).elim
    exact (ClosedBand.sep y.2 x.2 (congrArg Prod.snd E.symm)).elim; exact congrArg inr (r.injective E)
  rw [show (endCollars ∘ (zeroSection : (X ⊕ X) → _)) = Sum.elim (d (ClosedBand.left 0)) (d (ClosedBand.right 0)) from funext (by rintro(x|x) <;> rfl), show range (Sum.elim (d (ClosedBand.left 0)) (d (ClosedBand.right 0))) = range (d (ClosedBand.left 0)) ∪ range (d (ClosedBand.right 0)) by
    ext x; constructor; rintro ⟨x|x,rfl⟩; exact Or.inl (mem_range_self x); exact Or.inr (mem_range_self x)
    rintro (⟨x,rfl⟩|⟨x,rfl⟩); exact ⟨inl x,rfl⟩; exact ⟨inr x,rfl⟩, k,k]
  exact (isClosed_singleton.preimage continuous_snd).union
    (isClosed_singleton.preimage continuous_snd)

lemma endCollar_boundary (x : X) (t : ClosedBand) :
    (x, t) ∈ range (endCollar X).boundary ↔ ¬ t ∈ range ClosedBand.into := by
  rw [ClosedBand.mem_range_into, not_and_or]; simp only [not_not]; constructor
  · rintro ⟨u|u,h⟩; exact Or.inl (congrArg Prod.snd h).symm; exact Or.inr (congrArg Prod.snd h).symm
  rintro (rfl|rfl); exact ⟨inl x,rfl⟩; exact ⟨inr x,rfl⟩

def collars : CornerCollars (X × ClosedBand) (Cylinder.manifold R).collar (P.sum P).collar where
  red := P.collar.prodRight ClosedBand
  blue := endCollar X
  overlap_iff x y t u := by
    constructor
    · intro h; rcases y with y|y
      · obtain ⟨a, b⟩ := Prod.mk.inj h; exact ⟨inl x.1, Prod.ext rfl b.symm, congrArg inl a⟩
      obtain ⟨a, b⟩ := Prod.mk.inj h; exact ⟨inr x.1, Prod.ext rfl b.symm, congrArg inr a⟩
    rintro ⟨w, rfl, rfl⟩; cases w <;> rfl

def innerPatch : Patch (X × ClosedBand) (n+2) :=
  P.inner.prod ⟨openBand, ClosedBand.into, ClosedBand.isOpenEmbedding_into⟩

lemma mem_innerPatch (x) : x ∈ range (innerPatch P).f ↔ x ∉ (collars P).faces := by
  apply (Patch.prod_range P.inner (show Patch (ClosedBand : Type) 1 from ⟨openBand, ClosedBand.into,
          ClosedBand.isOpenEmbedding_into⟩) x).trans
  change (x.1 ∈ _ ∧ x.2 ∈ range ClosedBand.into) ↔ ¬ (_ ∨ x ∈ range (endCollar X).boundary)
  rw [not_or, P.mem_inner_iff, ← P.collar.prodRight_boundary _ x]; obtain ⟨x, t⟩ := x; rw [endCollar_boundary]; exact and_congr_right (fun _ => not_not.symm)

def corner : Corner (X × ClosedBand) (Cylinder.manifold R) (P.sum P) := by
  let S := innerPatch P; let A := collars P; let b := P.sum P
  refine { toCornerCollars := A, inner := S, range_iff := mem_innerPatch P, red_local := ?_, blue_local := ?_ }
  · rw [show S.pull A.innerCollar _ = Prod.map P.innerCollar id ∘
        SmoothStructure.swapLast R.atlas bandAtlas unitIntervalAtlas by
      funext x; apply S.open_emb.injective; rw [S.map_pull]; exact Prod.ext (P.map_innerCollar ((x.1 : R.X × Band).1, x.2)).symm rfl]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.swapLast R.atlas bandAtlas
        unitIntervalAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod P.innerCollar_local
        bandAtlas.id_local)
  have k : ∀ x, A.swap.innerCollar x ∈ range S.f := fun x => ((mem_innerPatch P _).2 (by rw [← (collars P).faces_swap]; exact A.swap.innerCollar_not_faces x))
  let f := S.pull A.swap.innerCollar k
  change ((P.inner.domain.atlas.sum P.inner.domain.atlas).prod unitIntervalAtlas).LocalDiffeo S.domain.atlas f; apply SmoothStructure.localDiffeo_of_sum_prod
  · erw [show f ∘ Prod.map Sum.inl id = Prod.map id ClosedBand.innerLeft by
      funext x; apply S.open_emb.injective; exact S.map_pull (f := A.swap.innerCollar) k (inl x.1, x.2)]
    exact SmoothStructure.LocalDiffeo.prod P.inner.domain.atlas.id_local ClosedBand.innerLeft_local
  · erw [show f ∘ Prod.map Sum.inr id = Prod.map id ClosedBand.innerRight by
      funext x; apply S.open_emb.injective; exact S.map_pull (f := A.swap.innerCollar) k (inr x.1, x.2)]
    exact SmoothStructure.LocalDiffeo.prod P.inner.domain.atlas.id_local ClosedBand.innerRight_local

lemma preservesCollar (e : R.atlas.Diffeo S.atlas) :
    (Cylinder.manifold R).PreservesCollar (Cylinder.manifold S) (SmoothStructure.sumCongr _ _ e e)
    (e.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand)) := by
  constructor
  · rintro (x|x) t <;> rfl
  · exact ⟨SmoothStructure.prodCongr e (show bandAtlas.Diffeo bandAtlas from Diffeomorph.refl ..),
        fun _ => rfl⟩

end

end OAI.Geometry.Manifold.Gluing.CollaredCylinder

/-! Framed widths of the new edge insertions. -/

namespace OAI.Geometry.Manifold.Gluing.CollarShift

open Set _root_.Topology TopologicalSpace Filter Function _root_.Manifold
open scoped ContDiff
noncomputable section

def rescale (x : ClosedBand) : Band := by
  refine ⟨width*x.1, ?_, ?_⟩
  all_goals dsimp [width]; linarith only [x.2.1, x.2.2]

lemma rescale_injective : Injective rescale :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ width_pos.ne' (congrArg Subtype.val h))

@[fun_prop] lemma continuous_rescale : Continuous rescale := by unfold rescale; fun_prop

lemma mem_range_rescale (t : Band) : t ∈ range rescale ↔ -width ≤ t.val ∧ t.val ≤ width := by
  constructor
  · rintro ⟨a, rfl⟩; change -width ≤ width*a.1 ∧ width*a.1 ≤ width; dsimp [width]; constructor <;> linarith only [a.2.1, a.2.2]
  rintro ⟨p, q⟩
  refine ⟨⟨t.1/width, (le_div_iff₀ width_pos).mpr (by simpa using p), (div_le_iff₀ width_pos).mpr
        (by simpa using q)⟩, ?_⟩
  apply Subtype.ext; change width*(t.1/width) = _; field_simp [width_pos.ne']

lemma pos_mem_range_rescale (u : Half) : Band.pos u ∈ range rescale ↔ u ≤ minHeight := by
  have h : -width ≤ u.val := (neg_nonpos.mpr width_pos.le).trans u.2.1
  rw [mem_range_rescale]; exact and_iff_right h

lemma neg_mem_range_rescale (u : Half) : Band.neg u ∈ range rescale ↔ u ≤ minHeight := by
  have h : - u.val ≤ width := (neg_nonpos.mpr u.2.1).trans width_pos.le
  rw [mem_range_rescale]; exact (and_iff_left h).trans neg_le_neg_iff

lemma rescale_left : rescale (ClosedBand.left 0) = Band.neg minHeight := by
  apply Subtype.ext; change width*(ClosedBand.left 0).1 = -width; rw [ClosedBand.left_val]; ring

lemma rescale_right : rescale (ClosedBand.right 0) = Band.pos minHeight := by
  apply Subtype.ext; change width*(ClosedBand.right 0).1 = width; rw [ClosedBand.right_val]; ring

lemma rightShift_neg (x : Half) : rightShift (Band.neg x) = rescale (ClosedBand.right x) := by
  apply Subtype.ext

  change η (-x.val) = width*(ClosedBand.right x).1; rw [eta_affine (by linarith only [x.2.1]), ClosedBand.right_apply]; ring

lemma rightShift_pos (x : Half) : rightShift (Band.pos x) = Band.pos (shift x) := rfl

def leftShift : Band → Band := Band.reflect ∘ rightShift ∘ Band.reflect

lemma leftShift_neg (x : Half) : leftShift (Band.neg x) = Band.neg (shift x) := by
  unfold leftShift; simp only [Function.comp_apply, Rounding.Band.flip_neg]; rfl

lemma leftShift_pos (x : Half) : leftShift (Band.pos x) = rescale (ClosedBand.left x) := by
  unfold leftShift; simp only [Function.comp_apply, Rounding.Band.flip_pos, rightShift_neg]; apply Subtype.ext
  change - (width* (-(ClosedBand.left x).1)) = width*_; ring

lemma leftShift_local : bandAtlas.LocalDiffeo bandAtlas leftShift :=
  SmoothStructure.LocalDiffeo.comp reflection.isLocalDiffeomorph
  (SmoothStructure.LocalDiffeo.comp rightShift_local reflection.isLocalDiffeomorph)

lemma rescale_local : bandAtlas.LocalDiffeo bandAtlas (rescale ∘ ClosedBand.into) := by
  apply localDiffeo_interval bandAtlas; rw [show (fun x : Band => ((rescale ∘ ClosedBand.into) x).1) =
    (fun x : ℝ => width*x+(0 : ℝ)) ∘ Subtype.val from funext fun x => (add_zero (width * x.1)).symm]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1)
    (localDiffeo_affine width 0 width_pos.ne')

end

end OAI.Geometry.Manifold.Gluing.CollarShift

namespace OAI.Geometry.Manifold.Gluing.Collar

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold CollarShift unitInterval
open scoped ContDiff
noncomputable section
variable {M T : Type} [TopologicalSpace M] [TopologicalSpace T] (S : Collar T M)

def reparam (p : Half → Half) (x : M) : M := by
  classical
  exact if h : x ∈ range S.map then S.map (h.choose.1, p h.choose.2) else x

lemma reparam_apply (p) (x t) : S.reparam p (S.map (x, t)) = S.map (x, p t) := by
  rw [reparam, dite_eq_left (mem_range_self _), S.emb.injective (mem_range_self _).choose_spec]

lemma reparam_off {x : M} (h : x ∉ range S.map) (p) : S.reparam p x = x := by
  rw [reparam, dite_eq_right h]

lemma reparam_injective (p : Half → Half) (h : Injective p) : Injective (S.reparam p) := by
  intro x y e; by_cases H : x ∈ range S.map
  · obtain ⟨⟨a, t⟩, rfl⟩ := H; rw [S.reparam_apply] at e
    by_cases K : y ∈ range S.map
    · obtain ⟨⟨a', t'⟩, rfl⟩ := K; rw [S.reparam_apply] at e
      exact congrArg S.map ((injective_id.prodMap h) (S.emb.injective e))
    rw [S.reparam_off K p] at e; exact (K ⟨_, e⟩).elim
  rw [S.reparam_off H p] at e; by_cases K : y ∈ range S.map
  · obtain ⟨⟨a, t⟩, rfl⟩ := K; rw [S.reparam_apply] at e; exact (H ⟨_, e.symm⟩).elim
  rw [S.reparam_off K p] at e; exact e

lemma reparam_mem_iff (p : Half → Half) (x : M) :
    S.reparam p x ∈ range S.map ↔ x ∈ range S.map := by
  by_cases h : x ∈ range S.map
  · obtain ⟨⟨a, t⟩, rfl⟩ := h; exact iff_of_true ⟨_, (S.reparam_apply p a t).symm⟩ (mem_range_self _)
  rw [S.reparam_off h]

def pushIn := S.reparam shift

lemma pushIn_apply (x t) : S.pushIn (S.map (x, t)) = S.map (x, shift t) := S.reparam_apply _ x t

lemma pushIn_injective : Injective S.pushIn := S.reparam_injective _ shift_strict.injective

lemma pushIn_not_boundary {x} : S.pushIn x ∉ range S.boundary := by
  rintro ⟨t, h⟩
  obtain ⟨⟨b, w⟩, rfl⟩ :=
    (S.reparam_mem_iff shift x).1 (show S.pushIn x ∈ range S.map from ⟨(t, 0), h⟩)
  rw [S.pushIn_apply b w] at h
  exact shift_ne_zero w ((congrArg Prod.snd (S.emb.injective h)).symm)

lemma pushIn_range {x t} (h : S.map (x, t) ∈ range S.pushIn) : minHeight ≤ t := by
  obtain ⟨w, e⟩ := h; obtain ⟨⟨w, s⟩, rfl⟩ := (S.reparam_mem_iff shift w).1 ⟨_, e.symm⟩
  rw [S.pushIn_apply w s] at e
  exact (show shift s = t from congrArg Prod.snd (S.emb.injective e)) ▸ shift_bound s

variable [CompactSpace T] [T2Space M]

omit [T2Space M] [CompactSpace T] in
lemma reparam_eq_self {a z} (hz : z ∉ S.truncation a) (p : Half → Half) (h : ∀ t, a ≤ t → p t = t) :
    S.reparam p z = z := by
  by_cases k : z ∈ range S.map
  · obtain ⟨⟨z, t⟩, rfl⟩ := k; rw [S.reparam_apply, h t (lt_of_not_ge (fun y => hz ((S.mem_truncation_iff ..).2 y))).le]
  exact S.reparam_off k p

omit [T2Space M] [CompactSpace T] in
lemma outside_truncation {x} (h : x ∉ range S.map) {a} : x ∈ (S.truncation a)ᶜ :=
  fun ⟨y, _, e⟩ => h ⟨y, e⟩

lemma reparam_eventuallyEq_id {z a} (h : z ∉ range S.map) {p : Half → Half}
    (k : ∀ t, a ≤ t → p t = t) :
    S.reparam p =ᶠ[𝓝 z] id := by
  filter_upwards [(S.isCompact_truncation a).isClosed.isOpen_compl.mem_nhds
      (S.outside_truncation h)] with z hz
  exact S.reparam_eq_self hz p k

lemma continuous_reparam {U : Type} [TopologicalSpace U] {p : U → Half → Half}
    (h : Continuous (fun v : U × Half => p v.1 v.2))
    (a : Half) (k : ∀ u t, a ≤ t → p u t = t) : Continuous (fun v : U × M => S.reparam
        (p v.1) v.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u, x⟩; by_cases K : x ∈ range S.map
  · obtain ⟨⟨x, t⟩, rfl⟩ := K
    have E : IsOpenEmbedding (Prod.map id S.map : U × _ → U × M) := IsOpenEmbedding.id.prodMap S.emb
    apply (IsOpenEmbedding.continuousAt_iff E (x := (u, x, t))).1
    have l : Continuous (fun v : U × T × Half => S.map (v.2.1, p v.1 v.2.2)) :=
      S.emb.continuous.comp ((continuous_fst.comp continuous_snd).prodMk (h.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    convert l.continuousAt (x := (u, x, t)) using 1 ; ext v; apply S.reparam_apply
  apply ContinuousAt.congr_of_eventuallyEq (f := Prod.snd) continuousAt_snd
  filter_upwards [continuousAt_snd (p := (u, x))
      ((S.isCompact_truncation a).isClosed.isOpen_compl.mem_nhds (S.outside_truncation K))] with v
    hv
  exact S.reparam_eq_self hv _ (k v.1)

-- Homotopy (vertical, fixed elsewhere).
def interpolateShift (t : I) (x : Half) : Half := ⟨(1-(t : ℝ))*x.1+(t : ℝ)*(shift x).1, by
  have h : 0 ≤ (t : ℝ) := t.2.1
  have k : (t : ℝ) ≤ 1 := t.2.2
  have A : x.1 < 1 := x.2.2; have B : (shift x).1 < 1 := (shift x).2.2
  refine ⟨add_nonneg (mul_nonneg (by linarith) x.2.1) (mul_nonneg h (shift x).2.1), ?_⟩
  rcases eq_or_lt_of_le h with H|H
  · rw [← H]; simpa
  nlinarith [mul_nonneg (show 0 ≤ 1-(t : ℝ) by linarith) (show 0 ≤ 1-x.1 by linarith),
    mul_pos H (show 0 < 1-(shift x).1 by linarith)]⟩

@[simp] lemma interpolateShift_zero (x) : interpolateShift 0 x = x := by
  apply Subtype.ext; simp [interpolateShift]

@[simp] lemma interpolateShift_one (x) : interpolateShift 1 x = shift x := by
  apply Subtype.ext; simp [interpolateShift]

def pushHomotopy (v : I × M) := S.reparam (interpolateShift v.1) v.2

omit [T2Space M] [CompactSpace T] in
lemma pushHomotopy_zero (x) : S.pushHomotopy (0, x) = x := by
  by_cases h : x ∈ range S.map
  · obtain ⟨⟨x, u⟩, rfl⟩ := h; unfold pushHomotopy; rw [S.reparam_apply, interpolateShift_zero]
  exact S.reparam_off h _

omit [T2Space M] [CompactSpace T] in
lemma pushHomotopy_one (x) : S.pushHomotopy (1, x) = S.pushIn x := by
  unfold pushHomotopy pushIn; dsimp; rw [show interpolateShift 1 = shift from funext interpolateShift_one]

theorem continuous_pushHomotopy : Continuous S.pushHomotopy := by
  apply continuous_reparam _ _ threshold
  · rintro u t h; apply Subtype.ext; change _ * t.1 + _ * (shift t).1 = _; rw [shift_eq_self t h]; ring
  unfold interpolateShift; fun_prop

lemma continuous_pushIn : Continuous S.pushIn := by
  rw [show S.pushIn = fun x => S.pushHomotopy (1, x) from funext fun x => (S.pushHomotopy_one x).symm]; exact S.continuous_pushHomotopy.comp (continuous_const.prodMk continuous_id)

end

end OAI.Geometry.Manifold.Gluing.Collar

namespace OAI.Geometry.Manifold.Gluing.ConnectedInterior

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Set Function Filter _root_.Topology Metric TopologicalSpace ContinuousMap
noncomputable section

variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : OpenManifold n} [CompactSpace A.X]
variable (P : CollaredManifold M A)

private lemma joined_map {N X : Type} [TopologicalSpace N][TopologicalSpace X] {f : N→X}
    (k : Continuous f) {x y : N} (q : Joined x y) :
    Joined (f x) (f y) :=
  ⟨q.some.map k⟩

private def pushIn : M→P.inner.domain.X :=
  P.inner.pull P.collar.pushIn (fun _ => (P.mem_inner_iff _).2 P.collar.pushIn_not_boundary)

omit [CompactSpace A.X] in
private lemma map_pushIn (x) : P.inner.f (pushIn P x) = P.collar.pushIn x := Patch.map_pull ..

omit [CompactSpace A.X] in
private lemma joined_pushIn (x : P.inner.domain.X) : Joined x (pushIn P (P.inner.f x)) := by
 by_cases h : x ∈ range P.innerCollar
 · obtain ⟨⟨q, y⟩, rfl⟩ := h
   have q1 :
       P.inner.f (pushIn P (P.inner.f (P.innerCollar (q, y)))) = P.collar.map
         (q, CollarShift.shift (toHalf y)) := by
      rw [map_pushIn, CollaredManifold.map_innerCollar]; exact P.collar.pushIn_apply q _
   obtain ⟨u, hu⟩ := Band.exists_toHalf (CollarShift.shift_ne_zero (toHalf y))
   have p : pushIn P (P.inner.f (P.innerCollar (q, y))) = P.innerCollar (q, u) :=
     P.inner.open_emb.injective (q1.trans ((congrArg (fun t => P.collar.map (q, t)) hu.symm).trans
           (P.map_innerCollar (q, u)).symm))
   rw [p]
   let : PathConnectedSpace OpenUnit :=
     isPathConnected_iff_pathConnectedSpace.mp
       (by exact (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1/2, by norm_num⟩)
   exact joined_map (f := fun v : OpenUnit => P.innerCollar (q, v))
     ((IsLocalDiffeomorph.contMDiff P.innerCollar_local).continuous.comp
       (continuous_const.prodMk continuous_id)) (PathConnectedSpace.joined y u)

 have v : P.inner.f x ∉ range P.collar.map := by
   rintro ⟨⟨q, t⟩, k⟩
   have l : t≠0 := fun w=> by subst t; exact P.inner_not_boundary x ⟨q,k⟩
   obtain ⟨u, rfl⟩ := Band.exists_toHalf l
   exact h ⟨(q, u), P.inner.open_emb.injective ((P.map_innerCollar _).trans k)⟩
 simpa only [show pushIn P (P.inner.f x) = x from P.inner.open_emb.injective
     ((map_pushIn ..).trans (P.collar.reparam_off v _))] using (Joined.refl x)

theorem pathConnected [PathConnectedSpace M] [T2Space M] : PathConnectedSpace P.inner.domain.X := by
 have s : Continuous (pushIn P) := P.inner.open_emb.isInducing.continuous_iff.mpr
   (by rw [show P.inner.f ∘ pushIn P = P.collar.pushIn from funext (map_pushIn _)]; exact P.collar.continuous_pushIn)
 exact ⟨⟨pushIn P (Classical.arbitrary M)⟩, fun x y => Joined.trans (joined_pushIn P x)
     (( joined_map s (PathConnectedSpace.joined (P.inner.f x) (P.inner.f y))).trans
       (joined_pushIn P y).symm )⟩

end

end OAI.Geometry.Manifold.Gluing.ConnectedInterior
