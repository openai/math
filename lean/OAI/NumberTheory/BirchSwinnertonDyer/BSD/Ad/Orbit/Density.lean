module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orbit.Price
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Orbit
open Set _root_.Filter Filter Metric Bornology Topology RS CAT MeasureTheory
open scoped Real NNReal ENNReal
open Complex (I)


variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


def rect (a b c d : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc c d)

lemma mem_rect {a b c d z} :
    z ∈ rect a b c d ↔ (a ≤ z.re ∧ z.re ≤ b) ∧ (c ≤ z.im ∧ z.im ≤ d) := Iff.rfl

lemma rectK {a b c d} : IsCompact (rect a b c d) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

lemma rect_volume (a b c d) :
    volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [rect, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

def square := rect (-(1/2)) (1/2) (-(1/2)) (1/2)

lemma squareK : IsCompact square := rectK

lemma square_volume : volume square = 1 := by norm_num [square, rect_volume]

lemma re_ne (x : ℝ) : ∀ᵐ z : ℂ, z.re ≠ x := by
  have h : Measure.QuasiMeasurePreserving Complex.re volume volume :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).comp
      Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving
  exact h.ae (p := (· ≠ x)) (by simp [ae_iff])

lemma im_ne (y : ℝ) : ∀ᵐ z : ℂ, z.im ≠ y := by
  have h : Measure.QuasiMeasurePreserving Complex.im volume volume :=
    (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).comp
      Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving
  exact h.ae (p := (· ≠ y)) (by simp [ae_iff])

lemma rect_ae {a b c d} : rect a b c d =ᵐ[volume] interior (rect a b c d) := by
  filter_upwards [re_ne a, re_ne b, im_ne c, im_ne d] with z ha hb hc hd
  refine propext ⟨?_, fun h => (show z ∈ rect a b c d from interior_subset h)⟩
  rintro ⟨⟨a₁,b₁⟩,⟨c₁,d₁⟩⟩
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hr := Complex.continuous_re.tendsto z
  have hi := Complex.continuous_im.tendsto z
  exact inter_mem
    (hr (Icc_mem_nhds (lt_of_le_of_ne a₁ ha.symm) (lt_of_le_of_ne b₁ hb)))
    (hi (Icc_mem_nhds (lt_of_le_of_ne c₁ hc.symm) (lt_of_le_of_ne d₁ hd)))

namespace Lift

variable (o : Lift X A E) {f g : ℂ → A} {a b c d : ℝ}

lemma split (hf : LocallyLipschitz f) {s t u : Set ℂ} (hs : IsCompact s)
    (ht : IsCompact t) (h : t ⊆ s) (hu : s \ t =ᵐ[volume] u) :
    o.price f s = o.price f t + o.price f u :=
  eq_add_of_sub_eq' (((Approaches.fixed hf).pay_diff o (region hs) (region ht) h).symm.trans
    (o.price_ae hu))

lemma splitX (hf : LocallyLipschitz f) (x) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    o.price f (rect a b c d) = o.price f (rect a x c d) + o.price f (rect x b c d) := by
  refine o.split hf rectK rectK (by simp only [subset_def, mem_rect]; grind) ?_
  filter_upwards [re_ne x] with z hz
  simp only [Set.mem_sdiff, mem_rect]
  grind

lemma splitY (hf : LocallyLipschitz f) (y) (h₁ : c ≤ y) (h₂ : y ≤ d) :
    o.price f (rect a b c d) = o.price f (rect a b c y) + o.price f (rect a b y d) := by
  refine o.split hf rectK rectK (by simp only [subset_def, mem_rect]; grind) ?_
  filter_upwards [im_ne y] with z hz
  simp only [Set.mem_sdiff, mem_rect]
  grind

lemma translate (hf : LocallyLipschitz f) {a' b' c' d'} (p : ℂ) (t : A)
    (h : a + p.re = a' ∧ b + p.re = b' ∧ c + p.im = c' ∧ d + p.im = d')
    (he : ∀ z ∈ rect a b c d, g (p+z) = t + f z) :
    o.price g (rect a' b' c' d') = o.price f (rect a b c d) := by
  have e : rect a' b' c' d' = affine 1 p '' rect a b c d := by
    unfold affine; simp only [one_mul]
    ext z
    constructor
    · intro hz
      refine ⟨z - p, ?_, by change p + (z-p) = z; abel⟩
      simp only [mem_rect, Complex.sub_re, Complex.sub_im] at *
      grind
    · rintro ⟨w,hw,rfl⟩
      simp only [mem_rect, Complex.add_re, Complex.add_im] at *
      grind
  rw [e, o.price_affine one_ne_zero _ rectK.measurableSet, ← o.price_add hf t rectK]
  exact o.price_congr rect_ae (fun z hz => by simpa [affine] using he z hz)

end Lift

def line (u v : A) (z : ℂ) : A := z.re • u + z.im • v

omit [FiniteDimensional ℝ A] in
lemma goodLine [FiniteDimensional ℝ A]
    (u v : A) : LocallyLipschitz (line u v) :=
  fun _ => (Complex.reCLM.lipschitzWith.lipAt.smul lipAt_const).add
    (Complex.imCLM.lipschitzWith.lipAt.smul lipAt_const)

def tent (d : ℝ) (z : ℂ) : ℝ :=
  max 0 (min (min (1+z.re) (1-z.re)) (min (1+z.im) (d-z.im)))

lemma goodTent (d : ℝ) : LocallyLipschitz (tent d) := by
  have const (x : ℝ) : LocallyLipschitz (fun _ : ℂ => x) := fun _ => lipAt_const
  have R := Complex.reCLM.lipschitzWith.locallyLipschitz
  have I' := Complex.imCLM.lipschitzWith.locallyLipschitz
  exact (const 0).max ((((const 1).add R).min ((const 1).sub R)).min
    (((const 1).add I').min ((const d).sub I')))

def tilt (u v w : A) (d : ℝ) (z : ℂ) : A :=
  line u v z + tent d z • w

lemma goodTilt (u v w : A) (d : ℝ) : LocallyLipschitz (tilt u v w d) :=
  fun z => ((goodLine u v).lipAt z).add (((goodTent d).lipAt z).smul lipAt_const)

namespace Lift
variable (o : Lift X A E) (u v w : A)

def fee (u v : A) : ℝ := o.price (line u v) square

lemma tilt_full (d : ℝ) :
    o.price (tilt u v w d) (rect (-1) 1 (-1) d) =
    o.price (line u v) (rect (-1) 1 (-1) d) := by
  refine (Approaches.fixed (goodTilt u v w d)).alter o
    (Approaches.fixed (goodLine u v)) rectK (fun z hz _ => ?_)
  rw [mem_rect] at hz
  have : tent d z = 0 := by unfold tent; grind
  simp [tilt, this]

lemma tilt_low :
    o.price (tilt u v w 2) (rect (-1) 1 (-1) 0) =
    o.price (tilt u v w 1) (rect (-1) 1 (-1) 0) := by
  refine o.price_congr rect_ae (fun z hz => ?_)
  rw [mem_rect] at hz
  have : tent 2 z = tent 1 z := by unfold tent; grind
  simp [tilt, this]

lemma tilt_high :
    o.price (tilt u v w 2) (rect (-1) 1 1 2) =
    o.price (tilt u v w 1) (rect (-1) 1 0 1) := by
  refine o.translate (goodTilt u v w 1) I v (by norm_num) (fun z hz => ?_)
  rw [mem_rect] at hz
  have : tent 2 (I+z) = tent 1 z := by
    unfold tent
    rw [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    grind
  rw [tilt, tilt, this]
  simp [line, add_smul]
  abel

lemma tilt_left :
    o.price (tilt u v w 2) (rect (-1) 0 0 1) =
    o.fee (u+w) v := by
  let p : ℂ := ⟨-(1/2),1/2⟩
  refine o.translate (goodLine (u+w) v) p
    (line u v p + (1/2:ℝ) • w) (by norm_num [p]) (fun z hz => ?_)
  rw [mem_rect] at hz
  have : tent 2 (p+z) = 1/2 + z.re := by
    simp only [tent, p, Complex.add_re, Complex.add_im]
    grind
  rw [tilt,this,line,line,line,Complex.add_re,Complex.add_im]
  simp only [add_smul,smul_add]; abel

lemma tilt_right :
    o.price (tilt u v w 2) (rect 0 1 0 1) =
    o.fee (u-w) v := by
  let p : ℂ := ⟨1/2,1/2⟩
  refine o.translate (goodLine (u-w) v) p
    (line u v p + (1/2:ℝ) • w) (by norm_num [p]) (fun z hz => ?_)
  rw [mem_rect] at hz
  have : tent 2 (p+z) = 1/2 - z.re := by
    simp only [tent, p, Complex.add_re, Complex.add_im]
    grind
  rw [tilt,this,line,line,line,Complex.add_re,Complex.add_im]
  simp only [add_smul, sub_smul, smul_sub]; abel

lemma tilt_eq :
    o.price (line u v) (rect (-1) 1 (-1) 2) =
    o.price (line u v) (rect (-1) 1 (-1) 1) +
      (o.fee (u+w) v + o.fee (u-w) v) := by
  rw [← o.tilt_full u v w, ← o.tilt_full u v w,
    o.splitY (goodTilt u v w 1) 0 (by norm_num) (by norm_num)]
  have h := goodTilt u v w 2
  rw [o.splitY h 0, o.tilt_low,
    o.splitY h 1, o.tilt_high,
    o.splitX h 0, o.tilt_left, o.tilt_right] <;> try norm_num
  abel

lemma fee_mid :
    o.fee (u+w) v + o.fee (u-w) v = 2 * o.fee u v := by
  have := o.tilt_eq u v 0
  rw [add_zero, sub_zero] at this
  linarith [o.tilt_eq u v w]

lemma fee_rotate : o.fee u v = o.fee v (-u) := by
  have h : affine I 0 '' square = square := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simp [square, mem_rect, affine] at *
      grind
    · intro hz
      refine ⟨-(I*z), ?_, by simp [affine, ← mul_assoc]⟩
      simp [square, mem_rect] at *
      grind
  unfold fee
  conv_lhs => rw [← h, o.price_affine Complex.I_ne_zero _ squareK.measurableSet]
  congr 2
  funext z
  simp [line, affine]; abel

end Lift

omit [FiniteDimensional ℝ A] in
lemma decompose [FiniteDimensional ℝ A]
    (D : ℂ →L[ℝ] A) : line (D 1) (D I) = D := by
  funext z
  rw [line, ← map_smul, ← map_smul, ← map_add]
  simp

omit [FiniteDimensional ℝ A] in
lemma line_exists [FiniteDimensional ℝ A]
    (u v : A) : ∃ D : ℂ →L[ℝ] A, D 1 = u ∧ D I = v :=
  ⟨(Complex.reCLM.smulRight u) + Complex.imCLM.smulRight v, by simp, by simp⟩

namespace Lift

variable (o : Lift X A E) (u v w : A)

lemma square_dir (D : ℂ →L[ℝ] A) :
    ((dir E).mass (o.L ∘ D)).real square =
      (‖o.L (D 1)‖ ^ 2 + ‖o.L (D I)‖ ^ 2)/2 := by
  rw [dir_mass_real squareK.measurableSet
      (fun _ _ => o.L.lipschitzWith.lipAt.comp D.lipschitzWith.lipAt)]
  simp_rw [o.trace_flat D.hasFDerivAt]
  simp [measureReal_def, square_volume]

lemma fee_bound :
    |o.fee u v| ≤ (‖o.L u‖ ^ 2 + ‖o.L v‖ ^ 2)/2 := by
  obtain ⟨D,rfl,rfl⟩ := line_exists u v
  rw [fee, decompose, ← o.square_dir]
  exact (Approaches.fixed D.lipschitzWith.locallyLipschitz).pay_bound o (region squareK)

lemma fee_zero : o.fee 0 v = 0 := by
  have h : o.fee 0 0 = 0 := by simpa using o.fee_bound 0 0
  have := o.fee_mid 0 0 v
  rw [zero_add, zero_sub, o.fee_rotate (-v), neg_neg] at this
  have h' := o.fee_rotate 0 v
  rw [neg_zero] at h'
  linarith

lemma fee_add : o.fee (u+v) w = o.fee u w + o.fee v w := by
  have h := o.fee_mid 0 w (u-v)
  rw [o.fee_zero, zero_add, zero_sub, neg_sub] at h
  have h' := o.fee_mid v w u
  rw [add_comm v u] at h'
  linarith [o.fee_mid u w v]

lemma fee_smul (r : ℝ) : o.fee (r • u) v = r * o.fee u v := by
  let T : A →+ ℝ := AddMonoidHom.mk' (fun x => o.fee x v) (fun x y => o.fee_add x y v)
  refine map_real_smul T ?_ r u
  have h : {x | ‖o.L x‖ < 1} ∈ 𝓝 (0:A) :=
    (isOpen_lt o.L.continuous.norm continuous_const).mem_nhds (by simp)
  refine T.continuous_of_isBounded_nhds_zero h
    ((isBounded_closedBall (x := 0) (r := (1^2 + ‖o.L v‖^2)/2)).subset ?_)
  rintro _ ⟨x,(hx : ‖o.L x‖ < 1),rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact (o.fee_bound x v).trans (by gcongr)

/-- Quadratic cost on a differential. -/
def cost (D : ℂ →L[ℝ] A) : ℝ :=
  o.fee (D 1) (D I) + (‖o.L (D 1)‖ ^ 2 + ‖o.L (D I)‖ ^ 2)/2

lemma cost_nonneg (D) : 0 ≤ o.cost D := by
  unfold cost
  linarith [(abs_le.mp (o.fee_bound (D 1) (D I))).1]

open scoped RealInnerProductSpace in
lemma seminorm :
    ∃ s : Seminorm ℝ (ℂ →L[ℝ] A), Continuous s ∧ ∀ D, o.cost D = s D ^ 2 := by
  let B (D T : ℂ →L[ℝ] A) :=
    (o.fee (D 1) (T I) + o.fee (T 1) (D I) +
      ⟪o.L (D 1), o.L (T 1)⟫ + ⟪o.L (D I), o.L (T I)⟫) / 2
  have diag (D) : B D D = o.cost D := by
    simp only [B, cost, real_inner_self_eq_norm_sq]; ring
  have symm (D T) : B D T = B T D := by simp only [B, real_inner_comm]; ring
  have add (D S T) : B (D+S) T = B D T + B S T := by
    simp only [B, o.fee_rotate (T 1), add_apply, map_add,
      o.fee_add, inner_add_left]; ring
  have smul (r : ℝ) (D T) : B (r • D) T = r * B D T := by
    simp only [B, o.fee_rotate (T 1), smul_apply, map_smul, o.fee_smul,
      real_inner_smul_left]; ring
  obtain ⟨V,_,_,_,M,-,hM⟩ := factor B
    (fun D => (diag D).symm ▸ o.cost_nonneg D) symm add smul
  exact ⟨(normSeminorm ℝ V).comp M, M.continuous_of_finiteDimensional.norm,
    fun D => ((hM D).trans (diag D)).symm⟩

theorem limit_cost (D : ℂ →L[ℝ] A) {u : ℕ → ℂ → A} (hu : Approaches u D) :
    Tendsto (fun n => (o.e.mass (o.map u n)).real square / r n ^ 2) UF (𝓝 (o.cost D)) := by
  rw [cost, fee, decompose, ← o.square_dir]
  exact hu.limit_mass o squareK

end Lift
end BSD.Ad.Orbit
namespace BSD.Ad.Orbit
open Set _root_.Filter Filter Metric Bornology Topology RS CAT MeasureTheory
open scoped Real NNReal ENNReal
open Complex (I)


variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- Square of side r(n) centered at z. -/
def tile (z : ℂ) (n : ℕ) : Set ℂ :=
  affine (r n) z '' square

lemma tile_rect (z n) :
    tile z n = rect (z.re-r n/2) (z.re+r n/2) (z.im-r n/2) (z.im+r n/2) := by
  have hn := rpos n
  ext x
  rw [mem_rect]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [square,mem_rect] at hw
    simp [affine]
    constructor <;> constructor <;> nlinarith
  · intro h
    refine ⟨(r n)⁻¹ • (x-z), ?_, ?_⟩
    · rw [square,mem_rect]
      simp
      constructor <;> constructor <;> field_simp <;> linarith
    · rw [affine, ← Complex.real_smul, smul_inv_smul₀ hn.ne']; abel

lemma tile_volume (z n) : volume (tile z n) = ENNReal.ofReal (r n ^ 2) := by
  rw [tile_rect, rect_volume, sq, ENNReal.ofReal_mul (rpos n).le]
  ring_nf

lemma tile_meas (z n) : MeasurableSet (tile z n) := by
  rw [tile_rect]; exact rectK.measurableSet

lemma tile_small {s z} (hs : s ∈ 𝓝 (z : ℂ)) :
    ∀ᶠ n in UF, tile z n ⊆ s := by
  obtain ⟨R,h⟩ := squareK.isBounded.subset_closedBall 0
  filter_upwards [(blows_into hs R).filter_mono uf_le] with n hn
  rintro _ ⟨w,hw,rfl⟩
  exact hn w (mem_closedBall_zero_iff.mp (h hw))

variable {μ ν : Measure ℂ} {z : ℂ}

lemma tile_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set ℂ)
    (h : ∀ x ∈ s, ∀ᶠ n in UF, μ (tile x n) ≤ ν (tile x n)) : μ s ≤ ν s := by
  let p := Complex.measurableEquivRealProd
  rw [← preimage_image_eq s p.injective, ← p.map_apply, ← p.map_apply]
  refine (Besicovitch.vitaliFamily (μ.map p)).measure_le_of_frequently_le
    _ Measure.AbsolutelyContinuous.rfl _ ?_
  rintro _ ⟨x,hx,rfl⟩
  have lim : Tendsto (fun n => r n / 2) UF (𝓝[>] 0) :=
    (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (rlim.mono_left uf_le).div_const 2,
        .of_forall fun n => half_pos (rpos n)⟩)
  refine ((Besicovitch.tendsto_filterAt _ _).comp lim).frequently
    (Eventually.frequently ?_)
  filter_upwards [h x hx] with n hn
  have e : p ⁻¹' closedBall (p x) (r n / 2) = tile x n := by
    ext w
    rw [tile_rect, mem_rect]
    simp [mem_closedBall, p, Prod.dist_eq, Real.dist_eq, abs_sub_le_iff]
    grind
  simpa only [Function.comp_apply, p.map_apply, e] using hn

lemma tile_compare (hμ : μ.FiniteAtFilter (𝓝 z)) (hν : ν.FiniteAtFilter (𝓝 z))
    (h : ∀ᶠ x in 𝓝 z, ∀ᶠ n in UF, μ (tile x n) ≤ ν (tile x n)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (closedBall z t) ≤ ν (closedBall z t) := by
  obtain ⟨s,hs,hμ⟩ := hμ
  obtain ⟨u,hu,hν⟩ := hν
  obtain ⟨v,hv,hopen,hz⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem hs hu) h)
  have : IsFiniteMeasure (μ.restrict v) := isFiniteMeasure_restrict.mpr
    ((measure_mono (fun _ hx => (hv hx).1.1)).trans_lt hμ).ne
  have : IsFiniteMeasure (ν.restrict v) := isFiniteMeasure_restrict.mpr
    ((measure_mono (fun _ hx => (hv hx).1.2)).trans_lt hν).ne
  obtain ⟨R,hR,hRv⟩ := nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hz)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hR)] with t ht
  have sub := (closedBall_subset_closedBall ht).trans hRv
  have key : μ.restrict v (closedBall z t) ≤ ν.restrict v (closedBall z t) := by
    apply tile_le
    intro x hx
    filter_upwards [tile_small (hopen.mem_nhds (sub hx)), (hv (sub hx)).2] with n hn hn'
    simpa only [Measure.restrict_apply' hopen.measurableSet, inter_eq_self_of_subset_left hn]
      using hn'
  simpa only [Measure.restrict_apply' hopen.measurableSet, inter_eq_self_of_subset_left sub] using key

lemma tile_density (hμ : μ.FiniteAtFilter (𝓝 z)) {a : ℂ → ℝ≥0∞}
    (hc : ContinuousAt a z)
    (h : ∀ᶠ x in 𝓝 z, Tendsto (fun n => μ (tile x n) / volume (tile x n)) UF (𝓝 (a x))) :
    Tendsto (fun t => μ (closedBall z t) / volume (closedBall z t))
      (𝓝[>] (0 : ℝ)) (𝓝 (a z)) := by
  have fin {c : ℝ≥0∞} (h : c < ∞) : (c • (volume : Measure ℂ)).FiniteAtFilter (𝓝 z) :=
    ⟨closedBall z 1, closedBall_mem_nhds _ one_pos,
      ENNReal.mul_lt_top h measure_closedBall_lt_top⟩
  have tp x n : volume (tile x n) ≠ 0 := by
    rw [tile_volume]; exact (ENNReal.ofReal_pos.mpr (pow_pos (rpos n) 2)).ne'
  have tf x n : volume (tile x n) ≠ ∞ := by rw [tile_volume]; exact ENNReal.ofReal_ne_top
  have bp t (ht : 0 < t) := (Measure.measure_pos_of_mem_nhds volume
    (closedBall_mem_nhds z ht)).ne'
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨c,hbc,hc'⟩ := exists_between hb
    have H := tile_compare (fin (hc'.trans_le le_top)) hμ ?_
    · filter_upwards [H,self_mem_nhdsWithin] with t ht ht'
      exact hbc.trans_le ((ENNReal.le_div_iff_mul_le (.inl (bp t ht'))
        (.inl measure_closedBall_lt_top.ne)).mpr ht)
    · filter_upwards [h,hc.eventually (lt_mem_nhds hc')] with x hx hx'
      filter_upwards [hx.eventually (lt_mem_nhds hx')] with n hn
      exact (ENNReal.le_div_iff_mul_le (.inl (tp x n)) (.inl (tf x n))).mp hn.le
  · intro b hb
    obtain ⟨c,hc',hcb⟩ := exists_between hb
    have H := tile_compare hμ (fin (hcb.trans_le le_top)) ?_
    · filter_upwards [H,self_mem_nhdsWithin] with t ht ht'
      exact lt_of_le_of_lt ((ENNReal.div_le_iff (bp t ht') measure_closedBall_lt_top.ne).mpr ht)
        hcb
    · filter_upwards [h,hc.eventually (gt_mem_nhds hc')] with x hx hx'
      filter_upwards [hx.eventually (gt_mem_nhds hx')] with n hn
      exact (ENNReal.div_le_iff (tp x n) (tf x n)).mp hn.le

def jet (f : ℂ → A) (x : ℂ) : ℂ →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A (Ring.inverse (f x))).comp (fderiv ℝ f x)

namespace Lift

variable (o : Lift X A E)

lemma tile_limit {f : ℂ → A} (hf : ContDiffAt ℝ 1 f z) (hz : IsUnit (f z)) :
    Tendsto (fun n => o.e.mass (o.φ ∘ f) (tile z n) / volume (tile z n)) UF
      (𝓝 (ENNReal.ofReal (o.cost (jet f z)))) := by
  let p := ContinuousLinearMap.mul ℝ A (Ring.inverse (f z))
  let u (n) := p ∘ test f z n
  have hu : Approaches u (jet f z) := (approaches_test hf).post p.contDiff
  have he := hu.equiv o (region squareK) (fun _ => f z) (.of_forall fun _ => hz)
    (fun n => (o.φ ∘ f) ∘ affine (r n) z) (fun n w => by
      dsimp only [Function.comp_apply, zoom, u, affine]
      rw [← Complex.real_smul, ← map_smul, test, smul_inv_smul₀ (rpos n).ne']
      simp [p, mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hz])
  refine (ENNReal.tendsto_ofReal (o.limit_cost (jet f z) hu)).congr' ?_
  filter_upwards [he, hu.finite o (region squareK)] with n he hf
  rw [tile_volume, tile, mass_affine _ _ _ _ squareK.measurableSet,
    ENNReal.ofReal_div_of_pos (pow_pos (rpos n) 2), measureReal_def,
    ENNReal.ofReal_toReal hf.2, he.1]
  exact_mod_cast (rpos n).ne'

theorem result :
    ∃ s : Seminorm ℝ (ℂ →L[ℝ] A), ∀ f : ℂ → A, ∀ z,
      ContDiffAt ℝ 1 f z → f z = 1 →
      HasDensityAt (o.e.mass (o.φ ∘ f)) z (s (fderiv ℝ f z) ^ 2) := by
  obtain ⟨s,hs,hc⟩ := o.seminorm
  refine ⟨s, fun f z hf hfz => ⟨sq_nonneg _, ?_⟩⟩
  have hz : IsUnit (f z) := hfz.symm ▸ isUnit_one
  have eq : jet f z = fderiv ℝ f z := by ext; simp [jet, hfz]
  rw [← eq, ← hc]
  refine tile_density (a := fun x => ENNReal.ofReal (o.cost (jet f x))) ?_ ?_ ?_
  · obtain ⟨S,hS,h⟩ := (o.lip.comp_of_eq hf.lipAt hfz).niceAt.dir_finite
    exact ⟨S,hS,(o.e.bound _ _).trans_lt (ENNReal.mul_lt_top (by norm_num) h)⟩
  · have hj : ContinuousAt (jet f) z :=
      ((ContinuousLinearMap.mul ℝ A).continuous.continuousAt.comp
        ((cont_inv hz).comp hf.continuousAt)).clm_comp (hf.continuousAt_fderiv (by simp))
    simp_rw [hc]
    exact ENNReal.continuous_ofReal.continuousAt.comp ((hs.continuousAt.comp hj).pow 2)
  · filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (near_unit hz)]
      with x hx hx'
    exact o.tile_limit hx hx'

end Lift

theorem result (e : Primitive X) (φ : A → X) (hφ : LipAt φ 1)
    (he : ∀ g : A, IsUnit g → ∃ p : X → X, Isometry p ∧
      (∀ f : ℂ → X, e.mass (p ∘ f) = e.mass f) ∧
      ∀ h : A, IsUnit h → p (φ h) = φ (g * h)) :
    ∃ s : Seminorm ℝ (ℂ →L[ℝ] A), ∀ f : ℂ → A, ∀ z,
      ContDiffAt ℝ 1 f z → f z = 1 →
      HasDensityAt (e.mass (φ ∘ f)) z (s (fderiv ℝ f z) ^ 2) := by
  let o : Base X A := ⟨e, φ, hφ, he⟩
  obtain ⟨E,_,_,_,p,h⟩ := o.exists_lift
  have H := p.result
  rw [h] at H
  exact H

end BSD.Ad.Orbit

end OAI.NumberTheory.BirchSwinnertonDyer
