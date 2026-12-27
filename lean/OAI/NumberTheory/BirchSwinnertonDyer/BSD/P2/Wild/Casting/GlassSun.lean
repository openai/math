module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Tint.Minus

/-!
# Apply the archimedean lemma to imaginary quadratic levels
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

open Sun
variable (w : IPlace F)

def color : Bool → F.G
  | false => 1
  | true => w.conjOver ℚ

def slice (i : Bool) (t : ℝ) : F.Time := ⟨t,color w i⟩

lemma embed (i) : MeasurableEmbedding (slice w i) :=
  (isClosedEmbedding_slice _).measurableEmbedding

lemma good (i) {s} (hs : IsCompact s) (hne : 0 ∉ s) : Good (slice w i '' s) := by
  apply (box_good hs hne).mono (hs.image (isClosedEmbedding_slice _).continuous)
  rintro _ ⟨t,ht,rfl⟩
  exact ht

lemma mul_slice (i j) (t u : ℝ) :
    slice w i t * slice w j u = slice w (i ^^ j) (t+u) := by
  refine TimeType.ext rfl ?_
  cases i <;> cases j <;> simp [slice,color,← sq,IPlace.conjOver_sq]

lemma gamma_slice (i s) : gamma F (.infinite w) (slice w i '' s) = ideal i s := by
  rw [gamma_infinite_apply,ideal,withDensity_apply']
  have e (g : F.G) :
      {t | (⟨t,g⟩ : F.Time) ∈ slice w i '' s} = {t | t ∈ s ∧ color w i = g} := by
    ext; simp [slice]
  rw [e,e]
  cases i <;> simp [rate,color,conj_distinct,(conj_distinct w).symm]

def bit (C : Casting) (ω : Sample) (i : Bool) : Measure ℝ :=
  Measure.comap (slice w i) (C.xi F ω)

lemma bit_apply (i s) : bit w C ω i s = C.xi F ω (slice w i '' s) :=
  (embed w i).comap_apply _ _

lemma scaled {s} (hs : MeasurableSet s) (i c) :
    Scaled s i (bit w C ω i) c ↔
    Agree (C.xi F ω) (ENNReal.ofReal c • gamma F (.infinite w)) (slice w i '' s) := by
  rw [Scaled,← Measure.restrict_smul,← Agree]
  constructor
  · intro h
    apply Agree.ext ((embed w i).measurableSet_image' hs)
    intro x _ sub
    obtain ⟨y,ys,rfl⟩ := subset_image_iff.mp sub
    rw [Measure.smul_apply,gamma_slice,← bit_apply]
    exact h.apply ys
  · intro h
    apply Agree.ext hs
    intro x _ sub
    rw [bit_apply, h.apply (image_mono sub), Measure.smul_apply,gamma_slice]
    rfl

lemma comp_bit (S : C.Scene ω) : Sun.Compose (bit w C ω) := by
  intro i j a b c d ab cd n m p dis
  rw [bit_apply,bit_apply,bit_apply]
  have e : (slice w i '' Icc a b) * (slice w j '' Icc c d) =
      slice w (i ^^ j) '' Icc (a+c) (b+d) := by
    rw [← Icc_add_Icc ab cd]
    symm
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,mul_slice ..⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,(mul_slice ..).symm⟩
  rw [← e]
  refine S.composes F _ _ _ (good w _ isCompact_Icc n) (good w _ isCompact_Icc m)
    (e.symm ▸ good w _ isCompact_Icc p) ?_ (Real.exp_pos _) ?_
  · rw [e]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have : y = x := congrArg TimeType.t eq
    subst y
    exact Set.disjoint_left.mp dis hx hy
  · rintro _ ⟨x,hx,rfl⟩
    exact Real.exp_le_exp.mpr hx.1

def morning (h : C.Law) (g : Glass (.infinite w)) : Tint C.P where
  clean := clean
  clean_meas := clean_meas
  clean_pos := sdiff_subset
  clean_full := clean_full
  clean_near := clean_near
  μ := bit w C
  loc ω i := by
    constructor
    · intro s hs n
      rw [bit_apply]
      exact C.xi_finite ω (good w _ hs n)
    · rw [bit_apply,image_singleton]
      by_cases e : slice w i 0 = 1
      · rw [e,C.xi_one]; simp
      exact C.xi_finite ω (Good.singleton e)
  meas i s hs := by
    simp_rw [bit_apply]
    exact (C.xi F).measurable_coe ((embed w i).measurableSet_image' hs)
  finite i s hs n := by
    have b := good w i hs n
    simp_rw [bit_apply]
    rw [C.lintegral_xi _ b.1.measurableSet]
    exact (gammaTotal_lt_top F b.1 b.2).ne
  mean i s hs sub := by
    simp_rw [bit_apply]
    rw [C.lintegral_xi _ ((embed w i).measurableSet_image' hs), g.total.apply, gamma_slice]
    rintro _ ⟨x,hx,rfl⟩
    exact sub hx
  comp := h.scene.mono fun _ S => comp_bit w S
  reflect := by
    filter_upwards [h.scene] with ω S c
    rw [scaled w clean_meas, scaled w clean_meas.neg]
    intro e
    apply ((S.inverts F).flip (.gamma_smul _ _)
      ((embed w false).measurableSet_image' clean_meas) e).mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,hx,TimeType.ext rfl (inv_one.symm)⟩

public theorem Law.sun (h : C.Law) (g : Glass (.infinite w)) : C.Clears (.infinite w) := by
  obtain ⟨c,hc,s⟩ := (morning w h g).colors
  use c,hc
  filter_upwards [s] with ω hω
  apply (Agree.iUnion (fun i => (scaled w clean_meas i _).mp (hω i))).mono
  intro x hx
  rcases g.pair (conj_distinct w) x.g with e|e
  · exact mem_iUnion.mpr ⟨false,x.t,hx,TimeType.ext rfl e.symm⟩
  · exact mem_iUnion.mpr ⟨true,x.t,hx,TimeType.ext rfl e.symm⟩

public theorem detect_arch : Detect (.infinite w) := by
  obtain ⟨δ,pos,sub⟩ := clean_near
  obtain ⟨a,b,hab,ab⟩ : ∃ a b, a < b ∧ Icc a b ⊆ Ioo 0 δ :=
    ⟨δ/3,δ/2,by linarith,fun _ hx => by constructor <;> linarith [hx.1,hx.2]⟩
  use Icc a b, isCompact_Icc, ab.trans sub
  intro z
  have ze : ideal true (Icc a b) = 0 := by
    rw [← gamma_slice w]
    refine measure_mono_null ?_ z
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx,conj_distinct w⟩
  rw [ideal,rate,withDensity_apply _ measurableSet_Icc] at ze
  refine (pos_iff_ne_zero.mp ((setLIntegral_pos_iff
    continuous_conjDensity.measurable.ennreal_ofReal).mpr ?_)) ze
  rw [inter_eq_self_of_subset_right]
  · simpa
  · exact fun x _ => (ENNReal.ofReal_pos.mpr (conjDensity_pos x)).ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
