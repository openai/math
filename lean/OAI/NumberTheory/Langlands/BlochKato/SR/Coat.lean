module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Score.Kernel
public import OAI.Analysis.Langlands.Age.Mask
import OAI.NumberTheory.Langlands.BlochKato.SR.Clockwork
import OAI.NumberTheory.Langlands.BlochKato.SR.Dive

/-! # Thin pulses of all colors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands
open Age _root_.MeasureTheory TimeGroup Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

lemma thick_convolve {f g : Age R.G} (cf : f.Compact) (cg : g.Compact) (z) :
    u z * f.convolve g z =
      ∫ y, (u y * f y) * (u (y⁻¹ * z) * g (y⁻¹ * z)) ∂kappa R.G := by
  rw [convolve_apply cf cg, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have e : u z = u y * u (y⁻¹ * z) := by rw [← u_mul, mul_inv_cancel_left]
  dsimp
  rw [e]
  ring

lemma vertical_convolve {f g : Age R.G} (cf : f.Compact) (cg : g.Compact) :
    V (f.convolve g) = V f * V g := by
  let F y := u y * f y
  let G y := u y * g y
  let μ := kappa R.G
  have iF : Integrable F μ := f.integrable_u
  have iG : Integrable G μ := g.integrable_u
  rw [V_def]
  simp_rw [thick_convolve cf cg]
  change (∫ z, ∫ y, F y * G (y⁻¹ * z) ∂μ ∂μ) = _
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, integral_mul_left_eq_self, integral_mul_const]
    rfl
  · have mf : Measurable F := Age.continuous_u.measurable.mul f.measurable
    have mg : Measurable G := Age.continuous_u.measurable.mul g.measurable
    refine (integrable_prod_iff' ((mf.comp measurable_snd).mul
      (mg.comp (measurable_snd.inv.mul measurable_fst))).aestronglyMeasurable).mpr ?_
    constructor
    · exact Eventually.of_forall fun y =>
        (iG.comp_mul_left y⁻¹).const_mul (F y)
    · have e (y) : (∫ z, ‖G (y⁻¹ * z)‖ ∂μ) = ∫ z, ‖G z‖ ∂μ :=
        integral_mul_left_eq_self (fun z => ‖G z‖) y⁻¹
      change Integrable (fun y => ∫ z, ‖F y * G (y⁻¹ * z)‖ ∂μ) μ
      simp_rw [norm_mul, integral_const_mul, e]
      exact iF.norm.mul_const _

namespace Spectrum

variable (R)

/-- Finite set of colors used. -/
def Color : Type := Set.range R.paint

lemma paint_open (S : Set R.Pigment) : IsOpen (R.paint ⁻¹' S) := by
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ⟨_, ?_, R.color y, rfl⟩
  exact fun x hx => show R.paint x ∈ S from (show R.paint x = R.paint y from hx) ▸ hy

noncomputable instance : Fintype R.Color := by
  letI : TopologicalSpace R.Pigment := ⊥
  letI : DiscreteTopology R.Pigment := ⟨rfl⟩
  have c : Continuous R.paint := continuous_def.mpr fun S _ => R.paint_open S
  exact (isCompact_range c).finite_of_discrete.fintype

def hueOf (x : R.G) : R.Color := ⟨R.paint x, Set.mem_range_self _⟩

instance : Nonempty R.Color := ⟨R.hueOf 1⟩

lemma paint_clopen (c : R.Color) : IsClopen {l | R.paint l = c.1} :=
  ⟨isOpen_compl_iff.mp (R.paint_open {c.1}ᶜ), R.paint_open {c.1}⟩

end Spectrum

namespace Coat
variable (R)

def ink : Age R.G := box (-1/2) (-1) 1

lemma ink_nn : 0 ≤ ink R := box_nonneg _ _ _

def bar (s : ℝ) := (ink R).cut (Set.Ioc (-s/2) (s/2))

def chip (s : ℝ) (c : R.Color) := (bar R s).mask (R.paint_clopen c)

lemma nn (s c) : 0 ≤ chip R s c :=
  mask_nonneg (cut_nonneg _ (ink_nn R)) _

lemma bar_scalar (s) : (bar R s).Scalar := by
  intro z
  simp [bar, cut_apply _ Set.ordConnected_Ioc, ink, box_apply]

lemma bar_spec {s} (hs : s ≤ 1) (z) :
    u z * bar R s z =
      (Set.Ioc (-s/2) (s/2)).indicator (fun _ => (1:ℝ)) z.1.toAdd := by
  rw [bar, cut_apply _ Set.ordConnected_Ioc]
  split
  next hz =>
    have hz' : z.1.toAdd ∈ Set.Ioc (-1) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [ink, box_apply, ite_eq_left hz', u, ← Real.exp_add, Set.indicator_of_mem hz]
    ring_nf
    simp
  next hz => rw [mul_zero, Set.indicator_of_notMem hz]

lemma volume {s} (hs : s ∈ Set.Icc (0:ℝ) 1) : V (bar R s) = s := by
  rw [V_def]
  simp_rw [bar_spec R hs.2]
  have p := pitch_preserving (G := R.G)
  let I := Set.Ioc (-s/2) (s/2)
  have mI : MeasurableSet I := measurableSet_Ioc
  have f : Measurable (I.indicator (fun _ => (1:ℝ))) := measurable_const.indicator mI
  rw [← integral_map p.measurable.aemeasurable f.aestronglyMeasurable,
    p.map_eq, integral_indicator mI, setIntegral_const]
  simp [I, Measure.real, show s / 2 - -s / 2 = s by ring, hs.1]

lemma total (s) : ∑ c, chip R s c = bar R s := by
  ext z
  rw [Age.sum_apply, Finset.sum_eq_single (R.hueOf z.2)]
  · rw [chip, mask_apply, Set.indicator_of_mem]; rfl
  · intro c _ ne
    rw [chip, mask_apply, Set.indicator_of_notMem]
    exact fun he => ne (Subtype.ext (Eq.symm he))
  · simp

lemma thick {s} (hs : s ≤ 1) (c z) : u z * chip R s c z ≤ 1 := by
  have le : chip R s c ≤ bar R s := mask_le (cut_nonneg _ (ink_nn R)) _
  refine le_trans (mul_le_mul_of_nonneg_left (le z) (u_pos z).le) ?_
  change u z * bar R s z ≤ 1
  rw [bar_spec R hs]
  exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)

lemma spot {s c z} (hz : chip R s c z ≠ 0) :
    |z.1.toAdd| ≤ s/2 ∧ R.paint z.2 = c.1 := by
  rw [chip, mask_apply, Set.indicator] at hz
  split at hz
  · rename_i h
    have m : z.1.toAdd ∈ Set.Ioc (-s/2) (s/2) :=
      of_not_not (fun e => hz ((ink R).cut_inPitch _ z e))
    exact ⟨abs_le.mpr ⟨by simpa only [neg_div] using m.1.le,m.2⟩, h⟩
  · contradiction

lemma compact (s c) : (chip R s c).Compact :=
  ⟨s/2, fun _ h => by_contradiction fun hz => h (abs_le.mp (spot R hz).1)⟩

lemma palette :
    ∃ C, 0 ≤ C ∧ ∀ s c, ‖R.M.vec (chip R s c)‖ ≤ C := by
  obtain ⟨U,hU,b⟩ := (ink R).regular.bound
  have bd (z) : |(ink R).sig z| ≤ U :=
    (b z).trans (mul_le_of_le_one_right hU
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  let f (p : ℝ × R.Color) := chip R p.1 p.2
  have low : ∀ p, |f p| ≤ ink R := by
    intro p
    rw [abs_of_nonneg (nn R _ _)]
    exact (mask_le (cut_nonneg _ (ink_nn R)) _).trans (cut_le _ (ink_nn R))
  obtain ⟨C,hC⟩ := drum_bound R f ⟨_, low⟩ (fun P => by
    obtain ⟨B,_,md⟩ := (ink R).regular.modulus P
    refine ⟨B + U*(2*|speed P|), fun p => ?_⟩
    unfold f chip
    rw [sig_mask]
    exact (modulus_cut _ _ md bd).indicator
      (bar R _).regular.integrable ((R.paint_clopen _).preimage continuous_snd))
  exact ⟨max C 0, le_max_right .., fun s c => le_max_of_le_left (hC (s,c))⟩

structure Band (s K : ℝ) where
  f : R.Color → Age R.G
  tile (c) : R.Tile (f c)
  disjoint (c d) : c ≠ d → ∀ z, f c z = 0 ∨ f d z = 0
  color (c) : R.PureColor (f c)
  pitch (c z) : f c z ≠ 0 → |z.1.toAdd| ≤ s
  thick (c z) : u z * f c z ≤ 1
  cost (c z) : |R.M.K (f c) z| ≤ K/s
  scalar : (∑ c, f c).Scalar
  volume : ∑ c, V (f c) = s

private lemma weave (s) (d) :
    (∑ c, (chip R s d).convolve (chip R s c)).Scalar := by
  have add (z) :
      (∑ c, (chip R s d).convolve (chip R s c)) z =
        ∫ y, chip R s d y * bar R s (y⁻¹ * z) ∂kappa R.G := by
    rw [Age.sum_apply]
    simp_rw [convolve_apply (compact R s d) (compact R s _)]
    rw [← integral_finsetSum]
    · simp only [← total R s, Age.sum_apply, Finset.mul_sum]
    · intro c _
      obtain ⟨_,bd⟩ := (chip R s c).bounded
      exact conv_integrable (chip R s d).integrable (chip R s c).measurable bd z
  intro z
  rw [add, add]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp
  rw [bar_scalar R s (y⁻¹*z), bar_scalar R s (y⁻¹*(z.1,1))]
  rfl

lemma band : ∃ K, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → Nonempty (Band R s K) := by
  obtain ⟨C,hC,bc⟩ := palette R
  let N := (Fintype.card R.Color : ℝ)
  have n : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N * (C*C), by positivity, fun s hs up => ?_⟩
  have tot : ∑ c, V (chip R s c) = s := by
    rw [← map_sum, total, volume R ⟨hs.le, up⟩]
  obtain ⟨d,_,mx⟩ := Finset.exists_max_image Finset.univ
    (fun c => V (chip R s c)) Finset.univ_nonempty
  let w := V (chip R s d)
  have sz : s ≤ N * w := calc
    _ = ∑ c, V (chip R s c) := tot.symm
    _ ≤ ∑ _ : R.Color, w := Finset.sum_le_sum mx
    _ = _ := by simp [N]
  have pw : 0 < w := pos_of_mul_pos_right (hs.trans_le sz) n.le
  let g c := (chip R s d).convolve (chip R s c)
  have tg (c) : R.Tile (g c) :=
    .convolve (compact ..) (compact ..) (nn R s d) (nn R s c)
  let f c := w⁻¹ • g c
  have sc : (∑ c, f c).Scalar := by
    unfold f
    rw [← Finset.smul_sum]
    intro z
    rw [Age.smul_apply, Age.smul_apply]
    exact congrArg (w⁻¹ * ·) (weave R s d z)
  have center {c z} (hz : f c z ≠ 0) :
      |z.1.toAdd| ≤ s ∧ R.paint z.2 = d.1 * c.1 := by
    obtain ⟨x,y,rfl,hx,hy⟩ := convolve_ne (compact R s d) (compact R s c)
      (right_ne_zero_of_mul hz)
    obtain ⟨ax,ex⟩ := spot R hx
    obtain ⟨ay,ey⟩ := spot R hy
    constructor
    · exact (abs_add_le x.1.toAdd y.1.toAdd).trans (by linarith)
    · rw [Prod.snd_mul, map_mul, ex, ey]
  have collapse (c : R.Color) (z : R.Time) (hz : R.paint z.2 = d.1*c.1) :
      (∑ i, f i) z = f c z := by
    rw [Age.sum_apply]
    apply Finset.sum_eq_single_of_mem c (Finset.mem_univ _)
    exact fun i _ ne => by_contradiction fun hi =>
      ne (Subtype.ext (mul_left_cancel ((center hi).2.symm.trans hz)))
  refine ⟨⟨f, fun c => (tg c).smul (by positivity), ?_, ?_,
    fun _ _ hz => (center hz).1, ?_, ?_, sc, ?_⟩⟩
  · intro c e ne z
    by_contra! h
    exact ne (Subtype.ext (mul_left_cancel ((center h.1).2.symm.trans (center h.2).2)))
  · intro c
    obtain ⟨x,hx⟩ := d.2
    obtain ⟨y,hy⟩ := c.2
    refine ⟨⟨x*y, ?_⟩, fun r a b ab => ?_⟩
    · rw [map_mul, hx, hy]
      exact fun _ h => by_contradiction fun hz => h (center hz).2
    · by_cases h : R.paint a = d.1*c.1
      · rw [← collapse c (r,a) h, ← collapse c (r,b) (ab.symm.trans h)]
        exact (sc _).trans (sc (r,b)).symm
      have ha : f c (r,a) = 0 := by_contradiction fun ha => h (center ha).2
      have hb : f c (r,b) = 0 := by_contradiction fun hb => h (ab.trans (center hb).2)
      exact ha.trans hb.symm
  · intro c z
    rw [Age.smul_apply, mul_left_comm, inv_mul_le_iff₀ pw, mul_one]
    rw [show w = _ from V_def (chip R s d), thick_convolve (compact ..) (compact ..)]
    apply integral_mono_of_nonneg _ (chip R s d).integrable_u
    · exact Eventually.of_forall fun y => mul_le_of_le_one_right
        (mul_nonneg (u_pos _).le (nn R s d y)) (thick R up _ _)
    · exact Eventually.of_forall fun y => mul_nonneg
        (mul_nonneg (u_pos _).le (nn R s d y)) (mul_nonneg (u_pos _).le (nn R s c _))
  · intro c z
    rw [(tg c).test.K_smul R.valid.toSound, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr pw), inv_mul_le_iff₀ pw, ← mul_div_assoc,
      le_div_iff₀ hs, mul_left_comm w, ← mul_assoc, mul_comm (N*w)]
    refine mul_le_mul ?_ sz hs.le (mul_nonneg hC hC)
    exact (R.valid.toSound.K_convolve_le (compact ..) (compact ..) z).trans
      (mul_le_mul (bc s d) (bc s c) (norm_nonneg _) hC)
  · refine Eq.trans (Finset.sum_congr (s₂ := Finset.univ) rfl (fun c _ => ?_)) tot
    rw [map_smul, smul_eq_mul, vertical_convolve (compact ..) (compact ..)]
    exact inv_mul_cancel_left₀ pw.ne' _

end Coat
end OAI.NumberTheory.Langlands.BlochKato.SR
