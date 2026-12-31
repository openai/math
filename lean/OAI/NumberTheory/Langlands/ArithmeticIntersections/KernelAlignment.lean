module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasHeightLaw.HeightLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Lower

/-!
# Transfer out from a reference width

Given an affine height law (e.g., in an epoch stage) and an actual
kernel source agreeing at a reference width, identify the actual
heights at *all* widths above mass.

* For mass below width use covariance of the actual heights, obtained by the
  kernel theorem (capacity and its recovery limit). For this first
  pass it suffices to handle lower semicontinuous profiles.
* Extend by Jordan recovery on both sides.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open TimeGroup Filter
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

lemma Semienergy.dilate {E : (TimeGroup G → ℝ) → ℝ≥0∞} (he : Semienergy E)
    (c : ℝ≥0) (w : ℝ) (f : Profile G) :
    energyHeight E (c * w) (c • f) = (c : ℝ≥0∞) ^ 2 * energyHeight E w f := by
  rw [energyHeight, energyHeight, Profile.mass_smul, Profile.moment_smul,
    Profile.signal_smul, he.profile_smul, mul_add, ← mul_sub, mul_mul_mul_comm,
    ← sq, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

lemma viaLower_le {w : ℝ} {h k : Profile G → ℝ≥0∞}
    (hl : LowerSemicontinuous h) (kl : LowerSemicontinuous k)
    (recov : JordanRecoverable w k)
    (agree : ∀ f : Profile G, LowerSemicontinuous f → f.mass < w → h f ≤ k f)
    {f : Profile G} (hw : f.mass < w) : h f ≤ k f := by
  by_contra! hf
  obtain ⟨B, p, -, -, j, t, g, -⟩ := recov f hw (hf.trans_le le_top).ne
  obtain ⟨a, ka, ha⟩ := exists_between hf
  -- Find a separating Jordan profile; then take its lower envelope.
  obtain ⟨n, hn, kn, m⟩ := ((t.eventually (hl f a ha)).and ((g.eventually (gt_mem_nhds ka)).and
    (((Profile.continuous_mass.tendsto _).comp t).eventually (gt_mem_nhds hw)))).exists
  have eq : 𝓝 (p n).lower = 𝓝 (p n) := Inseparable.nhds_eq
    (Metric.inseparable_iff.mpr ((Profile.dist_eq_zero_iff ..).mpr (j n).lower_ae_eq))
  have h₁ := hl _ a hn
  rw [← eq] at h₁
  have h₂ := agree _ (p n).lowerSemicontinuous_lower
    ((Profile.mass_le_mass (p n).lower_le).trans_lt m)
  have k₁ := kl _ a (h₁.self_of_nhds.trans_le h₂)
  rw [eq] at k₁
  exact k₁.self_of_nhds.not_ge kn.le

lemma viaLower_eq {w : ℝ} {h k : Profile G → ℝ≥0∞}
    (hl : LowerSemicontinuous h) (kl : LowerSemicontinuous k)
    (hr : JordanRecoverable w h) (kr : JordanRecoverable w k)
    (agree : ∀ f : Profile G, LowerSemicontinuous f → f.mass < w → h f = k f)
    {f : Profile G} (hw : f.mass < w) : h f = k f :=
  le_antisymm (viaLower_le hl kl kr (fun _ a b => (agree _ a b).le) hw)
    (viaLower_le kl hl hr (fun _ a b => (agree _ a b).ge) hw)

namespace KernelSource.Good

variable [T2Space G] [SecondCountableTopology G]
variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R}
  {s : Sample P G} {m : ℝ} {k l : KernelSource R G}
variable [KernelAPI] [RecoveryTheory.{0}]

omit [T2Space G] [SecondCountableTopology G] [R.Ambient] [KernelAPI] [RecoveryTheory] in
lemma addition (hk : k.Good s m)
    {w : ℝ} {f g : Profile G} (hf : (f ⊔ g).mass < w) :
    k.height w (f ⊔ g) + k.height w (f ⊓ g) ≤ k.height w f + k.height w g := by
  have hw := (f ⊔ g).mass_nonneg.trans hf.le
  have hn := hk.source.neutral hw
  have neg (a b : ℝ≥0∞) : -(↑(a + b) : EReal) = -(a : EReal) + -(b : EReal) := by
    rw [EReal.coe_ennreal_add]
    exact EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
      (.inr (EReal.coe_ennreal_ne_bot _))
  rw [← ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hk.source.mult_pos).ne' ENNReal.ofReal_ne_top,
    mul_add, mul_add, hk.mult_height hw, hk.mult_height hw, hk.mult_height hw, hk.mult_height hw,
    ← EReal.coe_ennreal_le_coe_ennreal_iff, ← EReal.neg_le_neg_iff, neg, neg]
  simp only [hn.neg_height, hk.ker_sup hw, hk.ker_inf hf.le]
  exact ((k.T w).d_add_d_le ..).trans (add_comm ..).le

lemma recover_through_kernel (hk : k.Good s m) (w : ℝ) :
    JordanRecoverable w (k.height w) := by
  have hp : Tendsto (fun z : TimeGroup G => (scale z).toNNReal) (𝓝 1) (𝓝 1) := by
    have h : Continuous (fun z : TimeGroup G => (scale z).toNNReal) := by fun_prop
    simpa using h.tendsto 1
  exact RecoveryTheory.of_right_covariant hp (hk.lsc_height w)
    (fun _ _ => hk.addition) (fun f _ z => hk.regular.height_right f z w)

omit [RecoveryTheory] in
lemma from_anchor (hk : k.Good s m) {h : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw h E)
    {u : ℝ} (hu : 0 < u) (anchor : k.height u = h u)
    {w} {f : Profile G} (lsc : LowerSemicontinuous f) (hw : f.mass < w) :
    k.height w f = h w f := by
  -- Scale the requested match to the anchor width.
  have pos := f.mass_nonneg.trans_lt hw
  let c : ℝ≥0 := ⟨u/w, (div_pos hu pos).le⟩
  have cp : (0 : ℝ) < c := div_pos hu pos
  have cw : (c : ℝ) * w = u := div_mul_cancel₀ _ pos.ne'
  have cg : (c • f).mass < (c : ℝ) * w := by
    rw [Profile.mass_smul]
    exact mul_lt_mul_of_pos_left hw cp
  have cn : c ≠ 0 := NNReal.coe_pos.mp cp |>.ne'
  rw [← ENNReal.mul_right_inj (a := (c : ℝ≥0∞) ^ 2) (by simp [cn]) (by finiteness),
    ← hk.regular.height_smul lsc c w, cw, anchor, ← cw,
    law.affine _ _ cg, law.affine _ _ hw, law.semienergy.dilate]

/-- One price identification suffices to transfer the affine law. -/
public theorem align_law (hk : k.Good s m) {h : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw h E)
    {u : ℝ} (hu : 0 < u) (anchor : k.height u = h u) :
    HasHeightLaw k.height E := by
  refine ⟨hk.lsc_height, hk.recover_through_kernel, fun f w hw => ?_,
    law.semienergy, law.isEnergy⟩
  rw [← law.affine f w hw]
  exact viaLower_eq (hk.lsc_height w) (law.lsc w) (hk.recover_through_kernel w)
    (law.recover w) (fun _ => hk.from_anchor law hu anchor) hw

public theorem align_pair (hk : k.Good s m) (hl : l.Good s m) :
    k.height = l.height := by
  funext w f
  rcases lt_or_ge f.mass w with hw|hw
  · exact viaLower_eq (hk.lsc_height w) (hl.lsc_height w)
      (hk.recover_through_kernel w) (hl.recover_through_kernel w)
      (fun _ hf _ => (hk.pair hl).height_eq hf w) hw
  · rw [hk.height_eq_zero_of_le_mass hw, hl.height_eq_zero_of_le_mass hw]

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
