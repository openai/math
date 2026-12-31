module

public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.FaceValue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Subfield
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Upper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.RootDiscrMono
import OAI.NumberTheory.Langlands.FinPlace.Different
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateRow
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight

/-!
# The grouped price, arbitrary subfield

We use the different method (`price:different`) within the main price
method (pairing), via the overlap term of the exact price. For arbitrary
subfield we give the inequality, not asserting a particular exact value
in terms of the smaller field.

We also record here the singleton-band price in various normalizations
(`band_fee`).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real Filter _root_.NumberField _root_.MeasureTheory

section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private def loadDisc (v : FinPlace K) : ℝ :=
  logPrime v.p * ((absDiffExp v.Comp : ℝ) / v.absRamIdx)

private lemma lp_pos (p : Nat.Primes) : 0 < logPrime p :=
  log_pos (by exact_mod_cast p.property.one_lt)

private lemma loadDisc_nonneg (v : FinPlace K) : 0 ≤ loadDisc v :=
  mul_nonneg (lp_pos _).le (by positivity)

public lemma exists_carrying (K : Type) [Field K] [NumberField K] :
    ∃ s : Finset (FinPlace K), ∀ v ∉ s, absDiffExp v.Comp = 0 := by
  have h : {v : FinPlace K | absDiffExp v.Comp ≠ 0}.Finite :=
    FinPlace.eventually_absDiffExp K
  exact ⟨h.toFinset, by simp⟩

private lemma loadDisc_total (s : Finset (FinPlace K))
    (hs : ∀ v ∉ s, absDiffExp v.Comp = 0) :
    ∑ v ∈ s, v.toPlace.weight * loadDisc v = log (rootDiscr K) := by
  have hp : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  rw [rootDiscr_def, Int.cast_abs, log_rpow hp, FinPlace.log_discr,
    finsum_eq_sum_of_support_subset _ (s := s), Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    unfold loadDisc logPrime
    rw [show v.toPlace.weight = (absDegree v.Comp : ℝ) / Module.finrank ℚ K from rfl,
      v.absDegree_comp, v.q_eq, Nat.cast_pow, log_pow, Nat.cast_mul]
    have : 0 < (v.absRamIdx : ℝ) := by exact_mod_cast v.absRamIdx_pos
    field_simp
  · intro v hv
    by_contra hn
    exact hv (by simp [hs v hn])

section

variable [Algebra L K] [IsGalois ℚ K]

private lemma loadDisc_relative (v : FinPlace K) :
    ∑ g : Gal(K/L), v.contact (g.restrictScalars ℚ) =
      loadDisc v - loadDisc (v.restrict (algebraMap L K)) := by
  have := IsGalois.tower_top_of_isGalois ℚ L K
  have := localContactSum
  unfold loadDisc
  rw [v.p_restrict, ← mul_sub, ← v.sum_inertiaNum_sub _ rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  exact (mul_div_cancel₀ _ (lp_pos v.p).ne').symm

public lemma contact_discr_relative (s : Finset (FinPlace K))
    (hs : ∀ v ∉ s, absDiffExp v.Comp = 0) :
    ∑ v ∈ s, v.toPlace.weight * ∑ g : Gal(K/L), v.contact (g.restrictScalars ℚ) =
      log (rootDiscr K) - log (rootDiscr L) := by
  classical
  simp_rw [loadDisc_relative, mul_sub]
  rw [Finset.sum_sub_distrib, loadDisc_total s hs]
  congr 1
  obtain ⟨t, ht⟩ := exists_carrying L
  let f (v : FinPlace K) := v.restrict (algebraMap L K)
  let u := t ∪ s.image f
  rw [← loadDisc_total u (fun w hw ↦ ht w (fun h ↦ hw (Finset.mem_union_left _ h))),
    ← Finset.sum_fiberwise_of_maps_to (s := s) (t := u) (g := f) (fun v hv ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))]

  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [← w.sum_weight_over (algebraMap L K), Finset.sum_mul]
  refine (Finset.sum_subset (s₂ := w.over (algebraMap L K)) ?_ ?_).trans
    (Finset.sum_congr rfl (fun v hv ↦ by rw [(FinPlace.mem_over ..).mp hv]))
  · exact fun v hv ↦ (FinPlace.mem_over ..).mpr (Finset.mem_filter.mp hv).2
  · intro v hv hn
    have hout : v ∉ s := fun h ↦ hn (Finset.mem_filter.mpr ⟨h, (FinPlace.mem_over ..).mp hv⟩)
    have hv0 : loadDisc v = 0 := by simp [loadDisc, hs v hout]
    rw [show loadDisc (f v) = 0 from le_antisymm (le_trans ?_ hv0.le) (loadDisc_nonneg _),
      mul_zero]
    rw [← sub_nonneg, ← loadDisc_relative]
    exact Finset.sum_nonneg (fun _ _ ↦ v.contact_nonneg _)

end

end

variable {K : GField} {L : LField} (l : L ≤ K.toLField) {b : ℝ}

private lemma point_lower (B : Box b) (A : Set K.G) (hA : ∃ t, A = fieldLabel l ⁻¹' t)
    (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, absDiffExp v.Comp = 0) :
    let f := B.colored A
    ∀ x, (log (rootDiscr K) - log (rootDiscr L)) * (B.age * (f x * exp x.1.toAdd)) ≤
      ∑ v ∈ s, v.toPlace.weight * (f x * potential v f x) := by
  classical
  intro f x
  let : Algebra L K := (poolMap (LField.incl l) x.2).toAlgebra
  rw [← contact_discr_relative s hs, Finset.sum_mul]
  refine Finset.sum_le_sum (fun v _ ↦ ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ v.toPlace.weight_pos.le
  rw [show B.age * (f x * exp x.1.toAdd) = f x * (f x * exp x.1.toAdd) by
    dsimp [f]
    rw [Box.bar_apply]
    split <;> simp]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (f.nonneg x)
  let y (g : Gal(K/L)) := x * hop v (0, g.restrictScalars ℚ)
  have hy : Function.Injective y :=
    fun _ _ h ↦ AlgEquiv.restrictScalars_injective ℚ (congrArg Prod.snd (mul_left_cancel h))

  calc
    _ = ∑ z ∈ Finset.univ.image y, f z * contact v x z := by
      rw [Finset.sum_mul, Finset.sum_image hy.injOn]
      refine Finset.sum_congr rfl (fun g _ ↦ ?_)
      have hlabel : fieldLabel l (y g).2 = fieldLabel l x.2 := by
        ext a
        exact congrArg K.emb (g.symm.commutes a)
      have htime : (y g).1 = x.1 := by simp [y, hop]
      have hf : f (y g) = f x := by
        obtain ⟨t, rfl⟩ := hA
        dsimp [f]
        rw [Box.bar_apply, Box.bar_apply]
        simp [htime, hlabel]
      rw [hf, contact_hop, coeff_contact]
      ring
    _ ≤ _ := (hasSum_potential v x f).summable.sum_le_tsum _
      (fun z _ ↦ mul_nonneg (f.nonneg z) (contact_nonneg ..))

public lemma summable_weight_overlap {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    {f : Profile Gal(F/ℚ)} (hf : TrackGood f) :
    Summable (fun v : FinPlace F ↦ v.toPlace.weight * overlap v f f) := by
  simp_rw [← echo_overlaps]
  exact summable_weight_rowSum (fun g ↦ (weil_echo hf g).hasCompactSupport)

private lemma overlap_lower (B : Box b) (A : Set K.G) (hA : ∃ t, A = fieldLabel l ⁻¹' t) :
    let f := B.colored A
    (log (rootDiscr K) - log (rootDiscr L)) * (B.age * f.moment) ≤
      ∑' v : FinPlace K, v.toPlace.weight * overlap v f f := by
  intro f
  have hf : f.Step := Profile.step_bar ..
  obtain ⟨s, hs⟩ := exists_carrying K
  refine le_trans ?_ ((summable_weight_overlap hf.trackGood).sum_le_tsum s (fun v _ ↦
    mul_nonneg v.toPlace.weight_pos.le (overlap_nonneg ..)))
  rw [Profile.moment_eq_mass_weight, Profile.mass]
  simp_rw [overlap_integral, ← integral_const_mul]
  have hi (v : FinPlace K) := (integrable_overlap v f f).const_mul v.toPlace.weight
  rw [← integral_finsetSum _ (fun v _ ↦ hi v)]
  refine integral_mono (((f.weight 1).integrable.const_mul _).const_mul _)
    (integrable_finsetSum _ (fun v _ ↦ hi v)) (fun x ↦ ?_)
  dsimp
  simpa [mul_comm (exp _)] using point_lower l B A hA s hs x

/-- Same as `rate`, without normality requirement. -/
@[expose] public def subfieldRate (F : LField) (ℓ : ℝ) : ℝ :=
  log (rootDiscr F) / 2 + 100 * log (2 / ℓ)

public lemma subfieldRate_nonneg (F : LField) {ℓ : ℝ} (hl : 0 < ℓ) (hs : ℓ ≤ 1) :
    0 ≤ subfieldRate F ℓ :=
  add_nonneg (div_nonneg (log_nonneg (one_le_rootDiscr F)) (by norm_num))
    (mul_nonneg (by norm_num) (log_nonneg ((le_div_iff₀ hl).mpr (by linarith))))

public lemma ArchPrice.intercept_subfield (h : ArchPrice K)
    (B : Box b) (hl : B.band.len ≤ 1) (A : Set K.G) (hA : ∃ t, A = fieldLabel l ⁻¹' t) :
    intercept K (B.colored A) ≤
      (B.colored A).moment * (B.age * subfieldRate L B.band.len) := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  have upper := archCost_colored_le hc A B.band.lo B.band.len_pos B.pos.le
  rw [show B.band.lo + B.band.len = B.band.hi by simp [FBand.len]] at upper
  have hs : (B.colored A).Step := Profile.step_bar ..

  set f := B.colored A
  calc
    _ = archCost K σ.symm f - _ := eq_sub_of_add_eq (h.arch hc hs.trackGood)
    _ ≤ f.moment * B.age * subfieldRate K.toLField B.band.len -
        ((log (rootDiscr K) - log (rootDiscr L)) * (B.age * f.moment)) / 2 :=
      sub_le_sub (upper.trans (mul_le_mul_of_nonneg_left (bandRate_upper K B.band.len_pos hl)
        (mul_nonneg f.moment_nonneg B.pos.le)))
        (div_le_div_of_nonneg_right (overlap_lower l B A hA) (by norm_num))
    _ = _ := by unfold subfieldRate; ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open Price

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {K : GField} {L : LField} {b : ℝ}

/-- Grouping estimate, all real widths, arbitrary subfield of K. -/
theorem Invoiced.nonnormal (h : M.Invoiced) (m : o.Axes)
    (B : Box b) (hl : B.band.len ≤ 1) (l : L ≤ K.toLField)
    (A : Set K.G) (hA : ∃ t, A = fieldLabel l ⁻¹' t) (w : ℝ) :
    faceValue m (B.colored A) w ≤
      m.ρ * A.ncard * B.moment * (w + B.age * subfieldRate L B.band.len) := by
  rw [← faceValue_slope, mul_assoc, mul_add (B.colored A).moment, faceValue, mul_comm w]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact (h.arch K).intercept_subfield l B hl A hA)
    (m.r_nonneg _)

lemma Invoiced.nonnormal_image (h : M.Invoiced) (m : o.Axes)
    (B : Box b) (hl : B.band.len ≤ 1) (l : L ≤ K.toLField)
    (A : Set K.G) (hA : ∃ t, A = fieldLabel l ⁻¹' t) (W : o.Width) :
    M.h (M.slot K m W (B.colored A)) ≤
      ((m.ρ * A.ncard * B.moment * (W.w + B.age * subfieldRate L B.band.len) : ℝ) : EReal) := by
  have hs : (B.colored A).Step := Profile.step_bar ..

  rcases lt_or_ge (B.colored A).mass W.w with hw|hw
  · rw [h.wide _ _ _ hs hw, EReal.coe_le_coe_iff]
    exact h.nonnormal m B hl l A hA _
  · rw [h.full _ _ _ _ hs hw, ← faceValue_slope, EReal.coe_nonneg]
    exact mul_nonneg (mul_nonneg (m.r_nonneg _) (Profile.moment_nonneg _))
      (add_nonneg W.nonneg (mul_nonneg B.pos.le (subfieldRate_nonneg L B.band.len_pos hl)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real First

/-- Exact fee for the singleton band (in `price` normalized to a tape of
rank `c * w`). Allows simultaneous use at `c=1` (normalized height)
and `c=F.d` (full interval height in the introduction). -/
theorem band_fee [ArchPriceTheory] {F : GField} (b : Bin F)
    {c w : ℝ} (hc : 0 < c) (hw : b.h * log 2 < w)
    (hspec : 0 < c * w → IsSpectrum (ramPrimes F) (frobLaw F)) :
    let f := Profile.colored (b.x - log c) (b.y - log c) {b.g} (c * b.h)
    f.mass < c * w ∧
    f.mass = c / F.d * b.μ ∧
    price F (c * w) f =
      ((c / F.d * b.ω * (w + b.h * bandRate F b.ℓ) : ℝ) : EReal) := by
  let B : Bin F := {
    x := b.x - log c
    y := b.y - log c
    g := b.g
    h := c * b.h
    xy := sub_lt_sub_right b.xy _
    narrow := by simpa using b.narrow
    h_pos := mul_pos hc b.h_pos }
  have len : B.ℓ = b.ℓ := by simp [B, Bin.ℓ]
  have mass : B.μ = c * b.μ := by rw [Bin.μ, len, Bin.μ, ← mul_assoc]
  have mom : B.ω = b.ω := by
    simp only [Bin.ω, Bin.ν, B, exp_sub, exp_log hc]
    field_simp

  have hd : (1 : ℝ) ≤ F.d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd' : (0 : ℝ) < F.d := zero_lt_one.trans_le hd
  have short : b.ℓ ≤ log 2 := b.narrow.trans (by linarith [log_two_gt_d9])
  have fit : B.profile.mass < c * w := calc
    _ ≤ F.d * B.profile.mass := le_mul_of_one_le_left B.profile.mass_nonneg hd
    _ < _ := by
      rw [B.mass, mass]
      exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left short b.h_pos.le).trans_lt hw) hc
  refine ⟨fit, ?_, ?_⟩
  · change B.profile.mass = _
    field_simp
    rw [mul_comm]
    exact B.mass.trans mass
  · have ha := ArchPriceTheory.formula F (hspec (B.profile.mass_nonneg.trans_lt fit))
    have band : intercept F B.profile = B.profile.moment * (c * b.h) * bandRate F B.ℓ := by
      simpa only [Bin.profile, Bin.ℓ, add_sub_cancel] using
        ha.band B.x _ _ B.g B.ℓ_pos (len.trans_le short) B.h_pos.le
    change price F (c * w) B.profile = _
    rw [price_eq _ B.profile (ha.finite B.step.trackGood), band, len, ← mom, ← B.moment]
    congr 1
    field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open MeasureTheory.Langlands

open Mixed Price

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {F K : GField} {L : ℝ}

/-- In the Galois-subfield case, exact formula on wide tapes.
Compare lines 1407–1411. -/
public theorem Invoiced.one_pool (h : M.Invoiced) (hv : M.Slots) (m : o.Axes)
    (B : Box L) (hl : B.band.len ≤ Real.log 2) (hFK : F ≤ K)
    (A : Set K.G) (ha : ∃ g, A = (GField.res hFK) ⁻¹' {g})
    (W : o.Width) (hw : B.age * Real.log 2 < W.w) :
    M.h (M.slot K m W (B.colored A)) =
      ((m.ρ * A.ncard * B.moment * (W.w + B.age * bandRate F B.band.len) : ℝ) : EReal) := by
  obtain ⟨g, hr⟩ := ha
  let f := B.colored {g}
  have hs : f.Step := Profile.step_bar ..
  have fit : f.mass < W.w :=
    calc
      _ = B.mass * (haarProb F.G).real {g} := B.mass_bar _
      _ ≤ B.mass := mul_le_of_le_one_right B.mass_pos.le MeasureTheory.measureReal_le_one
      _ < _ := (mul_le_mul_of_nonneg_left hl B.pos.le).trans_lt hw
  have eq : B.colored A = refineSlot hFK f := by
    ext z
    rw [hr, refineSlot_apply, Box.bar_apply]
    dsimp [f]
    rw [Box.bar_apply]
    rfl
  have band : intercept F f = f.moment * B.age * bandRate F B.band.len := by
    simpa only [FBand.len, add_sub_cancel] using!
      (h.arch F).band B.band.lo _ _ g B.band.len_pos hl B.pos.le
  obtain ⟨a⟩ := hv.amp hFK
  rw [← faceValue_slope, eq, a.height hs, refineSlot_moment, a.r_eq,
    h.height F m W f hs fit, band, ← EReal.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
