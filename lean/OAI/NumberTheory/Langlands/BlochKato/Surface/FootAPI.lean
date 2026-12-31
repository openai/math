module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Foot
public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps
public import OAI.NumberTheory.Langlands.PhaseUnfold

/-!
# Footprint API

Elementary laws for pulling ordinary readings and scalar footprints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands

open Set _root_.MeasureTheory Function

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G) {p : Nat.Primes} (z : PhasePair G p)

local notation "leg" => phaseLeg (B.phi p)

/-- A reading supported on only finitely many legs at z. -/
def FiniteLegs (f : TimeGroup G → ℝ) : Prop :=
  (support (fun n => f (leg n z))).Finite

variable {B z} {f g : TimeGroup G → ℝ} {s : ℝ}

theorem FiniteLegs.zero : B.FiniteLegs z 0 := by simp [FiniteLegs]

theorem FiniteLegs.of_vanish (hf : B.FiniteLegs z f)
    (h : ∀ n, f (leg n z) = 0 → g (leg n z) = 0) :
    B.FiniteLegs z g :=
  hf.subset (fun n => mt (h n))

theorem FiniteLegs.mul_left (hf : B.FiniteLegs z f) (g : TimeGroup G → ℝ) :
    B.FiniteLegs z (g * f) :=
  hf.of_vanish (by intro n hn; simp [hn])

theorem FiniteLegs.add (hf : B.FiniteLegs z f) (hg : B.FiniteLegs z g) :
    B.FiniteLegs z (f + g) :=
  (hf.union hg).subset (support_add ..)

theorem FiniteLegs.neg (hf : B.FiniteLegs z f) : B.FiniteLegs z (-f) :=
  hf.of_vanish (by intro n hn; simp [hn])

theorem FiniteLegs.sub (hf : B.FiniteLegs z f) (hg : B.FiniteLegs z g) :
    B.FiniteLegs z (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem FiniteLegs.smul (hf : B.FiniteLegs z f) (c : ℝ) : B.FiniteLegs z (c • f) :=
  hf.of_vanish (by intro n hn; simp [hn])

variable (B z)

/-- A reading supported in a compact pitch range misses all but
finitely many legs, uniformly in the phase pair. -/
theorem exists_finset_of_inPitch {a b : ℝ}
    (hf : ∀ y, y.1.toAdd ∉ Icc a b → f y = 0) :
    ∃ t : Finset ℤ, ∀ z : PhasePair G p, ∀ n ∉ t, f (leg n z) = 0 :=
  ⟨(finite_phaseLeg p (B.phi p) a b).toFinset,
    fun z _ hn => hf _ (fun h => hn (Finite.mem_toFinset _ |>.mpr ⟨z,h⟩))⟩

theorem finiteLegs_of_inPitch {a b : ℝ}
    (hf : ∀ y, y.1.toAdd ∉ Icc a b → f y = 0) :
    B.FiniteLegs z f := by
  obtain ⟨t,ht⟩ := B.exists_finset_of_inPitch (p := p) hf
  exact t.finite_toSet.subset fun n h => by_contra fun hn => h (ht z n hn)

theorem finiteLegs_of_compact {f : Age G} (hf : f.Compact) : B.FiniteLegs z f := by
  obtain ⟨_,h⟩ := hf
  exact B.finiteLegs_of_inPitch z h

variable (s)

theorem rayPull_eq_sum (h v) {t : Finset ℤ} (ht : ∀ n ∉ t, f (leg n z) = 0) :
    B.rayPull z s h v f =
      h z.1 + s * v z.2 + ∑ n ∈ t, rayFactor s (leg n z) * f (leg n z) := by
  unfold rayPull
  rw [finsum_eq_sum_of_support_subset]
  exact fun n hn => by_contra fun hh => hn (by simp only [ht n hh, mul_zero])

@[simp] theorem rayPull_zero : B.rayPull z s 0 0 0 = 0 := by simp [rayPull]

@[simp] theorem rayPull_neg (h v f) : B.rayPull z s (-h) (-v) (-f) = -B.rayPull z s h v f := by
  simp only [rayPull, Pi.neg_apply, mul_neg, finsum_neg_distrib]
  abel

theorem rayPull_smul (c : ℝ) (h v f) :
    B.rayPull z s (c • h) (c • v) (c • f) = c * B.rayPull z s h v f := by
  simp only [rayPull, Pi.smul_apply, smul_eq_mul, mul_add, mul_finsum,
    ← mul_left_comm c]

theorem rayPull_add (h v h' v') (hf : B.FiniteLegs z f) (hg : B.FiniteLegs z g) :
    B.rayPull z s (h+h') (v+v') (f+g) = B.rayPull z s h v f + B.rayPull z s h' v' g := by
  simp only [rayPull, Pi.add_apply, mul_add]
  rw [finsum_add_distrib]
  · abel
  · exact hf.mul_left (rayFactor s)
  · exact hg.mul_left (rayFactor s)

theorem rayPull_sub (h v h' v') (hf : B.FiniteLegs z f) (hg : B.FiniteLegs z g) :
    B.rayPull z s (h-h') (v-v') (f-g) = B.rayPull z s h v f - B.rayPull z s h' v' g := by
  simp only [sub_eq_add_neg, B.rayPull_add z s _ _ _ _ hf hg.neg, rayPull_neg]

theorem rayPull_congr {h v h' v'} (hh : h z.1 = h' z.1) (hv : v z.2 = v' z.2)
    (hf : ∀ n, f (leg n z) = g (leg n z)) :
    B.rayPull z s h v f = B.rayPull z s h' v' g := by simp [rayPull,hh,hv,hf]

variable {s}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
 [MeasurableSpace G] [BorelSpace G] in
theorem rayFactor_nonneg (hs : 0 ≤ s) (y : TimeGroup G) : 0 ≤ rayFactor s y :=
  le_min zero_le_one (mul_nonneg hs (Age.u_pos y).le)

theorem rayPull_nonneg (hs : 0 ≤ s) {h v} (hh : 0 ≤ h z.1) (hv : 0 ≤ v z.2)
    (hf : ∀ n, 0 ≤ f (leg n z)) :
    0 ≤ B.rayPull z s h v f :=
  add_nonneg (add_nonneg hh (mul_nonneg hs hv)) (finsum_nonneg fun n =>
    mul_nonneg (rayFactor_nonneg hs _) (hf n))

theorem rayPull_mono (hs : 0 ≤ s) (hf : B.FiniteLegs z f) (hg : B.FiniteLegs z g)
    {h v h' v'} (hh : h z.1 ≤ h' z.1) (hv : v z.2 ≤ v' z.2)
    (hfg : ∀ n, f (leg n z) ≤ g (leg n z)) :
    B.rayPull z s h v f ≤ B.rayPull z s h' v' g := by
  rw [← sub_nonneg, ← rayPull_sub _ _ _ _ _ _ _ hg hf]
  exact B.rayPull_nonneg z hs (sub_nonneg.mpr hh) (sub_nonneg.mpr hv)
    (fun n => sub_nonneg.mpr (hfg n))

theorem continuous_rayPull (h v) (hf : B.FiniteLegs z f) :
    Continuous (fun s => B.rayPull z s h v f) := by
  have ht : ∀ n ∉ hf.toFinset, f (leg n z) = 0 :=
    fun _ hn => by_contra fun h => hn ((Finite.mem_toFinset _).mpr h)
  simp only [B.rayPull_eq_sum z _ _ _ ht, rayFactor]
  fun_prop

variable (s)

@[simp] theorem foot_zero : B.foot z s 0 = 0 := by simp [foot]; exact B.rayPull_zero z s

@[simp] theorem foot_neg (d) : B.foot z s (-d) = -B.foot z s d := by
  simp only [foot, map_neg]
  exact B.rayPull_neg ..

theorem foot_smul (c : ℝ) (d) : B.foot z s (c • d) = c * B.foot z s d := by
  simp only [foot, map_smul]
  exact B.rayPull_smul ..

theorem foot_add {d e} (hd : (B.age d).Compact) (he : (B.age e).Compact) :
    B.foot z s (d+e) = B.foot z s d + B.foot z s e := by
  simp only [foot, map_add]
  exact B.rayPull_add _ _ _ _ _ _ (B.finiteLegs_of_compact z hd)
    (B.finiteLegs_of_compact z he)

theorem foot_sub {d e} (hd : (B.age d).Compact) (he : (B.age e).Compact) :
    B.foot z s (d-e) = B.foot z s d - B.foot z s e := by
  simp only [foot, map_sub]
  exact B.rayPull_sub _ _ _ _ _ _ (B.finiteLegs_of_compact z hd)
    (B.finiteLegs_of_compact z he)

theorem foot_nonneg {s} (hs : 0 ≤ s) {d} (hd : 0 ≤ d) : 0 ≤ B.foot z s d :=
  B.rayPull_nonneg _ hs
    ((B.depth p).nonneg ((B.side false).nonneg hd) z.1)
    ((B.depth p).nonneg ((B.side true).nonneg hd) z.2)
    (fun _ => Age.le_iff.mp (B.age.nonneg hd) _)

theorem foot_rel (f : Age G) :
    B.foot z s (B.rel f) = ∑ᶠ n, rayFactor s (leg n z) * f (leg n z) := by
  simp [foot, rayPull]

theorem foot_horizontal (d) :
    B.foot z s (B.axis false d) = B.depth p d z.1 := by simp [foot, rayPull]

theorem foot_vertical (d) :
    B.foot z s (B.axis true d) = s * B.depth p d z.2 := by simp [foot, rayPull]

theorem foot_rel_leg {a b : ℝ} {f : Age G}
    (h : b - a < logPrime p) (hf : f.InPitch (Icc a b))
    {n} (hz : (leg n z).1.toAdd ∈ Icc a b) :
    B.foot z s (B.rel f) = rayFactor s (leg n z) * f (leg n z) := by
  rw [foot_rel]
  apply finsum_eq_single
  intro k hk
  rw [hf _ (fun hy => hk (phaseLeg_unique p (B.phi p) z h hy hz)), mul_zero]

theorem continuous_foot {d} (hd : (B.age d).Compact) :
    Continuous (fun s => B.foot z s d) :=
  B.continuous_rayPull z _ _ (B.finiteLegs_of_compact z hd)

variable {z}

theorem bounded_foot {s} (hs : 0 ≤ s) {d} (hd : (B.age d).Compact) :
    ∃ C, ∀ z : PhasePair G p, |B.foot z s d| ≤ C := by
  obtain ⟨h,-,hh⟩ := (B.depth p (B.side false d)).bounded
  obtain ⟨v,-,hv⟩ := (B.depth p (B.side true d)).bounded
  obtain ⟨c,hc⟩ := (B.age d).bounded
  obtain ⟨_,hf⟩ := hd
  obtain ⟨t,ht⟩ := B.exists_finset_of_inPitch (p := p) hf
  refine ⟨h + s * v + ∑ _n ∈ t, c, fun z => ?_⟩
  rw [foot, B.rayPull_eq_sum z _ _ _ (ht z)]
  refine (abs_add_le ..).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  · refine (abs_add_le ..).trans (add_le_add (hh _) ?_)
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hv _) hs
  · apply Finset.sum_le_sum
    intro n _
    rw [abs_mul, abs_of_nonneg (rayFactor_nonneg hs _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left ..)).trans (hc _)

variable [SecondCountableTopology G]

theorem aemeasurable_rayPull {h v}
    (hh : AEMeasurable h (phaseMeasure G p)) (hv : AEMeasurable v (phaseMeasure G p))
    (hf : AEMeasurable f (TimeGroup.kappa G))
    {a b : ℝ} (hc : ∀ y, y.1.toAdd ∉ Icc a b → f y = 0) :
    AEMeasurable (fun z => B.rayPull z s h v f) (legMeasure G p) := by
  obtain ⟨t,ht⟩ := B.exists_finset_of_inPitch (p := p) hc
  simp only [fun z => B.rayPull_eq_sum z s h v (ht z)]
  refine ((hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
    (aemeasurable_const.mul
      (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).add ?_
  apply Finset.aemeasurable_fun_sum
  intro n _
  refine AEMeasurable.mul ?_ (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_phaseLeg ..))
  unfold rayFactor; exact Continuous.aemeasurable (by fun_prop)

theorem aemeasurable_foot {d} (hd : (B.age d).Compact) :
    AEMeasurable (fun z => B.foot z s d) (legMeasure G p) := by
  obtain ⟨_,hc⟩ := hd
  refine B.aemeasurable_rayPull _ ?_ ?_ (B.age d).measurable.aemeasurable hc
  all_goals exact (Mask.measurable _ |>.mono (B.m_le p) le_rfl).aemeasurable

end OAI.NumberTheory.Langlands.BlochKato.Surface
