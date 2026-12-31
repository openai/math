module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStrip
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TestMass

/-!
# Probing on strips

Bulk bounds localize to strip bounds with a slab amplitude, via `often_of_bulk`.
To go back to bulk use `bulk_of_often` (or its local versions) bound-by-bound.
We also provide `strip_of_slices`: pass from each time slice to a finite strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

namespace Drum.Time
open SmoothBranching
open scoped SmoothBranching.FilterAll

open Filter MeasureTheory Set Kerr.Gauge SmoothBranching.Ultra
variable {d : Drum} (t : d.Time)

@[expose] public def strip (k : Hy ℕ) : Test d.zone :=
  t.bulk.restrict {z | z 0 ∈ slab t.val k}

public lemma strip_iff (k : Hy ℕ) {P : Probe d.zone → Prop} :
    (∀ᶠ p in (t.strip k).probes, P p) ↔
      ∀ᶠ p in t.bulk.probes, Ev (p.x.val 0 ∈ slab t.val k) → P p :=
  t.bulk.probes_restrict_iff (.of_forall measurableSet_strip)

public lemma strip_mem (k : Hy ℕ) :
    ∀ᶠ p in (t.strip k).probes, Ev (p.x.val 0 ∈ slab t.val k) :=
  (t.strip_iff k).mpr (.of_forall fun _ => id)

public lemma slice_unit :
    ∀ᶠ p in t.slice.probes, 1 ≲ p.A :=
  t.slice.one_of_volume (.of_forall t.good.slice_vol)

public lemma strip_unit (k : Hy ℕ) :
    ∀ᶠ p in (t.strip k).probes, 1 ≲ p.A :=
  (t.strip k).one_of_volume (.of_forall t.good.strip_vol)

public lemma strip_current (k : Hy ℕ) :
    ∀ᶠ p in (t.strip k).probes, Ev (current (p.x.val 0) = k) :=
  (t.strip k).of_ae (.of_forall d.tube.ae_strip_current)

private def indices : Hy (Finset ℕ) := Finset.Iic (current t.val)

private lemma sum_strip :
    @Test.m _ t.bulk = (fun [UIdx] => ∑ k ∈ t.indices, d.tube.strip t.val k) :=
  funext fun _ => d.tube.sum_strip.symm

public lemma often_of_bulk {P : Probe d.zone → Prop} (h : ∀ᶠ p in t.bulk.probes, P p) :
    Often fun k A => ∀ᶠ p in (t.strip k).probes, ∀ h', P {p with A := A * p.A, pos := h'} := by
  rw [Test.eventually_probes_iff, t.sum_strip] at h
  majorize [often_of_major_sum h] with k A hk
  by_cases hi : Ev (k ∈ t.indices)
  · rw [Test.eventually_probes_iff]
    exact (hk hi).mono fun _ _ h _ => h
  have hz : Ev ((t.strip k).m = 0) := by
    filter_upwards [ev_not.mpr hi] with i hi
    exact d.tube.strip_zero (lt_of_not_ge (mt Finset.mem_Iic.mpr hi))
  filter_upwards [(t.strip k).of_ae (P := fun _ => False)
    (filter_all _i => by rw [¡hz]; simp)] with p hp
  exact (ev_const.mp hp).elim

variable {ε : Hy ℝ} {θ : Bool}

public lemma bulk_of_often (f : ∀ [UIdx], d.zone.Loc → ℝ)
    (h : Often fun k A => ∀ᶠ p in (t.strip k).probes, f p.x ≲{θ} ε * A * p.A) :
    ∀ᶠ p in t.bulk.probes, f p.x ≲{θ} ε * p.A := by
  rw [← t.bulk.scalar_iff f, t.sum_strip, gbound_sum_iff]
  exact h.mono fun k A hk _ => ((t.strip k).scalar_iff f).mpr hk

/-- A localized version with an arbitrary internal gate. -/
public lemma bulk_of_oftenOn (f : ∀ [UIdx], d.zone.Loc → ℝ)
    (q : ∀ [UIdx], d.zone.Loc → Prop)
    (h : Often fun k A => ∀ᶠ p in (t.strip k).probes,
      Ev (q p.x) → f p.x ≲{θ} ε * A * p.A) :
    ∀ᶠ p in t.bulk.probes, Ev (q p.x) → f p.x ≲{θ} ε * p.A := by
  classical
  let g : ∀ [UIdx], d.zone.Loc → ℝ := fun x => if q x then f x else 0
  have hg : Often fun k A => ∀ᶠ p in (t.strip k).probes, g p.x ≲{θ} ε * A * p.A := by
    majorize [h] with k A hk
    filter_upwards [hk] with p hp
    by_cases hq : Ev (q p.x)
    · exact Rel.pre (Bound.of_ev_eq (hq.mono fun h => ite_eq_left h)) (hp hq)
    exact Rel.pre (Bound.of_ev_eq ((ev_not.mpr hq).mono fun h => ite_eq_right h)) Rel.zero
  filter_upwards [t.bulk_of_often g hg] with p hp hq
  exact Rel.pre (Bound.of_ev_eq (hq.mono fun h => (ite_eq_left h).symm)) hp

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Test.compact_iff_forall (μ : Test d.zone)
    {P : Probe d.zone → Prop} :
    (∀ᶠ p in μ.probes, 1 ≲ x p.x.val → P p) ↔
      ∀ r : ℝ, 0 < r → ∀ᶠ p in μ.probes, Ev (r ≤ x p.x.val) → P p := by
  constructor
  · intro h r hr
    filter_upwards [h] with p hp hx
    apply hp (Bound.of_at (1/r) ?_)
    filter_upwards [hx] with i hi
    rw [abs_one, one_div, ← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
    exact hi.trans (le_abs_self _)
  intro h
  have hn : ∀ᶠ p in μ.probes, ∀ n : ℕ, Ev (1 / ((n:ℝ)+1) ≤ x p.x.val) → P p :=
    eventually_countable_forall.mpr fun _ => h _ (by positivity)
  filter_upwards [hn] with p hp
  rintro ⟨C,hC,h⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < 1/C by positivity)
  apply hp n
  filter_upwards [h] with i hi
  exact hn.le.trans ((div_le_iff₀' hC).mpr
    (by simpa [abs_of_pos (d.good.x_pos p.x.property)] using hi))

private def mass {z : Zone} (μ : Test z) (s : Hy (Set (V 4)))
    (f : ∀ [UIdx], z.Loc → ℝ) : Hy ℝ :=
  √(∫ z' in s, f (z.loc z') ^ 2 ∂μ.m)

private lemma mass_iff {z : Zone} (μ : Test z) {s : Hy (Set (V 4))}
    {f : ∀ [UIdx], z.Loc → ℝ} (hf : ∀ [UIdx], Continuous f) (hs : Ev (MeasurableSet s)) :
    mass μ s f ≲{θ} ε ↔ ∀ᶠ p in μ.probes, Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * p.A :=
  ((μ.restrict s).mass_iff hf).trans (μ.probes_restrict_iff hs)

private lemma get_slice [UIdx] (T k) (s : Set (V 4)) (f : V 4 → ℝ)
    (hs : MeasurableSet s)
    (hi : Integrable f ((d.tube.strip T k).restrict s))
    (hp : 0 < √(∫ z in s, f z ∂d.tube.strip T k)) :
    ∃ t ∈ slab T k, √(∫ z in s, f z ∂d.tube.strip T k) ≤
      8 * √(∫ z in s, f z ∂d.tube.slice t) := by
  simp_rw [← integral_indicator hs] at hp ⊢
  obtain ⟨t, ht, h⟩ := d.tube.exists_integral_slice_ge
    ((integrable_indicator_iff hs).mpr hi) (Real.sqrt_pos.mp hp)
  refine ⟨t, ht, (Real.sqrt_le_sqrt h).trans ?_⟩
  rw [Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.sqrt_nonneg _)

variable {f : ∀ [UIdx], d.zone.Loc → ℝ} {k : Hy ℕ}

public lemma strip_of_slicesOn {s : Hy (Set (V 4))}
    (hf : ∀ [UIdx], Continuous f) (hs : Ev (MeasurableSet s))
    (h : ∀ u : d.Time, Ev (u.val ∈ slab t.val k) → ∀ᶠ p in u.slice.probes,
      Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * p.A) :
    ∀ᶠ p in (t.strip k).probes, Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * p.A := by
  apply (mass_iff _ hf hs).mp
  by_cases hp : Ev (0 < mass (t.strip k) s f)
  · obtain ⟨v,hv⟩ := ev_exists.mp (filter_all _i =>
      get_slice t.val k _ _ ¡hs (((t.strip k).restrict s).mass_integrable hf) ¡hp)
    have he : Ev ((d.clip v).val = v) := by
      filter_upwards [hv] with i hv
      have hm := slab_subset hv.1
      exact d.clip_eq _ ⟨hm.1, hm.2.trans t.mem.2⟩
    apply Rel.pre _ ((mass_iff _ hf hs).mpr (h (d.clip v)
      (filter_all _i => by rw [¡he]; exact (¡hv).1)))
    apply Bound.of_at 8
    filter_upwards [hv, he] with i hv he
    simp only [mass, slice, he, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hv.2
  apply Rel.pre (Bound.of_ev_eq _) Rel.zero
  exact (ev_not.mpr hp).mono fun h => (le_of_not_gt h).antisymm (Real.sqrt_nonneg _)

public lemma strip_of_slices (hf : ∀ [UIdx], Continuous f)
    (h : ∀ u : d.Time, Ev (u.val ∈ slab t.val k) → ∀ᶠ p in u.slice.probes,
      f p.x ≲{θ} ε * p.A) :
    ∀ᶠ p in (t.strip k).probes, f p.x ≲{θ} ε * p.A :=
  (t.strip_of_slicesOn hf (.of_forall MeasurableSet.univ)
    (fun u hu => (h u hu).mono fun _ h _ => h)).mono fun _ h => h (.of_forall (mem_univ _))

public lemma bulk_of_slicesOn {s : Hy (Set (V 4))}
    (hf : ∀ [UIdx], Continuous f) (hs : Ev (MeasurableSet s))
    (h : Often fun k A => ∀ u : d.Time, Ev (u.val ∈ slab t.val k) →
      ∀ᶠ p in u.slice.probes, Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * A * p.A) :
    ∀ᶠ p in t.bulk.probes, Ev (p.x.val ∈ s) → f p.x ≲{θ} ε * p.A :=
  t.bulk_of_oftenOn f (fun z => z.val ∈ s) (h.mono fun _ _ => t.strip_of_slicesOn hf hs)

end Drum.Time

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
