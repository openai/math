module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Glint

/-!
# Cancel two dark outputs with one microphone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open HS Lab EN _root_.MeasureTheory Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit} {E : Engine B}

namespace DuetTorch

private lemma exists_sign {t : DuetTorch B p} {f g : PhasePair G p → ℝ}
    (hf : Integrable f (legMeasure G p)) (hg : Integrable g (legMeasure G p)) :
    ∃ m, t.Filtered m ∧ t.mic m f - t.mic m g =
      (∫ z in t.event, |f z - g z| ∂legMeasure G p) / t.mass := by
  let hv := (hf.sub hg).aestronglyMeasurable.aemeasurable
  let n z := if hv.mk _ z < 0 then (-1 : ℝ) else 1
  let m := t.event.indicator n
  have h : t.Filtered m := {
    meas := (Measurable.ite (measurableSet_lt hv.measurable_mk measurable_const)
      measurable_const measurable_const).indicator t.meas
    bound z := by
      by_cases hz : z ∈ t.event
      · rw [show m z = n z from Set.indicator_of_mem hz _]; unfold n; split <;> simp
      · simp [m,hz]
    off _ hz := Set.indicator_of_notMem hz _
  }
  have int {v} (hi : Integrable v (legMeasure G p)) :
      Integrable (fun z => v z * m z) (legMeasure G p) := by
    refine hi.abs.mono' (hi.aestronglyMeasurable.mul h.meas.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.bound z)
  refine ⟨m,h,?_⟩
  rw [mic,mic, ← sub_div, ← integral_sub (int hf) (int hg), ← integral_indicator t.meas]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hv.ae_eq_mk] with z hz
  by_cases a : z ∈ t.event
  · simp only [m,Set.indicator_of_mem a,n, ← hz,Pi.sub_apply, ← sub_mul]
    split
    · rename_i u; rw [abs_of_neg u,mul_neg_one]
    · rename_i u; rw [abs_of_nonneg (le_of_not_gt u),mul_one]
  · simp [m,a]

variable {Y : Type} [MetricSpace Y] {t : DuetTorch B p}
    {seat : Y → State E.X A} {f : Y → PhasePair G p → ℝ} {P : Plan E.remote A} {L : ℝ}

private lemma sub_fee {a b c d x z w f g K : ℝ}
    (h : |x + f - (z + g)| ≤ K * (c + d))
    (h' : |x + w - (z + w)| ≤ K * (a + b)) :
    f-g ≤ K * (a+b+c+d) := by
  linear_combination le_of_abs_le h + neg_le_of_abs_le h'

def range (t : DuetTorch B p) (f : Y → PhasePair G p → ℝ) (y z : Y) :=
  (∫ v in t.event, |f y v - f z v| ∂legMeasure G p) / t.mass

lemma Lights.compare (w : t.Lights P seat f L)
    {Q} {chair} (u : t.Hears Q chair (fun _ _ => 0)) (e : E.Energy)
    {χ α β} (hq : 0 ≤ E.cost Q) (hp : χ ≤ E.cost P) (ha : 0 < α) (hb : 0 < β)
    {y z} (hy : chair y ∈ (E.obj Q).dom) (hz : chair z ∈ (E.obj Q).dom)
    (eq : seat = chair) (x x' : Y) :
    t.range f y z ≤ 4 * Real.sqrt (t.r / (t.mass * α * β)) *
        (fee (E.obj Q) 0 α β (chair x) (chair y) + fee (E.obj Q) 0 α β (chair x) (chair z) +
          fee (E.obj P) χ α β (seat x') (seat y) + fee (E.obj P) χ α β (seat x') (seat z)) := by
  subst chair
  obtain ⟨m,h,s⟩ := exists_sign (t := t) (w.int y) (w.int z)
  rw [range,← s]
  exact sub_fee (w.echo e h hp ha hb hy hz (seat x')) (u.echo e h hq ha hb hy hz (seat x))

lemma Lights.whispers (w : t.Lights P seat f L) :
    Whispers (t.range f) (2*L) where
  nonneg y z := div_nonneg (integral_nonneg fun _ => abs_nonneg _) t.pos.le
  tri x y z := by
    have i x y : IntegrableOn (fun v => |f x v - f y v|) t.event (legMeasure G p) :=
      ((w.int x).sub (w.int y)).abs.integrableOn
    unfold range
    rw [← add_div, ← integral_add (i x y) (i y z)]
    exact div_le_div_of_nonneg_right (integral_mono (i x z) ((i x y).add (i y z))
      (fun _ => abs_sub_le ..)) t.pos.le
  le x y := by
    rw [range,div_le_iff₀' (show 0 < t.mass from t.pos)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (2*L * dist x y)) (ae_restrict_of_ae (w.lip x y))).trans_eq ?_
    rw [setIntegral_const]
    rfl

end DuetTorch
end OAI.NumberTheory.Langlands.BlochKato.SR
