module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace

/-!
# Marginal upgrade

Stochastic domination on expressions plus equality on leaves
forces equality on expressions. On an addition node, use the
trace. To handle minimum, use addition of capped flags.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory

namespace BSD.P2.Grid

open SharedCat

variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]
  [CompleteSpace X] [CompleteSpace Y]

section

variable {f : Score X} {g : Score Y} {c : ℝ}

omit [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]
  [CompleteSpace X] [CompleteSpace Y] in
private lemma common_bounds (hf : f.Bounded) (hg : g.Bounded)
    {s t : ℝ} (_h : s ≤ t) :
    ∃ a b, a ≤ s ∧ t ≤ b ∧ Score.const a ≤ f ∧ f ≤ Score.const b ∧
      Score.const a ≤ g ∧ g ≤ Score.const b := by
  obtain ⟨l,r,hf,hf'⟩ := hf
  obtain ⟨l',r',hg,hg'⟩ := hg
  exact ⟨min (min l l') s,max (max r r') t,min_le_right ..,le_max_right ..,
    (Score.const_mono (by simp)).trans hf,hf'.trans (Score.const_mono (by simp)),
    (Score.const_mono (by simp)).trans hg,hg'.trans (Score.const_mono (by simp))⟩

lemma upgrade_one (hc : 0 ≤ c) (total : c * size (⊤ : X) = size (⊤ : Y))
    (hf : f.Bounded) (hg : g.Bounded)
    (dom : ∀ t, c * size (f.level t) ≤ size (g.level t)) :
    c * f.trace = g.trace ↔ ∀ t, c * size (f.level t) = size (g.level t) := by
  constructor
  swap
  · intro h
    obtain ⟨a,b,ha,hb,hf,hf',hg,hg'⟩ := common_bounds hf hg (show (0:ℝ) ≤ 0 by rfl)
    rw [Score.trace_interval (ha.trans hb) hf hf',Score.trace_interval (ha.trans hb) hg hg',
      mul_add,mul_left_comm c a,total,← intervalIntegral.integral_const_mul]
    simp_rw [h]
  intro eq t
  apply (dom t).antisymm
  obtain rfl|hc := hc.eq_or_lt
  · exact (size_mono le_top).trans (by rw [← total,zero_mul,zero_mul])
  have hd : Directed (· ≥ ·) (fun s : Set.Iio t ↦ f.level s.val) :=
    Antitone.directed_ge (fun _ _ h ↦ f.antitone h)
  rw [← div_le_iff₀' hc,f.left,iInf_subtype']
  refine le_trans (le_ciInf ?_) (size_iInf hd).ge
  rintro ⟨s,hs⟩
  change s < t at hs
  obtain ⟨a,b,ha,hb,hf,hf',hg,hg'⟩ := common_bounds hf hg hs.le
  have hab := ha.trans (hs.le.trans hb)
  rw [Score.trace_interval hab hf hf',Score.trace_interval hab hg hg',
    mul_add,mul_left_comm c a,total,add_right_inj,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at eq
  let μ := volume.restrict (Set.Ioc a b)
  let x t := c * size (f.level t)
  let y t := size (g.level t)
  have xanti : Antitone x := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (size_mono (f.antitone h)) hc.le
  have yanti : Antitone y := fun _ _ h ↦ size_mono (g.antitone h)
  have ix : Integrable x μ := xanti.intervalIntegrable.1
  have iy : Integrable y μ := yanti.intervalIntegrable.1
  have ae : y - x =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (sub_nonneg.mpr dom) (iy.sub ix)).mp
    rw [integral_sub' iy ix]; exact sub_eq_zero.mpr eq.symm
  let ν := volume.restrict (Set.Ioc s t)
  have : (MeasureTheory.ae ν).NeBot := ae_neBot.mpr (by simp [ν,hs])
  have he : y - x =ᵐ[ν] 0 := ae.filter_mono (ae_mono (Measure.restrict_mono
    (Set.Ioc_subset_Ioc ha hb) le_rfl))
  obtain ⟨u,hu,l,r⟩ := (he.and (ae_restrict_mem measurableSet_Ioc)).exists
  exact (div_le_iff₀' hc).mpr ((yanti r).trans ((sub_eq_zero.mp hu).trans_le (xanti l.le)))

end

private lemma cap_level (f g : Score X) (t : ℝ) :
    ((f ⊓ Score.const t) + (g ⊓ Score.const t)).level (t+t) =
    f.level t ⊓ g.level t := by
  apply le_antisymm
  · refine le_inf ((Score.add_mono inf_le_left inf_le_right _).trans ?_)
      ((Score.add_mono inf_le_right inf_le_left _).trans ?_)
    · rw [Score.add_const,Score.level_shift,add_sub_cancel_right]
    · rw [Score.const_add,Score.level_shift,add_sub_cancel_right]
  · simpa using (Score.inf_le_level_add (f := f ⊓ Score.const t)
      (g := g ⊓ Score.const t) (show t+t ≤ t+t by rfl))

/-- Equality of marginal laws on all expressions, from domination plus
the opposite inequality just on leaves. -/
theorem upgrade {A : Type*} {v : A → Score X} {w : A → Score Y}
    {c : ℝ} (hc : 0 ≤ c) (total : c * size (⊤ : X) = size (⊤ : Y))
    (bv : ∀ i, (v i).Bounded) (bw : ∀ i, (w i).Bounded)
    (dom : ∀ (e : Term A) t, c * size ((e.eval v).level t) ≤ size ((e.eval w).level t))
    (atom : ∀ i t, size ((w i).level t) ≤ c * size ((v i).level t)) (e : Term A) :
    ∀ t, c * size ((e.eval v).level t) = size ((e.eval w).level t) := by
  let law (e : Term A) := ∀ t, c * size ((e.eval v).level t) = size ((e.eval w).level t)
  have up (e : Term A) : c * (e.eval v).trace = (e.eval w).trace ↔ law e :=
    upgrade_one hc total (e.bounded_eval bv) (e.bounded_eval bw) (dom e)
  have add {e g} (he : law e) (hg : law g) : law (e.add g) := by
    apply (up _).mp
    rw [Term.eval,Term.eval,
      Score.trace_add (e.bounded_eval bv).l1 (g.bounded_eval bv).l1,
      Score.trace_add (e.bounded_eval bw).l1 (g.bounded_eval bw).l1,
      mul_add,(up e).mpr he,(up g).mpr hg]
  have cap {e} (he : law e) (t) : law (e.inf (.const t)) := by
    intro x
    simp only [Term.eval,Score.level_inf,Score.level_const]
    split
    · simpa using he x
    · simp
  have con (r) : law (.const r) := by
    intro t
    simp only [Term.eval,Score.level_const]
    split
    · exact total
    · simp
  induction e with
  | atom => exact fun t ↦ (dom _ t).antisymm (atom _ _)
  | const => exact con _
  | inf _ _ ih jh =>
    intro t
    simpa only [Term.eval,cap_level,Score.level_inf] using add (cap ih t) (cap jh t) (t+t)
  | add _ _ ih jh => exact add ih jh
  | shift _ _ ih => exact fun _ ↦ ih _
  | scale _ b ih =>
    intro t
    rw [Term.eval,Term.eval]
    obtain hb|hb := le_or_gt b 0
    · rw [Score.scale_of_nonpos _ hb,Score.scale_of_nonpos _ hb]
      exact con 0 t
    · rw [Score.level_scale _ hb,Score.level_scale _ hb]; exact ih _

end BSD.P2.Grid

end OAI.NumberTheory.BirchSwinnertonDyer
