module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Budget
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Projection

/-!
# Mixed lower bound

Whole triangle cokernel is unchanged by twisting both models.
For this, approximate by a principal twist leaving tiny relative
excess; its error is bounded by a horizontal axial reduction with
tiny integral, uniformly (after scaling).

Mixed gap thus bounds each successive increase of triangle cokernel.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Gauge TimeGroup Surface

namespace Deck

variable {p : Nat.Primes} {c : Corners F} {R : Radar F} {M N : F.Model}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p
local notation "κ" => kappa G
local notation "j" => R.j p

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
variable (k : Deck c R) (hp : p ∈ B.good)

include k hp



variable {d : B.D}

private lemma error (h : M ≤ N) (hn : N.Admissible) (d : B.D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, AEMeasurable f ν ∧ (∫⁻ z, f z ∂ν) ≤ e+ ε ∧
      ∀ z, ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
        cok (j z) p s (twist d M).val (twist d N).val t ≤
          cok (j z) p s M.val N.val t + e+ (t/s) * f z := by
  have lp := logPrime_pos p
  obtain ⟨g,hg,cost,q,e⟩ := B.rel_tiny d false (div_pos he lp)
  have eq : d = B.rel g + (-q).val := by rw [← e]; change d = q.val + d + -q.val; abel
  have le := (le_add_of_nonneg_left (B.rel.nonneg hg)).trans_eq eq.symm
  let X := twist (-q).val N
  let Y := twist d N
  have ex : Y = twist (B.rel g) X := by unfold X Y; rw [← twist_add,← eq]
  have u : Step (B.rel g) X Y := by rw [ex]; exact .scalar (B.rel.nonneg hg) _
  refine ⟨toll j false X Y, (k.scan hp).toll_meas .., ?_,fun z s hs t ht => ?_⟩
  · have b := k.budget hp u (k.adm.twist hn _).finite (k.adm.twist hn _).finite
      (i := false) (by simp) MeasurableSet.univ
    rw [Set.preimage_univ, Measure.restrict_univ, phaseMeasure_univ] at b
    refine b.trans ?_
    rw [ex,F.ax.charges_twist,Pi.add_apply,add_sub_cancel_left,← ENNReal.ofReal_mul' lp.le]
    exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ lp).mp cost).le
  · have a := (k.scan hp).cok_toll (i := false) u (by simp) z hs ht
    rw [factor, ite_eq_right (by decide), ENNReal.ofReal_one, one_mul] at a
    calc
      _ ≤ cok (j z) p s (twist (-q).val M).val Y.val t :=
        (j z).anti_right (sup_le_sup (twist_mono le M) le_rfl)
      _ ≤ _ := (cok_trans _ _
        (show (twist (-q).val M).val ≤ X.val from (twist _).monotone h) u.le s t).trans
          (add_le_add (by
            unfold X cok loss
            rw [F.basic.twist_pr,F.basic.twist_pr,← F.cut_triangle,
                ← OrderIso.map_sup,(k.scan hp).cut]) a)

lemma cok_twist_le (h : M ≤ N) (hn : N.Admissible) (d : B.D) :
    ∀ᵐ z ∂ν, ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
      cok (j z) p s (twist d M).val (twist d N).val t ≤ cok (j z) p s M.val N.val t := by
  obtain ⟨ε,-,he,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f meas cost up using (fun n => k.error hp h hn d (he n))
  have a : (fun z => ⨅ n, f n z) =ᵐ[ν] 0 := by
    rw [← lintegral_eq_zero_iff' (AEMeasurable.iInf meas), ← nonpos_iff_eq_zero]
    simpa using ge_of_tendsto (ENNReal.continuous_ofReal.tendsto 0 |>.comp l)
      (.of_forall fun n => (lintegral_mono (fun z => iInf_le (fun i => f i z) n)).trans (cost n))
  filter_upwards [a] with z hz s hs t ht
  change (⨅ n, f n z) = 0 at hz
  nth_rw 1 [← add_zero (cok _ _ _ M.val _ _)]
  rw [← mul_zero (e+ (t/s)),← hz, ENNReal.mul_iInf (by simp),ENNReal.add_iInf]
  exact le_iInf fun n => up n z hs ht

lemma mixed_lower (pr : ProjectionLaws R) (h : Move M N) (hd : Cap d) :
    ∀ᵐ z ∂ν, ∀ {s}, 0 < s →
      e+ (B.foot z s d / s * R.incr z s ⊤ M N)
        ≤ j z N.val (M.val ⊔ (twist (-d) N).val) := by
  filter_upwards [pr.below hp h, k.jet.contact_all h.right.adm hd hp,
    k.cok_twist_le hp h.le h.right.adm (-d)] with z lo hz g s hs
  have hf := B.foot_nonneg z hs.le hd.nonneg
  let D := j z N.val (M.val ⊔ (twist (-d) N).val)
  have up (n : ℕ) : cok (j z) p s M.val N.val (n * B.foot z s d) ≤ n * D := by
    induction n with
    | zero => simp [cok,loss,(j z).zero le_sup_right]
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_one_mul,add_one_mul, add_comm (_ * D)]
      refine ((j z).triangle ..).trans (add_le_add (le_rfl : D ≤ D) ?_)
      rw [sup_comm M.val (twist (-d) N).val,(j z).trim_sup _ le_sup_left]
      apply le_trans _ ((g hs (show 0 ≤ n * B.foot z s d by positivity)).trans ih)
      exact (j z).anti_right_zero ((j z).sup_zero.mpr
        ⟨(j z).zero ((show (twist (-d) M).val ≤ M.val from
          le_twist_iff.mp (twist_ge hd.nonneg M)).trans le_sup_left),
         (j z).zero_trans (hz hs _) ((j z).zero le_sup_right)⟩)
  obtain ⟨c,hc,b⟩ := lo hs
  rw [ENNReal.ofReal_mul (by positivity)]
  refine compare_slope hc fun n => ?_
  apply le_trans _ ((b _ (show 0 ≤ n * B.foot z s d by positivity)).trans
    (add_le_add (up n) le_rfl))
  rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,mul_assoc]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
