module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.S7.Calculus
public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.BlochKato.S7.Variation
import OAI.NumberTheory.Langlands.DegreeFuel
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.FuelAlgebra
import OAI.NumberTheory.Langlands.Score2.IndicatorDense
import OAI.NumberTheory.Langlands.LovaszMajorant

/-!
# Edge envelopes are reachable on raw tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open _root_.Filter Topology
open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

open Raw

/-- The raw bill reaches the (completed) degree by approximation. -/
structure Edge (D : Degree L) (p : L → Prop) (d : L → ℝ) : Prop where
  fits : (Tablet.mk p d).Fits D
  bot : (Tablet.mk p d).Seal D ⊥
  top : (Tablet.mk p d).Seal D ⊤

namespace Edge
variable {D : Degree L} {p : L → Prop} {d : L → ℝ} (h : Edge D p d)

include h

omit [CutOK L] in
lemma raw : GoodRaw p d where
  bot := h.bot.good
  top := h.top.good
  zero := EReal.coe_eq_coe_iff.mp (h.bot.eq.symm.trans (by simp))
  bounded := D.bounded.imp fun _ b x hx => EReal.coe_le_coe_iff.mp ((h.fits.le hx).trans (b x))
  sup := h.fits.sup
  inf := h.fits.inf
  supermod := h.fits.super

omit h in
private def tip (X : Score2 L) (x) := pairing X (.ind x)

omit h in
private lemma rate (X : Score2 L) (x) : X.degree x = tip X x := by
  rw [Score.degree_apply X.l2.l1, tip, Score2.pairing_eq]; rfl

private lemma tipped (X : Score2 L) : GoodRaw p (tip X) where
  bot := h.bot.good
  top := h.top.good
  zero := by rw [← EReal.coe_eq_coe_iff, ← rate]; simp
  bounded := X.degree.bounded.imp fun _ b x _ =>
    EReal.coe_le_coe_iff.mp ((rate _ _).symm.trans_le (b x))
  sup := h.fits.sup
  inf := h.fits.inf
  supermod {x y} _ _ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,EReal.coe_add,
      ← rate, ← rate, ← rate, ← rate]
    exact X.degree.supermod x y

omit h in
private lemma energy_le (T : Degree L) (g : L → ℝ)
    (hl : ∀ t, rawProfit T.rawP T.rawD t ≤ rawProfit p g t)
    (eq : T ⊤ = g ⊤) :
    T.energy ≤ fuel p g := by
  have e : T.rawD ⊤ = g ⊤ := by rw [Degree.rawD,eq,EReal.toReal_coe]
  rw [T.energy_eq_fuel]
  refine mul_le_mul' le_rfl (MeasureTheory.lintegral_mono fun t => ?_)
  exact ENNReal.ofReal_le_ofReal (by
    rw [fuelKernel,fuelKernel,e]; exact sub_le_sub (hl _) le_rfl)

open scoped RankMetric in
private lemma tilt_energy (X : Score2 L) {a : ℝ≥0} (ha : 0 < a) :
    (a • D + X.degree).energy ≤ fuel p (fun z => a * d z + tip X z) := by
  let T := a • D + X.degree
  refine energy_le T _ ?_ ?_
  case refine_2 =>
    dsimp only [T]
    rw [Degree.add_apply, Degree.smul_apply, rate, h.top.eq,
      EReal.coe_add,EReal.coe_mul]
  let := Ranked.metricSpace L
  intro t
  refine T.isRaw.profit_le fun x hx => ?_
  have ht := T.coe_rawD hx
  change _ = (a • D + X.degree) x at ht
  rw [Degree.add_apply,Degree.smul_apply, rate] at ht
  have f : D x ≠ ⊥ := by
    intro bot
    rw [bot,EReal.mul_bot_of_pos (by positivity),EReal.bot_add] at ht
    exact EReal.coe_ne_bot _ ht
  rw [← D.coe_rawD f, ← EReal.coe_mul, ← EReal.coe_add,EReal.coe_eq_coe_iff] at ht
  rw [ht]
  let b z := tip X z - t * rk z
  have cont : Continuous b := by
    have := (Score2.cont_ind (L := L))
    exact Continuous.sub (by unfold tip pairing; fun_prop) (continuous_const.mul continuous_rk)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,hδ,r⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := x)) (ε/2) (by positivity)
  obtain ⟨y,hy,near,g⟩ := h.fits.approx f
    (show 0 < min δ ((ε/2)/(a : ℝ)) by positivity)
  have v := r (lt_min_iff.mp near).1
  rw [dist_comm,Real.dist_eq] at v
  have e := (abs_lt.mp v).2
  have dy : D.rawD x - d y ≤ (ε/2) / a := le_trans (sub_lt_comm.mp g).le (min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at dy
  have lb := (((h.raw.mul a.coe_nonneg).add (h.tipped X)).toIsRaw.net_le hy t)
  dsimp only [b] at e
  linarith only [dy,e,lb]

lemma envelope [Degree.GridAPI.{0}] (l : D.hn.L2) (X : Score2 L)
    {t r : ℝ} (ht : 0 < t)
    (up : ∀ Y, S7.Test p Y → t * S7.wage d Y - dist X Y ^ 2 / 2 ≤ r) :
    t * D.potential.M t X ≤ r := by
  let a : ℝ≥0 := ⟨t,ht.le⟩
  have bound : ((a • D + X.degree).energy : EReal) ≤ ↑(2*r + dist X 0 ^ 2 : ℝ) := by
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (h.tilt_energy X (show 0 < a from ht))).trans ?_
    refine S7.fuel_le ((h.raw.mul ht.le).add (h.tipped X)) ?_
    intro Y hy
    rw [EReal.coe_le_coe_iff]
    have tip_eq : S7.wage (tip X) Y = pairing X Y := by
      rw [Score2.pairing_eq,← EReal.coe_eq_coe_iff,← hy.lovasz X.degree (fun y _ => rate _ _),
        Score.lovasz_degree X.l2.l1 (X.l2.pairable Y.l2)]
    change 2 * S7.wage ((fun x => t * d x) + tip X) Y - _ ≤ _
    rw [hy.add_wages,S7.mul_wage,tip_eq,pairing]
    linarith only [up Y hy]
  have v := EReal.toReal_le_toReal bound (EReal.coe_ennreal_ne_bot _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe_ennreal,EReal.toReal_coe] at v
  change (a:ℝ) * D.potential.M a X ≤ r
  linarith only [v,(D.pf l).moreau (t:=a) ht X]


lemma slice {x y : L} (le : x ≤ y)
    (hx : (Tablet.mk p d).Seal D x) (hy : (Tablet.mk p d).Seal D y) :
    Edge (D.slice' le) (fun z => p z.val) (fun z => d z.val - d x) := by
  have eq (z) : D.slice' le z = D z.val - d x := by
    rw [D.slice'_apply hx.finite hy.finite,hx.eq]
  refine ⟨⟨fun h₁ h₂ => h.fits.sup h₁ h₂,fun h₁ h₂ => h.fits.inf h₁ h₂,?_,?_,?_⟩,
    ⟨hx.good,?_⟩,⟨hy.good,?_⟩⟩
  · intro u v hu hv
    have := h.fits.super hu hv
    change d u.val + d v.val ≤ d (u ⊔ v).val + d (u ⊓ v).val at this
    dsimp only
    linarith
  · intro z hz
    dsimp only
    rw [eq,EReal.coe_sub]
    exact EReal.sub_le_sub (h.fits.le hz) le_rfl
  · intro z hz ε he
    have f : D z.val ≠ ⊥ := by
      intro e
      exact hz (by rw [eq,e,EReal.bot_sub])
    obtain ⟨u,hu,xu,uy,r,g⟩ := h.fits.clip hx hy f z.lower z.upper he
    refine ⟨⟨u,xu,uy⟩, hu, ?_, ?_⟩
    · rwa [RankIcc.rdist_eq_val]
    dsimp only at g ⊢
    rw [eq, ← D.coe_rawD f,← EReal.coe_sub,EReal.toReal_coe, Degree.rawD]
    linarith
  · simp
  · rw [eq, RankIcc.val_top,hy.eq,← EReal.coe_sub]
    rfl

end Edge

end OAI.NumberTheory.Langlands.BlochKato.Spring
