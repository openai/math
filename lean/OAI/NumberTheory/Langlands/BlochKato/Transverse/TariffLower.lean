module

public import OAI.NumberTheory.Langlands.BlochKato.StampCost
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.MixedStamp
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Responses

/-! # Coverage of tariff by jets -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam Model _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} (jet : R.JetLaws)

include jet

lemma Stamp.collect {x y : F} {c} (k : Stamp x y 0 0 c)
    (s : Finset B.good) (fee : (p : B.good) → PhasePair G p → ℝ)
    (hi : ∀ p, Integrable (fee p) (legMeasure G p))
    (le : ∀ p, ∀ᵐ z ∂legMeasure G p, ENNReal.ofReal (fee p z) ≤ R.j p z x y) :
    ∑ p ∈ s, ∫ z, fee p z ∂legMeasure G p ≤ c := by
  let e : B.good ↪ Nat.Primes := ⟨_,Subtype.val_injective⟩
  have hf := k.finite_cost jet
  have h := jet.cost_sum_real (s.map e)
    (by intro p hp; obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp; exact q.property) hf
  rw [Finset.sum_map,k.cost jet, ENNReal.toReal_ofReal k.nonneg] at h
  refine (Finset.sum_le_sum fun p _ => ?_).trans h
  refine integral_mono_ae (hi p) (jet.integrable hf p.property) ?_
  filter_upwards [le p, jet.ae_finite hf p.property] with z hz hz'
  exact (ENNReal.ofReal_le_iff_le_toReal hz').mp hz

variable [SecondCountableTopology G] [F.Sound] [RRAPI] [AxisAPI]
  {a b : ℝ} {f g : Age G} {x y : F.Generic} {M : F.Model}

lemma tariff_euler (adm : F.AdmFacts) (hm : M.Admissible) (hc : F.Cell x y)
    (hf : Short a f) (hg : Remote a b g) (s : Finset B.good) :
    (rk y - rk x) * tariff B a b g s f ≤
      (twist (-(B.rel f + B.rel g)) M).euler x y + M.euler x y -
        ((twist (-B.rel f) M).euler x y + (twist (-B.rel g) M).euler x y) := by
  have k := stamp_neg_cross (fun d => (adm.twist hm d).finite) hc (hg.disj hf)
  simp_rw [tariff, Finset.mul_sum, ← integral_const_mul]
  refine k.collect jet s _ (fun _ => (fee_int _ _ _ _ f.integrable).const_mul _) fun p => ?_
  have ha : Cap (B.rel f) := hf.cap
  have hb : Cap (B.rel g) := hg.cap
  have hs := splitRay_pos a
  filter_upwards [jet.contact hm hc ha.nonneg ha.compact p.property,
    jet.contact hm hc hb.nonneg hb.compact p.property] with z u v
  rw [hg.fee_eq _ _ hf, ← mul_div_assoc, ← mul_assoc]
  refine (jet.mixed hm (adm.twist hm _) (adm.twist hm _) hc p.property hs
    (B.foot_nonneg z hs.le ha.nonneg) (B.foot_nonneg z hs.le hb.nonneg)
    ?_ (v hs _)).trans ((R.j _ _).anti_right le_sup_left)
  rw [add_comm]
  exact u hs _

lemma covers [BasicAPI] (resp : F.Responses) : Covers B := by
  intro a b f g hf hg s
  have q := tariff_euler jet resp.toAdmFacts resp.free
    (F.rr.regular_bot.cell F.rr.regular_top bot_le) hf hg s
  have line (w : Age G) (hw : Cap (B.rel w)) :
      (twist (-B.rel w) F.free).euler ⊥ ⊤ = B.form (B.rel w) := by
    have hc := hw.compact
    have hn := B.age.nonneg hw.nonneg
    rw [B.age_rel] at hc hn
    rw [← F.line_zero, F.basic.twist_line, add_zero]
    exact resp.line_sharp hn hc
  have z := line 0 (by rw [map_zero]; exact .zero)
  rw [map_zero, neg_zero, twist_zero,B.form_zero] at z
  rw [F.basic.rk_top,rk_bot,sub_zero,one_mul,z,line f hf.cap,line g hg.cap, ← map_add,
    line _ (by rw [map_add]; exact hf.cap.add hg.cap),
    map_add, B.form_add, B.cross_rel] at q
  linarith only [q]

end OAI.NumberTheory.Langlands.BlochKato.Transverse
