module

public import OAI.NumberTheory.BSD.C02.Packet.Paint
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.BSD.C02.Rot.Tripods
import OAI.NumberTheory.RankCircuits.DeskTheory.Bloom
import OAI.NumberTheory.RankCircuits.Analytic.Step
import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Rebate
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.W.Layers
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Complete
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Payload
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.W.Rules

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits Spectrum DeskTheory Sharp Sharp.Protocols
open scoped NumberField

variable {K : NF} {P : Press K}

def margin (b : Basis K) : ℝ := b.archSize + |HR.rad K|

lemma margin_nonneg (b : Basis K) : 0 ≤ margin b :=
  add_nonneg b.archSize_nonneg (abs_nonneg _)

def knobs {C : ℝ} (hc : 1 ≤ C) : Constants where
  C := C
  large := hc
  overhead b := margin b + 1
  nonneg b := add_nonneg (margin_nonneg b) zero_le_one

def width (r : Request K) : ℝ := Real.log r.side + margin r.basis

lemma exp_width (r : Request K) :
    (r.side : ℝ) * margin r.basis ≤ Real.exp (width r) := by
  rw [width, Real.exp_add, Real.exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    (by positivity)

lemma wide (r : Request K) : HR.rad r.F ≤ Real.exp (width r) :=
  calc
    _ ≤ margin r.basis :=
      (le_abs_self _).trans (le_add_of_nonneg_left r.basis.archSize_nonneg)
    _ ≤ r.side * margin r.basis :=
      le_mul_of_one_le_left (margin_nonneg _) (by exact_mod_cast r.side.pos)
    _ ≤ _ := exp_width r

lemma small (r : Request K) : Small (width r) r.brick :=
  fun _ hx σ =>
    (r.basis.norm_image_le σ hx).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
        (by positivity)).trans (exp_width r))

lemma budget (r : Request K) {C : ℝ} (hc : 1 ≤ C) (g : ℝ) :
    r.order * r.band.mu * load r.F C r.band.ell r.order (width r) g <
      r.fee (knobs hc) g := by
  have h : discFactor r.order * (rdLog r.F / 2) ≤ 2 * r.F.R :=
    calc
      _ ≤ 4 * (r.F.R / 2) :=
        mul_le_mul_of_nonneg_right (disc _).2 (div_nonneg r.F.R_nonneg (by norm_num))
      _ = _ := by ring
  unfold Request.fee load
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (by positivity) r.band.mu_pos)
  refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ?_ ?_) le_rfl
  · exact add_lt_add_of_le_of_lt le_rfl (lt_add_one _)
  · exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity)


lemma from_payload [PrismAPI] {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ r : Request K, Payload P r.emb C) : Starting P (knobs hc) := by
  intro r g hg
  obtain ⟨x, tagged, mem, e, ht⟩ := h r r.band r.ratio _ r.order.pos _ (wide r)
    _ (r.basis.nonempty_cube _) (small r) g hg
  refine ⟨Slot.of x.I, ⟨x.α, x.desk, x.signal, x.inj, mem⟩, ?_, ?_, ht.trans_lt (budget r hc g)⟩
  · intro l U hu v
    obtain ⟨t, tinside, sub⟩ := hu.inside
    exact (tagged l v flat t tinside).subcell (flat.slab_cell t) hu.cell sub
  · change r.yield 0 g ≤ x.e
    rw [r.basis.log_card_cube] at e
    simpa [Request.yield, NF.deg] using e


public theorem primer :
    WAPI ∧ ∃ c : Constants, ∀ (K : NF) (P : Press K), Laws P → Starting P c := by
  have : PrismAPI := prismAPI
  have w : WAPI := wapi_of_prism
  have hr : RebateStep := by
    intro _ _ _ _ _ _ laws _
    exact WPrism.rebates
  have ha : AnalyticStep := Analytic.analyticStep
  have hg : GateStep := gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  obtain ⟨C,c,g⟩ := hg
  have pc := Studio.cutRate_pos C c
  have k : 1 ≤ paint (Studio.cutRate C c) + 1 :=
    le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans pc))
  refine ⟨w, knobs k, ?_⟩
  intro K P l
  have a := DeskTheory.Proof.harvest Zeta.basic P
  obtain ⟨gauss,dest⟩ := ha K scene P l a (hr K scene P l a)
  refine from_payload k ?_
  intro r
  have s : Studio P r.emb C := ⟨c, g K scene tripods P l r.emb⟩
  exact s.cut.payload pc le_rfl

end OAI.NumberTheory.BSD.C02.Packet
