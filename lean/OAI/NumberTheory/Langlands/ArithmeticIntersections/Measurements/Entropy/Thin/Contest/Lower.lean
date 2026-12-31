module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Contest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale.Cold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Supporting lower price of substitution

First recover local lower price at z: with short auxiliary displacement
the incremental cost of moving meshes from zero to the short displacement
is an independent reserve cost, which we estimate in the warm view.
Extrapolate and then remove the short displacement (and branch tests).

Strip scaling via the cold-price lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {I J L : Type}
  [Fintype I] [Fintype J] [Finite L] [Nonempty L]
  {r : I → Request} {E : Finset Nat.Primes}

namespace Contest

variable (g : Contest V E r) (D : Yard V r J L)

def aux (t) := g.dataAt g.z * (g.x.aux V t).pack

lemma aux_tax {t} (ht : 0 ≤ t) :
    g.aux t ≤ V.B.shift (g.dataAt g.z) (t*g.x.span : ℝ) := by
  rw [aux,g.data_eq,base]
  set a := g.P g.z
  set b := (g.x.border V g.z).pack
  set c := (g.x.branch V g.z).pack
  rw [show a*b*c = (a*c)*b from by ac_rfl,mul_assoc]
  exact (g.x.aux_short _ ht).keep.with_pack _

lemma aux_sealed (t) : g.aux t * (g.x.aux V 0).pack = g.aux t := by
  have h : g.dataAt g.z * (g.x.aux V 0).pack = g.dataAt g.z := by
    rw [g.data_eq,mul_right_comm,base,Yard.sealed _ _ (g.x.aux_zero _)]
  rw [aux,mul_right_comm,h]


variable [SaveAPI]

lemma aux_heat {p i t} (hp : g.τ ≤ (g.dataAt g.z p i).price) (ht : 0 ≤ t) :
    ∃ a : ℝ, g.τ ≤ a ∧ (g.aux t p i).price = a := by
  have lo : g.τ ≤ (g.aux t p i).price := hp.trans (Probe.price_mono (Pad.mul_pack _ _ p i))
  have hi := (V.B.le_price (g.aux t) p i).trans (V.B.price_mono
    ((g.aux_tax ht).trans (V.B.shift_mono (g.data_le _) le_rfl)))
  rw [Samples.price_shift,g.price_cost g.pos.le, ← EReal.coe_add] at hi
  have e := firm lo (hi.trans_lt (EReal.coe_lt_top _))
  exact ⟨_,EReal.coe_le_coe_iff.mp (lo.trans_eq e),e⟩

lemma draft_slide {p i} (hp : g.τ ≤ (g.dataAt g.z p i).price)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (σ b)
    (k : (D.A σ 0).heat p i + w*b ≤ (D.shoot σ 0 (w*g.z)).heat p i) :
    (((D.A σ 0).heat p i + Fintype.card J * g.τ + b : ℝ) : EReal) ≤
      (D.draft g.x σ 0 (g.aux (w*g.z)) g.z p i).price := by
  let t := w*g.z
  have ht : 0 ≤ t := (mul_pos hw g.pos).le
  obtain ⟨a,ha,eq⟩ := g.aux_heat hp ht
  refine le_trans ?_ (slide (a := (D.A σ 0).heat p i + Fintype.card J * a)
    (b := b) hw hw1 ((D.draft_move g.x σ 0 (g.aux t) le_rfl g.pos.le
      (show t = (1-w)*0+w*g.z by simp [t])).sample ⟨hw.le,hw1⟩ p i) ?_ ?_)

  · rw [EReal.coe_le_coe_iff]; gcongr
  · rw [D.shut _ _ _ _ (g.aux_sealed t), Yard.blank,D.lay_sample,(D.sound.base σ).sample_eq,eq]
    simp
  · rw [Contest.aux, D.decouple, ← Contest.aux,D.lay_sample,eq,
      (D.shoot_nice σ le_rfl ht).sample_eq, ← EReal.coe_natCast, ← EReal.coe_mul,
      ← EReal.coe_add,EReal.coe_le_coe_iff]
    linarith

lemma cut (w : DView V) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ σ in through,
      (D.draft g.x σ 0 (g.aux t) g.z w.p (w.i σ)).price ≤
        (g.print D σ 0 g.z w.p (w.i σ)).price + (ε + Fintype.card J * (t*g.x.span) : ℝ) := by
  filter_upwards [D.recover g.x g.valid (g.P g.z) g.z w he] with σ k
  have lo := Probe.price_mono (D.draft_shift g.x σ 0 (g.aux_tax ht) g.z w.p (w.i σ))
  rw [Samples.shift,Probe.price_shift,g.data_eq,D.draft_mul] at lo
  apply lo.trans
  rw [EReal.coe_add,← add_assoc]
  apply add_le_add _ le_rfl
  exact (Probe.price_mono k).trans_eq (Probe.price_shift ..)


/-- Target cold marginal. -/
def goal : ℝ := Fintype.card J * (g.τ / g.z) + D.lower

omit [VerticalSystem] [SaveAPI] in
private lemma tiny (a : ℝ) {e} (h : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r*a ≤ e := by
  rcases le_or_gt a e with k | k
  · exact ⟨1, by simp [k]⟩
  · exact ⟨e/a, div_pos h (h.trans k), (div_le_one (h.trans k)).mpr k.le,
      (div_mul_cancel₀ _ (h.trans k).ne').le⟩

lemma heat_z (w : DView V) (hw : Warm D.A w) (hp : w.p ∈ E)
    (h : ∀ σ, g.τ ≤ (g.dataAt g.z w.p (w.i σ)).price)
    {ε} (he : 0 < ε) :
    ∀ᶠ σ in through, (((D.A σ 0).heat w.p (w.i σ) + g.z * g.goal D - ε : ℝ) : EReal) ≤
      (g.print D σ 0 g.z w.p (w.i σ)).price := by
  have hh : 0 < ε / 3 := by positivity
  obtain ⟨u,hu,h1,cost⟩ := tiny (Fintype.card J * g.z * g.x.span) hh
  have t := (mul_pos hu g.pos).le
  filter_upwards [g.cut D w t hh,D.hot g.valid w hp t hw _ (mul_pos hu hh)]
    with σ k a
  have p := roll_down ((g.draft_slide D (h σ) hu h1 σ (g.z*D.lower-ε/3)
    (by linarith)).trans k)
  refine le_trans ?_ p
  rw [EReal.coe_le_coe_iff, goal]
  linarith [congrArg (fun x : ℝ => Fintype.card J * x) (div_mul_cancel₀ g.τ g.pos.ne')]


lemma heat_zero (σ p i) :
    (g.print D σ 0 0 p i).price ≤ (D.A σ 0).heat p i := by
  rw [print,D.swap_zero,Yard.blank,D.lay_sample,(D.sound.base σ).sample_eq]
  have k := (V.B.le_price (g.base 0) p i).trans_eq g.zero
  exact (add_le_add le_rfl (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg' _) k)).trans_eq
    (add_zero _)

lemma distant (w : DView V) (hw : Warm D.A w) (hp : w.p ∈ E)
    (h : ∀ σ, g.τ ≤ (g.dataAt g.z w.p (w.i σ)).price)
    {t} (ht : g.z ≤ t) :
    Reaches through (fun σ => g.quote D σ 0 t - (D.A σ 0).heat w.p (w.i σ)) (t * g.goal D) := by
  have ht0 := g.pos.trans_le ht
  let u := g.z/t
  have up : 0 < u := div_pos g.pos ht0
  have u1 : u ≤ 1 := (div_le_one ht0).mpr ht
  have mul : u*t=g.z := div_mul_cancel₀ _ ht0.ne'
  intro ε he
  filter_upwards [g.heat_z D w hw hp h (mul_pos up he)] with σ hz
  have b := (D.swap_arc g.x (show σ = (1-u) • σ + u • σ by rw [← add_smul]; simp)
    g.link.left le_rfl ht0.le (show g.z = (1-u)*0+u*t by rw [mul]; ring)).sample
    ⟨up.le,u1⟩ w.p (w.i σ)

  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff, ← g.price_quote D σ le_rfl ht0.le]
  refine le_trans ?_ (V.B.le_price _ w.p (w.i σ))
  apply slide up u1 b (g.heat_zero ..)
  rw [mul_sub, ← mul_assoc, mul, ← add_sub_assoc]
  exact hz

private lemma quote_scale (σ) {t c} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    g.quote D (c • σ) 0 (c*t) = c * g.quote D σ 0 t := by
  rcases hc.eq_or_lt with rfl | hc
  · have q := D.sound.shape.rate_scale D.sound.base σ (show (0:ℝ) ≤ 0 by rfl)
    rw [zero_mul,zero_mul,g.quote_zero _ _ le_rfl]
    simpa using q
  · rw [← EReal.coe_eq_coe_iff, EReal.coe_mul, ← g.price_quote D _ le_rfl ht,
      ← g.price_quote D _ le_rfl (mul_nonneg hc.le ht)]
    simpa [print] using (D.swap_dil g.x σ g.link.left ht).homogeneous hc

private lemma cold : Scale.Cold (fun σ t => g.quote D σ 0 t) where
  mul_nonneg := g.quote_scale D
  lower ht := ⟨_,fun σ => by
    have k := g.base_lo D σ le_rfl ht
    rw [g.price_quote D σ le_rfl ht,EReal.coe_le_coe_iff] at k
    rw [g.quote_zero D σ le_rfl]
    exact (le_sub_iff_add_le').mpr k⟩

  add_le σ δ x y hx hy := by
    have h := (D.swap_arc g.x (show (1/2:ℝ) • (σ+δ) = (1-1/2:ℝ) • σ + (1/2:ℝ) • δ by
       rw [smul_add]; norm_num)
      g.link.left hx hy (show 1/2*(x+y) = (1-1/2)*x+1/2*y by ring)).price (by norm_num)
    have hx' := add_nonneg hx hy
    have half : 0 ≤ (1/2:ℝ) := by norm_num
    change V.B.price (g.print D _ _ _) ≤ _ * V.B.price (g.print D _ _ _) +
      _ * V.B.price (g.print D _ _ _) at h
    rw [g.price_quote D σ le_rfl hx,g.price_quote D δ le_rfl hy,
      g.price_quote D _ le_rfl (mul_nonneg half hx'),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,EReal.coe_le_coe_iff,
      g.quote_scale D _ hx' half] at h
    linarith


lemma reaches {c} (hb : Budget D.A c) {t} (ht : 0 ≤ t) :
    Reaches through (fun σ => g.quote D σ 0 t - (D.A σ 0).rate) (t * g.goal D) := by
  have hd : Sparse (fun σ t => g.quote D σ 0 t) :=
    (D.swap_sparse g.x g.P).map (fun x t => (V.B.price (x t)).toReal)
  obtain ⟨n,hn⟩ := hd.exists
  obtain ⟨e,he⟩ := (g.cold D).exists_slope hn
  simp_rw [fun σ => g.quote_zero D σ le_rfl] at he
  obtain ⟨i,hw,hi⟩ := hb.pick g.mass
  let w : DView V := ⟨g.p,i⟩
  obtain ⟨k,hk⟩ := hw
  have b : g.goal D ≤ e := by
    by_contra! bad
    obtain ⟨u,hu,hv⟩ := ((eventually_ge_atTop g.z).and
      (eventually_gt_atTop (k/(g.goal D - e)))).exists
    have h : Reaches through (fun σ => g.quote D σ 0 u - (D.A σ 0).rate)
        (u*g.goal D-k) := by
      intro ε hp
      filter_upwards [g.distant D w ⟨k,hk⟩ g.mem hi hu ε hp,hk] with σ a b
      linarith
    have v := h.le (he (g.pos.trans_le hu).le)
    linarith [(div_lt_iff₀ (sub_pos.mpr bad)).mp hv]
  exact (Reaches.of_tendsto (he ht)).lower (mul_le_mul_of_nonneg_left b ht)

end Contest

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
