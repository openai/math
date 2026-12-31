module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Contest.Lower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Contest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Lever
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.SupportingPlane

/-!
# Feasibility for N

Requested reward from any contest is affordable, by
comparison at larger prime sets with a common steering.

## Upper comparison data

The mesh can be paid for via coverage at measured places;
no cost at extra places. Also prove the drop certificate on controls.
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

variable [SaveAPI] (g : Contest V E r) (D : Yard V r J L)

open PF.Market (flag)

def right (σ : Scale) : V.B.Pack (Reel J L g.X) :=
  V.B.mix fun p => D.swap g.x σ 0 (flag E p) (g.Q (flag E p))

def costAt (p : Nat.Primes) :=
  if p ∈ E then V.B.mean p (g.f p) + excess r else 0

omit [SaveAPI] in
lemma sum_costAt {F} (sub : E ⊆ F) :
    ∑ p ∈ F, g.costAt p = (∑ p ∈ E, V.B.mean p (g.f p)) + E.card * excess r := by
  have k : {p ∈ F | p ∈ E} = E := by ext; simpa using @sub _
  simp only [costAt, ← Finset.sum_filter,k, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]


lemma upper (p) {ε} (he : 0 < ε) :
    ∀ᶠ σ in through, V.B.av p (g.right D σ) ≤
      (((D.A σ 0).avg p + Fintype.card J * g.costAt p + ε : ℝ) : EReal) := by
  simp -implicitDefEqProofs only [right,Samples.av_mix,flag,costAt]
  split_ifs with hp
  · filter_upwards [D.upper g.x g.valid g.Q hp he] with σ k
    let n : ℝ := Fintype.card J
    let c := n * excess r + ε
    let h (i) := (D.A σ 0).heat p i + n * g.f p i + c
    have hb : HasBound h := (((D.sound.base σ).bounded p).add
      ((HasBound.const _).mul (g.bounded p hp))).add (HasBound.const _)
    have eq : V.B.mean p h = (D.A σ 0).avg p + Fintype.card J *
        (V.B.mean p (g.f p) + excess r) + ε := by
      simp [h,Pad.avg,Mean.add,Mean.const_mul,c,n]; ring
    rw [← eq,← (V.B.mean p).upper_coe hb,Samples.av_eq]
    apply (V.B.mean p).upper_mono
    intro i
    apply (Probe.price_mono (k i)).trans
    rw [Probe.price_shift,Yard.blank,D.lay_sample,(D.sound.base _).sample_eq]
    dsimp only [h]
    rw [EReal.coe_add (_ + _) c, EReal.coe_add, EReal.coe_mul]
    rw [show n = Fintype.card J from rfl,EReal.coe_natCast]
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (g.dominates p hp i) (Nat.cast_nonneg' _))) le_rfl
  · filter_upwards with σ
    let x (t) := g.Q t * (g.x.border V t).pack
    have hx : V.M.Dil x := g.link.right.mul g.x.border_straight.dil
    rw [D.swap_zero,mul_zero,add_zero,EReal.coe_add, ← (D.sound.base σ).av_eq]
    apply le_trans _ (show _ ≤ _ from
      (add_zero _).symm.trans_le (add_le_add le_rfl (EReal.coe_nonneg.mpr he.le)))
    apply V.B.av_le_av
    intro i
    rw [Yard.blank,D.lay_sample]
    exact (add_le_add le_rfl (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg' _)
      ((V.B.le_price (x 0) p i).trans (price_collapse hx)))).trans_eq (add_zero _)


lemma drop {a H c} (hb : Badge D.A a H c) {t} (ht : 0 ≤ t) :
    Reaches through (fun σ => g.quote D σ 0 t - g.quote D σ (-1) t) a := by
  obtain ⟨k,hk⟩ := g.headroom D ht
  suffices Reaches through (fun σ => g.quote D σ (-0) t - g.quote D σ (-1) t) a by simpa
  apply credit_at_one through (fun σ d => g.quote D σ (-d) t) a
    (k - Fintype.card J * g.core t)
  · intro d hd ε he
    filter_upwards [hb.drop d hd ε he] with σ h
    have lo := g.base_lo D σ le_rfl ht
    rw [g.price_quote D σ le_rfl ht,EReal.coe_le_coe_iff] at lo
    rw [neg_zero]
    linarith [hk σ (-d) (neg_nonpos.mpr hd.le)]
  · intro w d hw hd
    filter_upwards with σ
    have h := (D.swap_control g.x σ ht
      (show -(w*d) = (1-w)* -0+w*(-d) by ring) (.const (g.P t))).price hw
    change V.B.price (g.print D σ _ t) ≤ _ * V.B.price (g.print D σ (-0) t) +
      _ * V.B.price (g.print D σ (-d) t) at h
    rwa [g.price_quote D σ (neg_nonpos.mpr (mul_nonneg hw.1 hd.le)) ht,
      g.price_quote D σ (neg_nonpos.mpr le_rfl) ht, g.price_quote D σ (neg_nonpos.mpr hd.le) ht,
      ← EReal.coe_mul,← EReal.coe_mul, ← EReal.coe_add,EReal.coe_le_coe_iff] at h


section Slope

variable [Nonempty J] {G : Type} [AddCommGroup G] [Module ℝ G]
    {t : ℝ} (ht : 0 < t) {p : G → V.B.Pack g.X}

omit [VerticalSystem] [SaveAPI] in
private lemma strip_stat (n a b c tau l : ℝ) (hn : 0 < n) (x y : EReal)
    (support : (a : EReal) + l ≤ x)
    (start : ((c+n*b : ℝ) : EReal) ≤ (a : EReal) + (n*tau : ℝ))
    (finish : x ≤ (c : EReal) + n * y) :
    (b : EReal) + (n⁻¹*l : ℝ) ≤ y + tau := by
  rw [← EReal.coe_add]
  by_contra! k
  obtain ⟨m,km,mk⟩ := EReal.exists_between_coe_real k
  have yl : y ≤ ((m-tau : ℝ) : EReal) := by
    rw [sub_eq_add_neg,EReal.coe_add]
    refine le_trans ?_ (add_le_add km.le le_rfl)
    rw [add_assoc,← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
  have low := (support.trans finish).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left yl
    (EReal.coe_nonneg.mpr hn.le)))
  rw [← EReal.coe_add,EReal.coe_le_coe_iff] at start
  rw [← EReal.coe_add,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff] at low
  rw [EReal.coe_lt_coe_iff] at mk
  field_simp at mk
  linarith


include ht

lemma slope (σ) (he : p 0 = g.P t) (m : G →ₗ[ℝ] ℝ)
    (hm : ∀ v, (g.quote D σ 0 t : EReal) + m v ≤
      V.B.price (D.swap g.x σ 0 t (p v))) :
    V.M.Slope p (g.records t) (t*g.Δ) ((Fintype.card J : ℝ)⁻¹ • m) := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro v c hv
    rw [he] at hv
    have k := (hm v).trans (V.B.price_mono (D.swap_shift g.x σ 0 t hv))
    rw [Samples.price_shift, ← print,g.price_quote D σ le_rfl ht.le,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at k
    exact (inv_mul_le_iff₀ hn).mpr (le_of_add_le_add_left k)
  · intro v hv
    let a := D.shoot σ 0 t
    have ha := D.shoot_nice σ le_rfl ht.le
    rw [he,g.price_cost ht.le]
    apply strip_stat n _ _ a.rate _ _ hn _ _ (hm v)
    · have lo := V.B.price_mono (D.draft_shift g.x σ 0 (g.x.toll g.tol ht) t)
      rw [D.decouple,mul_assoc,g.x.pack_ext, Samples.price_shift,
          ← records, ← Yard.swap, ← print] at lo
      rw [D.lay_price _ ha.ok ((g.link.left.mul g.dil_records).regular ht.le),
        ha.price_eq,g.price_cost ht.le,g.price_quote D σ le_rfl ht.le,
        ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add] at lo
      exact lo

    · have hi := V.B.price_mono (Pad.mul_pack (D.swap g.x σ 0 t (p v))
        (D.stampPad σ (g.x.aux V t)))
      rw [D.stamp_pack,D.decouple_ext,← records,
        D.lay_price _ ha.ok (hv.mul (g.dil_records.regular ht.le)), ha.price_eq,
        ← EReal.coe_natCast] at hi
      exact hi


variable {F : Finset Nat.Primes} {Q : V.B.Pack g.X}

omit [VerticalSystem] [SaveAPI] ht in
private lemma is_pair (w : Weight Bool) : ∃ t h, w = Weight.pair t h := by
  rcases w with ⟨w,h,s⟩
  simp [finsum_eq_sum_of_fintype] at s
  refine ⟨w true, ⟨h _,by linarith [h false]⟩,?_⟩
  simp [Weight.pair]
  funext b; cases b <;> simp
  linarith

omit [Fintype I] [Nonempty J] [SaveAPI] ht in
private lemma control_bow
    (hc : V.M.Calibrated F (g.P t) Q (g.records t) (t*g.Δ) g.fee p)
    (a : ℝ) (x y : G) :
    Bow V a (p ((1-a) • x + a • y)) (p x) (p y) := by
  intro ha
  simpa [Weight.pair_bary,apply_ite] using
    hc.blend (.pair a ha) (fun i => if i then y else x)


lemma steer (σ)
    (hc : V.M.Calibrated F (g.P t) Q (g.records t) (t*g.Δ) g.fee p)
    {ε} (he : 0 < ε) :
    ∃ (k : ℝ → V.B.Pack g.X) (b : ℝ), k 0 = g.P t ∧
      V.M.Compare F k Q (g.fee+b+ε) ∧
      ∀ d, 0 < d →
        ((g.quote D σ 0 t + d * (g.quote D σ 0 t - g.quote D σ (-1) t +
          Fintype.card J * b) : ℝ) : EReal) ≤ V.B.price (D.swap g.x σ d t (k d)) := by
  let f v := V.B.price (D.swap g.x σ 0 t (p v))
  have eq : f 0 = (g.quote D σ 0 t : EReal) := by
    dsimp [f]; rw [hc.zero]; exact g.price_quote D σ le_rfl ht.le
  obtain ⟨m,hm⟩ := PF.exists_support f (by rw [eq]; exact EReal.bot_lt_coe _)
    (by
      intro w v
      obtain ⟨a,h,rfl⟩ := is_pair w
      rw [Weight.pair_bary,Weight.pair_ebary]
      exact (D.swap_control g.x σ ht.le (show 0 = (1-a)*0+a*0 by ring)
        (g.control_bow hc _ _ _)).price h)
    (fun v => (hc.regular v).mono fun d hd => (D.swap_reg g.x σ le_rfl ht.le hd).lt_top)
  rw [eq] at hm
  obtain ⟨x,hx⟩ := hc.calibrate
    (by rw [hc.zero,g.price_cost ht.le]; exact EReal.bot_lt_coe _) _
    (g.slope D ht σ hc.zero m hm) _ he

  refine ⟨_,(Fintype.card J : ℝ)⁻¹ * m x,by rw [zero_smul,hc.zero],hx,?_⟩
  intro d hd
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  let a := 1 / (1+d)
  have ha : a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold a; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  apply Desk.against hd ha rfl
    (D.swap_control g.x σ ht.le
      (show 0 = (1-a) * (-1) + a*d by unfold a; field_simp; ring)
      (g.control_bow hc a 0 (d • x)) ha)
  · rw [hc.zero, ← print,g.price_quote D σ (by norm_num) ht.le,sub_sub_cancel]
  · rw [smul_zero,zero_add, ← mul_smul]
    have k := hm ((a*d) • x)
    rw [map_smul,smul_eq_mul,← EReal.coe_add] at k
    exact k

end Slope


open PF.Market (sum_flag flag_nn)

variable {F : Finset Nat.Primes} {a H c : ℝ}

/-- Apply comparison at scales before stripping; steering loss arbitrary. -/
lemma local_bound [Nonempty J] (sub : E ⊆ F)
    (σ) (cap) (ha : V.M.Compare F (fun d => (D.A σ d).pack) (D.A σ 0).pack cap)
    (f : Nat.Primes → ℝ) (hf : ∀ p ∈ F, V.B.av p (g.right D σ) ≤ f p) :
    let t := E.card / (F.card : ℝ)
    F.card * g.quote D σ 0 t + (g.quote D σ 0 t - g.quote D σ (-1) t)
      ≤ (∑ p ∈ F, f p) + cap + Fintype.card J * g.fee := by
  intro t
  have hE : E.Nonempty := ⟨_,g.mem⟩
  have hF := hE.mono sub
  have ht : 0 < t :=
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hE))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hF))
  obtain ⟨G,_,_,p,hc⟩ := g.link.certified F hE sub
  apply le_of_forall_pos_le_add
  intro ε he
  have n : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨k,b,k0,cp,steer⟩ := g.steer D ht σ hc (div_pos he n)

  have kn := compare_bound hF
    (D.swap_compare g.x σ hF (fun _ _ => flag_nn ..) (sum_flag sub) ha cp)
    (by rw [k0]; exact g.price_quote D σ le_rfl ht.le)
    ((eventually_mem_nhdsWithin).mono steer) hf
  change F.card * g.quote D σ 0 t + _ ≤ _ at kn
  linarith [mul_div_cancel₀ ε n.ne']

lemma fixed_bound [Nonempty J] (hb : Badge D.A a H c) (sub : E ⊆ F)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in through,
      V.M.Compare F (fun d => (D.A σ d).pack) (D.A σ 0).pack (H+a+ε))
    (hp : Reaches through (fun σ => bill F (D.A σ 0)) (H-c)) :
    E.card * g.goal D ≤ c + Fintype.card J * ((∑ p ∈ F, g.costAt p) + g.fee) := by
  let t := E.card / (F.card : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have n : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,sub g.mem⟩)
  apply le_of_forall_pos_le_add
  intro r hr
  let ε := r/(3+2*F.card)
  have he : 0 < ε := by unfold ε; positivity

  obtain ⟨σ,q,d,pay,cap,up⟩ := ((g.reaches D ⟨_,_,hb⟩ ht ε he).and
    ((g.drop D hb ht ε he).and ((hp ε he).and ((hc ε he).and
      ((eventually_all_finset F).mpr fun p _ => g.upper D p he))))).exists
  have h := g.local_bound D sub σ _ cap _ up
  dsimp only at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  change F.card * g.quote D σ 0 t + (g.quote D σ 0 t - g.quote D σ (-1) t) ≤ _ at h
  simp only [bill,Pad.loss,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at pay
  rw [← show (F.card : ℝ)*t = E.card from mul_div_cancel₀ _ n.ne',
      ← show ε*(3+2*F.card)=r from div_mul_cancel₀ _ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left q n.le]


/-- Feasibility with disjoint jobs in a common reserve. -/
theorem feasible (hb : Budget D.A c) :
    ∑ j, (g.stake - E.card * (excess r - (D.job j).lower)) ≤ c := by
  cases isEmpty_or_nonempty J
  · simpa using hb.nonneg
  obtain ⟨a,H,hb⟩ := hb
  obtain ⟨F,hc,hp,sub⟩ :=
    (hb.comparison.and (hb.paid.and (eventually_ge_atTop E))).exists
  have h := g.fixed_bound D hb sub hc hp
  rw [goal,g.sum_costAt sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const, Finset.card_univ, nsmul_eq_mul,nsmul_eq_mul,
    stake,← Yard.lower]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end Contest


end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
