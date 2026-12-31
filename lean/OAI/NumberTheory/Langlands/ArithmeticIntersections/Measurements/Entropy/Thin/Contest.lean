module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Yard.Draft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Contests

A comparison problem with budget, majorants and support event.
Requested net reward is `Contest.stake`. Establish real ordinary
and substituted supporting base generic prices.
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

section
omit [VerticalSystem]


lemma roll_down {x : EReal} {a b : ℝ} (h : (a : EReal) ≤ x + b) :
    ((a - b : ℝ) : EReal) ≤ x := by
  rw [sub_eq_add_neg,EReal.coe_add]
  refine (add_le_add_left h _).trans_eq ?_
  rw [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]

lemma firm {x : EReal} {a : ℝ} (h : (a : EReal) ≤ x) (k : x < ⊤) : x = x.toReal :=
  (EReal.coe_toReal k.ne (ne_bot_of_le_ne_bot (by simp) h)).symm

/-- From interpolation with weight t>0, propagate an affine lower bound. -/
lemma slide {x y z : EReal} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h : z ≤ ((1-t : ℝ) : EReal) * x + t * y)
    {a b : ℝ} (hx : x ≤ a) (hz : ((a + t*b : ℝ) : EReal) ≤ z) :
    ((a+b : ℝ) : EReal) ≤ y := by
  by_contra! k
  obtain ⟨c,kc,ck⟩ := EReal.exists_between_coe_real k
  have l := (hz.trans h).trans (add_le_add
    (mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht1)))
    (mul_le_mul_of_nonneg_left kc.le (EReal.coe_nonneg.mpr ht.le)))
  rw [← EReal.coe_mul,← EReal.coe_mul, ← EReal.coe_add,EReal.coe_le_coe_iff] at l
  linarith [mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp ck) ht]

end


section Dil
variable {X : Type} [Finite X] {p : ℝ → V.B.Pack X} (h : V.M.Dil p)
include h

lemma price_collapse : V.B.price (p 0) ≤ 0 := by
  rcases eq_or_ne (V.B.price (p 0)) ⊥ with k | k
  · rw [k]; exact bot_le
  generalize hz : V.B.price (p 0) = z
  let a := z.toReal
  have e : z = a := (EReal.coe_toReal (hz ▸ (h.regular le_rfl).lt_top.ne) (hz ▸ k)).symm
  have g := h.price (by norm_num : (0:ℝ) < 2) (by rfl : (0:ℝ) ≤ 0)
  rw [mul_zero,hz,e, ← EReal.coe_mul,EReal.coe_eq_coe_iff] at g
  rw [e,EReal.coe_nonpos]
  linarith

lemma price_zero {s a : ℝ} (hs : 0 < s) (e : V.B.price (p s) = a) : V.B.price (p 0) = 0 := by
  let t : ℝ := 1/2
  have k := (Bow.dil h (show (0:ℝ) ≤ 2*s by positivity)
    (show (0:ℝ) ≤ 0 from le_rfl)
    (show s = (1-t)*(2*s)+t*0 by unfold t; ring)).price (by norm_num [t])
  rw [h.price (by norm_num) hs.le,e, ← EReal.coe_mul] at k
  refine (price_collapse h).antisymm ?_

  have w := slide (by norm_num [t]) (by norm_num [t]) k le_rfl
    (show ((2*a + t*(-(2*a)) : ℝ) : EReal) ≤ a by rw [EReal.coe_le_coe_iff]; dsimp [t]; linarith)
  simpa using w

lemma ray_real {s a : ℝ} (hs : 0 < s) (k : (a : EReal) ≤ V.B.price (p s)) {t} (ht : 0 ≤ t) :
    V.B.price (p t) = (V.B.price (p t)).toReal := by
  have e := firm k (h.regular hs.le).lt_top
  rcases ht.eq_or_lt with rfl | ht
  · rw [price_zero h hs e]; rfl
  · have f := h.price (div_pos ht hs) hs.le
    rw [div_mul_cancel₀ _ hs.ne', e, ← EReal.coe_mul] at f
    rw [f,EReal.toReal_coe]

end Dil


namespace Contest

variable (g : Contest V E r)

def base (t) := g.P t * (g.x.border V t).pack
def dataAt (t) := read V.B V.ap g.x g.P t
def records (t) := extensions V.B V.ap g.x t

lemma dil_base : V.M.Dil g.base :=
  g.link.left.mul g.x.border_straight.dil

lemma dil_records : V.M.Dil g.records :=
  extensions_dil ..

lemma data_eq (t) : g.dataAt t = g.base t * (g.x.branch V t).pack :=
  g.x.read_as ..

lemma records_eq (t) : g.P t * g.records t = g.base t * (g.x.aux V t).pack := by
  rw [base,mul_assoc,g.x.pack_ext]; rfl

variable [SaveAPI]

lemma data_le (t) : g.dataAt t ≤ g.P t * g.records t := by
  rw [g.data_eq, g.records_eq, base,mul_assoc,mul_assoc,← Pad.pack_sup, ← Pad.pack_sup]
  exact pack_mul_mono le_rfl (Pad.pack_mono (sup_le le_sup_left (g.x.branch_le g.valid _)))

lemma paid {t} (ht : 0 < t) :
    g.P t * g.records t ≤ V.B.shift (g.base t) (t * g.Δ : ℝ) := by
  rw [g.records_eq]
  exact g.x.toll g.tol ht


lemma lo_ext : (g.τ : EReal) ≤ V.B.price (g.P g.z * g.records g.z) := by
  have h : {i | g.τ ≤ (g.dataAt g.z g.p i).price}.Nonempty := by
    have hm := g.mass
    by_contra h
    have k := Set.not_nonempty_iff_eq_empty.mp h
    unfold dataAt at k
    simp [k] at hm
  obtain ⟨i,hi⟩ := h
  exact ((show _ ≤ (g.dataAt g.z g.p i).price from hi).trans (V.B.le_price ..)).trans
    (V.B.price_mono (g.data_le _))

def core (t) := (V.B.price (g.base t)).toReal
def cost (t) := (V.B.price (g.P t * g.records t)).toReal

lemma price_base {t} (ht : 0 ≤ t) : V.B.price (g.base t) = g.core t := by
  have k := g.lo_ext.trans (V.B.price_mono (g.paid g.pos))
  rw [Samples.price_shift] at k
  exact ray_real g.dil_base g.pos (roll_down k) ht

lemma zero : V.B.price (g.base 0) = 0 :=
  price_zero g.dil_base g.pos (g.price_base g.pos.le)

lemma price_cost {t} (ht : 0 ≤ t) : V.B.price (g.P t * g.records t) = g.cost t :=
  ray_real (g.link.left.mul g.dil_records) g.pos g.lo_ext ht

variable (D : Yard V r J L)

def print (σ d t) := D.swap g.x σ d t (g.P t)
def quote (σ d t) := (V.B.price (g.print D σ d t)).toReal


lemma base_lo (σ) {d t} (hd : d ≤ 0) (ht : 0 ≤ t) :
    (((D.A σ d).rate + Fintype.card J * g.core t : ℝ) : EReal) ≤
      V.B.price (g.print D σ d t) := by
  refine le_trans ?_ (V.B.price_mono (D.blank_le g.x σ d (g.base t) t))
  rw [Yard.blank,D.lay_price _ (D.sound.ok σ d hd) (g.dil_base.regular ht),
    (D.sound.nice σ d hd).price_eq,g.price_base ht]
  simp

lemma price_quote (σ) {d t} (hd : d ≤ 0) (ht : 0 ≤ t) :
    V.B.price (g.print D σ d t) = g.quote D σ d t :=
  firm (g.base_lo D σ hd ht)
    (D.swap_reg g.x σ hd ht (g.link.left.regular ht)).lt_top

lemma quote_zero (σ) {d} (hd : d ≤ 0) : g.quote D σ d 0 = (D.A σ d).rate := by
  rw [← EReal.coe_eq_coe_iff, ← g.price_quote D σ hd le_rfl,print,D.swap_zero,Yard.blank]
  change V.B.price (D.lay _ _ (g.base 0)) = _
  rw [D.lay_price _ (D.sound.ok σ d hd) (g.dil_base.regular le_rfl),g.zero,
    mul_zero,add_zero]
  exact (D.sound.nice σ d hd).price_eq


omit [SaveAPI] in
private lemma sprig_fee (t : ℝ) : ∃ c, ∀ σ d, Pays (D.A σ d) (D.shoot σ d t) c := by
  let fee j i := dist ((0:ℝ) • (r i).v) (t • (r i).v) * (info (spiral ((D.job j).y i))).size
  refine ⟨∑ j, ∑ i, fee j i, fun σ d => Pays.keep ?_⟩
  simp only [plates, Pad.vert_iSup]
  refine Pays.iSup fun j => Pays.iSup fun i => Pays.have_more ?_ (D.sprig_at σ d j i)
  exact (pay_record V.ap _ _ (info (spiral ((D.job j).y i)))).vert _

lemma headroom {t} (ht : 0 ≤ t) :
    ∃ c, ∀ σ d, d ≤ 0 → g.quote D σ d t ≤ (D.A σ d).rate + c := by
  obtain ⟨c,hc⟩ := sprig_fee D t
  refine ⟨c + Fintype.card J * g.cost t,fun σ d hd => ?_⟩
  rw [← add_assoc]
  apply le_trans _ (add_le_add ((hc σ d).rate (D.sound.nice σ d hd)
    (D.shoot_nice σ hd ht)) le_rfl)
  rw [← EReal.coe_le_coe_iff, ← g.price_quote D σ hd ht]
  have h := Pad.mul_pack (g.print D σ d t) (D.stampPad σ (g.x.aux V t))
  rw [D.stamp_pack,print,D.decouple_ext] at h
  apply (V.B.price_mono h).trans
  change V.B.price (D.lay _ _ (g.P t * g.records t)) ≤ _
  rw [D.lay_price _ (D.shoot_nice σ hd ht).ok ((g.link.left.mul g.dil_records).regular ht),
    (D.shoot_nice σ hd ht).price_eq,g.price_cost ht]
  simp

end Contest


end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
