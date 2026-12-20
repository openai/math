module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State
public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Precision allowing error compounding over tree depth. -/
def precision (P : Palette) (n : ℕ) : ℝ :=
  ((P.s.M : ℝ)^n)^4 / P.s.F

theorem prec_mono {m n : ℕ} (h : m ≤ n) : P.precision m ≤ P.precision n := by
  unfold precision
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (pow_nonneg (Nat.cast_nonneg _) _) (pow_le_pow_right₀ (by pay) h) 4) (by pay)

theorem prec_low (P : Palette) (n : ℕ) : (P.s.F : ℝ)⁻¹ ≤ P.precision n := by
  refine le_trans ?_ (prec_mono (Nat.zero_le n))
  unfold precision; rw [pow_zero,one_pow,one_div]

theorem prec_high {n : ℕ} (h : n ≤ P.s.J) :
    P.precision n ≤ 1 / (P.s.T : ℝ)^500 := by
  refine (prec_mono h).trans ?_
  unfold precision; rw [← Nat.cast_pow]
  change (P.s.T : ℝ)^4 / P.s.F ≤ _
  pay

theorem prec_succ (P : Palette) (n : ℕ) :
    P.precision (n+1) = P.precision n * (P.s.M : ℝ)^4 := by
  unfold precision
  rw [pow_succ (P.s.M : ℝ) n,mul_pow,mul_div_right_comm]

/-- Split correlation for one output. Derived in the construction from
production at an earlier state. Rate tracked via stabilized projection prices;
one-sided mixed entropy and wire bounds persist by monotonicity. -/
structure Witness (w : P.Wallet) {K I : Shape P.g} (x : Bundle P.W (K.prod I))
    (img : Bool) (s : P.Stamp) : Prop where

  rate : |s.rate - (if img then w.q.proj x else wr x - w.q.proj x)| ≤
    1 / (P.s.T : ℝ)^400
  kernel (h : img = false) :
    w.q.minusK x (s.one K) ≤ wr x +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  image (h : img = true) :
    w.q.minusI (s.one I) x ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400
  wire (h : img = true) :
    w.wire x (s.one I) ≤ s.rate +
      (K.prod I).vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400

/-- Reference stocks ready to use in this state: visible tokens realized
by abundant ordinary ports with small rate errors and split correlations. -/
structure Ready (C : P.Cabinet) (μ : P.Mask) (x : State W) (d : ℝ) : Prop where
  deep : (P.s.T : ℝ)^300 ≤ d
  plenty {t} : C.Visible t → x.w.Plenty d (μ.port t)
  sharp {t} : C.Visible t → (μ.tag t).err ≤ P.precision t.depth
  witness {f} : C.Knows f → ∀ b, Witness x.w (μ.portfolio f.input) b (μ.tag (f.child b))

namespace Ready

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ}
variable (r : Ready C μ x d)
include r

theorem mono {e : ℝ} (low : (P.s.T : ℝ)^300 ≤ e) (le : e ≤ d) :
    Ready C μ x e :=
  ⟨low, fun h => (r.plenty h).mono le, r.sharp, r.witness⟩

variable {t : P.C.Tok} {l : SlotList P.C.tokens.Slot}

theorem rich (h : C.Fits l) :
    x.w.Rich d (l.map μ.play.slot) := by
  rw [Rich, SlotList.all_map]
  refine SlotList.All.imp h ?_
  rintro (_|_)
  · exact r.plenty
  · exact id

theorem has (h : C.Fits l) (size : (l.size : ℝ) ≤ d) :
    x.w.Has (l.map μ.play.slot) :=
  (r.rich h).has size

theorem port (ht : C.Visible t) : x.w.Has (.single (.key (μ.port t))) :=
  (r.plenty ht).has (by pay [r.deep])

theorem err (ht : C.Visible t) : (μ.tag t).err ≤ 1 / (P.s.T : ℝ)^500 :=
  (r.sharp ht).trans (prec_high ht.good.2)

theorem slot_err (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    werr (μ.play.slot a) ≤ 1 / (P.s.T : ℝ)^500 := by
  cases a with
  | key t => exact r.err ha
  | aux _ => change P.s.dust ≤ _; pay

theorem total_err (h : C.Fits l) :
    (l.map μ.play.slot).total werr ≤ l.size * (1 / (P.s.T : ℝ)^500) :=
  SlotList.total_bound fun i => r.slot_err _ (h i)

theorem cap (ht : C.Visible t) : x.w.q.rkey (μ.port t) ≤ t.shape.vol :=
  x.sound.cap _ (r.port ht)

theorem rate (ht : C.Visible t) :
    |x.w.q.rkey (μ.port t) - (μ.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  (x.sound.rate_range _ (r.port ht)).trans (r.err ht)

theorem rate_low (ht : C.Visible t) :
    -(1 / (P.s.T : ℝ)^500) ≤ (μ.tag t).rate := by
  have nn : 0 ≤ x.w.q.rkey (μ.port t) := x.sound.rate_nn _ (r.port ht)
  pay [nn,r.rate ht]

theorem rate_high (ht : C.Visible t) :
    (μ.tag t).rate ≤ t.shape.vol + 1 / (P.s.T : ℝ)^500 := by
  pay [r.cap ht,r.rate ht]

theorem slot_le (a : P.C.tokens.Slot) (ha : a.All C.Visible) :
    wrate (μ.play.slot a) + werr (μ.play.slot a) ≤ (P.s.M : ℝ)^5 := by
  cases a with
  | key t =>
    change C.Visible t at ha
    change (μ.tag t).rate + (μ.tag t).err ≤ _
    pay [r.rate_high ha,r.err ha,ha.good.vol]
  | aux i =>
    change P.rate (.aux i) + P.s.dust ≤ _
    pay [P.rate_le (.aux i)]

theorem total_le (h : C.Fits l) :
    (l.map μ.play.slot).total wrate + (l.map μ.play.slot).total werr ≤
      l.size * (P.s.M : ℝ)^5 := by
  rw [← SlotList.total_add,SlotList.total_map]
  exact SlotList.total_bound fun i => r.slot_le _ (h i)

/-- Hence diagonal absorption on each visible token. -/
theorem diag (ht : C.Visible t) :
    x.w.q.diff (.single P.W (μ.port t)) (.single P.W (μ.port t)) ≤
      (μ.tag t).rate + t.shape.vol / (P.s.G : ℝ)^60 + 1 / (P.s.T : ℝ)^400 := by
  refine (x.sound.diag _ (r.plenty ht).hero ht.good.vol ?_).trans ?_

  · exact Rich.has (s := d) (fun _ => r.plenty ht)
      (by rw [SlotList.size_ofFamily,Fintype.card_fin]; pay [r.deep])
  · change (μ.tag t).rate + P.s.G * ((μ.tag t).err + P.s.fee t.shape.vol) ≤ _
    pay [r.err ht,t.shape.vol_nonneg]

end Ready

end OAI.NumberTheory.EllipticRank.Inv.Palette
