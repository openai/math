module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Coupon

/-! Finite tests of one threshold and potential estimate. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

namespace Gong
variable {H : t.Screen} {y s : ℝ} (g : Gong H y) (I : Box L)

def Setup (t : Cable B L) (I K : Box L) (α : ℝ) :=
  0 < α ∧ α < 1 ∧ t.Bridges I K (α*t.mass I*K.band.upper)

def est (t : Cable B L) (I K : Box L) (α w s : ℝ) :=
  K.band.lower * (w - K.age * (logPrime t.p + logPrime t.q) - (1-α)*t.mass I - s)

def pot (K α w s) (x) :=
  charge (t.S K w) x - g.credit K w x - est t I K α w s * rk x

abbrev next (t : Cable B L) (K : Box L) (w) (Z) (x) := x ⊓ (t.emitG K w).pull Z

def Pays (w s Z) (C : ℝ) :=
  ∀ (K α), Setup t I K α → ∀ (x), (t.S K w).Rational x →
    (t.S K w).Rational (next t K w Z x) ∧
    g.pot I K α w s (next t K w Z x) ≤ g.pot I K α w s x + C

def Leg (w s Z) := ∃ C, g.Pays I w s Z C

lemma leg_top (w s) : g.Leg I w s ⊤ := by
  use 0
  intros K α k x xr
  simpa [next] using xr


variable {g I} {e : ℝ}

lemma Leg.inf {Z Z'} (a : g.Leg I w s Z) (b : g.Leg I w s Z') :
    g.Leg I w s (Z ⊓ Z') := by
  obtain ⟨c,a⟩ := a
  obtain ⟨d,b⟩ := b
  refine ⟨c+d, fun K α k x r => ?_⟩
  rw [next,Mor.pull_inf,←inf_assoc,←add_assoc]
  obtain ⟨m,n⟩ := a K α k x r
  obtain ⟨v,u⟩ := b K α k _ m
  exact ⟨v,u.trans (by gcongr)⟩

lemma backstop (t : Cable B L) (K : Box L) (he : 0 ≤ e) (h : e ≤ w) (u Y x) :
    let q := t.check K w u e Y
    q.Charged x t.q (K.lowerDepth t.q (w-e)*(rk x-rk (q.next x))) := by
  intro q
  let d := K.lowerDepth t.q (w-e)
  have l : 0 ≤ d := depth_pos ..
  let s : Span B := ⟨t.q,0,d⟩
  have off : s.red.map (t.shorten K e w) = 0 :=
    shutoff s (t.law.damped K t.hq he h).down l l (by change d-0≤d; simp)
  change q.Charged _ _ (d * _)
  rw [show d=s.time by simp [s,Span.time,width,l]]
  apply q.charge_span s
  change _ ≤ (s.red.map (_ ≫ₐ _ ≫ₐ _)).pull _
  rw [AF.map_seq,AF.map_seq,←Mor.seq_assoc,
      s.fill (h:=t.shorten K e w) (j:=t.emit K e) (t.high K he h),
      off,Mor.zero_seq,Mor.zero_seq,Mor.zero_pull]
  exact le_top


lemma collect (hu : 0 ≤ u) (hu' : u ≤ e) (he : e ≤ w)
    {K d} (b : t.Bridges I K d) {Y} (incl : t.song I u ≤ Y) (x) :
    let q := t.check K w u e Y
    q.Total x {t.p,t.q} (d*(rk x-rk (q.next x))) := by
  intro q
  apply b.collect
  intro s J p _ j c
  have l := t.song_law I
  have m : (t.song J w) ≤ (t.song I w) := by
    rw [song,←t.law.res_emit j (hu.trans (hu'.trans he))]
    exact Mor.range_seq_le ..
  have k : ((t.S J w).map _ (t.emit J w ≫ₐ t.clip u e w)).push ⊤ ≤ Y := by
    rw [Bundle.map_seq,Mor.seq_push,Mor.push_top]
    change (t.block u e w).push _ ≤ _
    rw [t.cut u e w,Mor.seq_push]
    apply le_trans _ incl
    apply le_trans _ (l.post hu hu')
    rw [←l.pre (hu.trans hu') he]
    exact Mor.push_mono _ (Mor.push_mono _ m)
  have y := s.move k
  rw [s.top] at y
  change _ ≤ (s.red.map (_ ≫ₐ _)).pull _
  rw [←Mor.push_le_iff,AF.map_seq,←show _ ≫ₐ s.red.map (t.emit J w) = s.red.map (t.emit K w)
      from t.law.cross_emit p c (hu.trans (hu'.trans he)),
      Mor.seq_assoc,←AF.map_seq,Mor.seq_push]
  exact (Mor.push_mono _ le_top).trans y

omit [Venue B] in
lemma song_rat (t : Cable B L) (I w) : (t.T w).Rational (t.song I w) := by
  rw [song,←Mor.push_top]
  exact (t.S I w).rational_top.push _ (t.emit I w)


lemma collect_both (hu : 0 ≤ u) (hu' : u ≤ e) (he : e ≤ w)
    {K α} (k : Setup t I K α) {Y} (i : u ≤ s ∨ u ≤ s+t.mass I ∧ t.song I u ≤ Y) (x) :
    let q := t.check K w u e Y
    ∃ d, q.Total x {t.p,t.q} (d*(rk x-rk (q.next x))) ∧
      est t I K α w s ≤ K.lowerDepth t.p (e-u) + K.lowerDepth t.q (w-e) + d := by
  intro q
  have a := K.band.lower_pos.le
  have f (p r) : (r-K.age*logPrime p)*K.band.lower ≤ K.lowerDepth p r :=
    mul_le_mul_of_nonneg_right (le_max_left ..) a
  unfold est
  rcases i with i|⟨i,wider⟩
  · refine ⟨0,by rw [zero_mul]; exact Till.zero ..,?_⟩
    linarith only [f t.p (e-u),f t.q (w-e),mul_le_mul_of_nonneg_left
      (show u ≤ (1-α)*t.mass I+s by nlinarith [k.2.1,t.mass_pos I]) a]
  · refine ⟨_,collect hu hu' he k.2.2 wider x,?_⟩
    linarith only [f t.p (e-u),f t.q (w-e),mul_le_mul_of_nonneg_left i a,
      mul_le_mul_of_nonneg_left (show K.band.lower ≤ K.band.upper from Real.exp_le_exp.mpr K.band.lt.le) (mul_nonneg k.1.le (t.mass_pos I).le)]


variable (g I)

lemma leg (hu : 0 ≤ u) (hu' : u ≤ e) (he : e ≤ w)
    {Y} (h : H u ≤ Y) (r : (t.T u).Rational Y)
    (i : u ≤ s ∨ u ≤ s+t.mass I ∧ t.song I u ≤ Y) :
    g.Leg I w s ((t.block u e w).pull Y) := by
  refine ⟨charge _ Y, fun K α k x xr => ?_⟩
  let q := t.check K w u e Y
  have eq : next t K w ((t.block u e w).pull Y) x = q.next x := by
    rw [next,←Mor.seq_pull,←Bundle.map_seq]
  rw [eq]
  refine ⟨q.paid xr r,?_⟩
  obtain ⟨d,a,b⟩ := collect_both hu hu' he k i x
  have debit : Debit q.D := (t.neutral hu).nonpos
  have v := Till.settle_two (t:=q) xr r t.apart (g.bonus K hu hu' he h x)
    (backstop t K (hu.trans hu') he u Y x) a
  change _ ≤ _ + charge q.D q.y
  unfold Till.cash at v
  unfold pot
  linarith only [v,debit.nn (q.out x),mul_le_mul_of_nonneg_right b
    (sub_nonneg.mpr (rk_mono (show q.next x ≤ x from inf_le_left)))]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
