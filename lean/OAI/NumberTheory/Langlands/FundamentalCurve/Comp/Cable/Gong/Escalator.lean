module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Tone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong.Leg

/-! High tests up an escalator of thresholds. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

namespace Gong
variable {H : t.Screen} {y s : ℝ} (g : Gong H y) (I : Box L)

variable {N d : ℝ}

abbrev run (t : Cable B L) (K : Box L) (n : ℕ) (d w : ℝ) (Z : ℕ → (t.T w).Cut) :=
  ∑ i ∈ Finset.range n, d * rk ((t.emitG K w).pull (Z i))

lemma climb (n : ℕ) (hd : 0 ≤ d) {Z : ℕ → (t.T w).Cut}
    (h : ∀ i : ℕ, i < n → g.Leg I w (i*d) (Z i)) :
    ∃ C, ∀ K α, Setup t I K α →
      ∃ x, (t.S K w).Rational x ∧
        g.pot I K α w (n*d) x ≤ g.pot I K α w 0 ⊤ + C + K.band.lower * run t K n d w Z := by
  induction n with
  | zero =>
    exact ⟨0,fun K α _ => ⟨⊤,Bundle.rational_top _,by simp [run]⟩⟩
  | succ n ih =>
    obtain ⟨C,a⟩ := ih fun i j => h i (by omega)
    obtain ⟨D,b⟩ := h n (by omega)
    refine ⟨C+D,fun K α k => ?_⟩
    obtain ⟨x,r,o⟩ := a K α k
    let y' := next t K w (Z n) x
    obtain ⟨v,p⟩ := b K α k x r
    have e : g.pot I K α w ((n+1)*d) y' =
        g.pot I K α w (n*d) y' + K.band.lower*(d*rk y') := by
      unfold pot est
      ring

    refine ⟨y',v,?_⟩
    rw [Nat.cast_succ,e,run,Finset.sum_range_succ]
    have q : y' ≤ (t.emitG K w).pull (Z n) := inf_le_right
    linarith only [p,o,mul_le_mul_of_nonneg_left (rk_mono q) (mul_nonneg K.band.lower_pos.le hd)]

lemma peak (hp : 0 ≤ N) (hs : N ≤ s) (hw : s ≤ w)
    (e : Stops H N) (r : (t.T s).Rational (H s)) :
    ∃ C, ∀ K α, Setup t I K α → t.mass K ≤ s-N →
      ∀ x, (t.S K w).Rational x → 0 ≤ g.pot I K α w s x + C := by
  have p := hp.trans hs
  obtain ⟨C,b⟩ := g.leg I p le_rfl hw le_rfl r (.inl le_rfl)
  rw [t.cut,t.ti p,Mor.seq_aid] at b
  refine ⟨C,fun K α k l x xr => ?_⟩
  apply le_trans _ (b K α k x xr).2
  let m := t.mass K
  have n : 0 ≤ m := (t.mass_pos K).le
  have u : m ≤ s := l.trans (by linarith)
  have cut := e n u (by change N+t.mass K ≤ s; linarith)
  have kill : next t K w ((t.head s w).pull (H s)) x = ⊥ := by
    apply bot_unique
    apply inf_le_right.trans
    apply (Mor.pull_mono _ (Mor.pull_mono _ cut)).trans
    rw [←Mor.ker_seq,←Mor.ker_seq,←Mor.seq_assoc,t.high K p hw,Mor.seq_assoc,t.low K n u,
        ((t.la K p hw).monic.seq ((t.ra K n u).monic.seq (t.inject K le_rfl))).ker]
  simp [kill,pot,credit_bot]


lemma per_slot (n : ℕ) (hp : 0 ≤ N) (hd : 0 ≤ d) (hn : N < n*d) (hw : n*d ≤ w)
    (e : Stops H N) (r : (t.T (n*d)).Rational (H (n*d))) {Z : ℕ → (t.T w).Cut}
    (h : ∀ i : ℕ, i < n → g.Leg I w (i*d) (Z i)) :
    ∃ C, ∀ K α, Setup t I K α → t.mass K ≤ n*d-N →
      0 ≤ g.pot I K α w 0 ⊤ + C + K.band.lower * run t K n d w Z := by
  obtain ⟨C,a⟩ := g.climb I n hd h
  obtain ⟨D,b⟩ := g.peak I hp hn.le hw e r
  refine ⟨C+D,fun K α k l => ?_⟩
  obtain ⟨x,xr,v⟩ := a K α k
  linarith only [v,b K α k l x xr]

def err (t : Cable B L) (I) (α w ℓ P a : ℝ) :=
  t.c * (Real.exp ℓ * (w + P*a) - w + (1-α)*t.mass I + a*(2*logPrime t.p + logPrime t.q))

lemma start (hw : 0 ≤ w) (α ℓ : ℝ) :
    ∃ P, ∀ K : Box L, K.band.len = ℓ →
      g.pot I K α w 0 ⊤ ≤ K.band.lower * t.mass K * (err t I α w ℓ P K.age - y) := by
  obtain ⟨P,p⟩ := t.law.price ℓ
  refine ⟨P,fun K l => ?_⟩
  have eq : K.band.upper = K.band.lower * Real.exp ℓ := by

    rw [←l,FBand.upper,FBand.lower,FBand.len,←Real.exp_add,add_sub_cancel]
  specialize p K w l hw
  rw [eq] at p
  have v := g.credit_top K hw
  rw [t.top_slot K hw] at v
  rw [pot,charge,Bundle.d_top,EReal.toReal_coe,t.top_slot K hw]
  unfold est err
  linarith only [p,v]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
