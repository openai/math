module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Stage

/-!
# Uniform width increments
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

/-- Concavity doubles upper increment estimates going left; a bounded-below
concave function also has nonnegative increments going right. -/
private lemma width_estimate {v : ℝ} (f : ℝ → ℝ)
    (conc : ∀ x ≥ v, ∀ s ≥ 0, f x + f (x+s+s) ≤ 2 * f (x+s))
    {L H : ℝ} (range : ∀ x ≥ v, f x ∈ Icc L H)
    (n : ℕ) (x s : ℝ) (hs : 0 ≤ s) (hx : v + 2^n*s ≤ x) :
    0 ≤ f (x+s) - f x ∧ 2^n * (f (x+s) - f x) ≤ H - L := by
  have stretch (a t : ℝ) (m : ℕ) (ha : v ≤ a) (ht : v ≤ a + 2^m*t) :
      f (a + 2^m*t) - f a ≤ 2^m * (f (a+t) - f a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ] at ht ⊢
      have h := ih (by linarith)
      rcases le_total 0 (2^m*t) with hs|hs
      · have := conc a ha _ hs
        rw [show a + _ + _ = a + 2^m * 2 * t by ring] at this
        linarith
      · have := conc _ ht _ (neg_nonneg.mpr hs)
        rw [show a + 2^m*2*t + -(2^m*t) = a + 2^m*t by ring,
          add_neg_cancel_right] at this
        linarith

  have ha : v ≤ x := (le_add_of_nonneg_right (by positivity)).trans hx
  have hb : v ≤ x+s := ha.trans (le_add_of_nonneg_right hs)
  constructor
  · by_contra! hn
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((H-L) / (f x - f (x+s))) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ (by linarith)] at hm
    have hv : v ≤ x + 2^m*s := ha.trans (le_add_of_nonneg_right (by positivity))
    linarith [(range _ hv).1, (range _ ha).2, stretch x s m ha hv]
  · have hv : v ≤ x+s + 2^n * -s := by linarith
    have := stretch _ _ n hb hv
    rw [add_neg_cancel_right] at this
    linarith [(range _ hv).1, (range _ hb).2]

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

namespace Stage

variable [JetRowThm] (G : Stage C D a c w) {v : ℝ}

lemma lower_bound (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v)
    {q} (hq : E.PGood q) (hqv : 2 * M.B.h * lg q < v) :
    (v - 2 * M.B.h * lg q) * M.B.avgNu * len (G.run M) ≤ G.amt v M := by
  apply (ENNReal.ofReal_le_iff_le_toReal (G.bill_finite _ hw hv)).mp
  refine le_fee fun y hy => ?_
  have h := ENNReal.tendsto_ofReal (hy.const_mul (2 * v * M.B.nuHi))
  rw [mul_zero, ENNReal.ofReal_zero] at h
  refine le_trans ?_ (add_zero _).le
  refine le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal
    ((G.tendsto_len hw hv).const_mul _)) ((tendsto_ultraliminf _).add h) ?_
  filter_upwards [G.base, G.setup.unram q hq] with n ⟨_,here⟩ hu
  rw [dist_comm]
  exact here.price.lower q hu hqv
    (here.page.hom_desc hv _ (fun _ => rational here.sub M.P) (M.desc _)) _

lemma step (M) (p q) (hv : M.B.mass ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ n in G.U, (G.T n).TwoStep p q s
      (G.cut v M n) (G.cut (v+s) M n) (G.cut (v+s+s) M n) := by
  filter_upwards [G.base] with n ⟨_,h⟩
  constructor <;> apply h.page.step_desc _ _ (fun _ => rational h.sub M.P) (M.desc _) hs
    <;> linarith


variable [Koszul]

lemma concave (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v)
    {s} (hs : 0 ≤ s) : G.amt v M + G.amt (v+s+s) M ≤ 2 * G.amt (v+s) M := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne Nat.Primes
  have hb : G.bill v M + G.bill (v+s+s) M ≤ 2 * G.bill (v+s) M :=
    Koszul.concave G.setup.valid hpq hs (M.B.mass_nonneg.trans hv) rfl rfl (G.step M p q hv hs)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (G.bill_finite _ hw (by linarith))) hb
  rw [ENNReal.toReal_add (G.bill_finite _ hw hv) (G.bill_finite _ hw (by linarith)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  exact h

lemma increment [Curve.PacketFields]
    (M : Motif E k) {s ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
    ∀ᶠ w in atTop, ∀ (G : Stage C D a c w) (v : ℝ), w ≤ v →
      let f := len (G.run M) * (M.B.avgNu * s)
      G.amt (v+s) M - G.amt v M ∈ Icc f (f + ε * G.scale) := by
  obtain ⟨q,hq⟩ := E.eventually_pgood.exists

  let t := max M.B.mass (2 * M.B.h * lg q + 1)
  let L := -(2 * M.B.h * lg q) * M.B.avgNu
  let H := std D a M.B M.P 0
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M.B.mass * |H-L| / ε) one_lt_two
  rw [div_lt_iff₀ he] at hn
  filter_upwards [eventually_ge_atTop (t + 2^n*s)] with w hw G v hv
  have hv' := hw.trans hv
  have h0 : M.B.mass ≤ t := le_max_left ..
  have hw' : M.B.mass ≤ w :=
    h0.trans ((le_add_of_nonneg_right (by positivity)).trans hw)
  let u := len (G.run M)
  let f := fun x => G.amt x M - u * (M.B.avgNu * x)
  have conc : ∀ x ≥ t, ∀ r ≥ 0, f x + f (x+r+r) ≤ 2 * f (x+r) := by
    intro x hx r hr
    unfold f
    linarith only [G.concave M hw' (h0.trans hx) hr]
  have hr : ∀ x ≥ t, f x ∈ Icc (u * L) (u * H) := by
    intro x hx
    have lo := G.lower_bound M hw' (h0.trans hx) hq
      ((lt_add_of_pos_right _ one_pos).trans_le ((le_max_right ..).trans hx))
    have hi := G.std_bound M hw' (h0.trans hx)
    constructor
    · unfold f u L
      linarith only [lo]
    · rw [show std D a M.B M.P x = H + M.B.avgNu * x by unfold H std boxRate; ring] at hi
      unfold f u
      linarith only [hi]
  obtain ⟨lo,hi⟩ := width_estimate f conc hr n v s hs hv'
  have hi' : f (v+s) - f v ≤ ε * G.scale := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    apply hi.trans
    calc
      _ = u * (H-L) := (mul_sub ..).symm
      _ ≤ u * |H-L| := mul_le_mul_of_nonneg_left (le_abs_self _) (len_nonneg _)
      _ ≤ (G.scale * M.B.mass) * |H-L| :=
        mul_le_mul_of_nonneg_right (G.len_cap M hw') (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, ← mul_assoc _ ε, mul_comm _ G.scale]
        exact mul_le_mul_of_nonneg_left hn.le G.scale_nonneg
  unfold f u at lo hi'
  constructor <;> linarith only [lo, hi']

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
