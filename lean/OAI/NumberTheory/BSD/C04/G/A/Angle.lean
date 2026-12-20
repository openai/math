module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.BSD.C04.G.A.Spend
public import OAI.NumberTheory.HeckeWeil.AR.Angle
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR Set MeasureTheory intervalIntegral

section

variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y}
  [CutTheory X] {a b : ℝ}

private lemma window {x y : X} (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) :
    (∫ t in a..b, gap (cut x t) (cut y t)) = gap x y := by
  rw [integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_gap_cut]
  intro t ht
  rcases le_or_gt t a with h | h
  · rw [hx.cut_top h, hy.cut_top h, gap_self]
  · have h' : b < t := lt_of_not_ge (fun h' => ht ⟨h,h'⟩)
    rw [hx.cut_bot h', hy.cut_bot h', gap_self]

/-- Price at one comparison (direction from `U` to `V` through `f` and `g`).
`d` dilates normalized scores back to local scores, i.e. αΛ. -/
lemma defect_price (H : OrderedSolar R) (rate1 : rate X = 1)
    (U V : Obj X) (f g : X) (hab : a ≤ b)
    {d e : ℝ} (hd : 0 ≤ d)
    (close : dist (R (dil d f)) (R (dil d g)) ≤ d * e)
    {p : ℝ → ℝ} (hi : IntervalIntegrable p volume a b)
    (hp : ∀ t ∈ Ioo a b,
      p t ≤ gap U V - gap U (cut f t) - gap (cut g t) V) :
    d * ((∫ t in a..b, p t) - e) ≤
      defect (specialize R) U V (d * (b-a)) := by
  have hba := sub_nonneg.mpr hab
  let win (W : Obj X) := shift (dil (b-a) (ind W)) a
  have hwin (W) : InCap a b (win W) := by
    simpa using (((inCap_ind W).dil hba).shift a)
  let F := clip f a b
  let G := clip g a b
  have gross :
      (∫ t in a..b, p t) ≤
        (b - a) * gap U V - gap (win U) F - gap G (win V) := by
    have const : IntervalIntegrable (fun _ => gap U V) volume a b :=
      intervalIntegrable_const
    rw [← window hab (hwin U) (show InCap a b F from inCap_clip _ hab),
      ← window hab (show InCap a b G from inCap_clip _ hab) (hwin V),
      ← smul_eq_mul, ← intervalIntegral.integral_const]
    have i := (integrable_gap_cut (win U) F).intervalIntegrable (a := a) (b := b)
    have j := (integrable_gap_cut G (win V)).intervalIntegrable (a := a) (b := b)
    rw [← intervalIntegral.integral_sub const i,
      ← intervalIntegral.integral_sub (const.sub i) j]
    apply integral_mono_on_of_le_Ioo hab hi ((const.sub i).sub j)
    intro t ht
    have tl := ht.1.not_ge
    have tr := ht.2.le
    simpa [win, F, G, cut_clip, cut_shift, cut_dil_ind, tl, tr] using hp t ht
  let S (x : X) := R (dil d x)
  have sep : gap (S F) (S G) ≤ d * e := by
    unfold S F G
    rw [dil_clip hd, dil_clip hd, H.clip, H.clip]
    refine (gap_clip_le ..).trans ((gap_le_d1 ..).trans ((d1_le ..).trans ?_))
    simpa [H.rate, rate1]
  have contract (x y) : gap (S x) (S y) ≤ d * gap x y :=
    (H.gap_le ..).trans_eq (gap_dil hd _ _)
  have sw (W) : S (win W) = shift (specialize R W (d*(b-a))) (d*a) := by
    unfold S win specialize
    rw [dil_shift hd, H.shift, dil_dil hd hba]
  rw [H.isSpec.defect_gap _ _ (mul_nonneg hd hba), ← gap_shift _ _ (d*a),
    ← sw, ← sw]
  cash only [gap_triangle (S (win U)) (S F) (S (win V)), gap_triangle (S F) (S G) (S (win V)),
    contract (win U) F, contract G (win V), sep, mul_le_mul_of_nonneg_left gross hd]
end

variable {ι : Type*} {ν : ι → ℝ}
  {X : Type*} [Flags X] {Y : ι → Type*} [∀ i, WBT (Y i)]
  {R : ∀ i, X → Y i} {h : X → WithTop ℝ} (H : Arithmetic ν R h)
  {B : ℝ} (hB : 0 < B)

/-- Wallet of cut heights in currency `B`. -/
def wallet : Wallet (Obj X) where
  can U x := h (ind U) ≤ ↑(B * x)
  mono hx he := hx.trans (WithTop.coe_le_coe.mpr (by gcongr))
  bot := by rw [ind_bot, H.toGoodHeight.zero]; simp
  nonneg hx := by
    have : ∀ y, (0 : WithTop ℝ) ≤ ↑(B * y) → 0 ≤ y := by
      intro y hy
      have := WithTop.coe_le_coe.mp (show ↑(0:ℝ) ≤ (↑(B * y) : WithTop ℝ) from hy)
      cash
    exact this _ ((H.nonneg _).trans hx)
  least {U x} hx := by
    obtain ⟨p,hp⟩ := WithTop.ne_top_iff_exists.mp (hx.trans_lt (WithTop.coe_lt_top _)).ne
    rw [← hp]
    refine ⟨p/B, WithTop.coe_le_coe.mpr (by cash), fun y hy => ?_⟩
    cash only [hB, WithTop.coe_le_coe.mp hy]

private lemma credit_of_sum (U V : Obj X) (s : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    {p : ℝ} (price : B * p ≤ ∑ i ∈ s, ν i * defect (specialize (R i)) U V (t i)) :
    (wallet H hB).Credit U V p := by
  intro x y hx hy
  change h _ ≤ ↑(B*x) at hx
  change h _ ≤ ↑(B*y) at hy
  have sum := (H.angle U V s t ht).trans (add_le_add hx hy)
  rw [← WithTop.coe_add] at sum
  obtain ⟨r,s'⟩ := WithTop.add_lt_top.mp (WithTop.add_lt_top.mp
    (sum.trans_lt (WithTop.coe_lt_top _))).1
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp r.ne
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp s'.ne
  rw [← hr, ← hu, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at sum
  exact ⟨r/B, u/B,
    hr.ge.trans (WithTop.coe_le_coe.mpr (by cash)),
    hu.ge.trans (WithTop.coe_le_coe.mpr (by cash)),
    by cash only [sum, price, hB]⟩

lemma credit_zero (U V : Obj X) : (wallet H hB).Credit U V 0 :=
  credit_of_sum H hB _ _ ∅ 0 (by simp) (by simp)

/-- Angle credit from a comparison list. For each place exhibit two flags close in that
place and yielding sufficient `price` pointwise on the window. Only a lower bound on
total weight is needed. -/
lemma credit [CutTheory X] (rate1 : rate X = 1)
    (U V : Obj X) {a b : ℝ} (hab : a ≤ b)
    (s : Finset ι) (d : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (total : B * r ≤ ∑ i ∈ s, ν i * d i)
    (price e : ℝ)
    (per : ∀ i ∈ s, 0 ≤ d i ∧ ∃ (f g : X) (p : ℝ → ℝ),
      dist (R i (dil (d i) f)) (R i (dil (d i) g)) ≤ d i * e ∧
      IntervalIntegrable p volume a b ∧
      (∀ t ∈ Ioo a b, p t ≤ gap U V - gap U (cut f t) - gap (cut g t) V) ∧
      price ≤ (∫ t in a..b, p t) - e) :
    (wallet H hB).Credit U V (r * price) := by
  rcases le_total price 0 with hneg | hpos
  · exact (credit_zero H hB U V).mono (by cash)
  refine credit_of_sum H hB U V s (fun i => d i * (b-a))
    (fun i hi => mul_nonneg (per i hi).1 (sub_nonneg.mpr hab)) ?_
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right total hpos).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hd,f,g,p,close,integ,hp,low⟩ := per i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left low hd).trans
    (defect_price (H.ordered i) rate1 U V f g hab hd close integ hp)) (H.weights i)

end OAI.NumberTheory.BSD.C04.G.Move
