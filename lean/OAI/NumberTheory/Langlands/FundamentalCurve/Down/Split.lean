module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Folios
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Tariff.Rental
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Bank
import Mathlib.Tactic.LinearCombination

/-! Preservation of calls via matched widths and Euler. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped ENNReal

section scalar
variable {J : Type} {a : J} {c : ℝ → J} {curve : ℝ → ℝ}
  {P Q : List (Parcel J)} {r s : ℝ≥0∞}

private theorem append (P Q : List (Parcel J)) (j) :
    costs (P ++ Q) j = costs P j + costs Q j := by simp [costs]

/-- Cost estimate. -/
private structure Quote (a : J) (c : ℝ → J) (curve : ℝ → ℝ)
    (P : List (Parcel J)) (r : ℝ≥0∞) : Prop where
  now : costs P a = r
  fin : costs P (c 1) ≠ ∞
  ask (t) (ht : t ∈ Set.Ioo 0 1) :
    costs P (c t) ≤ ENNReal.ofReal (curve t) ^ 2 * r

private theorem Quote.add (p : Quote a c curve P r) (q : Quote a c curve Q s) :
    Quote a c curve (P ++ Q) (r+s) where
  now := by rw [append, p.now, q.now]
  fin := by rw [append]; exact ENNReal.add_ne_top.mpr ⟨p.fin,q.fin⟩
  ask t h := by rw [append, mul_add]; exact add_le_add (p.ask t h) (q.ask t h)

/-- Marginal comparison. -/
private theorem calculus (x y : ℝ)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, x+y ≤ (1+t)^2 * x + (1-t)^2 * y) : y ≤ x := by
  have le (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : 2*(y-x) ≤ t*(x+y) := by
    apply le_of_mul_le_mul_left _ ht.1
    linear_combination h t ht
  have : 2*(y-x) ≤ 0*(x+y) := by
    apply (isClosed_le continuous_const (continuous_id.mul continuous_const)).closure_subset_iff.mpr
      (show Set.Ioo 0 1 ⊆ {t | 2*(y-x) ≤ t*(x+y)} from fun t => le t)
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  linear_combination this / 2

private theorem compare
    (p : Quote a c (1+·) P r) (q : Quote a c (1-·) Q s)
    {R} (money : Funded R (c 1) a c (fun _ => 0))
    (tot : ∀ j, costs R j = costs P j + costs Q j) : s ≤ r := by
  have f : costs R (c 1) ≠ ∞ := by
    rw [tot]
    exact ENNReal.add_ne_top.mpr ⟨p.fin, q.fin⟩
  obtain ⟨fin, bound⟩ := money f
  have now : costs R a = r + s := by rw [tot,p.now,q.now]
  rw [now] at fin
  obtain ⟨fr, fs⟩ := ENNReal.add_ne_top.mp fin
  refine (ENNReal.toReal_le_toReal fs fr).mp (calculus _ _ ?_)
  intro t h
  have low : r.toReal + s.toReal ≤ (costs R (c t)).toReal := by
    simpa [now, ENNReal.toReal_add fr fs] using (bound t h).2
  have m (t : ℝ) {u : ℝ≥0∞} (fu : u ≠ ∞) : ENNReal.ofReal t ^ 2 * u ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) fu
  rw [tot] at low
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨m _ fr,m _ fs⟩)
    (add_le_add (p.ask t h) (q.ask t h))
  rw [ENNReal.toReal_add (m _ fr) (m _ fs)] at up
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (add_nonneg zero_le_one h.1.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2.le)] at up
  exact low.trans up
end scalar

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable [Measured G] (F : Cloth S A) [F.Still] (j : J) (P Q : F.Pool)

/-- Matched widths on two transverse tests; their masses agree on every flat.
The sum test is neutral on either difference-width by rotation. -/
structure Match (a b : J) (c : ℝ → J) (u v : d → GaussRat) : Prop where
  left (W) : F.Sharp a W
  right (W) : F.Sharp b W
  same (P : F.Pool) : F.bank b (twice v) P = F.bank a (twice u) P
  away (P : F.Pool) : F.bank a (twice v) P = 0
  transverse (P : F.Pool) : F.bank b (twice u) P = 0
  neg₁ (x) : F.val (c 1) (-twice u + twice v) x ≤ 0
  neg₂ (x) : F.val (c 1) (twice u + -twice v) x ≤ 0
  lin {t : ℝ} (h : 0 ≤ t) (W x) : F.val (c t) W x = F.val a W x + t * F.val b W x
  pay : S.Pays F.quad (c 1) a c (fun _ => 0)

variable [S.Tame] {F j P Q} {W : Width d}

theorem Sharp.rent_bank (s : F.Sharp j W) (h : P ≤ Q) :
    rent (F.bank j W) P Q = rent (F.val j W) (P W) (Q W) := by
  refine rent_same (s.win_bank h) (fun t => ?_)
  rw [gain,net_bank,net_bank]; rfl

namespace Match

variable {a b : J} {c : ℝ → J} {u v} (H : F.Match a b c u v) {f : F.Pool → ℝ}

omit [F.Still] [Measured G] in
private theorem tariff (F : Cloth S A) (j W) : Tariff (F.val j W) := S.tariff _ _

omit [F.Still] [S.Tame] in
private theorem price (F : Cloth S A) (W X Y j) :
    costs [parcel (S.fees (F.m W)) X Y] j = rent (F.val j W) X Y := by
  rw [costs, List.map_singleton,List.sum_singleton]; rfl

include H

private theorem plus (h : P ≤ Q)
    (eq : F.bank a W = f) (eq' : F.bank b W = f) (fin : rent f P Q ≠ ∞) :
    ∃ R, S.Pages (F.m W) (P W) (Q W) R ∧ Quote a c (1+·) R (rent f P Q) := by
  have bd (t : ℝ) (ht : 0 ≤ t) :
      rent (F.val (c t) W) (P W) (Q W) ≤ ENNReal.ofReal (1+t) ^ 2 * rent f P Q := by
    rw [← eq, Sharp.rent_bank (H.left W) h]
    refine (tariff F a W).plus_bound (h W) (tariff F b W) (fun z => ?_) ?_
      (tariff F _ W) ht (H.lin ht W)
    · rw [← Sharp.win_bank (H.left W) h, ← Sharp.win_bank (H.right W) h, eq,eq']
    · change F.bank b W Q - F.bank b W P = F.bank a W Q - F.bank a W P
      rw [eq,eq']
  refine ⟨_, File.single (h W), ⟨?_,?_,?_⟩⟩
  · rw [price, ← eq,Sharp.rent_bank (H.left W) h]
  · rw [price]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
      ENNReal.ofReal_ne_top) fin) (bd 1 zero_le_one)
  · intro t ht
    rw [price]
    exact bd _ ht.1.le

private theorem minus (h : P ≤ Q)
    (eq : F.bank a W = f) (eq' : F.bank b W = -f)
    (neg : ∀ x, F.val (c 1) W x ≤ 0) :
    ∃ R, S.Pages (F.m W) (P W) (Q W) R ∧ Quote a c (1-·) R (rent f P Q) := by
  have l (x) : F.val (c 1) W x = F.val a W x + F.val b W x := by
    rw [H.lin zero_le_one, one_mul]
  have z (X : F.Pool) : F.val a W (X W) + F.val b W (X W) = 0 := by
    change F.bank a W X + F.bank b W X = 0
    rw [eq,eq',Pi.neg_apply,add_neg_cancel]
  refine ⟨_, File.single (h W), ⟨?_,?_,?_⟩⟩
  · rw [price, ← eq,Sharp.rent_bank (H.left W) h]
  · have e (X : F.Pool) := (l _).trans (z X)
    rw [price, (tariff F _ W).zero_rent (h W)
      (fun x _ _ => le_trans (neg x) (e P).ge) ((e P).le.trans (e Q).ge)]
    exact ENNReal.zero_ne_top
  · intro t ht
    rw [price, ← eq,Sharp.rent_bank (H.left W) h]
    exact (tariff F a W).minus_bound (h W) (fun x => (l x).ge.trans (neg x))
      (z P) (z Q) (tariff F _ W) ht (H.lin ht.1.le W)

private theorem twice_minus {Z : F.Pool} (l : P ≤ Z) (r : Z ≤ Q)
    (eq : F.bank a W = f) (eq' : F.bank b W = -f)
    (neg : ∀ x, F.val (c 1) W x ≤ 0) :
    ∃ R, S.Pages (F.m W) (P W) (Q W) R ∧
      Quote a c (1-·) R (rent f P Z + rent f Z Q) := by
  obtain ⟨_,p,x⟩ := H.minus l eq eq' neg
  obtain ⟨_,q,y⟩ := H.minus r eq eq' neg
  exact ⟨_, p.append q, x.add y⟩

private theorem balance {Z : F.Pool} (l : P ≤ Z) (r : Z ≤ Q)
    (eq : f = F.bank a (twice u))
    (fin : rent f P Q ≠ ∞) (fin' : rent (-f) P Q ≠ ∞) :
    rent f P Z + rent f Z Q + (rent (-f) P Z + rent (-f) Z Q) ≤
      rent f P Q + rent (-f) P Q := by
  subst f
  have h := l.trans r
  obtain ⟨_,p,q⟩ := H.plus (W := twice u + twice v) h (by
    funext X; rw [bank_add,H.away,add_zero]) (by
    funext X; rw [bank_add,H.transverse,zero_add,H.same]) fin
  obtain ⟨_,p',q'⟩ := H.plus (W := -twice u + -twice v) h (by
    funext X; rw [bank_add,bank_neg,bank_neg,H.away,neg_zero,add_zero]; rfl) (by
    funext X; rw [bank_add,bank_neg,bank_neg,H.transverse,neg_zero,zero_add,H.same]; rfl) fin'
  obtain ⟨_,m,n⟩ := H.twice_minus (f := F.bank a (twice u)) l r (by
    funext X; rw [bank_add,bank_neg,H.away,neg_zero,add_zero]) (by
    funext X; rw [bank_add,bank_neg,H.transverse,zero_add,H.same]; rfl) H.neg₂
  obtain ⟨_,m',n'⟩ := H.twice_minus (f := -F.bank a (twice u)) l r (by
    funext X; rw [bank_add,bank_neg,H.away,add_zero]; rfl) (by
    funext X; rw [bank_add,bank_neg,H.transverse,neg_zero,zero_add,H.same,neg_neg]) H.neg₁
  refine compare (q.add q') (n.add n') (F.four P.flat Q.flat h H.pay u v p' m' m p) ?_
  intro j
  simp only [append]
  ac_rfl

private theorem trimmed (h : P ≤ Q)
    (eq : f = F.bank a (twice u)) (mono : Monotone f)
    (pos : Tariff f) (neg : Tariff (-f)) (tr : Trim f P Q) :
    Fair f P Q ∧ Fair (-f) P Q := by
  obtain ⟨t, tr⟩ := tr
  have fin : rent f P Q ≠ ∞ := by
    refine pos.finite_rent (s := t) (t := 0) h (win_le h ?_) (back_le h ?_)
    · intro x l r
      rw [gain_eq]
      exact sub_nonpos.mpr (tr x l r).1
    · intro x _ r
      rw [gain_eq,zero_mul,sub_zero]
      exact sub_nonpos.mpr (mono r)
  have fin' : rent (-f) P Q ≠ ∞ := by
    refine neg.finite_rent (s := 0) (t := -t) h (win_le h ?_) (back_le h ?_)
    · intro x l _
      rw [gain_eq,zero_mul,sub_zero]
      exact sub_nonpos.mpr (neg_le_neg (mono l))
    · intro x l r
      rw [gain_eq, Pi.neg_apply,Pi.neg_apply]
      linear_combination (tr x l r).2
  constructor
  · intro Z l r
    refine (pos.split_rent l r).2 fin ((ENNReal.add_le_add_iff_right fin').mp ?_)
    exact (add_le_add le_rfl (neg.split_rent l r).1).trans (H.balance l r eq fin fin')
  · intro Z l r
    refine (neg.split_rent l r).2 fin' ((ENNReal.add_le_add_iff_left fin).mp ?_)
    exact (add_le_add (pos.split_rent l r).1 le_rfl).trans (H.balance l r eq fin fin')

open scoped RankMetric

theorem mass [S.Spans] : Mass (F.bank a (twice u)) := by
  let b := F.bank a (twice u)
  have e : -b = F.bank a (-twice u) := funext fun X => (F.bank_neg _ _ _).symm
  have pos : Tariff b := F.bank_tariff _ _
  have neg : Tariff (-b) := e.symm ▸ F.bank_tariff a (-twice u)
  have tips {P Q : F.Pool} (h : P ≤ Q) t : ∃ R, Tip b P Q t R :=
    Sharp.exists_tip_bank (H.left _) h t
  have toks {P Q : F.Pool} (h : P ≤ Q) t : ∃ R, Tip (-b) P Q t R :=
    e.symm ▸ Sharp.exists_tip_bank (H.left _) h t
  have ct : Continuous b := F.bank_continuous _ _
  have mono : Monotone b := F.bank_mono _ _
  have left := fair_of_trim mono pos neg (tips bot_le) (fun _ => toks le_top) ct pos
    (fun _ _ h tr => (H.trimmed h rfl mono pos neg tr).1)
  have right := fair_of_trim mono pos neg (tips bot_le) (fun _ => toks le_top) ct.neg neg
    (fun _ _ h tr => (H.trimmed h rfl mono pos neg tr).2)
  exact ⟨⟨pos,tips,fun X => left X bot_le le_top⟩,
    ⟨neg,toks,fun X => right X bot_le le_top⟩, ct, F.bank_bot _ _, mono⟩

end Match

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
