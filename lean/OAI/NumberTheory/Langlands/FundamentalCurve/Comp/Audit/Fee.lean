module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Limiting fees; estimates by specialization excess. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)


namespace Audit

section
variable {R : Arith} (A : R.Bundle)

/-- Use on rational cuts. -/
def charge (x : A.Cut) := -(A.d x).toReal

def fee (X : ℕ → A.Cut) := rate fun n => charge A (X n)

/-- Rational with finite limiting fee. -/
def Fin (X : ℕ → A.Cut) :=
  (∀ n, A.Rational (X n)) ∧ Rate (fun n => charge A (X n)) (fee A X)

lemma fee_steady (x) : fee A (steady x) = 0 :=
  (Rate.const (charge A x)).eq_rate.symm

lemma fin_steady {x} (h : A.Rational x) : Fin A (steady x) :=
  ⟨fun _ => h,by rw [fee_steady]; exact Rate.const (charge A x)⟩

lemma bound [Coherent R] : ∃ c : ℝ, ∀ x, A.Rational x → c ≤ charge A x := by
  obtain ⟨c,h⟩ := Coherent.bounded A
  refine ⟨-c,fun x hx => ?_⟩
  specialize h x
  rw [hx.d_eq,EReal.coe_le_coe_iff] at h
  rw [charge,hx.d_eq,EReal.toReal_coe]
  exact neg_le_neg h

lemma submod {x y} (h : A.Rational x) (k : A.Rational y) :
    charge A (x ⊓ y) + charge A (x ⊔ y) ≤ charge A x + charge A y := by
  have g := A.d_add_d_le x y
  simp only [charge,h.d_eq,k.d_eq,(h.inf k).d_eq,(h.sup k).d_eq,EReal.toReal_coe,
    ←EReal.coe_add,EReal.coe_le_coe_iff] at g ⊢
  linarith only [g]

variable {A} [Coherent R]

lemma Fin.nn {X} (h : Fin A X) : 0 ≤ fee A X := by
  obtain ⟨c,k⟩ := bound A
  exact (Rate.const c).le h.2 fun n => k _ (h.1 n)

lemma finite {X : ℕ → A.Cut} (r : ∀ n, A.Rational (X n))
    {g x} (h : Rate g x) (k : ∀ n, charge A (X n) ≤ g n) :
    Fin A X := by
  obtain ⟨c,l⟩ := bound A
  exact ⟨r,(Rate.const c).between h fun n => ⟨l _ (r n),k n⟩⟩

lemma Fin.inf {X Y} (h : Fin A X) (k : Fin A Y) : Fin A (X ⊓ Y) := by
  obtain ⟨c,l⟩ := bound A
  exact finite (fun n => (h.1 n).inf (k.1 n)) ((h.2.add k.2).sub (Rate.const c)) fun n =>
    le_sub_iff_add_le.mpr ((add_le_add le_rfl (l _ ((h.1 n).sup (k.1 n)))).trans
      (submod A (h.1 n) (k.1 n)))


lemma Fin.sup {X Y} (h : Fin A X) (k : Fin A Y) : Fin A (X ⊔ Y) := by
  obtain ⟨c,l⟩ := bound A
  exact finite (fun n => (h.1 n).sup (k.1 n)) ((h.2.add k.2).sub (Rate.const c)) fun n =>
    le_sub_iff_add_le'.mpr ((add_le_add (l _ ((h.1 n).inf (k.1 n))) le_rfl).trans
      (submod A (h.1 n) (k.1 n)))

end

variable {B : Base} (A : B.R.Bundle) {F : LField}

/-- Place over the located field. -/
abbrev pt (B : Base) (v : FinPlace F) := B.place F v.toPlace

/-- Use windows starting at zero. -/
abbrev sp (v : FinPlace F) (d) := (pt B v).canSpec.sp 0 d A

/-- Weighted specialization excess. -/
def loss (v : FinPlace F) (d) (x y) :=
  rk (sp A v d x ⊓ sp A v d y) - rk (sp A v d (x ⊓ y))

lemma loss_gap [B.Regular] [∀ v : B.R.Place, v.canSpec.Good] (v : FinPlace F)
    {d} (h : 0 ≤ d) (x y) :
    loss A v d x y =
      v.toPlace.weight * d * gap x y - gap (sp A v d x) (sp A v d y) := by
  simp only [loss, gap, sp, pt, Arith.Specialization.rk_sp,Base.Regular.weight,
    Arith.width,sub_zero,max_eq_left h]
  ring

variable [B.Regular] [Excess B.R] [∀ v : B.R.Place, v.canSpec.Good]

lemma sum_loss (D : Finset (FinPlace F)) (d : FinPlace F → ℝ) {x y} (h : A.Rational x) (k : A.Rational y) :
    (∑ v ∈ D, loss A v (d v) x y) ≤
      charge A x + charge A y - charge A (x ⊓ y) - charge A (x ⊔ y) := by
  have pw : Pairwise (fun v w : FinPlace F => (pt B v).Coprime (pt B w)) :=
    fun _ _ ne => Base.Regular.coprime _ (by simpa [FinPlace.toPlace] using ne)
  refine le_trans ?_ (le_trans
    (Arith.sum_weight_mul_excess_le pw (fun v => (pt B v).canSpec) D (fun _ => 0) d h k)
    (by unfold charge; linarith))
  refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
  rw [loss,sp,Arith.Specialization.rk_sp,Arith.Specialization.excess,Arith.Place.len,
    mul_sub,mul_div_cancel₀ _ (pt B v).weight_pos.ne',← mul_assoc]
  rfl

/-- Harvest a disjoint family of contacts. -/
private lemma due {ι : Type} [Fintype ι] {ok : FinPlace F → Prop} {T : ι → Station}
    {Q H} (hv : Harvest ok T Q H)
    {x y} (h : A.Rational x) (k : A.Rational y)
    {s} (hs : 0 ≤ s)
    (pay : ∀ i v, ok v → Toric.Site.dist v (T i).s .infinity = 1 →
      let c := Toric.Site.contact v Q.s (T i).s
      0 < c → sp A v (s*c) x ≤ sp A v (s*c) y) :
    H * ((Fintype.card ι * s) * gap x y) ≤
      charge A x + charge A y - charge A (x ⊓ y) - charge A (x ⊔ y) := by
  classical
  obtain ⟨D,pw,a,b⟩ := hv
  let d v := ∑ i, if v ∈ D i then s*Toric.Site.contact v Q.s (T i).s else 0
  refine le_trans ?_ (sum_loss A (Finset.univ.biUnion D) d h k)
  rw [Finset.sum_biUnion (pw.set_pairwise _)]
  have e : H * ((Fintype.card ι * s) * gap x y) = ∑ _ : ι, H * (s * gap x y) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (b i) (mul_nonneg hs (gap_nonneg x y))).trans ?_
  rw [Finset.sum_mul]
  refine le_of_eq <| Finset.sum_congr rfl fun v m => ?_
  obtain ⟨o,u,c⟩ := a i v m
  unfold d
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ ne => ite_eq_right (fun k => Finset.disjoint_left.mp (pw ne) k m)), ite_eq_left m,
    loss_gap A v (mul_nonneg hs c.le),gap_eq_zero.mpr (pay i v o u c)]
  ring

variable [Coherent B.R]

open Toric

lemma bill {ι : Type} [Fintype ι] {ok : FinPlace F → Prop} {T : ι → Station}
    {Q : ℕ → Station} (hv : ∀ n, Harvest ok T (Q n) (rise n))
    {X y} (h : Fin A X) (k : Fin A (steady y))
    {s} (hs : 0 ≤ s)
    (pay : ∀ n i v, ok v → Site.dist v (T i).s .infinity = 1 →
      let c := Site.contact v (Q n).s (T i).s
      0 < c → sp A v (s*c) (X n) ≤ sp A v (s*c) y) :
    (Fintype.card ι * s) * (bulk X - bulk (X ⊓ steady y)) ≤
      fee A X - fee A (X ⊓ steady y) := by
  refine (Rate.le (Rate.scaled (((bulk_lim X).sub (bulk_lim (X ⊓ steady y))).const_mul _))
    (((h.2.add k.2).sub (h.inf k).2).sub (h.sup k).2)
    (fun n => due A (hv n) (h.1 n) (k.1 n) hs (pay n))).trans ?_
  rw [fee_steady,add_zero]
  exact sub_le_self _ (h.sup k).nn

lemma relay {x y} (h : A.Rational x) (k : A.Rational y)
    (v : FinPlace F) {r} (hr : 0 < r) {Z : ℕ → A.Cut}
    (small : bulk Z ≤ bulk (Z ⊓ steady y))
    (pay : ∀ᶠ n in atHigh, sp A v (rise n * r) x ≤ sp A v (rise n * r) (Z n)) :
    x ≤ y := by
  let c := charge A x + charge A y - charge A (x ⊓ y) - charge A (x ⊔ y)
  let w := v.toPlace.weight
  have pos := mul_pos v.toPlace.weight_pos hr
  suffices (w*r) * gap x y ≤ 0 + (w*r) * (bulk Z - bulk (Z ⊓ steady y)) by
    rw [zero_add, mul_le_mul_iff_right₀ pos] at this
    exact gap_nonpos.mp (this.trans (sub_nonpos.mpr small))
  refine (Rate.scaled tendsto_const_nhds).le_eventually
    ((Rate.const c).add <| Rate.scaled (((bulk_lim Z).sub (bulk_lim _)).const_mul _)) ?_
  filter_upwards [pay] with n hn
  have nn := (mul_pos (rise_pos n) hr).le
  have l := sum_loss A {v} (fun _ => rise n * r) h k
  rw [Finset.sum_singleton,loss_gap A v nn] at l
  have m : gap (sp A v (rise n * r) x) (sp A v (rise n * r) y) ≤
      (pt B v).weight * Arith.width 0 (rise n * r) * gap (Z n) y :=
    (gap_mono_left hn _).trans ((pt B v).canSpec.gap_sp_le ..)
  have eq : (pt B v).weight = v.toPlace.weight := Base.Regular.weight ..
  rw [eq,Arith.width,sub_zero,max_eq_left nn] at m
  change rise n * (w*r * gap x y) ≤ c + rise n * (w*r * gap (Z n) y)
  unfold w c
  linarith only [m,l]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit
