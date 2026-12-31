module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tanager
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.VenueHall

/-! The console settings and the common show. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Cable
open scoped Ac
variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {σ : Shirt Y G}
open MDS _root_.Finset

structure Dial where
  step : ℝ
  ratio : ℝ
  price : ℝ
  n : ℕ
  step_pos : 0 < step
  ratio_pos : 0 < ratio
  price_pos : 0 < price
  ne : NeZero n

namespace Dial
attribute [instance] Dial.ne
scoped instance grid (k : ℕ) : Fintype (DyadRoot.grid k) := Fintype.ofFinite _

variable (t : Dial) (s : Spin)
abbrev Cell := Fin s.d → Flute s.k t.n

variable {s}

def key (i : Cell t s) : s.posn := fun j => (i j).1
def depth (i : Cell t s) (j) := notch s.k (i j).2.succ
def width (i : Cell t s) := ∑ j, t.depth i j
variable (s)
def weight := 1/(Nat.card (Cell t s) : ℝ)
def avg := ∑ i : Cell t s, weight t s * t.width i
def cap := t.price*(s.d/2^s.k)
variable {s}
def base (i : Cell t s) := t.price * (avg t s - t.width i)

lemma unit (x : ℝ) : ∑ _i : Cell t s, weight t s * x = x := by
  rw [weight,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  field_simp

lemma center : ∑ i : Cell t s, weight t s * t.base i = 0 := by
  calc
    _ = t.price * (∑ i : Cell t s, (weight t s * avg t s - weight t s * t.width i)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by unfold base; ring
    _ = 0 := by rw [sum_sub_distrib,unit,avg,sub_self,mul_zero]

lemma bound (i : Cell t s) : |t.base i| ≤ cap t s := by
  have h (j : Cell t s) : t.width j ∈ Set.Icc (0:ℝ) (s.d/2^s.k) := by
    refine ⟨sum_nonneg (fun _ _ => (notch_mem _).1), le_trans
      (sum_le_sum fun _ _ => (notch_mem _).2) ?_⟩
    simp [div_eq_mul_inv]
  have w : 0 ≤ weight t s := by unfold weight; positivity
  have l : 0 ≤ avg t s := sum_nonneg (fun _ _ => mul_nonneg w (h _).1)
  have r : avg t s ≤ s.d/2^s.k :=
    le_trans (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _).2 w) (unit ..).le
  rw [base,cap,abs_mul,abs_of_pos t.price_pos]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (h i).1).trans r,(sub_le_self _ l).trans (h i).2⟩) t.price_pos.le

lemma uniform [Fintype s.posn] (x : s.posn → ℝ) :
    ∑ i : Cell t s, weight t s * x (t.key i) = (∑ a, x a)/Fintype.card s.posn := by
  let e : s.posn × (Fin s.d → Fin t.n) ≃ Cell t s :=
    { toFun := fun a j => (a.1 j,a.2 j)
      invFun := fun i => (t.key i,fun j => (i j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  change ∑ a, ∑ _ : Fin s.d → Fin t.n, weight t s * x a = _
  rw [sum_div]
  exact sum_congr rfl fun a _ => by
    rw [sum_const,card_univ,nsmul_eq_mul,weight,Nat.card_eq_fintype_card,
      ←Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
    field_simp

variable {p q : Nat.Primes}
  {b : Bobbin σ (Fin s.d)} (z : b.Pod p q)
  [ETape.StructureAPI] [ETape.DepthAPI] [B.Regular] [GroupingKit B.R]

@[implicit_reducible] def keys : Keys z.tape (Cell t s) :=
  ⟨b.tanager _ _ z.d z.wire, z.good.tanager_rules _ _ z.d z.wire⟩

@[implicit_reducible] def desk : Console (t.keys z) (sameRow (d:=s.d) (k:=s.k)) where
  d := t.step
  R := t.ratio
  dpos := t.step_pos
  pos := t.ratio_pos
  key := t.key
  base := t.base
  meets := by
    rintro i j ⟨g,rfl⟩
    exact ⟨⟨g,rfl⟩,rfl⟩
  center := t.center
  uniform := t.uniform

variable {P : Program s B G} (f : P.Proper p)

def pad (s : Spin) (hi : ℝ) := t.ratio*hi + t.cap s + 2*(t.ratio*hi)*s.u^11

omit [ETape.StructureAPI] [ETape.DepthAPI] [B.Regular] [GroupingKit B.R] in
lemma pad_nn (s : Spin) (u : 0 ≤ s.u) {hi} (h : 0 ≤ hi) : 0 ≤ t.pad s hi := by
  have := t.price_pos
  have := t.ratio_pos
  unfold pad cap; positivity

@[implicit_reducible] def program (f : P.Proper p) : Show P (t.keys z) where
  z := f.splits.alive
  face := f.splits.faces
  stamp _ := rfl
  painted := f.splits.painted
  desk := t.desk z
  ceiling := t.ratio*P.hi + t.cap s
  pad := t.pad s P.hi
  nn := t.pad_nn s P.up.le (P.pos.le.trans P.span)
  bound i := add_le_add le_rfl (t.bound i)
  ample := le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
