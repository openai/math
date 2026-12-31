module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentGauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-! Fees for horizontal translation. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SectorRay

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} {G : Type} [Finite G] (S : SectorRay B G)

/-- Shift vector across sectors. -/
def hem : (G → ℝ) →+ B.R.Twist where
  toFun x := ⟨manyPath S.v x, manyPath S.v (-x), by rw [← map_add,add_neg_cancel,map_zero]⟩
  map_zero' := Twist.ext (map_zero _)
  map_add' _ _ := Twist.ext (map_add _ _ _)

lemma hem_mono : Monotone S.hem := manyPath_mono _

lemma hem_form (x) : (S.hem x).form = manyPath S.v x := rfl

lemma hem_sum [Fintype G] (x) : S.hem x = ∑ i, (S.v i).twist (x i) := by
  refine Twist.ext ?_
  let f : B.R.Twist →+ B.R.UnitForm := ⟨⟨Twist.form,rfl⟩,fun _ _ => rfl⟩
  rw [hem_form,manyPath_apply]
  exact (map_sum f (fun i => (S.v i).twist (x i)) _).symm

variable {S}
lemma Good.deg_hem [Fintype G] (h : S.Good) (x) :
    (S.hem x).deg = 1 / Nat.card G * ∑ i, x i := by
  rw [hem_sum,Twist.deg_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Place.deg_twist,h.weight]


variable (S) (c : ℝ)

omit [Finite G] in
lemma fee_inter {x y z} (a : x ≤ z) (b : z ≤ y) :
    S.fee c x ⊓ S.fee c y ≤ S.fee c z ∧ S.fee c z ≤ S.fee c x ⊔ S.fee c y := by
  constructor
  · intro i
    rcases le_total 0 (c*S.δ i) with h|h
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left a h)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left b h)
  · intro i
    rcases le_total 0 (c*S.δ i) with h|h
    · exact (mul_le_mul_of_nonneg_left b h).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left a h).trans (le_max_left ..)

def lower (a b) := S.hem (S.fee c a ⊓ S.fee c b)
def upper (a b) := S.hem (S.fee c a ⊔ S.fee c b)

lemma fees {a b x y z} (p : a ≤ z) (q : z ≤ b) (r : x ≤ z) (s : z ≤ y) :
    S.lower c a b ≤ S.upper c x y :=
  S.hem_mono ((S.fee_inter c p q).1.trans (S.fee_inter c r s).2)

variable {S}

lemma Good.rate (h : S.Good) (z) : (S.hem (S.fee c z)).deg = 0 := by
  let := Fintype.ofFinite G
  rw [h.deg_hem]
  simp only [fee,←Finset.sum_mul,←Finset.mul_sum,h.balance,mul_zero,zero_mul]


lemma Good.tiny (h : S.Good) {ε : ℝ} (e : 0 < ε) :
    ∃ d > 0, ∀ a b, a ≤ b → b - a < d →
      -(S.lower c a b).deg < ε ∧ (S.upper c a b).deg < ε := by
  let := Fintype.ofFinite G
  let f i := |c * S.δ i|
  let u := 1 / (Nat.card G : ℝ) * ∑ i, f i
  have uu : 0 < u + 1 := by unfold u f; positivity
  refine ⟨ε/(u+1),by positivity,fun a b ab l => ?_⟩
  let v i := f i * (b-a)
  have t : (S.hem v).deg < ε := by
    rw [h.deg_hem]
    simp only [v,←Finset.sum_mul,←mul_assoc]
    change u * (b-a) < _
    rw [lt_div_iff₀ uu] at l
    linarith
  suffices (S.upper c a b) - (S.lower c a b) = S.hem v by
    have neg : (S.lower c a b).deg ≤ 0 :=
      h.rate c a ▸ Twist.deg_mono (S.hem_mono inf_le_left)
    have pos : 0 ≤ (S.upper c a b).deg :=
      h.rate c a ▸ Twist.deg_mono (S.hem_mono le_sup_left)
    rw [← this,Twist.deg_sub] at t
    constructor <;> linarith
  unfold upper lower
  rw [← map_sub]
  congr 1
  ext i
  dsimp [v,f,fee]
  rcases le_total 0 (c*S.δ i) with h|h
  · have := mul_le_mul_of_nonneg_left ab h
    rw [min_eq_left this,max_eq_right this,abs_of_nonneg h,mul_sub]
  · have := mul_le_mul_of_nonpos_left ab h
    rw [min_eq_right this,max_eq_left this,abs_of_nonpos h,mul_sub]; linarith

lemma Good.hem_bounded
    (ok : S.Good) (x) :
    ∃ b ≥ 0, S.hem x ≤ (B.prime S.r).twist b := by
  classical
  let := Fintype.ofFinite G
  rw [hem_sum]
  generalize (Finset.univ : Finset G) = I
  induction I using Finset.induction with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i I n ih =>
    obtain ⟨b,p,q⟩ := ih
    refine ⟨|x i| + b, add_nonneg (abs_nonneg _) p,?_⟩
    rw [Finset.sum_insert n,Arith.Place.twist_add]
    exact add_le_add (((S.v i).twist_mono (le_abs_self _)).trans
      (ok.groups.under i _ (abs_nonneg _))) q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SectorRay
