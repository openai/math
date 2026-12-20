module
public import OAI.NumberTheory.BSD.MRP.Toll
import OAI.NumberTheory.RankCircuits.Cash

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness

/-- Compatibility of bank doubling and enlargement. -/
structure DoubleRules (C : Stage) [C.Tensor] [C.TensorVol] (ι : Type) : Prop where
  central {B : Bank C ι} (x : B.End) :
    B.digit.Central (B.boost.push x)
  centralL {B : Bank C ι} (x : B.EndL) :
    B.digitL.Central (B.boost.pushL x)
  inL {B : Bank C ι} (x : B.EndL) :
    B.boost.push (B.inL x) = B.double.inL (B.boost.pushL x)
  inR {B : Bank C ι} (x : B.EndR) :
    B.boost.push (B.inR x) = B.double.inR (B.boost.pushR x)
  rankLE {B : Bank C ι} {x : B.End} {r : ℝ} :
    x.RankLE r → (B.boost.push x).RankLE r
  naturality {B B' : Bank C ι} (e : Enlarge B B') :
    ∃ f : Enlarge B.double B'.double,
      f.push B.digit.e = B'.digit.e ∧
      ∀ x, f.push (B.boost.push x) = B'.boost.push (e.push x)

class DoublingRules : Prop where
  rules {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] [C.TensorFlat] {ι : Type} :
    DoubleRules C ι

section Algebra

variable {R : Type*} [Ring R] {b : BitPair R} {x y : R}

private theorem isUnit_of_inverse (h : x*y = 1) (k : y*x = 1) : IsUnit x :=
  ⟨⟨x,y,h,k⟩,rfl⟩

private theorem unipotent (hx : x*x = 0) : IsUnit (1 + x) := by
  apply isUnit_of_inverse (y := 1-x) <;> simp [add_mul, mul_add, sub_mul, mul_sub, hx]

private theorem shear_unit_aux (hx : b.Central x) : IsUnit (1 + b.e*x) :=
  unipotent (by simp [mul_assoc, hx.push])

private theorem control_unit_aux (hx : b.Central x) (h : x*x = 0) :
    IsUnit (1 + b.p*x) :=
  unipotent (by simp [mul_assoc, hx.push, h])

private theorem shear_reverse_aux (hx : b.Central x) :
    let u := (1 + b.e*x) * (b.p-b.q)
    u * u = 1 := by
  simp [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hx.push]

private theorem control_aux (hx : b.Central x) (hy : b.Central y) :
    (1 + b.p*x) * (1 + b.e*y) =
      (1 + b.e*(y+x*y)) * (1 + b.p*x) := by
  simp [add_mul, mul_add, mul_assoc, hx.push, hy.push]
  abel

private theorem multiply_aux (hx : b.Central x) (hy : b.Central y) :
    (1 + b.e*x) * (b.q*y) =
      (b.q*y + b.e*(x*y)) * (1 + b.e*x) := by
  simp [add_mul, mul_add, mul_assoc, hx.push, hy.push]

private theorem exchange_aux (hx : b.Central x) :
    (b.e + b.f) * (b.q*x) =
      (b.p*x) * (b.e + b.f) := by
  simp [add_mul, mul_add, mul_assoc, hx.push]

private theorem rotation_unit (b : BitPair R) : IsUnit (b.e - b.f) := by
  apply isUnit_of_inverse (y := b.f - b.e) <;> simp [sub_mul, mul_sub]

private theorem cube_aux (hx : b.Central x) (h : x*x = 1) :
    let u := (1 + b.e*x) * (b.e - b.f)
    u * u * u = x := by
  intro u
  have hu : u = b.e - b.f - b.p*x := by
    simp [u, add_mul, mul_sub, mul_assoc, hx.push, sub_add_eq_sub_sub]
  rw [hu]
  simp [sub_mul, mul_sub, add_mul, mul_assoc, hx.push, h]
  exact Eq.trans (by abel) (b.q_add_p_mul x)

end Algebra

variable {C : Stage} [C.Tensor] {ι : Type} {B B' : Bank C ι} (T : Toll C ι)

namespace Toll

theorem cost_one : T.cost (1 : B.End) = 0 := by
  rw [← map_one B.inL]
  exact T.cost_inL isUnit_one

/-- Transport bound for costs under conjugation. -/
theorem cost_conj {u x y : B.End} (hu : IsUnit u) (hx : IsUnit x) (h : u*x = y*u) :
    T.cost y ≤ T.cost x + 2 * T.cost u := by
  obtain ⟨v, huv, hvu⟩ := isUnit_iff_exists.mp hu
  have hv := isUnit_of_inverse hvu huv
  calc
    _ = T.cost (u*x * v) := by rw [h, mul_assoc, huv, mul_one]
    _ ≤ T.cost (u*x) + T.cost v := T.cost_mul (hu.mul hx) hv
    _ ≤ _ := by cash only [T.cost_mul hu hx, T.cost_inv huv hvu]

end Toll

variable [C.TensorVol]

theorem Toll.gauge_nonneg (x : B.End) : 0 ≤ T.gauge x := T.cost_nonneg _

theorem Bank.End.shear_zero : (0 : B.End).shear = 1 := by simp [shear]

theorem Toll.gauge_zero : T.gauge (0 : B.End) = 0 := by
  rw [gauge, Bank.End.shear_zero, T.cost_one]

open DoublingRules
variable [C.Strict] [C.TensorFlat] [DoublingRules]

namespace Bank.End

theorem shear_unit (x : B.End) : IsUnit x.shear :=
  shear_unit_aux (rules.central x)

theorem shear_add (x y : B.End) :
    (x + y).shear = x.shear * y.shear := by
  simp [shear, mul_add, add_mul, mul_assoc, (rules.central x).push, add_assoc]

end Bank.End

namespace Toll

open Bank End

theorem gauge_add (x y : B.End) :
    T.gauge (x + y) ≤ T.gauge x + T.gauge y := by
  rw [gauge, shear_add]
  exact T.cost_mul x.shear_unit y.shear_unit

theorem gauge_neg (x : B.End) :
    T.gauge (-x) = T.gauge x :=
  T.cost_inv
    (by rw [← shear_add, add_neg_cancel, shear_zero])
    (by rw [← shear_add, neg_add_cancel, shear_zero])

theorem gauge_sub (x y : B.End) :
    T.gauge (x - y) ≤ T.gauge x + T.gauge y := by
  rw [sub_eq_add_neg, ← T.gauge_neg y]
  exact T.gauge_add ..

theorem gauge_inL (x : B.EndL) : T.gauge (B.inL x) = 0 := by
  rw [gauge, shear, rules.inL, ← inL_e, ← map_mul, ← map_one B.double.inL, ← map_add]
  exact T.cost_inL (shear_unit_aux (rules.centralL x))

theorem gauge_one : T.gauge (1 : B.End) = 0 := by rw [← map_one B.inL, T.gauge_inL]

theorem gauge_inR (x : B.EndR) : T.gauge (B.inR x) ≤ T.bit := by
  rw [gauge, shear, rules.inR, ← inL_e]
  exact T.cost_bit ..

theorem gauge_push (e : Enlarge B B') (x : B.End) :
    T.gauge (e.push x) = T.gauge x := by
  obtain ⟨f, he, hh⟩ := rules.naturality e
  unfold gauge
  rw [← T.cost_push f x.shear_unit]
  simp [shear, he, hh]

theorem gauge_rank {x : B.End} {δ : ℝ} (hδ : 0 ≤ δ) (hx : x.RankLE δ) :
    T.gauge x ≤ 4 * √δ := by
  refine T.cost_rank x.shear_unit hδ ?_ B.digitL.sign_sq ?_
  · rw [shear, add_sub_cancel_left]
    exact (rules.rankLE hx).mul_left _
  · rw [map_sub, inL_p, inL_q]
    exact shear_reverse_aux (rules.central x)

theorem gauge_conj {u x y : B.End} (hu : IsUnit u) (h : u*x = y*u) :
    T.gauge y ≤ T.gauge x + 2 * T.cost u := by
  rw [← T.cost_push B.boost hu]
  apply T.cost_conj (hu.map _) x.shear_unit
  unfold shear
  rw [mul_add, add_mul, one_mul, mul_one, (rules.central u).e.left_comm, mul_assoc,
      ← map_mul, ← map_mul, h]

/-- Upper-triangular contraction descended to the gauge. -/
theorem gauge_ut {x y : B.End} {p : B.EndL}
    (hp : p*p = p) (hy : Commute y (B.inL p))
    (h₁ : x * B.inL p = y * B.inL p)
    (h₂ : (1 - B.inL p) * x = (1 - B.inL p) * y) :
    T.gauge y ≤ T.gauge x := by
  have hp' : B.boost.pushL p * B.boost.pushL p = B.boost.pushL p := by rw [← map_mul, hp]
  apply T.cost_ut x.shear_unit y.shear_unit hp' <;> rw [← rules.inL]
  · exact (Commute.one_left _).add_left ((rules.central _).e.symm.mul_left (hy.map _))
  · unfold shear
    simp only [add_mul, mul_assoc]
    rw [← map_mul, ← map_mul, h₁]
  · unfold shear
    have he : 1 - B.boost.push (B.inL p) = B.boost.push (1 - B.inL p) := by simp
    rw [he, mul_add, mul_add, (rules.central _).e.left_comm,
        (rules.central _).e.left_comm, ← map_mul, ← map_mul, h₂]

/-- An involution's displacement is bounded by three shear displacements.
Cube the shear times a fixed signed exchange. -/
theorem cost_le_gauge {x : B.End} (h : x*x = 1) :
    T.cost x ≤ 3 * T.gauge x := by
  let a := B.digitL.e - B.digitL.f
  have ha : IsUnit a := rotation_unit _
  let u := x.shear * B.double.inL a
  have hu : IsUnit u := x.shear_unit.mul (ha.map _)
  have hc : T.cost u ≤ T.gauge x := by
    have h' := T.cost_mul x.shear_unit (ha.map B.double.inL)
    rwa [T.cost_inL ha, add_zero] at h'
  have he : u*u*u = B.boost.push x := by
    unfold u a
    rw [map_sub, inL_e, inL_f]
    exact cube_aux (rules.central x) (by rw [← map_mul, h, map_one])
  rw [← T.cost_push B.boost (isUnit_of_inverse h h), ← he]
  cash only [hc, T.cost_mul hu hu, T.cost_mul (hu.mul hu) hu]

/-- Multiplication on the left by a local square-zero family costs little:
it is a difference of units, each controlled by a row operation. -/
theorem gauge_nil_mul {a : B.EndL} (ha : a*a = 0) (x : B.End) :
    T.gauge (B.inL a * x) ≤ 2 * T.gauge x := by
  let u := 1 + B.digitL.p * B.boost.pushL a
  have hu : IsUnit u :=
    control_unit_aux (rules.centralL a) (by rw [← map_mul, ha, map_zero])
  have h :
      B.double.inL u * x.shear =
        (x + B.inL a * x).shear * B.double.inL u := by
    unfold u shear
    rw [map_add, map_one, map_mul, inL_p, ← rules.inL, map_add, map_mul]
    exact control_aux (rules.central _) (rules.central _)
  have hc : T.gauge (x + B.inL a * x) ≤ T.gauge x := by
    have h' := T.cost_conj (hu.map _) x.shear_unit h
    rwa [T.cost_inL hu, mul_zero, add_zero] at h'
  have ht := T.gauge_sub (x + B.inL a * x) x
  rw [add_sub_cancel_left] at ht
  rw [two_mul]
  exact ht.trans (add_le_add_left hc _)

theorem gauge_e_mul (x : B.double.End) :
    T.gauge (B.digit.e*x) ≤ 2 * T.gauge x := T.gauge_nil_mul B.digitL.ee x

theorem gauge_f_mul (x : B.double.End) :
    T.gauge (B.digit.f*x) ≤ 2 * T.gauge x := T.gauge_nil_mul B.digitL.ff x

/-- Off-diagonal recovery: by local row operations and addition we can
reconstruct a repeated entry from a single off-diagonal entry. -/
private theorem gauge_le_entry (x : B.End) :
    T.gauge x ≤ 4 * T.gauge (B.digit.e * B.boost.push x) := by
  let y := B.boost.push x
  have hu : IsUnit (B.digitL.e + B.digitL.f) :=
    isUnit_of_inverse B.digitL.exchange_sq B.digitL.exchange_sq
  have h : T.gauge (B.digit.p*y) ≤ T.gauge (B.digit.q*y) := by
    have he :
        B.double.inL (B.digitL.e + B.digitL.f) * (B.digit.q*y) =
          (B.digit.p*y) * B.double.inL (B.digitL.e + B.digitL.f) := by
      rw [map_add, inL_e, inL_f]
      exact exchange_aux (rules.central x)
    have h' := T.gauge_conj (hu.map _) he
    rwa [T.cost_inL hu, mul_zero, add_zero] at h'
  have hf := T.gauge_f_mul (B.digit.e*y)
  rw [B.digit.fe_mul] at hf
  have hs := T.gauge_add (B.digit.p*y) (B.digit.q*y)
  rw [B.digit.p_add_q_mul] at hs
  cash only [hf, hs, h, T.gauge_push B.boost x]

/-- The shear gauge is closed under products at small cost. To access an
off-diagonal entry of the product, conjugate a single diagonal entry by a
shear. -/
theorem gauge_mul (x y : B.End) :
    T.gauge (x*y) ≤ 32 * (T.gauge x + T.gauge y) := by
  let a := B.digit.q * B.boost.push y
  let b := B.digit.e * B.boost.push (x*y)
  have ha : T.gauge a ≤ 4 * T.gauge y := by
    have hf := T.gauge_f_mul (B.digit.e * B.boost.push y)
    rw [B.digit.fe_mul] at hf
    cash only [hf, T.gauge_e_mul (B.boost.push y), T.gauge_push B.boost y]
  have he : x.shear * a = (a+b) * x.shear := by
    unfold b
    rw [map_mul]
    exact multiply_aux (rules.central x) (rules.central y)
  have hc : T.gauge (a+b) ≤ T.gauge a + 2 * T.gauge x :=
    T.gauge_conj x.shear_unit he
  have hs := T.gauge_sub (a+b) a
  rw [add_sub_cancel_left] at hs
  cash only [hs, hc, ha, T.gauge_nonneg x, T.gauge_le_entry (x*y)]

end Toll

end OAI.NumberTheory.BSD.MRP
