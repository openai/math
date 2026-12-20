module

public import OAI.NumberTheory.BSD.C02.Launch.Box
public import OAI.NumberTheory.HeckeWeil.G.Reset
import OAI.NumberTheory.HeckeWeil.G.GridHeight
import OAI.NumberTheory.HeckeWeil.G.Fee
import OAI.NumberTheory.HeckeWeil.AR.Arithmetic

noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage

open HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A B : S.F}
variable (x : Obj (S.X A)) (y : Obj (S.X B))

private theorem sandwich (c : S.X (A ▣ B) → WithTop ℝ) (hc : BTCost c)
    (add : c (ind x ⊗ᵍ ind y) = c (ind (cylR x B)) + c (ind (cylL A y))) :
    c (ind (cutBox x y)) + c (ind (cutCross x y)) = c (ind x ⊗ᵍ ind y) := by
  apply le_antisymm
  · rw [add, cutBox, cutCross, ind_inf, ind_sup]
    exact hc.submod ..
  · rw [← cadd_cutBox_cutCross]
    exact hc.cadd ..

public theorem h_cutBox_add_cutCross :
    S.h (ind (cutBox x y)) + S.h (ind (cutCross x y)) = S.h (ind x) + S.h (ind y) := by
  rw [sandwich S x y S.h S.arith.btCost, S.h_ten]
  simp [S.h_ten, S.h_zero]

public theorem finite_cutBox_cutCross {x : Obj (S.X A)} {y : Obj (S.X B)}
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    S.h (ind (cutBox x y)) ≠ ⊤ ∧ S.h (ind (cutCross x y)) ≠ ⊤ := by
  rw [← WithTop.add_ne_top, S.h_cutBox_add_cutCross, WithTop.add_ne_top]
  exact ⟨hx, hy⟩

section
variable {x y}

public theorem h_cutBox (hr : Robust S) (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    S.h (ind (cutBox x y)) = ↑(len y) * S.h (ind x) + ↑(len x) * S.h (ind y) := by
  rw [cutBox, ind_inf, ind_cylR, ind_cylL, add_comm, ← len_ind x, ← len_ind y]
  exact Screen.height_rect hr (isInd_ind x) (isInd_ind y) hx hy

public theorem h_cutCross (hr : Robust S) (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    S.h (ind (cutCross x y)) =
      ↑(1 - len y) * S.h (ind x) + ↑(1 - len x) * S.h (ind y) := by
  rw [← WithTop.add_left_inj (S.finite_cutBox_cutCross hx hy).1, S.h_cutBox_add_cutCross,
    S.h_cutBox hr hx hy]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← ha, ← hb]
  simp only [← WithTop.coe_add, ← WithTop.coe_mul, WithTop.coe_eq_coe]
  ring

end

namespace BoxCharge

variable {x y} (v : P)
local notation "YA" => S.Y v A
local notation "YB" => S.Y v B

def J (z : YA) (p : S.X A) : ℝ := charge (S.R v) p (dev z)
def m (z : YA) (p : S.X A) : WithTop ℝ := S.h p + ↑(-(ν v * J S v z p))

lemma J_zero (z : YA) : J S v z 0 = 0 := (S.solar v).charge_zero_left _

lemma zero_J (p : S.X A) : J S v 0 p = 0 := by
  rw [J, dev_zero]; exact (S.solar v).charge_zero_right p

lemma J_ten (z : YA) (w : YB) (p : S.X A) (q : S.X B) :
    J S v (z ⊗ᵍ w) (p ⊗ᵍ q) = J S v z p + J S v w q := by
  simp [J, S.charge_ten]

lemma J_act (g : A ⟶ᵍ B) (z : YA) (p : S.X A) :
    J S v (g ▷ᵍ z) (g ▷ᵍ p) = J S v z p := by
  simp [J, dev, ← Lat.act_shift, S.charge_act]

lemma m_finite (z : YA) {p : S.X A} (hp : S.h p ≠ ⊤) : m S v z p ≠ ⊤ :=
  WithTop.add_ne_top.mpr ⟨hp, WithTop.coe_ne_top⟩

lemma cost (z : YA) : BTCost (m S v z) := by
  classical
  have : m S v z = aug ν S.R S.h {v} (Function.update 0 v (dev z)) 0 := by
    funext p; simp [m, aug, reward, J]
  rw [this]
  exact S.arith.aug_bt ..

lemma m_ten (z : YA) (w : YB) (p : S.X A) (q : S.X B) :
    m S v (z ⊗ᵍ w) (p ⊗ᵍ q) = m S v z p + m S v w q := by
  rw [m, m, m, S.h_ten, J_ten, mul_add, neg_add, WithTop.coe_add, add_add_add_comm]

lemma m_cylR (z : YA) (w : YB) (x : Obj (S.X A)) :
    m S v (z ⊗ᵍ w) (ind (cylR x B)) = m S v z (ind x) := by
  rw [ind_cylR, m_ten, (cost S v w).zero, add_zero]

lemma m_cylL (z : YA) (w : YB) (y : Obj (S.X B)) :
    m S v (z ⊗ᵍ w) (ind (cylL A y)) = m S v w (ind y) := by
  rw [ind_cylL, m_ten, (cost S v z).zero, zero_add]

lemma m_box_cross (z : YA) (w : YB) (x : Obj (S.X A)) (y : Obj (S.X B)) :
    m S v (z ⊗ᵍ w) (ind (cutBox x y)) + m S v (z ⊗ᵍ w) (ind (cutCross x y)) =
      m S v z (ind x) + m S v w (ind y) := by
  rw [sandwich S x y _ (cost S v (z ⊗ᵍ w)), m_ten]
  rw [m_ten, m_cylR, m_cylL]

variable (x y)

lemma m_box_mod (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    let c t := m S v (z ⊗ᵍ w ⊗ᵍ w) (ind (cutBox x t))
    c (cutBox y y) + c (cutCross y y) = c (cylR y B) + c (cylL B y) := by
  intro c
  let d t := m S v (z ⊗ᵍ w ⊗ᵍ w) (ind (cutCross x t))
  have sum (t u) : c t + c u + (d t + d u) =
      m S v z (ind x) + m S v z (ind x) +
      (m S v (w ⊗ᵍ w) (ind t) + m S v (w ⊗ᵍ w) (ind u)) := by
    unfold c d
    rw [add_add_add_comm, m_box_cross, m_box_cross, add_add_add_comm]
  have sub (f : Obj (S.X (B ▣ B)) → Obj (S.X (A ▣ B ▣ B)))
      (hi : ∀ t u, f (t ⊓ u) = f t ⊓ f u)
      (hs : ∀ t u, f (t ⊔ u) = f t ⊔ f u) :
      let e t := m S v (z ⊗ᵍ w ⊗ᵍ w) (ind (f t))
      e (cutBox y y) + e (cutCross y y) ≤ e (cylR y B) + e (cylL B y) := by
    dsimp only
    rw [cutBox, cutCross, hi, hs, ind_inf, ind_sup]
    exact (cost ..).submod ..
  let R := cutRect S.X A (B ▣ B)
  have fin : d (cylR y B) + d (cylL B y) ≠ ⊤ := by
    suffices hf : (c (cylR y B) + c (cylL B y)) + (d (cylR y B) + d (cylL B y)) ≠ ⊤
      from (WithTop.add_ne_top.mp hf).2
    rw [sum, m_cylR, m_cylL]
    simp only [WithTop.add_ne_top, and_self]
    exact ⟨m_finite S v z hx, m_finite S v w hy⟩
  refine le_antisymm (sub _ (R.box_inf_right x) (R.box_sup_right x))
    ((WithTop.add_le_add_iff_right fin).mp ?_)
  rw [sum, m_cylR, m_cylL, ← m_box_cross S v w w y y, ← sum]
  exact add_le_add le_rfl (sub _ (R.cross_inf_right x) (R.cross_sup_right x))

/-- Left-reference defect at right state y,w. -/
def D (z : YA) (w : YB) : ℝ :=
  J S v (z ⊗ᵍ w) (ind (cutBox x y)) -
  J S v ((0 : YA) ⊗ᵍ w) (ind (cutBox x y)) -
  len y * J S v z (ind x)

lemma D_mod (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    let d t := D S x t v z (w ⊗ᵍ w)
    d (cutBox y y) + d (cutCross y y) = d (cylR y B) + d (cylL B y) := by
  intro d
  let c (z : YA) t := m S v (z ⊗ᵍ w ⊗ᵍ w) (ind (cutBox x t))
  have single (t) : c 0 t = c z t + ↑(ν v * (d t + len t * J S v z (ind x))) := by
    unfold c d m D
    rw [add_assoc, ← WithTop.coe_add]
    congr 2; ring
  have both t u :
      c 0 t + c 0 u = c z t + c z u +
        ↑(ν v * (d t + d u + (len t + len u) * J S v z (ind x))) := by
    rw [single, single, add_add_add_comm, ← WithTop.coe_add]
    congr 2; ring
  have eq (z) : c z (cutBox y y) + c z (cutCross y y) = c z (cylR y B) + c z (cylL B y) :=
    m_box_mod S x y v z w hx hy
  have fin {t} (ht : S.h (ind t) ≠ ⊤) : c z t ≠ ⊤ :=
    m_finite S v _ (S.finite_cutBox_cutCross hx ht).1
  obtain ⟨b, g⟩ := S.finite_cutBox_cutCross hy hy
  have l : len (cutBox y y) + len (cutCross y y) = len (cylR y B) + len (cylL B y) :=
    len_val ..
  have e := eq 0
  rw [both, both (cylR y B), ← eq z, l,
    WithTop.add_left_inj (WithTop.add_ne_top.mpr ⟨fin b, fin g⟩),
    WithTop.coe_eq_coe, mul_right_inj' (S.pos v).ne', add_left_inj] at e
  exact e

lemma D_cylR (z : YA) (w : YB) :
    D S x (cylR y B) v z (w ⊗ᵍ w) = D S x y v z w := by
  have h (r : YA) :
      J S v (r ⊗ᵍ w ⊗ᵍ w) (ind (cutBox x (cylR y B))) =
      J S v (r ⊗ᵍ w) (ind (cutBox x y)) := by
    rw [← (S.Y v).act_assoc, ← assoc_cylR_cutBox, ind_objAct,
      J_act, ind_cylR, J_ten, J_zero, add_zero]
  rw [D, D, h, h, len_cylR]

lemma D_cylL (z : YA) (w : YB) :
    D S x (cylL B y) v z (w ⊗ᵍ w) = D S x y v z w := by
  have h (r : YA) :
      J S v (r ⊗ᵍ w ⊗ᵍ w) (ind (cutBox x (cylL B y))) =
      J S v (r ⊗ᵍ w ⊗ᵍ w) (ind (cutBox x (cylR y B))) := by
    rw [← J_act S v (S.F.id A ⊠ᵍ S.F.swap B B)]
    simp [cutBox, ind_inf, Lat.act_inf, Web.o]
  rw [← D_cylR S x y, D, D, h z, h 0, len_cylL, len_cylR]

/-- Polarization: branching average preserves D. -/
lemma D_split (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    D S x (cutBox y y) v z (w ⊗ᵍ w) + D S x (cutCross y y) v z (w ⊗ᵍ w) =
      2 * D S x y v z w := by
  rw [D_mod S x y v z w hx hy]
  dsimp only
  rw [D_cylR, D_cylL, two_mul]

def variance (t : ℝ) := t * (1 - t)

lemma variance_nonneg : 0 ≤ variance (len x) :=
  mul_nonneg (len_nonneg x) (sub_nonneg.mpr ((len_le_total x).trans total_obj_one.le))

lemma four (p q : S.X A) (a b : YA) :
    (J S v a p - J S v b p - (J S v a q - J S v b q)) ^ 2 ≤
      dist p q ^ 2 * dist (dev a) (dev b) ^ 2 := by
  have le := (S.solar v).four_point_charge p q (dev a) (dev b)
  have ge := (S.solar v).four_point_charge q p (dev a) (dev b)
  rw [dist_comm q p] at ge
  rw [← mul_pow]
  unfold J
  apply sq_le_sq'
  · linarith only [ge]
  · linarith only [le]

lemma D_bound (z : YA) (w : YB) :
    D S x y v z w ^ 2 ≤ (len x * size (dev z)^2) * variance (len y) := by
  let q := dil (len y) (ind (cylR x B))
  have pq : dist (ind (cutBox x y)) q ^ 2 = len x * variance (len y) := by
    rw [dist_sq_eq, size_dil (len_nonneg y), pair_dil_right (len_nonneg y),
      pair_ind, inf_eq_left.mpr (show cutBox x y ≤ cylR x B from inf_le_left),
      mul_pow, size_sq_ind, size_sq_ind, len_cutBox, len_cylR, variance]
    ring
  have h (r : YA) : J S v (r ⊗ᵍ w) q = len y * J S v r (ind x) := by
    rw [J, (S.solar v).charge_dil (len_nonneg y), ← J, ind_cylR, J_ten, J_zero, add_zero]
  have le := four S v (ind (cutBox x y)) q (z ⊗ᵍ w) ((0 : YA) ⊗ᵍ w)
  rw [h, h, zero_J, mul_zero, sub_zero, pq, dev_ten, dev_ten,
    dev_zero, Web.dist_ten_r, dist_origin, mul_right_comm] at le
  exact le

lemma step {t d a b n C : ℝ} (hn : 0 ≤ n) (split : a + b = 2*d)
    (hd : d^2 ≤ C * variance t)
    (ha : n * a^4 ≤ C^2 * variance (t*t))
    (hb : n * b^4 ≤ C^2 * variance (t+t-t*t)) :
    (n+1) * d^4 ≤ C^2 * variance t := by
  have jensen : d^4 ≤ (a^4+b^4)/2 := by
    have j : d^2 ≤ (a^2+b^2)/2 := by
      rw [show d = (a+b)/2 by linarith only [split]]
      linarith only [sq_nonneg (a-b)]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) j 2, sq_nonneg (a^2-b^2)]
  calc
    (n+1) * d^4 = n * d^4 + (d^2)^2 := by ring
    _ ≤ n * ((a^4+b^4)/2) + (C * variance t)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left jensen hn) (pow_le_pow_left₀ (sq_nonneg _) hd _)
    _ ≤ (C^2 * variance (t*t) + C^2 * variance (t+t-t*t))/2 + (C * variance t)^2 := by
      rw [← mul_div_assoc, mul_add]
      gcongr
    _ = C^2 * variance t := by unfold variance; ring

lemma D_bound_nat (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) (n : ℕ) :
    n * D S x y v z w ^ 4 ≤ (len x * size (dev z)^2)^2 * variance (len y) := by
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (sq_nonneg _) (variance_nonneg S y)
  | succ n ih =>
    rw [Nat.cast_succ]
    apply step (Nat.cast_nonneg n) (D_split S x y v z w hx hy) (D_bound ..)
    · rw [← len_cutBox]; exact ih _ _ (S.finite_cutBox_cutCross hy hy).1
    · rw [← len_cutCross]; exact ih _ _ (S.finite_cutBox_cutCross hy hy).2

lemma D_zero (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    D S x y v z w = 0 := by
  by_contra hd
  have hp : 0 < D S x y v z w ^ 4 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((len x * size (dev z)^2)^2 * variance (len y)
    / D S x y v z w ^ 4)
  exact ((div_lt_iff₀ hp).mp hn).not_ge (D_bound_nat S x y v z w hx hy n)

lemma J_box (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    J S v (z ⊗ᵍ w) (ind (cutBox x y)) =
      len y * J S v z (ind x) + len x * J S v w (ind y) := by
  have h := D_zero S y x v w 0 hy hx
  rw [D, Web.ten_zero, zero_J,
    ← swap_cutBox x y, ind_objAct, ← (S.Y v).act_swap, J_act] at h
  have g := D_zero S x y v z w hx hy
  unfold D at g
  linarith only [g, h]

lemma J_cross (z : YA) (w : YB)
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤) :
    J S v (z ⊗ᵍ w) (ind (cutCross x y)) =
      (1 - len y) * J S v z (ind x) + (1 - len x) * J S v w (ind y) := by
  have e := m_box_cross S v z w x y
  unfold m at e
  rw [add_add_add_comm, add_add_add_comm (S.h (ind x)),
    S.h_cutBox_add_cutCross,
    WithTop.add_left_inj (WithTop.add_ne_top.mpr ⟨hx, hy⟩),
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe,
    ← neg_add, ← neg_add, neg_inj, ← mul_add, ← mul_add,
    mul_right_inj' (S.pos v).ne', J_box S x y v z w hx hy] at e
  linarith only [e]

lemma J_shift (z : YA) :
    J S v z (ind x) = charge (S.R v) (ind x) z - len x * len z := by
  rw [J, dev, (S.solar v).charge_shift_right, len_ind]
  ring

end BoxCharge

open BoxCharge
variable {x y} (v : P)

public theorem charge_cutBox
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤)
    (z : S.Y v A) (w : S.Y v B) :
    charge (S.R v) (ind (cutBox x y)) (z ⊗ᵍ w) =
      len y * charge (S.R v) (ind x) z + len x * charge (S.R v) (ind y) w := by
  have e := J_box S x y v z w hx hy
  rw [J_shift, J_shift, J_shift, len_cutBox, len_ten] at e
  linarith only [e]

public theorem charge_cutCross
    (hx : S.h (ind x) ≠ ⊤) (hy : S.h (ind y) ≠ ⊤)
    (z : S.Y v A) (w : S.Y v B) :
    charge (S.R v) (ind (cutCross x y)) (z ⊗ᵍ w) =
      (1 - len y) * charge (S.R v) (ind x) z + (1 - len x) * charge (S.R v) (ind y) w
      + len x * len w + len y * len z := by
  have e := J_cross S x y v z w hx hy
  rw [J_shift, J_shift, J_shift, len_cutCross, len_ten] at e
  linarith only [e]

end OAI.NumberTheory.HeckeWeil.G.Stage
