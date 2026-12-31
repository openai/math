module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Gram–Schmidt calibration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.FPrice

open ZoomCalc T.Glide E.Place Axis Raw
open E.Elastic.Taylor.Oven (Bench)
open scoped Matrix

variable [Zoom]

open SW

open E.Elastic.Taylor.Oven (axis)

omit [Zoom] in
lemma dotSwap {R : Type} [CommRing R] {M : SW.Mat R} (h : M.IsSymm) (x y : Vec R) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]

lemma coframe {g u : SW.Mat KC} {p v} (s : Setup g u p v) (hu : u.IsSymm)
    (nul : SW.sq u p = 0)
    {c : Fin 2 → SW.Vec KC} (v_dot : ∀ i : Fin 2, c i ⬝ᵥ v = 0)
    (ray : ∀ i, c i ⬝ᵥ (u *ᵥ p) = 0)
    (pair : ∀ i j, c i ⬝ᵥ (u *ᵥ c j) = if i = j then 1 else 0) :
    Coframe g u p v c := by
  refine ⟨v_dot, ray, pair, ?_⟩
  have ug := mul_eq_one_comm.mp s.inv
  unfold SW.sq at nul
  let q := partner g p v
  have uq : u *ᵥ q = v - (EE.half * SW.sq g v) • (u *ᵥ p) := by
    unfold q
    rw [partner, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ug, Matrix.one_mulVec]
  have pq : p ⬝ᵥ (u *ᵥ q) = 1 := by simp [uq, s.gauge, nul]
  have qp := (dotSwap hu q p).trans pq
  have cq (i) : c i ⬝ᵥ (u *ᵥ q) = 0 := by simp [uq, v_dot, ray]
  have qc (i) := (dotSwap hu q (c i)).trans (cq i)
  have pc (i) := (dotSwap hu p (c i)).trans (ray i)
  have qq : q ⬝ᵥ (u *ᵥ q) = 0 := by
    rw [uq, dotProduct_sub, dotProduct_smul, qp, smul_eq_mul, mul_one]
    dsimp [q, partner]
    rw [sub_dotProduct, smul_dotProduct, s.gauge, smul_eq_mul, mul_one, dotProduct_comm]
    norm_num [EE.half, SW.sq]
    ring
  let rows : SW.Mat KC := Matrix.of ![p, c 0, c 1, q]
  let cols : SW.Mat KC := Matrix.of ![q, c 0, c 1, p]
  have inv : rows * u * colsᵀ = 1 := by
    rw [mul_assoc]
    ext i j : 1
    change ![p, c 0, c 1, q] i ⬝ᵥ (u *ᵥ ![q, c 0, c 1, p] j) = _
    rw [Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [pair, nul, pq, pc, cq, ray, qq, qc, qp]
  have gram : colsᵀ * rows = g := by
    have h := mul_eq_one_comm.mp inv
    apply_fun (· * g) at h
    rwa [one_mul, mul_assoc, mul_assoc, ug, mul_one] at h
  rw [screen]; nth_rw 1 [← gram]
  ext i j : 1
  simp [Fin.sum_univ_two, EE.sym, Matrix.mul_apply, Fin.sum_univ_four,
    rows, cols, q, Matrix.vecMulVec]
  ring

public lemma cm_det (m : KMat 4 4) : (cm m).det = ↑m.det :=
  ((algebraMap K KC).map_det m).symm

public lemma cm_mul (m n : KMat 4 4) : cm (m*n) = cm m * cm n :=
  map_mul (algebraMap K KC).mapMatrix m n

public lemma cm_smul (a : K) (m : KMat 4 4) : cm (a • m) = (a : KC) • cm m := by
  ext i j : 1
  exact map_mul (algebraMap K KC) _ _

public lemma cm_inverse {m : KMat 4 4} (ne : m.det ≠ 0) : cm m⁻¹ = (cm m)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← cm_mul, Matrix.nonsing_inv_mul _ ne.isUnit]
  exact map_one (algebraMap K KC).mapMatrix

public lemma cm_vec (m : KMat 4 4) (v : KV 4) :
    cv (m *ᵥ v) = cm m *ᵥ cv v :=
  funext ((algebraMap K KC).map_mulVec m v)

public lemma cv_dot (v w : KV 4) : cv v ⬝ᵥ cv w = ((v ⬝ᵥ w : K) : KC) :=
  ((algebraMap K KC).map_dotProduct v w).symm

public lemma cm_sq (m : KMat 4 4) (v : KV 4) :
    SW.sq (cm m) (cv v) = ↑(SW.sq m v) := by rw [SW.sq, ← cm_vec, cv_dot]; rfl

variable {t : ℝ}

public lemma price_cv {v : KV 4} (h : Price t v) : Price t (cv v) :=
  fun i => (h i).ofK

public lemma price_cm {m : KMat 4 4} (h : Price t m) : Price t (cm m) :=
  fun i j => (h i j).ofK

public lemma err_cm {m n : KMat 4 4} (h : Price t (m-n)) : Price t (cm m - cm n) := by
  have e : cm (m-n) = cm m - cm n :=
    map_sub (algebraMap K KC).mapMatrix _ _
  rw [← e]; exact price_cm h

public lemma err_cv {v w : KV 4} (h : Price t (v-w)) : Price t (cv v - cv w) := by
  have e : cv (v-w) = cv v - cv w := funext fun _ => map_sub (algebraMap K KC) _ _
  rw [← e]; exact price_cv h

/-! ## Nearly planar matrices -/

local notation "Pl" => (Glass.plane : KMat 4 4)

public lemma price_plane : Price 0 Pl := by unfold Glass.plane; zprice []

public lemma plane_det : (Pl).det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Glass.plane]
  rw [Matrix.det_fin_three]
  change (-1:K)^3 * (0 * 0 * 0 - 0 * 1 * 0 - 1 * 0 * 0 + 1 * 1 * -1 + 0 * 0 * 0 - 0 * 0 * -1) = 1
  ring

public lemma plane_act (x : KV 4) : Pl *ᵥ x = ![-x 3, x 1, x 2, -x 0] := by
  funext i
  fin_cases i <;> simp [Glass.plane, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

public lemma plane_mul : Pl * Pl = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, plane_act, plane_act]
  funext j
  fin_cases j <;> simp

variable [ArcTheory]

public structure Planar (m : KMat 4 4) : Prop where
  close : High 0 (m - Glass.plane)

namespace Planar
variable {m : KMat 4 4}

omit [ArcTheory] in
public lemma price (h : Planar m) : Price 0 m := by zprice [h.close, price_plane]

public lemma det_err (h : Planar m) : High 0 (m.det - -1) := by
  rw [← plane_det]
  have b (n) (hn : n ∈ disc 0 Pl) : Price 0 n.det := by
    simpa only [mul_zero] using Price.detZ (Planar.price ⟨hn⟩)
  simpa only [add_zero, sub_zero] using Hol.id.detZ.high_sub_disc b h.close (by simp) h.close

public lemma det (h : Planar m) : ExactPrice 0 m.det := by zprice [h.det_err]
public lemma neg (h : Planar m) : m.det < 0 := by zprice +sign [h.det_err]

public lemma inv (h : Planar m) : Price 0 m⁻¹ := by
  simpa using h.price.matrix_invZ h.det.low

public lemma inv_err (h : Planar m) (err : Price t (m-Pl)) : Price t (m⁻¹ - Pl) := by
  have e : m⁻¹ - Pl = m⁻¹ * (Pl - m) * Pl := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ h.det.ne_zero.isUnit, one_mul,
      mul_assoc, plane_mul, mul_one]
  rw [e]; fprice [h.inv, err.sub_symm, price_plane]

end Planar

namespace Straight
variable {b : Bench}

omit [ArcTheory] in
lemma first (h : Straight b) : b.q 0 = 1 := inv_mul_cancel₀ h.ne

omit [ArcTheory] in
lemma u_sub (hs : Price t (SW.sq b.g⁻¹ b.q)) : Price t (b.u - b.g⁻¹) := by
  have ax : Price 0 (axis : KV 4) := by
    intro i; rw [axis, Pi.single_apply]; split <;> fprice
  rw [Bench.u, sub_right_comm, sub_self, zero_sub]
  unfold Matrix.vecMulVec
  fprice [hs, ax]

omit [ArcTheory] in
lemma base (h : Straight b) : Planar b.g := ⟨h.flat⟩

lemma deviation (h : Straight b) (hs : Price t (SW.sq b.g⁻¹ b.q))
    (hg : Price t (b.g-Pl)) : Price t (b.u-Pl) :=
  (u_sub hs).sub_trans (h.base.inv_err hg)

public lemma planar (h : Straight b) : Planar b.u := by
  obtain ⟨e,he,hs⟩ := h.sq
  obtain ⟨d,hd,hg⟩ := h.flat
  exact ⟨(h.deviation (hs.mono (min_le_left e d)) (hg.mono (min_le_right e d))).high
    (lt_min he hd)⟩

omit [ArcTheory] in
lemma k_err (h : Straight b) (hu : Price t (b.u - Pl)) :
    Price t (b.k - ![-b.q 3, b.q 1, b.q 2, -1]) := by
  have e : Pl *ᵥ b.q = ![-b.q 3, b.q 1, b.q 2, -1] := by
    rw [plane_act, h.first]
  rw [← e, Bench.k, ← Matrix.sub_mulVec]
  fprice [hu, h.q]

lemma k (h : Straight b) : ExactPrice 0 (b.k 3) := by
  obtain ⟨e,he,hu⟩ := h.planar.close
  have p : Price e (b.k 3 - -1) := h.k_err hu 3
  zprice [p, he]

def idx : Fin 2 → Fin 4 := ![1,2]

lemma screen (h : Straight b) (hu : Price t (b.u-Pl)) (i : Fin 2) :
    Price t (b.screen (idx i) - pureCo b.q i) := by
  have one : Price t (b.k 3 - -1) := h.k_err hu 3
  have ei : Price t (b.k (idx i) - b.q (idx i)) := by
    fin_cases i
    · exact h.k_err hu 1
    · exact h.k_err hu 2
  have eq : pureCo b.q i =
      Pi.single (idx i) 1 - Pi.single 3 (b.q (idx i) / -1) := by
    funext j; fin_cases i <;> fin_cases j <;> simp [pureCo, idx, div_neg]
  rw [Bench.screen, eq, sub_sub_sub_cancel_left]
  intro j
  simp only [Pi.sub_apply, Pi.single_apply]
  split
  · apply Price.sub_symm
    rw [show b.k (idx i) / b.k 3 - b.q (idx i) / -1 =
          ((b.k (idx i) - b.q (idx i)) + b.q (idx i) * (b.k 3 - -1)) / b.k 3 from by
            field_simp [h.k.ne_zero]; ring]
    fprice [ei, one, h.q, h.k]
  · rw [sub_self]; exact .zero

omit [ArcTheory] in
lemma pure_pair (q : KV 4) (i j : Fin 2) :
    pureCo q i ⬝ᵥ (Pl *ᵥ pureCo q j) = if i = j then 1 else 0 := by
  rw [plane_act, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [pureCo]

omit [ArcTheory] in
lemma purebound {q} (h : Price 0 q) : Price 0 (pureCo q) := by
  unfold pureCo; zprice [h]

lemma pair (h : Straight b) (ht : 0 ≤ t) (hu : Price t (b.u-Pl))
    {a c i j} (ai : Price t (a - pureCo b.q i)) (cj : Price t (c - pureCo b.q j)) :
    Price t (a ⬝ᵥ (b.u *ᵥ c) - if i = j then 1 else 0) := by
  rw [← pure_pair b.q i j]
  have pc : Price 0 c := by zprice [purebound h.q, cj, ht]
  apply Price.sub_trans (b := pureCo b.q i ⬝ᵥ (b.u *ᵥ c))
  · rw [← sub_dotProduct]
    fprice [ai, h.planar.price, pc]
  rw [← dotProduct_sub]
  have e : Price t (b.u *ᵥ c - Pl *ᵥ pureCo b.q j) := by
    apply Price.sub_trans (b := Pl *ᵥ c)
    · rw [← Matrix.sub_mulVec]; fprice [hu, pc]
    · rw [← Matrix.mulVec_sub]; fprice [price_plane, cj]
  fprice [e, purebound h.q]

structure UnitNorm (b : Bench) (a : KV 4) : Prop where
  pos : 0 < SW.sq b.u a
  price : ExactPrice 0 (SW.sq b.u a)

lemma normalize (h : Straight b) (ht : 0 < t) (hu : Price t (b.u-Pl))
    {a i} (ha : Price t (a - pureCo b.q i)) :
    UnitNorm b a ∧ Price t (b.normalize a - pureCo b.q i) := by
  have e : Price t (SW.sq b.u a - 1) := by simpa [SW.sq] using h.pair ht.le hu ha ha
  have pos : 0 < SW.sq b.u a := by zprice +sign [ht, e]
  have p : ExactPrice 0 (SW.sq b.u a) := by zprice [ht, e]
  refine ⟨⟨pos,p⟩,?_⟩
  have x := K.sqrt_pos.mpr pos
  set r := K.sqrt (SW.sq b.u a)
  have sqr : r^2 = SW.sq b.u a := K.sq_sqrt pos.le
  have err : Price t (r⁻¹ - 1) := by
    have er : Price t ((r-1)*(r+1)) := by
      rw [show (r-1)*(r+1)=r^2-1 by ring, sqr]; exact e
    have pr : ExactPrice 0 r := by zprice [p,sqr]
    rw [show r⁻¹ - 1 = -(r-1)/r by field_simp [x.ne']; ring]
    zprice +sign [er,x,pr]
  apply Price.sub_trans (b := a) _ ha
  change Price t (r⁻¹ • a - a)
  nth_rw 2 [← one_smul K a]
  rw [← sub_smul]
  zprice [err,purebound h.q,ha,ht]

def second (b : Bench) :=
  b.screen 2 - (b.co 0 ⬝ᵥ (b.u *ᵥ b.screen 2)) • b.co 0

lemma gram (h : Straight b) (ht : 0 < t) (hu : Price t (b.u-Pl)) :
    UnitNorm b (b.screen 1) ∧ UnitNorm b (second b) ∧ Price t (b.co - pureCo b.q) := by
  obtain ⟨n, e⟩ := h.normalize ht hu (h.screen hu 0)
  change Price t (b.co 0 - pureCo b.q 0) at e
  have f : Price t (b.screen 2 - pureCo b.q 1) := h.screen hu 1
  have g := h.pair ht.le hu e f
  rw [ite_eq_right (by decide), sub_zero] at g
  have es : Price t (second b - pureCo b.q 1) := by
    rw [second, sub_right_comm]
    zprice [f, g, e, purebound h.q, ht]
  obtain ⟨m, e'⟩ := h.normalize ht hu es
  refine ⟨n, m, fun i => ?_⟩
  fin_cases i
  · exact e
  · exact e'

lemma norms (h : Straight b) :
    UnitNorm b (b.screen 1) ∧ UnitNorm b (second b) ∧ Price 0 b.co := by
  obtain ⟨_, he, hu⟩ := h.planar.close
  obtain ⟨f,g,e⟩ := h.gram he hu
  exact ⟨f,g,by zprice [e, he, purebound h.q]⟩

/-! ## Exact normalization -/

omit [ArcTheory] in
lemma UnitNorm.root {a} (h : UnitNorm b a) :
    ExactPrice 0 (K.sqrt (SW.sq b.u a)) := by simpa using h.price.sqrt h.pos.le

omit [ArcTheory] in
lemma UnitNorm.eq {a} (h : UnitNorm b a) :
    b.normalize a ⬝ᵥ (b.u *ᵥ b.normalize a) = 1 := by
  rw [Bench.normalize, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, inv_pow, K.sq_sqrt h.pos.le]
  exact inv_mul_cancel₀ h.pos.ne'

omit [ArcTheory] in
public lemma u_symm (h : Straight b) : b.u.IsSymm :=
  h.symm.inv.sub ((show (Matrix.vecMulVec (axis : KV 4) axis).IsSymm by
    ext i j : 1; exact mul_comm _ _).smul _)

lemma orth (h : Straight b) (i j) :
    b.co i ⬝ᵥ (b.u *ᵥ b.co j) = if i = j then 1 else 0 := by
  have e : b.co 0 ⬝ᵥ (b.u *ᵥ b.co 0) = 1 := h.norms.1.eq
  have z : b.co 0 ⬝ᵥ (b.u *ᵥ b.co 1) = 0 := by
    change _ ⬝ᵥ (_ *ᵥ b.normalize (second b)) = 0
    rw [Bench.normalize, Matrix.mulVec_smul, dotProduct_smul, second, Matrix.mulVec_sub,
      dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, e, smul_eq_mul, smul_eq_mul,
      mul_one, sub_self, mul_zero]
  fin_cases i <;> fin_cases j
  · exact e
  · exact z
  · exact (dotSwap h.u_symm _ _).trans z
  · exact h.norms.2.1.eq

omit [ArcTheory] in
lemma co_dot (v) (a : b.screen 1 ⬝ᵥ v = 0) (s : b.screen 2 ⬝ᵥ v = 0)
    (i) : b.co i ⬝ᵥ v = 0 := by
  fin_cases i <;> simp [Bench.co, Bench.normalize, a, s]

omit [ArcTheory] in
lemma axisCv : cv axis = axis := by
  funext i
  simp only [cv, axis, Pi.single_apply]
  split <;> simp

omit [ArcTheory] in
lemma pol (b : Bench) : b.h = pols (fun i => cv (b.co i)) := by
  funext i
  ext k l : 1
  unfold Bench.h pols
  split <;> simp [EE.sym, Matrix.vecMulVec, cv]

lemma setup [SW.Theory] (h : Straight b) : b.Setup := by
  have sy : (cm b.u).IsSymm := h.u_symm.map _
  have g : Setup (cm b.u)⁻¹ (cm b.u) (cv b.q) axis := by
    refine ⟨sy.inv, Matrix.nonsing_inv_mul _ (Ne.isUnit ?_), ?_⟩
    · rw [cm_det]
      simpa using h.planar.det.ne_zero
    · simp [axis, cv, h.first]
  have n : SW.sq (cm b.u) (cv b.q) = 0 := by
    rw [cm_sq, Bench.u, SW.sq]
    simp [SW.sq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, axis, h.first]
  refine ⟨g, n, ?_⟩
  rw [pol]
  apply SW.Theory.frame_pols g n
  apply coframe g sy n
  · intro i; rw [← axisCv, cv_dot, co_dot]; simp
    all_goals simp [axis, Bench.screen]
  · intro i
    have e i : b.screen i ⬝ᵥ b.k = 0 := by
      simp [Bench.screen, div_mul_cancel₀ _ h.k.ne_zero]
    rw [← cm_vec, cv_dot]
    change ((b.co i ⬝ᵥ b.k : K) : KC) = 0
    rw [co_dot _ (e _) (e _)]; simp
  · intro i j
    rw [← cm_vec, cv_dot, h.orth]
    split <;> simp

/-! ## Calibrated polarization -/

omit [ArcTheory] in
lemma pols_price {c : Fin 2 → Vec KC} (p : Price 0 c) : Price 0 (pols c) := by
  intro i
  unfold pols
  split
  · unfold Matrix.vecMulVec; fprice [p]
  · intro k l; unfold EE.sym; fprice [p]

omit [ArcTheory] in
lemma pols_err {c d : Fin 2 → Vec KC} (ht : 0 ≤ t) (p : Price 0 c) (e : Price t (c-d)) :
    Price t (pols c - pols d) := by
  have q : Price 0 d := by zprice [ht,p,e]
  have prod (i k j l) : Price t (c i k * c j l - d i k * d j l) := by
    apply Price.sub_trans (b := c i k * d j l)
    · rw [← mul_sub, ← zero_add t]; exact (p i k).mul (e j l)
    · rw [← sub_mul, ← add_zero t]; exact (e i k).mul (q j l)
  intro i k l
  simp only [Pi.sub_apply, Matrix.sub_apply, pols]
  split
  · rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm]
    exact (prod _ _ _ _).sub (prod _ _ _ _)
  · simp only [EE.sym, Matrix.of_apply]
    rw [add_sub_add_comm]
    exact (prod _ _ _ _).add (prod _ _ _ _)

omit [ArcTheory] in
lemma pure_err {q q' : KV 4} (e : Price t (q - q')) : Price t (pureCo q - pureCo q') := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [pureCo, Price.zero]
  · exact e 1
  · exact e 2

public lemma law [SW.Theory] (h : Straight b) : BenchLaw b := by
  have pc := h.norms.2.2
  have pp : Price 0 (fun i => cv (b.co i)) := fun i => price_cv (pc i)
  refine ⟨h.setup, h.planar.price, h.planar.inv, h.k.low, pc, ?_, ?_, ?_⟩
  · rw [pol]; exact pols_price pp
  · intro t hs
    refine ⟨u_sub hs, ?_⟩
    have e : b.u⁻¹ - b.g = b.u⁻¹ * (b.g⁻¹ - b.u) * b.g := by
      rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ h.planar.det.ne_zero.isUnit, one_mul,
        mul_assoc, Matrix.nonsing_inv_mul _ h.base.det.ne_zero.isUnit, mul_one]
    rw [e]; fprice [h.planar.inv, (u_sub hs).sub_symm, h.base.price]
  · intro t ht hs hg q eq
    have pe : Price t (b.co - pureCo b.q) := by
      rcases ht.eq_or_lt with rfl|ht'
      · exact pc.sub (purebound h.q)
      · exact (h.gram ht' (h.deviation hs hg)).2.2
    have e := pe.sub_trans (pure_err eq)
    refine ⟨e, ?_⟩
    rw [pol]
    exact pols_err ht pp (fun i => err_cv (e i))

/-! ## Arc and lift compatibility -/

public lemma arc [ElemTheory] {f : K → Bench}
    (h : ∀ x ∈ delta, Straight (f x)) (g : Arc (fun x => (f x).g)) (q : Arc (fun x => (f x).q)) :
    Arc (fun x => (f x).u) ∧ Arc (fun x => (f x).u⁻¹) ∧
      Arc (fun x => (f x).co) ∧ Arc (fun x => (f x).h) := by
  have z := h 0 zero_mem_delta
  have gi := g.matrix_invZ (fun x hx => (h x hx).base.det.price) z.base.det.low
  have u : Arc (fun x => (f x).u) :=
    gi.sub ((q.dotZ (gi.mulVecZ q)).smul (.const _))
  refine ⟨u, u.matrix_invZ (fun x hx => (h x hx).planar.det.price) z.planar.det.low, ?_⟩
  have k := u.mulVecZ q
  have sc i : Arc (fun x => (f x).screen i) := by
    refine .sub (.const _) ?_
    intro j
    simp only [Pi.single_apply]
    split
    · exact (k.apply i).div (k.apply 3) (fun x hx => (h x hx).k.price) z.k.low
    · exact .const _
  have norm {a} (p : Arc a) (n : ∀ x ∈ delta, UnitNorm (f x) (a x)) :
      Arc (fun x => (f x).normalize (a x)) := by
    have o := n 0 zero_mem_delta
    exact (((p.dotZ (u.mulVecZ p)).sqrt o.price.low
      (fun x hx => (n x hx).price.price.sub o.price.price)).inv
        (fun x hx => (n x hx).root.price) o.root.low).smul p
  have co : Arc (fun x => (f x).co) := by
    have a := norm (sc 1) (fun x hx => (h x hx).norms.1)
    have b : Arc (fun x => second (f x)) :=
      (sc 2).sub ((a.dotZ (u.mulVecZ (sc 2))).smul a)
    intro i
    fin_cases i
    · exact a
    · exact norm b (fun x hx => (h x hx).norms.2.1)
  refine ⟨co, fun i j k => ?_⟩
  unfold Bench.h pols
  have m p q := ((co.apply p).apply j).mul ((co.apply q).apply k)
  dsimp only
  split
  · exact ((m 0 0).sub (m 1 1)).ofK
  · exact ((m 0 1).add (m 1 0)).ofK

variable {A R : Type} [Reps A R] {D : Set A}

omit [ArcTheory] in
lemma liftDot {f g : A → KV 4} (p : LiftsOn f D) (q : LiftsOn g D) :
    LiftsOn (fun x => f x ⬝ᵥ g x) D :=
  .sum (fun i _ => (p.apply i).mul (q.apply i))

omit [ArcTheory] in
lemma liftInv {m : A → KMat 4 4} (p : LiftsOn m D) (ne : ∀ x ∈ D, (m x).det ≠ 0) :
    LiftsOn (fun x => (m x)⁻¹) D :=
  ⟨fun x => (p.model x)⁻¹, fun _ hx _ i => (p.models hx i).inv_mat (ne _ hx)⟩

public lemma lifts {f : A → Bench}
    (h : ∀ x ∈ D, Straight (f x)) (g : LiftsOn (fun x => (f x).g) D)
    (q : LiftsOn (fun x => (f x).q) D) :
    LiftsOn (fun x => (f x).u) D ∧ LiftsOn (fun x => (f x).u⁻¹) D ∧
      LiftsOn (fun x => (f x).co) D ∧ LiftsOn (fun x => (f x).h) D := by
  have gi := liftInv g (fun x hx => (h x hx).base.det.ne_zero)
  have u : LiftsOn (fun x => (f x).u) D :=
    gi.sub ((liftDot q (gi.mulVec q)).smul (.const _))
  refine ⟨u, liftInv u (fun x hx => (h x hx).planar.det.ne_zero), ?_⟩
  have k := u.mulVec q
  have sc i : LiftsOn (fun x => (f x).screen i) D := by
    refine .sub (.const _) (.pi fun j => ?_)
    simp only [Pi.single_apply]
    split
    · simp only [div_eq_mul_inv]
      exact (k.apply i).mul ((k.apply 3).inv fun x hx => (h x hx).k.ne_zero)
    · exact .const _
  have norm {a} (p : LiftsOn a D) (n : ∀ x ∈ D, UnitNorm (f x) (a x)) :
      LiftsOn (fun x => (f x).normalize (a x)) D :=
    ((liftDot p (u.mulVec p)).sqrt.inv (fun x hx => (n x hx).root.ne_zero)).smul p
  have co : LiftsOn (fun x => (f x).co) D := by
    have a := norm (sc 1) (fun x hx => (h x hx).norms.1)
    have b : LiftsOn (fun x => second (f x)) D :=
      (sc 2).sub ((liftDot a (u.mulVec (sc 2))).smul a)
    refine .pi fun i => ?_
    fin_cases i
    · exact a
    · exact norm b (fun x hx => (h x hx).norms.2.1)
  refine ⟨co, .pi fun i => .matrix fun j k => ?_⟩
  simp only [Bench.h, pols]
  have m p q := ((co.apply p).apply j).mul ((co.apply q).apply k)
  split
  · exact ((m 0 0).sub (m 1 1)).ofK
  · exact ((m 0 1).add (m 1 0)).ofK

end Straight

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane
