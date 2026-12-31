module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegKEll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Maximum
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.ScopedNS

/-!
# Elliptic estimates on the zoom field

Proof of the `KEllTheory` API.

We reduce to the unit-scale scalar Laplacian, by whitening,
affine changes of variables, and projection. In this reduction we also
allow a gain argument for the Laplacian bound, or a compact support
argument for the value bound. Then we pass to real representatives,
apply the maximum principle and a near-endpoint Schauder estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
noncomputable section

/-!
## Whitening an elliptic symbol

Choose an orthogonal basis and normalize using square roots in the
field. Upper and lower bounds for the symbol ensure good prices
for both the factor and its inverse.
-/

section
namespace Reg.KProof
open ZoomCalc
open scoped Matrix

variable [Zoom] {n : ℕ}

variable {A : KMat n n}

theorem whiten (h : KSPD A) :
    ∃ N : KMat n n, N * (A * Nᵀ) = 1 := by
  obtain ⟨c, hc, _, hl⟩ := h.lower
  have := invertibleOfNonzero (two_ne_zero' K)
  have hb := LinearMap.BilinForm.exists_orthogonal_basis
    (B := A.toBilin') ⟨(Matrix.isSymm_toBilin'_iff_isSymm.mpr h.symm).eq⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hb
  obtain ⟨v, hv⟩ := hb
  let q (i) := A.toBilin' (v i) (v i)
  have hq (i) : 0 < q i := by
    unfold q
    rw [Matrix.toBilin'_apply']
    obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := Function.ne_iff.mp (v.ne_zero i)
    refine lt_of_lt_of_le (mul_pos hc ?_) (hl (v i))
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
  refine ⟨Matrix.of fun i => (q i).sqrt⁻¹ • v i, ?_⟩
  ext i j
  change ((q i).sqrt⁻¹ • v i) ⬝ᵥ (A *ᵥ ((q j).sqrt⁻¹ • v j)) = _
  rw [← Matrix.toBilin'_apply', map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.one_apply]
  split
  · subst j
    rw [← mul_assoc, ← sq, inv_pow, K.sq_sqrt (hq i).le]
    exact inv_mul_cancel₀ (hq i).ne'
  · rw [show A.toBilin' (v i) (v j) = 0 from hv ‹_›, mul_zero, mul_zero]

theorem frame (h : KSPD A) :
    ∃ M N : KMat n n, Price 0 M ∧ Price 0 N ∧ M * N = 1 ∧ M * Mᵀ = A := by
  obtain ⟨N, hN⟩ := whiten h
  obtain ⟨c, hc, hb, hl⟩ := h.lower
  have he := mul_eq_one_comm.mp hN
  have hp (i j) : Price 0 (N i j) := by
    have hs : N i ⬝ᵥ (A *ᵥ N i) = 1 :=
      (Matrix.ext_iff.mpr hN i i).trans (Matrix.one_apply_eq ..)
    have hd : N i ⬝ᵥ N i ≤ c⁻¹ :=
      (mul_le_mul_iff_right₀ hc).mp ((hl _).trans_eq (hs.trans (mul_inv_cancel₀ hc.ne').symm))
    have le : N i j * N i j ≤ N i ⬝ᵥ N i :=
      Finset.single_le_sum (f := fun j => N i j * N i j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    have p : Price 0 (N i j ^ 2) :=
      hb.of_abs_le (by
        rw [abs_of_nonneg (sq_nonneg _), sq]
        exact le.trans (hd.trans (le_abs_self _)))
    simpa only [zero_div, K.sqrt_sq_eq_abs, price_abs_iff] using p.sqrt
  refine ⟨_, N, ?_, hp, he, ?_⟩
  · simpa only [zero_add] using h.price.matMul (show Price 0 Nᵀ from fun i j => hp j i)
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, h.symm.eq,
      ← Matrix.mul_assoc, he, Matrix.one_mul]

end Reg.KProof
end

/-!
## Affine changes of variables
-/

section
namespace Reg.KProof
open ZoomCalc
open scoped Matrix

variable [Zoom] {n : ℕ}

def affine (x : KV n) (M : KMat n n) (z : KV n) := x + M *ᵥ z

variable [ArcTheory] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {x y : KV n} {M : KMat n n} {f : KV n → E}

omit [ArcTheory] in section

theorem lifts_affine {U} : LiftsOn (affine x M) U :=
  (LiftsOn.const x).add (LiftsOn.id.linear M.mulVecLin)

theorem hol_affine {U} : Hol (affine x M) U :=
  (Hol.const x).add (Hol.id.linear M.mulVecLin)

theorem at_affine : HolAt (affine x M) y :=
  hol_affine.atZ .univ

end

theorem dif_affine (v) :
    difZ (affine x M) y v = M *ᵥ v := by
  change difZ (fun z => x + M.mulVecLin z) y v = _
  rw [(HolAt.const x).difZ_add (HolAt.id.linear _), difZ_const, zero_add,
    HolAt.id.difZ_linear, difZ_id]
  rfl

open Cal (D)

theorem d_affine (h : HolAt f (affine x M y)) (i) :
    D i (fun z => f (affine x M z)) y = ∑ j, M j i • D j f (affine x M y) := by
  have he : M *ᵥ Pi.single i 1 = ∑ j, M j i • Pi.single j (1 : K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [Cal.D_zoom, h.difZ_comp at_affine, dif_affine, he, h.difZ_dir_sum]
  exact Finset.sum_congr rfl fun _ _ => h.difZ_dir_smul ..

open Filter

theorem dd_affine (h : HolAt f (affine x M y)) (i j) :
    D i (D j (fun z => f (affine x M z))) y =
      ∑ k, ∑ l, (M k i * M l j) • D k (D l f) (affine x M y) := by
  have he : D j (fun z => f (affine x M z)) =ᶠ[nhdsZ y]
      fun z => ∑ l, M l j • D l f (affine x M z) :=
    (at_affine.contAtZ.tendsto.eventually h.eventually).mono fun _ hz => d_affine hz j
  have hd (l) : HolAt (D l f) (affine x M y) :=
    h.holAt_difZ_const _
  rw [Cal.D_zoom, difZ_congr he, HolAt.difZ_sum
      (fun l _ => (HolAt.const _).smul ((hd l).comp at_affine)), Finset.sum_comm (f :=
        fun k l => (M k i * M l j) • D k (D l f) _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [((hd l).comp at_affine).difZ_const_smul, ← Cal.D_zoom,
    d_affine (hd l), Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [← mul_smul, mul_comm]

theorem lap_affine (h : HolAt f (affine x M y)) :
    kLap 1 (fun z => f (affine x M z)) y =
      kLap (M * Mᵀ) f (affine x M y) := by
  simp only [kLap_one, dd_affine h]
  rw [Finset.sum_comm]
  simp only [kLap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {p q : ℝ}

theorem jet_affine (h : HolAt f (affine x M y)) (hM : Price (-p) M)
    (hj : JetPrice 0 q f (affine x M y)) :
    JetPrice p q (fun z => f (affine x M z)) y where
  val := hj.val
  d i := by
    rw [d_affine h]
    exact .sum fun j _ => ((hM.entry j i).smul (hj.d j)).mono (by linarith)
  dd i j := by
    rw [dd_affine h]
    exact .sum fun k _ => .sum fun l _ =>
      (((hM.entry k i).mul (hM.entry l j)).smul (hj.dd k l)).mono (by linarith)

theorem jet_return (h : HolAt f x) {N} (hN : Price (-p) N) (he : M * N = 1)
    (hj : JetPrice 0 q (fun z => f (affine x M z)) 0) :
    JetPrice p q f x := by
  let b := -(N *ᵥ x)
  have hx : affine b N x = 0 := neg_add_cancel _
  have hg : HolAt (fun z => f (affine x M z)) (affine b N x) :=
    HolAt.comp (by rw [hx, affine, Matrix.mulVec_zero, add_zero]; exact h) at_affine
  rw [← hx] at hj
  have huv (z) : affine x M (affine b N z) = z := by
    rw [affine, affine, Matrix.mulVec_add, show b = -(N *ᵥ x) from rfl, Matrix.mulVec_neg]
    simp [Matrix.mulVec_mulVec, he]
  simpa only [huv] using jet_affine hg hN hj

omit [ArcTheory] in
theorem affine_maps_disc (hm : Price p M) :
    Set.MapsTo (affine x M) (disc (q-p) y) (disc q (affine x M y)) := by
  rintro z ⟨r, hr, hz⟩
  rw [mem_disc, affine, affine, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
  exact (hm.mulVec hz).high (by linarith)

/-- The normalized estimate to be proved by real methods. The
value-bound is only required away from zero. -/
def UnitBound (n : ℕ) (E : Type) [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    {R : Type} [Reps E R] : Prop :=
  0 < n → ∀ {q : ℝ} {f : KV n → E},
    LiftsOn f {x | Price 0 x} →
    (∃ w, ∀ x, Price 0 x → Hol f (disc w x)) →
    (∀ x, Price 0 x → ∀ i, 1 ≤ |x i| → Price q (f x)) →
    (∀ x, Price 0 x → Price q (kLap 1 f x)) →
    JetPrice 0 q f 0

variable {R : Type} [Reps E R]

theorem UnitBound.switch (h : UnitBound n E) (hn : 0 < n)
    {N : KMat n n} (hM : Price 0 M) (hN : Price 0 N) (he : M * N = 1)
    {s : K} (hs : ExactPrice p s)
    {U : Set (KV n)} (hl : LiftsOn f U)
    (hw : ∃ w, ∀ z ∈ U, Hol f (disc w z))
    (hd : ∀ z, Price 0 z → affine x (s • M) z ∈ U)
    (hb : ∀ z, Price 0 z → ∀ i, 1 ≤ |z i| → Price q (f (affine x (s • M) z)))
    (hk : ∀ y ∈ U, Price (q-2*p) (kLap (M * Mᵀ) f y)) :
    JetPrice p q f x := by
  obtain ⟨w, hw⟩ := hw
  have hx : x ∈ U := by simpa [affine] using hd 0 .zero
  have hu (z) (hz : z ∈ U) : HolAt f z := ⟨_, hw z hz⟩
  have hm : Price p (s • M) := (hs.price.smul hM).mono (by linarith)
  have hni : Price (-p) (s⁻¹ • N) := (hs.inv.price.smul hN).mono (by linarith)
  have hei : (s • M) * (s⁻¹ • N) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, he, smul_smul, mul_inv_cancel₀ hs.ne_zero, one_smul]
  refine jet_return (hu x hx) hni hei
    (h hn (hl.comp lifts_affine (fun _ hz => hd _ hz))
      ⟨w-p, fun z hz => (hw _ (hd z hz)).comp hol_affine (affine_maps_disc hm)⟩ hb ?_)
  have heq (t : K) (A) (y) : kLap (t • A) f y = t • kLap A f y := by
    simp only [kLap, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  intro z hz
  rw [lap_affine (hu _ (hd z hz)), Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, heq, heq]
  exact (hs.price.smul (hs.price.smul (hk _ (hd z hz)))).mono (by linarith)

end Reg.KProof
end

/-!
## Interior, compact support, and derivative gain estimates

Reduced to the normalized estimate (`UnitBound`). For gain, work
on one slightly smaller disc (so a fixed gain is available); start
from uniform crude prices by uniformity of the analytic width. Iterate,
then close up the width loss. For compact support, enlarge by a
scalar of price zero so the outside value hypotheses for the normalized
estimate are fulfilled.
-/

section
namespace Reg.KProof
open ZoomCalc
open scoped Matrix

variable [Zoom] {n : ℕ}

variable [ArcTheory] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [Reps E R] {f : KV n → E} {A : KMat n n} {x : KV n} {p q : ℝ}

omit [ArcTheory] [Cart E] [Reps E R] in
theorem closer (h : ∀ r, p < r → JetPrice r q f x) : JetPrice p q f x where
  val := (h _ (lt_add_one _)).val
  d i := .close fun t ht => ((h (q-t) (by linarith)).d i).mono (by linarith)
  dd i j := .close fun t ht => ((h ((q-t)/2) (by linarith)).dd i j).mono (by linarith)

theorem UnitBound.interior (h : UnitBound n E)
    (hA : KSPD A)
    (hl : LiftsOn f (disc p x))
    (hw : ∃ w, ∀ y ∈ disc p x, Hol f (disc w y))
    (hv : ∀ y ∈ disc p x, Price q (f y))
    (hk : ∀ y ∈ disc p x, Price (q-2*p) (kLap A f y)) :
    JetPrice p q f x := by
  rcases n.eq_zero_or_pos with hn|hn
  · subst n
    exact ⟨hv x mem_disc_self, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨M, N, hM, hN, he, rfl⟩ := frame hA
  refine closer fun r hr => ?_
  have hd (z) (hz : Price 0 z) : affine x (mon r • M) z ∈ disc p x := by
    rw [mem_disc, affine, add_sub_cancel_left]
    exact (((Price.mon r).smul hM).mulVec hz).high (by linarith)
  exact h.switch hn hM hN he (.mon r) hl hw hd
    (fun z hz _ _ => hv _ (hd z hz)) (fun y hy => (hk y hy).mono (by linarith))

omit [Reps E R] in
theorem crude
    (hw : ∃ w, ∀ y ∈ disc p x, Hol f (disc w y))
    (hv : ∀ y ∈ disc p x, Price q (f y)) :
    ∃ s : ℝ, ∀ y ∈ disc p x, JetPrice p s f y := by
  obtain ⟨w, hw⟩ := hw
  let r := max p w
  have hr : p ≤ r := le_max_left ..
  have hp (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  refine ⟨q-2*(r-p), fun y hy => ?_⟩
  have hu : Hol f (disc r y) := (hw y hy).mono (disc_anti (le_max_right ..))
  have hd (j) (z) (hz : z ∈ disc r y) :=
    hu.price_difZ_disc (fun _ h => hv _ (disc_subset hy (disc_anti hr h))) hz (hp j)
  exact ⟨(hv y hy).mono (by linarith),
    fun i => (hd i y mem_disc_self).mono (by linarith),
    fun i j => ((hu.hol_difZ_const (.disc ..) _).price_difZ_disc (hd j)
      mem_disc_self (hp i)).mono (by linarith)⟩

theorem UnitBound.gain (h : UnitBound n E)
    (hA : KSPD A)
    (hl : LiftsOn f (disc p x))
    (hw : ∃ w, ∀ y ∈ disc p x, Hol f (disc w y))
    (hv : ∀ y ∈ disc p x, Price q (f y))
    (hk : ∀ r : ℝ, p < r → ∃ e : ℝ, 0 < e ∧ ∀ y ∈ disc r x,
      ∀ s : ℝ, s < q → JetPrice r s f y → Price (min q (s + e) - 2*r) (kLap A f y)) :
    JetPrice p q f x := by
  obtain ⟨w, hw⟩ := hw
  refine closer fun r hr => ?_
  obtain ⟨e, he, hg⟩ := hk r hr
  have hd : disc r x ⊆ disc p x := disc_anti hr.le
  obtain ⟨s, hs⟩ := crude ⟨w, fun _ hy => hw _ (hd hy)⟩ (fun _ hy => hv _ (hd hy))
  by_contra bad
  have top {t} (ht : JetPrice r t f x) : t < q :=
    lt_of_not_ge fun h => bad (ht.mono h)
  have all (n : ℕ) : ∀ y ∈ disc r x, JetPrice r (s+n*e) f y := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      have hlt := top (ih x mem_disc_self)
      have next (y) (hy : y ∈ disc r x) : JetPrice r (min q (s+n*e+e)) f y := by
        apply h.interior hA
        all_goals rw [disc_eq hy]
        · exact hl.mono hd
        · exact ⟨w, fun _ hz => hw _ (hd hz)⟩
        · exact fun _ hz => (hv _ (hd hz)).mono (min_le_left ..)
        · exact fun _ hz => hg _ hz _ hlt (ih _ hz)
      have ht := (min_lt_iff.mp (top (next x mem_disc_self))).resolve_left (lt_irrefl _)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ← min_eq_right ht.le]
      exact next
  obtain ⟨N, hN⟩ := exists_nat_gt ((q-s)/e)
  linarith [top (all N x mem_disc_self), (div_lt_iff₀ he).mp hN]

omit [ArcTheory] in
theorem large {N : KMat n n} (hN : Price 0 N)
    (hx : Price 0 x) {C : K} (hC : Price 0 C) :
    ∃ s : K, 0 < s ∧ ExactPrice 0 s ∧
      ∀ y : KV n, (∀ i, |y i| ≤ C) → ∀ i, |(N *ᵥ (y-x)) i| < s := by
  let b (i) := ∑ j, |N i j| * (|C| + |x j|)
  have hb (i) : Price 0 (b i) := .sum fun j _ =>
    ((hN.entry i j).abs.mul (hC.abs.add (hx.apply j).abs)).mono (by norm_num)
  let t := ∑ i, |b i|
  have h : 1 ≤ t+1 := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨t+1, lt_of_lt_of_le zero_lt_one h,
    ⟨(Price.sum (fun i _ => (hb i).abs)).add .one,
      ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact h.trans (le_abs_self _))⟩, ?_⟩
  intro y hy i
  apply lt_of_le_of_lt _ (lt_add_one t)
  have hi : b i ≤ t := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans hi)
  intro j _
  rw [abs_mul, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add ((hy j).trans (le_abs_self _)) le_rfl)) (abs_nonneg _)

theorem UnitBound.compact (h : UnitBound n E) (hn : 0 < n)
    (hA : KSPD A)
    (hl : LiftsOn f {x | Price 0 x})
    (hw : ∃ w, ∀ x, Price 0 x → Hol f (disc w x))
    (hc : ∃ C : K, Price 0 C ∧ ∀ x, Price 0 x → f x ≠ 0 → ∀ i, |x i| ≤ C)
    (hk : ∀ x, Price 0 x → Price q (kLap A f x))
    (x) (hx : Price 0 x) : JetPrice 0 q f x := by
  obtain ⟨M, N, hM, hN, he, rfl⟩ := frame hA
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨s, hpos, hs, hbig⟩ := large hN hx hC
  have hd (z) (hz : Price 0 z) : Price 0 (affine x (s • M) z) :=
    hx.add (((hs.price.smul hM).mulVec hz).mono (by norm_num))
  refine h.switch hn hM hN he hs hl hw hd ?_ (fun _ hy => (hk _ hy).mono (by linarith))
  intro z hz i hi
  by_cases h0 : f (affine x (s • M) z) = 0
  · rw [h0]; exact .zero
  have hb := hbig _ (hc _ (hd z hz) h0) i
  rw [affine, add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.mul_smul,
    mul_eq_one_comm.mp he, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos hpos] at hb
  exact (not_lt_of_ge (le_mul_of_one_le_right hpos.le hi) hb).elim

open Cal (D)

omit [Reps E R] in
theorem dd_linear (h : HolAt f x) (L : E →ₗ[K] K) (i j) :
    D i (D j (fun z => L (f z))) x = L (D i (D j f) x) := by
  have hd : HolAt (D j f) x := h.holAt_difZ_const _
  exact (difZ_congr (h.eventually.mono fun _ hz => hz.difZ_linear L _) _).trans
    (hd.difZ_linear L _)

theorem UnitBound.of_scalar [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    (h : UnitBound n K) : UnitBound n E := by
  rintro hn q g hl ⟨w, hw⟩ hb hk
  have hu (z) (hz : Price 0 z) : HolAt g z := ⟨_, hw z hz⟩
  let L (i : Cart.Index E) : E →ₗ[K] K :=
    (LinearMap.proj i).comp Cart.coord.toLinearMap
  have hj (i) : JetPrice 0 q (fun z => L i (g z)) 0 := by
    refine h hn (hl.linear (L i)) ⟨w, fun z hz => (hw z hz).linear _⟩
      (fun z hz j hj => Cart.price_iff.mp (hb z hz j hj) i) ?_
    intro z hz
    have p : Price q (L i (kLap 1 g z)) := Cart.price_iff.mp (hk z hz) i
    simpa only [kLap_one, dd_linear (hu z hz), map_sum] using p
  exact {
    val := Cart.price_iff.mpr fun i => (hj i).val
    d j := Cart.price_iff.mpr fun i =>
      Eq.mp (congrArg (Price _) ((hu 0 .zero).difZ_linear (L i) (Pi.single j 1))) ((hj i).d j)
    dd j k := Cart.price_iff.mpr fun i =>
      Eq.mp (congrArg (Price _) (dd_linear (hu 0 .zero) (L i) j k)) ((hj i).dd j k) }

end Reg.KProof
end

/-!
## Getting the endpoint price estimate from a rough bound

Apply Schauder with Hölder exponent close enough to zero to incur
an arbitrarily small loss in the price. We formulate this with a value
bound only outside a ball: inside, first get it by the maximum principle.
-/

section
namespace Reg.KProof
open ZoomCalc
open scoped Matrix

open Ultra Set Metric
open scoped FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {n : ℕ}

/-! ### Value bound -/

theorem upper (hn : 0 < n) {u : V n → ℝ} (hu : ContDiff ℝ 2 u)
    {s : ℝ} (hs : 0 < s)
    (hb : ∀ x, ‖x‖ = 2 → u x ≤ s)
    (hk : ∀ x, ‖x‖ ≤ 2 → |trLap 1 u x| ≤ s)
    (z) (hz : ‖z‖ ≤ 2) :
    u z ≤ 5 * s := by
  let i : Fin n := ⟨0, hn⟩
  let l : V n →L[ℝ] ℝ := .proj i
  let q (x) := (l x)^2
  have hq : ContDiff ℝ 2 (s • q) := (l.contDiff.pow 2).const_smul s
  have hv : ContDiff ℝ 2 (u + s • q) := hu.add hq
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hs.le (sq_nonneg (l z))))
    (maximum_compact hn (isCompact_closedBall 0 2) .empty
      hv.continuous.continuousOn ?_ (mem_closedBall_zero_iff.mpr hz))
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rcases hx.eq_or_lt with he | hl
  · left
    have hle : |l x| ≤ 2 := (norm_le_pi_norm x i).trans he.le
    have hle' : (l x)^2 ≤ (2:ℝ)^2 := sq_le_sq.mpr (by simpa using hle)
    change u x + s * (l x)^2 ≤ _
    linarith [hb x he, mul_le_mul_of_nonneg_left hle' hs.le]
  · right
    refine ⟨closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hl),
      hv.differentiable (by simp) x, fun _ => ⟨hv.contDiffAt, _, spd_one _, ?_⟩⟩
    have he : trLap 1 q x = 2 := by
      have e : (fun j => l (Pi.single j 1)) = Pi.single i 1 := by
        ext j
        simp [l, Pi.single_apply, eq_comm]
      rw [trLap_sq 1 l, e]
      simp
    rw [trLap_add _ hu.contDiffAt hq.contDiffAt, trLap_smul, he, smul_eq_mul]
    linarith [(abs_le.mp (hk x hx)).1]

variable [Zoom] {u : Hy (V n → ℝ)} {q : ℝ}

/-- Hypotheses on scale two. -/
structure Box (u : Hy (V n → ℝ)) (q : ℝ) : Prop where
  dim : 0 < n
  smooth : Ev (ContDiff ℝ 2 u)
  tame (x : Hy (V n)) : Ev (‖x‖ ≤ 2) → JetAt wide 3 1 u x
  rim (x : Hy (V n)) : Ev (‖x‖ = 2) → u x ≲[thin] stepR q
  bulk (x : Hy (V n)) : Ev (‖x‖ ≤ 2) → trLap 1 u x ≲[thin] stepR q

omit [Zoom] in
theorem within (x : Hy (V n)) (hx : Halo 0 x) : Ev (‖x‖ ≤ 2) :=
  (hx.ball (show (0:ℝ)<2 by norm_num)).mono fun h => (mem_ball_zero_iff.mp h).le

namespace Box

theorem val (h : Box u q) {p} (hp : p < q) (x : Hy (V n)) (hx : Halo 0 x) :
    ‖u x‖ ≲ stepR p := by
  have hb : Ev (∀ y, ‖y‖ = 2 → |u y| < stepR p) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => thin_lt (h.rim y hy) hp
  have hk : Ev (∀ y, ‖y‖ ≤ 2 → |trLap 1 u y| < stepR p) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => thin_lt (h.bulk y hy) hp
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [h.smooth, hb, hk, within x hx] with _ hd hb hk hx
  rw [Real.norm_eq_abs, abs_abs, abs_of_pos (stepR_pos _)]
  rw [abs_le, neg_le]
  constructor
  · refine upper h.dim (u := -u) hd.neg (stepR_pos _)
      (fun y hy => (neg_le_abs _).trans (hb y hy).le) ?_ x hx
    intro y hy
    rw [trLap_neg, abs_neg]
    exact (hk y hy).le
  · exact upper h.dim hd (stepR_pos _)
      (fun y hy => (le_abs_self _).trans (hb y hy).le) (fun y hy => (hk y hy).le) x hx

/-! ### Full estimate -/

def op : Bulk n ℝ ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun s := ∑ i, ∑ j, (1 : Mat n n) i j • s.2.2 i j
    map_add' := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c s
      simp [Finset.mul_sum, mul_left_comm _ c] }

theorem rough (h : Box u q) :
    ∃ r, HC 1 2 (Halo 0) u (stepR r) := by
  obtain ⟨c, hc, _, he⟩ := jetAt_uniform wide (‖·‖ ≤ 2) (fun _ => 3) (fun _ => 1)
    (fun _ => u) (fun y => y) h.tame
  obtain ⟨r, hr⟩ := moderate_iff.mp hc
  refine ⟨r, HC.of_jet ⟨by norm_num, le_rfl⟩ (.halo _) fun x hx =>
    .of_bound .rfl ?_⟩
  filter_upwards [he, within x hx, hr] with _ he hx hr
  exact ⟨(he x hx).1, (show jnorm 3 u x ≤ c by simpa using (he x hx).2).trans
    ((le_abs_self _).trans hr)⟩

open Filter
open scoped Topology

omit [Zoom] in
theorem choose_small {p s : ℝ} (hp : p < s) (r : ℝ) :
    ∃ t ∈ Ioo (0:ℝ) 1, p < s * (1-t) + r*t := by
  have hc : Continuous (fun t => s * (1-t) + r*t) := by fun_prop
  have hl : p < s * (1-0) + r*0 := by simpa
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (hi.and
    ((hc.continuousWithinAt (x := 0)).eventually (lt_mem_nhds hl))).exists

theorem step_mul [UIdx] (a b : ℝ) :
    stepR (a*b) = stepR a ^ b := by
  unfold stepR
  rw [neg_mul_eq_neg_mul, Real.rpow_mul Zoom.big_pos.le]

variable [RegTheory]

theorem estimate (h : Box u q) {p} (hp : p < q) :
    ∃ α, HC α 2 (Halo 0) u (stepR p) := by
  obtain ⟨r, hr⟩ := h.rough
  have roughF : HC 1 0 (Halo 0) (trLap 1 u) (stepR r) := hr.state.map op
  obtain ⟨s, hps, hs⟩ := exists_between hp
  have sharp : HC 0 0 (Halo 0) (trLap 1 u) (stepR s) :=
    hc_zero_zero (by simpa using roughF.cd) fun x hx =>
      .of_le (.of_forall (norm_nonneg _))
        ((thin_lt (h.bulk x (within x hx)) hs).mono fun a => a.le)
  obtain ⟨t, ht, hlt⟩ := choose_small hps r
  have mid : HC t 0 (Halo 0) (trLap 1 u) (stepR (s*(1-t)+r*t)) := by
    simpa only [zero_mul, one_mul, zero_add, stepR_add, step_mul] using
      sharp.interpolate roughF le_rfl zero_le_one (.of_forall (stepR_pos _).le)
        (.of_forall (stepR_pos _).le) (show t ∈ Icc 0 1 from ⟨ht.1.le, ht.2.le⟩)
  have test : BulkTest (1 : Mat n n) (principal op) := fun _ _ hz => hz
  exact ⟨t, schauder (k := 0) (L := fun _ => op) ht
    (test.stable (spd_one _) ht) (.refl _)
    (HC.const (.const _))
    (mid.mono (.of_le (.of_forall (stepR_pos _).le) ((stepR_lt hlt).mono fun a => a.le)))
    ⟨_, hr.decrease ht.1.le ht.2.le⟩
    (h.val hp) (fun _ _ => .of_forall rfl)⟩

theorem bound (h : Box u q) (l : List (Fin n)) (hl : l.length ≤ 2) :
    ‖pds l u 0‖ ≲[thin] stepR q :=
  thin_close fun _ hp =>
    let ⟨_, hx⟩ := h.estimate hp
    Budget.of_bound _ (hx.bound l hl 0 (.refl _))

end Box

end Reg.KProof
end

/-!
## Transfer of the elliptic estimate

Choose smooth tame representatives, apply the real-variable estimate,
and conclude `KEllTheory`.
-/

section
open ZoomCalc Ultra Ell.Reg
open scoped FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

namespace Reg.KProof

variable [Zoom] {n : ℕ}

def World (n : ℕ) := {x : KV n | Price 0 x}

variable {x : KV n} {y : Hy (V n)}

theorem zero_world : 0 ∈ World n := show Price 0 (0 : KV n) from Price.zero

theorem inside (hx : x ∈ World n) : disc 0 x ⊆ World n := by
  intro z hz
  rw [← sub_add_cancel z x]
  exact (mem_disc.mp hz).price.add hx

theorem read_point (hy : Ev (‖y‖ ≤ 2)) : ∃ x ∈ World n, Reads x y := by
  have h : ‖y‖ ≲ 1 :=
    (Bound.of_le (.of_forall (norm_nonneg _)) hy).trans (.const _)
  obtain ⟨x, hx⟩ := Moderate.exists_norm_value (A := KV n) (Budget.of_bound wide h)
  exact ⟨x, hx.price_norm_iff.mpr (by simpa only [stepR_zero] using Budget.of_bound thin h), hx⟩

omit [Zoom] in
theorem finite_choice {ι : Type} [Finite ι] (P : Hy (ι → Prop)) (h : Ev (∃ i, P i)) :
    ∃ i : ι, Ev (P i) := by
  by_contra! bad
  have hn : Ev (∀ i, ¬ P i) := Filter.eventually_all.mpr fun i => ev_not.mpr (bad i)
  obtain ⟨_, hall, i, hi⟩ := (hn.and h).exists_point
  exact hall i hi

theorem rim (hy : Ev (‖y‖ = 2)) (hr : Reads x y) : ∃ i, 1 ≤ |x i| := by
  obtain ⟨i, hi⟩ := finite_choice (fun i => 1 ≤ |y i|) (by
    filter_upwards [hy] with _ hy
    by_contra! hb
    have h : ‖y‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hb
    linarith)
  exact ⟨i, Reads.one.le (hr i).abs hi⟩

variable {f : KV n → K} {u : Hy (V n → ℝ)}

theorem jet (ht : TameZ u (World n)) (hy : Ev (‖y‖ ≤ 2)) : JetAt wide 3 1 u y := by
  obtain ⟨x, hx, hr⟩ := read_point hy
  refine .of_iter (ht hx hr 3).1 (fun k hk => ?_)
  obtain ⟨i, hi⟩ := finite_choice (fun i : Fin 4 => k = (i:ℕ))
    (hk.mono fun h => ⟨⟨_, Nat.lt_succ_of_le h⟩, rfl⟩)
  exact Moderate.of_bound (ht hx hr i).2
    (Budget.of_bound _ (.of_ev_eq (hi.mono fun e => by rw [e])))

theorem single (i : Fin n) : Reads (Pi.single i 1 : KV n) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

open Cal (D)

variable [TransferTheory]
    (hm : ModelsOn f u (World n)) (ht : TameZ u (World n))

include hm ht

theorem read_d (hx : x ∈ World n) (hr : Reads x y) (i) :
    Reads (D i f x) (pd i u y) :=
  hm.reads_difZ ht ⟨_, inside hx⟩ hr (single i)

theorem read_dd (hx : x ∈ World n) (hr : Reads x y) (i j) :
    Reads (D i (D j f) x) (hess u y i j) := by
  have hv : Reads (![Pi.single i 1, Pi.single j 1] : Fin 2 → KV n)
      ![Pi.single i 1, Pi.single j 1] := by intro k; fin_cases k <;> exact single _
  have he := hm.reads_iterZ ht ⟨_, inside hx⟩ hr hv
  simp only [iterZ_succ, iterZ_zero] at he
  exact he.congr ((ht hx hr 2).1.mono fun hd =>
    (iteratedFDeriv_two_apply u y _).trans (hess_eq hd i j).symm)

theorem read_lap (hx : x ∈ World n) (hr : Reads x y) :
    Reads (kLap 1 f x) (trLap 1 u y) := by
  simp only [kLap_one, trLap_one]
  exact Reads.sum fun i _ => read_dd hm ht hx hr i i

theorem result [RegTheory] {q} (b : Box u q) : JetPrice 0 q f 0 where
  val := (hm zero_world .zero).price_norm_iff.mpr
    (b.bound [] (by simp))
  d i := by
    rw [sub_zero]
    exact (read_d hm ht zero_world .zero i).price_norm_iff.mpr
      (b.bound [i] (by simp))
  dd i j := by
    rw [mul_zero, sub_zero]
    exact (read_dd hm ht zero_world .zero i j).price_norm_iff.mpr
      (b.bound [i, j] le_rfl)

omit hm ht

theorem unit [RegTheory] [FilterTheory] : UnitBound n K := by
  rintro hn q f hl ⟨w, hw⟩ hb hk
  obtain ⟨u, hm, ht, hd⟩ :=
    hl.exists_smooth (r := max 0 w) fun x hx =>
      ⟨(disc_anti (le_max_left ..)).trans (inside hx),
       (hw x hx).mono (disc_anti (le_max_right ..))⟩
  refine result hm ht
    ⟨hn, .of_forall (hd.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
      fun _ hy => jet ht hy, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hr⟩ := read_point (hy.mono fun h => h.le)
    obtain ⟨i, hi⟩ := rim hy hr
    exact (hm hx hr).price_iff.mp (hb x hx i hi)
  · intro y hy
    obtain ⟨x, hx, hr⟩ := read_point hy
    exact (read_lap hm ht hx hr).price_iff.mp (hk x hx)

end Reg.KProof

open Reg.KProof

public theorem kEllTheory [RegTheory] [ArcTheory] [TransferTheory] [FilterTheory] :
    KEllTheory where
  jetPrice_gain := UnitBound.gain (UnitBound.of_scalar unit)
  jetPrice_compact := UnitBound.compact (UnitBound.of_scalar unit)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.kEllTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
