module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cylindrical matrix algebra and frequency blocks

Absolute convergence, algebra of the reality involution, fiber decomposition.
Generic energy arguments: energy shifts via iterated commutators;
establishing exact energies from finite-block Laplacians.

No representation-theoretical inputs needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section

open Micro Filter Set
open scoped ComplexConjugate Topology

variable {I J K : Type}

/-! ## Absolute convergence -/

private theorem app_fits {T : MatOp I J} {u} {w}
    (hT : ∀ j, Fits w⁻¹ (T†.col j)) (hu : Fits w u) : T.AppOK u := fun j => by
  simpa only [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply]
    using ((hT j).hasSum_pair hu).summable

theorem absoluteApp : Base.AbsoluteApp where
  hasSum {I J T u} h j := by
    obtain ⟨z,hz⟩ := h j
    rw [T.produces j u z hz]
    exact hz
  of_finSupp hu _ := (hu.mul_left _).summable
  of_rowFin {I J T u} h j := by
    have hj : FinSupp (T.get j) := by
      rw [show T.get j = star (T†.col j) from funext fun i => by
        simp [MatOp.col_apply, MatOp.dag_get]]
      exact (h j).star
    exact (hj.mul_right u).summable
  of_fits := app_fits
  of_one h := app_fits (by simpa using h)
  of_mmaps h := app_fits h.dag.col

attribute [local instance] absoluteApp

theorem absoluteComp : Base.AbsoluteComp where
  hasSum h k i := by rw [MatOp.mul_get]; simpa only [MatOp.col_apply] using (h i).hasSum k
  dag h k i := ((h i k).star).congr fun j => by
    simp only [MatOp.col_apply, MatOp.dag_get, star_mul]; rfl
  of_colFin h i := .of_finSupp (h i)
  of_rowFin h _ := .of_rowFin h
  of_fits h g i := .of_fits h (g i)
  of_one h g i := .of_one h (g i)
  of_mmaps h g i := .of_mmaps h (g.col i)

attribute [local instance] absoluteComp

/-! ## Signed conjugation -/

section
open Signed
variable (s : Signed I) (t : Signed J)

private theorem colFin_signed : s.op.ColFin := by
  intro i
  rw [← MatOp.ap_unit, show s.op (unit i) = s.sign * reindexOp s.equiv (unit i) from
    funext fun _ => s.op_apply ..]
  exact ((FinSupp.unit i).reindex s.equiv.injective).mul_left _

private theorem signed_pair {u v} (h : Summable (fun i => conj (u i) * v i)) :
    pair (s.bar u) (s.bar v) = conj (pair u v) := by
  rw [pair_def, pair_def, hsum_eq h]
  have hg : HasSum (fun i => conj (s.bar u i) * s.bar v i)
      (conj (∑' i, conj (u i) * v i)) := by
    refine (s.equiv.hasSum_iff.mpr h.hasSum.star).congr_fun fun i => ?_
    simp only [bar_apply, map_mul]
    rw [mul_mul_mul_comm, conj_sign, sign_self, one_mul, ← map_mul]
    rfl
  exact (hsum_eq hg.summable).trans hg.tsum_eq

private theorem signed_pair_fits {w} {u v} (hu : Fits w u) (hv : Fits w⁻¹ v) :
    pair (s.bar u) (s.bar v) = conj (pair u v) :=
  signed_pair s ((show Fits w⁻¹⁻¹ u by rwa [inv_inv]).hasSum_pair hv).summable

private theorem colFin_bars {T : MatOp I J} (h : T.ColFin) : (s.bars t T).ColFin := by
  have hfin {v : Arr J} (hv : FinSupp v) : FinSupp (t.bar v) := by
    rw [show t.bar v = t.sign * reindexOp t.equiv (star v) from funext fun _ => t.bar_apply ..]
    exact (hv.star.reindex t.equiv.injective).mul_left _
  intro i
  rw [bars_col]
  exact (hfin (h _)).smul _

private theorem bars_sum {T : MatOp I J} {u} (h : T.AppOK u) (j) :
    HasSum (fun i => (s.bars t T).get j i * s.bar u i) (t.bar (T u) j) := by
  rw [bar_apply]
  refine (s.equiv.hasSum_iff.mpr
    ((h.hasSum (t.idx j)).star.mul_left (t.sign j))).congr_fun fun i => ?_
  rw [bars_get, bar_apply, mul_mul_mul_comm, mul_assoc (t.sign j), sign_self, mul_one,
    ← map_mul]
  rfl

private theorem bars_ap {T : MatOp I J} {u} (h : T.AppOK u) :
    s.bars t T (s.bar u) = t.bar (T u) :=
  funext fun j => (s.bars t T).produces _ _ _ (bars_sum s t h j)

private theorem bars_mbd {T : MatOp I J} {w z A} (h : MBd w z T A)
    (hs : ∀ i, w (s.idx i) = w i) (ht : ∀ j, z (t.idx j) = z j) :
    MBd w z (s.bars t T) A where
  nonneg := h.nonneg
  ap hu := by
    have hv := s.bar_ball hs hu
    have g := t.bar_ball ht (h.ap hv)
    rwa [← bars_ap s t (.of_mmaps h.maps hv.fits), bar_bar] at g

end

open Signed in
theorem signedTheory : Base.SignedTheory where
  colFin_op := colFin_signed
  rowFin_op s := by rw [MatOp.RowFin, dag_op]; exact colFin_signed s
  pair_bar := signed_pair
  pair_bar_of_fits := signed_pair_fits
  pair_bar_of_one s _ _ hu hv := signed_pair_fits s hu (by simpa using hv)
  bars_diag s d := by
    classical
    refine MatOp.ext fun j i => ?_
    rw [bars_get, MatOp.diag_get, MatOp.diag_get, unit_apply, unit_apply,
      show s.idx j = s.idx i ↔ j = i from s.equiv.injective.eq_iff]
    split
    · next h => subst i; simp
    · simp
  bars_ap_bar := bars_ap
  bar_appOK s t _ _ h j := (bars_sum s t h j).summable
  bars_colFin := colFin_bars
  bars_rowFin s t _ h := by
    rw [MatOp.RowFin, dag_bars]
    exact colFin_bars t s h
  mbd_bars := bars_mbd
  bars_mul s r t _ _ h := MatOp.ext_col fun i => by
    rw [bars_col, MatOp.mul_col, MatOp.mul_col, bars_col, map_smul, bars_ap r t (h _)]
  bars_compOK s r t _ _ h i := by
    rw [bars_col]
    intro k
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (s.sign i)]
    exact (bars_sum r t (h _) k).summable.mul_left _

attribute [local instance] signedTheory

theorem cBar : Base.CBar where
  barMat_ap_barOp h := by
    rw [bar_signed, bar_signed]
    exact Signed.bars_ap_bar _ _ h
  mbd_barMat h hw hz := Signed.mbd_bars _ _ h (barSigned_inv hw) (barSigned_inv hz)
  barMat_mul h := Signed.bars_mul _ barSigned _ h

theorem sBar : Base.SBar where
  sbarMat_ap_sbarOp h := by
    rw [sbar_signed, sbar_signed]
    exact Signed.bars_ap_bar _ _ h
  mbd_sbarMat h hw hz := Signed.mbd_bars _ _ h (sbarSigned_inv hw) (sbarSigned_inv hz)
  sbarMat_mul h := Signed.bars_mul _ sbarSigned _ h

/-! ## Weight geometry of fibers -/

private theorem emb_inj (k : ℤ) :
    Function.Injective (fun p : S3.Freq × I => ((k,p.1),p.2)) :=
  fun _ _ h => congrArg (fun q => (q.1.2, q.2)) h

private theorem sum_transfer {k : ℤ} {f : CIdx × I → ℂ}
    (hf : ∀ p, p.1.1 ≠ k → f p = 0) {g}
    (hg : ∀ p : S3.Freq × I, f ((k,p.1),p.2) = g p) {z} :
    HasSum f z ↔ HasSum g z := by
  rw [← (emb_inj k).hasSum_iff (fun p h => hf p (fun e => h ⟨(p.1.2,p.2), by rw [← e]⟩))]
  rw [← funext hg]
  rfl

theorem finite_fiber {u : CField I} (hu : FinSupp u) (k) : FinSupp (fiber k u) :=
  hu.reindex (emb_inj k)

theorem finite_inject {k} {v : SField I} : FinSupp (inject k v) ↔ FinSupp v := by
  refine ⟨fun h => by simpa using finite_fiber h k, fun h => ?_⟩
  refine (Finite.image (fun p => ((k,p.1),p.2)) h).subset ?_
  rintro ⟨⟨l,m⟩,i⟩ hy
  rw [Function.mem_support, inject_apply] at hy
  by_cases hl : l = k
  · subst l
    exact ⟨(m,i), by simpa using hy, rfl⟩
  · simp [hl] at hy

section
variable {w : Wt (CIdx × I)} {u : CField I} {v : SField I} {A : ℝ} {k : ℤ}

private theorem ball_fib (hu : Ball w u A) (k) : Ball (wfiber k w) (fiber k u) A :=
  hu.reindex (emb_inj k)

private theorem ball_inj : Ball w (inject k v) A ↔ Ball (wfiber k w) v A := by
  refine ⟨fun h => by simpa using ball_fib h k, fun h => ?_⟩
  apply Ball.of_reindex (emb_inj k)
  · change Ball (wfiber k w) (fiber k (inject k v)) _
    rwa [fiber_inject]
  · exact fun p hp => by
      rw [inject_apply, ite_eq_right (fun e => hp ⟨(p.1.2,p.2), by rw [← e]⟩)]

private theorem fits_inj : Fits w (inject k v) ↔ Fits (wfiber k w) v :=
  exists_congr fun _ => ball_inj

theorem wnorm_inject : wnorm w (inject k v) = wnorm (wfiber k w) v :=
  wnorm_eq fun _ => ball_inj

private theorem part_inject (k) (u : CField I) :
    partOp (fun p => p.1.1) k u = inject k (fiber k u) := by
  funext p
  simp only [partOp, projOp_apply, mem_ofPred_eq, inject_apply, fiber_apply]
  split
  · next h => rw [← h]
  · rfl

private theorem pair_inj (hu : Fits w u) (hv : Fits (wfiber k w)⁻¹ v) :
    pair (inject k v) u = pair v (fiber k u) := by
  have hi : Fits w⁻¹ (inject k v) := fits_inj.mpr hv
  refine (hi.hasSum_pair hu).unique ((sum_transfer (k := k) ?_ ?_).mpr
    (hv.hasSum_pair (hu.reindex (emb_inj k))))
  · intro p hp
    simp [inject_apply, hp]
  · intro p
    rw [inject_apply, ite_eq_left rfl]
    rfl

end

theorem fiberSpace : Base.FiberSpace where
  ball_fiber := ball_fib
  fits_fiber hu k := hu.reindex (emb_inj k)
  ball_inject := ball_inj
  fits_inject := fits_inj
  ball_of_fiber a h _ hA ha := by
    refine Ball.of_parts (p := fun p => p.1.1) (a := a) (fun k => ?_)
      ⟨hA,fun S => by simpa using ha S⟩
    rw [part_inject, ball_inj]
    exact h k
  hasSum_wnorm_fiber hu := by
    simpa only [part_inject, wnorm_inject] using hu.energy_parts (fun p => p.1.1)
  pair_inject hu _ _ hv := pair_inj hu hv
  hasSum_pair_fiber {I w u v} hu hv := by
    rw [← inv_inv w] at hu
    refine (hu.hasSum_pair_parts hv (fun p => p.1.1)).congr_fun fun k => ?_
    have h := pair_inj (hv.part (fun p => p.1.1) k)
      (k := k) (v := fiber k u) (hu.reindex (emb_inj k))
    rw [part_inject, fiber_inject] at h
    rw [part_inject, part_inject, h]

attribute [local instance] fiberSpace

/-! ## Fibered operators -/

section
variable {T : ℤ → SOp I J} {k : ℤ} {u : CField I}

private theorem sum_fib {q : S3.Freq × J} {z} :
    HasSum (fun p => (fiberOp T).get ((k,q.1),q.2) p * u p) z ↔
      HasSum (fun p => (T k).get q p * fiber k u p) z := by
  apply sum_transfer (k := k)
  · intro p hp
    simp [fiberOp_get, Ne.symm hp]
  · intro p
    rw [fiberOp_get, ite_eq_left rfl]
    rfl

private theorem fiber_ap (h : (T k).AppOK (fiber k u)) :
    fiber k (fiberOp T u) = T k (fiber k u) :=
  funext fun q => (fiberOp T).produces _ _ _ (sum_fib.mpr (h.hasSum q))

private theorem app_fib : (fiberOp T).AppOK u ↔ ∀ k, (T k).AppOK (fiber k u) := by
  constructor
  · exact fun h k q => ⟨_, sum_fib.mp (h.hasSum _)⟩
  · rintro h ⟨⟨k,l⟩,j⟩
    exact ⟨_, (sum_fib (q := (l,j))).mpr ((h k).hasSum _)⟩

private theorem app_inj {v : SField I} :
    (fiberOp T).AppOK (inject k v) ↔ (T k).AppOK v := by
  rw [app_fib]
  refine ⟨fun h => by simpa using h k, fun h l => ?_⟩
  by_cases he : l = k
  · rw [he, fiber_inject]
    exact h
  · rw [fiber_inject_ne he]
    exact .of_finSupp .zero

private theorem ap_inj {v : SField I} (h : (T k).AppOK v) :
    fiberOp T (inject k v) = inject k (T k v) := by
  refine fiber_ext fun l => ?_
  rw [fiber_ap (app_fib.mp (app_inj.mpr h) l)]
  by_cases he : l = k
  · rw [he, fiber_inject, fiber_inject]
  · rw [fiber_inject_ne he, fiber_inject_ne he, map_zero]

private theorem col_fib : (fiberOp T).ColFin ↔ ∀ k, (T k).ColFin := by
  simp only [MatOp.ColFin, fiberOp_col, finite_inject]
  exact ⟨fun h k p => h ((k,p.1),p.2), fun h p => h _ _⟩

end

private theorem ap_block {T : COp I J} {k l v} (h : (fiberBlock k l T).AppOK v) :
    fiber k (T (inject l v)) = fiberBlock k l T v := by
  funext q
  refine T.produces ((k,q.1),q.2) _ _ ((sum_transfer (k := l) ?_ ?_).mpr (h.hasSum q))
  · intro p hp
    simp [inject_apply, hp]
  · intro p
    rw [inject_apply, ite_eq_left rfl, fiberBlock_get]

private theorem mbd_block (k l) {T : COp I J} {w z A} (h : MBd w z T A) :
    MBd (wfiber l w) (wfiber k z) (fiberBlock k l T) A := by
  refine MBd.of_test (fun v hv hb => ?_)
  rw [← ap_block (.of_finSupp hv)]
  simpa only [mul_one] using ball_fiber (h.ap (ball_inject.mpr hb)) k

private theorem mbd_fib {T : ℤ → SOp I J} {w z A} :
    MBd w z (fiberOp T) A ↔ ∀ k, MBd (wfiber k w) (wfiber k z) (T k) A := by
  constructor
  · intro h k
    simpa only [fiberBlock_fiberOp, ↓reduceIte] using mbd_block k k h
  · intro h
    refine MBd.of_test (fun u hu hb => ?_)
    let a k := wnorm (wfiber k w) (fiber k u)
    apply ball_of_fiber (fun k => A * a k) _ (h 0).nonneg
    · intro S
      have he := hasSum_wnorm_fiber hb.fits
      have h₀ : ∑ k ∈ S, a k ^ 2 ≤ wnorm w u ^ 2 :=
        he.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq he.tsum_eq
      simp only [mul_pow, ← Finset.mul_sum]
      apply mul_le_of_le_one_right (sq_nonneg _)
      exact h₀.trans (pow_le_one₀ (wnorm_nonneg ..) hb.wnorm_le)
    · intro k
      rw [fiber_ap (.of_finSupp (finite_fiber hu _))]
      exact (h k).ap (fits_fiber hb.fits k).self

private theorem mbd_fib_temp [Period] (k : ℤ) {s t A} {T : SOp I J} :
    MBd (wfiber k (temp s)) (wfiber k (temp t)) T A ↔ MBd 1 1 T (A * tlam k ^ (s-t)) := by
  have hs := Real.rpow_pos_of_pos (tlam_pos k) s
  have ht := Real.rpow_pos_of_pos (tlam_pos k) t
  rw [Real.rpow_sub (tlam_pos k)]
  constructor
  · intro h
    apply h.change (by positivity)
    intro j i _
    change 1 / tlam k ^ t ≤ _ * (1 / tlam k ^ s)
    exact le_of_eq (by field_simp)
  · intro h
    rw [← mul_inv_cancel_right₀ (div_pos hs ht).ne' A]
    apply h.change (by positivity)
    intro j i _
    change tlam k ^ t / 1 ≤ _ * (tlam k ^ s / 1)
    exact le_of_eq (by field_simp)

theorem block_col (k l) (T : COp I J) (p) :
    (fiberBlock k l T).col p = fiber k (T.col ((l,p.1),p.2)) :=
  funext fun q => by rw [MatOp.col_apply, fiberBlock_get, fiber_apply, MatOp.col_apply]

theorem fiberAlgebra : Base.FiberAlgebra where
  fiber_fiberOp := fiber_ap
  fiberOp_inject := ap_inj
  appOK_fiberOp := app_fib
  colFin_fiberOp := col_fib
  rowFin_fiberOp := by
    intros
    simp only [MatOp.RowFin, dag_fiberOp, col_fib]
  mbd_fiberOp_iff := mbd_fib
  mbd_full_fiberOp_iff := mbd_fib
  mbd_temp_fiberOp_iff := mbd_fib.trans (forall_congr' fun k => mbd_fib_temp k)
  fiberOp_mul_fiberOp h := MatOp.ext_col fun p => by
    rw [MatOp.mul_col, fiberOp_col, fiberOp_col, MatOp.mul_col]
    exact ap_inj (h _ _)
  compOK_fiberOp_iff := by
    intros
    simp only [MatOp.CompOK, fiberOp_col, app_inj]
    exact ⟨fun h k p => h ((k,p.1),p.2), fun h p => h _ _⟩
  barMat_fiberOp T := MatOp.ext fun q p => by
    simp only [barMat, Signed.bars_get, fiberOp_get, barSigned, neg_inj]
    split
    · rw [sbarMat, Signed.bars_get]
      rfl
    · rw [map_zero, mul_zero]
  sbarMat_fiberBlock k l T := MatOp.ext fun q p => by
    simp only [sbarMat, Signed.bars_get, fiberBlock_get, barMat, barSigned, sbarSigned, neg_neg]
  mbd_fiberBlock := mbd_block
  fiber_ap_inject := ap_block
  fiberBlock_fiberOp_mul h := MatOp.ext_col fun p => by
    rw [block_col, MatOp.mul_col, MatOp.mul_col, block_col]
    apply fiber_ap
    rw [← block_col]
    exact h p
  fiberBlock_mul_fiberOp h := MatOp.ext_col fun p => by
    rw [block_col, MatOp.mul_col, MatOp.mul_col, fiberOp_col]
    exact ap_block (h p)

/-! ## Fibered iff stationary -/

private theorem comm_diag (d : Arr ℤ) (T : ℤ → SOp I J) :
    MatOp.diag (fun q => d q.1.1) ⊚ fiberOp T =
      fiberOp T ⊚ MatOp.diag (fun p => d p.1.1) := by
  refine MatOp.ext fun q p => ?_
  rw [MatOp.diag_mul_get, MatOp.mul_diag_get, fiberOp_get]
  split
  · next h => rw [h, mul_comm]
  · simp

private theorem of_comm_diag {T : COp I J}
    (h : ∀ k l, k ≠ l → ∃ d : Arr ℤ, d k ≠ d l ∧
      MatOp.diag (fun q => d q.1.1) ⊚ T = T ⊚ MatOp.diag (fun p => d p.1.1)) :
    fiberOp (fun k => fiberBlock k k T) = T := by
  apply fiberOp_fiberBlock
  intro k l hkl
  obtain ⟨d,hd,hc⟩ := h k l hkl
  refine MatOp.ext fun q p => ?_
  rw [fiberBlock_get, MatOp.zero_get]
  by_contra hn
  have hh := congrArg (fun S => S.get ((k,q.1),q.2) ((l,p.1),p.2)) hc
  simp only [MatOp.diag_mul_get, MatOp.mul_diag_get] at hh
  exact hd (mul_right_cancel₀ hn (hh.trans (mul_comm ..)))

theorem char_deriv [Period] (k t) :
    HasDerivAt (tchar k) (-Complex.I * tau k * tchar k t) t := by
  have h := (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul
    (-Complex.I * (tau k : ℂ))).cexp
  rw [mul_comm _ (tchar k t)]
  unfold tchar
  simpa using h

private theorem tau_inj [Period] : Function.Injective tau :=
  fun _ _ h => Int.cast_injective
    (neg_inj.mp ((div_left_inj' Period.rad_pos.ne').mp h))

private theorem d_inj [Period] :
    Function.Injective (fun k => -Complex.I * (tau k : ℂ)) :=
  fun _ _ h => tau_inj (Complex.ofReal_injective
    (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h))

theorem fiberStationary : Base.FiberStationary where
  frameOp_zero_fiberOp T := by
    rw [frameOp_zero, frameOp_zero]
    exact comm_diag (fun k => -Complex.I * tau k) T
  shiftOp_fiberOp T s := comm_diag (fun k => tchar k s) T
  fiberOp_of_comm_zero h := by
    rw [frameOp_zero, frameOp_zero] at h
    exact of_comm_diag fun _ _ hn => ⟨fun k => -Complex.I * tau k, d_inj.ne hn, h⟩
  fiberOp_of_comm_shift h := by
    refine of_comm_diag fun k l hn => ?_
    have hex : ∃ s, tchar k s ≠ tchar l s := by
      by_contra! hh
      have h₁ := char_deriv k 0
      rw [funext hh] at h₁
      exact d_inj.ne hn (by simpa using h₁.unique (char_deriv l 0))
    obtain ⟨s,hs⟩ := hex
    exact ⟨fun m => tchar m s, hs, h s⟩

/-! ## Finiteness of blocks -/

open S3 (deg)

private theorem fin_deg (n : ℕ) : {l | deg l ≤ n}.Finite :=
  ((finite_Iic n).biUnion fun m _ => finite_range (Sigma.mk m : _ → S3.Freq)).subset
    fun l h => mem_iUnion₂.mpr ⟨deg l, h, l.2, rfl⟩

private theorem fin_s (R : ℝ) : {l | slam l ≤ R}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine (fin_deg n).subset fun l (hl : slam l ≤ R) => ?_
  have h : (deg l : ℝ) ≤ n := by unfold slam at hl; linarith
  exact Nat.cast_le.mp h

private theorem tau_exists_pos (t : ℝ) (ht : 0 < t) :
    ∃ r : Period, ∃ k, @tau r k = t := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨⟨(n:ℝ)/t, (one_le_div ht).mpr hn.le⟩, -(n:ℤ), ?_⟩
  change -(↑(-(n:ℤ)):ℝ) / (n/t) = t
  push_cast
  have hp := ht.trans hn
  field_simp

section
variable [Period]

private theorem fin_tau (R : ℝ) : {k | |tau k| ≤ R}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R * Period.rad)
  refine (finite_Icc (-(n:ℤ)) n).subset fun k (h : |tau k| ≤ R) => ?_
  rw [tau, abs_div, abs_neg, abs_of_pos Period.rad_pos, div_le_iff₀ Period.rad_pos] at h
  rw [mem_Icc, ← abs_le]
  exact_mod_cast h.trans hn.le

private theorem fin_t (R : ℝ) : {k | tlam k ≤ R}.Finite :=
  (fin_tau R).subset fun k h => (abs_tau_le k).trans h

private theorem fin_l (R : ℝ) : {l | lam l ≤ R}.Finite :=
  ((fin_t R).prod (fin_s R)).subset fun l h =>
    ⟨(tlam_le_lam l).trans h, (slam_le_lam l).trans h⟩

end

theorem compact (w : SobWt I) (h : ∀ R, {i | w.freq i ≤ R}.Finite)
    {s t} (ht : t < s) : CompactWt (w s) (w t) := by
  have h₀ : Tendsto w.freq cofinite atTop :=
    tendsto_atTop.2 fun R => (h R).subset fun i (hi : ¬ R ≤ w.freq i) => (not_le.mp hi).le
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp h₀).congr fun i => ?_
  change w.freq i ^ (-(s-t)) = w.freq i ^ t / w.freq i ^ s
  rw [neg_sub, Real.rpow_sub (w.freq_pos _)]

private theorem fin_shell (w) : {p : CIdx × I | cShell p = w}.Finite := by
  refine (((finite_Icc (-w.1) w.1).prod (fin_deg w.2.1)).prod
    (finite_singleton w.2.2)).subset fun p h => ?_
  rw [← (h : cShell p = w)]
  exact ⟨⟨abs_le.mp le_rfl, le_refl (deg p.1.2)⟩, rfl⟩

theorem finiteness : Base.Finiteness where
  finite_deg_le := fin_deg
  finite_slam_le := fin_s
  finite_sShell w := ((fin_deg w.1).prod (finite_singleton w.2)).subset fun p h => by
    rw [← (h : sShell p = w)]
    exact ⟨le_refl (deg p.1), rfl⟩
  finite_cShell := fin_shell
  finite_cBlock w := (fin_shell (|w.1|,w.2)).subset fun p h => by
    rw [← (h : cBlock p = w)]
    rfl
  exists_tau t := by
    rcases lt_trichotomy 0 t with ht | ht | ht
    · exact tau_exists_pos _ ht
    · exact ⟨⟨1,le_rfl⟩,0, (@tau_zero ⟨1,le_rfl⟩).trans ht⟩
    · obtain ⟨r,k,h⟩ := tau_exists_pos (-t) (neg_pos.mpr ht)
      exact ⟨r,-k, by rw [tau_neg, h, neg_neg]⟩
  tau_injective := @tau_inj
  finite_tau := fin_tau
  finite_tlam_le := fin_t
  finite_lam_le := fin_l
  compactWt_tFreq := compact tFreq fin_t
  finite_spat_le R := ((fin_s R).prod finite_univ).subset fun _ h => ⟨h, trivial⟩
  finite_full_le R := ((fin_l R).prod finite_univ).subset fun _ h => ⟨h, trivial⟩
  compactWt_spat ht := (compact sFreq fin_s ht).fiber
  compactWt_slice r _ _ ht := (compact (sliceFreq r)
    (fun R => (fin_s R).subset fun l h => (slam_le_lamAt r l).trans h) ht).fiber
  compactWt_full ht := (compact fullFreq fin_l ht).fiber

/-! ## Block operators -/

@[expose] def Block (b : I → K) (T : MatOp I I) : Prop :=
  ∀ ⦃i j⦄, T.get i j ≠ 0 → b i = b j

namespace Block

variable {b : I → K} {T S : MatOp I I}

theorem diagonal (d : Arr I) : Block b (MatOp.diag d) := by
  intro i j h
  by_contra hn
  exact h (by simp [MatOp.diag_get, show i ≠ j from ne_of_apply_ne _ hn])

theorem one : Block b 1 := by
  intro i j h
  by_contra hn
  exact h (by simp [MatOp.one_get, show i ≠ j from ne_of_apply_ne _ hn])

theorem dag (h : Block b T) : Block b T† := by
  intro i j hn
  exact (h (fun e => hn (by rw [MatOp.dag_get, e, map_zero]))).symm

theorem mul (h : Block b T) (g : Block b S) : Block b (T ⊚ S) := by
  intro i j hn
  by_contra ne
  apply hn
  rw [MatOp.mul_get]
  refine T.produces _ _ _ ((hasSum_zero (α := ℂ)).congr_fun fun k => ?_)
  rw [MatOp.col_apply]
  by_contra hp
  exact ne ((h (left_ne_zero_of_mul hp)).trans (g (right_ne_zero_of_mul hp)))

theorem colFin (h : Block b T) (hb : ∀ k, {i | b i = k}.Finite) : T.ColFin :=
  fun j => (hb (b j)).subset fun i hi => h (show T.get i j ≠ 0 by
    rw [← MatOp.col_apply]
    exact hi)

theorem rowFin (h : Block b T) (hb : ∀ k, {i | b i = k}.Finite) : T.RowFin :=
  h.dag.colFin hb

theorem commute_diag (h : Block b T) (d : Arr I) (hd : ∀ i j, b i = b j → d i = d j) :
    T ⊚ MatOp.diag d = MatOp.diag d ⊚ T :=
  MatOp.ext fun i j => by
    rw [MatOp.mul_diag_get, MatOp.diag_mul_get]
    by_cases he : T.get i j = 0
    · simp [he]
    · rw [hd i j (h he), mul_comm]

theorem commute_diag_ap (h : Block b T) (d : Arr I) (hd : ∀ i j, b i = b j → d i = d j)
    (u : Arr I) : T (diagOp d u) = diagOp d (T u) := by
  have hh := congrArg (fun S => S.run u) (h.commute_diag d hd)
  simpa only [MatOp.mul_diag_ap, MatOp.diag_mul_ap, MatOp.run_diag] using hh

theorem commute_weight (h : Block b T) {w} (hw : ShellWt b w) (u) :
    T (weightOp w u) = weightOp w (T u) :=
  h.commute_diag_ap _ (fun _ _ e => congrArg _ (hw e)) _

theorem commute_part (h : Block b T) (k u) : T (partOp b k u) = partOp b k (T u) :=
  h.commute_diag_ap ({i | b i = k}.indicator 1)
    (by
      intro i j he
      by_cases hi : b i = k
      · simp [hi, he.symm.trans hi]
      · simp [hi, show b j ≠ k from fun e => hi (he.trans e)]) _

end Block

/-! ## Frame energies from a block Laplacian

If a block diagonal skew-adjoint frame has a diagonal Laplacian, the
`Energy` identity holds. All entries may be unbounded globally; we only
use finiteness on blocks.
-/

private theorem part_finite {b : I → K} (hb : ∀ k, {i | b i = k}.Finite)
    (u : Arr I) (k) : FinSupp (partOp b k u) :=
  (hb k).subset fun i hi => by
    by_contra hn
    classical
    exact hi (by simp [partOp, projOp_apply, show b i ≠ k from hn])

private theorem fits_parts {b : I → K} (hb : ∀ k, {i | b i = k}.Finite)
    {u : Arr I} {w} (h : Summable (fun k => wnorm w (partOp b k u) ^ 2)) :
    Fits w u :=
  fits_iff.mpr ((energy_parts_iff (fun k => (part_finite hb u k).fits w)).mpr h.hasSum).summable

section
variable [Fintype J] {b : I → K} {D : J → MatOp I I}
  (hb : ∀ k, {i | b i = k}.Finite)
  (hd : ∀ j, Block b (D j))
  (hs : ∀ j, (D j)† = -D j)
  {v : Wt I}
  (hl : 1 - (∑ j, D j ⊚ D j) = MatOp.weight (v * v))
  {w} (hw : ShellWt b w)

include hb hd hs hl hw

private theorem energy_fin {x : Arr I} (hx : FinSupp x) :
    wnorm (w*v) x ^ 2 = wnorm w x ^ 2 + ∑ j, wnorm w (D j x) ^ 2 := by
  let y := weightOp (w*w) x
  have hj (j) :
      (↑(wnorm w (D j x) ^ 2) : ℂ) = -pair y ((D j ⊚ D j) x) := by
    rw [← ((((hd j).colFin hb).ap hx).fits w).wpair_self, wpair_eq,
      ← (hd j).commute_weight (hw.mul hw), MatOp.pair_finSupp (hx.weight _),
      hs, MatOp.neg_ap, pair_neg_right, MatOp.mul_ap_finSupp hx]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  simp only [hj]
  rw [← (hx.fits _).wpair_self, ← (hx.fits w).wpair_self, wpair_eq, wpair_eq,
    show w*v*(w*v) = v*v*(w*w) from by ac_rfl, weightOp_mul, LinearMap.comp_apply,
    ← pair_weightOp, ← MatOp.run_weight (v*v), ← hl,
    MatOp.sub_ap, MatOp.one_ap, MatOp.sum_ap, pair_sub_right, pair_sum_right,
    sub_eq_add_neg, Finset.sum_neg_distrib]

theorem energy_of_block : Energy (w*v) w D := by
  have e (x : Arr I) (k) :
      wnorm (w*v) (partOp b k x) ^ 2 =
        wnorm w (partOp b k x) ^ 2 + ∑ j, wnorm w (partOp b k (D j x)) ^ 2 := by
    rw [energy_fin hb hd hs hl hw (part_finite hb x k)]
    simp only [(hd _).commute_part]
  have fwd {x} (hx : Fits (w*v) x) : Fits w x ∧ ∀ j, Fits w (D j x) := by
    have h := (hx.energy_parts b).summable
    constructor
    · refine fits_parts hb (h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_))
      rw [e]
      exact le_add_of_nonneg_right (by positivity)
    · intro j
      refine fits_parts hb (h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_))
      rw [e]
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (Finset.single_le_sum (f := fun j => wnorm w (partOp b k (D j x)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have rev {x} (hx : Fits w x ∧ ∀ j, Fits w (D j x)) :
      HasSum (fun k => wnorm (w*v) (partOp b k x) ^ 2)
        (wnorm w x ^ 2 + ∑ j, wnorm w (D j x) ^ 2) :=
    ((hx.1.energy_parts b).add (hasSum_sum (fun j _ => (hx.2 j).energy_parts b))).congr_fun (e x)
  exact {
    fits := fun _ => ⟨fwd, fun h => fits_parts hb (rev h).summable⟩
    wnorm_sq := fun hx => (hx.energy_parts b).unique (rev (fwd hx))
  }

end

/-! ## From energy to operator estimates -/

section
variable [Fintype K]

section
variable {z w : Wt I} {D : K → MatOp I I} (h : Energy z w D)
include h

private theorem e_ball {u a} {b : K → ℝ} (hu : Ball w u a)
    (hd : ∀ i, Ball w (D i u) (b i)) :
    Ball z u (√(a ^ 2 + ∑ i, b i ^ 2)) := by
  have hf := (h.fits u).mpr ⟨hu.fits, fun i => (hd i).fits⟩
  refine hf.ball_iff.mpr (Real.le_sqrt_of_sq_le ?_)
  rw [h.wnorm_sq hf]
  exact add_le_add (pow_le_pow_left₀ (wnorm_nonneg ..) hu.wnorm_le _)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (wnorm_nonneg ..) (hd i).wnorm_le _)

private theorem e_weaken {u a} (hu : Ball z u a) : Ball w u a := by
  refine ((h.fits u).mp hu.fits).1.ball_iff.mpr (le_trans ?_ hu.wnorm_le)
  rw [← sq_le_sq₀ (wnorm_nonneg ..) (wnorm_nonneg ..), h.wnorm_sq hu.fits]
  exact le_add_of_nonneg_right (by positivity)

private theorem e_ap (i) {u a} (hu : Ball z u a) : Ball w (D i u) a := by
  refine (((h.fits u).mp hu.fits).2 i).ball_iff.mpr (le_trans ?_ hu.wnorm_le)
  rw [← sq_le_sq₀ (wnorm_nonneg ..) (wnorm_nonneg ..), h.wnorm_sq hu.fits]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  exact Finset.single_le_sum (f := fun i => wnorm w (D i u) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

end

private theorem step {D : K → MatOp I I} {E : K → MatOp J J}
    {z w z' w'} (hd : Energy z w D) (he : Energy z' w' E)
    {T : MatOp I J} {A} (h : MBd w w' T A)
    (hc : ∀ i, MBd z w' (E i ⊚ T - T ⊚ D i) A) :
    MBd z z' T ((1 + 2 * √(Fintype.card K)) * A) := by
  refine MBd.of_test fun u hu hb => ?_
  have ha : Ball w' (T u) A := by simpa using h.ap (e_weaken hd hb)
  have hd' (i) : Ball w' (E i (T u)) (2 * A) := by
    have g := ((hc i).ap hb).add (h.ap (e_ap hd i hb))
    rwa [MatOp.sub_ap, MatOp.mul_ap_finSupp hu, MatOp.mul_ap_finSupp hu,
      sub_add_cancel, mul_one, ← two_mul] at g
  refine (e_ball he ha hd').mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, one_mul]
  apply Real.sqrt_le_iff.mpr
  have := h.nonneg
  refine ⟨by positivity, ?_⟩
  rw [add_sq, mul_pow (2 * √(Fintype.card K)), mul_pow 2, mul_pow 2,
    Real.sq_sqrt (by positivity)]
  linarith only [show 0 ≤ 2 * A * (2 * √(Fintype.card K) * A) from by positivity]

private theorem stepN {D : K → MatOp I I} {E : K → MatOp J J}
    {w : SobWt I} {z : SobWt J}
    (hd : ∀ s, Energy (w (s+1)) (w s) D) (he : ∀ s, Energy (z (s+1)) (z s) E)
    {n : ℕ} (T : List K → MatOp I J)
    (hc : ∀ i l, l.length < n → E i ⊚ T l - T l ⊚ D i = T (i :: l))
    {A} (h : ∀ l : List K, l.length ≤ n → MBd 1 1 (T l) A) :
    MBd (w n) (z n) (T []) ((1 + 2 * √(Fintype.card K)) ^ n * A) := by
  suffices ∀ m : ℕ, ∀ l : List K, l.length + m ≤ n →
      MBd (w m) (z m) (T l) ((1 + 2 * √(Fintype.card K)) ^ m * A)
    from this n [] (by simp)
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro l hl
    rw [Nat.cast_succ, pow_succ', mul_assoc]
    apply step (hd _) (he _) (ih l (by omega))
    intro i
    rw [hc i l (by omega)]
    exact (ih _ (by simp; omega)).wmono (w.mono (le_add_of_nonneg_right zero_le_one)) le_rfl

end

theorem energyLemmas
    (interp : ∀ {I J : Type} {w : SobWt I} {z : SobWt J} {T : MatOp I J} {A : ℝ}
      {r s : ℝ}, |s| ≤ r → MBd (w r) (z r) T A → MBd (w (-r)) (z (-r)) T A →
      MBd (w s) (z s) T A) : Base.EnergyLemmas where
  ball := e_ball
  weaken := e_weaken
  ap := e_ap
  mbd h i := ⟨zero_le_one, fun hu => by rw [one_mul]; exact e_ap h i hu⟩
  mbd_energy_step := step
  mbd_energy_iter hd he hdd hee n s hs T hc A h := by
    apply interp hs (stepN hd he T hc h)
    have h' := stepN he hd (n := n) (fun l => (T l)†)
      (fun i l hl => by
        rw [← hc i l hl, MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, hee, hdd,
          MatOp.mul_neg, MatOp.neg_mul, neg_sub_neg])
      (A := A) (fun l hl => by simpa using (h l hl).dag)
    simpa using h'.dag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
