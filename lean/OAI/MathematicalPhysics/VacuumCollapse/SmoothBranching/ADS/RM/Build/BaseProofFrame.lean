module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build.BaseProofTimeNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Algebra and energies of frame matrices

In the spherical case we work from physical space through integration
by parts. Then lift fiberwise. The weighted energy arguments rely on
block finiteness; see Algebra.

Finally we return to physical space to prove the basic one-way Sobolev
criteria via frame derivatives, as well as a weak formulation via
pairing with test fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section

open Micro MeasureTheory Set Filter
open S3 (psi deg)
open scoped ContDiff ComplexConjugate

variable {I J K : Type}

/-! ## Finish energy-interpolation lemma -/

theorem mix (w : SobWt I) (s t a b : ℝ) (h : a + b = 1) :
    (w s).mix (w t) b = w (a • s + b • t) := by
  rw [eq_sub_of_add_eq h, w.add, smul_eq_mul, smul_eq_mul,
    mul_comm _ s, mul_comm _ t, w.mul, w.mul]
  rfl

theorem energyLemmas' : Base.EnergyLemmas := by
  apply energyLemmas
  intro I J w z T A r s h h₁ h₀
  have he := Icc_subset_uIcc (abs_le.mp h)
  rw [← segment_eq_uIcc] at he
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := he
  obtain rfl := eq_sub_of_add_eq hab
  rw [← mix _ _ _ _ _ hab, ← mix _ _ _ _ _ hab]
  have hm := h₀.interp h₁ ⟨hb, sub_nonneg.mp ha⟩
  rwa [← Real.rpow_add_of_nonneg h₀.nonneg ha hb, hab, Real.rpow_one] at hm

attribute [local instance] energyLemmas' signedTheory absoluteApp absoluteComp finiteness

/-! ## General iterator -/

structure Pack [Fintype J] (b : I → K) (W : SobWt I) (D : J → MatOp I I) : Prop where
  fin : ∀ k, {i | b i = k}.Finite
  rad : ∀ s, ShellWt b (W s)
  block : ∀ i, Block b (D i)
  skew : ∀ i, (D i)† = -D i
  lap : 1 - ∑ i, D i ⊚ D i = MatOp.weight (W 2)

structure PackN [Fintype J] (b : I → K) (W : SobWt I) (D : J → MatOp I I)
    (s : Signed I) (P : List J → MatOp I I) : Prop extends Pack b W D where
  nil : P [] = 1
  cons : ∀ i l, P (i :: l) = D i ⊚ P l
  barM : ∀ i, s.bars s (D i) = D i

section
variable [Fintype J] {b : I → K} {W : SobWt I} {D : J → MatOp I I}

namespace Pack
variable (h : Pack b W D)
include h

theorem row (i) : (D i).RowFin := (h.block i).rowFin h.fin
theorem col (i) : (D i).ColFin := (h.block i).colFin h.fin

theorem energy {w} (hw : ShellWt b w) : Energy (w * W 1) w D :=
  energy_of_block h.fin h.block h.skew (by rw [h.lap, ← W.add, one_add_one_eq_two]) hw

theorem energy' (x) : Energy (W (x+1)) (W x) D :=
  (W.add x 1).symm ▸ h.energy (h.rad x)

theorem bd (i x) : MBd (W (x+1)) (W x) (D i) 1 := (h.energy' x).mbd i

end Pack

namespace PackN
variable {s : Signed I} {P : List J → MatOp I I} (h : PackN b W D s P)
include h

theorem blockN (l) : Block b (P l) := by
  induction l with
  | nil => rw [h.nil]; exact .one
  | cons i l ih => rw [h.cons]; exact (h.block i).mul ih

theorem rowN (l) : (P l).RowFin := (h.blockN l).rowFin h.fin
theorem colN (l) : (P l).ColFin := (h.blockN l).colFin h.fin

theorem cons_ap (i l u) : P (i::l) u = D i (P l u) := by rw [h.cons, (h.row i).mul_ap]

theorem append (l r) : P (l ++ r) = P l ⊚ P r := by
  induction l with
  | nil => rw [h.nil, MatOp.one_mul, List.nil_append]
  | cons i l ih => rw [List.cons_append, h.cons, h.cons, (h.row i).mul_assoc, ih]

theorem dag (l) : (P l)† = ((-1 : ℂ) ^ l.length) • P l.reverse := by
  induction l with
  | nil => simp [h.nil]
  | cons i l ih =>
    rw [List.reverse_cons, h.append, h.cons, h.cons, h.nil, MatOp.mul_one, MatOp.dag_mul,
      ih, h.skew, MatOp.mul_neg, MatOp.smul_mul, List.length_cons, pow_succ,
      mul_neg_one, neg_smul]

theorem bars (l) : s.bars s (P l) = P l := by
  induction l with
  | nil => rw [h.nil, s.bars_one]
  | cons i l ih => rw [h.cons, s.bars_mul s s (.of_rowFin (h.row i)), h.barM, ih]

theorem bar (i u) : s.bar (D i u) = D i (s.bar u) := by
  rw [← s.bars_ap_bar s (.of_rowFin (h.row i)), h.barM]

theorem barN (l u) : s.bar (P l u) = P l (s.bar u) := by
  rw [← s.bars_ap_bar s (.of_rowFin (h.rowN l)), h.bars]

theorem mbdN (l : List J) {w} (hw : ShellWt b w) : MBd (w * W l.length) w (P l) 1 := by
  induction l generalizing w with
  | nil => rw [h.nil]; simpa using (MBd.one (w := w))
  | cons i l ih =>
    rw [h.cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm, W.add, ← mul_assoc]
    simpa only [mul_one] using ((h.energy hw).mbd i).mul (ih (hw.mul (h.rad 1)))

theorem bdN (l : List J) (x) : MBd (W (x + l.length)) (W x) (P l) 1 := by
  rw [W.add]; exact h.mbdN l (h.rad x)

end PackN
end

/-! ## Componentwise scalar action -/

private theorem single {T : MatOp J K} {S : MatOp I J} (k i j)
    (h : ∀ j', j' ≠ j → T.get k j' * S.get j' i = 0) :
    (T ⊚ S).get k i = T.get k j * S.get j i := by
  rw [MatOp.mul_get]
  apply T.produces; exact hasSum_single j h

theorem tensor_mmul (d : K → K → ℂ)
    {T : MatOp (K × J) (K × J)} (hT : ∀ q p, T.get q p = d q.1 p.1 * unit p.2 q.2)
    {S : MatOp (K × I) (K × I)} (hS : ∀ q p, S.get q p = d q.1 p.1 * unit p.2 q.2)
    (F : K → Matrix J I ℂ) (hF : ∀ l m, d l m ≠ 0 → F l = F m) :
    T ⊚ MatOp.mmul F = MatOp.mmul F ⊚ S := by
  classical
  apply MatOp.ext
  rintro ⟨l,j⟩ ⟨m,i⟩
  rw [single _ _ (m,j), single _ _ (l,i)]
  · simp only [hT, hS, MatOp.mmul_get, unit_self, mul_one]
    by_cases h : d l m = 0
    · simp [h]
    · rw [hF _ _ h, mul_comm]
  · rintro ⟨n,i'⟩
    simp only [Ne, Prod.mk.injEq, not_and, MatOp.mmul_get, hS, unit_apply]
    intro h; split_ifs with hl hi
    · exact (h hl.symm hi).elim
    all_goals simp
  · rintro ⟨n,j'⟩
    simp only [Ne, Prod.mk.injEq, not_and, MatOp.mmul_get, hT, unit_apply]
    intro h; split_ifs with hj hm
    · exact (h hm hj.symm).elim
    all_goals simp

theorem tensor_parseval {X : Type} [MeasurableSpace X] (w : Modes X K) [w.Basis]
    (T : MatOp (K × I) (K × I)) (p) {g : X → ℂ} (hg : MemLp g 2 w.μ)
    (hT : ∀ q, T.get p q = -conj (w.cf₀ g q.1) * unit q.2 p.2)
    {f : X → ℂ} (hf : MemLp f 2 w.μ) (a : ℂ)
    {u} (hu : ∀ k, u (k,p.2) = w.cf₀ f k * a) :
    T u p = -(∫ x, conj (g x) * f x ∂w.μ) * a := by
  apply T.produces
  rw [← w.pair_cf₀ hg hf]
  have hi : Function.Injective (fun k : K => (k,p.2)) := fun _ _ h => congrArg Prod.fst h
  refine (hi.hasSum_iff ?_).mp (((Fits.hasSum_pair
    (by simpa using w.fits_cf₀ hg) (w.fits_cf₀ hf)).neg.mul_right a).congr_fun fun k => ?_)
  · intro q hq
    have hn : p.2 ≠ q.2 := fun e => hq ⟨q.1,Prod.ext rfl e⟩
    simp [hT, hn]
  · simp only [Function.comp_apply, hT, hu, unit_self, mul_one, ← mul_assoc, neg_mul]

/-! ## Integration by parts -/

section
variable {m n : ℕ} {M : Mfd m} {fr : M → Mat m n} {co : M → Mat n m}
variable {f g : M → ℂ}

theorem cont_der {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M → E}
    (H : IsDFrame M fr co) (hf : Cm M 1 f) (i) :
    Continuous (frD M fr i f) :=
  (hf.frD H i (r := 0) (by simp)).continuous

theorem cm_conj {r} (hf : Cm M r f) : Cm M r (fun x => conj (f x)) :=
  hf.postcomp Complex.conjCLE.contDiff

theorem ibp [MeasurableSpace M] (H : IsDFrame M fr co) (μ : Measure M)
    (hi : ∀ h : M → ℂ, Continuous h → Integrable h μ)
    (hf : Cm M 1 f) (hg : Cm M 1 g) (i)
    (hz : Cm M 1 (fun x => conj (f x) * g x) →
      ∫ x, frD M fr i (fun y => conj (f y) * g y) x ∂μ = 0) :
    (∫ x, conj (f x) * frD M fr i g x ∂μ) =
      -(∫ x, conj (frD M fr i f x) * g x ∂μ) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← integral_add, ← hz ((cm_conj hf).mul hg)]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    rw [frD_mul fr ((cm_conj hf) x) (hg x)]
    have he : frD M fr i (fun x => conj (f x)) x = conj (frD M fr i f x) :=
      frD_clm fr (hf x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) i
    rw [he]
  · exact hi _ ((cont_der H hf i).star.mul hg.continuous)
  · exact hi _ (hf.continuous.star.mul (cont_der H hg i))

end

/-! ## Spatial frames -/

open PeterAPI
section
variable [PeterAPI]

theorem psi_one (l) : Cm S3 1 (psi l) := (psi_cm l).of_le (by simp)

theorem psi_der_lp (i l) {p} : MemLp (Qderiv i (psi l)) p area3 :=
  space_lp (cont_der S3.isDFrame (psi_one l) i)

omit [PeterAPI] in
theorem space_int (f : S3 → ℂ) (hf : Continuous f) : Integrable f area3 :=
  memLp_one_iff_integrable.mp (space_lp hf)

theorem scf_int {f : S3 → ℂ} (hf : Continuous f) (l) :
    spaceWaves.cf₀ f l = ∫ x, conj (psi l x) * f x ∂area3 :=
  spaceWaves.cf₀_apply (space_int f hf) l

theorem s_ibp {f} (hf : Cm S3 1 f) (i l) :
    spaceWaves.cf₀ (Qderiv i f) l = -(∫ x, conj (Qderiv i (psi l) x) * f x ∂area3) :=
  (scf_int (cont_der S3.isDFrame hf i) l).trans
    (ibp S3.isDFrame _ space_int (psi_one l) hf i (integral_Qderiv_eq_zero · i))

theorem s_get_row (i) (p q : S3.Freq × I) :
    (sframeOp i).get p q =
      -conj (spaceWaves.cf₀ (Qderiv i (psi p.1)) q.1) * unit q.2 p.2 := by
  rw [sframeOp_get, s_ibp (psi_one _), scf_int (cont_der S3.isDFrame (psi_one _) _),
    ← integral_conj]
  simp only [map_mul, starRingEnd_self_apply, mul_comm (psi _ _)]

theorem s_support (i l m) (h : spaceWaves.cf₀ (Qderiv i (psi m)) l ≠ 0) :
    deg l = deg m := by
  rw [scf_int (cont_der S3.isDFrame (psi_one _) i)] at h
  by_contra he; exact h (psi_deriv_off i he)

private theorem s_get_mul (i j) (p q : S3.Freq × I) :
    (sframeOp i ⊚ sframeOp j).get p q =
      spaceWaves.cf₀ (Qderiv i (Qderiv j (psi q.1))) p.1 * unit q.2 p.2 := by
  rw [MatOp.mul_get, s_ibp (((psi_cm _).Qderiv _).of_le (by simp))]
  exact tensor_parseval spaceWaves _ _ (psi_der_lp _ _) (s_get_row i p)
    (psi_der_lp _ _) _ (fun _ => sframeOp_get ..)

theorem s_comm (i j) :
    sframeOp (I := I) i ⊚ sframeOp j - sframeOp j ⊚ sframeOp i =
      ∑ k, ((-2 * eps3 i j k : ℝ) : ℂ) • sframeOp k := by
  apply MatOp.ext; intro p q
  have e : Qderiv i (Qderiv j (psi q.1)) - Qderiv j (Qderiv i (psi q.1)) =
      ∑ k, ((-2 * eps3 i j k : ℝ) : ℂ) • Qderiv k (psi q.1) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.coe_smul]
    exact Qderiv_bracket ((psi_cm q.1).of_le (by exact_mod_cast @nat_le_infty 2) x) i j
  rw [MatOp.sub_get, s_get_mul, s_get_mul, ← sub_mul, ← Pi.sub_apply, ← map_sub, e]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, MatOp.sum_get, MatOp.smul_get, sframeOp_get, mul_assoc]

omit [PeterAPI] in
theorem wget (w : Wt I) (i j) : (MatOp.weight w).get i j = (w i : ℂ) * unit j i := rfl

private theorem s_lap :
    1 - ∑ i, sframeOp (I := I) i ⊚ sframeOp i = MatOp.weight (spat 2) := by
  classical
  apply MatOp.ext; intro p q
  have e : ∑ i, Qderiv i (Qderiv i (psi q.1)) =
      -((deg q.1 : ℂ) * (deg q.1 + 2 : ℂ)) • psi q.1 := by
    funext x; rw [Finset.sum_apply]; exact psi_lap ..
  have cf : spaceWaves.cf₀ (psi q.1) = unit q.1 := spaceWaves.cf₀_mode _
  have eu : unit q.1 p.1 * unit q.2 p.2 = unit q p := by
    simp [unit_apply, Prod.ext_iff, ← ite_and, and_comm]
  rw [wget, MatOp.sub_get, MatOp.one_get, MatOp.sum_get]
  simp only [s_get_mul, ← Finset.sum_mul]
  rw [← Finset.sum_apply, ← map_sum, e, map_smul, cf, Pi.smul_apply, smul_eq_mul, mul_assoc, eu]
  by_cases h : p = q
  · rw [h, unit_self, spat_apply, slam]
    norm_num; ring
  · simp [h]

private theorem s_bar_der (i l x) :
    conj (Qderiv i (psi (sbarIdx l)) x) = sbarSign l * Qderiv i (psi l) x := by
  have h : (fun x => conj (psi (sbarIdx l) x)) = fun x => sbarSign l * psi l x :=
    funext fun x => by rw [conj_psi]; simp
  calc
    _ = Qderiv i (fun x => conj (psi (sbarIdx l) x)) x :=
      (frD_clm _ (psi_one _ x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) i).symm
    _ = _ := by
      rw [h]
      exact frD_clm _ (psi_one _ x) (ContinuousLinearMap.mul ℝ ℂ _) i

theorem spatial :
    PackN (I := S3.Freq × I) sShell spat sframeOp sbarSigned sframesOp where
  fin := finite_sShell
  rad := radial_spat
  lap := s_lap
  nil := sframesOp_nil
  cons := sframesOp_cons
  block i p q h := by
    rw [sframeOp_get, mul_ne_zero_iff] at h
    exact Prod.ext (s_support _ _ _ h.1) (show p.2 = q.2 by by_contra hn; exact h.2 (by simp [hn]))
  skew i := by
    apply MatOp.ext; intro p q
    rw [MatOp.dag_get, MatOp.neg_get, s_get_row i q p, sframeOp_get]
    simp [unit_comm q.2 p.2]
  barM i := by
    apply MatOp.ext; intro p q
    have hi (l) : Continuous (Qderiv i (psi l)) := cont_der S3.isDFrame (psi_one l) i
    rw [Signed.bars_get, sframeOp_get, sframeOp_get]
    simp only [sbarSigned, map_mul, conj_unit]
    rw [← mul_assoc, scf_int (hi _), scf_int (hi _), ← integral_conj, ← integral_const_mul]
    congr 1
    apply integral_congr_ae; apply Eventually.of_forall; intro x
    dsimp only
    rw [map_mul, starRingEnd_self_apply, s_bar_der, conj_psi]
    linear_combination (sbarSign p.1 * psi (sbarIdx p.1) x * Qderiv i (psi q.1) x) *
      sbarSign_mul_self q.1

theorem sFrame : Base.SFrame where
  sframeOp_support i _ _ h := spatial.block i h
  colFin_sframeOp := spatial.col
  rowFin_sframeOp := spatial.row
  dag_sframeOp := spatial.skew
  sbarMat_sframeOp := spatial.barM
  sbarOp_sframeOp i u := by rw [sbar_signed, sbar_signed]; exact spatial.bar i u
  sframeOp_lap := spatial.lap
  comm_sframeOp := s_comm
  energy_sframeOp hw := spatial.energy hw
  energy_spat := spatial.energy'
  mbd_sframeOp := spatial.bd
  sframesOp_support l _ _ h := spatial.blockN l h
  colFin_sframesOp := spatial.colN
  rowFin_sframesOp := spatial.rowN
  dag_sframesOp := spatial.dag
  sbarMat_sframesOp := spatial.bars
  sbarOp_sframesOp l u := by rw [sbar_signed, sbar_signed]; exact spatial.barN l u
  sframesOp_append := spatial.append
  sframesOp_cons_ap := spatial.cons_ap
  mbd_sframesOp := spatial.bdN
  mbd_sframesOp_radial l _ hw := spatial.mbdN l hw
  sframeOp_diag i := (spatial.block i).commute_diag
  sframesOp_diag l := (spatial.blockN l).commute_diag
  sframeOp_mmul i F h := tensor_mmul _ (sframeOp_get i) (sframeOp_get i) F
    (fun l m he => h l m (s_support i l m he))

/-! ## Slice frames -/

section
variable (t : ℝ)

theorem sliced :
    Pack (I := S3.Freq × I) sShell (slice t) (sliceFrame t) where
  fin := finite_sShell
  rad := radial_slice t
  block i := by
    cases i using Fin.cases with
    | zero =>
      rw [sliceFrame_zero]
      intro p q h
      rw [MatOp.smul_get] at h
      exact Block.one (mul_ne_zero_iff.mp h).2
    | succ i =>
      rw [sliceFrame_succ]
      exact spatial.block i
  skew i := by
    cases i using Fin.cases with
    | zero => rw [sliceFrame_zero, MatOp.dag_smul]; simp
    | succ i => rw [sliceFrame_succ, spatial.skew]
  lap := by
    rw [Fin.sum_univ_succ, add_comm, ← sub_sub]
    simp only [sliceFrame_succ, sliceFrame_zero, spatial.lap]
    rw [MatOp.smul_mul, MatOp.one_mul, smul_smul]
    apply MatOp.ext; intro p q
    rw [MatOp.sub_get, MatOp.smul_get, MatOp.one_get, wget, wget,
      slice_apply, spat_apply, Real.rpow_two, Real.rpow_two, lamAt_sq]
    push_cast
    linear_combination -(↑t : ℂ)^2 * unit q p * Complex.I_sq

theorem slice_bar (i) : sbarMat (sliceFrame (I := I) t i) = sliceFrame (-t) i := by
  cases i using Fin.cases with
  | zero => simp [sliceFrame_zero, map_smulₛₗ]
  | succ i => rw [sliceFrame_succ, sliceFrame_succ]; exact spatial.barM i

theorem slice_comm (i j) :
    sliceFrame (I := I) t i ⊚ sliceFrame t j - sliceFrame t j ⊚ sliceFrame t i =
      ∑ k, (bracketE i j k : ℂ) • sliceFrame t k := by
  cases i using Fin.cases
  · rw [sliceFrame_zero, MatOp.smul_mul, MatOp.mul_smul]; simp [bracketE_zero_left]
  cases j using Fin.cases
  · rw [sliceFrame_zero, MatOp.mul_smul, MatOp.smul_mul]; simp [bracketE_zero_mid]
  rw [Fin.sum_univ_succ]
  simp [sliceFrame_succ, bracketE_zero_right, bracketE_succ, s_comm]

end

/-! ## Cylinder frames -/

attribute [local instance] fiberAlgebra

omit [PeterAPI] in
theorem weaken_rad {w : Wt (CIdx × I)} (h : CRadial w) : ShellWt cBlock w :=
  fun _ _ e => h (congrArg (fun b : ℤ × ℕ × I => (|b.1|, b.2)) e)

omit [PeterAPI] in
theorem lifted [Fintype J] (W : SobWt (CIdx × I)) (w : ℤ → SobWt (S3.Freq × I))
    (he : W 2 = fiberWt (fun k => (w k) 2)) (hr : ∀ s, CRadial (W s))
    {D : ℤ → J → SOp I I} (h : ∀ k, Pack sShell (w k) (D k)) :
    Pack cBlock W (fun i => fiberOp (fun k => D k i)) where
  fin := finite_cBlock
  rad s := weaken_rad (hr s)
  block i p q h' := by
    rw [fiberOp_get] at h'
    split at h'
    · next e => exact Prod.ext e ((h _).block i h')
    · exact (h' rfl).elim
  skew i := by
    rw [dag_fiberOp, ← map_neg]
    exact congrArg _ (funext fun k => (h k).skew i)
  lap := by
    have e (i) := fiberOp_mul_fiberOp (S := fun k => D k i)
      (fun k => .of_rowFin ((h k).row i))
    simp only [e]
    rw [← fiberOp_one, ← map_sum, ← map_sub, he, ← fiberOp_weight]
    refine congrArg _ (funext fun k => ?_)
    rw [Pi.sub_apply, Finset.sum_apply]
    exact (h k).lap

section
variable [Period]

theorem cyl :
    PackN (I := CIdx × I) cBlock full frameOp barSigned framesOp where
  toPack := lifted full (fun k => slice (tau k)) rfl radial_full (fun k => sliced (tau k))
  nil := framesOp_nil
  cons := framesOp_cons
  barM i := by
    change barMat _ = _
    rw [frameOp_eq, barMat_fiberOp]
    simp only [slice_bar, tau_neg, neg_neg]

theorem cyl_spatial :
    Pack (I := CIdx × I) cBlock cspat (fun i : Fin 3 => frameOp i.succ) := by
  simp only [frameOp_succ]
  exact lifted cspat (fun _ => spat) rfl radial_cspat (fun _ => spatial.toPack)

theorem c_comm (i j) :
    frameOp (I := I) i ⊚ frameOp j - frameOp j ⊚ frameOp i =
      ∑ k, (bracketE i j k : ℂ) • frameOp k := by
  have e (i j) := fiberOp_mul_fiberOp (I := I) (S := fun k => sliceFrame (tau k) j)
    (fun k => .of_rowFin ((sliced (tau k)).row i))
  simp only [frameOp_eq, e, ← map_sub, ← map_smul, ← map_sum]
  refine congrArg _ (funext fun k => ?_)
  rw [Pi.sub_apply, Finset.sum_apply]
  exact slice_comm _ i j

omit [PeterAPI] in
theorem c_tensor (i) (p q : CIdx × I) :
    (frameOp i).get p q = (frameOp i).get (p.1,()) (q.1,()) * unit q.2 p.2 := by
  classical
  cases i using Fin.cases with
  | zero =>
    simp only [frameOp_zero, MatOp.diag_get, mul_assoc]
    congr 1
    simp [unit_apply, Prod.ext_iff, ← ite_and, and_comm]
  | succ i =>
    simp only [frameOp_succ, fiberOp_get, sframeOp_get, unit_self, mul_one, ite_mul, zero_mul]

end

theorem cFrame : Base.CFrame where
  frameOp_support i _ _ h := cyl.block i h
  colFin_frameOp := cyl.col
  rowFin_frameOp := cyl.row
  dag_frameOp := cyl.skew
  barMat_frameOp := cyl.barM
  barOp_frameOp i u := by rw [bar_signed, bar_signed]; exact cyl.bar i u
  frameOp_lap := cyl.lap
  comm_frameOp := c_comm
  energy_frameOp hw := cyl.energy (weaken_rad hw)
  energy_full := cyl.energy'
  mbd_frameOp := cyl.bd
  framesOp_support l _ _ h := cyl.blockN l h
  colFin_framesOp := cyl.colN
  rowFin_framesOp := cyl.rowN
  dag_framesOp := cyl.dag
  barMat_framesOp := cyl.bars
  barOp_framesOp l u := by rw [bar_signed, bar_signed]; exact cyl.barN l u
  framesOp_append := cyl.append
  framesOp_cons_ap := cyl.cons_ap
  mbd_framesOp := cyl.bdN
  mbd_framesOp_radial l _ hw := cyl.mbdN l (weaken_rad hw)
  frameOp_diag i := (cyl.block i).commute_diag
  framesOp_diag l := (cyl.blockN l).commute_diag
  frameOp_mmul i F h := tensor_mmul
    (fun l m => (frameOp i).get (l,()) (m,())) (c_tensor i) (c_tensor i) F fun l m he =>
    let e := cyl.block i he
    h l m (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1

section
variable [Period]
omit [PeterAPI]

theorem temporal (w : Wt (CIdx × I)) :
    Energy (w * temp 1) w (fun _ : Unit => frameOp 0) := by
  rw [frameOp_zero]
  exact energy_imag w _ _ fun p => by rw [temp_apply, Real.rpow_one, tlam_sq]

theorem temporal' (s) :
    Energy (temp (s+1)) (temp s) (fun _ : Unit => frameOp (I := I) 0) := by
  rw [temp.add]
  exact temporal _

end

theorem sliceFrameTheory : Base.SliceFrame where
  colFin_sliceFrame t := (sliced t).col
  rowFin_sliceFrame t := (sliced t).row
  dag_sliceFrame t := (sliced t).skew
  sbarMat_sliceFrame := slice_bar
  sliceFrame_lap t := (sliced t).lap
  comm_sliceFrame := slice_comm
  energy_sliceFrame t := (sliced t).energy
  energy_slice t := (sliced t).energy'
  mbd_sliceFrame t := (sliced t).bd
  fiber_frameOp k i u := by
    rw [frameOp_eq]
    exact fiber_fiberOp (.of_rowFin ((sliced (tau k)).row i))
  energy_frameOp_succ hw := cyl_spatial.energy (weaken_rad hw)
  energy_cspat := cyl_spatial.energy'
  energy_frameOp_time := temporal
  energy_temp := temporal'
  mbd_frameOp_time s := (temporal' s).mbd ()

end

/-! ## Cylinder integration by parts -/

theorem periodic : Base.Periodic := by
  apply makePeriodic
  · intro E _ _ _ f hp _ i x
    rw [← Ederiv_shift, show (fun x => f (ESU.shift Period.len x)) = f from funext hp]
  · intro E _ _ _ f hp l _ x
    rw [← Ederivs_shift, show (fun x => f (ESU.shift Period.len x)) = f from funext hp]

attribute [local instance] periodic scalar

section
variable [Period]

theorem cyl_int (f : ESU → ℂ) (hf : Continuous f) : Integrable f cylVol :=
  memLp_one_iff_integrable.mp (cyl_lp hf)

theorem cyl_int_der {f : ESU → ℂ} (hp : Per f) (hf : Cm ESU 1 f) (i) :
    ∫ x, Ederiv i f x ∂cylVol = 0 := by
  have hi : Integrable (Ederiv i f) (timeVol.prod area3) :=
    cyl_int _ (cont_der ESU.isDFrame hf i)
  cases i using Fin.cases with
  | zero =>
    rw [cylVol, integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hi.prod_left_ae] with x hx
    exact zero_int (f := fun t => f (t,x)) (fun t => hp (t,x))
      (fun _ => hasDerivAt_Ederiv (hf _)) hx
  | succ i =>
    rw [cylVol, integral_prod _ hi]
    apply integral_eq_zero_of_ae; apply Eventually.of_forall; intro t
    change ∫ x, Ederiv i.succ f (t,x) ∂area3 = 0
    simp only [Ederiv_space (hf _)]
    exact integral_Qderiv_eq_zero
      (hf.comp ((cd_const (y := t)).prodMk S3.reg.id)) i

variable [PeterAPI]

theorem cmode_smooth (l) : Cm ESU ∞ (cmode l) :=
  (ESU.cm_fst.postcomp (mode_smooth _)).mul ((psi_cm _).comp (cd_snd S3.reg))

theorem cmode_one (l) : Cm ESU 1 (cmode l) := (cmode_smooth _).of_le (by simp)

theorem cmode_der_lp (i l) {p} : MemLp (Ederiv i (cmode l)) p cylVol :=
  cyl_lp (cont_der ESU.isDFrame (cmode_one l) i)

theorem ccf_int {f : ESU → ℂ} (hf : Continuous f) (l) :
    cylWaves.cf₀ f l = ∫ x, conj (cmode l x) * f x ∂cylVol :=
  cylWaves.cf₀_apply (cyl_int f hf) l

theorem c_ibp {f} (hp : Per f) (hf : Cm ESU 1 f) (i l) :
    cylWaves.cf₀ (Ederiv i f) l = -(∫ x, conj (Ederiv i (cmode l) x) * f x ∂cylVol) :=
  (ccf_int (cont_der ESU.isDFrame hf i) l).trans
    (ibp ESU.isDFrame _ cyl_int (cmode_one l) hf i
      (cyl_int_der (fun _ => by rw [hp, cmode_per]) · i))

theorem cmode_time (l) :
    Ederiv 0 (cmode l) = (-Complex.I * tau l.1) • cmode l := by
  funext ⟨t,x⟩
  have h := (tmode_deriv l.1 t).mul_const (psi l.2 x)
  rw [mul_assoc] at h
  exact (hasDerivAt_Ederiv (cmode_one l _)).unique h

theorem cmode_space (l i) (p : ESU) :
    Ederiv (Fin.succ i) (cmode l) p = tmode l.1 p.1 * Qderiv i (psi l.2) p.2 :=
  (Ederiv_space (cmode_one l (p.1,p.2)) i).trans
    (frD_clm S3.frame (psi_one l.2 p.2) (ContinuousLinearMap.mul ℝ ℂ (tmode l.1 p.1)) i)

theorem ccf_prod {f : S3 → ℂ} (hf : Continuous f) (k l) :
    cylWaves.cf₀ (fun x => tmode k x.1 * f x.2) l =
      unit k l.1 * spaceWaves.cf₀ f l.2 := by
  have hc : Continuous (fun x : ESU => tmode k x.1 * f x.2) :=
    ((mode_smooth _).continuous.comp continuous_fst).mul (hf.comp continuous_snd)
  rw [ccf_int hc, scf_int hf]
  have ht : (∫ t, conj (tmode l.1 t) * tmode k t ∂timeVol) = unit k l.1 :=
    Modes.Basis.orth (w := timeWaves) _ _
  rw [← ht, ← integral_prod_mul, cylVol]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [cmode]
  rw [map_mul]; exact mul_mul_mul_comm ..

theorem c_get (i) (p q : CIdx × I) :
    (frameOp i).get p q =
      cylWaves.cf₀ (Ederiv i (cmode q.1)) p.1 * unit q.2 p.2 := by
  classical
  cases i using Fin.cases with
  | zero =>
    have he : cylWaves.cf₀ (cmode q.1) = unit q.1 := cylWaves.cf₀_mode _
    rw [frameOp_zero, MatOp.diag_get, cmode_time, map_smul, Pi.smul_apply, he,
      smul_eq_mul, mul_assoc]
    by_cases h : p.1 = q.1 <;> simp [unit_apply, Prod.ext_iff, h]
  | succ i =>
    rw [frameOp_succ, fiberOp_get, funext (cmode_space _ _),
      ccf_prod ((psi_cm _).Qderiv _).continuous, unit_apply, sframeOp_get]
    split
    · rw [one_mul]
    · rw [zero_mul, zero_mul]

theorem c_get_row (i) (p q : CIdx × I) :
    (frameOp i).get p q =
      -conj (cylWaves.cf₀ (Ederiv i (cmode p.1)) q.1) * unit q.2 p.2 := by
  rw [← neg_neg ((frameOp i).get p q), ← MatOp.neg_get, ← cyl.skew,
    MatOp.dag_get, c_get, map_mul, conj_unit, unit_comm, neg_mul]

end

/-! ## Testing and iteration -/

namespace PackN
variable [Fintype J] {b : I → K} {W : SobWt I} {D : J → MatOp I I}
    {s : Signed I} {P : List J → MatOp I I} (h : PackN b W D s P)
include h

theorem fits {u} {n : ℕ} (hf : ∀ l : List J, l.length ≤ n → Fits 1 (P l u)) :
    Fits (W n) u := by
  suffices ∀ m : ℕ, ∀ l : List J, l.length + m ≤ n → Fits (W m) (P l u) from by
    simpa [h.nil] using this n [] (by simp)
  intro m
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro l hl
    rw [Nat.cast_succ, (h.energy' _).fits]
    refine ⟨ih _ (by omega), fun i => ?_⟩
    rw [← h.cons_ap]; exact ih _ (by simp; omega)

theorem ball (hj : Fintype.card J ≤ 4) {u} {n : ℕ} {a}
    (hf : ∀ l : List J, l.length ≤ n → Ball 1 (P l u) a) :
    Ball (W n) u (3 ^ n * a) := by
  suffices ∀ m : ℕ, ∀ l : List J, l.length + m ≤ n → Ball (W m) (P l u) (3 ^ m * a) from by
    simpa [h.nil] using this n [] (by simp)
  intro m
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro l hl
    rw [Nat.cast_succ, pow_succ', mul_assoc]
    have hu := ih l (by omega)
    have hd (i) : Ball (W m) (D i (P l u)) (3 ^ m * a) := by
      rw [← h.cons_ap]
      exact ih _ (by simp; omega)
    apply ((h.energy' _).ball hu hd).mono
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow (3 : ℝ)]
    refine ⟨mul_nonneg (by norm_num) hu.nonneg, ?_⟩
    rw [← one_add_mul]
    gcongr
    exact_mod_cast (by omega : 1 + Fintype.card J ≤ 3 ^ 2)

theorem back {u a} {n : ℕ} (hf : Ball (W n) u a) {l : List J} (hl : l.length ≤ n) :
    Ball 1 (P l u) a := by
  have h₁ := h.bdN l 0
  rw [zero_add] at h₁
  simpa using h₁.ap (hf.wmono (W.mono (by exact_mod_cast hl)))

theorem test (i) {x u} (hx : Fits (W 1) x) (hu : Fits 1 u) :
    pair x (D i u) = -pair (D i x) u := by
  have h₁ := h.bd i 0
  rw [zero_add] at h₁
  rw [h₁.maps.law hx (by simpa using hu), h.skew, MatOp.neg_ap, pair_neg_right, neg_neg]

end PackN

section
variable {m n : ℕ} {M : Mfd m} {fr : M → Mat m n} [Fintype I] {f : M → Arr I}

theorem cm_entry {r} (hf : Cm M r f) (i) : Cm M r (fun x => f x i) :=
  hf.postcomp (ContinuousLinearMap.proj i : Arr I →L[ℝ] ℂ).contDiff

theorem der_entry (hf : Cm M 1 f) (i j) :
    (fun x => frD M fr i f x j) = frD M fr i (fun x => f x j) :=
  funext fun x => (frD_clm fr (hf x) (ContinuousLinearMap.proj j) i).symm

theorem cm_wave [MeasurableSpace M] (w : Modes M K) {r}
    (h : ∀ k, Cm M r (w.mode k)) (p : K × I) : Cm M r (w.wave p) :=
  (h _).smul cm_const

end

/-! ## Differential criteria for arrays -/

variable [PeterAPI]

section
variable [Period] [Fintype I] {f : ESU → Arr I}

theorem cApply (hf : MemLp f 2 cylVol) (i) (p) :
    frameOp i (coeff f) p = -(∫ x, conj (Ederiv i (cmode p.1) x) * f x p.2 ∂cylVol) := by
  rw [← mul_one (-_)]
  exact tensor_parseval cylWaves _ _ (cmode_der_lp _ _) (c_get_row i p) (hf.eval _) 1
    (fun _ => (cylWaves.cf_def ..).trans (mul_one _).symm)

theorem cDer (hp : Per f) (hf : Cm ESU 1 f) (i) :
    coeff (Ederiv i f) = frameOp i (coeff f) := by
  funext p
  rw [cApply (cyl_lp hf.continuous), coeff, Modes.cf_def, der_entry hf]
  exact c_ibp (fun _ => by rw [hp]) (cm_entry hf _) i p.1

theorem cDers (hp : Per f) (l : List (Fin 4)) (hf : Cm ESU l.length f) :
    coeff (Ederivs l f) = framesOp l (coeff f) := by
  unfold Ederivs
  induction l with
  | nil => rw [frDs_nil, framesOp_nil, MatOp.one_ap]
  | cons i l ih =>
    have hg : Cm ESU l.length f := hf.of_le (by exact_mod_cast Nat.le_succ _)
    rw [frDs_cons, cyl.cons_ap, ← ih hg]
    exact cDer (hp.ederivs l hg)
      (hf.frDs ESU.isDFrame l (by simp [add_comm])) i

omit [PeterAPI] in
theorem cLpDers (l : List (Fin 4)) (hf : Cm ESU l.length f) :
    MemLp (Ederivs l f) 2 cylVol :=
  cyl_lp (hf.frDs ESU.isDFrame l (r := 0) (by simp)).continuous

theorem cFits (hp : Per f) {n : ℕ} (hf : Cm ESU n f) : Fits (full n) (coeff f) := by
  apply cyl.fits; intro l hl
  have hg : Cm ESU l.length f := hf.of_le (by exact_mod_cast hl)
  rw [← cDers hp l hg]
  exact cylWaves.fits_cf (cLpDers l hg)

theorem cFits' (hp : Per f) (hf : Cm ESU ∞ f) (s : ℝ) : Fits (full s) (coeff f) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  exact (cFits hp (hf.of_le nat_le_infty)).wmono (full.mono hn.le)

theorem cTest (hf : MemLp f 2 cylVol) (i)
    {g : ESU → Arr I} (hp : Per g) (hg : Cm ESU ∞ g) :
    pair (coeff g) (frameOp i (coeff f)) =
      -(∫ x, star (Ederiv i g x) ⬝ᵥ f x ∂cylVol) := by
  rw [cyl.test (u := coeff f) i (cFits' hp hg _) (cylWaves.fits_cf hf),
    ← cDer hp (hg.of_le (by simp))]
  exact congrArg Neg.neg (cylWaves.pair_cf (cyl_lp (hg.Ederiv i).continuous) hf)

end

theorem cDifferential : Base.CDifferential where
  coeff_Ederiv := cDer
  coeff_Ederivs := cDers
  fits_full_coeff := cFits
  fits_full_coeff_infty := cFits'
  frameOp_coeff_apply := cApply
  frameOp_coeff_iff hf g hg i := by
    have he (h) (hc : Cm ESU ∞ h) :
        pair (coeff h) (coeff g) = ∫ x, star (h x) ⬝ᵥ g x ∂cylVol :=
      cylWaves.pair_cf (cyl_lp hc.continuous) hg
    constructor
    · intro eq h hp hc
      rw [← he h hc, ← eq, cTest hf i hp hc]
    · intro h
      funext p
      have hc := cm_wave cylWaves cmode_smooth p
      have hp : Per (cylWaves.wave p) := fun x => congrArg (· • unit p.2) (cmode_per p.1 x)
      rw [← pair_unit_left (frameOp i _) p, ← pair_unit_left (coeff g) p,
        ← show coeff (cylWaves.wave p) = unit p from cylWaves.cf_wave p,
        cTest hf i hp hc, he _ hc, h _ hp hc]
  lpNorm_Ederivs_le hp _ hc l hl := by
    have hb := cyl.back (cFits hp hc).self hl
    rw [← cDers hp l (hc.of_le (by exact_mod_cast hl))] at hb
    exact (cylWaves.lpNorm_le_wnorm_cf (cLpDers l
      (hc.of_le (by exact_mod_cast hl)))).trans hb.wnorm_le
  ball_full_coeff hp _ hc _ h := by
    rw [mul_assoc]
    apply cyl.ball (by simp)
    intro l hl
    rw [← cDers hp l (hc.of_le (by exact_mod_cast hl))]
    have hi := cLpDers l (hc.of_le (by exact_mod_cast hl))
    exact (cylWaves.fits_cf hi).self.mono
      ((cylWaves.wnorm_cf_le hi).trans (mul_le_mul_of_nonneg_left (h l hl) (Real.sqrt_nonneg _)))
  frame hf hc i := by
    rw [← hf.coeff_eq]
    exact ⟨hf.per.ederiv hc i, cyl_lp (cont_der ESU.isDFrame hc i), cDer hf.per hc i⟩
  frames hf l hc := by
    rw [← hf.coeff_eq]
    exact ⟨hf.per.ederivs l hc, cLpDers l hc, cDers hf.per l hc⟩

section
variable [Fintype I] {f : S3 → Arr I}

theorem sApply (hf : MemLp f 2 area3) (i) (p) :
    sframeOp i (scoeff f) p = -(∫ x, conj (Qderiv i (psi p.1) x) * f x p.2 ∂area3) := by
  rw [← mul_one (-_)]
  exact tensor_parseval spaceWaves _ _ (psi_der_lp _ _) (s_get_row i p) (hf.eval _) 1
    (fun _ => (spaceWaves.cf_def ..).trans (mul_one _).symm)

theorem sDer (hf : Cm S3 1 f) (i) :
    scoeff (Qderiv i f) = sframeOp i (scoeff f) := by
  funext p
  rw [sApply (space_lp hf.continuous), scoeff, Modes.cf_def, der_entry hf]
  exact s_ibp (cm_entry hf _) i p.1

theorem sDers (l : List (Fin 3)) (hf : Cm S3 l.length f) :
    scoeff (Qderivs l f) = sframesOp l (scoeff f) := by
  unfold Qderivs
  induction l with
  | nil => rw [frDs_nil, sframesOp_nil, MatOp.one_ap]
  | cons i l ih =>
    have hg : Cm S3 l.length f := hf.of_le (by exact_mod_cast Nat.le_succ _)
    rw [frDs_cons, spatial.cons_ap, ← ih hg]
    exact sDer
      (hf.frDs S3.isDFrame l (by simp [add_comm])) i

omit [PeterAPI] in
theorem sLpDers (l : List (Fin 3)) (hf : Cm S3 l.length f) :
    MemLp (Qderivs l f) 2 area3 :=
  space_lp (hf.frDs S3.isDFrame l (r := 0) (by simp)).continuous

theorem sFits {n : ℕ} (hf : Cm S3 n f) : Fits (spat n) (scoeff f) := by
  apply spatial.fits; intro l hl
  have hg : Cm S3 l.length f := hf.of_le (by exact_mod_cast hl)
  rw [← sDers l hg]
  exact spaceWaves.fits_cf (sLpDers l hg)

theorem sFits' (hf : Cm S3 ∞ f) (s : ℝ) : Fits (spat s) (scoeff f) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  exact (sFits (hf.of_le nat_le_infty)).wmono (spat.mono hn.le)

theorem sTest (hf : MemLp f 2 area3) (i)
    {g : S3 → Arr I} (hg : Cm S3 ∞ g) :
    pair (scoeff g) (sframeOp i (scoeff f)) =
      -(∫ x, star (Qderiv i g x) ⬝ᵥ f x ∂area3) := by
  rw [spatial.test (u := scoeff f) i (sFits' hg _) (spaceWaves.fits_cf hf),
    ← sDer (hg.of_le (by simp))]
  exact congrArg Neg.neg (spaceWaves.pair_cf (space_lp (hg.Qderiv i).continuous) hf)

end

theorem sDifferential : Base.SDifferential where
  scoeff_Qderiv := sDer
  scoeff_Qderivs := sDers
  fits_spat_scoeff := sFits
  fits_spat_scoeff_infty := sFits'
  sframeOp_scoeff_apply := sApply
  sframeOp_scoeff_iff hf g hg i := by
    have he (h) (hc : Cm S3 ∞ h) :
        pair (scoeff h) (scoeff g) = ∫ x, star (h x) ⬝ᵥ g x ∂area3 :=
      spaceWaves.pair_cf (space_lp hc.continuous) hg
    constructor
    · intro eq h hc
      rw [← he h hc, ← eq, sTest hf i hc]
    · intro h
      funext p
      have hc := cm_wave spaceWaves psi_cm p
      rw [← pair_unit_left (sframeOp i _) p, ← pair_unit_left (scoeff g) p,
        ← show scoeff (spaceWaves.wave p) = unit p from spaceWaves.cf_wave p,
        sTest hf i hc, he _ hc, h _ hc]
  lpNorm_Qderivs_le hc l hl := by
    have hb := spatial.back (sFits hc).self hl
    rw [← sDers l (hc.of_le (by exact_mod_cast hl))] at hb
    exact (spaceWaves.lpNorm_le_wnorm_cf (sLpDers l
      (hc.of_le (by exact_mod_cast hl)))).trans hb.wnorm_le
  ball_spat_scoeff hc _ h := by
    rw [mul_assoc]
    apply spatial.ball (by simp)
    intro l hl
    rw [← sDers l (hc.of_le (by exact_mod_cast hl))]
    have hi := sLpDers l (hc.of_le (by exact_mod_cast hl))
    exact (spaceWaves.fits_cf hi).self.mono
      ((spaceWaves.wnorm_cf_le hi).trans (mul_le_mul_of_nonneg_left (h l hl) (Real.sqrt_nonneg _)))
  frame hf hc i := by
    rw [← hf.coeff_eq]
    exact ⟨space_lp (cont_der S3.isDFrame hc i), sDer hc i⟩
  frames hf l hc := by
    rw [← hf.coeff_eq]
    exact ⟨sLpDers l hc, sDers l hc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
