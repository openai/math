module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.ConProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalSob
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Local product estimate and embedding; conormal assembly

Conormal multiplication (as a map H¹→L²) is estimated locally via a
factorized Schur test for a Fourier convolution matrix. After flattening
the wall to x₃=0, we have two derivatives parallel to the wall controlled
on our coefficient. That gains ℓ¹ in the three lateral frequencies;
the input gains ℓ¹ in the last frequency.

With a full derivative *and* the two conormal derivatives, one has a
bounded continuous representative, by the same weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

section
namespace ConProof
open scoped Ultra.Auction

open Ultra Micro Filter Topology MeasureTheory
open scoped ContDiff

variable {I J : Type} {n k : ℕ} {b : Budget} {A : Hy ℝ}

/-! ## Weights for groups of coordinates -/

def restrict (σ : Fin n → Fin 4) (q : Λ 4) : Λ n :=
  fun i => q (σ i)

def partialWt (σ : Fin n → Fin 4) (r : ℝ) : Wt (Λ 4) :=
  (sob r).pull (restrict σ)

abbrev lat : Fin 3 → Fin 4 := Fin.castSucc
abbrev last : Fin 1 → Fin 4 := fun _ => 3

theorem diff_diag (j : Fin 4) :
    torDiffOp (I := I) j = MatOp.diag (fun q => Complex.I * Micro.freq q.1 j) := rfl

-- As in Frequency, splitting the weight into its squared pieces.

theorem partial_ball (σ : Fin n → Fin 4) {z : FSeq 4 I} {w : Wt (Λ 4 × I)}
    {c : ℝ} {d : Fin n → ℝ} (hz : Ball w z c)
    (hd : ∀ j, Ball w (torDiffOp (σ j) z) (d j)) :
    Ball (w * (partialWt σ 1).fiber) z (Real.sqrt (c^2 + ∑ j, d j ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun S => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ q ∈ S, (w q * ‖z q‖)^2 +
        ∑ j, ∑ q ∈ S, (w q * ‖torDiffOp (σ j) z q‖)^2 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Wt.mul_apply, Wt.fiber_apply, partialWt, Wt.pull_apply, sob_one,
        mul_right_comm, mul_pow, brk_sq, mul_add, mul_one, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      have h : Micro.freq (restrict σ q.1) j = Micro.freq q.1 (σ j) := rfl
      rw [h, diff_diag, MatOp.diag_ap]
      simp [mul_pow]
      ring
    _ ≤ _ := add_le_add (hz.bound S) (Finset.sum_le_sum fun j _ => (hd j).bound S)

theorem partial_upgrade (σ : Fin n → Fin 4) {z : Hy (FSeq 4 I)} {w : Wt (Λ 4 × I)}
    (hz : OBall b w z A) (hd : ∀ j, OBall b w (torDiffOp (σ j) z) A) :
    OBall b (w * (partialWt σ 1).fiber) z A := by
  let d : Hy (Fin n → ℝ) := fun j => wnorm w (torDiffOp (σ j) z)
  let m : Hy ℝ := wnorm w z ^ 2 + ∑ j, d j ^ 2
  refine RBall.trans (r := Real.sqrt m) (.of_ball ?_) ?_
  · have he : Ev (∀ j, Fits w (torDiffOp (σ j) z)) := eventually_all.mpr fun j => (hd j).fits
    filter_upwards [hz.fits, he] with t ht he
    exact partial_ball σ ht.self fun j => (he j).self
  · have hs (s : Finset (Fin n)) : (∑ j ∈ s, d j ^ 2) ≲[b] A ^ 2 := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Budget.Bound.zero
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((hd j).norm.pow 2).add ih
    have he : Ev (Real.sqrt m ^ 2 = m) :=
      .of_forall fun [_] => Real.sq_sqrt (by unfold m; positivity)
    have h2 := (Budget.Bound.of_ev_eq he).trans ((hz.norm.pow 2).add (hs _))
    aprice [h2]

/-! ## Pulling moments -/

def axis (j : Fin 4) (_ : V 4) : V 4 := Pi.single j 1

theorem scalar_one : torScalarOp (I := I) (fun _ : V 4 => 1) = 1 := by
  classical
  apply MatOp.ext
  rintro ⟨p,i⟩ ⟨q,j⟩
  have h : (fun _ : V 4 => 1) = osc 0 := by ext; simp
  rw [h, MatOp.one_get]
  by_cases e : i = j <;> simp [e, torScalarOp, analyze_osc, unit_apply, sub_eq_zero]

theorem scalar_zero : torScalarOp (I := I) (fun _ : V 4 => 0) = 0 := by
  apply MatOp.ext
  intro p q
  change analyze (0 : V 4 → ℂ) _ * _ = 0
  simp

section
variable [LocalSobAPI]

theorem mom_axis (j : Fin 4) :
    torMomOp (I := I) (axis j) = -Complex.I • torDiffOp j := by
  unfold torMomOp
  rw [Finset.sum_eq_single j]
  · simp only [axis, Pi.single_eq_same, Complex.ofReal_one, scalar_one,
      MatOp.one_mul, dag_torDiffOp]
    rw [sub_neg_eq_add, smul_add, ← add_smul]
    congr 1
    ring
  · intro i _ h
    simp only [axis, Pi.single_eq_of_ne h, Complex.ofReal_zero, scalar_zero, MatOp.zero_mul]
  · simp

section
variable [LocalGeoAPI] [HPeriod] [Fintype I] {x : Hy (CField I)} {d : Hy (V 4 → ℝ)}

theorem coord_mom (s : Hy Patch) (hd : Bump b 1 d) (j : Fin 3) :
    ∃ v : Hy (ESU → V 4), Coeff b 1 v ∧ Ev (IsTangent v) ∧
    ∃ e : Hy (V 4 → ℝ), Bump b 1 e ∧
    Ev (torDiffOp (I := I) (lat j) ⊚ s.pull d =
      Complex.I • (s.pull d ⊚ momOp v) + s.pull e) := by
  obtain ⟨r, hr, hs⟩ := hd.supp
  obtain ⟨R, hl, hu⟩ := exists_between hr
  obtain ⟨c, hc, hone, hz⟩ := exists_cube_cap (n := 4) hl
  have hb := Bump.of_standard b hc hu (fun x h => hz x h.le)
  let w := axis (lat j)
  have hw : TorCoeff b 1 w :=
    ⟨.of_forall (TPer.const _), fun _ => AllJetAt.const (by aprice [])⟩
  let v : Hy _ := s.vectorCyl c w
  have hv : Coeff b 1 v := by
    simpa only [mul_one] using Patch.coeff_vectorCyl s hb (fun _ _ => hw.jet _)
  refine ⟨v, hv, ?_, bumpDir w d, ?_, ?_⟩
  · exact .of_forall (Patch.tangent_vectorCyl _ _ fun _ _ =>
      Pi.single_eq_of_ne (show 3 ≠ lat j from (Fin.castSucc_lt_last j).ne') _)
  · simpa only [mul_one] using Patch.bump_bumpDir hd hw
  · filter_upwards [hd.inCube, hd.cd 1, hv.per, hv.cm 0, hs] with t hsupp hcd hp hc hs
    rw [Patch.mom_pull _ hsupp hcd hp hc.continuous (w := axis (lat j)) (.const _) continuous_const]
    · rw [mom_axis, MatOp.smul_mul, smul_add, smul_smul, smul_smul,
        mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul, add_assoc]
      simp [w]
    · intro x hx
      have hxr : ‖x‖ ≤ r := not_lt.mp fun h => hx (hs _ h)
      unfold v
      rw [Patch.vectorCyl_pt _ _ _ (hxr.trans hr.le), hone _ hxr, one_smul]

variable [RoughAPI] [ConCore.Transport]

theorem lateral (hx : MotifOver k b A x) (s : Hy Patch) (hd : Bump b 1 d) :
    OBall b (partialWt lat k).fiber (s.pull d x) A := by
  induction k generalizing x d with
  | zero =>
    have h := Patch.omb_pull (I := I) s hd 0
    simp at h
    simp only [Nat.cast_zero, partialWt, sob_zero]
    exact h.ap₁ hx.ball
  | succ k ih =>
    have hy := hx.lower (Nat.le_succ k)
    simp only [Nat.cast_succ, partialWt, sob_add]
    refine partial_upgrade lat (ih hy hd) fun j => ?_
    obtain ⟨v, hv, ht, e, he, eq⟩ := coord_mom (I := I) s hd j
    have hm := hx.mom hv ht
    simp only [one_mul] at hm
    have hi := (ih hm hd).smul (show ‖Complex.I‖ ≲[b] 1 by aprice [])
    simp only [one_mul] at hi
    refine (hi.add (ih hy he)).congr ?_
    filter_upwards [eq, hx.ball.fits, (hv.shift_momOp (I := I)).one_omb.maps,
      (Patch.omb_pull (I := I) s hd (-1)).maps] with t he hf hm hp
    rw [diff_diag] at he ⊢
    rw [← MatOp.diag_mul_ap, he, MatOp.add_ap, MatOp.smul_ap, hp.mul_ap hm hf]

abbrev latW := partialWt lat 2
abbrev lastW := partialWt last 1

theorem bilateral (hx : MotifOver 2 b A x) (hf : ∀ i, MotifOver 2 b A (frameOp i x))
    (s : Hy Patch) (hd : Bump b 1 d) :
    OBall b (latW * lastW).fiber (s.pull d x) A := by
  have h := lateral hx s hd
  norm_num only [Nat.cast_ofNat] at h
  refine partial_upgrade last h fun _ => ?_
  have parts (i : Fin 4) :
      OBall b latW.fiber ((s.pull (fun y => d y * s.cot y 3 i) ⊚ frameOp i) x) A := by
    have hb := hd.product fun _ hy =>
      (AllJetAt.apply (W := fun _ => Fin 4 → ℝ) (Patch.jet_cot s b hy) 3).apply i
    simp only [mul_one] at hb
    have h := lateral (hf i) s hb
    norm_num only [Nat.cast_ofNat] at h
    refine h.congr ?_
    filter_upwards [hx.ball.fits, (Shift.frameOp (b := b) (I := I) i).one_omb.maps,
      (Patch.omb_pull (I := I) s hb (-1)).maps] with t hx hf hp
    exact (hp.mul_ap hf hx).symm
  have h := lateral hx s (Patch.bump_cutDeriv s hd 3)
  norm_num only [Nat.cast_ofNat] at h
  refine ((RBall.sum (t := Finset.univ) (fun i _ => parts i)).add h).congr ?_
  filter_upwards [hd.inCube, hd.cd 1] with t hs hc
  rw [diff_diag, ← MatOp.diag_mul_ap, ← diff_diag, Patch.diff_pull _ hs hc, MatOp.add_ap, MatOp.sum_ap]

end
end

/-! ## The summable weight and product estimate -/

def loss (q : Λ 3 × Λ 1) :=
  ((sob 2 q.1)⁻¹)^2 * ((sob 1 q.2)⁻¹)^2

theorem loss_nonneg (q) : 0 ≤ loss q :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem loss_sum : Summable loss := by
  have h (n : ℕ) (s : ℝ) (hs : n/2 < s) : Summable (fun q : Λ n => ((sob s q)⁻¹)^2) := by
    simpa using (fits_one_sob hs).summable_sq
  have h' := (h 3 2 (by norm_num)).mul_of_nonneg (h 1 1 (by norm_num))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  exact h'

theorem split_ext {p q : Λ 4} (h : restrict lat p = restrict lat q)
    (h' : restrict last p = restrict last q) : p = q := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact congrFun h' 0
  · exact fun j => congrFun h j

theorem loss_fits : Fits (latW * lastW)⁻¹ 1 := by
  rw [fits_iff]
  have hi : Function.Injective (fun q => (restrict lat q, restrict last q)) :=
    fun _ _ e => split_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  refine (loss_sum.comp_injective hi).congr fun q => ?_
  simp only [Function.comp_apply, loss, Wt.inv_apply, Wt.mul_apply, Pi.one_apply,
    norm_one, mul_one, mul_inv, mul_pow]
  rfl

def lossCost := Real.sqrt (∑' q, loss q)

/-- Factorized test with lateral attenuation on the difference frequency,
normal attenuation on the input frequency. -/
theorem lateral_schur {u : Arr (Λ 4)} {r : ℝ} (hu : Ball latW u r) :
    Schur (fun p q => ‖u (p-q)‖ / lastW q) (lossCost * r) := by
  classical
  let f := fun p q => (restrict lat (p-q), restrict last q)
  have hi (p) : Function.Injective (f p) := by
    intro q q' e
    have h : restrict lat p - restrict lat q = restrict lat p - restrict lat q' :=
      congrArg Prod.fst e
    exact split_ext (sub_right_injective h) (congrArg Prod.snd e)
  rw [← Real.sqrt_sq hu.nonneg]
  refine Schur.of_factor (a := fun p q => loss (f p q))
    (b := fun p q => (latW (p-q) * ‖u (p-q)‖)^2)
    (fun p q => div_nonneg (norm_nonneg _) (lastW.nonneg q))
    (fun _ _ => loss_nonneg _) (fun _ _ => sq_nonneg _) ?_
    (tsum_nonneg loss_nonneg) (sq_nonneg _) ?_ ?_
  · intro p q
    change _ ≤ ((latW (p-q))⁻¹)^2 * ((lastW q)⁻¹)^2 * _
    have := latW.pos (p-q)
    have := lastW.pos q
    exact le_of_eq (by field_simp)
  · intro p s
    rw [← Finset.sum_image (hi p).injOn]
    exact loss_sum.sum_le_tsum _ fun _ _ => loss_nonneg _
  · intro q s
    simpa only [Finset.sum_image (sub_left_injective.injOn)] using
      hu.bound (s.image (· - q))

theorem last_le (q) : lastW q ≤ sob 1 q := by
  apply le_of_sq_le_sq _ ((sob 1).nonneg q)
  rw [lastW, partialWt, Wt.pull_apply, sob_one, sob_one, brk_sq, brk_sq, Fin.sum_univ_one]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun i => Micro.freq q i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 3))

theorem scalar_entry {g : V 4 → ℂ} {r : ℝ} (hg : Ball latW (analyze g) r) (j k : J) :
    MBd (sob 1) 1 ((torScalarOp g).entry j k) (lossCost * r) := by
  classical
  refine Bd.of_schur (MatOp.byRows _ _) (lateral_schur hg) fun p q => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (last_le q)
    (div_nonneg (norm_nonneg _) (lastW.nonneg q)))
  rw [div_mul_cancel₀ _ (lastW.pos q).ne', Wt.one_apply, one_mul, MatOp.mat_run]
  change ‖analyze g (p-q) * unit k j‖ ≤ _
  by_cases h : j = k <;> simp [h]

theorem lateral_omb [Fintype J] {g : Hy (V 4 → ℂ)}
    (hg : OBall b latW (analyze g) A) :
    OMB b (vsob 1) 1 (torScalarOp (I := J) g) A := by
  refine RMB.of_entry (z := 1) fun j k => ?_
  refine RBd.trans (c := lossCost * wnorm latW (analyze g)) (.of_ball ?_) ?_
  · filter_upwards [hg.fits] with t ht using scalar_entry ht.self j k
  · aprice [hg.norm]

/-! ## Global product estimate by flat patches -/

variable [Fintype I] [Fintype J]

theorem scalar_ap {g : V 4 → ℂ} (hg : MemLp g 2 tvol)
    {f : V 4 → Arr J} {u} (hf : TorRep u f) :
    torScalarOp g u = vanalyze (fun z => g z • f z) := by
  rw [← hf.vanalyze_eq]
  funext ⟨p,j⟩
  apply MatOp.produces
  have hi : Function.Injective (fun q : Λ 4 => (q,j)) :=
    fun _ _ e => congrArg Prod.fst e
  refine (hi.hasSum_iff ?_).mp ?_
  · rintro ⟨q,k⟩ h
    have hne : j ≠ k := by rintro rfl; exact h ⟨_, rfl⟩
    simp [torScalarOp, hne]
  · simpa [Function.comp_def, torScalarOp] using! hasSum_analyze_mul hg (hf.memLp.eval j) p

def extendedCut (s : Patch) (z : V 4) :=
  meshCap z * (s.half z)⁻¹

section
variable [BaseAPI] [Period] {y : CField I}

def gPatch (s : Patch) (y : CField I) (i : I) (z : V 4) : ℂ :=
  s.pullFn (extendedCut s) (toFn y) z i

theorem col_rep (hy : Fits 1 y) (i : I) (q : CIdx × J) :
    CRep ((mulY i y).col q) (fun p => toFn y p i • cWave q p) := by
  have h := CRep.to_fn hy
  have e := CRep.wave q
  refine ⟨fun p => by rw [h.per p, e.per p], ?_, ?_⟩
  · exact (h.memLp.eval i).smul (memLp_cylVol (p := ⊤) (cm_cWave q).continuous)
  · rw [← MatOp.ap_unit, ← coeff_cWave, mulY, scalarOp_coeff (h.memLp.eval i) e.memLp]

variable [LocalGeoAPI] [LocalSobAPI]

theorem scalar_pull_col (hy : Fits 1 y) (i : I) (q : CIdx × J) (s : Patch)
    (he : CubeCut (extendedCut s)) (hm : CubeCut mesh) :
    torScalarOp (gPatch s y i) ((s.pull mesh).col q) =
      s.pull mesh ((mulY i y).col q) := by
  have hg : MemLp (gPatch s y i) 2 tvol :=
    (s.rep_pull he (CRep.to_fn hy)).memLp.eval i
  rw [← MatOp.ap_unit, scalar_ap hg (s.rep_pull hm (CRep.wave q)),
    ← (s.rep_pull hm (col_rep hy i q)).vanalyze_eq]
  refine congrArg _ (funext fun z => ?_)
  simp only [gPatch, Patch.pullFn, extendedCut, mul_assoc,
    inv_mul_cancel₀ (s.half_pos _).ne', mul_one]
  by_cases h : ‖intoCube z‖ ≤ 1/6
  · rw [meshCap_eq_one h, one_smul, smul_comm]
  · rw [mesh_eq_zero ((by norm_num : (1:ℝ)/8 ≤ 1/6).trans (le_of_not_ge h))]; simp

end

theorem bump_extended [LocalGeoAPI] (s : Hy Patch) (b : Budget) :
    Bump b 1 (extendedCut s) := by
  simpa only [mul_one] using! (bump_meshCap b).product (fun _ h => Patch.jet_half_inv s b h)

section

variable [BaseAPI] [LocalGeoAPI] [LocalSobAPI] [HPeriod] {y : Hy (CField I)}

theorem mesh_identity (hy : Ev (Fits 1 y)) (i : I) (s : Hy Patch) :
    Ev ((s.pull mesh)† ⊚ torScalarOp (I := J) (gPatch s y i) ⊚ s.pull mesh =
      ((s.pull mesh)† ⊚ s.pull mesh) ⊚ mulY i y) := by
  have hm := bump_mesh Budget.base
  have hl := (Patch.omb_push (I := J) s hm 0).maps
  have hr := (Patch.omb_pull (I := J) s hm 0).maps
  simp at hl hr
  filter_upwards [hy, hm.cubeCut, (bump_extended s .base).cubeCut, hl, hr] with t hy hm he hl hr
  refine MatOp.ext_col fun q => ?_
  rw [MatOp.mul_col, MatOp.mul_col, MatOp.mul_col, scalar_pull_col hy _ _ _ he hm,
    hl.mul_ap hr (col_rep hy _ _).fits]

variable [RoughAPI] [ConCore.Transport]

theorem mesh_est (hy : MotifOver 2 b A y) (i : I) (s : Hy Patch) :
    OMB b (vsob 1) (vsob 0) (torScalarOp (I := J) (gPatch s y i)) A := by
  have he := bump_extended s b
  have h := lateral hy s he
  norm_num only [Nat.cast_ofNat] at h
  simp only [vsob_zero]
  refine lateral_omb ((RBall.of_ball ?_).trans h.norm)
  filter_upwards [hy.ball.fits, h.fits, he.cubeCut] with t hy hp he
  have e := (Patch.rep_pull s he (CRep.to_fn hy)).vanalyze_eq
  rw [← e] at hp ⊢
  exact hp.self.pr i

theorem omb (hy : MotifOver 2 b A y) (i : I) :
    OMB b (full 1) 1 (mulY (J := J) i y) A := by
  have h := omb_mesh_sum (d := fun _ => mesh) (e := fun _ => mesh)
    (Y := fun j => torScalarOp (gPatch (meshChart j) y i))
    (fun _ => bump_mesh b) (fun _ => bump_mesh b)
    (fun j => mesh_est (J := J) hy i (meshChart j))
  simp at h
  refine h.congr ?_
  have e : Ev (∀ s : Patch, (s.pull mesh)† ⊚ torScalarOp (I := J) (gPatch s y i) ⊚ s.pull mesh =
      ((s.pull mesh)† ⊚ s.pull mesh) ⊚ mulY i y) := ev_forall.mpr (mesh_identity hy.ball.fits i)
  filter_upwards [e] with t e
  simp only [e, ← MatOp.sum_mul, Patch.square_partition, MatOp.one_mul]

theorem maps [ConCore.Estimates] (hy : Conorm y) (i : I) :
    Ev (MMaps (full 1) 1 (mulY (J := J) i y)) := by
  obtain ⟨_, h⟩ := hy.exists_motif 2 .base
  exact (omb h i).maps

end

/-- Identify a priori L² output by multiplying through by a positive
weight making the coefficient bounded. No H¹ density required. -/
theorem scalar_rep [BaseAPI] [Period] {g : ESU → ℂ}
    (hp : Per g) (hg : MemLp g 2 cylVol) (hm : MMaps (full 1) 1 (scalarOp (I := J) g))
    {z : CField J} (hz : Fits (full 1) z) :
    CRep (scalarOp g z) (fun p => g p • toFn z p) := by
  let φ := fun p => (((1 + ‖g p‖)⁻¹ : ℝ) : ℂ)
  have n (p) : ‖φ p‖ = (1 + ‖g p‖)⁻¹ := by
    unfold φ
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp' : Per φ := fun p => by simp only [φ, hp p]
  have meas : AEStronglyMeasurable φ cylVol :=
    (show Continuous (fun x : ℂ => (((1 + ‖x‖)⁻¹ : ℝ) : ℂ)) by
      fun_prop (disch := intros; positivity)).comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hφ : MemLp φ ⊤ cylVol := .of_bound meas 1 (.of_forall fun p =>
    (n p).le.trans (inv_le_one_of_one_le₀ (by simp)))
  have hb : MemLp (fun p => φ p * g p) ⊤ cylVol := by
    refine .of_bound (meas.mul hg.aestronglyMeasurable) 1 (.of_forall fun p => ?_)
    rw [norm_mul, n, inv_mul_le_iff₀ (by positivity)]
    simp
  have hi := CRep.to_fn (hz.wmono (full.one_le zero_le_one))
  have ho := CRep.to_fn (hm.maps.ap hz)
  have hleft := ho.scalar hp' hφ
  rw [← (mmaps_scalarOp hφ).mul_ap hm hz, scalarOp_mul_scalarOp (hφ.mono_exponent le_top) hg]
    at hleft
  have e := hleft.ae_eq (hi.scalar (fun p => by rw [hp' p, hp p]) hb)
  apply ho.congr (fun p => by rw [hp p, hi.per p])
  filter_upwards [ae_mono cylVol_le e] with p he
  rw [mul_smul] at he
  exact smul_right_injective _ (norm_pos_iff.mp ((n p).symm ▸ by positivity)) he

theorem product [BaseAPI] [LocalGeoAPI] [LocalSobAPI] [RoughAPI]
    [ConCore.Transport] [ConCore.Estimates] : ConCore.Product where
  omb_mulY := omb
  mmaps_mulY := maps
  mulY_rep := by
    intro _ I J _ _ y z hy i hz
    filter_upwards [hy.l2, maps (J := J) hy i, hz] with t hy hm hz
    have h := CRep.to_fn hy
    exact scalar_rep (fun p => by rw [h.per p]) (h.memLp.eval i) hm hz

/-! ## Embedding -/

abbrev both := latW * lastW
def embedCost := wnorm both⁻¹ 1

section
variable [Period] [BaseAPI] [LocalSobAPI] [LocalGeoAPI]

def core (s : Patch) := {p | s.valid p ∧ ‖s.focus p‖ < 1/6}

theorem embed_local (s : Patch) (he : CubeCut (extendedCut s))
    {x : CField I} (hx : Fits 1 x) {r : ℝ}
    (h : Ball both.fiber (s.pull (extendedCut s) x) r)
    {p} (hp : p ∈ core s) :
    ContinuousAt (toFn x) p ∧ ‖toFn x p‖ ≤ embedCost * r := by
  let d := extendedCut s
  let u := s.pull d x
  have hu : Summable u :=
    h.fits.summable (show Fits (both⁻¹).fiber 1 from fits_fiber_iff.mpr fun _ => loss_fits)
  have hs : TorRep u (vsynth u) :=
    ⟨tper_vsynth _, memLp_tvol (continuous_vsynth hu) _, vanalyze_vsynth' hu⟩
  have hc {q} (hq : q ∈ core s) : ContinuousAt s.focus q :=
    (s.cdAt_focus hq.1 (hq.2.le.trans (by norm_num))).continuousAt
  have ho : IsOpen (core s) := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    exact inter_mem (s.isOpen_valid.mem_nhds hq.1) ((hc hq).norm (gt_mem_nhds hq.2))
  have hi := CRep.to_fn hx
  have heq := (s.rep_push he (s.rep_pull he hi)).ae_eq (s.rep_push he hs)
  let G := vsynth u ∘ s.focus
  have heq' : ∀ᵐ q ∂volESU, q ∈ core s → toFn x q = G q := by
    filter_upwards [heq] with q e hq
    have hpos := s.half_pos (s.focus q)
    have hpt : toFn x (s.pt (s.focus q)) = toFn x q := by
      rw [← hi.per.wrap, cdist_zero_iff.mp (s.pt_focus hq.1), hi.per.wrap]
    simp only [Patch.pushFn, ite_eq_left hq.1, Patch.pullFn,
      intoCube_eq (hq.2.trans (by norm_num)), extendedCut,
      meshCap_eq_one hq.2.le, one_mul, inv_mul_cancel₀ hpos.ne', one_smul, hpt] at e
    exact smul_right_injective _ (by positivity) e
  have cg {q} (hq : q ∈ core s) : ContinuousAt G q :=
    (continuous_vsynth hu).continuousAt.comp (hc hq)
  have eq {q} (hq : q ∈ core s) : toFn x q = G q :=
    hi.toFn_local ho hq heq' (cg hq)
  refine ⟨(cg hp).congr ((eventually_mem_set.mpr (ho.mem_nhds hp)).mono fun q hq => (eq hq).symm), ?_⟩
  rw [eq hp]
  have hr := mul_nonneg (wnorm_nonneg both⁻¹ 1) h.nonneg
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (h.pr i).synth_le loss_fits.self _

end

theorem embedding [BaseAPI] [LocalGeoAPI] [LocalSobAPI] [RoughAPI] [ConCore.Transport] :
    ConCore.Embedding where
  cont_sup := by
    intro _ I _ b A x hx hd
    have main (p : Hy ESU) : Ev (ContinuousAt (toFn x) p) ∧ ‖toFn x p‖ ≲[b] A := by
      have cov : Ev (∃ s : Patch, p ∈ core s) := .of_forall (by
        intro
        obtain ⟨j,hj,hf⟩ := Patch.cover_mesh p
        exact ⟨_, hj, hf.trans_lt (by norm_num)⟩)
      obtain ⟨s, hp⟩ := ev_exists.mp cov
      have he := bump_extended s b
      have h := bilateral hx hd s he
      let r : Hy ℝ := embedCost * wnorm both.fiber (s.pull (extendedCut s) x)
      have q : Ev (ContinuousAt (toFn x) p ∧ ‖toFn x p‖ ≤ r) := by
        filter_upwards [hp, he.cubeCut, hx.ball.fits, h.fits] with t hp he hf hn
          using embed_local s he hf hn.self hp
      have qr : Ev (‖toFn x p‖ ≤ r) := q.mono And.right
      refine ⟨q.mono And.left, ?_⟩
      unfold r at qr
      aprice [qr, h.norm]
    simp only [continuous_iff_continuousAt]
    exact ⟨ev_forall.mpr (fun p => (main p).1), fun p => (main p).2⟩

end ConProof
end

/-! ## Assembly -/

public theorem makeConAPI [BaseAPI] [RoughAPI] [DivisionAPI] [SeamAPI]
    [LocalGeoAPI] [LocalSobAPI] [LocalPWAPI] : ConAPI :=
  let estimates := ConProof.estimates
  let transport := ConProof.transport
  let product := ConProof.product
  { estimates, transport, product,
    interpolation := ConProof.interpolation
    interior := ConProof.interior
    embedding := ConProof.embedding
    productAction := ConProof.action
    widthAction := ConProof.width
    piecewise := ConProof.piecewise }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeConAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
