module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolTor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOXHat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughSylvester

/-!
# Crossing terms in temporal symbol calculus

On the patch torus, for the escape estimate (cf. ADS YEscape).
Symbol estimates controlled by **temporal** frequency. In addition to
the ordinary first-order calculus, we show the gain for crossing terms
at the wall — sharp jumps are allowed. We construct the test symbol
and study the resulting crossing term.

Navigation:

* Temporal left symbols: basic calculus (`Silk.product`)
* Slide: a Hadamard-type decomposition (`slide_gap`)
* Curtains: exact identities (`Curtain.comm_left`)
* Operator order and principal calculus (`Elev`, `Lead`)
* Crossing: the unbounded Sylvester inversion and wall commutator (`Silk.cross`)
* Test symbol (`probe_spill`, `nick_fine`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RM.Matcalc FilterAll

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
# Temporal left symbols

Local torus model for the escape estimate (cf. ADS YEscape).
Momentum costs are measured *only in the temporal frequency*. This allows
even a small number of direct composition terms to give a gain at extreme
temporal frequencies, uniformly through the entire spatial range. In
particular we won't require symbols to extend smoothly across spatial infinity.

Symbol algebra as in RM.Caps.SymbolAlgebra.Basic (some proofs adapted).
Quantization and compositions below are more elementary than in the isotropic
calculus: we need residuals only in weighted operator norm.

* `Silk` algebra of temporal symbols.
* `Silk.of_iso` inclusion from isotropic, nonpositive orders.
* `Silk.omb` operator order.
* `Silk.product` product expansion to second-order error.
* `Slice.product` also for rougher *right* symbol.

All are uniform for an arbitrary budget, including the smallest.
-/

section

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {b c : Budget} {m n : ℝ}

def ρ (p : V 4) := br (p 0)

lemma one_le_ρ (p) : 1 ≤ ρ p := one_le_br _

lemma ρ_pos (p) : 0 < ρ p := br_pos _

lemma ρ_le (p) : ρ p ≤ brk p :=
  Real.sqrt_le_sqrt (add_le_add le_rfl <| Finset.single_le_sum
    (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))

lemma centered (x : Hy E) : AllJetAt b 1 (fun y => y - x) x := by
  simp only [sub_eq_neg_add]
  refine .comp_add_left (-x) (.id ?_)
  simp only [neg_add_cancel, norm_zero]
  exact .zero

lemma centered₀ : AllJetAt b 1 (fun y : E => y) 0 :=
  .id (by simp only [norm_zero]; exact .zero)

/-- Symbol class at temporal scale, real order. -/
structure Silk (b : Budget) (m : ℝ) (a : Hy (PS 4 → E)) : Prop where
  per : Ev (∀ p, TPer (fun x => a (x,p)))
  jet (x p : Hy (V 4)) : AllJetAt b (ρ p ^ m)
    (fun z : PS 4 => a (x + z.1, p + ρ p • z.2)) 0

namespace Silk

variable {a a' : Hy (PS 4 → E)} {d : Hy (PS 4 → F)}

lemma pull (h : Silk b m a)
    (u : Hy (F → PS 4)) {z : Hy F}
    (hx : AllJetAt b 1 (fun y => (u y).1 - (u z).1) z)
    (hp : AllJetAt b (ρ (u z).2) (fun y => (u y).2 - (u z).2) z) :
    AllJetAt b (ρ (u z).2 ^ m) (fun y => a (u y)) z := by
  have hq := hx.prodMk ((hp.const_smul (.refl (ρ (u z).2)⁻¹)).mono
    (.of_ev_eq (.of_forall (inv_mul_cancel₀ (ρ_pos _).ne'))))
  refine (hq.comp_left ((h.jet (u z).1 _).congr_point ?_)).congr ?_
  · refine .of_forall ?_
    simp only [sub_self, smul_zero]
    intro _; rfl
  · exact .of_forall (.of_forall fun y => by
      simp only [smul_smul, mul_inv_cancel₀ (ρ_pos _).ne', one_smul, add_sub_cancel,
        Prod.mk.eta])

lemma unscaled (h : Silk b m a) (z : Hy (PS 4)) :
    AllJetAt b (ρ z.2 ^ m) a z :=
  h.pull (fun y => y) (centered z).fst
    ((centered z).snd.mono (.of_le (.of_forall zero_le_one) (.of_forall (one_le_ρ _))))

lemma row (h : Silk b m a) (p : Hy (V 4)) : TorCoeff b (ρ p ^ m) (fun x => a (x,p)) :=
  ⟨h.per.mono (fun hi => hi p), fun x =>
    h.pull (fun y => (y,p)) (centered x) (by simp only [sub_self]; exact .zero)⟩

lemma val (h : Silk b m a) (z : Hy (PS 4)) : ‖a z‖ ≲[b] ρ z.2 ^ m :=
  (h.unscaled z).val

lemma cd (h : Silk b m a) (k : ℕ) : Ev (ContDiff ℝ k a) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun z => (h.unscaled z k).cd

lemma of_iso (h : TorSymbol b 1 m a) (hm : m ≤ 0) : Silk b m a := by
  refine ⟨h.per, fun x p => ?_⟩
  have hp : ‖p‖ ≲[b] brk p := by
    simpa only [Real.rpow_one, one_mul] using
      (TorSymbol.covector (b := b)).jet x p |>.val
  refine ((h.jet x p).pull (u := fun z : PS 4 => (x + z.1, p + ρ p • z.2))
    (.of_forall (by intro i; simp)) ?_ ?_).mono ?_
  · simpa only [add_sub_cancel_left] using (centered₀ (b := b) (E := PS 4)).fst
  · refine (.add (.const hp) ?_)
    simpa only [mul_one] using (centered₀ (b := b) (E := PS 4)).snd.const_smul
      (show ρ p ≲[b] brk p from
        .of_le (.of_forall (ρ_pos _).le) (.of_forall (ρ_le _)))
  · simp only [one_mul]
    exact .of_le (.of_forall (Real.rpow_nonneg (brk_pos _).le _))
      (.of_forall (Real.rpow_le_rpow_of_nonpos (ρ_pos _) (ρ_le _) hm))

lemma mono_budget (h : Silk b m a) (hb : b ≤ c) : Silk c m a :=
  ⟨h.per, fun x p => (h.jet x p).mono_budget hb⟩

lemma of_le (h : Silk b m a) (hm : m ≤ n) : Silk b n a :=
  ⟨h.per, fun x p => (h.jet x p).mono <|
    .of_le (.of_forall (Real.rpow_nonneg (ρ_pos _).le _))
      (.of_forall (Real.rpow_le_rpow_of_exponent_le (one_le_ρ _) hm))⟩

lemma congr (h : Silk b m a) (e : Ev (a' = a)) : Silk b m a' := by
  refine ⟨?_, fun x p => (h.jet x p).congr (e.mono fun he => by rw [he])⟩
  filter_upwards [e, h.per] with i he hp
  rw [he]; exact hp

lemma const {v : Hy E} (h : ‖v‖ ≲[b] 1) : Silk b 0 (fun _ => v) :=
  of_iso (.const h) le_rfl

lemma fixed (v : E) : Silk b 0 (fun _ => v) :=
  const (.const _)

lemma posOnly {f : Hy (V 4 → E)} (h : TorCoeff b 1 f) : Silk b 0 (fun z => f z.1) :=
  of_iso (.posOnly h.per h.jet) le_rfl

lemma zero : Silk b m (fun _ => (0 : E)) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ _ => .zero⟩

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
private lemma per₂ (ha : Silk b m a) (hd : Silk b n d) (L : E → F → G) :
    Ev (∀ p, TPer (fun x => L (a (x,p)) (d (x,p)))) := by
  filter_upwards [ha.per, hd.per] with i ha hd
  exact fun p x k => congrArg₂ L (ha p x k) (hd p x k)

lemma add (ha : Silk b m a) (hd : Silk b m a') : Silk b m (fun z => a z + a' z) :=
  ⟨ha.per₂ hd _, fun x p => (ha.jet x p).add (hd.jet x p)⟩

lemma sub (ha : Silk b m a) (hd : Silk b m a') : Silk b m (fun z => a z - a' z) :=
  ⟨ha.per₂ hd _, fun x p => (ha.jet x p).sub (hd.jet x p)⟩

lemma sum {ι : Type} {s : Finset ι} {a : Hy (ι → PS 4 → E)}
    (h : ∀ i ∈ s, Silk b m (a i)) : Silk b m (fun z => ∑ i ∈ s, a i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

lemma map (L : E →L[ℝ] F) (h : Silk b m a) : Silk b m (fun z => L (a z)) :=
  ⟨h.per.mono fun hi p x k => congrArg L (hi p x k), fun x p => (h.jet x p).map L⟩

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (ha : Silk b m a) (hd : Silk b n d) :
    Silk b (m + n) (fun z => L (a z) (d z)) :=
  ⟨ha.per₂ hd (fun x y => L x y),
    fun x p => ((ha.jet x p).bilinear L (hd.jet x p)).mono
      (.of_ev_eq (.of_forall (Real.rpow_add (ρ_pos _) m n).symm))⟩

lemma mul [HMul E F G] [BracketMul E F G] (ha : Silk b m a) (hd : Silk b n d) :
    Silk b (m + n) (fun z => a z * d z) := by
  obtain ⟨L, hL⟩ := BracketMul.bilinear (E := E) (F := F) (G := G)
  simpa only [hL] using ha.bilinear L hd

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
  [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]

lemma smul {a : Hy (PS 4 → R)} (ha : Silk b m a) (hd : Silk b n d) :
    Silk b (m + n) (fun z => a z • d z) :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ R) hd

lemma const_smul (r : R) (hd : Silk b n d) : Silk b n (fun z => r • d z) :=
  hd.map (ContinuousLinearMap.lsmul ℝ R r)

private theorem per_deriv (h : Silk b m a) (v : PS 4) :
    Ev (∀ p, TPer (fun x => fderiv ℝ a (x, p) v)) := by
  filter_upwards [h.per] with i hi
  intro p x k
  have e : (fun z => a (z + (grid k, 0))) = a := by
    funext ⟨y, q⟩
    change a (y + grid k, q + 0) = a (y, q)
    rw [add_zero]
    exact hi q y k
  dsimp only
  rw [show (x + grid k, p) = (x, p) + (grid k, 0) from
    Prod.ext rfl (add_zero p).symm, ← fderiv_comp_add_right, e]

private lemma dscaled (h : Silk b m a) (x p : Hy (V 4)) (v : PS 4) :
    AllJetAt b (ρ p ^ m)
      (fun z : PS 4 => fderiv ℝ a (x + z.1, p + ρ p • z.2) (v.1, ρ p • v.2)) 0 := by
  refine (((h.jet x p).fderiv.clm_apply_const (.const ‖v‖)).mono
    (.of_ev_eq (.of_forall (one_mul _)))).congr ?_
  refine (h.cd 1).mono fun hi => .of_forall fun z => ?_
  let L : PS 4 →L[ℝ] PS 4 := (ContinuousLinearMap.fst ..).prod
    (ρ p • ContinuousLinearMap.snd ..)
  let f := fun w => (x, p) + L w
  change fderiv ℝ a (f z) (L v) = fderiv ℝ (a ∘ f) z v
  have hf : HasFDerivAt f L z := L.hasFDerivAt.const_add _
  rw [((hi.differentiable (by simp) (f z)).hasFDerivAt.comp z hf).fderiv]
  rfl

protected lemma px (h : Silk b m a) (i : Fin 4) : Silk b m (px i a) := by
  refine ⟨h.per_deriv _, fun x p => ?_⟩
  simpa only [smul_zero] using! h.dscaled x p (Pi.single i 1, 0)

protected lemma pξ (h : Silk b m a) (i : Fin 4) : Silk b (m - 1) (pξ i a) := by
  refine ⟨h.per_deriv _, fun x p => ?_⟩
  refine (((h.dscaled x p (0, Pi.single i 1)).const_smul (.refl (ρ p)⁻¹)).mono ?_).congr ?_
  · refine .of_ev_eq (.of_forall ?_)
    intro _
    rw [Real.rpow_sub (ρ_pos _), Real.rpow_one, div_eq_mul_inv, mul_comm]
  · refine .of_forall (.of_forall fun z => ?_)
    have he : ((0 : V 4), ρ p • Pi.single i 1) = ρ p • ((0 : V 4), Pi.single i 1) :=
      Prod.ext (smul_zero _).symm rfl
    dsimp only
    rw [he, map_smul, inv_smul_smul₀ (ρ_pos _).ne']
    rfl

lemma time : Silk b 1 (fun z => z.2 0) := by
  refine ⟨.of_forall (fun _ _ _ => rfl), fun _ p => ?_⟩
  simp only [Real.rpow_one, Pi.add_apply, Pi.smul_apply]
  refine .add (.const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (abs_le_br _)))) ?_
  simpa only [mul_one] using
    ((centered₀ (b := b) (E := PS 4)).snd.apply 0).const_smul (.refl (ρ p))

lemma timeBr : Silk b 1 (fun z => ρ z.2) := by
  have sq : Silk b 2 (fun z => 1 + z.2 0 ^ 2) := by
    rw [show (2:ℝ) = 1 + 1 from (one_add_one_eq_two).symm]
    simp only [sq]
    exact ((fixed _).of_le (by norm_num)).add (time.mul time)
  refine ⟨.of_forall (fun _ _ _ => rfl), fun x p k => ?_⟩
  refine (JPrice.sqrt (sq.jet x p k) ?_).mono (.of_ev_eq (.of_forall ?_))
  · simp only [Prod.snd_zero, smul_zero, add_zero, Real.rpow_two, ρ, br_sq]
    exact ⟨.of_forall (by intro _; positivity), .rfl⟩
  · intro _
    rw [Real.rpow_one, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (ρ_pos _).le]

lemma freeze (h : Silk b m a) (y : Hy (V 4)) :
    Silk b m (fun z => a (y,z.2)) :=
  ⟨.of_forall (fun _ _ _ => rfl), fun _ p =>
    by
      have hd := h.jet y p
      refine ((AllJetAt.zero.prodMk (centered₀ (b := b) (E := PS 4)).snd).comp_left hd).congr
        (.of_forall (.of_forall fun _ => by simp only [add_zero]))⟩

end Silk

/-! ## Quantization bounds -/

abbrev Modes (I : Type) := Λ 4 × I
abbrev TM (I J : Type) := MatOp (Modes I) (Modes J)

/-- Estimates just through `k` position derivatives (for a rough right factor).
Also ask C¹, to use `px`. -/
structure Slice (b : Budget) (n : ℝ) (k : ℕ) (a : Hy (PS 4 → E)) : Prop where
  cd : Ev (ContDiff ℝ 1 a)
  per : Ev (∀ p, TPer (fun x => a (x,p)))
  jet (x p : Hy (V 4)) : JetAt b k (ρ p ^ n) (fun y => a (y,p)) x

lemma Silk.slice {a : Hy (PS 4 → E)} (h : Silk b n a) (k : ℕ) : Slice b n k a :=
  ⟨by simpa using h.cd 1, h.per, fun x p => (h.row p).jet x k⟩

variable {I J K : Type} {k : ℕ}

private def Decay (b : Budget) (m d : ℝ) (T : Hy (TM I J)) :=
  ∀ (j : Hy (Modes J)) (i : Hy (Modes I)),
    ‖T.get j i‖ ≲[b] ρ (freq i.1) ^ m * sob d (j.1 - i.1)

variable [Fintype I] [Fintype J] [Fintype K]

private lemma peetre (p q : Hy (V 4)) (D : Hy ℝ) (h : Ev (ρ (p-q) ≤ D)) (m : ℝ) :
    ρ p ^ m ≲[b] D ^ |m| * ρ q ^ m := by
  have co : (2:ℝ) ^ |m| ≲[b] 1 := .const _
  refine Budget.Bound.trans (y := 2 ^ |m| * (D ^ |m| * ρ q ^ m))
    (.of_le (.of_forall (Real.rpow_nonneg (ρ_pos _).le _)) ?_) ?_
  · filter_upwards [h] with _ hp
    have hpq : ρ p ^ m ≤ (2 * ρ (p-q)) ^ |m| * ρ q ^ m := by
      simpa [ρ, br, brk] using
        brk_rpow_le (fun _ : Unit => p 0) (fun _ => q 0) m
    refine hpq.trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (ρ_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (ρ_pos _).le hp (abs_nonneg _))
      (Real.rpow_nonneg (ρ_pos _).le _)) (by positivity)
  · simpa only [one_mul] using co.mul (Budget.Bound.refl (D ^ |m| * ρ q ^ m))

private lemma Decay.omb {d : ℝ} {T : Hy (TM I J)}
    (h : Decay b m d T) (s : ℝ) (hs : |s| + d < -4) :
    OMB b (torTemp (s+m)) (torTemp s) T 1 := by
  refine RTestBd.bd (.of_schur (oSchur_sob_shift (by simpa using hs)) ?_) ?_
  · intro j i
    simp only [MatOp.mat_run, div_eq_mul_inv]
    change ρ (freq j.1) ^ s * ‖T.get j i‖ * (ρ (freq i.1) ^ (s+m))⁻¹ ≲[b] _
    refine .trans (.mul (.mul (peetre _ (freq i.1) (brk (freq (j.1-i.1))) ?_ s)
      (h j i)) .rfl) ?_
    · simp only [freq_sub]
      exact .of_forall (ρ_le _)
    · refine .of_ev_eq (.of_forall ?_)
      intro _
      simp only [sob_apply]
      rw [mul_comm (ρ _ ^ m), mul_mul_mul_comm, ← Real.rpow_add (ρ_pos _),
        ← Real.rpow_add (brk_pos _), mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (ρ_pos _) _).ne', mul_one]
  · simp only [MatOp.run_eq]
    refine .of_forall ?_
    intro _
    exact byRows_liftK _

-- As in Exterior.J.Sys.Table `ev_const_of_finite`.

lemma ev_choice {D : Type} [Finite D] (x : Hy D) : ∃ d, Ev (x = d) := by
  by_contra! hn
  have h : Ev (∀ d, x ≠ d) := eventually_all.mpr fun d => ev_not.mpr (hn d)
  obtain ⟨_,g⟩ := h.exists_point
  exact g _ rfl

private lemma row_decay {A : Hy ℝ} {a : Hy (V 4 → Matrix J I ℂ)}
    (hp : Ev (TPer a)) (h : ∀ x : Hy (V 4), JetAt b k A a x)
    (i : Hy I) (j : Hy J) (l : Hy (Λ 4)) :
    ‖analyze (fun x => a x j i) l‖ ≲[b] A * sob (-k : ℝ) l := by
  have hj (x : Hy (V 4)) : JetAt b k A (fun y => a y j i) x := by
    obtain ⟨j', hj⟩ := ev_choice j
    obtain ⟨i', hi⟩ := ev_choice i
    refine (((h x).apply j').apply i').congr ?_
    filter_upwards [hj, hi] with _ ej ei
    rw [ej, ei]
  have pp : Ev (TPer (fun x => a x j i)) :=
    hp.mono fun ht x k => congrArg (fun M : Matrix J I ℂ => M j i) (ht x k)
  have hz := RBall.coord (GBound.tor_of_jet pp hj).tor_analyze l
  refine .trans ?_ (hz.mul .rfl)
  refine .of_ev_eq (.of_forall ?_)
  intro _
  rw [mul_right_comm, sob_apply, sob_apply, ← Real.rpow_add (brk_pos _),
    add_neg_cancel, Real.rpow_zero, one_mul]

private lemma Slice.decay {a : Hy (MSym 4 I J)} (h : Slice b m k a) :
    Decay b m (-k) (torLeft a) := by
  intro j i
  simp only [torLeft_get]
  exact row_decay (h.per.mono fun hi => hi (freq i.1))
    (fun x => h.jet x (freq i.1)) _ _ _

lemma Slice.omb {a : Hy (MSym 4 I J)} (h : Slice b m k a) (s : ℝ) (hs : |s| + 4 < k) :
    OMB b (torTemp (s+m)) (torTemp s) (torLeft a) 1 :=
  h.decay.omb s (by linarith)

lemma Silk.omb {a : Hy (MSym 4 I J)} (h : Silk b m a) (s : ℝ) :
    OMB b (torTemp (s+m)) (torTemp s) (torLeft a) 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|s| + 4)
  exact (h.slice k).omb s hk

/-! ## Product estimate

In the column with input frequency `p`, Taylor-expand the left
symbol in momentum at `p`. More precisely we do this after taking
each Fourier coefficient. -/

private lemma seg_bound {f d : Hy (ℝ → E)} {A t : Hy ℝ}
    (hd : Ev (∀ s, HasDerivAt f (d s) s))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc 0 1) → ‖d s‖ ≲[b] A)
    (ht : Ev (t ∈ Set.Icc 0 1)) : ‖f t - f 0‖ ≲[b] A := by
  obtain ⟨C,hC,hp,hb⟩ :=
    b.uniform (fun s => s ∈ Set.Icc 0 1) (fun s => ‖d s‖) (fun _ => A) h
  refine ⟨C,hC,hp,?_⟩
  filter_upwards [hd,hp,hb,ht] with _ hd hp hb ht
  simp only [abs_norm] at hb ⊢
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr zero_le_one) ht).trans ?_
  rw [sub_zero, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_right (by positivity) ht.2

private lemma norm_finite_sum {ι : Type} {s : Finset ι} {v : Hy (ι → ℂ)} {A : Hy ℝ}
    (h : ∀ i, ‖v i‖ ≲[b] A) : ‖∑ i ∈ s, v i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      ((h i).add ih)

private def hat (a : MSym 4 I J) (p : V 4) (l : Λ 4) (j : J) (i : I) :=
  analyze (fun x => a (x,p) j i) l

private lemma hat_deriv {a : MSym 4 I J} (ha : ContDiff ℝ 1 a)
    (p d : V 4) (l : Λ 4) (j : J) (i : I) (t : ℝ) :
    HasDerivAt (fun s => hat a (p + s • d) l j i)
      (∑ r, d r • hat (pξ r a) (p + t • d) l j i) t := by
  let A (s : ℝ) (x) := a (x, p + s • d) j i
  let B (s : ℝ) (x : V 4) := fderiv ℝ a (x, p + s • d) (0,d) j i
  have hc : Continuous (fun z : ℝ × V 4 => (z.2, p + z.1 • d)) :=
    continuous_snd.prodMk (continuous_const.add (continuous_fst.smul continuous_const))
  have hA : Continuous (Function.uncurry A) :=
    ((continuous_pi_iff.mp <| (continuous_pi_iff.mp (ha.continuous.comp hc)) j) i)
  have hB : Continuous (Function.uncurry B) :=
    ((continuous_pi_iff.mp <| (continuous_pi_iff.mp
      (((ha.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const)) j) i)
  have hd (s : ℝ) (x : V 4) : HasDerivAt (fun s => A s x) (B s x) s := by
    have h : HasDerivAt (fun s : ℝ => (x,p + s • d)) (0,d) s := by
      simpa using (hasDerivAt_const s x).prodMk
        (((hasDerivAt_id' s).smul_const d).const_add p)
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp
      ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h) j) i
  have hg := analyze_param_deriv isPreconnected_univ hA.continuousOn hB.continuousOn
    (fun s _ x => (hd s x).hasDerivWithinAt) (Set.mem_univ t) l
  rw [hasDerivWithinAt_univ] at hg
  have e : B t = ∑ r, (d r : ℂ) • (fun x => pξ r a (x,p + t • d) j i) := by
    funext x
    dsimp only [B]
    rw [fderiv_phase]
    simp [Matrix.sum_apply]
  rw [e, map_sum, Finset.sum_apply] at hg
  simp only [map_smul, Pi.smul_apply] at hg
  simp only [Complex.coe_smul] at hg
  exact hg

private lemma hat_taylor {a : Hy (MSym 4 I J)} (h : Silk b m a)
    (p d : Hy (V 4)) (l : Hy (Λ 4)) (j : Hy J) (i : Hy I) (k : ℕ) :
    ‖hat a (p+d) l j i - hat a p l j i - ∑ r, d r • hat (pξ r a) p l j i‖ ≲[b]
      ρ p ^ (m-2) * brk d ^ (|m-2| + 2 : ℝ) * sob (-k : ℝ) l := by
  let H : Hy (MSym 4 I J → ℝ → ℂ) :=
    fun g t => hat g (p + t • d) l j i
  let D : Hy (MSym 4 I J → ℝ → ℂ) := fun g t => ∑ r, d r • H (pξ r g) t
  let C : Hy ℝ := brk d ^ |m-2| * ρ p ^ (m-2) * sob (-k : ℝ) l
  have hd {g : Hy (MSym 4 I J)} {r} (hg : Silk b r g) :
      Ev (∀ t, HasDerivAt (H g) (D g t) t) :=
    (hg.cd 1).mono fun hi t => hat_deriv (by simpa using hi) _ _ _ _ _ _
  have hw (r) : ‖d r‖ ≲[b] brk d := .of_le (.of_forall (norm_nonneg _))
    (.of_forall (abs_le_brk _ _))
  have hs (r u) (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) :
      ‖H (pξ u (pξ r a)) t‖ ≲[b] C := by
    have hg : Silk b (m-2) (pξ u (pξ r a)) := by
      rw [show m-2=m-1-1 by ring]; exact (h.pξ r).pξ u
    have hr := hg.row (p + t • d)
    refine .trans (row_decay hr.per (fun x => hr.jet x k) i j l) <|
      .mul (peetre (p + t • d) p (brk d) ?_ _) .rfl
    filter_upwards [ht] with _ ht
    rw [add_sub_cancel_left]
    refine (ρ_le _).trans ?_
    simpa only [one_mul] using brk_smul_le le_rfl
      (show |t| ≤ 1 from (abs_of_nonneg ht.1).symm ▸ ht.2) d
  have hf (r) (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) :
      ‖H (pξ r a) t - H (pξ r a) 0‖ ≲[b] brk d * C := by
    refine seg_bound (hd (h.pξ r)) (fun s hs' => norm_finite_sum fun u => ?_) ht
    simpa only [norm_smul] using (hw u).mul (hs r u s hs')
  let f : Hy (ℝ → ℂ) := fun t => H a t - t • D a 0
  have hg : ‖f 1 - f 0‖ ≲[b] brk d * (brk d * C) := by
    refine seg_bound (d := fun t => D a t - D a 0) ?_ ?_
      (.of_forall (Set.right_mem_Icc.mpr zero_le_one))
    · exact (hd h).mono fun hi t => (hi t).sub (by
        simpa using (hasDerivAt_id' t).smul_const (D a 0))
    · intro t ht
      simp only [D, ← Finset.sum_sub_distrib, ← smul_sub]
      exact norm_finite_sum fun r => by
        simpa only [norm_smul] using (hw r).mul (hf r t ht)
  simp only [f, D, H, one_smul, zero_smul, add_zero, sub_zero] at hg
  refine .trans (.of_ev_eq (.of_forall (congrArg _ (sub_right_comm ..))))
    (hg.trans (.of_ev_eq (.of_forall ?_)))
  intro _
  rw [Real.rpow_add (brk_pos _), Real.rpow_two]
  unfold C; ring

/-- First correction to a left symbol product. -/
def first (a : MSym 4 J K) (g : MSym 4 I J) : MSym 4 I K :=
  (-Complex.I) • ∑ r, (fun z => pξ r a z * px r g z)

def prodErr (a : MSym 4 J K) (g : MSym 4 I J) : TM I K :=
  torLeft a ⊚ torLeft g - torLeft (fun z => a z * g z) - torLeft (first a g)

/-- Columns computed with the linear extension `hsum` of summation. -/
lemma mul_get {R S T : Type} (A : MatOp S T) (B : MatOp R S) (t r) :
    (A ⊚ B).get t r = hsum (fun s => A.get t s * B.get s r) := by
  rw [MatOp.mul_get, MatOp.run_eq, liftK, liftWith_apply]
  rfl

section

variable [LocalSobAPI]
variable {a : MSym 4 J K} {g : MSym 4 I J}

private lemma prod_get {l} (ha : SymCD k a) (hg : SymCD l g) (j i) :
    (torLeft (fun z => a z * g z)).get j i =
      hsum (fun l => hat a (freq i.1) (j.1-l.1) j.2 l.2 * (torLeft g).get l i) := by
  let f := fun x => a (x,freq i.1)
  have hm : MeasureTheory.MemLp f ⊤ tvol :=
    memLp_tvol (ha.continuous.comp (continuous_id.prodMk continuous_const)) ⊤
  calc
    _ = (torLeft (fun z => f z.1 * g z)).get j i := by rw [torLeft_get, torLeft_get]
    _ = _ := by
      rw [← torMatrixOp_mul_torLeft (ha.per _) hm hg.per _, mul_get]
      · rfl
      · exact fun p => memLp_tvol
          (hg.continuous.comp (continuous_id.prodMk continuous_const)) _

-- Convolution identity in terms of the Taylor remainder in `hat_taylor`.

private lemma err_get (ha : SymCD 1 a) (hg : SymCD 1 g) (j i) :
    (prodErr a g).get j i =
      hsum (fun l : Modes J =>
        (hat a (freq l.1) (j.1-l.1) j.2 l.2 - hat a (freq i.1) (j.1-l.1) j.2 l.2 -
          ∑ r, freq (l.1-i.1) r • hat (pξ r a) (freq i.1) (j.1-l.1) j.2 l.2) *
          (torLeft g).get l i) := by
  have hp (r) (l : Modes J) :
      (torLeft (px r g)).get l i =
      (Complex.I * freq (l.1-i.1) r) * (torLeft g).get l i := by
    rw [torLeft_get, torLeft_get]
    exact congrArg (fun M : Matrix J I ℂ => M l.2 i.2)
      (xhat_px hg r (l.1-i.1) (freq i.1))
  have hr (r) := prod_get (ha.pξ r (l := 0) le_rfl) (hg.px r (l := 0) le_rfl) j i
  rw [prodErr, first, map_smul, map_sum, MatOp.sub_get, MatOp.sub_get, mul_get,
    prod_get ha hg, MatOp.smul_get, MatOp.sum_get]
  simp only [hr, hp, ← map_sum, ← map_smul, ← map_sub]
  congr 1
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  rw [torLeft_get, sub_mul, sub_mul, Finset.sum_mul, Finset.smul_sum]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [smul_eq_mul, Complex.real_smul]
  exact (show ∀ a c d : ℂ, -Complex.I * (a * (Complex.I * c * d)) = c * a * d by
    intro a c d
    linear_combination -a * c * d * Complex.I_sq) _ _ _

end

-- Bound an `hsum` by summability after gaining an ℓ¹ factor.

private lemma hsum_decay {A : Hy ℝ} (j : Hy (Λ 4)) {v : Hy (Modes I → ℂ)}
    (h : ∀ l : Hy (Modes I), ‖v l‖ ≲[b] A * sob (-6) (j-l.1)) : ‖hsum v‖ ≲[b] A := by
  cases isEmpty_or_nonempty I
  · refine .trans (.of_ev_eq (.of_forall ?_)) .zero
    intro _
    have hv : v = 0 := funext fun i => isEmptyElim i.2
    rw [hv, map_zero, norm_zero]
  obtain ⟨C,hC,hp,hb⟩ := b.uniform (fun _ => True) (fun l => ‖v l‖)
    (fun l => A * sob (-6) (j-l.1)) (fun l _ => h l)
  let D := ∑' i : Modes I, sob (-6) i.1
  suffices ‖hsum v‖ ≲[b] A * D from this.trans (by
    simpa only [mul_one] using (Budget.Bound.refl A).mul (.const D))
  refine ⟨C,hC,hp,?_⟩
  filter_upwards [hp,hb] with _ hp hb
  simp only [abs_norm, abs_mul] at hb ⊢
  have hs (p : Finset (Modes I)) : ∑ l ∈ p, ‖v l‖ ≤ C * (|A| * |D|) := by
    have q : ∑ l ∈ p, sob (-6) (j-l.1) ≤ |D| :=
      (sum_vsob_equiv_le (by norm_num) (Equiv.subLeft j) p).trans (le_abs_self D)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left q (abs_nonneg A)) hp.le)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => by
      simpa only [abs_of_nonneg ((sob (-6)).nonneg _)] using hb l trivial
  have hv := (summable_of_sum_le (fun _ => norm_nonneg _) hs).of_norm
  rw [hsum_eq hv]
  exact le_of_tendsto' (show Tendsto _ atTop _ from hv.hasSum.norm)
    (fun p => (norm_sum_le ..).trans (hs p))

variable [LocalSobAPI] {a : Hy (MSym 4 J K)} {g : Hy (MSym 4 I J)}

-- Left symbol is silky; we can always take its off-diagonal decay high
-- enough to also provide that ℓ¹ factor. So the amount of off-diagonal
-- decay retained by the error comes from the right symbol, paying only
-- for the power on `brk d` in `hat_taylor`.

private lemma decay_err (ha : Silk b m a) (hg : Slice b n k g) :
    Decay b (m+n-2) (|m-2| + 2 + -k) (prodErr a g) := by
  let d : ℝ := |m-2| + 2 + -k
  obtain ⟨r,hr⟩ := exists_nat_gt (|d| + 6)
  intro j i
  suffices ‖hsum (fun l : Modes J =>
      (hat a (freq l.1) (j.1-l.1) j.2 l.2 - hat a (freq i.1) (j.1-l.1) j.2 l.2 -
        ∑ r, freq (l.1-i.1) r • hat (pξ r a) (freq i.1) (j.1-l.1) j.2 l.2) *
        (torLeft g).get l i)‖ ≲[b] ρ (freq i.1) ^ (m+n-2) * sob d (j.1-i.1) by
    refine .trans (.of_ev_eq ?_) this
    filter_upwards [ha.per, ha.cd 1, hg.per, hg.cd] with _ pa ca pg cg
    rw [err_get ⟨pa,ca⟩ ⟨pg,by simpa using cg⟩]
  refine hsum_decay j.1 (fun l => ?_)
  simp only [norm_mul]
  refine .trans (.mul (.trans (.of_ev_eq ?_) (hat_taylor ha (freq i.1)
    (freq (l.1-i.1)) (j.1-l.1) j.2 l.2 r)) (hg.decay l i)) ?_
  · simp only [freq_sub, add_sub_cancel]
    exact .of_forall trivial
  suffices sob d (l.1-i.1) * sob (-r : ℝ) (j.1-l.1) ≲[b]
      sob d (j.1-i.1) * sob (-6) (j.1-l.1) by
    simp only [mul_assoc]
    refine .trans (.of_ev_eq (.of_forall ?_)) (.mul .rfl this)
    intro _
    unfold d
    simp only [sob_apply]
    rw [show m+n-2=m-2+n by ring, Real.rpow_add (ρ_pos _) (m-2) n,
      Real.rpow_add (brk_pos _) (|m-2| + 2)]
    exact (show ∀ a b c d e : ℝ, a*(b*(c*(d*e))) = a*d*(b*e*c) by intros; ring) _ _ _ _ _
  refine .trans (.mul (sob_peetre_budget _ _ (j.1-i.1)) .rfl) ?_
  suffices sob (|d| + -r) (j.1-l.1) ≲[b] sob (-6) (j.1-l.1) by
    refine .trans (.of_ev_eq (.of_forall ?_)) (.mul .rfl this)
    intro _
    simp only [sob_apply]
    rw [sub_sub_sub_cancel_right, ← neg_sub j.1 l.1, freq_neg, brk_neg,
      Real.rpow_add (brk_pos _) |d|]
    rw [mul_comm (_ ^ |d|), mul_assoc]
  exact .of_le (.of_forall ((sob _).nonneg _)) (.of_forall (sob_mono (by linarith) _))

lemma Slice.product (ha : Silk b m a) (hg : Slice b n k g)
    (s : ℝ) (hs : |s| + |m-2| + 6 < k) :
    OMB b (torTemp (s+(m+n-2))) (torTemp s) (prodErr a g) 1 :=
  (decay_err ha hg).omb s (by linarith)

lemma Silk.product (ha : Silk b m a) (hg : Silk b n g) (s : ℝ) :
    OMB b (torTemp (s+(m+n-2))) (torTemp s) (prodErr a g) 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|s| + |m-2| + 6)
  exact (hg.slice k).product ha s hk

omit [LocalSobAPI] in
protected lemma Silk.first (ha : Silk b m a) (hg : Silk b n g) :
    Silk b (m+n-1) (first a g) := by
  rw [show m+n-1=m-1+n by ring]
  change Silk b _ (fun z => (-Complex.I) • ((∑ r, fun x => pξ r a x * px r g x) z))
  refine Silk.const_smul (-Complex.I) ((Silk.sum (s := Finset.univ)
    (a := fun r z => pξ r a z * px r g z) (fun r _ => (ha.pξ r).mul (hg.px r))).congr ?_)
  exact .of_forall (funext fun _ => Finset.sum_apply ..)

end

/-!
# Slide of a temporal symbol

For freezing a symbol at a point, and at the wall.
-/

section

open MeasureTheory

variable {E : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {m : ℝ}

/-- Slide position by a periodic vector. -/
def slide (v : V 4 → V 4) (a : PS 4 → E) (z : PS 4) :=
  a (z.1 - v z.1, z.2)

/-- Mean position derivative along the slide. -/
def rail (i : Fin 4) (v : V 4 → V 4) (a : PS 4 → E) (z : PS 4) :=
  ∫ t in Set.Icc (0:ℝ) 1, px i a (z.1 - t • v z.1, z.2)

section

variable [CompleteSpace E]

lemma rail_zero (v : V 4 → V 4) (a : PS 4 → E) (i) (z : PS 4) (h : v z.1 = 0) :
    rail i v a z = px i a z := by
  simp [rail, h]

lemma slide_gap (v : V 4 → V 4) {a : PS 4 → E} (ha : ContDiff ℝ 1 a)
    (z : PS 4) :
    a z - slide v a z = ∑ i, v z.1 i • rail i v a z := by
  let u : ℝ → PS 4 := fun t => (z.1 - t • v z.1,z.2)
  let d (i : Fin 4) (t : ℝ) := v z.1 i • px i a (u t)
  have hd (i) : Continuous (d i) :=
    continuous_const.smul (((ha.continuous_fderiv one_ne_zero).comp (by unfold u; fun_prop))
      |>.clm_apply continuous_const)
  have h (t) : HasDerivAt (fun t => -a (u t)) (∑ i, d i t) t := by
    have hu : HasDerivAt u (-(v z.1,0)) t := by
      rw [show u = (fun t => z - t • (v z.1,0)) by funext t; ext <;> simp [u]]
      simpa using! (hasDerivAt_const t z).sub
        ((hasDerivAt_id' t).smul_const (v z.1, (0 : V 4)))
    have e := (((ha.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hu).neg
    have ve : (v z.1, (0 : V 4)) =
        ∑ i, v z.1 i • (Pi.single i 1, (0 : V 4)) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [map_neg, neg_neg, ve, map_sum] at e
    simp only [map_smul] at e
    exact e
  have hi : IntervalIntegrable (fun t => ∑ i, d i t) volume 0 1 :=
    (continuous_finsetSum _ fun i _ => hd i).intervalIntegrable _ _
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) hi
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_finsetSum _ (fun i _ => (hd i).integrableOn_Icc)] at e
  simpa only [d, integral_smul, u, one_smul, zero_smul, sub_zero, Prod.mk.eta, neg_sub_neg]
    using! e.symm

end

variable {v : Hy (V 4 → V 4)} {a : Hy (PS 4 → E)}

protected lemma Silk.rail (ha : Silk b m a) (hv : TorCoeff b 1 v) (i : Fin 4) :
    Silk b m (rail i v a) := by
  refine ⟨?_, fun x p => ?_⟩
  · filter_upwards [hv.per, (ha.px i).per] with _ vp ap
    intro p x l
    simp only [Tail.rail, vp x l, add_sub_right_comm x (grid l), ap p _ l]
  · unfold Tail.rail
    refine (AllJetAt.setIntegral_compact (A := ρ p ^ m) (.of_forall (by intro; exact isCompact_Icc))
      (fun t ht => ?_)).mono ?_
    · let z : Hy (PS 4 × ℝ) := (0,t)
      have hz := centered (b := b) z
      have ht' : ‖t‖ ≲[b] 1 :=
        .of_le (.of_forall (norm_nonneg _))
          (ht.mono fun ht => by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
      have tj : AllJetAt b 1 (fun y => y.2) z := by
        simpa only [Prod.snd_sub, z, sub_add_cancel] using hz.snd.add (.const ht')
      have xj : AllJetAt b 1 (fun y => (x+y.1.1) - (x+z.1.1)) z := by
        simp only [add_sub_add_left_eq_sub]
        exact hz.fst.fst
      have vj : AllJetAt b 1 (fun y => y.2 • v (x+y.1.1)) z := by
        simpa only [mul_one] using tj.smul
          ((hv.jet _).comp_centered (f := fun y => x+y.1.1) xj)
      have xj' : AllJetAt b 1 (fun y =>
          (x+y.1.1 - y.2 • v (x+y.1.1)) - (x+z.1.1 - z.2 • v (x+z.1.1))) z := by
        simpa only [sub_sub_sub_comm] using xj.sub (vj.sub (.const vj.val))
      refine ((ha.px i).pull (fun y : PS 4 × ℝ =>
        (x+y.1.1 - y.2 • v (x+y.1.1), p+ρ p • y.1.2)) xj' ?_).mono ?_
      · simpa [z] using hz.fst.snd.const_smul (.refl (ρ p))
      · simp only [z, Prod.snd_zero, smul_zero, add_zero]
        exact .rfl
    · simpa using (show ρ p ^ m ≲[b] ρ p ^ m from .rfl)

end

/-!
# Half-space curtain on the patch torus

A curtain is a standard real multiplier depending only on normal
position (fourth coordinate). Exact operator identities for curtains.
This includes the sharp interface projector and the (smoothed-off)
normal coordinate function itself.
-/

section

open MeasureTheory

variable {I J : Type} {f g : V 4 → ℝ} {b : Budget}

/-- Real multiplier on the patch torus. -/
structure Screen (f : V 4 → ℝ) : Prop where
  per : TPer f
  mem : MemLp f ⊤ tvol

def view (f : V 4 → ℝ) : TM I I := torScalarOp (fun x => f x)

lemma view_get (f : V 4 → ℝ) (j i : Modes I) :
    (view f).get j i =
      analyze (fun x => f x) (j.1 - i.1) * unit i.2 j.2 := rfl

lemma view_sub (f g : V 4 → ℝ) :
    view (I := I) (f - g) = view f - view g := by
  ext j i
  simp only [view_get, Pi.sub_apply, Complex.ofReal_sub, MatOp.sub_get]
  exact (congrArg (· * _) (congrFun (map_sub analyze _ _) _)).trans (sub_mul ..)

lemma view_dag [LocalSobAPI] (f : V 4 → ℝ) :
    (view (I := I) f)† = view f := by
  unfold view
  simp only [dag_torScalarOp]
  congr 1
  funext x
  simp

lemma view_matrix [DecidableEq I] (f : V 4 → ℝ) :
    view (I := I) f = torMatrixOp (fun x => (f x : ℂ) • 1) := by
  rw [← torLeft_position]
  exact (torLeft_scalar (fun x => f x)).symm

lemma Screen.of_cont (hp : TPer f) (hc : Continuous f) :
    Screen f := ⟨hp, memLp_tvol hc _⟩

lemma Screen.one : Screen 1 := of_cont (fun _ _ => rfl) continuous_const

lemma Screen.sub (h : Screen f) (k : Screen g) : Screen (f - g) :=
  ⟨fun x p => congrArg₂ (· - ·) (h.per x p) (k.per x p), h.mem.sub k.mem⟩

lemma Screen.mul (h : Screen f) (k : Screen g) : Screen (f * g) :=
  ⟨fun x p => congrArg₂ (· * ·) (h.per x p) (k.per x p), h.mem.mul k.mem⟩

lemma Screen.matPer [DecidableEq I] (h : Screen f) :
    TPer (fun x => (f x : ℂ) • (1 : Matrix I I ℂ)) :=
  fun x k => by simp only [h.per x k]

variable [Fintype I]

lemma Screen.matMem [DecidableEq I] (h : Screen f) :
    MemLp (fun x => (f x : ℂ) • (1 : Matrix I I ℂ)) ⊤ tvol :=
  (h.mem.ofReal (K := ℂ)).smul (r := ⊤) (memLp_const (p := ⊤) (1 : Matrix I I ℂ))

variable [Fintype J]

section
variable [LocalSobAPI]

lemma view_one : view (I := I) 1 = 1 := by
  refine MatOp.ext_col fun i => ?_
  have hu := TorRep.rep_unit i
  simp only [view, Pi.one_apply, Complex.ofReal_one, MatOp.one_col]
  rw [← MatOp.ap_unit]
  rw [← (hu.scalar (g := fun _ => 1) (fun _ _ => rfl) continuous_const).vanalyze_eq]
  simp only [one_smul]
  exact hu.vanalyze_eq

lemma Screen.maps (h : Screen f) : MMaps 1 1 (view (I := I) f) := by
  classical
  rw [view_matrix]
  exact mmaps_torMatrixOp h.matPer h.matMem

lemma Screen.rep (h : Screen f) {u : FSeq 4 I} {r : V 4 → I → ℂ} (hu : TorRep u r) :
    TorRep ((view f) u) (fun x => (f x : ℂ) • r x) := by
  classical
  rw [view_matrix]
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using
    torMatrixOp_rep hu h.matPer h.matMem

lemma Screen.left (h : Screen f) {a : MSym 4 I J}
    (ap : ∀ p, TPer (fun x => a (x,p)))
    (am : ∀ p, MemLp (fun x => a (x,p)) ⊤ tvol) :
    view f ⊚ torLeft a = torLeft (fun z => f z.1 • a z) := by
  classical
  rw [view_matrix, torMatrixOp_mul_torLeft h.matPer h.matMem ap am]
  simp only [Matrix.smul_mul, Matrix.one_mul, Complex.coe_smul]

lemma Screen.prod (h : Screen f) (k : Screen g) :
    view (I := I) f ⊚ view g = view (f * g) := by
  classical
  rw [view_matrix g, view_matrix (f * g), ← torLeft_position, ← torLeft_position,
    h.left (fun _ => k.matPer) (fun _ => k.matMem)]
  simp only [Pi.mul_apply, Complex.ofReal_mul, mul_smul, Complex.coe_smul]

lemma Screen.comm (h : Screen f) (k : Screen g) :
    view (I := I) f ⊚ view g = view g ⊚ view f := by
  rw [h.prod k, k.prod h, mul_comm]

lemma Screen.right (h : Screen f) {a : V 4 → Matrix J I ℂ}
    (ap : TPer a) (am : MemLp a ⊤ tvol) :
    torMatrixOp a ⊚ view f = torLeft (fun z => f z.1 • a z.1) := by
  classical
  rw [view_matrix, ← torLeft_position (fun x => (f x : ℂ) • (1 : Matrix I I ℂ)),
    torMatrixOp_mul_torLeft ap am (fun _ => h.matPer) (fun _ => h.matMem)]
  simp only [Matrix.mul_smul, Matrix.mul_one, Complex.coe_smul]

end

structure Curtain (f : V 4 → ℝ) : Prop extends Screen f where
  same {x y : V 4} : x 3 = y 3 → f x = f y

namespace Curtain

lemma one : Curtain 1 := ⟨.one, fun _ => rfl⟩
lemma sub (h : Curtain f) (k : Curtain g) : Curtain (f - g) :=
  ⟨h.toScreen.sub k.toScreen, fun e => congrArg₂ (· - ·) (h.same e) (k.same e)⟩

omit [Fintype I] in
lemma support (h : Curtain f) {j i : Modes I} (hne : (view f).get j i ≠ 0)
    (k : Fin 4) (hk : k ≠ 3) : freq j.1 k = freq i.1 k := by
  by_contra hd
  let p := j.1 - i.1
  let a : V 4 := Pi.single k (Real.pi / freq p k)
  have pn : freq p k ≠ 0 := by rwa [freq_sub, Pi.sub_apply, sub_ne_zero]
  have ha : osc p a = -1 := by
    rw [osc, dotProduct_single, mul_div_cancel₀ _ pn, cis, mul_comm, Complex.exp_pi_mul_I]
  have hp : TPer (fun x => (f x : ℂ)) := fun x q => congrArg _ (h.per x q)
  have hh (x) : f (x+a) = f x := h.same (by simp [a, hk.symm])
  have e := hp.analyze_comp_add (h.mem.ofReal.integrable le_top) a p
  simp only [ha, hh] at e
  apply hne
  rw [view_get]
  apply mul_eq_zero_of_left
  change analyze _ p = _
  linear_combination e / 2

lemma comm_left [LocalSobAPI] (h : Curtain f) {a : MSym 4 I J}
    (ap : ∀ p, TPer (fun x => a (x,p)))
    (am : ∀ p, MemLp (fun x => a (x,p)) ⊤ tvol)
    (ha : ∀ x p q : V 4, (∀ i, i ≠ 3 → p i = q i) → a (x,p) = a (x,q)) :
    torLeft a ⊚ view f = view f ⊚ torLeft a := by
  rw [h.left ap am]
  ext j i
  calc
    _ = (torMatrixOp (fun x => a (x, freq i.1)) ⊚ view f).get j i := by
      rw [mul_get, mul_get, ← torLeft_position]
      apply congrArg
      funext k
      by_cases hk : (view f).get k i = 0
      · simp [hk]
      · simp only [torLeft_get, ha _ _ _ (h.support hk)]
    _ = _ := by rw [h.right (ap _) (am _), torLeft_get, torLeft_get]

omit [Fintype I] in
lemma comm_diag (h : Curtain f) (d : ℝ → ℂ) :
    let D := MatOp.diag (fun i : Modes I => d (freq i.1 0))
    D ⊚ view f = view f ⊚ D := by
  ext j i
  rw [MatOp.diag_mul_get, MatOp.mul_diag_get]
  by_cases hk : (view f).get j i = 0
  · simp [hk]
  · rw [h.support hk 0 (by decide), mul_comm]

end Curtain

def slab (i : Fin 4) (x : V 4) :=
  meshCap (intoCube x) * intoCube x i

/-- A coordinate, continued periodically. -/
def bar (i : Fin 4) (x : V 4) := slab i (fun _ => x i)

def negHalf (x : V 4) : ℝ := if bar 3 x < 0 then 1 else 0

lemma bar_eq [LocalGeoAPI] (i : Fin 4) {x : V 4} (hx : ‖x‖ ≤ 1/6) :
    bar i x = x i := by
  have hy : ‖(fun _ => x i : V 4)‖ ≤ 1/6 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ => (norm_le_pi_norm x i).trans hx
  rw [bar, slab, intoCube_eq (hy.trans_lt (by norm_num)), meshCap_eq_one hy, one_mul]

variable [LocalGeoAPI] [LocalSobAPI]

lemma coeff_bar (i) : TorCoeff b 1 (bar i) := by
  have hs : TorCoeff b 1 (slab i) := by
    have hh := Patch.torCoeff_of_local (bump_meshCap b) (B := 1) (f := fun x : V 4 => x i)
      fun _ hx => (AllJetAt.id (.of_le (.of_forall (norm_nonneg _))
        (hx.mono fun h => h.trans (by norm_num)))).apply i
    simp only [mul_one] at hh
    exact hh
  refine ⟨hs.per.mono fun h x k => h (fun _ => x i) (fun _ => k i), fun x => ?_⟩
  have hh := (Silk.posOnly hs).pull (fun y => ((fun _ => y i), 0)) (z := x)
    (.pi (fun _ => (centered x).apply i))
    (by simp only [sub_self]; exact .zero)
  simp only [Real.rpow_zero] at hh
  exact hh

lemma continuous_bar (i) : Continuous (bar i) :=
  ((coeff_bar (b := Budget.base) i).cd 1).exists.choose_spec.continuous

lemma screen_bar (i) : Screen (bar i) :=
  Screen.of_cont (coeff_bar (b := Budget.base) i).per.exists.choose_spec (continuous_bar i)

lemma curtain_bar : Curtain (bar 3) :=
  ⟨screen_bar _, fun h => by simp only [bar, h]⟩

lemma curtain_of_bar (g : ℝ → ℝ) (hg : Continuous g) :
    Curtain (fun x => g (bar 3 x)) :=
  ⟨.of_cont (fun x k => congrArg g (curtain_bar.per x k)) (hg.comp (continuous_bar _)),
    fun h => congrArg g (curtain_bar.same h)⟩

lemma curtain_half : Curtain negHalf := by
  refine ⟨⟨fun x k => by simp only [negHalf, curtain_bar.per x k], ?_⟩,
    fun h => by simp only [negHalf, curtain_bar.same h]⟩
  let s := {x | bar 3 x < 0}
  have h : negHalf = s.indicator (fun _ => 1) := by
    funext x
    simp [Set.indicator, negHalf, s]
  rw [h]
  exact (memLp_const _).indicator (measurableSet_lt (continuous_bar _).measurable
    measurable_const)

end

/-!
# Operator order on temporal Sobolev space

Arbitrary shifts. First-order principal calculus for temporal symbols.
-/

section

variable {I J K : Type} {b : Budget} {m n : ℝ}

lemma temp_apply (s) (i : Modes I) : torTemp s i = ρ (freq i.1) ^ s := rfl

lemma temp_add (s r) : torTemp (I := I) (s+r) = torTemp s * torTemp r :=
  Wt.ext <| funext fun _ => Real.rpow_add (ρ_pos _) _ _

lemma temp_zero : torTemp (I := I) 0 = 1 := Wt.ext <| funext fun _ => Real.rpow_zero _

lemma temp_neg (s) : torTemp (I := I) (-s) = (torTemp s)⁻¹ :=
  Wt.ext <| funext fun _ => Real.rpow_neg (ρ_pos _).le _

lemma temp_le (h : m ≤ n) : torTemp (I := I) m ≤ torTemp n :=
  fun _ => Real.rpow_le_rpow_of_exponent_le (one_le_ρ _) h

/-- Domain of rapidly decreasing vectors (in the temporal frequency). -/
def rapid (u : Hy (FSeq 4 I)) := ∀ s, Ev (Fits (torTemp s) u)

lemma test_rapid : TestDom (rapid (I := I)) := .iInter (fun _ => .wtDom _)

/-- Operator order. -/
def Elev (b : Budget) (m : ℝ) (T : Hy (TM I J)) :=
  ∀ s, OMB b (torTemp (s+m)) (torTemp s) T 1

namespace Elev

variable {T U : Hy (TM I J)} {S : Hy (TM J K)}

lemma congr (h : Elev b m T) (e : Ev (T = U)) : Elev b m U :=
  fun s => (h s).congr e

lemma mono_budget {c : Budget} (h : Elev b m T) (le : b ≤ c) : Elev c m T :=
  fun s => (h s).mono le

lemma of_le (h : Elev b m T) (le : m ≤ n) : Elev b n T :=
  fun s => (h s).wmono_ev (.of_forall (temp_le (by gcongr))) (.of_forall le_rfl)

lemma zero : Elev (I := I) (J := J) b m 0 := fun _ => .zero

lemma one : Elev (I := I) (J := I) b 0 1 := by
  intro s; rw [add_zero]; exact .one

lemma add (h : Elev b m T) (k : Elev b m U) : Elev b m (T + U) :=
  fun s => (h s).add (k s)

lemma sub (h : Elev b m T) (k : Elev b m U) : Elev b m (T - U) :=
  fun s => (h s).sub (k s)

lemma neg (h : Elev b m T) : Elev b m (-T) := fun s => (h s).neg

lemma mul (h : Elev b m S) (k : Elev b n T) : Elev b (m+n) (S ⊚ T) := by
  intro s
  simpa only [add_assoc, mul_one] using (h s).mul (k (s+m))

lemma dag (h : Elev b m T) : Elev b m (T†) := by
  intro s
  simpa only [show -(s+m)+m = -s by ring, temp_neg, inv_inv] using (h (-(s+m))).dag

lemma rapid_ap (h : Elev b m T) {u : Hy (FSeq 4 I)} (hu : rapid u) : rapid (T u) :=
  fun s => filter_all _ => (¡((h s).maps)).ap ¡(hu _)

lemma ready (h : Elev b m T) : Ready rapid rapid T where
  left := test_rapid
  right := test_rapid
  ap := h.rapid_ap
  adj := h.dag.rapid_ap
  law hu hv := by
    filter_upwards [(h 0).maps, hu (0+m), hv (-0)] with _ e x y
    exact e.law x (by rwa [← temp_neg])

end Elev

def height (s : ℝ) : TM I I := MatOp.weight (torTemp s)

lemma height_add (s r) : height (I := I) (s+r) = height s ⊚ height r := by
  rw [height, height, height, temp_add, MatOp.weight_mul_weight]

lemma height_zero : height (I := I) 0 = 1 := by
  rw [height, temp_zero, MatOp.weight_one]

lemma elev_height (s) : Elev b s (height (I := I) s) := by
  intro r
  rw [temp_add]
  exact RMB.weight _ _

lemma ready_height (s) : Ready rapid rapid (height (I := I) s) :=
  (elev_height (b := Budget.base) s).ready

lemma Curtain.comm_height {f} (h : Curtain f) (s) :
    height (I := I) s ⊚ view f = view f ⊚ height s :=
  h.comm_diag (fun t => (br t ^ s : ℝ))

lemma Curtain.elev [Fintype I] [LocalSobAPI] {f} (h : Curtain f) :
    Elev b 0 (view (I := I) f) := by
  intro s
  rw [add_zero]
  have k := (h.maps (I := I)).self
  have k' := k.change (w' := torTemp s) (z' := torTemp s) zero_le_one fun j i hi => by
    simp only [temp_apply, ρ, h.support hi 0 (by decide), one_mul, Wt.one_apply, le_refl]
  exact ⟨_, .of_forall k', .const _⟩

lemma Curtain.ready [Fintype I] [LocalSobAPI] {f} (h : Curtain f) :
    Ready rapid rapid (view (I := I) f) :=
  (h.elev (b := Budget.base)).ready

def leftMap : MSym 4 I J →ₗ[ℂ] TM I J where
  toFun := torLeft
  map_add' a g := by
    ext j i
    rw [MatOp.add_get, torLeft_get, torLeft_get, torLeft_get]
    exact congrFun (map_add analyze _ _) _
  map_smul' c a := by
    ext j i
    rw [MatOp.smul_get, torLeft_get, torLeft_get]
    exact congrFun (map_smul analyze c _) _

lemma left_add (a g : MSym 4 I J) :
    torLeft (a + g) = torLeft a + torLeft g := map_add leftMap a g
lemma left_sub (a g : MSym 4 I J) :
    torLeft (a - g) = torLeft a - torLeft g := map_sub leftMap a g
lemma left_smul (c : ℂ) (a : MSym 4 I J) :
    torLeft (c • a) = c • torLeft a := map_smul leftMap c a

variable [Fintype I] [Fintype J] [Fintype K]

lemma Silk.elev {a : Hy (MSym 4 I J)} (ha : Silk b m a) :
    Elev b m (torLeft a) := ha.omb

lemma Silk.ready {a : Hy (MSym 4 I J)} (ha : Silk b m a) :
    Ready rapid rapid (torLeft a) := ha.elev.ready

lemma Silk.prod_err [LocalSobAPI] {a : Hy (MSym 4 J K)} {g : Hy (MSym 4 I J)}
    (ha : Silk b m a) (hg : Silk b n g) :
    Elev b (m+n-2) (prodErr a g) :=
  ha.product hg

/-- A principal symbol exists with one-order-better operator error. -/
def Lead (b : Budget) (m : ℝ) (T : Hy (TM I J)) :=
  ∃ a : Hy (MSym 4 I J), Silk b m a ∧ Elev b (m-1) (T - torLeft a)

lemma Silk.lead {a : Hy (MSym 4 I J)} (ha : Silk b m a) :
    Lead b m (torLeft a) :=
  ⟨_, ha, by simp only [sub_self]; exact .zero⟩

lemma Lead.elev {T : Hy (TM I J)} (h : Lead b m T) : Elev b m T := by
  obtain ⟨a,ha,he⟩ := h
  simpa only [sub_add_cancel] using (he.of_le (by linarith : m-1 ≤ m)).add ha.elev

section
variable [LocalSobAPI] {a g : Hy (MSym 4 I I)}

lemma Silk.comm_err (ha : Silk b m a) (hg : Silk b n g)
    (e : Ev (∀ z, a z * g z = g z * a z)) :
    Elev b (m+n-2)
      (torLeft a ⊚ torLeft g - torLeft g ⊚ torLeft a - torLeft (first a g - first g a)) := by
  have h := hg.prod_err ha
  rw [add_comm n] at h
  refine ((ha.prod_err hg).sub h).congr ?_
  filter_upwards [e] with _ h
  unfold prodErr
  rw [left_sub, funext h]
  abel

lemma Silk.comm_lead (ha : Silk b m a) (hg : Silk b n g)
    (e : Ev (∀ z, a z * g z = g z * a z)) :
    Lead b (m+n-1) (torLeft a ⊚ torLeft g - torLeft g ⊚ torLeft a) := by
  have h := hg.first ha
  rw [add_comm n] at h
  exact ⟨first a g - first g a, (ha.first hg).sub h, (ha.comm_err hg e).of_le (by linarith)⟩

lemma Lead.comm_elev {T : Hy (TM I I)} (ht : Lead b n T) (ha : Silk b m a)
    (e : Ev (∀ z (M : Matrix I I ℂ), a z * M = M * a z)) :
    Elev b (m+n-1) (torLeft a ⊚ T - T ⊚ torLeft a) := by
  obtain ⟨g,hg,h⟩ := ht
  have h₁ := (ha.comm_lead hg (e.mono fun hz z => hz z _)).elev
  exact (h₁.add (((ha.elev.mul h).of_le (by linarith)).sub
    ((h.mul ha.elev).of_le (by linarith)))).congr (by matcalc)

end

section
variable [DecidableEq I]

def scalar (q : PS 4 → ℝ) : MSym 4 I I := fun z => q z • 1

lemma scalar_comm (q : PS 4 → ℝ) (z) (M : Matrix I I ℂ) :
    scalar q z * M = M * scalar q z := by
  simp [scalar]

omit [Fintype I] in
lemma scalar_view (f : V 4 → ℝ) :
    torLeft (scalar (I := I) (fun z => f z.1)) = view f := by
  simpa only [Complex.coe_smul] using! torLeft_scalar (I := I) (fun x => f x)

omit [Fintype I] [Fintype J] [DecidableEq I] in
lemma left_height (a : MSym 4 I J) (s) :
    torLeft a ⊚ height s = torLeft (fun z => (ρ z.2 ^ s : ℝ) • a z) := by
  simpa only [Complex.coe_smul] using! torLeft_mul_diag a (fun p => (ρ p ^ s : ℝ))

protected lemma Silk.scalar {q : Hy (PS 4 → ℝ)} (h : Silk b m q) :
    Silk b m (scalar (I := I) q) := by
  simpa only [add_zero] using! h.smul (Silk.fixed (1 : Matrix I I ℂ))

end

lemma elev_view {f : Hy (V 4 → ℝ)} (h : TorCoeff b 1 f) :
    Elev b 0 (view (I := I) f) := by
  classical
  simp only [← scalar_view]
  exact (Silk.posOnly h).scalar.elev

end

/-!
# Crossing the wall

For a temporal symbol operator `T` of order `m`, its commutator with
the half-space projector, multiplied on the left by normal position,
has order `m-1` (`Silk.cross`).

We use a positive operator D, product of absolute normal position
with the temporal weight of order one. With
V = [T,half-space], we want to show D V bounded with order m.
But the anticommutator
D V + V D is controlled: on this off-block-diagonal matrix, it
corresponds to commuting with the *signed* operator (W), a smooth
symbol operator of order one. With two iterations to spare (from
`Silk`), we can extract control of D V from Sylvester inversion.

The first half is that inversion step in the precise unbounded
matrix setting here, deduced by compression from the abstract RM
bounded version.
-/

section

section
variable {ι : Type}
open RM.MatOp hiding one_mul mul_one mul_add add_mul

private def Lift (w z : Wt ι) (A B : MatOp ι ι) :=
  ∀ (X : MatOp ι ι) (c : ℝ), MMaps w z X →
    MBd w z (sylvPair A B (sylvPair A B X)) c → MBd w z (A ⊚ X) c

-- Sandwiching by diagonal intertwiners L,R

private lemma Lift.restrict {w z v u : Wt ι} {A B C D X : MatOp ι ι}
    (h : Lift v u C D) {l r : Arr ι} (hl : MBd z u (diag l) 1) (hr : MBd v w (diag r) 1)
    (hA : diag l ⊚ A = C ⊚ diag l)
    (hB : B ⊚ diag r = diag r ⊚ D)
    {c : ℝ} (hx : MMaps w z X) (he : MBd w z (sylvPair A B (sylvPair A B X)) c) :
    MBd v u (diag l ⊚ (A ⊚ X) ⊚ diag r) c := by
  have left (Y) : diag l ⊚ (A ⊚ Y) ⊚ diag r = C ⊚ diag l ⊚ Y ⊚ diag r := by
    rw [mul_assoc_diag, ← diag_mul_assoc, hA, mul_diag_assoc]
  have inter (Y) :
      diag l ⊚ (sylvPair A B Y) ⊚ diag r = sylvPair C D (diag l ⊚ Y ⊚ diag r) := by
    unfold sylvPair
    rw [MatOp.add_mul, MatOp.mul_add, left, diag_mul_assoc, mul_assoc_diag, hB, mul_diag_assoc]
  rw [left]
  apply h _ _ (hl.maps.mul (hx.mul hr.maps))
  simpa only [mul_one, one_mul, inter] using hl.mul (he.mul hr)

private lemma Lift.weighted {A B : MatOp ι ι} (h : Lift 1 1 A B)
    (w z : Wt ι) (hA : weight z ⊚ A = A ⊚ weight z)
    (hB : B ⊚ weight w⁻¹ = weight w⁻¹ ⊚ B) :
    Lift w z A B := by
  intro X c hx he
  have drop (w : Wt ι) : MBd w 1 (weight w) 1 := by
    simpa only [one_mul] using MBd.weight w 1
  have gain (w : Wt ι) : MBd 1 w (weight w⁻¹) 1 := by
    simpa using MBd.weight w⁻¹ w
  have q : MBd 1 1 (weight z ⊚ (A ⊚ X) ⊚ weight w⁻¹) c :=
    h.restrict (drop z) (gain w) hA hB hx he
  have p := ((gain z).mul q).mul (drop w)
  have e (Y : MatOp ι ι) :
      (weight z⁻¹ ⊚ weight z ⊚ Y ⊚ weight w⁻¹) ⊚ weight w = Y := by
    calc
      _ = (weight z⁻¹ ⊚ weight z) ⊚ Y ⊚ weight w⁻¹ ⊚ weight w := by
        simp only [weight_eq, mul_assoc_diag, diag_mul_assoc]
      _ = _ := by simp [weight_mul_weight]
  simpa only [e, one_mul, mul_one] using p

private lemma Lift.sq {T : MatOp ι ι} (h : MMaps 1 1 T) :
    Lift 1 1 (1 + T† ⊚ T) (T† ⊚ T) :=
  fun _ _ hx he => he.sylvPair_square hx h h rfl rfl

private lemma Lift.limit {A : MatOp ι ι} (s : ℝ → Set ι)
    (hs : ∀ i, ∀ᶠ r in atTop, i ∈ s r)
    (hc : ∀ r, MatOp.proj (s r) ⊚ A = A ⊚ MatOp.proj (s r))
    (h : ∀ r, Lift 1 1 (1 + MatOp.proj (s r) ⊚ A) (MatOp.proj (s r) ⊚ A)) :
    Lift 1 1 (1 + A) A := by
  classical
  intro X c hx he
  have lim (Y : MatOp ι ι) :
      Tendsto (fun r => MatOp.proj (s r) ⊚ Y ⊚ MatOp.proj (s r)) atTop (𝓝 Y) := by
    refine MatOp.tendsto_iff.mpr fun j i => tendsto_const_nhds.congr' ?_
    filter_upwards [hs i, hs j] with _ hi hj
    rw [proj_mul_get, mul_proj_get, ite_eq_left hj, ite_eq_left hi]
  refine .of_tendsto (lim _) (.of_forall fun r => ?_)
  have left :
      MatOp.proj (s r) ⊚ (1 + A) = (1 + MatOp.proj (s r) ⊚ A) ⊚ MatOp.proj (s r) := by
    rw [MatOp.mul_add, MatOp.mul_one, MatOp.add_mul, MatOp.one_mul, hc]
    have e : (A ⊚ MatOp.proj (s r)) ⊚ MatOp.proj (s r) = A ⊚ MatOp.proj (s r) ⊚ MatOp.proj (s r) :=
      mul_diag_assoc _ _ _
    rw [e, proj_mul_proj, Set.inter_self]
  have right : A ⊚ MatOp.proj (s r) = MatOp.proj (s r) ⊚ MatOp.proj (s r) ⊚ A := by
    calc
      _ = (MatOp.proj (s r) ⊚ MatOp.proj (s r)) ⊚ A := by rw [proj_mul_proj, Set.inter_self, hc]
      _ = _ := diag_mul_assoc _ _ _
  exact (h r).restrict (.proj 1 (s r)) (.proj 1 (s r)) left right hx he

end

variable {I : Type} {b : Budget} {m : ℝ}

private def crop (r : ℝ) : Set (Modes I) :=
  {i | torTemp (1/2) i ≤ r}

private lemma crop_maps (r : ℝ) :
    MMaps 1 1 (MatOp.proj (crop (I := I) r) ⊚ height (1/2)) := by
  classical
  rw [MatOp.proj_eq, height, MatOp.weight_eq, MatOp.diag_mul_diag]
  refine (MBd.diag (abs_nonneg r) (fun i => ?_)).maps
  simp only [Wt.one_apply, one_mul, mul_one, Pi.mul_apply]
  by_cases h : i ∈ crop r
  · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ((torTemp _).pos i)]
    exact le_trans h (le_abs_self _)
  · simp only [Set.indicator_of_notMem h, zero_mul, norm_zero, abs_nonneg]

private lemma crop_comm (r : ℝ) {f} (h : Curtain f) :
    MatOp.proj (crop (I := I) r) ⊚ view f = view f ⊚ MatOp.proj (crop r) := by
  have e : MatOp.proj (crop (I := I) r) = MatOp.diag
      (fun i => if torTemp (1/2) i ≤ r then 1 else 0) := by
    rw [MatOp.proj_eq]
    congr 1
  rw [e]
  exact h.comm_diag (fun t => if br t ^ (1/2:ℝ) ≤ r then 1 else 0)

private lemma crop_height (r s : ℝ) :
    MatOp.proj (crop (I := I) r) ⊚ height s = height s ⊚ MatOp.proj (crop r) := by
  rw [MatOp.proj_eq, height, MatOp.weight_eq, MatOp.diag_mul_diag, MatOp.diag_mul_diag, mul_comm]

private lemma ready_crop (r) : Ready rapid rapid (MatOp.proj (crop (I := I) r)) := by
  apply Elev.ready (b := Budget.base) (m := 0)
  intro s; rw [add_zero]
  exact RMB.proj _ _

/-- Operator for Sylvester inversion. -/
private def D : TM I I :=
  height 1 ⊚ view (fun x => |bar 3 x|)

variable [LocalGeoAPI] [LocalSobAPI]

private lemma abs_curtain : Curtain (fun x => |bar 3 x|) :=
  curtain_of_bar _ continuous_id.abs

variable [Fintype I]

private lemma lift_D_unweighted : Lift 1 1 (1 + D) (D (I := I)) := by
  refine Lift.limit crop (fun i => eventually_ge_atTop _) (fun r => ?_) (fun r => ?_)
  · unfold D
    matcalc [crop_height (I := I) r 1, crop_comm (I := I) r abs_curtain] using
      [ready_crop (I := I) r, ready_height (I := I) 1, abs_curtain.ready (I := I)]
  let f (x) := Real.sqrt |bar 3 x|
  have h : Curtain f := curtain_of_bar (fun t => Real.sqrt |t|) continuous_id.abs.sqrt
  let P := MatOp.proj (crop (I := I) r)
  have T := (crop_maps (I := I) r).mul h.maps
  have square : view (I := I) f ⊚ view f = view (fun x => |bar 3 x|) := by
    rw [h.prod h.toScreen]
    congr 1
    exact funext fun x => Real.mul_self_sqrt (abs_nonneg _)
  have square2 : height (I := I) (1/2) ⊚ height (1/2) = height 1 := by
    rw [← height_add]
    norm_num
  have p : P ⊚ P = P := by simp only [P, MatOp.proj_mul_proj, Set.inter_self]
  have e :
      P ⊚ D =
        ((P ⊚ height (1/2)) ⊚ view f)† ⊚ ((P ⊚ height (1/2)) ⊚ view f) := by
    rw [D, ← square, ← square2]
    have he : (height (I := I) (1/2))† = height (1/2) := MatOp.dag_weight _
    matcalc [view_dag (I := I) f, MatOp.dag_proj (crop (I := I) r), he, p,
      (h.comm_height (I := I) (1/2)).symm, (crop_comm (I := I) r h).symm,
      (crop_height (I := I) r (1/2)).symm] using
      [ready_crop (I := I) r, ready_height (I := I) (1/2), h.ready (I := I)]
  rw [e]
  exact Lift.sq T

private lemma height_D (s) : height (I := I) s ⊚ D = D ⊚ height s := by
  have e : height (I := I) s ⊚ height 1 = height 1 ⊚ height s := by
    rw [← height_add, ← height_add, add_comm]
  unfold D
  matcalc [e, abs_curtain.comm_height (I := I) s] using
    [ready_height (I := I) s, ready_height (I := I) 1, abs_curtain.ready (I := I)]

private lemma lift_D (r s) :
    Lift (torTemp r) (torTemp s) (1 + D) (D (I := I)) := by
  apply lift_D_unweighted.weighted
  · rw [MatOp.add_mul, MatOp.mul_add, MatOp.mul_one, MatOp.one_mul]
    exact congrArg _ (height_D _)
  · rw [← temp_neg]
    exact (height_D _).symm

variable {X Y : Hy (TM I I)}

private def L (X : TM I I) := sylvPair (1 + D) D X

private lemma elev_D_mul (hx : Elev b m X) (hk : Elev b m (L (L X))) :
    Elev b m (D ⊚ X) := by
  suffices Elev b m ((1 + D) ⊚ X) from (this.sub hx).congr (by matcalc)
  intro s
  obtain ⟨c,hc,h⟩ := hk s
  exact ⟨c, filter_all _ => lift_D _ _ _ _ ¡((hx s).maps) ¡hc, h⟩

/-- Sharp half-space projector. -/
def shutter : TM I I := view negHalf

/-- Operator across the sharp interface. -/
def spill (T : TM I I) := T ⊚ shutter - shutter ⊚ T

/-- Cross-term multiplied by normal position. -/
def crossing (T : TM I I) := view (bar 3) ⊚ spill T

lemma elev_shutter : Elev b 0 (shutter (I := I)) :=
  curtain_half.elev

lemma ready_shutter : Ready rapid rapid (shutter (I := I)) :=
  curtain_half.ready

lemma shutter_sq : shutter (I := I) ⊚ shutter = shutter := by
  unfold shutter
  rw [curtain_half.prod curtain_half.toScreen]
  congr 1
  ext x
  simp [negHalf]

lemma Elev.spill (hx : Elev b m X) : Elev b m (spill X) :=
  ((hx.mul elev_shutter).of_le (by simp)).sub ((elev_shutter.mul hx).of_le (by simp))

private def G : TM I I := 1 - shutter - shutter

private lemma elev_G : Elev b 0 (G (I := I)) :=
  (.sub (.sub .one elev_shutter) elev_shutter)

private lemma G_sq : G (I := I) ⊚ G = 1 := by
  unfold G
  matcalc [shutter_sq (I := I)]

private def W : TM I I := height 1 ⊚ view (bar 3)

private lemma ready_W : Ready rapid rapid (W (I := I)) :=
  (ready_height _).mul curtain_bar.ready

private lemma W_shutter : W (I := I) ⊚ shutter = shutter ⊚ W := by
  unfold W shutter
  matcalc [curtain_bar.comm (I := I) curtain_half.toScreen,
    curtain_half.comm_height (I := I) 1] using
    [ready_height (I := I) 1, curtain_bar.ready (I := I), curtain_half.ready (I := I)]

private lemma D_eq : D (I := I) = G ⊚ W := by
  have e : view (I := I) (fun x => |bar 3 x|) =
      view (bar 3) - view negHalf ⊚ view (bar 3) - view negHalf ⊚ view (bar 3) := by
    rw [curtain_half.prod curtain_bar.toScreen, ← view_sub, ← view_sub]
    congr 1
    ext x
    simp only [Pi.sub_apply, Pi.mul_apply, negHalf]
    split
    · rw [abs_of_neg (by assumption)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  rw [D, e, W, G, shutter]
  matcalc [curtain_half.comm_height (I := I) 1] using
    [ready_height (I := I) 1, curtain_bar.ready (I := I), curtain_half.ready (I := I)]

private lemma D_comm : D (I := I) ⊚ G = G ⊚ D := by
  rw [D_eq, G]
  matcalc [W_shutter (I := I)] using [ready_shutter (I := I), ready_W (I := I)]

private def ad (X : TM I I) := W ⊚ X - X ⊚ W

private lemma spill_L (hx : Ready rapid rapid X) :
    Ev (L (spill X) = spill X + G ⊚ spill (ad X)) := by
  simp only [L, sylvPair, spill, D_eq, ad, G]
  matcalc [shutter_sq (I := I), W_shutter (I := I)] using
    [hx, ready_shutter (I := I), ready_W (I := I)]

private lemma ready_G : Ready rapid rapid (G (I := I)) :=
  (elev_G (b := Budget.base)).ready

private lemma ready_D : Ready rapid rapid (D (I := I)) :=
  (ready_height _).mul abs_curtain.ready

private lemma spill_L_elev (hx : Elev b m X) (h : Elev b m (ad X)) :
    Elev b m (L (spill X)) :=
  (hx.spill.add ((elev_G.mul h.spill).of_le (by simp))).congr
    ((spill_L hx.ready).mono fun e => e.symm)

private lemma spill_W (hx : Elev b m X) (h : Elev b m (ad X)) (k : Elev b m (ad (ad X))) :
    Elev b m (W ⊚ spill X) := by
  have h2 : Elev b m (L (L (spill X))) := by
    refine ((spill_L_elev hx h).add
      ((elev_G.mul (spill_L_elev h k)).of_le (by simp))).congr ?_
    have e : Ev (L (spill X + G ⊚ spill (ad X)) =
        L (spill X) + G ⊚ L (spill (ad X))) := by
      simp only [L, sylvPair]
      matcalc [D_comm (I := I)] using
        [ready_G (I := I), ready_D (I := I), h.spill.ready]
    filter_upwards [spill_L hx.ready, e] with _ f g
    rw [← f] at g
    exact g.symm
  have hw := (elev_G.mul (elev_D_mul hx.spill h2)).of_le (show 0+m ≤ m by simp)
  refine hw.congr ?_
  simp only [D_eq]
  matcalc [G_sq (I := I)] using
    [ready_G (I := I), ready_W (I := I), hx.spill.ready]

private def ws (z : PS 4) := ρ z.2 * bar 3 z.1

private lemma silk_ws : Silk b 1 ws :=
  (Silk.timeBr.mul (Silk.posOnly (coeff_bar 3))).of_le (by simp)

section
variable [DecidableEq I]

omit [Fintype I] in
private lemma W_left : W (I := I) = torLeft (scalar ws) := by
  rw [W, curtain_bar.comm_height, ← scalar_view, left_height]
  apply congrArg; funext z
  simp only [Real.rpow_one, scalar, ws, mul_smul]

end

private lemma ad_one {a : Hy (MSym 4 I I)} (ha : Silk b m a) :
    Lead b m (ad (torLeft a)) := by
  classical
  simp only [ad, W_left]
  simpa only [show 1+m-1=m by ring] using
    silk_ws.scalar.comm_lead ha (.of_forall fun z => scalar_comm ws z _)

private lemma ad_order (h : Lead b m X) : Elev b m (ad X) := by
  classical
  simp only [ad, W_left]
  simpa only [show 1+m-1=m by ring] using
    h.comm_elev silk_ws.scalar (.of_forall (scalar_comm ws))

/-- Gain of one temporal derivative across the sharp interface
upon multiplying by normal position. -/
lemma Silk.cross {a : Hy (MSym 4 I I)} (ha : Silk b m a) :
    Elev b (m-1) (crossing (torLeft a)) := by
  have had := ad_one ha
  have hw := spill_W ha.elev had.elev (ad_order had)
  refine (((elev_height (-1)).mul hw).of_le (by linarith)).congr ?_
  have h : height (I := I) (-1) ⊚ height 1 = 1 := by
    rw [← height_add, neg_add_cancel, height_zero]
  simp only [W, crossing]
  matcalc [h] using [ready_height (I := I) (-1), ready_height (I := I) 1,
    curtain_bar.ready (I := I), ha.elev.spill.ready]

lemma Lead.cross (h : Lead b m X) : Elev b (m-1) (crossing X) := by
  obtain ⟨a,ha,he⟩ := h
  refine (ha.cross.add ((curtain_bar.elev.mul he.spill).of_le (by simp))).congr ?_
  simp only [crossing, spill]
  matcalc

end

/-!
# Preparing the escape test symbol

We multiply it by ζ = square of the mesh cutoff.
Upon commuting with a wall jump, a crossing term appears,
built from a related symbol `nick` reading a normal derivative.
Both are temporal symbols of order zero. Right at the wall,
the nick symbol frozen in position has the additional bound from `Margin`.
-/

section

open Years

/-- Temporal low frequency excision. -/
def notch (p : V 4) := 1 - meshCap (n := 4) (fun _ => p 0)

/-- Periodized, cropped test symbol. -/
def field (P : Pen) (s : Patch) (z : PS 4) :=
  meshCap (intoCube z.1) * (notch z.2 * P.q s (intoCube z.1,z.2))

/-- Periodized chart mesh function squared. -/
def petal [Period] (x : V 4) := mesh (intoCube x) ^ 2

def probe [Period] (P : Pen) (s : Patch) (z : PS 4) :=
  petal z.1 * field P s z

def normal (x : V 4) := bar 3 x • (Pi.single 3 1 : V 4)

def nick [Period] (P : Pen) (s : Patch) (z : PS 4) :=
  petal z.1 * rail 3 normal (field P s) z

variable [LocalGeoAPI]

lemma notch_zero {p : V 4} (h : |p 0| ≤ 1/6) : notch p = 0 := by
  rw [notch, meshCap_eq_one, sub_self]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ => h

lemma notch_one {p : V 4} (h : 1/4 ≤ |p 0|) : notch p = 1 := by
  rw [notch, meshCap_eq_zero, sub_zero]
  exact h.trans (norm_le_pi_norm (fun _ : Fin 4 => p 0) 0)

lemma field_pt (P : Pen) (s : Patch) (z : PS 4) (h : ‖z.1‖ ≤ 1/6) :
    field P s z = notch z.2 * P.q s z := by
  rw [field, intoCube_eq (h.trans_lt (by norm_num)), meshCap_eq_one h, one_mul]

lemma petal_pt [Period] {x : V 4} (h : ‖x‖ ≤ 1/6) : petal x = mesh x ^ 2 := by
  rw [petal, intoCube_eq (h.trans_lt (by norm_num))]

lemma petal_zero [Period] {x : V 4} (h : 1/8 ≤ ‖intoCube x‖) : petal x = 0 := by
  rw [petal, mesh_eq_zero h]
  simp

omit [LocalGeoAPI] in
lemma petal_nonneg [Period] (x) : 0 ≤ petal x := sq_nonneg _

lemma silk_notch (b : Budget) : Silk b 0 (fun z => notch z.2) := by
  refine ⟨.of_forall (fun _ _ _ => rfl), fun x p => ?_⟩
  simp only [Real.rpow_zero]
  by_cases h : Ev (|p 0| ≤ 1/4)
  · have hp : ρ p ≲[b] 1 := by
      refine .trans (.of_le (.of_forall (ρ_pos _).le) ?_) (.const 2)
      filter_upwards [h] with _ hp
      have he : ρ p ^ 2 = 1 + (p 0)^2 := br_sq _
      nlinarith [(abs_le.mp hp).1, (abs_le.mp hp).2]
    have hv : AllJetAt b 1 (fun z : PS 4 => (p + ρ p • z.2) 0) 0 := by
      simpa only [Real.rpow_one] using
        ((Silk.time (b := b)).jet x p).mono
          (by simpa only [Real.rpow_one] using hp)
    exact .sub (.const (.const _))
      ((AllJetAt.pi (fun _ => hv)).comp_left ((bump_meshCap (n := 4) b).jet _))
  refine (AllJetAt.const (.const ‖(1 : ℝ)‖)).congr ?_
  filter_upwards [ev_not.mpr h] with _ hp
  have hc : Continuous (fun z : PS 4 => |(p + ρ p • z.2) 0|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := (1:ℝ)/4) (by simpa using hp))]
    with _ hi
  exact notch_one hi.le

omit [LocalGeoAPI] in
private lemma tick_bound {p : V 4} (hp : 1 / 6 ≤ |p 0|) :
    tick p ≠ 0 ∧ |ρ p / tick p| ≤ 64 := by
  have he : |tick p| = |p 0| / 8 := by simp [tick, abs_div]
  have ht : 0 < |tick p| := by linarith
  rw [abs_div, abs_of_pos (ρ_pos _), div_le_iff₀ ht, he]
  refine ⟨abs_pos.mp ht, ?_⟩
  have sq : ρ p ^ 2 = 1 + |p 0| ^ 2 := by rw [sq_abs]; exact br_sq _
  nlinarith

private lemma excise {b : Budget} {A : Hy ℝ} {f : Hy (PS 4 → ℝ)}
    (h : ∀ p : Hy (V 4), Ev (tick p ≠ 0) →
      AllJetAt b A (fun z : PS 4 => f (z.1,p + tick p • z.2)) 0)
    (p : Hy (V 4)) :
    AllJetAt b A (fun z : PS 4 =>
      notch (p + ρ p • z.2) * f (z.1,p + ρ p • z.2)) 0 := by
  by_cases hp : Ev (1/6 ≤ |p 0|)
  · have ht := hp.mono fun hi => (tick_bound hi).1
    have hv : ρ p / tick p ≲[b] 1 := by
      refine .trans (.of_abs_le ?_) (.const 64)
      filter_upwards [hp] with _ hi
      simpa using (tick_bound hi).2
    have hz := centered₀ (b := b) (E := PS 4)
    have comp : AllJetAt b A (fun z : PS 4 => f (z.1,p + ρ p • z.2)) 0 := by
      have dj : AllJetAt b 1 (fun z : PS 4 => (ρ p / tick p) • z.2) 0 := by
        simpa only [mul_one] using hz.snd.const_smul hv
      refine ((hz.fst.prodMk dj).comp_left
        ((h p ht).congr_point
          (.of_forall (by intro; exact Prod.ext rfl (smul_zero _).symm)))).congr ?_
      filter_upwards [ht] with _ ht
      exact .of_forall fun z => by simp only [smul_smul, mul_div_cancel₀ _ ht]
    simpa only [Real.rpow_zero, one_mul] using ((silk_notch b).jet 0 p).mul comp
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr hp] with _ hp
  have hc : Continuous (fun z : PS 4 => |(p + ρ p • z.2) 0|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (a := (1:ℝ)/6) (by simpa using hp))]
    with _ hi
  rw [notch_zero hi.le, zero_mul]

section
variable [Request] [Design] [Scene] [Span] {P : Hy Pen}

lemma silk_field (h : Policy P) (s : Hy Patch) : Silk coarse 0 (field P s) := by
  refine ⟨.of_forall (fun p x k => by simp only [field, intoCube_add]), fun x p => ?_⟩
  simp only [Real.rpow_zero]
  by_cases hx : Ev (‖intoCube x‖ ≤ 1/4)
  · have hf := excise (f := fun z => P.q s (intoCube x + z.1,z.2)) (h.jet ⟨s, intoCube x⟩ hx) p
    have hm : AllJetAt coarse 1 (fun z : PS 4 => meshCap (intoCube x + z.1)) 0 := by
      apply (centered₀ (b := coarse) (E := PS 4)).fst.comp_left
        (g := fun y => meshCap (intoCube x+y))
      exact .comp_add_left (intoCube x) ((bump_meshCap coarse).jet _)
    refine ((hm.mul hf).mono (by simp only [one_mul]; exact .rfl)).congr ?_
    filter_upwards [hx] with _ hx
    have hc : Tendsto (fun z : PS 4 => x + z.1) (𝓝 0) (𝓝 x) := by
      simpa using! (continuous_const.add continuous_fst).tendsto (0 : PS 4)
    filter_upwards [hc.eventually (eventually_intoCube (hx.trans_lt (by norm_num)))] with z hz
    simp only [field, hz, add_sub_cancel_left, add_comm z.1]
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr hx] with _ hx
  have hc : Continuous (fun z : PS 4 => ‖intoCube (x + z.1)‖) :=
    continuous_norm_intoCube.comp (by fun_prop)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := (1:ℝ)/4) (by simpa using hx))]
    with _ hi
  rw [field, meshCap_eq_zero hi.le, zero_mul]

end

variable [LocalSobAPI]

omit [LocalGeoAPI] in
lemma coeff_cube {b : Budget} {d : Hy (V 4 → ℝ)} (hd : Bump b 1 d) :
    TorCoeff b 1 (fun x => d (intoCube x)) := by
  simpa only [smul_eq_mul, mul_one] using Patch.torCoeff_of_local hd
    (B := 1) (f := fun _ => (1 : ℝ)) (fun _ _ => .const (.const _))

lemma coeff_petal [HPeriod] (b : Budget) : TorCoeff b 1 petal := by
  have h := coeff_cube (bump_mesh b)
  unfold petal
  simp only [sq]
  refine ⟨h.per.mono (fun e x k => congrArg₂ (· * ·) (e x k) (e x k)), fun x => ?_⟩
  simpa only [one_mul] using (h.jet x).mul (h.jet x)

lemma coeff_normal (b : Budget) : TorCoeff b 1 normal := by
  have h := coeff_bar (b := b) 3
  unfold normal
  refine ⟨h.per.mono (fun e x k => by simp only [e x k]), fun x => ?_⟩
  simpa only [one_mul] using (h.jet x).smul
    (AllJetAt.const (.const ‖(Pi.single 3 1 : V 4)‖))

section

variable [Request] [Design] [Scene] [Span] {P : Hy Pen}

lemma silk_probe (h : Policy P) (s : Hy Patch) : Silk coarse 0 (probe P s) :=
  ((Silk.posOnly (coeff_petal coarse)).mul (silk_field h s)).of_le (by simp)

lemma silk_nick (h : Policy P) (s : Hy Patch) : Silk coarse 0 (nick P s) :=
  ((Silk.posOnly (coeff_petal coarse)).mul
    ((silk_field h s).rail (coeff_normal _) 3)).of_le (by simp)

private def faceOnly [Period] (P : Pen) (s : Patch) (z : PS 4) :=
  probe P s z - bar 3 z.1 * nick P s z

private lemma face_silk (h : Policy P) (s : Hy Patch) :
    Silk coarse 0 (faceOnly P s) :=
  (silk_probe h s).sub
    (((Silk.posOnly (coeff_bar _)).mul (silk_nick h s)).of_le (by simp))

private lemma face_invar (h : Policy P) (s : Hy Patch) :
    Ev (∀ x p q : V 4, (∀ i, i ≠ 3 → p i = q i) →
      faceOnly P s (x,p) = faceOnly P s (x,q)) := by
  filter_upwards [(face_silk h s).per, (silk_field h s).cd 1, h.rules] with _ hp hf r x p q e
  by_cases hfar : 1/8 ≤ ‖intoCube x‖
  · simp [faceOnly, probe, nick, petal_zero hfar]
  suffices ∀ y : V 4, ‖y‖ ≤ 1/6 → faceOnly P s (y,p) = faceOnly P s (y,q) by
    have hq := this (intoCube x) (by linarith)
    obtain ⟨k,hk⟩ := intoCube_shift x
    rw [hk] at hq
    exact (hp p x k).symm.trans (hq.trans (hp q x k))
  intro y hy
  have hy0 : (y - normal y) 3 = 0 := by simp [normal, bar_eq 3 hy]
  have hy' : ‖y - normal y‖ ≤ 1/6 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    by_cases hi : i = 3
    · rw [hi, hy0]; norm_num
    simpa [normal, hi] using (norm_le_pi_norm y i).trans hy
  have he (p : V 4) :
      faceOnly P s (y,p) = petal y * (notch p * P.q s (y - normal y,p)) := by
    have hd := slide_gap normal (by simpa using hf : ContDiff ℝ 1 (field P s)) (y,p)
    rw [slide, field_pt P s (y - normal y,p) hy'] at hd
    simp only [show ∀ i, normal y i = if i = 3 then bar 3 y else 0 by
      intro i; simp [normal, Pi.single_apply], smul_eq_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
    rw [faceOnly, probe, nick]
    linear_combination petal y * hd
  have ep : p 0 = q 0 := e 0 (by decide)
  rw [he p, he q, show notch q = notch p by simp only [notch, ep]]
  by_cases low : |p 0| ≤ 1/6
  · rw [notch_zero low, zero_mul, zero_mul]
  have ee : p + Pi.single 3 (q 3 - p 3) = q := by
    ext i
    by_cases hi : i = 3
    · simp [hi]
    · simp [hi, e i hi]
  have wall : (Site.mk s (y - normal y)).wall := by
    simp [Site.wall, Site.pt, Patch.z_pt, hy0]
  have eq := r.normal _ p (q 3 - p 3) (hy'.trans (by norm_num)) wall
    (tick_bound (not_le.mp low).le).1
  rw [ee] at eq
  simp only at eq
  rw [eq]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- At a wall jump, only the nick term contributes. -/
lemma probe_spill (h : Policy P) (s : Hy Patch) :
    Ev (spill (torLeft (scalar (I := I) (probe P s))) =
      crossing (torLeft (scalar (nick P s)))) := by
  have hface := (face_silk h s).scalar (I := I)
  have hn := (silk_nick h s).scalar (I := I)
  have he :
      Ev (torLeft (scalar (I := I) (probe P s)) = torLeft (scalar (faceOnly P s)) +
        view (bar 3) ⊚ torLeft (scalar (nick P s))) := by
    filter_upwards [hn.per, hn.cd 1] with _ hp hc
    rw [(screen_bar _).left hp (fun p => memLp_tvol (hc.continuous.comp
          (continuous_id.prodMk continuous_const)) _), ← left_add]
    apply congrArg
    funext z
    simp only [scalar, faceOnly, Pi.add_apply, sub_smul, mul_smul, sub_add_cancel]
  have hh : Ev (torLeft (scalar (I := I) (faceOnly P s)) ⊚ shutter =
      shutter ⊚ torLeft (scalar (faceOnly P s))) := by
    filter_upwards [hface.per, hface.cd 1, face_invar h s] with _ hp hc hf
    exact curtain_half.comm_left hp (fun p => memLp_tvol (hc.continuous.comp
      (continuous_id.prodMk continuous_const)) _)
      (fun x p q e => by rw [scalar, scalar, hf x p q e])
  have hc : shutter (I := I) ⊚ view (bar 3) = view (bar 3) ⊚ shutter :=
    curtain_half.comm (screen_bar _)
  simp only [crossing, spill]
  matcalc [he, hh, hc] using
    [(silk_probe h s).scalar (I := I) |>.ready, hface.ready, hn.ready,
      ready_shutter (I := I), curtain_bar.ready (I := I)]

omit [LocalGeoAPI] [LocalSobAPI] in
lemma q_diff (h : Policy P) (s : Hy Patch) :
    Ev (∀ z : PS 4, ‖z.1‖ ≤ 1/4 → tick z.2 ≠ 0 → DifferentiableAt ℝ (P.q s) z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun ht => ?_
  filter_upwards [(h.jet ⟨s,z.1⟩ hz z.2 ht 1).cd, ht] with _ hc ht
  have hd : DifferentiableAt ℝ
      (fun y : PS 4 => P.q s (z.1 + y.1,z.2 + tick z.2 • y.2)) 0 :=
    hc.differentiableAt (by simp)
  let g (y : PS 4) := (y.1-z.1,(tick z.2)⁻¹ • (y.2-z.2))
  have hg : g z = 0 := Prod.ext (sub_self _) (by simp [g])
  rw [← hg] at hd
  simpa only [g, Function.comp_def, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel,
    Prod.mk.eta] using hd.comp z (by unfold g; fun_prop)

omit [LocalSobAPI] in
private lemma px_field (h : Policy P) (s : Hy Patch) :
    Ev (∀ z : PS 4, ‖z.1‖ < 1/6 →
        px 3 (field P s) z = notch z.2 * px 3 (P.q s) z) := by
  filter_upwards [q_diff h s, (silk_field h s).cd 1] with _ hd hf z hz
  let v : PS 4 := (Pi.single 3 1,0)
  let u (t : ℝ) := z + t • v
  have hu : HasDerivAt u v 0 := by
    simpa using! (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hu0 : u 0 = z := by simp [u]
  have hder {f : PS 4 → ℝ} (h : DifferentiableAt ℝ f z) :
      HasDerivAt (fun t => f (u t)) (px 3 f z) 0 := by
    rw [← hu0] at h ⊢
    exact h.hasFDerivAt.comp_hasDerivAt _ hu
  have hmul : HasDerivAt (fun t => notch z.2 * P.q s (u t))
      (notch z.2 * px 3 (P.q s) z) 0 := by
    by_cases hp : |z.2 0| ≤ 1/6
    · simp only [notch_zero hp, zero_mul]; exact hasDerivAt_const _ _
    exact (hder (hd _ (hz.le.trans (by norm_num)) (tick_bound (not_le.mp hp).le).1)).const_mul _
  refine (hder (hf.differentiable (by simp) z)).unique (hmul.congr_of_eventuallyEq ?_)
  filter_upwards [hu.continuousAt.fst.norm.eventually (gt_mem_nhds (a := (1:ℝ)/6)
    (by simpa only [hu0] using hz))] with t ht
  rw [field_pt P s (u t) ht.le, show (u t).2 = z.2 by simp [u,v]]

end

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma fine_cross {b : Budget} {A : Hy ℝ} {a : Hy (V 4 → ℝ)}
    (h : ∀ p : Hy (V 4), AllJetAt b A (fun z : PS 4 => a (p + ρ p • z.2)) 0) (s : ℝ) :
    OMB b (torTemp (s - 1)) (torTemp s)
      (crossing (torLeft (scalar (I := I) (fun z => a z.2)))) A := by
  let g : Hy (PS 4 → ℝ) := fun z => A⁻¹ • a z.2
  have hg : Silk b 0 g := by
    refine ⟨.of_forall (fun _ _ _ => rfl), fun x p => ?_⟩
    simp only [Real.rpow_zero]
    refine ((h p).const_smul (.refl A⁻¹)).mono (.of_abs_le (.of_forall ?_))
    intro i
    by_cases e : A = 0
    · simp [e]
    · rw [inv_mul_cancel₀ e]
  have eq : Ev (∀ p, A • A⁻¹ • a p = a p) := by
    refine ev_forall.mpr fun p => ?_
    have hp : ‖a p‖ ≲[b] A := by simpa using (h p).val
    obtain ⟨_, _, _, e⟩ := hp
    filter_upwards [e] with _ hi
    by_cases hn : A = 0
    · rw [hn, abs_zero, mul_zero] at hi
      rw [norm_eq_zero.mp (abs_nonpos_iff.mp hi)]
      simp
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have ho := ((hg.scalar (I := I)).cross s).rsmul (.refl A)
  simp only [zero_sub, ← sub_eq_add_neg, mul_one] at ho
  have hl : Ev (A • torLeft (scalar (I := I) g) = torLeft (scalar (fun z => a z.2))) := by
    filter_upwards [eq] with _ h
    have hr := left_smul (A : ℂ) (scalar (I := I) g)
    simp only [Complex.coe_smul] at hr
    rw [← hr]
    apply congrArg
    funext z
    simpa only [Pi.smul_apply, scalar, g, smul_eq_mul, ← mul_smul]
      using congrArg (fun t : ℝ => t • (1 : Matrix I I ℂ)) (h z.2)
  refine ho.congr ?_
  simp only [crossing, spill]
  matcalc [MC.rev hl]

/-- The fine bound at a wall point. Uses `Margin.px` for precisely
the first normal derivative (and its momentum derivatives). -/
lemma nick_fine [Request] [Design] [Scene] [Span] {P : Hy Pen}
    (h : Policy P) {j : Hy Site}
    (hj : Ev j.active) (hx : Ev (‖j.x‖ < 1/6)) (hw : Ev (j.x 3 = 0)) (s : ℝ) :
    OMB (toll j) (torTemp (s - 1)) (torTemp s)
      (crossing (torLeft (scalar (I := I) (fun z => nick P j.s (j.x,z.2)))))
      (petal j.x * P.margin j) := by
  refine fine_cross (a := fun p => nick P j.s (j.x,p)) (fun p => ?_) s
  have hd := excise (f := fun z => px 3 (P.q j.s) (j.x,z.2))
    (fun p hp => (centered₀ (E := PS 4)).snd.comp_left
      (g := fun y => px 3 (P.q j.s) (j.x,p + tick p • y))
      ((h.margin j hj).px p hp 3)) p
  refine (hd.const_smul (.refl (petal j.x))).congr ?_
  filter_upwards [hx, hw, px_field h j.s] with _ hx hw e
  have eq : normal j.x = 0 := by rw [normal, bar_eq 3 hx.le, hw, zero_smul]
  refine .of_forall fun z => ?_
  dsimp only
  rw [nick, rail_zero _ _ _ _ eq, e _ hx, smul_eq_mul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
