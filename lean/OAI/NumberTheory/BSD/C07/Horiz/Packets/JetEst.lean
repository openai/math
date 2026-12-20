module

public import OAI.NumberTheory.BSD.C07.Horiz.JetDefs
public import OAI.NumberTheory.BSD.C03.Lit.Region
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C04.B.Complete.JetRows
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Literal jet arrow bounds

Finite jet matrix input from `AG.JetMatAPI`. Here we form and control
literals; no AC realization yet. The right inverse need *not* be good,
but has controlled local cost where the matrix has unit determinant.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Literal
open Lit Filter RankCircuits RankCircuits.EC ShaFiniteness
open scoped Topology

/-- Inverse columns. -/
def unjet (E : Geo) (w : ℚ) (F : Amb) (P : Pt) (p : Nat.Primes) (r : ℝ) :
    (unarySpace (min r w)).Mat (unarySpace w) :=
  ⟨fun D => AG.jetCols E (powerNat w D) F P p
    (powerNat_mono (min_le_right r _) D)⟩

variable {E : Geo} {w : ℚ} {F : Amb} [NumberField F] {P : Pt}
  [AG.JetMatAPI]

theorem jet_over (hP : P ∈ Defined E F) (w : ℚ) (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Over F :=
  Eventually.of_forall fun D =>
    AG.jetRows_mem hP _ p (powerNat_mono (min_le_right r _) D)

theorem unjet_over (hP : P ∈ Defined E F) (w : ℚ) (p : Nat.Primes) (r : ℝ) :
    (unjet E w F P p r).Over F :=
  Eventually.of_forall fun D =>
    AG.jetCols_mem hP _ p (powerNat_mono (min_le_right r _) D)

theorem jet_factor {G : Amb} [NumberField G]
    (hP : P ∈ Defined E F) (hQ : P ∈ Defined E G)
    (w : ℚ) (p q : Nat.Primes) {r s : ℝ} (h : r ≤ s) :
    (jet E w F P p r * unjet E w G P q s) * jet E w G P q s =
      jet E w F P p r :=
  Space.Mat.ext fun D => AG.jetRows_factor hP hQ _ p q
    (powerNat_mono (min_le_min_right _ h) D)
    (powerNat_mono (min_le_right s _) D)

theorem jet_mul_unjet (hP : P ∈ Defined E F)
    (w : ℚ) (p : Nat.Primes) (r : ℝ) :
    jet E w F P p r * unjet E w F P p r = 1 := by
  refine Space.Mat.ext fun D => ?_
  let : DecidableEq ((unarySpace (min r (w : ℝ))).idx D) :=
    inferInstanceAs (DecidableEq (Fin _))
  rw [Space.Mat.one_apply]
  exact AG.jetRows_mul_jetCols hP _ p (powerNat_mono (min_le_right r _) D)

theorem unjet_localCost (hP : P ∈ Defined E F)
    (w : ℚ) {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (r : ℝ) :
    (unjet E w F P p r).LocalCost R 0 := by
  refine ⟨⟨_, le_top, inferInstance, unjet_over hP w p r⟩, fun v hv => ?_⟩
  have hv' := (Region.mem_rat _).mp (Region.le_iff.mp hR hv)
  cases v with
  | inf => contradiction
  | fin σ =>
    obtain rfl := Option.some.inj hv'
    apply Space.Mat.localBound.of_radius
    exact Eventually.of_forall fun D => by
      rw [radius_zero]
      exact AG.jetCols_fin hP _ σ (powerNat_mono (min_le_right r _) D)

private theorem eventually_err (E : Geo) (F : Amb) [NumberField F] (p : Nat.Primes)
    {w : ℝ} (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in dlarge, AG.jetErr E F p (powerNat w D) ≤ K D * ε := by
  have h := ((AG.jetErr_lim E F p).comp (tendsto_powerNat hw)).mul
    (tendsto_powerNat_div hw.le)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_powerNat_pos hw] with D hD hn
  have hD' : AG.jetErr E F p (powerNat w D) / powerNat w D *
      ((powerNat w D : ℝ) / K D) < ε := hD
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
    div_lt_iff₀ (K_cast_pos D), mul_comm] at hD'
  exact hD'.le

omit [AG.JetMatAPI] in
private theorem log_aux {w : ℝ} (hw : 0 < w) (r : ℝ) (D : ℕ+)
    (h : (powerNat w D : ℝ) = w * K D) (j : Fin (powerNat (min r w) D)) :
    logBall (powerNat w D) j.val ≤ K D * logBall w (max (min r w) 0) := by
  rw [← logBall_scale, h, mul_comm w]
  apply logBall_mono (Nat.cast_nonneg _)
  · rw [mul_comm]
    exact (Nat.cast_le.mpr <| j.isLt.le.trans <|
      powerNat_mono (le_max_left ..) D).trans (powerNat_le (le_max_right ..) D)
  · exact mul_le_mul_of_nonneg_left (max_le (min_le_right ..) hw.le) (Nat.cast_nonneg _)

theorem jet_cost (hw : 0 < w) (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Cost (jetBudget E w P r) := by
  have hw' : 0 < (w : ℝ) := Rat.cast_pos.mpr hw
  refine .of_bound (.of_finite_support {none} ?_) (jet_over hP w p r) le_top
  intro ε hε
  filter_upwards [eventually_powerNat_pos hw', eventually_powerNat_cast_real hw.le,
    eventually_err E F p hw' hε] with D hn hD herr v
  have : NeZero (powerNat w D) := ⟨hn.ne'⟩
  have hle := powerNat_mono (min_le_right r (w : ℝ)) D
  cases v with
  | fin σ =>
    simp only [jetBudget, Budget.smul_apply, Budget.rat_apply, World.base_fin,
      reduceCtorEq, ↓reduceIte, mul_zero, Finset.mem_singleton, add_zero, radius_zero]
    exact AG.jetRows_fin hP _ p σ hle
  | inf σ =>
    simp only [jetBudget, Budget.smul_apply, Budget.rat_apply, World.base_inf,
      ↓reduceIte, mul_one, Finset.mem_singleton]
    intro j i
    refine ((AG.jetMat_spec hP _ p).arch σ (Fin.castLE hle j) i).trans
      (Real.exp_le_exp.mpr ?_)
    rw [mul_assoc (AG.jetCost E), ← logBall]
    have h := mul_le_mul_of_nonneg_left (log_aux hw' r D hD j) (AG.jetCost_nonneg E)
    rw [Fin.val_castLE]
    unfold jetAllowance
    cash [h, herr, congrArg (· * height E P) hD]

theorem jet_localCost (hw : 0 < w) (hP : P ∈ Defined E F)
    {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (r : ℝ) :
    (jet E w F P p r).LocalCost R 0 := by
  refine (jet_cost hw hP p r).region (fun v hv => ?_)
  have := (Region.mem_rat _).mp (Region.le_iff.mp hR hv)
  simp [jetBudget, this]

theorem jet_good (hw : 0 < w) (hP : P ∈ Defined E F)
    (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Good ⊤ :=
  (jet_cost hw hP p r).good rfl

end OAI.NumberTheory.BSD.Horiz.Literal
