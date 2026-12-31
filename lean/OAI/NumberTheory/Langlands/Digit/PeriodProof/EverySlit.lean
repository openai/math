module

public import OAI.NumberTheory.Langlands.Digit.PeriodProof.Frobenius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Period and slit independence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.PeriodProof

open ArithmeticGeometry.Langlands


set_option autoImplicit false

open Function Set

variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]

open Filter Real MeasureTheory
open scoped Topology

private lemma cover {P : ℝ → ℝ → Prop} {L a : ℝ} (h : 0 < L)
    (mono : ∀ {x y z w}, P x y → Ioc z w ⊆ Ioc x y → P z w)
    (join : ∀ {x y z}, P x y → P y z → P x z)
    (tiles : ∀ j : ℤ, P (a - j • L) (a + L - j • L)) (b c : ℝ) : P b c := by
  obtain ⟨i,hi⟩ := exists_nat_gt ((a-b)/L)
  let x := a - i*L
  have h0 : P x (x + L) := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, x, sub_add_eq_add_sub] using tiles i
  have big (n : ℕ) : P x (x + n*L) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact mono h0 (by simp)
    | succ n ih =>
      apply join ih
      have e := tiles ((i:ℤ)-n)
      rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at e
      rw [Nat.cast_succ]
      dsimp [x]
      convert e using 1 <;> ring
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-x)/L)
  exact mono (big n) (Ioc_subset_Ioc
    (by dsimp [x]; linarith [(div_lt_iff₀ h).mp hi]) (by linarith [(div_lt_iff₀ h).mp hn]))

variable [Finite D] [PPower p D] {a b h k : ℝ} {U V : DShell p D} {X : DRaw p D}

lemma between (j : ℤ) (hx : Between h k X) :
    Between ((p:ℝ)^j * h) ((p:ℝ)^j * k) (frobRaw j X) := by
  have h1 := (frobRaw_le _ _ j).mpr hx.1
  have h2 := (frobRaw_le _ _ j).mpr hx.2
  rw [frobRaw_shift, frobRaw_std] at h1 h2
  exact ⟨h1,h2⟩

lemma lat (j : ℤ) (hx : IsLat X) : IsLat (frobRaw j X) :=
  let ⟨_,_,h⟩ := hx
  ⟨_,_,between j h⟩

omit [Finite D] [PPower p D] in
lemma slide (hp : FPeriodic U) (j : ℤ) (u : ℝ) :
    frobRaw j (U (u + j • logP p)) = U u := by rw [← hp, add_sub_cancel_right]

lemma bounds (hp : FPeriodic U) (hb : BetweenOn h k U a (a + logP p)) (b c : ℝ) :
    BetweenOn h k U b c := by
  intro u _
  obtain ⟨j,hu⟩ := (existsUnique_sub_zsmul_mem_Ioc (logP_pos p) u a).exists
  have e := between (-j) (hb hu)
  have s := slide hp (-j) u
  rw [neg_smul, ← sub_eq_add_neg] at s
  rw [s] at e
  have f (x : ℝ) : (p:ℝ)^(-j) * (x * exp (-(u - j • logP p))) = x * exp (-u) := by
    rw [mul_left_comm, ← exp_period, ← exp_add, neg_smul, neg_sub, ← add_sub_assoc,
      neg_add_cancel, zero_sub]
  rwa [f, f] at e

lemma lands (r : ℝ) : MapsTo (· + r) (Ioc (a-r) (b-r)) (Ioc a b) :=
  fun _ h => ⟨sub_lt_iff_lt_add.mp h.1, le_sub_iff_add_le.mp h.2⟩

lemma step_slide {E : Type} {f : ℝ → E} (r : ℝ) (hs : StepOn f (Ioc a b)) :
    StepOn (fun u => f (u + r)) (Ioc (a-r) (b-r)) := by
  refine hs.comp (lands r) (fun c => (StepOn.mem_Iic (c-r)).congr ?_)
  exact fun _ _ => by rw [mem_Iic, le_sub_iff_add_le]

omit [Finite D] [PPower p D] in
private lemma step (hp : FPeriodic U) (hs : StepOn U (Ioc a (a + logP p))) :
    ∀ b c, StepOn U (Ioc b c) := by
  refine cover (a := a) (logP_pos p) StepOn.mono ?_ ?_
  · intro x y z hx hy
    refine (StepOn.mem_Iic y).split (hx.mono (fun _ h => ⟨h.1.1,h.2⟩))
      (hy.mono (fun _ h => ⟨lt_of_not_ge h.2,h.1.2⟩))
  · exact fun j => ((step_slide (j • logP p) hs).map (frobRaw j)).congr (fun _ _ => slide hp j _)

lemma fgOn (hp : FPeriodic U) (hf : FGOn U a (a + logP p)) (b c : ℝ) : FGOn U b c := by
  have h (u : ℝ) : IsLat (U u) ∧ (U u).FG := by
    obtain ⟨j,hu⟩ := (existsUnique_sub_zsmul_mem_Ioc (logP_pos p) u a).exists
    rw [← slide hp (-j), neg_smul, ← sub_eq_add_neg]
    exact ⟨lat _ (hf.isLat hu), fg (hf.fg hu) _⟩
  exact ⟨step hp hf.step b c, fun u _ => (h u).1, fun u _ => (h u).2⟩

local notation "fb" => fiber p (DA p D)

def Scales (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop :=
  ∀ (j : ℤ) {X Y : DRaw p D}, IsLat X → IsLat Y →
    boxGap p (frobRaw j X) (frobRaw j Y) = (p : ℝ)^j * boxGap p X Y

variable (sc : Scales p D)
include sc

omit [Finite D] [PPower p D] in
lemma scales_rank (j : ℤ) {Y} (hx : IsLat X) (hy : IsLat Y) :
    (fb).rank (frobRaw j X) (frobRaw j Y) = (p:ℝ)^j * (fb).rank X Y := by
  rw [Geometry.rank, Geometry.rank, mul_add]
  exact congrArg₂ _ (sc j hx hy) (sc j hy hx)

lemma slide_approx (hp : FPeriodic U) (hU : IsShellOn U a b) (j : ℤ) :
    ApproxOn U (a - j • logP p) (b - j • logP p) := by
  obtain ⟨W,s,l,ha⟩ := hU.approx
  let r := j • logP p
  refine ⟨_, fun n => (step_slide r (s n)).map (frobRaw j),
    fun n _ hu => lat j (l n _ (lands r hu)), ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc] at ha ⊢
  filter_upwards [(measurePreserving_add_right volume r).quasiMeasurePreserving.ae ha]
    with u ht hu
  have h := lands r hu
  rw [← slide hp j u]
  change Tendsto (fun n => (fb).rank (frobRaw j (W n (u+r))) (frobRaw j (U (u+r)))) _ _
  simp_rw [fun n => scales_rank sc j (l n _ h) (hU.isLat h)]
  exact (mul_zero ((p:ℝ)^j)) ▸ (ht h).const_mul ((p:ℝ)^j)

variable [API]

lemma shell (hp : FPeriodic U) (hU : IsShellOn U a (a + logP p)) :
    ∀ b c, IsShellOn U b c := by
  obtain ⟨_,_,hb⟩ := hU.bounded
  exact cover (a := a) (logP_pos p) IsShellOn.subset ShellFacts.concat
    (fun j => ⟨⟨_,_,bounds hp hb _ _⟩, slide_approx sc hp hU j⟩)

lemma isLat (hp : FPeriodic U) (hU : IsShell U) (u : ℝ) : IsLat (U u) := by
  exact (shell sc hp (a := -logP p) (by rw [neg_add_cancel]; exact hU) (u-1) u).isLat
    ⟨by linarith, le_rfl⟩

lemma gap (hp : FPeriodic U) (hq : FPeriodic V) (hU : IsShell U) (hV : IsShell V) (a : ℝ) :
    gapOn U V a (a + logP p) = gapOn U V (-logP p) 0 := by
  have per : Periodic (fun u => exp u * boxGap p (U u) (V u)) (logP p) := by
    intro u
    dsimp only
    rw [← slide hp 1 u, ← slide hq 1 u, one_smul,
      sc 1 (isLat sc hp hU _) (isLat sc hq hV _), zpow_one, exp_add, exp_logP, mul_assoc]
  have e := per.intervalIntegral_add_eq a (-logP p)
  have L (s : ℝ) : s ≤ s + logP p := le_add_of_nonneg_right (logP_pos p).le
  rw [intervalIntegral.integral_of_le (L _), intervalIntegral.integral_of_le (L _),
    neg_add_cancel] at e
  exact e

lemma facts : PeriodFacts p D where
  frob_ι := frob_ι
  frob_smul := frob_smul
  frob_zero := frob_zero
  frob_add := frob_add
  locFrob_inc := locFrob_inc
  locFrob_smul := locFrob_smul
  locFrob_qmul := locFrob_qmul
  locFrob_zero := locFrob_zero
  locFrob_add := locFrob_add
  locFrob_mem := locFrob_mem
  frobRaw_zero := frobRaw_zero
  frobRaw_add i j U := frobRaw_add U i j
  frobRaw_le j U V := frobRaw_le U V j
  frobRaw_sup j U V := (orderIso j).map_sup U V
  frobRaw_inf j U V := (orderIso j).map_inf U V
  frobRaw_std := frobRaw_std
  frobRaw_shift j t U := frobRaw_shift U j t
  gap_frobRaw := sc
  shell := shell sc
  bounds := bounds
  fg := fgOn
  gap := gap sc

end OAI.NumberTheory.Langlands.Digit.PeriodProof
