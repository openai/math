module

public import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.Engine


namespace OAI.Analysis.AsymptoticField

public section

namespace SequenceGrowth.GrowthTac.Seq

open LossCone

variable [Scale] {E F : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, SeminormedAddCommGroup (F i)]
variable (c : LossCone) {x y : ∀ i, E i} {a b : RepresentativeSequence ℝ}

/-! ## Input relations -/

theorem growth_iff : x ≼ a ↔ fine.Below x a := fine_growth.symm

theorem smaller_iff : x ≺ a ↔ ¬ fine.Below a x :=
  fine_smaller.symm.trans not_below.symm

theorem bounded_iff : x ≲ a ↔ arch.Below x a := arch_boundedBy.symm

theorem poly_iff : PolyGrowth x ↔ coarse.Below x (1 : RepresentativeSequence ℝ) := by
  simp only [Below, val_unit, coarse_polyGrowth]

theorem rapid_iff : Rapid x ↔ ¬ coarse.Below (1 : RepresentativeSequence ℝ) x := by
  rw [not_below]
  simp only [val_unit, coarse_rapid]

theorem of_le (ha : Ev i, 0 ≤ a i) (h : Ev i, a i ≤ b i) :
    sharp.Below a b := by
  rw [sharp_below]
  internal i
  exact (abs_of_nonneg ha).le.trans (h.trans (le_abs_self _))

theorem of_lt (ha : Ev i, 0 ≤ a i) (h : Ev i, a i < b i) :
    ¬ sharp.Below b a := by
  rw [sharp_below, ← holds_not]
  internal i
  exact not_le.mpr ((abs_of_nonneg ha).trans_lt (h.trans_le (le_abs_self _)))

theorem of_eq (h : Ev i, x i = y i) :
    Ev i, c.val x i = c.val y i :=
  c.val_congr (h.mono fun _ he => congrArg _ he)

section
variable {G : ℕ → Type*} [∀ i, NormedAddCommGroup (G i)] {z : ∀ i, G i}

theorem of_ne (h : Ev i, ¬ z i = 0) :
    Ev i, 0 < c.val z i :=
  h.mono fun _ he => (c.val_pos ..).mpr (norm_pos_iff.mpr he)

theorem of_ne' (h : Ev i, ¬ 0 = z i) :
    Ev i, 0 < c.val z i :=
  of_ne c (h.mono fun _ he => Ne.symm he)
end

/-! ## Algebraic operations -/

theorem zero :
    Ev i, c.val (fun j => (0 : E j)) i = 0 :=
  holds_of_all fun _ => (c.val_eq_zero ..).mpr (norm_zero)

theorem norm_eq :
    Ev i, c.val (fun j => ‖x j‖) i = c.val x i :=
  c.val_congr (holds_of_all fun _ => norm_norm _)

theorem mag_eq :
    Ev i, c.val (fun j => mag x j) i = c.val x i :=
  norm_eq c

theorem abs_eq :
    Ev i, c.val (fun j => |a j|) i = c.val a i :=
  norm_eq c (x := a)

theorem abs_pi_eq :
    Ev i, c.val (fun j => |a| j) i = c.val a i :=
  abs_eq c

theorem neg_eq :
    Ev i, c.val (fun j => -x j) i = c.val x i :=
  c.val_congr (holds_of_all fun _ => norm_neg _)

theorem max_eq (ha : Ev i, 0 ≤ a i) (hb : Ev i, 0 ≤ b i) :
    Ev i, c.val (fun j => max (a j) (b j)) i = max (c.val a i) (c.val b i) := by
  apply c.val_max
  internal i
  simp only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  exact abs_of_nonneg (ha.trans (le_max_left ..))

theorem min_eq (ha : Ev i, 0 ≤ a i) (hb : Ev i, 0 ≤ b i) :
    Ev i, c.val (fun j => min (a j) (b j)) i = min (c.val a i) (c.val b i) := by
  apply c.val_min
  internal i
  simp only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  exact abs_of_nonneg (le_min ha hb)

private theorem triangle {z : ∀ i, E i} (h : ∀ i, ‖z i‖ ≤ ‖x i‖ + ‖y i‖) :
    Ev i, c.val z i ≤ c.val (fun _ => (2 : ℝ)) i * max (c.val x i) (c.val y i) := by
  let m : RepresentativeSequence ℝ := fun j => max ‖x j‖ ‖y j‖
  have hm j : ‖m j‖ = m j := abs_of_nonneg ((norm_nonneg _).trans (le_max_left ..))
  have hmax := c.val_max (u := x) (v := y) (holds_of_all hm)
  have hmul := c.val_mul_le (u := fun _ => (2 : ℝ)) (v := m) (w := z)
    (holds_of_all fun i => by
      rw [hm, Real.norm_ofNat, two_mul]
      exact (h i).trans (add_le_add (le_max_left ..) (le_max_right ..)))
  internal i
  rw [← hmax]
  exact hmul

theorem add_le :
    Ev i, c.val (fun j => x j + y j) i ≤ c.val (fun _ => (2 : ℝ)) i *
      max (c.val x i) (c.val y i) :=
  triangle c (fun _ => norm_add_le ..)

theorem sub_le :
    Ev i, c.val (fun j => x j - y j) i ≤ c.val (fun _ => (2 : ℝ)) i *
      max (c.val x i) (c.val y i) :=
  triangle c (fun _ => norm_sub_le ..)

theorem add_ge (ha : Ev i, 0 ≤ a i) (hb : Ev i, 0 ≤ b i) :
    Ev i, c.val (fun j => a j + b j) i ≥ max (c.val a i) (c.val b i) := by
  simp only [ge_iff_le, max_le_iff, holds_and]
  constructor <;> apply c.val_mono
  · internal i
    rw [Real.norm_eq_abs, abs_of_nonneg ha]
    exact (le_add_of_nonneg_right hb).trans (le_abs_self _)
  · internal i
    rw [Real.norm_eq_abs, abs_of_nonneg hb]
    exact (le_add_of_nonneg_left ha).trans (le_abs_self _)

theorem sqrt_eq (ha : Ev i, 0 ≤ a i) :
    Ev i, c.val (fun j => Real.sqrt (a j)) i = Real.sqrt (c.val a i) := by
  simp only [Real.sqrt_eq_rpow]
  apply c.val_rpow_eq
  internal i
  simp only [Real.norm_eq_abs, abs_of_nonneg ha]
  exact abs_of_nonneg (Real.rpow_nonneg ha _)

theorem rpow_eq (t : ℝ) (ha : Ev i, 0 ≤ a i) :
    Ev i, c.val (fun j => a j ^ t) i = c.val a i ^ t := by
  apply c.val_rpow_eq
  internal i
  simp only [Real.norm_eq_abs, abs_of_nonneg ha]
  exact abs_of_nonneg (Real.rpow_nonneg ha _)

theorem smul_eq [∀ i, SMul (E i) (F i)] [∀ i, NormSMulClass (E i) (F i)]
    (z : ∀ i, F i) :
    Ev i, c.val (fun j => x j • z j) i = c.val x i * c.val z i :=
  c.val_mul_eq (holds_of_all fun _ => norm_smul ..)

theorem smul_le [∀ i, SMulZeroClass (E i) (F i)] [∀ i, IsBoundedSMul (E i) (F i)]
    (z : ∀ i, F i) :
    Ev i, c.val (fun j => x j • z j) i ≤ c.val x i * c.val z i :=
  c.val_mul_le (holds_of_all fun _ => norm_smul_le ..)

theorem mul_eq [∀ i, Mul (E i)] [∀ i, NormMulClass (E i)] :
    Ev i, c.val (fun j => x j * y j) i = c.val x i * c.val y i :=
  c.val_mul_eq (holds_of_all fun _ => norm_mul ..)

theorem one [∀ i, One (E i)] [∀ i, NormOneClass (E i)] :
    Ev i, c.val (fun j => (1 : E j)) i = 1 := by
  simpa only [c.val_unit] using (c.val_congr (u := fun j => (1 : E j))
    (v := (1 : RepresentativeSequence ℝ)) (holds_of_all fun _ => by simp))

variable {R : ℕ → Type*}

theorem mul_le [∀ i, NonUnitalSeminormedRing (R i)] (u v : ∀ i, R i) :
    Ev i, c.val (fun j => u j * v j) i ≤ c.val u i * c.val v i :=
  c.val_mul_le (holds_of_all fun _ => norm_mul_le ..)

section
variable [∀ i, SeminormedRing (R i)] [∀ i, NormOneClass (R i)]

theorem pow_eq [∀ i, NormMulClass (R i)] (u : ∀ i, R i) (n : ℕ) :
    Ev i, c.val (fun j => u j ^ n) i = c.val u i ^ n := by
  simpa only [Real.rpow_natCast] using (c.val_rpow_eq (u := u) (v := fun j => u j ^ n) (a := n)
    (holds_of_all fun _ => by rw [Real.rpow_natCast, norm_pow]))

theorem pow_le (u : ∀ i, R i) (n : ℕ) :
    Ev i, c.val (fun j => u j ^ n) i ≤ c.val u i ^ n := by
  simpa only [Real.rpow_natCast] using (c.val_rpow_le (u := u) (v := fun j => u j ^ n) (a := n)
    (holds_of_all fun _ => by rw [Real.rpow_natCast]; exact norm_pow_le ..))
end

section
variable [∀ i, NormedDivisionRing (R i)] (u v : ∀ i, R i)

theorem zpow_eq (n : ℤ) :
    Ev i, c.val (fun j => u j ^ n) i = c.val u i ^ n := by
  simpa only [Real.rpow_intCast] using (c.val_rpow_eq (u := u) (v := fun j => u j ^ n) (a := n)
    (holds_of_all fun _ => by rw [Real.rpow_intCast, norm_zpow]))

theorem inv_eq : Ev i, c.val (fun j => (u j)⁻¹) i = (c.val u i)⁻¹ := by simpa using zpow_eq c u (-1)

theorem div_eq : Ev i, c.val (fun j => u j / v j) i = c.val u i / c.val v i := by
  have hmul := mul_eq c (x := u) (y := fun j => (v j)⁻¹)
  have hinv := inv_eq c v
  simp only [div_eq_mul_inv]
  internal i
  rw [hmul, hinv]
end

/-! ## Standard constants & scale -/

/-- Idempotence is convenient for inferring value one from nonvanishing
(using multiplicative reasoning rather than a disjunction). -/
theorem fixed (hc : c.Absorbs) {α : Type*} [SeminormedAddCommGroup α] (r : α) :
    Ev i, c.val (fun _ => r) i ≤ 1 ∧
      c.val (fun _ => r) i ^ 2 = c.val (fun _ => r) i := by
  rcases (norm_nonneg r).eq_or_lt with h | h
  · internal i
    rw [(c.val_eq_zero ..).mpr h.symm]
    simp
  · have hr := c.val_const_eq hc r h
    internal i
    rw [hr]
    simp

theorem scale (hc : ¬ c.ok 1) (t : ℝ) :
    Ev i, c.val (fun j => scalePower t j) i = Real.exp t :=
  holds_of_all (c.val_scalePower_exp hc t)

theorem scale' (hc : c.ok 1) (t : ℝ) :
    Ev i, c.val (fun j => scalePower t j) i = 1 :=
  holds_of_all (c.val_scalePower_one hc t)

theorem scale_n :
    Ev i, c.val (fun j => Scale.n j) i = c.val (scalePower 1) i :=
  c.val_congr (holds_of_all fun _ => by rw [scalePower_one])

theorem numeral (hc : c.Absorbs) (n : ℕ) [n.AtLeastTwo] :
    Ev i, c.val (fun _ => (OfNat.ofNat n : ℝ)) i = 1 :=
  c.val_const_eq hc _ (norm_pos_iff.mpr Nat.ofNat_pos.ne')

theorem numeral_sharp (n : ℕ) [n.AtLeastTwo] :
    Ev i, sharp.val (fun _ => (OfNat.ofNat n : ℝ)) i > 1 := by
  have h := of_lt (a := (1 : RepresentativeSequence ℝ)) (b := fun _ => OfNat.ofNat n)
    (holds_of_all fun _ => zero_le_one) (holds_of_all fun _ => Nat.one_lt_ofNat)
  simpa only [val_unit] using not_below.mp h

/-! ## Products -/

theorem pair (z : ∀ i, F i) :
    Ev i, c.val (fun j => (x j, z j)) i = max (c.val x i) (c.val z i) :=
  c.val_max (holds_of_all fun _ => rfl)

theorem fst (p : ∀ i, E i × F i) :
    Ev i, c.val (fun j => (p j).1) i ≤ c.val p i :=
  c.val_mono (holds_of_all fun _ => le_max_left ..)

theorem snd (p : ∀ i, E i × F i) :
    Ev i, c.val (fun j => (p j).2) i ≤ c.val p i :=
  c.val_mono (holds_of_all fun _ => le_max_right ..)

theorem dist_eq :
    Ev i, c.val (fun j => dist (x j) (y j)) i = c.val (fun j => x j - y j) i :=
  c.val_congr (holds_of_all fun _ => by rw [dist_eq_norm, norm_norm])

/-! ## Discharging nonnegativity -/

section
omit [Scale]
theorem nn_step_le (ha : Ev i, 0 ≤ a i) (h : Ev i, a i ≤ b i) :
    Ev i, 0 ≤ b i := by internal i; exact ha.trans h

theorem nn_step_lt (ha : Ev i, 0 ≤ a i) (h : Ev i, a i < b i) :
    Ev i, 0 ≤ b i := nn_step_le ha (h.mono fun _ hi => hi.le)

theorem nn_zero : Ev _i, 0 ≤ (0 : ℝ) := holds_of_all fun _ => le_rfl

theorem nn_one : Ev _i, 0 ≤ (1 : ℝ) := holds_of_all fun _ => zero_le_one

theorem nn_numeral (n : ℕ) [n.AtLeastTwo] : Ev _i, 0 ≤ (OfNat.ofNat n : ℝ) :=
  holds_of_all fun _ => Nat.ofNat_pos.le

theorem nn_norm : Ev i, 0 ≤ ‖x i‖ := holds_of_all fun _ => norm_nonneg _
theorem nn_dist : Ev i, 0 ≤ dist (x i) (y i) := holds_of_all fun _ => dist_nonneg
theorem nn_mag : Ev i, 0 ≤ mag x i := nn_norm
theorem nn_abs : Ev i, 0 ≤ |a i| := holds_of_all fun _ => abs_nonneg _
theorem nn_abs_pi : Ev i, 0 ≤ |a| i := nn_abs

theorem nn_sqrt : Ev i, 0 ≤ Real.sqrt (a i) := holds_of_all fun _ => Real.sqrt_nonneg _
theorem nn_exp : Ev i, 0 ≤ Real.exp (a i) := holds_of_all fun _ => (Real.exp_pos _).le
theorem nn_sq : Ev i, 0 ≤ (a i)^2 := holds_of_all fun _ => sq_nonneg _
theorem nn_cast (n : RepresentativeSequence ℕ) :
    Ev i, 0 ≤ (n i : ℝ) := holds_of_all fun _ => Nat.cast_nonneg _

variable (ha : Ev i, 0 ≤ a i) (hb : Ev i, 0 ≤ b i)

section
include ha
theorem nn_inv : Ev i, 0 ≤ (a i)⁻¹ := by internal i; exact inv_nonneg.mpr ha
theorem nn_rpow (t : RepresentativeSequence ℝ) :
    Ev i, 0 ≤ a i ^ t i := by internal i; exact Real.rpow_nonneg ha _
theorem nn_pow (n : RepresentativeSequence ℕ) :
    Ev i, 0 ≤ a i ^ n i := by internal i; exact pow_nonneg ha _
theorem nn_zpow (n : RepresentativeSequence ℤ) :
    Ev i, 0 ≤ a i ^ n i := by internal i; exact zpow_nonneg ha _
theorem nn_max_left : Ev i, 0 ≤ max (a i) (b i) := by internal i; exact ha.trans (le_max_left ..)
end

include hb in
theorem nn_max_right : Ev i, 0 ≤ max (a i) (b i) := by internal i; exact hb.trans (le_max_right ..)

include ha hb
theorem nn_min : Ev i, 0 ≤ min (a i) (b i) := by internal i; exact le_min ha hb
theorem nn_add : Ev i, 0 ≤ a i + b i := by internal i; exact add_nonneg ha hb
theorem nn_mul : Ev i, 0 ≤ a i * b i := by internal i; exact mul_nonneg ha hb
theorem nn_smul : Ev i, 0 ≤ a i • b i := nn_mul ha hb
theorem nn_div : Ev i, 0 ≤ a i / b i := by internal i; exact div_nonneg ha hb
end

theorem nn_scalePower : Ev i, 0 ≤ scalePower (a i) i := holds_of_all fun _ => (scalePower_pos ..).le
theorem nn_n : Ev i, 0 ≤ Scale.n i := holds_of_all fun _ => (Scale.pos _).le

end SequenceGrowth.GrowthTac.Seq

end

/-! ## Tactic -/

public meta section

namespace SequenceGrowth.GrowthTac

open Lean Meta

namespace Seq

open LossCone

def precisions : Array Precision := #[
  ⟨`sharp, ``sharp, [``sharp_one], ``sharp_refines_arch⟩,
  ⟨`arch, ``arch, [``arch_one, ``arch_absorbs], ``arch_refines_fine⟩,
  ⟨`fine, ``fine, [``fine_one, ``fine_absorbs], ``fine_refines_coarse⟩,
  ⟨`coarse, ``coarse, [``coarse_one, ``coarse_absorbs], .anonymous⟩
]

def bridges : List Bridge := [
  ⟨``Growth, `fine, ``growth_iff⟩,
  ⟨``Smaller, `fine, ``smaller_iff⟩,
  ⟨``BoundedBy, `arch, ``bounded_iff⟩,
  ⟨``PolyGrowth, `coarse, ``poly_iff⟩,
  ⟨``Rapid, `coarse, ``rapid_iff⟩
]

def rules : Name → List Name
  | ``norm => [``norm_eq]
  | ``mag => [``mag_eq]
  | ``dist => [``dist_eq]
  | ``abs => [``abs_eq, ``abs_pi_eq]
  | ``Neg.neg => [``neg_eq]
  | ``Max.max => [``max_eq]
  | ``Min.min => [``min_eq]
  | ``HAdd.hAdd => [``add_le]
  | ``HSub.hSub => [``sub_le]
  | ``Real.sqrt => [``sqrt_eq]
  | ``HPow.hPow => [``pow_eq, ``pow_le, ``zpow_eq, ``rpow_eq]
  | ``HMul.hMul => [``mul_eq, ``mul_le]
  | ``HSMul.hSMul => [``smul_eq, ``smul_le]
  | ``HDiv.hDiv => [``div_eq]
  | ``Inv.inv => [``inv_eq]
  | ``scalePower => [``scale, ``scale']
  | ``Scale.n => [``scale_n]
  | ``OfNat.ofNat => [``zero, ``one, ``numeral, ``numeral_sharp]
  | ``Prod.mk => [``pair]
  | ``Prod.fst => [``fst]
  | ``Prod.snd => [``snd]
  | _ => []

def groups (op : Op) : List (List Name) :=
  let fixed := if op.constant && op.mode != `sharp then [``fixed] else []
  let primary := rules op.head
  if op.head == ``OfNat.ofNat then
    [primary ++ fixed]
  else if op.head == ``HAdd.hAdd then
    [primary, [``add_ge], fixed]
  else
    [primary, fixed]

def nnRules : Name → List Name
  | ``norm => [``nn_norm]
  | ``mag => [``nn_mag]
  | ``dist => [``nn_dist]
  | ``abs => [``nn_abs, ``nn_abs_pi]
  | ``Max.max => [``nn_max_left, ``nn_max_right]
  | ``Min.min => [``nn_min]
  | ``HAdd.hAdd => [``nn_add]
  | ``Real.sqrt => [``nn_sqrt]
  | ``Real.exp => [``nn_exp]
  | ``HPow.hPow => [``nn_sq, ``nn_pow, ``nn_zpow, ``nn_rpow]
  | ``HMul.hMul => [``nn_mul]
  | ``HSMul.hSMul => [``nn_smul]
  | ``HDiv.hDiv => [``nn_div]
  | ``Inv.inv => [``nn_inv]
  | ``scalePower => [``nn_scalePower]
  | ``Scale.n => [``nn_n]
  | ``Nat.cast => [``nn_cast]
  | ``OfNat.ofNat => [``nn_zero, ``nn_one, ``nn_numeral]
  | _ => []

def kit : Kit where
  chain := precisions
  bridges := bridges
  defaultMode := `fine
  rep? := none
  leRule := ``of_le
  ltRule := ``of_lt
  eqRules := [``of_eq]
  neRules := [``of_ne, ``of_ne']
  rules := groups
  nnRules := nnRules
  nnStepLe := ``nn_step_le
  nnStepLt := ``nn_step_lt

end Seq

/-- Metaprogramming entry point for `growth`. No metavariables. -/
def prove (goal : Expr) (facts : Array Expr) (mode : Name := `auto) : MetaM Expr :=
  Seq.kit.prove goal facts mode

elab &"growth" args:growthArgs : tactic =>
  Seq.kit.tactic `growth args

end SequenceGrowth.GrowthTac

end

end OAI.Analysis.AsymptoticField
