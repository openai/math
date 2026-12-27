module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CashCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.PadPrim

/-! Using credits for allowances and pads for removals. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P4.RibbonPads P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace P2.Seam

/-- Witness for credit. -/
private def witness (p : Seam) (d : ℝ) : SwitchPair Seam :=
  let t := unitPair (d⁻¹ • p)
  ⟨fun b => d • t.plus b, fun b => d • t.minus b⟩

variable (p : Seam) (d : ℝ)

private lemma witness_part (b) :
    (witness p d).part b = d • (unitPair (d⁻¹ • p)).part b := by
  rw [SwitchPair.part, SwitchPair.part, smul_add]; rfl

private lemma witness_total :
    (witness p d).total = d • (unitPair (d⁻¹ • p)).total := by
  simp [SwitchPair.total,witness_part,smul_add]

private lemma witness_fits (hd : 0 < d) : (witness p d).Fits p := by
  have h := unitPair_fits (d⁻¹ • p)
  refine ⟨fun b => smul_nonneg hd.le (h.plus_nonneg b), fun b => smul_nonneg hd.le (h.minus_nonneg b),
    fun b => ?_, fun b => ?_, ?_⟩
  · simpa only [witness,smul_sub,smul_inv_smul₀ hd.ne'] using smul_mem_nulls d (h.plus_packet b)
  · simpa only [witness,smul_add,smul_inv_smul₀ hd.ne'] using smul_mem_nulls d (h.minus_packet b)
  · rw [witness_part,witness_part]
    intro z
    rcases h.apart_parts z with hz|hz <;> simp [hz]

private lemma witness_fwd (hd : 0 < d) :
    mass (witness p d).total ≤ d := by
  rw [witness_total,mass_eq,toProfile_smul,Profile.mu_smul]
  exact mul_le_of_le_one_right hd.le (unitPair_mu _)

private lemma witness_rev : mass (rev (witness p d).total) ≤ p.credit d := by
  rw [witness_total,mass_rev,toProfile_smul,Profile.nu_smul]
  exact le_max_right ..


lemma credit_allowance (hd : 0 < d) :
    ∃ a b, Allowance p a b ∧ a ≤ d ∧ b ≤ p.credit d :=
  ⟨_,_,⟨_,witness_fits _ _ hd,rfl,rfl⟩,witness_fwd _ _ hd,witness_rev ..⟩

end P2.Seam

variable {I : Type} {u : I → ℝ}

lemma P2.Ctrl.credit_allowance (p : Ctrl u Seam) (d : Ctrl u ℝ)
    (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    ∃ a b, Allowance p a b ∧ a ≤ d ∧ ∀ i, b i ≤ (p i).credit (d i) := by
  have t := unitPair_ctrl (p.controlled.seam_smul hi)
  have h : SwitchPair.Controlled u (fun i => (p i).witness (d i)) :=
    ⟨fun b => (t.plus b).seam_smul d.controlled, fun b => (t.minus b).seam_smul d.controlled⟩
  refine ⟨_,_,⟨h.bundle, h.fits (fun i => Seam.witness_fits _ _ (hd i)), rfl,rfl⟩, ?_, ?_⟩
  · exact fun i => Seam.witness_fwd _ _ (hd i)
  · exact fun i => Seam.witness_rev ..

namespace P4.Spoke

variable (w : Spoke) {d : ℝ}

lemma pad_nonneg (hd : 0 ≤ d) : 0 ≤ w.pad d := smul_nonneg hd (unitPad_nonneg _ _)

lemma pad_nulls (hd : 0 < d) : w.pad d - w.seam ∈ nulls Seam := by
  simpa only [pad,smul_sub,smul_inv_smul₀ hd.ne'] using
    Seam.smul_mem_nulls d (unitPad_nulls (d⁻¹ • w.seam) w.reach)

variable (d)

@[simp] lemma pad_mu : (w.pad d).mu = d := by
  rw [pad, Seam.toProfile_smul, Profile.mu_smul, unitPad_mu, mul_one]

lemma pad_mass : P2.mass (w.pad d) = d := w.pad_mu d

lemma pad_atLevel {F} (h : w.seam.AtLevel F) : (w.pad d).AtLevel F :=
  (unitPad_atLevel _ _ (h.smul _)).smul _

lemma abs_le_reach {z} (h : w.seam z ≠ 0) : |z.t| ≤ w.reach := by
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  exact abs_le'.mpr ⟨le_max_of_le_right (seam_mem h).2, le_max_of_le_left
    (neg_le_neg (seam_mem h).1)⟩

private lemma pad_ne {z} (h : w.pad d z ≠ 0) :
    unitPad (d⁻¹ • w.seam) w.reach z ≠ 0 :=
  fun e => h (by simp [pad,e])

lemma pad_below {z} (h : w.pad d z ≠ 0) : z.t ≤ w.stop d :=
  unitPad_below _ _ _ (w.pad_ne d h)

lemma pad_far {z} (h : w.pad d z ≠ 0) : w.reach + 1 ≤ |z.t| :=
  unitPad_far _ _ _ (w.pad_ne d h)

lemma pad_apart : apart (w.pad d) w.seam := by
  intro z
  by_contra! h
  linarith only [w.pad_far d h.1, w.abs_le_reach h.2]

open Rx in
lemma guards_lock (hd : 0 ≤ d) (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
    Guards (ofSeam (w.pad d)) (ofX (s • Pole.atBase v)) (w.lock d v s • Pole.atBase v) :=
  Seam.guards_price (w.pad_nonneg hd) (fun _ => w.pad_below d) _ hs

end P4.Spoke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
