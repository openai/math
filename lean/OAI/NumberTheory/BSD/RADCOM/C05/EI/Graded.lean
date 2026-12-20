module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-! Convenient forms of graded EI services. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
universe u

variable {B : Blocks} {v : Dims B} {e b : Euler v}

section Single
variable {L : Type u} [RankLat L] (d : Deg L (Form v))

theorem shiftIncrement_eq (h : Form v) (hbot : d.deg ⊥ = 0) :
    d.shiftIncrement h = (2:ℝ) • h.Q (d.deg ⊤) + total L • h.Q h := by
  rw [shiftIncrement, Form.Q_add_self, Form.Q_comm _ h,
    ← d.total_smul_avg hbot, map_smul, add_assoc, add_sub_cancel_left,
    smul_add, smul_comm (total L)]

@[simp] theorem shiftIncrement_neg_avg :
    d.shiftIncrement (-d.avg) = -(total L • d.avg.Q d.avg) := by
  simp [shiftIncrement]

variable {d}

theorem HasBonus.test (h : d.HasBonus e b) {X Y : Form v}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e X Y + b X Y ≤ Y.dot (d.fd (d.test X).opt) := by
  simpa using h (ι := Empty) (f := fun _ => 0) (by simp) (a := 0) le_rfl hX hY

theorem HasBonus.charge (h : d.HasBonus e b) {x : F L} (hx : d.Adm x)
    {a : ℝ} (ha : 0 ≤ a) {X Y : Form v} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e X Y + b X Y + a * Y.dot (d.fd x) ≤
      Y.dot (d.fd ((d.test X).charge x a).opt) := by
  rw [charge_eq_charges]
  simpa [side] using h (ι := Unit) (f := fun _ => x) (fun _ => hx)
    (a := fun _ => a) (fun _ => ha) hX hY

end Single

section Product
variable {ι : Type*} [Fintype ι] {L : ι → Type u} [∀ i, RankLat (L i)]
    (w : ι → {r : ℝ // 0 < r}) (d : ∀ i, Deg (L i) (Form v))

theorem shiftEuler_eq (e : Euler v) (h : ι → Form v) (hbot : ∀ i, (d i).deg ⊥ = 0) :
    shiftEuler w d e h =
      e + ∑ i, (w i).1 • ((2:ℝ) • (h i).Q ((d i).deg ⊤) + total (L i) • (h i).Q (h i)) := by
  simp_rw [shiftEuler, shiftIncrement_eq (hbot := hbot _)]

theorem bonusEuler_symm : (bonusEuler w d).IsSymm :=
  .sum fun _ _ => .smul _ (.smul _ (Form.bonus_symm _ _))

theorem bonusEuler_sq (p q : Probe v) :
    bonusEuler w d p.sq q.sq =
      p.k q * ∑ i, (w i).1 * total (L i) * ((p.xy q).dot (d i).avg) ^ 2 := by
  simp only [bonusEuler, sum_apply, smul_apply,
    Form.bonus_probe, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bonusEuler_nonneg : (bonusEuler w d).Nonneg := by
  refine Euler.nonneg_iff_probe.mpr fun p q => ?_
  rw [bonusEuler_sq]
  exact mul_nonneg (p.k_nonneg q) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (w i).2.le (total_nonneg _)) (sq_nonneg _))

end Product

variable {L : Type u} [RankLat L] (d : Deg L (Form v)) (c : FChain L)

/-- Block correction from the means of chain layers. -/
def chainBonus : Euler v :=
  ∑ i, c.mass i • (d.means c i).bonus (d.means c i)

theorem chainBonus_eq :
    d.chainBonus c = bonusEuler (fun _ => ⟨1, one_pos⟩) (d.layerD c) := by
  simp only [bonusEuler, one_smul]; rfl

theorem chainBonus_symm : (d.chainBonus c).IsSymm :=
  chainBonus_eq d c ▸ bonusEuler_symm _ _

theorem chainBonus_nonneg : (d.chainBonus c).Nonneg :=
  chainBonus_eq d c ▸ bonusEuler_nonneg _ _

theorem chainBonus_sq (p q : Probe v) :
    d.chainBonus c p.sq q.sq =
      p.k q * ∑ i, c.mass i * ((p.xy q).dot (d.means c i)) ^ 2 := by
  rw [chainBonus_eq, bonusEuler_sq]
  simp only [one_mul]
  rfl

variable {d c} [GradedEI.{u}]

theorem EBase.grade_bonus (hd : d.EBase) (hc : d.ChainReg c) (h : (d.grade c).EIGood e) :
    (d.grade c).HasBonus e (d.chainBonus c) := by
  have base i : (d.layerD c i).EBase := ⟨hd.interval (hc.lo i), hc.hi i⟩
  rw [chainBonus_eq]
  intro ι _ f hf
  exact GradedEI.bonus (d := d.layerD c) (w := fun _ => ⟨1, one_pos⟩) base h hf

/-- To get good EI on a grading, it suffices to check the energy system
axioms there. See also `Energy.PDBound` for growth from a single PD test. -/
theorem EI.grade_of_system (hd : d.EI e) (hc : d.ChainReg c)
    (hs : (d.grade c).ESystem) :
    (d.grade c).EIGood e where
  toESystem := hs
  symm := hd.symm
  ineq := GradedEI.grade hd.toEBase hd.ineq hc

end OAI.NumberTheory.BSD.RADCOM.Deg
