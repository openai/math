module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Axial.Grade
public import OAI.NumberTheory.Langlands.Concave.Debit

/-!
# Ledger with shift coefficients and reference

Optimization after an extra squared distance penalty.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

open scoped NNReal

structure Pack (L H : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H] extends Load L H where
  α : ℝ
  β : ℝ
  tax : 0 ≤ a*α+b*β
  x : Score2 L

namespace Pack

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L] [NormedAddCommGroup H]
    (P : Pack L H)

def τ := P.a*P.α+P.b*P.β
def obj := (P.F.debit 1 P.x).debit P.τ 0

lemma obj_apply (z) : P.obj z = Guard.obj P.pair P.a P.b P.τ P.x z := by
  rw [obj, Concave.debit_apply (show 0 ≤ P.τ from P.tax),
    Concave.debit_apply zero_le_one, one_mul, dist_comm 0]
  rfl

variable (ρ : ℝ≥0) (y : Score2 L)
def k : ℝ≥0 := 1 + ⟨P.τ,P.tax⟩ + ρ
lemma k_eq : (P.k ρ:ℝ) = 1 + P.τ + ρ := rfl
lemma kpos : 0 < P.k ρ := by unfold k; positivity

def A := Augment P.D P.x y ρ (P.k ρ)
def z := (P.A ρ y).hn2
def speed := ρ * dist y (P.z ρ y)

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]


lemma Al2 : (P.A ρ y).hn.L2 := Augment.l2 P.D P.x y _ _ P.l2
lemma A_dom : (P.A ρ y).potential.dom = P.obj.dom :=
  (Augment.dom P.D P.x y _ _ P.l2 (P.kpos ρ)).trans P.same.1.symm
lemma mem : P.z ρ y ∈ P.obj.dom :=
  P.A_dom ρ y ▸ ((P.A ρ y).pf (P.Al2 _ _)).hn_mem

lemma Areg (i) : (P.A ρ y).Regular i ↔ P.Regular i :=
  (Augment.regular P.D P.x y _ _ P.l2 (P.kpos ρ) i).trans P.regular

private lemma value {w} (hw : w ∈ P.obj.dom) :
    P.obj w - ρ * dist y w ^ 2 / 2 =
      P.k ρ * ((P.A ρ y).potential w - dist w 0 ^ 2 / 2) -
      (dist P.x 0 ^ 2 + ρ * dist y 0 ^ 2) / 2 := by
  rw [A,mul_sub, Augment.val _ _ _ _ _ P.l2 (P.kpos ρ) (P.same.mem_iff.mp hw),
    ← P.same.2 hw, obj, Concave.debit_apply (show 0 ≤ P.τ from P.tax),
    Concave.debit_apply zero_le_one, dist_sq_eq P.x w, dist_sq_eq y w, dist_comm 0, k_eq]
  ring

lemma optimum {w} (hw : w ∈ P.obj.dom) :
    P.obj w - ρ * dist y w ^ 2 / 2 ≤
      P.obj (P.z ρ y) - ρ * dist y (P.z ρ y) ^ 2 / 2 := by
  rw [P.value _ _ hw, P.value _ _ (P.mem ρ y)]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (P.k ρ).coe_nonneg) _
  have l := P.Al2 ρ y
  have h := (P.A ρ y).pf l
  have e := h.major (show w ∈ (P.A ρ y).potential.dom by rwa [A_dom])
  rw [← Score2.pairing_eq] at e
  rw [z,h.hn_val,← Axial.norm_sq l]
  linarith only [e, dist_sq_eq (P.A ρ y).hn2 w, sq_nonneg (dist (P.A ρ y).hn2 w)]

lemma slope_obj : P.obj.SlopeLe (P.z ρ y) (P.speed ρ y) := by
  have g : (P.obj.debit ρ y).SlopeLe (P.z ρ y) 0 := by
    refine ⟨P.mem _ _, le_rfl, fun w hw => ?_⟩
    rw [Concave.debit_apply ρ.coe_nonneg, Concave.debit_apply ρ.coe_nonneg,
      zero_mul, sub_nonpos]
    exact P.optimum ρ y hw
  simpa [speed] using g.undebit ρ.coe_nonneg

lemma slope :
    P.F.SlopeLe (P.z ρ y)
      (P.speed ρ y + P.τ * dist 0 (P.z ρ y) + dist P.x (P.z ρ y)) := by
  have s := P.slope_obj ρ y
  unfold obj at s
  simpa only [one_mul] using
    ((s.undebit (show 0 ≤ P.τ from P.tax)).undebit zero_le_one)

lemma prox (h : 0 < ρ) : P.z ρ y = P.obj.prox (ρ:ℝ)⁻¹ y := by
  refine (P.obj.prox_eq_of_best (inv_pos.mpr (show (0:ℝ)<ρ from h)) y
    (P.mem ρ y) (fun w hw => ?_)).symm
  convert P.optimum ρ y hw using 1 <;> ring_nf <;> rw [inv_inv]
