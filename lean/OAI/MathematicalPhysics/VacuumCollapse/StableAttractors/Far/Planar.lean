module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-!
# The two planar models

Common proof of nondegeneracy for `Fifth.Relay.model` (xz)
and `Fifth.Send.quartet` (yz). The unified formula here gives
both by definitional equality.
This keeps the coordinate formulas directly available from their own
lightweight definition files (which do not depend on the proofs here).

The spatial directions are the same up to swapping x and y:
two opposite pairs, along the diagonal and the z-axis respectively.
The `e₁`, `e₂` fields complete an oriented orthonormal frame;
in particular we take one transverse to the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Planar

set_option autoImplicit false

open scoped Entries Price

def s := Real.sqrt 2 / 2
lemma pos : 0 < s := by unfold s; positivity
lemma sq : s ^ 2 = 1/2 := by norm_num [s, div_pow]
lemma lt : s < 0.75 := by unfold s; price

variable (yz : Bool)

def ray (x z : ℝ) : Label where
  dir := ![if yz then 0 else x, if yz then x else 0, z]
  freq := 1
  e₁ := if yz then ![1, 0, 0] else ![z, 0, -x]
  e₂ := if yz then ![0, z, -x] else ![0, 1, 0]

def model : Collision 3 :=
  ⟨![ray yz s s, ray yz (-s) (-s), ray yz 0 (-1)], ray yz 0 1⟩

private theorem ray_ok {x z : ℝ} (h : x^2 + z^2 = 1) : (ray yz x z).Ok := by
  refine ⟨one_pos, ?_⟩
  cases yz <;>
    entries (defs := [Mat.IsRot, Label.rows, Label.dir, Label.e₁, Label.e₂, ray]) [h]

private theorem anti : StrictAnti (fun i => ((model yz).leaf i).dir 2) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  fin_cases i
  · exact (neg_neg_of_pos pos).trans pos
  · exact neg_lt_neg (lt.trans (by norm_num))

lemma height (i : Fin 3) : ((model yz).leaf i).dir 2 ≤ 0.75 :=
  ((anti yz).antitone (Fin.zero_le i)).trans lt.le

lemma ok : (model yz).Ok where
  arity := .inl rfl
  leaf i := by
    fin_cases i <;> apply ray_ok <;> price only [sq]
  out := ray_ok _ (by norm_num)
  inj _ _ e := (anti yz).injective (congrFun e 2)
  sep i e := by
    have h := height yz i
    rw [e] at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0.75) h
  resonance := by
    rw [Fin.sum_univ_three]
    change (1 : ℤ) • (ray yz s s).cov + (1 : ℤ) • (ray yz (-s) (-s)).cov +
      (-1 : ℤ) • (ray yz 0 (-1)).cov = (ray yz 0 1).cov
    simp only [one_smul, neg_smul]
    cases yz <;> entries (defs := [Label.cov, Label.dir, Label.freq, ray])

lemma freq (i : RayId 3) : ((model yz).atLeg i).freq = 1 := by
  cases i with
  | none => rfl
  | some j => fin_cases j <;> rfl

theorem generic : (model yz).Generic := by
  apply generic_of_cubic_com _ (ok _) (freq _)
  · cases yz <;> ext i <;> fin_cases i <;> simp [model, ray]
  · cases yz <;> ext i <;> fin_cases i <;> simp [model, ray]
  · have hi : Irrational s := by
      simpa [s] using irrational_sqrt_two.div_natCast (m := 2) (by decide)
    cases yz <;> simpa [dotProduct, Fin.sum_univ_three, model, ray] using hi.neg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Planar
