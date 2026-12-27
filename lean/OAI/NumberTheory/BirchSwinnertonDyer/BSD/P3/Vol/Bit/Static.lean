module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BitBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Single.Single

/-!
# Bit lemma in depth zero

See `Bit.Controlled.exp`, `.exp_tail`. For depth matrices, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Propagation.Depth`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol.Bit

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I : Type*} {X : I → C}

def Controlled (u : I → ℝ) (B : ∀ i, Bit (X i)) : Prop :=
  Weight (fun p : I × ℕ => |u p.1| + ell p.2) (fun _ => 0)
    (fun p => (B p.1).bit p.2)

namespace Controlled

variable {u : I → ℝ} {B : ∀ i, Bit (X i)}

lemma bit (h : Controlled u B) :
    Weight (fun p : I × ℕ => |u p.1| + ell p.2) (fun _ => 0)
      (fun p => (B p.1).bit p.2) := h

lemma bit_at (h : Controlled u B) {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    Weight u (fun _ => 0) (fun i => (B i).bit (n i)) :=
  (h.bit.reindex fun i => (i,n i)).mono ((Poly.refl u).abs.add hn.ell)

lemma mono (h : Controlled u B) {v : I → ℝ} (hu : Poly v u) :
    Controlled v B :=
  h.bit.mono (by growth_bound)

lemma reindex (h : Controlled u B) {J : Type*} (f : J → I) :
    Controlled (fun j => u (f j)) (fun j => B (f j)) :=
  h.bit.reindex (fun p : J × ℕ => (f p.1,p.2))

lemma trunc (h : Controlled u B) (n : I → ℕ) :
    Controlled u (fun i => (B i).trunc (n i)) := by
  unfold Controlled
  simp only [bit_trunc]
  exact ScaledWeight.ite _ h.bit ScaledWeight.zero

lemma shift (h : Controlled u B) {k : I → ℕ} (hk : Moderate u (fun i => k i)) :
    Controlled u (fun i => (B i).shift (k i)) :=
  (h.bit.reindex fun p : I × ℕ => (p.1,k p.1+p.2)).mono (by dsimp; push_cast; growth_bound)

variable [Linear ℝ C] [CostLinear ℝ C]

lemma hasSum (h : Controlled u B) (i : I) : HasSum (B i).term (B i).time := by
  exact Single.hasSum (B := B) (u := u) h i

lemma exp (h : Controlled u B) :
    PMWeight u (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun i => Formal.Exp (B i).time) := by
  exact Single.exp (B := B) (u := u) h

lemma exp_tail (h : Controlled u B) {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    PMWeight u (fun _ => 0) (fun _ => 1) (fun i => -(Real.log 2 * n i))
      (fun i => Formal.Exp (B i).time - Formal.Exp ((B i).pref (n i))) := by
  exact Single.exp_tail (B := B) (u := u) h hn

lemma exp_pref (h : Controlled u B) (n : I → ℕ) :
    PMWeight u (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun i => Formal.Exp ((B i).pref (n i))) := by
  simpa only [time_trunc] using (h.trunc n).exp

open Polynomial

private lemma x_test : IsTest 0 1 Polynomial.X := by
  rintro x ⟨hx,hx'⟩
  rwa [eval_X, abs_of_nonneg hx]

lemma time (h : Controlled u B) :
    Weight u (fun _ => 0) (fun i => (B i).time) := by
  simpa only [Formal.moment_Exp, aeval_X] using
    h.exp.test (fun _ => x_test) (.const ..)

lemma pref (h : Controlled u B) (n : I → ℕ) :
    Weight u (fun _ => 0) (fun i => (B i).pref (n i)) := by
  simpa only [time_trunc] using (h.trunc n).time

lemma tail (h : Controlled u B) {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    Weight u (fun i => -(Real.log 2 * n i))
      (fun i => (B i).time - (B i).pref (n i)) :=
  ((h.exp_tail hn).test (fun _ => x_test) (.const ..)).congr (fun _ => by
    erw [map_sub, LinearMap.sub_apply, Formal.moment_Exp, Formal.moment_Exp, aeval_X, aeval_X])

open Filter Topology

lemma tendsto_pref (h : Controlled u B) (i : I) :
    Tendsto (B i).pref atTop (𝓝 (B i).time) :=
  (h.hasSum i).tendsto_sum_nat

lemma time_shift (h : Controlled u B) (i : I) (k : ℕ) :
    (B i).time = (B i).pref k + mesh k • ((B i).shift k).time := by
  have h₁ := (tendsto_add_atTop_iff_nat k).mpr (h.tendsto_pref i)
  have h₂ := (h.shift (k := fun _ => k) (.const ..)).tendsto_pref i
  apply tendsto_nhds_unique h₁
  refine ((h₂.const_smul (mesh k)).const_add ((B i).pref k)).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Nat.add_comm n k, Bit.pref_add]

end Controlled
end BSD.P3.Vol.Bit

end OAI.NumberTheory.BirchSwinnertonDyer
