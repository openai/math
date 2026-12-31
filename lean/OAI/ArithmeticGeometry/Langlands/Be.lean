module

public import OAI.NumberTheory.Langlands.FRep

/-!
# Periods fixed by Frobenius

For data abstraction we define `Be` as the maximal Galois-stable part of the
fixed ring. Of course this is simply the fixed ring as soon as Frobenius
commutes with the Galois action.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

def beSub : Subalgebra ℚ_[p] (BCris p) where
  carrier := {x | ∀ g : Gp p, BCris.phi p (g • x) = g • x}
  zero_mem' _ := by simp
  one_mem' _ := by simp
  add_mem' hx hy g := by rw [smul_add, map_add, hx g, hy g]
  mul_mem' hx hy g := by rw [smul_mul', map_mul, hx g, hy g]
  algebraMap_mem' a g := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm g, smul_one, map_smul, map_one]

abbrev Be : Type := beSub p

variable {p}

lemma beSub_smul_mem (g : Gp p) {x} (hx : x ∈ beSub p) : g • x ∈ beSub p :=
  fun h => by rw [← mul_smul]; exact hx _

@[simp] lemma Be.phi_val (x : Be p) : BCris.phi p x.val = x.val := by
  simpa using x.property 1

lemma mem_beSub (h : ∀ (g : Gp p) x, BCris.phi p (g • x) = g • BCris.phi p x)
    (x : BCris p) : x ∈ beSub p ↔ BCris.phi p x = x :=
  ⟨fun hx => Be.phi_val ⟨x,hx⟩, fun hx g => by rw [h, hx]⟩

instance : MulSemiringAction (Gp p) (Be p) where
  smul g x := ⟨_, beSub_smul_mem g x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  smul_one _ := Subtype.ext (smul_one _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)

instance : SMulCommClass (Gp p) ℚ_[p] (Be p) :=
  ⟨fun _ _ _ => Subtype.ext (smul_comm _ _ _)⟩

@[simp] lemma Be.val_smul (g : Gp p) (x : Be p) :
    (g • x).val = g • x.val := rfl

abbrev Be.rep {G : Type} [Group G] (i : G →* Gp p) : Representation ℚ_[p] G (Be p) :=
  (Representation.ofDistribMulAction ℚ_[p] (Gp p) (Be p)).comp i

end OAI.ArithmeticGeometry.Langlands
