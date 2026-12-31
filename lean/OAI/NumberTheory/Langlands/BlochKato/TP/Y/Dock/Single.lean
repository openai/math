module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Table
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nick

/-!
# Unary interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock

open Pad Mark

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}

/-- Left unconstrained, right disjoint pins. Inputs each in a single
widening, which may differ by pin. -/
theorem unaryTable (H : Dock A w E W c)
    {ι : Type} [Fintype ι] {p a : ι → P} {x : ℕ} {d : Cost P}
    (hp : Fan p) (hw : A.width (∑ i, p i) = A.wide w (.inl x) d)
    (ha : ∀ i, Apart (p i) (a i)) :
    Table W d (fun i => {d + poi x (a i)}) (fun e _ => W e)
      (fun i (_ : Unit) => nick W x (p i)) where
  play z hz r hr := by
    simp only [widen.singleton] at hz
    choose u hu v hv e using fun i =>
      Submodule.mem_sup.mp (H.stair (x := x) (d := d) (ha i) ((A.mono (hp.le i)).trans hw.le) (hz i))
    obtain ⟨y, hy, h⟩ := H.assemble (x := x) (d := d) hp hw.le hu
    refine ⟨y, hy, fun i _ => ?_⟩
    rw [far, widen.singleton]
    apply (nick_valid H.mono x (hp.nonneg i)).anti (d + poi x (a i)) hr.le
    rw [nick_one, ← e, add_sub_right_comm (u i)]
    exact add_mem (H.mono (sub_le_sub
      (le_add_of_nonneg_right (poi_nonneg.mpr (ha i).snd)) le_rfl) (h i)) (hv i)
  width K left δ hδ hδ' right := by
    have ht := sub_nonneg.mpr hδ'.le
    have hp' := hp.smul ht
    have le : K ≤ W (d - poi x ((1 - δ) • ∑ i, p i)) := by
      rw [Finset.smul_sum]
      intro y hy
      refine H.gather hp' Finset.univ (left hy) (fun i => ?_)
      rw [← H.pull (((ha i).symm.smul ht).symm)]
      have h := right i () hy
      rw [far, widen.singleton, nick_eq _ _ _ _ ht] at h
      exact ⟨left hy, h⟩
    apply (H.size_mono le (H.cut (smul_nonneg ht hp.nn))).trans
    rw [H.mass, H.mass, vol_sub_scale hδ.le, mul_assoc]
    rw [map_smul, smul_eq_mul, hw]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock
