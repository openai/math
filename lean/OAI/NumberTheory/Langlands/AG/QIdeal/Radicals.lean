module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Valuation comparison via radical powers -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChartedAPI k] {X : Space k} {I J : QIdeal X}

lemma QIdeal.vanishing_power (hx : Charted X) (fg : J.FG)
    (h : I.vanishing ⊆ J.vanishing) :
    ∃ n : ℕ, 0 < n ∧ J^n ≤ I := by
  have pt {A} (x : X A) : ∃ n : ℕ, J.val x ^ n ≤ I.val x := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (fg x)
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨e, hp⟩
    exact h (a := point x ⟨P, hp⟩) e
  obtain ⟨U, a, ha, hs⟩ := hx.atlas
  have f := ha.etale.smooth
  have w : FpqcJoint (fun _ : Unit => a) :=
    .of_flat_lfp (fun _ => f.flat) (fun _ => f.locallyFinitePresentation) fun y => ⟨(), hs y⟩
  have := ha.domain.qcSepScheme
  obtain ⟨c⟩ := shortCover_of_qc (isQuasiCompact U)
  choose n hn using fun i => pt (a.app (c.x i).pt)
  obtain ⟨d,hd⟩ := (Set.finite_range n).bddAbove
  refine ⟨d+1,d.succ_pos,w.ideal_le fun _ => c.joint.ideal_le fun i _ y => ?_⟩
  change (J ^ (d+1)).val (a.app (U.map y (c.x i).pt)) ≤ I.val (a.app (U.map y (c.x i).pt))
  erw [a.naturality, QIdeal.naturality, QIdeal.naturality]
  apply Ideal.map_mono
  rw [QIdeal.val_pow]
  exact (Ideal.pow_le_pow_right (hd (Set.mem_range_self i) |>.trans (Nat.le_succ d))).trans (hn i)

lemma QIdeal.valuation_domination (hx : Charted X) (fg : J.FG)
    (h : I.vanishing ⊆ J.vanishing) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : ValEnv k) (x : X V.R), J.val x ≠ ⊥ →
      V.vIdeal (I.val x) ≤ c * V.vIdeal (J.val x) := by
  obtain ⟨n,p,g⟩ := vanishing_power hx fg h
  refine ⟨n,by exact_mod_cast p,?_⟩
  intro V x nz
  obtain ⟨a,na,gen⟩ := V.exists_gen (fg x) nz
  specialize g x
  rw [QIdeal.val_pow,gen, Ideal.span_singleton_pow] at g
  apply (V.vIdeal_le (g (Ideal.subset_span (Set.mem_singleton _))) (pow_ne_zero n na)).trans_eq
  rw [gen, V.vIdeal_span na]
  rw [show V.ι (a ^ n) = _ from map_pow V.ι.hom a n]
  clear g p
  induction n with
  | zero => rw [pow_zero,V.val_one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have ne := V.ι_eq_zero.not.mpr na
    rw [pow_succ, V.val_mul (pow_ne_zero _ ne) ne, ih, Nat.cast_succ, add_one_mul]

end OAI.NumberTheory.Langlands.AG
