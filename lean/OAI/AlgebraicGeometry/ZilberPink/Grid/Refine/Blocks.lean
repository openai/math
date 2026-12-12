module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Row
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.StepCost

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Band

def pathWidth (p q : ℤ) : ℕ := 2 + 8*(p+q).natAbs

namespace Base
variable [M : World] [Arith M] [BandRules M] {e : ★ Engine}

/-- Calibrated square. -/
structure Block (b : Base e) (p q : ℤ) : Prop where
  inf : b.N (p+1) q ⊓ b.N p (q+1) = b.N p q
  sup : b.N (p+1) q ⊔ b.N p (q+1) = b.N (p+1) (q+1)
  bottom : tally (b.N p q) = ((p+q : ℤ) : ★ ℝ)
  right : tally (b.N (p+1) q) = ((p+q+1 : ℤ) : ★ ℝ)
  left : tally (b.N p (q+1)) = ((p+q+1 : ℤ) : ★ ℝ)
  top : tally (b.N (p+1) (q+1)) = ((p+q+2 : ℤ) : ★ ℝ)
  low : Focused (pathWidth p q) (b.N p q)
  high : Focused (pathWidth p q) (b.N (p+1) (q+1))

end Base

theorem core : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) {p q}, p+q = 0 → b.Block p q := by
  eventually M =>
  intro _ e b
  have h := ‡center b
  obtain ⟨K,lo,hi,cold,hot⟩ := h.hot
  have mass : (K.line Unit).mass (r e) = 2 := by simp [mass_line,lo,hi]
  let A p := b.N p (-p)
  let D p := b.N (p+1) (-p+1)
  have r (p) : Resolved K (A p) (D p) := by
    have bot : band K (A p) = ⊥ := by
      rw [along (fun p => band K (A p) = ⊥) _ p 0]
      · exact cold
      intro i
      unfold A
      rw [show -(i+1) = -i-1 by omega]
      exact propext (‡propagate b mass _ (.inl rfl) _ _)
    have top : band K (D p) = ⊤ := by
      rw [along (fun p => band K (D p) = ⊤) _ p 0]
      · exact hot
      intro i
      unfold D
      rw [show -(i+1)+1 = -i+1-1 by omega]
      exact propext (‡propagate b mass _ (.inr rfl) _ _)
    constructor
    · unfold A D
      rw [← h.high p (-p) (by omega), ← h.low p (-p) (by omega)]
      exact inf_le_left.trans le_sup_left
    · rw [bot,top,size_top,size_bot,mass,h.wt_two (by omega),h.wt_zero (by omega)]
  have link (p) : b.N (p+1) (-p) ∈ Set.Icc (A p) (D p) ∧
      b.N (p+1) (-p) ∈ Set.Icc (A (p+1)) (D (p+1)) := by
    unfold A D
    constructor
    · rw [← h.high p (-p) (by omega), ← h.low p (-p) (by omega)]
      exact ⟨inf_le_left,le_sup_left⟩
    rw [← h.high (p+1) (-(p+1)) (by omega), ← h.low (p+1) (-(p+1)) (by omega),
      show -(p+1)+1 = -p by omega]
    exact ⟨inf_le_right,le_sup_right⟩
  intro p q pq
  have calibrate {J : Band} (wide : J.Holds (GridRefinement.r e) (pathWidth p q)) :
      Sharp J (b.N p q) ∧ Sharp J (b.N (p+1) (q+1)) := by
    have g : K ≤ J := by
      simp only [pathWidth,pq,Int.natAbs_zero,mul_zero,add_zero,Nat.cast_ofNat] at wide
      exact Band.le_iff.mpr
        ⟨((level_mono b.huge.nonneg).reflect_lt
          (wide.1.trans_lt ((by norm_num : (-(2:★ ℝ)) < -1).trans_eq lo.symm))).le,
         ((level_mono b.huge.nonneg).reflect_lt
          (hi.trans_lt ((by norm_num : (0:★ ℝ)<2).trans_le wide.2))).le⟩
    have iff i j x (a : x ∈ Set.Icc (A i) (D i)) (z : x ∈ Set.Icc (A j) (D j)) :
        Sharp J (A i) → Sharp J (A j) := fun f =>
      ((r j).mono g).sharp z ⟨le_rfl,(r j).le⟩
        (((r i).mono g).sharp ⟨le_rfl,(r i).le⟩ a f)
    have bottom : Sharp J (A p) := by
      rw [along (fun i => Sharp J (A i)) _ p 0]
      · exact h.zero_focus (wide.mono (by positivity))
      intro i
      obtain ⟨a,z⟩ := link i
      exact propext ⟨iff _ _ _ a z,iff _ _ _ z a⟩
    rw [show q = -p by omega]
    exact ⟨bottom, ((r p).mono g).sharp ⟨le_rfl,(r p).le⟩ ⟨(r p).le,le_rfl⟩ bottom⟩
  refine ⟨h.low p q pq.le,h.high p q pq.ge, ?_,?_,?_,?_,
    fun _ w => (calibrate w).1,fun _ w => (calibrate w).2⟩
  · rw [pq,Int.cast_zero,h.wt_zero pq]
  · rw [pq,zero_add,Int.cast_one,h.wt_one (by omega)]
  · rw [pq,zero_add,Int.cast_one,h.wt_one (by omega)]
  · rw [pq,zero_add,Int.cast_ofNat,h.wt_two (by omega)]

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
