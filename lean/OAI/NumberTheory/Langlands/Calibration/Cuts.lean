module

public import OAI.NumberTheory.Langlands.Calibration.CleftAPI
import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.Price.D

/-!
# Price cut induction in one buffer step; Euler identity without assuming Probe
-/

namespace OAI.NumberTheory.Langlands.Calibration

open Price

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A}
  {r s : Region S} {P Q : Price C}

private def Safe (Q : Price C) (s : Region S) (X : C) :=
  s X ∧ ∀ q, s (Q.upper q X)

private lemma safe_cut {p X Y Z} (t : Q.IsCut p X Y Z) (y : Safe Q s Y) :
    Safe Q s X ∧ Safe Q s Z := by
  have x := s.stable.of_iso (y.2 p) t.upper.some
  have z := s.stable.right t.ext x y.1
  have hx (q) : s (Q.upper q X) := by
    rcases le_total q p with le | le
    · exact s.stable.of_iso x (Q.upper_high_iso (Q.high_mono t.high le)).some.symm
    · obtain ⟨_, c, _⟩ := t.bridge (Q.cut q Y) le
      exact s.stable.of_iso (y.2 q) c.upper.some.symm
  exact ⟨⟨x, hx⟩, z, fun q ↦ s.stable.right (t.map_upper q).ext (hx q) (y.2 q)⟩

public lemma Pad.induction (h : Pad P r s) (d : P.Disp Q (1/8))
    {R : C → Prop} {δ : ℝ} (pos : 0 < δ)
    (small : ∀ p X, Q.Ioc p (p + δ) X → s X → R X)
    (step : ∀ p X Y Z, Q.IsCut p X Y Z → s X → s Z → R X → R Z → R Y)
    (X : C) (x : r X) : R X := by
  refine Q.induction (R := fun Y ↦ Safe Q s Y → R Y) pos ?_ ?_ X
    ⟨h.le _ x, fun q ↦ (h.cut d (Q.cut q X) x).1⟩
  · exact fun p _ X _ le i b ↦ small p X ⟨i.1, Q.low_mono i.2 le⟩ b.1
  · intro p X Y Z t u v y
    obtain ⟨a, b⟩ := safe_cut t y
    exact step p X Y Z t a.1 b.1 (u a) (v b)

public lemma chi_r (P : Price C) (p) (X) :
    chi (P.r p) X = turnIm p (P.Z X) := by
  refine heart_induction P p (R := fun Y ↦ chi (P.r p) Y = turnIm p (P.Z Y)) ?_ ?_ ?_ X
  · intro X i
    rw [(floor_supported P p).chi i]
    exact P.r_of_icc ⟨P.high_ge i.1, i.2⟩
  · intro X Y h
    have c : chi (P.r p) Y = -chi (P.r p) X := by
      refine Eq.trans ?_ (alt_succ (fun n ↦ P.r p (C.shift X n)))
      refine congrArg alt (funext fun n ↦ ?_)
      rw [add_comm n]
      exact P.r_iso _ ((TriCat.shift_iso (h.iso (C.shift_one X)).some n).some.trans
        (C.shift_add X 1 n).some.symm)
    rw [c, P.Z_susp h, turnIm_neg, neg_inj]
  · intro a X Y Z t u v
    have c := (floor_supported P p).bounded
    rw [P.add t.ext, turnIm_add, ← u, ← v]
    refine Eq.trans ?_ (alt_add (c X) (c Z))
    refine congrArg alt (funext fun n ↦ ?_)
    exact P.r_split p ⟨(P.high_shift_int n).mpr t.high, (P.low_shift_int n).mpr t.low,
      t.ext.shift n⟩

end OAI.NumberTheory.Langlands.Calibration
