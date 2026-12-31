module

public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Universal high-width overlap degree.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {f g : Profile G}

@[expose] public def rebate (l : t.Label G) (f g : Profile G) :=
  l.slotCost f + g.mass * f.moment + (l.slotCost g + f.mass * g.moment) - l.slotCost (f+g)

omit [Group G] [BorelSpace G] [IsCompactLie G] in
lemma apart (e : f ⊓ g = 0) : f ⊔ g = f + g := by
  simpa only [e,add_zero] using f.sup_add_inf g

public lemma together (s : l.RunSetup m) (hf : l.RegularLSC f) (hg : l.RegularLSC g)
    (e : f ⊓ g = 0) : l.RegularLSC (f+g) := by
  let := s.arith
  exact ⟨apart e ▸ Regular.sup s.label s.tape hf.1 hg.1, hf.2.add hg.2⟩

public lemma okTogether (s : l.RunSetup m) (hf : l.RegularLSC f) (hg : l.RegularLSC g)
    (e : f ⊓ g = 0) {w} (h : f.mass + g.mass < w) : l.BraidOK w 0 f g := by
  let := s.arith
  exact ⟨⟨s.label.regular_zero s.tape,lowerSemicontinuous_const⟩,⟨hf.1,hf.2⟩,
    ⟨hg.1,hg.2⟩,e,by simp;linarith⟩

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI]

lemma deg_cut (s : l.RunSetup m) (hf : l.RegularLSC f) {w}
    (h : f.mass < w) (p : (t.T w).Rational (l.kernel w f)) :
    -R.deg ((t.T w).sat (l.kernel w f)).obj =
      l.slotCost f + (w - f.mass) * f.moment := by
  have a := s.prices.kernel hf.eligible h
  rw [p.d_eq,← EReal.coe_neg] at a
  exact EReal.coe_eq_coe_iff.mp a

public lemma record_rebate (s : l.RunSetup m) (hf : l.RegularLSC f) (hg : l.RegularLSC g)
    (e : f ⊓ g = 0) {w} (h : f.mass + g.mass < w)
    (n : (t.T w).Neutral) {V} (v : l.Record w f g V) :
    R.deg V = l.rebate f g := by
  let := s.arith
  have f0 := f.mass_nonneg
  have g0 := g.mass_nonneg
  have eq : l.kernel w (f+g) = l.kernel w f ⊓ l.kernel w g := by
    rw [← apart e]
    exact (s.label.kernel_laws s.tape (by linarith)).sup _ _
  have a := deg_cut s hf (by linarith) v.left
  have b := deg_cut s hg (by linarith) v.right
  have c := deg_cut s (together s hf hg e) (w := w) (by simpa using h)
    (eq.symm ▸ v.left.inf v.right)
  rw [Profile.mass_add,Profile.moment_add,eq,v.left.sat_inf v.right] at c
  obtain ⟨i⟩ := v.iso
  rw [R.deg_iso i,R.deg_quot,n.obj.deg]
  unfold rebate
  linarith only [a,b,c,R.deg_sup_add_deg_inf
    ((t.T w).sat (l.kernel w f)) ((t.T w).sat (l.kernel w g))]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
